//! The steps track-laws, extract, prove, check and status over the selected packages.

use crate::config::{CONFIG, Config, LAWS_MODULE, bundle_dir, camel, packages, split_parts};
use crate::derive::derive_and_extract;
use crate::error::{LawfulError, Result};
use crate::models::model_inputs;
use crate::proofs::{prove, scaffold, scaffold_contracts};
use crate::rustdoc::{assume_elsewhere, contract_paths, discover, document, law_modules};
use crate::store::{files, fingerprint, load, save, source_inputs};
use crate::term::status_color;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

pub struct Pipeline<'a> {
    pub root: &'a Path,
    pub out: &'a Path,
    pub cfg: &'a Config,
    pub selected: Option<&'a [String]>,
    pub metadata: &'a Value,
    pub artifacts: &'a Path,
    pub laws_module: &'a str,
    pub inputs: Value,
    pub chosen: Vec<Value>,
    pub manifest_path: PathBuf,
    pub receipt_path: PathBuf,
    pub report_path: PathBuf,
    pub entries: Vec<Value>,
}

impl<'a> Pipeline<'a> {
    pub fn new(
        root: &'a Path,
        out: &'a Path,
        cfg: &'a Config,
        selected: Option<&'a [String]>,
        metadata: &'a Value,
        artifacts: &'a Path,
        laws_module: &'a str,
    ) -> Result<Self> {
        let bundle = bundle_dir();
        let lean_models = crate::lean::lean_models_path(root)?
            .map(|path| {
                let dir = root.join(path);
                fingerprint(&dir, &files(&dir)?, &BTreeMap::new())
            })
            .transpose()?;
        let inputs = json!({
            "lean_models": lean_models,
            "source": source_inputs(root, out, artifacts)?,
            "bundle": fingerprint(&bundle, &files(&bundle)?, &BTreeMap::new())?,
            "models": model_inputs(root, cfg)?,
        });
        let chosen = packages(metadata, selected)?;
        Ok(Self {
            root,
            out,
            cfg,
            selected,
            metadata,
            artifacts,
            laws_module,
            inputs,
            chosen,
            manifest_path: out.join("manifest.json"),
            receipt_path: out.join("extraction.json"),
            report_path: out.join("report.json"),
            entries: Vec::new(),
        })
    }

    pub fn track(&self) -> Result<Value> {
        let _ = fs::remove_file(&self.manifest_path);
        let mut entries: BTreeMap<String, Value> = BTreeMap::new();
        let lm_filter = if self.selected.is_some_and(|s| !s.is_empty()) {
            None
        } else {
            Some(self.laws_module)
        };
        let documented = document(
            self.root,
            self.out,
            self.cfg,
            &self.chosen,
            Some("Documenting"),
            lm_filter,
        )?;
        for package in &documented {
            let impls = discover(self.out, package)?;
            let laws = law_modules(self.out, package, self.laws_module)?;
            if impls.is_empty() && laws.is_empty() {
                continue;
            }
            let pkg_name = package["name"].as_str().unwrap_or("");
            let crate_name = package["crate"].as_str().unwrap_or("");
            let entry = json!({
                "package": pkg_name,
                "cargo": pkg_name,
                "crate": crate_name,
                "manifest": package["manifest_path"],
                "lib": camel(crate_name),
                "impls": impls,
                "contracts": contract_paths(self.out, package)?,
                "laws": laws,
            });
            for split in split_parts(self.cfg, &entry)? {
                let name = split["package"].as_str().unwrap_or("").to_string();
                entries.insert(name, split);
            }
        }
        if entries.is_empty() {
            return Err(LawfulError::msg(format!(
                "found no implementation of a Lawful trait and no law (functions returning bool in a module {})",
                self.laws_module
            )));
        }
        let mut entry_vec: Vec<Value> = entries.into_values().collect();
        assume_elsewhere(self.root, self.out, self.cfg, self.metadata, &mut entry_vec)?;
        let mut packages_map = serde_json::Map::new();
        for e in entry_vec {
            let name = e["package"].as_str().unwrap_or("").to_string();
            packages_map.insert(name, e);
        }
        let manifest = json!({
            "inputs": self.inputs,
            "packages": Value::Object(packages_map),
        });
        save(&self.manifest_path, &manifest)?;
        Ok(manifest)
    }

    pub fn tracked(&self) -> Result<Value> {
        let Some(manifest) = load::<Value>(&self.manifest_path)? else {
            return Err(LawfulError::msg("run cargo lawful track-laws first"));
        };
        if manifest["inputs"] != self.inputs {
            return Err(LawfulError::msg(
                "the source or cargo-lawful changed: rerun track-laws",
            ));
        }
        Ok(manifest)
    }

    pub fn select(
        &mut self,
        manifest: &Value,
        parts: Option<&[String]>,
        law: Option<&str>,
    ) -> Result<()> {
        let tracked = manifest["packages"]
            .as_object()
            .ok_or_else(|| LawfulError::msg("invalid manifest.json: missing packages"))?;
        let mut names: Vec<String> = Vec::new();
        for p in &self.chosen {
            let pname = p["name"].as_str().unwrap_or("");
            for (n, e) in tracked {
                if e["cargo"].as_str() == Some(pname) {
                    names.push(n.clone());
                }
            }
        }
        if let Some(sel) = self.selected
            && !sel.is_empty()
        {
            let found_cargos: BTreeSet<&str> = names
                .iter()
                .filter_map(|n| tracked.get(n).and_then(|e| e["cargo"].as_str()))
                .collect();
            let wanted: BTreeSet<&str> = sel.iter().map(String::as_str).collect();
            if found_cargos.len() != wanted.len() {
                return Err(LawfulError::msg(
                    "a selected package has no tracked lawful implementation or law: rerun track-laws",
                ));
            }
        }
        if let Some(parts) = parts
            && !parts.is_empty()
        {
            let known: BTreeSet<String> = names
                .iter()
                .filter_map(|n| n.split_once('.').map(|(_, p)| p.to_string()))
                .filter(|p| !p.is_empty())
                .collect();
            let unknown: Vec<&String> = parts.iter().filter(|p| !known.contains(*p)).collect();
            if !unknown.is_empty() {
                let known_str = if known.is_empty() {
                    "none".to_string()
                } else {
                    known.into_iter().collect::<Vec<_>>().join(", ")
                };
                let unk_str = unknown
                    .into_iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(LawfulError::msg(format!(
                    "no part {unk_str} among the tracked parts: {known_str}"
                )));
            }
            names.retain(|n| {
                n.split_once('.')
                    .is_some_and(|(_, p)| parts.iter().any(|want| want == p))
            });
        }
        if let Some(law) = law {
            let mut matched = Vec::new();
            for n in &names {
                if let Some(laws) = tracked[n]["laws"].as_array() {
                    for m in laws {
                        let module = m["module"].as_str().unwrap_or("");
                        let has = m["laws"].as_array().into_iter().flatten().any(|c| {
                            let cname = c.as_str().unwrap_or("");
                            law == cname || law == format!("{module}::{cname}")
                        });
                        if has {
                            matched.push(n.clone());
                        }
                    }
                }
            }
            if matched.is_empty() {
                return Err(LawfulError::msg(format!("no tracked law {law}")));
            }
            names = matched;
        }

        let mut seen = BTreeSet::new();
        self.entries.clear();
        for n in names {
            if !seen.insert(n.clone()) {
                continue;
            }
            let mut entry = tracked[&n].clone();
            let lib = entry["lib"].as_str().unwrap_or("");
            let proofs = self.artifacts.join(lib);
            entry.as_object_mut().unwrap().insert(
                "proofs".into(),
                Value::String(proofs.to_string_lossy().into_owned()),
            );
            self.entries.push(entry);
        }
        Ok(())
    }

    pub fn generated(&self) -> Result<BTreeMap<String, String>> {
        let mut out = BTreeMap::new();
        for e in &self.entries {
            let pkg = e["package"].as_str().unwrap_or("");
            let dir = self.out.join("gen").join(pkg);
            out.insert(
                pkg.to_string(),
                fingerprint(&dir, &files(&dir)?, &BTreeMap::new())?,
            );
        }
        Ok(out)
    }

    pub fn proofs(&self) -> Result<BTreeMap<String, String>> {
        let mut out = BTreeMap::new();
        for e in &self.entries {
            let pkg = e["package"].as_str().unwrap_or("");
            let dir = PathBuf::from(e["proofs"].as_str().unwrap_or(""));
            out.insert(
                pkg.to_string(),
                fingerprint(&dir, &files(&dir)?, &BTreeMap::new())?,
            );
        }
        Ok(out)
    }

    pub fn extracted(&self) -> Result<bool> {
        let receipt = load::<Value>(&self.receipt_path)?.unwrap_or_else(|| json!({}));
        let generated = self.generated()?;
        if receipt.get("inputs") != Some(&self.inputs) {
            return Ok(false);
        }
        let rec_gen = receipt.get("generated").and_then(|v| v.as_object());
        Ok(generated.iter().all(|(name, digest)| {
            rec_gen.and_then(|m| m.get(name)).and_then(|v| v.as_str()) == Some(digest.as_str())
        }))
    }

    pub fn proved(&self) -> Result<bool> {
        let report = load::<Value>(&self.report_path)?.unwrap_or_else(|| json!({}));
        let generated = self.generated()?;
        let proofs = self.proofs()?;
        let rep_proofs = report.get("proofs").and_then(|v| v.as_object());
        let rep_gen = report.get("generated").and_then(|v| v.as_object());
        Ok(self.entries.iter().all(|e| {
            let pkg = e["package"].as_str().unwrap_or("");
            rep_proofs.and_then(|m| m.get(pkg)).and_then(|v| v.as_str())
                == proofs.get(pkg).map(String::as_str)
                && rep_gen.and_then(|m| m.get(pkg)).and_then(|v| v.as_str())
                    == generated.get(pkg).map(String::as_str)
        }))
    }

    pub fn extract(&mut self) -> Result<BTreeMap<String, String>> {
        let _ = fs::remove_file(&self.report_path);
        let mut receipt = load::<Value>(&self.receipt_path)?.unwrap_or_else(|| json!({}));
        if receipt.get("inputs") != Some(&self.inputs) {
            receipt = json!({ "inputs": self.inputs, "generated": {} });
        }
        let by_name: BTreeMap<&str, &Value> = self
            .chosen
            .iter()
            .map(|p| (p["name"].as_str().unwrap_or(""), p))
            .collect();
        let mut failed = BTreeMap::new();
        let total = self.entries.len();
        for entry in &self.entries {
            let pkg = entry["package"].as_str().unwrap_or("").to_string();
            let cargo = entry["cargo"].as_str().unwrap_or("");
            let res: Result<()> = (|| {
                receipt["generated"].as_object_mut().unwrap().remove(&pkg);
                save(&self.receipt_path, &receipt)?;
                let digest =
                    derive_and_extract(self.root, self.out, self.cfg, by_name[cargo], entry)?;
                receipt["generated"]
                    .as_object_mut()
                    .unwrap()
                    .insert(pkg.clone(), Value::String(digest));
                save(&self.receipt_path, &receipt)?;
                let fresh = !Path::new(entry["proofs"].as_str().unwrap_or("")).exists();
                let mut trial = None;
                if entry["contracts"].as_array().is_some_and(|a| !a.is_empty()) {
                    trial = scaffold_contracts(self.root, self.out, self.cfg, entry)?;
                }
                if fresh {
                    scaffold(self.root, self.out, self.cfg, entry, trial.as_deref())?;
                }
                Ok(())
            })();
            if let Err(err) = res {
                if total == 1 {
                    return Err(err);
                }
                let msg = err.to_string();
                status_color("Failed", &format!("the extraction of {pkg}: {msg}"), "1;31");
                failed.insert(pkg, msg);
            }
        }
        self.entries
            .retain(|e| !failed.contains_key(e["package"].as_str().unwrap_or("")));
        Ok(failed)
    }

    pub fn prove_all(&self, law: Option<&str>, module: Option<&str>) -> Result<()> {
        if !self.extracted()? {
            return Err(LawfulError::msg(
                "missing or stale extraction: rerun extract",
            ));
        }
        let generated = self.generated()?;
        let proofs = self.proofs()?;
        prove(self.root, self.out, self.cfg, &self.entries, law, module)?;
        if module.is_some() {
            return Ok(());
        }
        let mut report = load::<Value>(&self.report_path)?.unwrap_or_else(|| json!({}));
        if report.get("inputs") != Some(&self.inputs) {
            report = json!({ "inputs": self.inputs, "generated": {}, "proofs": {} });
        }
        let rep_gen = report["generated"].as_object_mut().unwrap();
        for (k, v) in generated {
            rep_gen.insert(k, Value::String(v));
        }
        let rep_proofs = report["proofs"].as_object_mut().unwrap();
        for (k, v) in proofs {
            rep_proofs.insert(k, Value::String(v));
        }
        save(&self.report_path, &report)?;
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
pub fn pipeline(
    action: &str,
    root: &Path,
    out: &Path,
    cfg: &Config,
    selected: Option<&[String]>,
    metadata: &Value,
    artifacts: &Path,
    laws_module: &str,
    parts: Option<&[String]>,
    law: Option<&str>,
    module: Option<&str>,
) -> Result<Value> {
    let mut steps = Pipeline::new(root, out, cfg, selected, metadata, artifacts, laws_module)?;
    let stale = action == "extract"
        && load::<Value>(&steps.manifest_path)?.and_then(|m| m.get("inputs").cloned())
            != Some(steps.inputs.clone());
    let manifest = if matches!(action, "track-laws" | "check") || stale {
        steps.track()?
    } else {
        steps.tracked()?
    };
    steps.select(&manifest, parts, law)?;
    let mut result = serde_json::Map::new();
    result.insert("packages".into(), Value::Array(steps.entries.clone()));

    if matches!(action, "status" | "extracted" | "audit") {
        let ext = steps.extracted()?;
        result.insert("extracted".into(), Value::Bool(ext));
        if action != "extracted" {
            let prv = ext && steps.proved()?;
            result.insert("proved".into(), Value::Bool(prv));
        }
        return Ok(Value::Object(result));
    }

    let mut failed = BTreeMap::new();
    if matches!(action, "extract" | "check") {
        failed = steps.extract()?;
        result.insert("packages".into(), Value::Array(steps.entries.clone()));
        if !failed.is_empty() {
            let failed_val: serde_json::Map<String, Value> = failed
                .iter()
                .map(|(k, v)| (k.clone(), Value::String(v.clone())))
                .collect();
            result.insert("failed".into(), Value::Object(failed_val));
            if action == "extract" || steps.entries.is_empty() {
                let names = failed.keys().cloned().collect::<Vec<_>>().join(", ");
                return Err(LawfulError::msg(format!(
                    "the extraction of {names} failed"
                )));
            }
        }
        result.insert("extracted".into(), Value::Bool(failed.is_empty()));
    }

    if matches!(action, "prove" | "check") {
        steps.prove_all(law, module)?;
        if module.is_some() {
            return Ok(Value::Object(result));
        }
        result.insert("proved".into(), Value::Bool(true));
        if !failed.is_empty() {
            let names = failed.keys().cloned().collect::<Vec<_>>().join(", ");
            return Err(LawfulError::msg(format!(
                "the extraction of {names} failed; the rest is proved"
            )));
        }
    }

    Ok(Value::Object(result))
}

pub fn own(out: &Path) -> Result<PathBuf> {
    fs::create_dir_all(out)?;
    let marker = out.join(".cargo-lawful");
    if !marker.exists() && fs::read_dir(out)?.next().is_some() {
        return Err(LawfulError::msg(
            "the output directory must be empty or owned by cargo-lawful",
        ));
    }
    fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&marker)?;
    Ok(marker)
}

pub fn proofs_dir(root: &Path, given: Option<&Path>) -> Result<PathBuf> {
    if let Some(g) = given {
        return Ok(fs::canonicalize(g).unwrap_or_else(|_| {
            if g.is_absolute() {
                g.to_path_buf()
            } else {
                std::env::current_dir().unwrap_or_default().join(g)
            }
        }));
    }
    let path = root.join(CONFIG);
    let named = if path.is_file() {
        let raw: toml::Table = toml::from_str(&fs::read_to_string(&path)?)?;
        raw.get("artifacts")
            .and_then(|v| v.as_str())
            .filter(|s| !s.is_empty())
            .map(String::from)
    } else {
        None
    };
    let Some(named) = named else {
        return Err(LawfulError::msg(format!(
            "name the directory of the proofs: pass --artifacts, or set artifacts in {CONFIG}"
        )));
    };
    let joined = root.join(named);
    Ok(fs::canonicalize(&joined).unwrap_or(joined))
}

pub fn default_laws_module() -> &'static str {
    LAWS_MODULE
}
