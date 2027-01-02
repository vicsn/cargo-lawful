//! Discovery with rustdoc JSON: the lawful implementations, the contracts and the laws of a package.

use crate::config::{Config, LAWS_MODULE, capped_rustflags, package_cfg, packages, rustflags};
use crate::error::{LawfulError, Result};
use crate::term::{Progress, attempt, quietly, run, show_failure, status, status_color};
use regex::bytes::Regex as BytesRegex;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

/// Convert a rustdoc JSON item id (number or string) to its index/paths map key.
pub(crate) fn id_key(v: &Value) -> Option<String> {
    match v {
        Value::Number(n) => Some(n.to_string()),
        Value::String(s) => Some(s.clone()),
        _ => None,
    }
}

fn join_path(arr: &Value) -> String {
    arr.as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

fn is_bool_output(function: &Value) -> bool {
    function.pointer("/sig/output") == Some(&json!({"primitive": "bool"}))
}

/// A type of rustdoc JSON as Rust writes it, with the full path of each named type.
pub fn render(ty: &Value, paths: &Value) -> String {
    let Some(obj) = ty.as_object() else {
        return "_".to_string();
    };
    if let Some(p) = obj.get("resolved_path") {
        if let Some(key) = p.get("id").and_then(id_key)
            && let Some(known) = paths.get(&key)
        {
            return join_path(&known["path"]);
        }
        return p["path"].as_str().unwrap_or("_").to_string();
    }
    if let Some(prim) = obj.get("primitive").and_then(|v| v.as_str()) {
        return prim.to_string();
    }
    if let Some(generic) = obj.get("generic").and_then(|v| v.as_str()) {
        return generic.to_string();
    }
    if let Some(tup) = obj.get("tuple").and_then(|v| v.as_array()) {
        let parts: Vec<String> = tup.iter().map(|t| render(t, paths)).collect();
        return format!("({})", parts.join(", "));
    }
    "_".to_string()
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let ft = entry.file_type()?;
        if ft.is_dir() {
            collect_rs_files(&path, out)?;
        } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// Whether the sources of a package name a `Lawful*` trait, a contract (a function `contract_*`
/// returning `bool`) or every module on the path of the modules of laws: one that names none
/// holds no implementation, no contract and no law that it wrote itself.
pub fn names_lawful_code(package: &Value, laws_module: &str) -> Result<bool> {
    let wanted = [
        BytesRegex::new(r"\bLawful\w").unwrap(),
        BytesRegex::new(r"\bfn\s+contract_\w+[^{;]*->\s*bool\b").unwrap(),
    ];
    let modules: Vec<BytesRegex> = laws_module
        .split("::")
        .map(|name| BytesRegex::new(&format!(r"\bmod\s+{}\b", regex::escape(name))).unwrap())
        .collect();
    let mut declared = HashSet::new();
    let src_parent = Path::new(package["src"].as_str().unwrap_or(""))
        .parent()
        .unwrap_or(Path::new("."));
    let mut rs_files = Vec::new();
    collect_rs_files(src_parent, &mut rs_files)?;
    for path in rs_files {
        let data = fs::read(&path)?;
        if wanted.iter().any(|p| p.is_match(&data)) {
            return Ok(true);
        }
        for (i, pattern) in modules.iter().enumerate() {
            if pattern.is_match(&data) {
                declared.insert(i);
            }
        }
    }
    Ok(declared.len() == modules.len())
}

/// Have `cargo doc` write the rustdoc JSON of the packages `selection` into the Cargo target
/// directory `target` (in its `doc/`). With `private`, the documentation is of every item and
/// with `cfg(lawful)`: what the laws are tracked in. Otherwise it is what the users of a crate
/// see. `RUSTC_BOOTSTRAP`, which the JSON needs, is `bootstrap`: the crates it is scoped to, or
/// `"1"`. Returns the exit status and the output.
#[allow(clippy::too_many_arguments)]
pub fn rustdoc_json(
    root: &Path,
    target: &Path,
    selection: &[String],
    bootstrap: &str,
    private: bool,
    options: &[String],
    progress: Option<&mut Progress>,
    span: (f64, f64),
) -> Result<(i32, String)> {
    let flags = " -Z unstable-options --output-format json --cap-lints warn";
    let rustdocflags = if private {
        format!(
            "{}{flags} --document-private-items",
            rustflags("RUSTDOCFLAGS")
        )
    } else {
        format!(
            "{}{flags}",
            std::env::var("RUSTDOCFLAGS").unwrap_or_default()
        )
    };
    let rustflags_val = if private {
        Some(capped_rustflags())
    } else {
        None
    };

    let mut env: Vec<(&str, &str)> = vec![
        ("RUSTC_BOOTSTRAP", bootstrap),
        ("RUSTDOCFLAGS", &rustdocflags),
    ];
    if let Some(ref rf) = rustflags_val {
        env.push(("RUSTFLAGS", rf));
    }

    let mut args: Vec<String> = vec![
        "cargo".into(),
        "doc".into(),
        "--locked".into(),
        "--lib".into(),
        "--no-deps".into(),
    ];
    args.extend(options.iter().cloned());
    for name in selection {
        args.push("-p".into());
        args.push(name.clone());
    }
    args.push("--target-dir".into());
    args.push(target.to_string_lossy().into_owned());

    attempt(root, &args, progress, span, &env)
}

/// The public rustdoc JSON of the workspace libraries `libs`, by crate.
pub fn public_docs(
    root: &Path,
    target: &Path,
    libs: &[Value],
) -> Result<BTreeMap<String, PathBuf>> {
    let selection: Vec<String> = libs
        .iter()
        .map(|p| p["name"].as_str().unwrap_or("").to_string())
        .collect();
    let bootstrap: String = libs
        .iter()
        .map(|p| p["crate"].as_str().unwrap_or(""))
        .collect::<Vec<_>>()
        .join(",");
    let (code, output) = rustdoc_json(
        root,
        target,
        &selection,
        &bootstrap,
        false,
        &[],
        None,
        (0.0, 1.0),
    )?;
    if code != 0 {
        return Err(LawfulError::failure(
            format!("cargo doc failed with exit status {code}"),
            output,
        ));
    }
    let mut out = BTreeMap::new();
    for p in libs {
        let crate_name = p["crate"].as_str().unwrap_or("").to_string();
        let path = target.join("doc").join(format!("{crate_name}.json"));
        out.insert(crate_name, path);
    }
    Ok(out)
}

/// The workspace libraries whose public documentation says how laws are linked to production:
/// those of `entries`, those of `coverage.packages`, and those among the crates that the laws
/// reach, so that a law which calls into another crate needs no entry in `coverage.packages`.
pub fn reached_libs(
    metadata: &Value,
    cfg: &Config,
    entries: &[Value],
    crates: &BTreeSet<String>,
) -> Result<Vec<Value>> {
    let mut names: BTreeSet<String> = BTreeSet::new();
    for e in entries {
        if let Some(c) = e["cargo"].as_str() {
            names.insert(c.to_string());
        }
    }
    for p in cfg.coverage.packages.iter().flatten() {
        names.insert(p.clone());
    }
    let workspace: BTreeMap<String, String> = packages(metadata, None)?
        .into_iter()
        .filter_map(|p| {
            Some((
                p["crate"].as_str()?.to_string(),
                p["name"].as_str()?.to_string(),
            ))
        })
        .collect();
    for c in crates {
        if let Some(name) = workspace.get(c) {
            names.insert(name.clone());
        }
    }
    let sorted: Vec<String> = names.into_iter().collect();
    packages(metadata, Some(&sorted))
}

/// Private rustdoc JSON of every chosen package, with `cfg(lawful)`, in one Cargo invocation per
/// set of features. Returns the packages that are documented: all of them, or with `laws_module`
/// (the whole workspace, when no package is selected) all but those that do not compile with
/// `cfg(lawful)` and name no lawful code, each of which it reports. A workspace need not keep the
/// crates that it proves nothing of compiling with that cfg.
pub fn document(
    root: &Path,
    out: &Path,
    cfg: &Config,
    chosen: &[Value],
    verb: Option<&str>,
    laws_module: Option<&str>,
) -> Result<Vec<Value>> {
    let mut progress = Progress::new("Documenting");
    let mut written: BTreeMap<String, PathBuf> = BTreeMap::new();
    for p in chosen {
        let name = p["name"].as_str().unwrap_or("").to_string();
        let crate_name = p["crate"].as_str().unwrap_or("");
        let path = out.join("cargo/doc").join(format!("{crate_name}.json"));
        let _ = fs::remove_file(&path);
        written.insert(name, path);
    }

    // One run per set of features: Cargo ignores <package>/<feature> for a selected member of a
    // virtual workspace, so each run selects the packages that enable exactly the same features.
    // The lints of the documentation, which a workspace may deny, do not stop the discovery.
    let mut groups: Vec<(Vec<String>, Vec<&Value>)> = Vec::new();
    for p in chosen {
        let pkg_name = p["name"].as_str().unwrap_or("");
        let pkg_feats = p["features"].as_object();
        let pcfg = package_cfg(cfg, pkg_name);
        let enabled: Vec<String> = pcfg
            .features
            .iter()
            .flatten()
            .filter(|f| pkg_feats.is_some_and(|m| m.contains_key(f.as_str())))
            .cloned()
            .collect();
        if let Some((_, group)) = groups.iter_mut().find(|(k, _)| *k == enabled) {
            group.push(p);
        } else {
            groups.push((enabled, vec![p]));
        }
    }

    let mut failed: Option<String> = None;
    let total = groups.len() as f64;
    let cargo_target = out.join("cargo");
    for (done, (enabled, group)) in groups.iter().enumerate() {
        let mut options = Vec::new();
        if laws_module.is_some() {
            options.push("--keep-going".to_string());
        }
        if !enabled.is_empty() {
            options.push("--features".to_string());
            options.push(enabled.join(","));
        }
        let sel: Vec<String> = group
            .iter()
            .map(|p| p["name"].as_str().unwrap_or("").to_string())
            .collect();
        let boot: String = group
            .iter()
            .map(|p| p["crate"].as_str().unwrap_or(""))
            .collect::<Vec<_>>()
            .join(",");
        // With laws_module, a package that does not compile is ours to report (below).
        let (code, output) = {
            let _guard = quietly(laws_module.is_some());
            rustdoc_json(
                root,
                &cargo_target,
                &sel,
                &boot,
                true,
                &options,
                Some(&mut progress),
                (done as f64 / total, (done + 1) as f64 / total),
            )?
        };
        if code != 0 && laws_module.is_none() {
            return Err(LawfulError::failure(
                format!("cargo doc failed with exit status {code}"),
                output,
            ));
        }
        if failed.is_none() && code != 0 {
            failed = Some(output);
        }
    }
    progress.clear();

    let missing: Vec<&Value> = chosen
        .iter()
        .filter(|p| {
            let name = p["name"].as_str().unwrap_or("");
            !written.get(name).is_some_and(|path| path.exists())
        })
        .collect();

    let mut kept: Vec<Value> = chosen.to_vec();
    if !missing.is_empty() {
        let lm = laws_module.unwrap_or(LAWS_MODULE);
        let mut lawful = Vec::new();
        for p in &missing {
            if names_lawful_code(p, lm)? {
                lawful.push(p["name"].as_str().unwrap_or("").to_string());
            }
        }
        if !lawful.is_empty() || missing.len() == chosen.len() {
            show_failure(failed.as_deref().unwrap_or(""));
            let list = if !lawful.is_empty() {
                lawful
            } else {
                missing
                    .iter()
                    .map(|p| p["name"].as_str().unwrap_or("").to_string())
                    .collect()
            };
            return Err(LawfulError::msg(format!(
                "cargo doc failed with cfg(lawful) on {}",
                list.join(", ")
            )));
        }
        let missing_names: Vec<&str> = missing
            .iter()
            .map(|p| p["name"].as_str().unwrap_or(""))
            .collect();
        status_color(
            "Skipped",
            &format!(
                "{}: without a Lawful trait, a contract or a module of laws in the sources, and not compiling with cfg(lawful): the log says why. Select one with -p to require it",
                missing_names.join(", ")
            ),
            "1;33",
        );
        let missing_set: HashSet<&str> = missing_names.into_iter().collect();
        kept.retain(|p| !missing_set.contains(p["name"].as_str().unwrap_or("")));
    }

    if let Some(v) = verb
        && !v.is_empty()
    {
        let names: Vec<&str> = kept
            .iter()
            .map(|p| p["name"].as_str().unwrap_or(""))
            .collect();
        let msg = if names.len() <= 3 {
            names.join(", ")
        } else {
            format!("{} packages", names.len())
        };
        status(v, &msg);
    }
    Ok(kept)
}

/// The provided methods of a trait documented in `doc` that return `bool`, in declaration order.
/// `None` when the trait is defined in another crate, whose items `doc` does not hold.
pub fn trait_laws(doc: &Value, trait_id: &Value) -> Option<Vec<String>> {
    let key = id_key(trait_id)?;
    let trait_item = doc["index"].get(&key)?;
    let mut names = Vec::new();
    for item_id in trait_item
        .pointer("/inner/trait/items")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        let Some(ik) = id_key(item_id) else {
            continue;
        };
        let Some(item) = doc["index"].get(&ik) else {
            continue;
        };
        let Some(function) = item.pointer("/inner/function") else {
            continue;
        };
        if function.get("has_body").and_then(|v| v.as_bool()) == Some(true)
            && is_bool_output(function)
            && let Some(name) = item["name"].as_str()
        {
            names.push(name.to_string());
        }
    }
    Some(names)
}

/// The traits named `Assumed*` that functions documented in `doc` are generic over, directly or
/// as a parent of such a trait: their paths, with their trait laws, which are what a law over
/// them assumes. The trait laws are `None` for a trait of another crate, whose items `doc` does
/// not hold.
pub fn assumed_traits(doc: &Value, functions: &[&Value]) -> BTreeMap<String, Option<Vec<String>>> {
    let mut found: BTreeMap<String, Option<Vec<String>>> = BTreeMap::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut nodes: Vec<&Value> = functions
        .iter()
        .filter_map(|f| f.pointer("/inner/function/generics"))
        .collect();
    while let Some(node) = nodes.pop() {
        if let Some(arr) = node.as_array() {
            nodes.extend(arr.iter());
            continue;
        }
        let Some(obj) = node.as_object() else {
            continue;
        };
        nodes.extend(obj.values());
        let Some(trait_id) = obj
            .get("trait_bound")
            .and_then(|tb| tb.get("trait"))
            .and_then(|t| t.get("id"))
        else {
            continue;
        };
        let Some(tid_key) = id_key(trait_id) else {
            continue;
        };
        if !seen.insert(tid_key.clone()) {
            continue;
        }
        if let Some(bounds) = doc["index"]
            .get(&tid_key)
            .and_then(|t| t.pointer("/inner/trait/bounds"))
        {
            nodes.push(bounds);
        }
        if let Some(known) = doc["paths"].get(&tid_key)
            && known["path"]
                .as_array()
                .and_then(|a| a.last())
                .and_then(|v| v.as_str())
                .is_some_and(|s| s.starts_with("Assumed"))
        {
            found.insert(join_path(&known["path"]), trait_laws(doc, trait_id));
        }
    }
    found
}

/// Find the trait laws of the assumed traits that the laws of `entries` take from other packages
/// of the workspace.
pub fn assume_elsewhere(
    root: &Path,
    out: &Path,
    cfg: &Config,
    metadata: &Value,
    entries: &mut [Value],
) -> Result<()> {
    let mut missing: BTreeSet<String> = BTreeSet::new();
    for entry in entries.iter() {
        for module in entry["laws"].as_array().into_iter().flatten() {
            if let Some(assumes) = module["assumes"].as_object() {
                for (trait_name, found) in assumes {
                    if found.is_null() {
                        missing.insert(trait_name.clone());
                    }
                }
            }
        }
    }
    if missing.is_empty() {
        return Ok(());
    }
    let owners: BTreeMap<String, Value> = packages(metadata, None)?
        .into_iter()
        .filter_map(|p| Some((p["crate"].as_str()?.to_string(), p)))
        .collect();
    let unknown: Vec<&String> = missing
        .iter()
        .filter(|t| !owners.contains_key(t.split("::").next().unwrap_or("")))
        .collect();
    if !unknown.is_empty() {
        let joined = unknown
            .into_iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join(", ");
        return Err(LawfulError::msg(format!(
            "laws assume {joined}: an Assumed trait must be one of the workspace, for its trait laws to be extracted"
        )));
    }
    let crate_names: BTreeSet<&str> = missing
        .iter()
        .map(|t| t.split("::").next().unwrap_or(""))
        .collect();
    let chosen: Vec<&Value> = crate_names.iter().filter_map(|c| owners.get(*c)).collect();
    let mut specs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for p in &chosen {
        let name = p["name"].as_str().unwrap_or("").to_string();
        let feats = p["features"]
            .as_object()
            .map(|m| m.keys().cloned().collect())
            .unwrap_or_default();
        specs.insert(name, feats);
    }
    document_packages(root, out, cfg, &specs)?;

    let mut known: BTreeMap<String, Option<Vec<String>>> = BTreeMap::new();
    for package in &chosen {
        let crate_name = package["crate"].as_str().unwrap_or("");
        let doc: Value = serde_json::from_slice(&fs::read(
            out.join("cargo/doc").join(format!("{crate_name}.json")),
        )?)?;
        if let Some(paths) = doc["paths"].as_object() {
            for (i, p) in paths {
                if p["crate_id"].as_u64() == Some(0) && p["kind"].as_str() == Some("trait") {
                    known.insert(
                        join_path(&p["path"]),
                        trait_laws(&doc, &Value::String(i.clone())),
                    );
                }
            }
        }
    }
    for entry in entries.iter_mut() {
        for module in entry["laws"].as_array_mut().into_iter().flatten() {
            if let Some(assumes) = module["assumes"].as_object_mut() {
                for (t, val) in assumes.iter_mut() {
                    if missing.contains(t)
                        && let Some(laws) = known.get(t)
                    {
                        *val = serde_json::to_value(laws)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// The local, non-blanket implementations of `Lawful*` traits, resolved by the compiler.
pub fn discover(out: &Path, package: &Value) -> Result<Vec<Value>> {
    let crate_name = package["crate"].as_str().unwrap_or("");
    let doc: Value = serde_json::from_slice(&fs::read(
        out.join("cargo/doc").join(format!("{crate_name}.json")),
    )?)?;
    let mut found = Vec::new();
    if let Some(index) = doc["index"].as_object() {
        for item in index.values() {
            let Some(impl_obj) = item.pointer("/inner/impl") else {
                continue;
            };
            if item["crate_id"].as_u64() != Some(0)
                || impl_obj.get("trait").is_none_or(|v| v.is_null())
                || impl_obj.get("blanket_impl").is_some_and(|v| !v.is_null())
                || impl_obj.get("is_synthetic").and_then(|v| v.as_bool()) == Some(true)
            {
                continue;
            }
            let trait_ref = &impl_obj["trait"];
            let trait_name = trait_ref
                .get("id")
                .and_then(id_key)
                .and_then(|k| doc["paths"].get(&k))
                .map(|known| join_path(&known["path"]))
                .unwrap_or_else(|| trait_ref["path"].as_str().unwrap_or("").to_string());
            if !trait_name
                .rsplit("::")
                .next()
                .unwrap_or("")
                .starts_with("Lawful")
            {
                continue;
            }
            let mut overrides: Vec<String> = impl_obj["items"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|i| {
                    let k = id_key(i)?;
                    doc["index"]
                        .get(&k)?
                        .get("name")?
                        .as_str()
                        .map(String::from)
                })
                .collect();
            overrides.sort();
            let mut provided: Vec<String> = impl_obj["provided_trait_methods"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str().map(String::from))
                .collect();
            provided.sort();
            found.push(json!({
                "trait": trait_name,
                "implementation": render(&impl_obj["for"], &doc["paths"]),
                "span": item["span"],
                "overrides": overrides,
                "provided": provided,
                "trait_laws": trait_laws(&doc, &trait_ref["id"]),
            }));
        }
    }
    found.sort_by(|a, b| {
        (
            a["trait"].as_str().unwrap_or(""),
            a["implementation"].as_str().unwrap_or(""),
        )
            .cmp(&(
                b["trait"].as_str().unwrap_or(""),
                b["implementation"].as_str().unwrap_or(""),
            ))
    });
    Ok(found)
}

/// The paths of the contracts of a package: its functions whose name starts with `contract_`, in
/// its modules.
pub fn contract_paths(out: &Path, package: &Value) -> Result<Vec<String>> {
    let crate_name = package["crate"].as_str().unwrap_or("");
    let doc: Value = serde_json::from_slice(&fs::read(
        out.join("cargo/doc").join(format!("{crate_name}.json")),
    )?)?;
    let mut found = Vec::new();

    fn walk(doc: &Value, module_id: &Value, path: &mut Vec<String>, found: &mut Vec<String>) {
        let Some(key) = id_key(module_id) else {
            return;
        };
        let Some(module) = doc["index"].get(&key) else {
            return;
        };
        for child_id in module
            .pointer("/inner/module/items")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let Some(ck) = id_key(child_id) else {
                continue;
            };
            let Some(child) = doc["index"].get(&ck) else {
                continue;
            };
            if child["crate_id"].as_u64() != Some(0) {
                continue;
            }
            let Some(inner) = child.get("inner").and_then(|v| v.as_object()) else {
                continue;
            };
            let Some(name) = child["name"].as_str() else {
                continue;
            };
            if inner.contains_key("module") {
                path.push(name.to_string());
                walk(doc, child_id, path, found);
                path.pop();
            } else if let Some(function) = inner.get("function")
                && name.starts_with("contract_")
                && is_bool_output(function)
            {
                path.push(name.to_string());
                found.push(path.join("::"));
                path.pop();
            }
        }
    }

    let mut path = vec![crate_name.to_string()];
    walk(&doc, &doc["root"], &mut path, &mut found);
    found.sort();
    Ok(found)
}

/// Functional specifications declared via `#[doc = "lawful:spec <mode>"]` (emitted by
/// `#[contract(spec = "full" | "projected" | "none", ...)]`).
pub fn doc_specs(out: &Path, package: &Value) -> Result<Vec<crate::specs::SpecConfig>> {
    let crate_name = package["crate"].as_str().unwrap_or("");
    let cargo_name = package["cargo"].as_str().unwrap_or(crate_name);
    let doc_path = out.join("cargo/doc").join(format!("{crate_name}.json"));
    if !doc_path.is_file() {
        return Ok(Vec::new());
    }
    let doc: Value = serde_json::from_slice(&fs::read(doc_path)?)?;
    let mut found = Vec::new();

    fn walk(
        doc: &Value,
        cargo_name: &str,
        module_id: &Value,
        path: &mut Vec<String>,
        found: &mut Vec<crate::specs::SpecConfig>,
    ) {
        let Some(key) = id_key(module_id) else {
            return;
        };
        let Some(module) = doc["index"].get(&key) else {
            return;
        };
        for child_id in module
            .pointer("/inner/module/items")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let Some(ck) = id_key(child_id) else {
                continue;
            };
            let Some(child) = doc["index"].get(&ck) else {
                continue;
            };
            if child["crate_id"].as_u64() != Some(0) {
                continue;
            }
            let Some(inner) = child.get("inner").and_then(|v| v.as_object()) else {
                continue;
            };
            let Some(name) = child["name"].as_str() else {
                continue;
            };
            if inner.contains_key("module") {
                path.push(name.to_string());
                walk(doc, cargo_name, child_id, path, found);
                path.pop();
            } else if inner.contains_key("function")
                && let Some(docs) = child["docs"].as_str()
            {
                for line in docs.lines().map(str::trim) {
                    if let Some(rest) = line.strip_prefix("lawful:spec ") {
                        let mode = rest.split_whitespace().next().unwrap_or("").trim();
                        if !matches!(mode, "full" | "projected" | "none") {
                            continue;
                        }
                        let base = name.strip_prefix("contract_").unwrap_or(name);
                        let lean_mod = path.join(".");
                        let mut law_name: Option<String> = None;
                        for tok in rest.split_whitespace().skip(1) {
                            if let Some(l) = tok.strip_prefix("law=") {
                                law_name = Some(l.to_string());
                            }
                        }
                        let label = law_name.as_deref().unwrap_or(name);
                        found.push(crate::specs::SpecConfig {
                            id: format!("{cargo_name}::{label}"),
                            package: cargo_name.to_string(),
                            law: law_name.or_else(|| Some(name.to_string())),
                            function: None,
                            module: None,
                            domain: Some(format!("{lean_mod}.{base}_domain")),
                            run: Some(format!("{lean_mod}.{base}_run")),
                            allows: Some(vec![format!("{lean_mod}.{base}_allows")]),
                            guards: None,
                            same: None,
                            same_expr: None,
                            valid_expr: None,
                            trigger: None,
                            unambiguity: mode.to_string(),
                            proofs: std::collections::BTreeMap::new(),
                        });
                    }
                }
            }
        }
    }

    let mut path = vec![crate_name.to_string()];
    walk(&doc, cargo_name, &doc["root"], &mut path, &mut found);
    found.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(found)
}

/// The laws of a package by module: the functions returning `bool` directly in each of its
/// modules whose path ends with `module` (`lawful::laws`), which `#check_laws` requires to be all
/// laws. With the traits that they assume.
pub fn law_modules(out: &Path, package: &Value, module: &str) -> Result<Vec<Value>> {
    let crate_name = package["crate"].as_str().unwrap_or("");
    let doc: Value = serde_json::from_slice(&fs::read(
        out.join("cargo/doc").join(format!("{crate_name}.json")),
    )?)?;
    let suffix: Vec<&str> = module.split("::").collect();
    let mut found = Vec::new();

    fn walk(
        doc: &Value,
        module_id: &Value,
        path: &mut Vec<String>,
        suffix: &[&str],
        found: &mut Vec<Value>,
    ) {
        let Some(key) = id_key(module_id) else {
            return;
        };
        let Some(node) = doc["index"].get(&key) else {
            return;
        };
        let mut functions: Vec<&Value> = Vec::new();
        for child_id in node
            .pointer("/inner/module/items")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let Some(ck) = id_key(child_id) else {
                continue;
            };
            let Some(child) = doc["index"].get(&ck) else {
                continue;
            };
            if child["crate_id"].as_u64() != Some(0) {
                continue;
            }
            let Some(inner) = child.get("inner").and_then(|v| v.as_object()) else {
                continue;
            };
            if inner.contains_key("module") {
                if let Some(name) = child["name"].as_str() {
                    path.push(name.to_string());
                    walk(doc, child_id, path, suffix, found);
                    path.pop();
                }
            } else if let Some(function) = inner.get("function")
                && is_bool_output(function)
            {
                functions.push(child);
            }
        }
        let rel: Vec<&str> = path.iter().skip(1).map(String::as_str).collect();
        if rel.len() >= suffix.len()
            && &rel[rel.len() - suffix.len()..] == suffix
            && !functions.is_empty()
        {
            let mut laws: Vec<String> = functions
                .iter()
                .filter_map(|f| f["name"].as_str().map(String::from))
                .collect();
            laws.sort();
            let assumes = assumed_traits(doc, &functions);
            found.push(json!({
                "module": path.join("::"),
                "laws": laws,
                "assumes": assumes,
            }));
        }
    }

    let mut path = vec![crate_name.to_string()];
    walk(&doc, &doc["root"], &mut path, &suffix, &mut found);
    found.sort_by(|a, b| {
        a["module"]
            .as_str()
            .unwrap_or("")
            .cmp(b["module"].as_str().unwrap_or(""))
    });
    Ok(found)
}

/// `cargo metadata` with the dependencies: their manifests and their dependency edges.
pub fn full_metadata(root: &Path) -> Result<Value> {
    let output = run(
        root,
        &[
            "cargo".into(),
            "metadata".into(),
            "--locked".into(),
            "--format-version".into(),
            "1".into(),
        ],
        true,
        None,
        (0.0, 1.0),
        &[],
    )?;
    Ok(serde_json::from_str(&output)?)
}

/// Private rustdoc JSON of the packages `specs` (`name@version` -> features), workspace members
/// or not.
pub fn document_packages(
    root: &Path,
    out: &Path,
    cfg: &Config,
    specs: &BTreeMap<String, Vec<String>>,
) -> Result<()> {
    if specs.is_empty() {
        return Ok(());
    }
    let mut progress = Progress::new("Documenting");
    let mut enabled = Vec::new();
    for (spec, pkg_feats) in specs {
        let pkg_name = spec.split('@').next().unwrap_or(spec);
        let pcfg = package_cfg(cfg, pkg_name);
        for f in pcfg.features.iter().flatten() {
            if pkg_feats.iter().any(|x| x == f) {
                enabled.push(format!("{pkg_name}/{f}"));
            }
        }
    }
    let selection: Vec<String> = specs.keys().cloned().collect();
    let options = if enabled.is_empty() {
        Vec::new()
    } else {
        vec!["--features".into(), enabled.join(",")]
    };
    let (code, output) = rustdoc_json(
        root,
        &out.join("cargo"),
        &selection,
        "1",
        true,
        &options,
        Some(&mut progress),
        (0.0, 1.0),
    )?;
    progress.clear();
    if code != 0 {
        return Err(LawfulError::failure(
            format!("cargo doc failed with exit status {code}"),
            output,
        ));
    }
    Ok(())
}

/// The shortest path by which other crates name the item: through public modules and public
/// re-exports from the crate root, or else the path of its definition.
pub fn public_path(doc: &Value, item_id: &Value) -> Option<String> {
    let target_key = id_key(item_id)?;
    let root_id = &doc["root"];
    let root_key = id_key(root_id)?;
    let root_name = doc["index"].get(&root_key)?.get("name")?.as_str()?;
    let mut todo: VecDeque<(Value, Vec<String>)> = VecDeque::new();
    todo.push_back((root_id.clone(), vec![root_name.to_string()]));
    let mut seen: HashSet<String> = HashSet::new();

    while let Some((module_id, path)) = todo.pop_front() {
        let Some(mid_key) = id_key(&module_id) else {
            continue;
        };
        if !seen.insert(mid_key.clone()) {
            continue;
        }
        for child_id in doc["index"]
            .get(&mid_key)
            .and_then(|m| m.pointer("/inner/module/items"))
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let Some(cid_key) = id_key(child_id) else {
                continue;
            };
            let Some(child) = doc["index"].get(&cid_key) else {
                continue;
            };
            if child["visibility"].as_str() != Some("public") {
                continue;
            }
            let Some(inner) = child.get("inner").and_then(|v| v.as_object()) else {
                continue;
            };
            if let Some(use_obj) = inner.get("use") {
                let use_id = &use_obj["id"];
                let use_key = id_key(use_id);
                let is_glob = use_obj["is_glob"].as_bool().unwrap_or(false);
                if use_key.as_deref() == Some(target_key.as_str()) && !is_glob {
                    let mut p = path.clone();
                    if let Some(n) = use_obj["name"].as_str() {
                        p.push(n.to_string());
                    }
                    return Some(p.join("::"));
                }
                if let Some(uk) = use_key
                    && let Some(target) = doc["index"].get(&uk)
                    && target.pointer("/inner/module").is_some()
                {
                    let mut next_path = path.clone();
                    if !is_glob && let Some(n) = use_obj["name"].as_str() {
                        next_path.push(n.to_string());
                    }
                    todo.push_back((use_id.clone(), next_path));
                }
            } else if cid_key == target_key {
                let mut p = path.clone();
                if let Some(n) = child["name"].as_str() {
                    p.push(n.to_string());
                }
                return Some(p.join("::"));
            } else if inner.contains_key("module") {
                let mut next_path = path.clone();
                if let Some(n) = child["name"].as_str() {
                    next_path.push(n.to_string());
                }
                todo.push_back((child_id.clone(), next_path));
            }
        }
    }
    doc["paths"]
        .get(&target_key)
        .map(|known| join_path(&known["path"]))
}
