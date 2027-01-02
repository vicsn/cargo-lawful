//! `cargo lawful audit`: the inputs of the report of `audit::report`, and of `audit::reverse`.

use crate::audit::{report, reverse as audit_reverse};
use crate::config::{CONFIG, Config, VERSION, bundle_dir, package_cfg, packages};
use crate::error::{LawfulError, Result};
use crate::lean::{extraction_project, lean_name, lean_report, model_file, project};
use crate::models::{describe_models, locked_versions, models_root};
use crate::rustdoc::{public_docs, reached_libs};
use crate::specs::{
    evaluate_spec_results, generate_lean_check_file, parse_lean_check_output, resolve_spec,
};
use crate::store::save;
use crate::term::{attempt, run, show_failure, status, status_color};
use regex::Regex;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

/// The kinds of rows that the checker prints for an audit.
pub const ROWS: &[&str] = &[
    "fn",
    "type",
    "assumed_trait",
    "external",
    "opaque_type",
    "opaque_fn",
];

#[derive(Debug, Clone, Default)]
pub struct AuditOptions {
    pub law: Option<String>,
    pub format: String,
    pub json: bool,
    pub output: Option<PathBuf>,
    pub reverse: bool,
    pub only: String,
    pub spec: bool,
}

/// The rows of what the checker prints, as text: all of them, or those of one law. The files
/// of models are named as the reports name them.
pub fn audit_rows(data: &str, models: &HashSet<String>, law: Option<&str>) -> String {
    let mut kept = String::new();
    for line in data.lines() {
        let mut fields: Vec<String> = line.split('\t').map(String::from).collect();
        if fields.is_empty()
            || !ROWS.contains(&fields[0].as_str())
            || law.is_some_and(|l| fields.get(1).map(String::as_str) != Some(l))
        {
            continue;
        }
        if matches!(fields[0].as_str(), "fn" | "type") && fields.len() == 8 {
            fields[4] = model_file(models, &fields[3], &fields[4]);
        }
        kept.push_str(&fields.join("\t"));
        kept.push('\n');
    }
    kept
}

/// Trace what the laws of an entry depend on, one TSV file per module of laws, and what the
/// trait laws of its implementations do, unless one law is asked for. Returns the files, and the
/// crates that the laws reach.
pub fn entry_traces(
    lean: &Path,
    dest: &Path,
    entry: &Value,
    models: &HashSet<String>,
    law: Option<&str>,
) -> Result<(Vec<Value>, BTreeSet<String>)> {
    let mut traces = Vec::new();
    let mut reached = BTreeSet::new();
    let only = law.map(|l| l.rsplit("::").next().unwrap_or(l));
    let lib = entry["lib"].as_str().unwrap_or("");
    let pkg_name = entry["package"].as_str().unwrap_or("");
    let crate_name = entry["crate"].as_str().unwrap_or("");

    for module in entry
        .get("laws")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        let name = module["module"].as_str().unwrap_or("");
        let ns = lean_name(name);
        let data = lean_report(lean, lib, "Audit", &format!("#law_audit {ns}"))?;
        if let Some(only_law) = only {
            let has_law = module
                .get("laws")
                .and_then(|v| v.as_array())
                .is_some_and(|arr| arr.iter().any(|v| v.as_str() == Some(only_law)));
            if !has_law {
                continue;
            }
        }
        let rows = audit_rows(&data, models, only);
        let path = dest.join(format!("{pkg_name}.{ns}.tsv"));
        fs::write(&path, &rows)?;
        for row in rows.lines() {
            let fields: Vec<&str> = row.split('\t').collect();
            if matches!(fields.first().copied(), Some("fn" | "type"))
                && fields.len() == 8
                && let Some(cr) = fields[3].split("::").next()
            {
                reached.insert(cr.to_string());
            }
        }
        traces.push(json!({
            "kind": "law",
            "module": name,
            "path": path.to_string_lossy(),
        }));
    }

    let has_impls = entry
        .get("impls")
        .and_then(|v| v.as_array())
        .is_some_and(|a| !a.is_empty());
    if has_impls && law.is_none() {
        let data = lean_report(
            lean,
            lib,
            "Audit",
            &format!("#lawful_impl_audit {crate_name}"),
        )?;
        let path = dest.join(format!("{pkg_name}.impls.tsv"));
        fs::write(&path, audit_rows(&data, models, None))?;
        traces.push(json!({
            "kind": "trait_law",
            "module": crate_name,
            "path": path.to_string_lossy(),
        }));
    }

    Ok((traces, reached))
}

/// What the report reads of one entry: its options, its translation, and its traces.
pub fn entry_record(out: &Path, cfg: &Config, entry: &Value, traces: Vec<Value>) -> Value {
    let pkg_name = entry["package"].as_str().unwrap_or("");
    let crate_name = entry["crate"].as_str().unwrap_or("");
    let options = package_cfg(cfg, pkg_name);
    let mut llbc = out.join("llbc").join(format!("{pkg_name}.llbc"));
    if !llbc.is_file() {
        llbc = out.join(format!("{crate_name}.llbc"));
    }
    let part = pkg_name
        .split_once('.')
        .map(|(_, p)| p)
        .filter(|p| !p.is_empty());
    json!({
        "entry": pkg_name,
        "part": part,
        "lib": entry["lib"],
        "charon": options.charon,
        "aeneas": options.aeneas,
        "silence_tracing": options.silence,
        "llbc": if llbc.is_file() { Some(llbc.to_string_lossy().into_owned()) } else { None },
        "contracts": entry.get("contracts").cloned().unwrap_or_else(|| json!([])),
        "traces": traces,
    })
}

/// The model directories of `lawful.toml`, each with the versions of its crates: those that
/// `Cargo.lock` locks, and those that the model says it covers.
pub fn model_sources(root: &Path, cfg: &Config) -> Result<Vec<Value>> {
    let locked = if root.join("Cargo.lock").is_file() {
        locked_versions(root)?
    } else {
        BTreeMap::new()
    };
    let mut sources = Vec::new();
    for source in cfg.models.iter().flatten() {
        let base = models_root(root, source)?;
        let mut versions = Map::new();
        for cr in &source.crates {
            let manifest = base.join(cr).join("Cargo.toml");
            let mut covered: Option<String> = None;
            if manifest.is_file() {
                let text = fs::read_to_string(&manifest)?;
                let tbl: toml::Table = toml::from_str(&text)?;
                covered = tbl
                    .get("package")
                    .and_then(|v| v.as_table())
                    .and_then(|t| t.get("metadata"))
                    .and_then(|v| v.as_table())
                    .and_then(|t| t.get("model"))
                    .and_then(|v| v.as_table())
                    .and_then(|t| t.get("versions"))
                    .and_then(|v| v.as_str())
                    .map(String::from);
            }
            versions.insert(
                cr.clone(),
                json!({
                    "locked": locked.get(cr).cloned().unwrap_or_default(),
                    "requirement": covered,
                }),
            );
        }
        sources.push(json!({
            "source": describe_models(source),
            "crates": source.crates,
            "versions": versions,
        }));
    }
    Ok(sources)
}

/// The crates of the workspace, by the names that Rust paths give them: what an assumption
/// about target code is about.
pub fn workspace_crates(metadata: &Value) -> Vec<String> {
    let members: HashSet<&str> = metadata["workspace_members"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect();
    let mut crates = BTreeSet::new();
    for pkg in metadata["packages"].as_array().into_iter().flatten() {
        let id = pkg["id"].as_str().unwrap_or("");
        if !members.contains(id) {
            continue;
        }
        for target in pkg["targets"].as_array().into_iter().flatten() {
            let is_lib = target["kind"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|k| k.as_str())
                .any(|k| matches!(k, "lib" | "rlib" | "proc-macro"));
            if is_lib && let Some(name) = target["name"].as_str() {
                crates.insert(name.replace('-', "_"));
            }
        }
    }
    crates.into_iter().collect()
}

/// The commit of the workspace, if Git knows one.
pub fn revision(root: &Path) -> Option<String> {
    let args: Vec<String> = ["git", "rev-parse", "HEAD"]
        .into_iter()
        .map(String::from)
        .collect();
    run(root, &args, true, None, (0.0, 1.0), &[])
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
}

/// Report, for each package, the public functions that reach what its laws cover, from the
/// call graph that Dylint writes. `traces` holds the files of the traces of each entry.
pub fn reverse(
    root: &Path,
    dest: &Path,
    metadata: &Value,
    entries: &[Value],
    traces: &BTreeMap<String, Vec<PathBuf>>,
    only: &str,
) -> Result<()> {
    let selected: Vec<String> = entries
        .iter()
        .filter_map(|e| e["cargo"].as_str().map(String::from))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let libs = packages(metadata, Some(&selected))?;
    let rustdoc = public_docs(root, &dest.join("cargo"), &libs)?;

    let mut failed = false;
    let callgraph_dir = bundle_dir().join("audit").join("callgraph");
    let dylint_target_root = dest.join("dylint").join("dylint").join("target");
    let dylint_dir = dest.join("dylint");

    for entry in entries {
        let crate_name = entry["crate"].as_str().unwrap_or("");
        let cargo_name = entry["cargo"].as_str().unwrap_or("");
        let pkg_name = entry["package"].as_str().unwrap_or("");
        let graph = dest.join(format!("{crate_name}.json"));

        // Dylint nests a Cargo target directory per toolchain. Invalidate only this
        // package so a cached cargo check cannot silently skip writing the graph.
        if dylint_target_root.is_dir() {
            for target_entry in fs::read_dir(&dylint_target_root)? {
                let target_entry = target_entry?;
                if target_entry.file_type()?.is_dir() {
                    let target_path = target_entry.path();
                    let args: Vec<String> = vec![
                        "cargo".into(),
                        "clean".into(),
                        "-p".into(),
                        cargo_name.into(),
                        "--target-dir".into(),
                        target_path.to_string_lossy().into_owned(),
                    ];
                    run(root, &args, false, None, (0.0, 1.0), &[])?;
                }
            }
        }
        if graph.exists() {
            fs::remove_file(&graph)?;
        }

        let dylint_args: Vec<String> = vec![
            "cargo".into(),
            "dylint".into(),
            "--path".into(),
            callgraph_dir.to_string_lossy().into_owned(),
            "--".into(),
            "-p".into(),
            cargo_name.into(),
            "--lib".into(),
        ];
        let dest_str = dest.to_string_lossy().into_owned();
        let dylint_str = dylint_dir.to_string_lossy().into_owned();
        run(
            root,
            &dylint_args,
            false,
            None,
            (0.0, 1.0),
            &[
                ("LAW_CALLGRAPH_OUT", dest_str.as_str()),
                ("CARGO_TARGET_DIR", dylint_str.as_str()),
            ],
        )?;

        if !graph.is_file() {
            return Err(LawfulError::msg(format!(
                "Dylint did not write {}",
                graph.display()
            )));
        }

        {
            let mut stdout = std::io::stdout().lock();
            let _ = writeln!(stdout, "## {pkg_name}");
            let _ = stdout.flush();
        }

        let Some(rustdoc_path) = rustdoc.get(crate_name) else {
            return Err(LawfulError::msg(format!(
                "missing rustdoc JSON for crate {crate_name}"
            )));
        };
        let law_tsvs = traces.get(pkg_name).map(Vec::as_slice).unwrap_or(&[]);
        let json_out = dest.join(format!("reverse-{crate_name}.json"));
        if let Err(err) = audit_reverse::run_reverse(
            crate_name,
            rustdoc_path,
            &graph,
            law_tsvs,
            only,
            Some(&json_out),
        ) {
            eprintln!("reverse report error for {pkg_name}: {err}");
            failed = true;
        }
    }

    if failed {
        return Err(LawfulError::msg("the reverse report failed"));
    }
    Ok(())
}

fn read_lean_models(root: &Path) -> Option<String> {
    let path = root.join(CONFIG);
    let text = fs::read_to_string(path).ok()?;
    let raw: toml::Table = toml::from_str(&text).ok()?;
    raw.get("lean-models")
        .and_then(|v| v.as_str())
        .map(String::from)
}

/// Export a trusted-code audit report for the selected packages from the current extraction,
/// or with `reverse` the report of the public functions that reach what the laws cover.
pub fn audit(
    root: &Path,
    out: &Path,
    cfg: &Config,
    metadata: &Value,
    result: &Value,
    opts: &AuditOptions,
) -> Result<()> {
    let entries: Vec<Value> = result["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|e| {
            let has_laws = e
                .get("laws")
                .and_then(|v| v.as_array())
                .is_some_and(|a| !a.is_empty());
            let has_impls = e
                .get("impls")
                .and_then(|v| v.as_array())
                .is_some_and(|a| !a.is_empty());
            let has_contracts = e
                .get("contracts")
                .and_then(|v| v.as_array())
                .is_some_and(|a| !a.is_empty());
            has_laws || ((has_impls || has_contracts) && !opts.reverse)
        })
        .cloned()
        .collect();

    if entries.is_empty() {
        return Err(LawfulError::msg(
            "audit needs an Aeneas extraction with laws or lawful implementations",
        ));
    }

    let dest = out.join("audit");
    fs::create_dir_all(&dest)?;
    let lean = extraction_project(root, out, cfg, &entries)?;
    let models: HashSet<String> = cfg
        .models
        .iter()
        .flatten()
        .flat_map(|s| s.crates.iter().map(|c| c.replace('-', "_")))
        .collect();

    let mut cargo_order: Vec<String> = Vec::new();
    let mut by_cargo: HashMap<String, Value> = HashMap::new();
    let mut reached: BTreeSet<String> = BTreeSet::new();
    let mut of_laws: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();

    for entry in &entries {
        let (traces, crates) = entry_traces(&lean, &dest, entry, &models, opts.law.as_deref())?;
        reached.extend(crates);
        let pkg_name = entry["package"].as_str().unwrap_or("").to_string();
        let law_paths: Vec<PathBuf> = traces
            .iter()
            .filter(|t| t["kind"].as_str() == Some("law"))
            .filter_map(|t| t["path"].as_str().map(PathBuf::from))
            .collect();
        of_laws.insert(pkg_name, law_paths);

        let cargo_name = entry["cargo"].as_str().unwrap_or("").to_string();
        if !by_cargo.contains_key(&cargo_name) {
            cargo_order.push(cargo_name.clone());
            by_cargo.insert(
                cargo_name.clone(),
                json!({
                    "package": cargo_name,
                    "crate": entry["crate"],
                    "entries": [],
                }),
            );
        }
        let rec = entry_record(out, cfg, entry, traces);
        by_cargo
            .get_mut(&cargo_name)
            .unwrap()
            .get_mut("entries")
            .and_then(|v| v.as_array_mut())
            .unwrap()
            .push(rec);
    }

    if opts.reverse {
        return reverse(root, &dest, metadata, &entries, &of_laws, &opts.only);
    }

    let mut spec_errors: Vec<String> = Vec::new();
    if opts.spec {
        let proof_lean = project(root, out, cfg, &entries)?;
        let sorry_or_err = Regex::new(r"(?m)declaration uses .sorry|^error:").unwrap();
        for entry in &entries {
            let cargo_name = entry["cargo"].as_str().unwrap_or("");
            let mut combined_specs = crate::rustdoc::doc_specs(out, entry)?;
            let mut seen_ids: HashSet<String> =
                combined_specs.iter().map(|s| s.id.clone()).collect();
            if let Some(pkg_tbl) = cfg.package.get(cargo_name) {
                for sp in &pkg_tbl.spec {
                    if seen_ids.contains(&sp.id) {
                        combined_specs.retain(|existing| existing.id != sp.id);
                    }
                    seen_ids.insert(sp.id.clone());
                    combined_specs.push(sp.clone());
                }
            }
            if combined_specs.is_empty() {
                continue;
            }
            let lib = entry["lib"].as_str().unwrap_or("");
            let pkg_name = entry["package"].as_str().unwrap_or("");
            let traces_for_pkg = of_laws.get(pkg_name).map(Vec::as_slice).unwrap_or(&[]);
            let mut resolved_specs = Vec::with_capacity(combined_specs.len());
            for sp in &combined_specs {
                resolved_specs.push(resolve_spec(sp, lib, traces_for_pkg)?);
            }

            let mut build_args: Vec<String> =
                vec!["lake".into(), "build".into(), "LawfulCheck.Spec".into()];
            let mut seen_mods = BTreeSet::new();
            for sp in &resolved_specs {
                if seen_mods.insert(sp.module.clone()) {
                    build_args.push(sp.module.clone());
                }
            }
            let (bcode, bout) = attempt(&proof_lean, &build_args, None, (0.0, 1.0), &[])?;
            if bcode != 0 {
                show_failure(&bout);
                return Err(LawfulError::msg(format!(
                    "building spec proofs failed for {pkg_name}"
                )));
            }

            let driver_name = format!("SpecCheck_{lib}.lean");
            let driver = proof_lean.join(&driver_name);
            fs::write(&driver, generate_lean_check_file(lib, &resolved_specs))?;
            let lean_args = vec!["lake".into(), "lean".into(), driver_name];
            let res = attempt(&proof_lean, &lean_args, None, (0.0, 1.0), &[]);
            let _ = fs::remove_file(&driver);
            let (lcode, lout) = res?;
            if lcode != 0 || sorry_or_err.is_match(&lout) {
                show_failure(&lout);
                return Err(LawfulError::msg(format!(
                    "spec obligation check failed for {pkg_name}"
                )));
            }

            let (checks, deps) = parse_lean_check_output(&lout);
            let (summaries, errs) = evaluate_spec_results(&resolved_specs, &checks, &deps);
            for err in &errs {
                status_color("SpecFailed", err, "1;31");
            }
            for s in &summaries {
                if s.get("verified").and_then(|v| v.as_bool()) == Some(true) {
                    let sid = s.get("id").and_then(|v| v.as_str()).unwrap_or("");
                    let mode = s.get("unambiguity").and_then(|v| v.as_str()).unwrap_or("");
                    let cnt = s.get("proved_count").and_then(|v| v.as_u64()).unwrap_or(0);
                    status("SpecProved", &format!("{sid} ({mode} spec, {cnt}/5 checks proved)"));
                }
            }
            if let Some(pkg_obj) = by_cargo.get_mut(cargo_name).and_then(|v| v.as_object_mut()) {
                let arr = pkg_obj
                    .entry("specs")
                    .or_insert_with(|| Value::Array(Vec::new()));
                if let Some(a) = arr.as_array_mut() {
                    a.extend(summaries);
                }
            }
            spec_errors.extend(errs);
        }
    }

    // The public documentation says how each law is linked to production.
    let mut rustdoc: Vec<String> = Vec::new();
    let any_laws = entries.iter().any(|e| {
        e.get("laws")
            .and_then(|v| v.as_array())
            .is_some_and(|a| !a.is_empty())
    });
    if any_laws {
        let libs = reached_libs(metadata, cfg, &entries, &reached)?;
        let docs = public_docs(root, &dest.join("cargo"), &libs)?;
        rustdoc = docs
            .into_values()
            .map(|p| p.to_string_lossy().into_owned())
            .collect();
    }

    let packages_list: Vec<Value> = cargo_order
        .into_iter()
        .filter_map(|c| by_cargo.remove(&c))
        .collect();

    let cfg_path = root.join(CONFIG);
    let derived_path = out.join("derived.json");
    let manifest = json!({
        "workspace_root": root.to_string_lossy(),
        "workspace_crates": workspace_crates(metadata),
        "git_rev": revision(root),
        "cargo_lawful_version": VERSION,
        "release": cfg.release,
        "proved": result.get("proved").and_then(|v| v.as_bool()).unwrap_or(false),
        "spec_checked": opts.spec,
        "lean_models": read_lean_models(root),
        "lint_diff_baseline": cfg.lint.diff.as_ref().map(|d| d.baseline.as_str()),
        "models": model_sources(root, cfg)?,
        "config_path": if cfg_path.is_file() { Some(cfg_path.to_string_lossy().into_owned()) } else { None },
        "derived_path": if derived_path.is_file() { Some(derived_path.to_string_lossy().into_owned()) } else { None },
        "rustdoc": rustdoc,
        "packages": packages_list,
    });

    let inputs = dest.join("input.json");
    save(&inputs, &manifest)?;

    let fmt = if opts.json {
        "json"
    } else if opts.format.is_empty() {
        "md"
    } else {
        opts.format.as_str()
    };
    if fmt == "pdf" && opts.output.is_none() {
        return Err(LawfulError::msg(
            "--format pdf needs --output: a PDF is not written to the terminal",
        ));
    }

    // A report of one law knows the links of that law alone.
    let links_path = if opts.law.is_none() {
        Some(dest.join("links.tsv"))
    } else {
        None
    };

    report::write_report(
        &manifest,
        fmt,
        opts.output.as_deref(),
        links_path.as_deref(),
    )?;
    if !spec_errors.is_empty() {
        return Err(LawfulError::msg(format!(
            "functional spec check failed: {}",
            spec_errors.join("; ")
        )));
    }
    Ok(())
}
