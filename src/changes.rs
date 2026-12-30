//! cargo lawful impact and probe: what a change touches, and whether one function extracts.

use crate::assumptions::tier_of;
use crate::config::{CONFIG, Config, PROBE, camel, packages};
use crate::derive::{derive_and_extract, opaque_functions};
use crate::error::{LawfulError, Result};
use crate::lint::diff::{Function, list_functions};
use crate::patterns::{
    hints, name_pattern, pattern_elements, pattern_matches, shared_options, span_of,
};
use crate::rustdoc::document;
use crate::store::{load, save};
use crate::term::{run, status, status_color};
use regex::Regex;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;
use std::process::Command;

pub fn production_functions(
    directory: &Path,
    paths: &[String],
    cfg: Option<&Config>,
) -> BTreeMap<String, Vec<Function>> {
    if paths.is_empty() {
        return BTreeMap::new();
    }
    let ignored: Vec<String> = cfg
        .and_then(|c| c.lint.diff.as_ref())
        .map(|d| d.ignored_features.clone())
        .unwrap_or_default();
    let listed = list_functions(directory, paths, &ignored);
    for (path, err) in &listed.parse_errors {
        status_color("Skipped", &format!("cannot parse {path}: {err}"), "1;33");
    }
    listed.functions
}

pub fn changed_lines(
    root: &Path,
    base: &str,
    head: Option<&str>,
) -> Result<BTreeMap<String, Vec<(usize, usize, bool)>>> {
    let mut args: Vec<String> = [
        "git",
        "diff",
        "--no-renames",
        "--no-ext-diff",
        "--unified=0",
        "--relative",
        base,
    ]
    .into_iter()
    .map(String::from)
    .collect();
    if let Some(h) = head {
        args.push(h.to_string());
    }
    args.push("--".into());
    args.push("*.rs".into());
    let text = run(root, &args, true, None, (0.0, 1.0), &[])?;
    let hunk_re = Regex::new(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@").unwrap();
    let mut changed: BTreeMap<String, Vec<(usize, usize, bool)>> = BTreeMap::new();
    let mut current_path: Option<String> = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("+++ ") {
            current_path = rest.strip_prefix("b/").map(String::from);
        } else if let (Some(path), Some(caps)) = (&current_path, hunk_re.captures(line)) {
            let start: usize = caps[1].parse().unwrap_or(1);
            let count: usize = caps
                .get(2)
                .and_then(|m| m.as_str().parse().ok())
                .unwrap_or(1);
            let range = if count > 0 {
                (start, start + count - 1, true)
            } else {
                (start, start + 1, false)
            };
            changed.entry(path.clone()).or_default().push(range);
        }
    }
    if head.is_none() {
        let untracked_args: Vec<String> = [
            "git",
            "ls-files",
            "--others",
            "--exclude-standard",
            "--",
            "*.rs",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let untracked = run(root, &untracked_args, true, None, (0.0, 1.0), &[])?;
        for path in untracked.lines() {
            if !path.is_empty() {
                changed.insert(path.to_string(), vec![(1, usize::MAX, true)]);
            }
        }
    }
    Ok(changed)
}

struct TraceRow {
    module: String,
    law: String,
    rust: String,
    file: String,
    start: usize,
    stop: usize,
}

fn read_traces(out: &Path) -> Result<(Vec<TraceRow>, BTreeMap<(String, String), String>)> {
    let mut rows = Vec::new();
    let mut links = BTreeMap::new();
    let audit_dir = out.join("audit");
    if !audit_dir.is_dir() {
        return Ok((rows, links));
    }
    let mut tsvs: Vec<_> = fs::read_dir(&audit_dir)?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("tsv"))
        .collect();
    tsvs.sort();
    for path in tsvs {
        let content = fs::read_to_string(&path)?;
        if path.file_name().and_then(|n| n.to_str()) == Some("links.tsv") {
            for line in content.lines() {
                let mut parts = line.splitn(3, '\t');
                if let (Some(a), Some(b), Some(c)) = (parts.next(), parts.next(), parts.next()) {
                    links.insert((a.to_string(), b.to_string()), c.to_string());
                }
            }
            continue;
        }
        let mut found = Vec::new();
        let mut modules: BTreeMap<String, String> = BTreeMap::new();
        for line in content.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() == 8
                && matches!(fields[0], "fn" | "type")
                && fields[5].chars().all(|c| c.is_ascii_digit())
                && !fields[5].is_empty()
                && fields[6].chars().all(|c| c.is_ascii_digit())
                && !fields[6].is_empty()
            {
                let law = fields[1];
                let lean = fields[2];
                let rust = fields[3];
                let file = fields[4];
                let start: usize = fields[5].parse().unwrap_or(0);
                let stop: usize = fields[6].parse().unwrap_or(0);
                let suffix = format!(".{law}");
                if let Some(prefix) = lean.strip_suffix(&suffix) {
                    modules.insert(law.to_string(), prefix.replace('.', "::"));
                }
                found.push((
                    law.to_string(),
                    rust.to_string(),
                    file.to_string(),
                    start,
                    stop,
                ));
            }
        }
        for (law, rust, file, start, stop) in found {
            if let Some(module) = modules.get(&law) {
                rows.push(TraceRow {
                    module: module.clone(),
                    law,
                    rust,
                    file,
                    start,
                    stop,
                });
            }
        }
    }
    Ok((rows, links))
}

fn reaching(
    function: &Function,
    path: &str,
    rows: &[TraceRow],
    exact: bool,
) -> Vec<(String, String)> {
    let simple = function.name.rsplit("::").next().unwrap_or(&function.name);
    let owner_re = Regex::new(r"^<?(\w+)").unwrap();
    let owner = if function.kind == "method" {
        owner_re
            .captures(&function.name)
            .map(|c| c[1].to_string())
            .unwrap_or_default()
    } else {
        String::new()
    };
    let mut found = BTreeSet::new();
    for row in rows {
        if row.file != path {
            continue;
        }
        let hit = if exact {
            row.start <= function.lines.1 && function.lines.0 <= row.stop
        } else {
            row.rust.rsplit("::").next() == Some(simple) && row.rust.contains(&owner)
        };
        if hit {
            found.insert((row.module.clone(), row.law.clone()));
        }
    }
    found.into_iter().collect()
}

pub fn changed_functions(
    root: &Path,
    out: &Path,
    cfg: Option<&Config>,
    revisions: &str,
    current: bool,
) -> Result<Value> {
    let (base, head) = match revisions.split_once("..") {
        Some((b, h)) => (b, if h.is_empty() { None } else { Some(h) }),
        None => (revisions, None),
    };
    let changed = changed_lines(root, base, head)?;
    let changed_paths: Vec<String> = changed.keys().cloned().collect();

    let checkout = |revision: &str, dir: &Path| -> Result<()> {
        for path in &changed_paths {
            let out_git = Command::new("git")
                .args(["show", &format!("{revision}:./{path}")])
                .current_dir(root)
                .output()?;
            if out_git.status.success() {
                let dst = dir.join(path);
                if let Some(p) = dst.parent() {
                    fs::create_dir_all(p)?;
                }
                fs::write(&dst, &out_git.stdout)?;
            }
        }
        Ok(())
    };

    fs::create_dir_all(out)?;
    let before_dir = tempfile::tempdir_in(out)?;
    let after_dir = tempfile::tempdir_in(out)?;
    let listed = if let Some(h) = head {
        checkout(h, after_dir.path())?;
        production_functions(after_dir.path(), &changed_paths, cfg)
    } else {
        production_functions(root, &changed_paths, cfg)
    };
    checkout(base, before_dir.path())?;
    let before = production_functions(before_dir.path(), &changed_paths, cfg);

    let mut old: HashSet<(String, Vec<String>, String, u64)> = HashSet::new();
    for (path, fns) in &before {
        for f in fns {
            old.insert((path.clone(), f.modules.clone(), f.name.clone(), f.digest));
        }
    }
    let mut kept: HashSet<(String, Vec<String>, String)> = HashSet::new();
    for (path, fns) in &listed {
        for f in fns {
            kept.insert((path.clone(), f.modules.clone(), f.name.clone()));
        }
    }
    let mut removed_set = BTreeSet::new();
    for (path, fns) in &before {
        for f in fns {
            if !kept.contains(&(path.clone(), f.modules.clone(), f.name.clone())) {
                removed_set.insert(format!("{} of {path}", f.name));
            }
        }
    }
    let removed: Vec<String> = removed_set.into_iter().collect();

    let (rows, links) = read_traces(out)?;
    let exact = current && head.is_none();
    let refinements = cfg
        .map(|c| c.coverage.refinements.as_slice())
        .unwrap_or(&[]);

    let mut report = Vec::new();
    let mut comments = 0usize;
    for path in &changed_paths {
        let Some(fns) = listed.get(path) else {
            continue;
        };
        let ranges = &changed[path];
        for f in fns {
            let touched: Vec<bool> = ranges
                .iter()
                .filter(|(s, e, _)| *s <= f.lines.1 && f.lines.0 <= *e)
                .map(|(_, _, added)| *added)
                .collect();
            if touched.is_empty() {
                continue;
            }
            if old.contains(&(path.clone(), f.modules.clone(), f.name.clone(), f.digest)) {
                if touched.iter().any(|a| *a) {
                    comments += 1;
                }
                continue;
            }
            let laws = reaching(f, path, &rows, exact);
            let mut through = serde_json::Map::new();
            for r in refinements {
                if laws.iter().any(|(m, c)| m == &r.module && c == &r.law) {
                    let mark = format!("(`{}`)", r.law);
                    let mut deps: Vec<String> = links
                        .iter()
                        .filter(|((m, _), link)| m == &r.module && link.contains(&mark))
                        .map(|((_, c), _)| c.clone())
                        .collect();
                    deps.sort();
                    through.insert(r.law.clone(), json!(deps));
                }
            }
            let law_objs: Vec<Value> = laws
                .iter()
                .map(|(m, c)| {
                    json!({
                        "module": m,
                        "law": c,
                        "link": links.get(&(m.clone(), c.clone())).cloned().unwrap_or_default(),
                    })
                })
                .collect();
            report.push(json!({
                "function": f.name,
                "file": path,
                "lines": [f.lines.0, f.lines.1],
                "is_async": f.is_async,
                "laws": law_objs,
                "through": Value::Object(through),
            }));
        }
    }

    let other_files: Vec<String> = changed_paths
        .iter()
        .filter(|p| !listed.contains_key(*p))
        .cloned()
        .collect();

    Ok(json!({
        "base": base,
        "head": head,
        "traces": if exact { "current" } else if !rows.is_empty() { "stale" } else { "none" },
        "functions": report,
        "only_comments": comments,
        "removed": removed,
        "other_files": other_files,
    }))
}

pub fn impact(
    root: &Path,
    out: &Path,
    cfg: Option<&Config>,
    revisions: &str,
    current: bool,
    as_json: bool,
) -> Result<()> {
    let found = changed_functions(root, out, cfg, revisions, current)?;
    if as_json {
        println!("{}", serde_json::to_string_pretty(&found)?);
        return Ok(());
    }
    let base = found["base"].as_str().unwrap_or("");
    let head = found["head"].as_str();
    let report = found["functions"].as_array().cloned().unwrap_or_default();
    let comments = found["only_comments"].as_u64().unwrap_or(0);
    let removed: Vec<&str> = found["removed"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect();
    let outside: Vec<&str> = found["other_files"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect();
    let traces = found["traces"].as_str().unwrap_or("none");
    let rows = traces != "none";
    let exact = traces == "current";
    let reached: Vec<&Value> = report
        .iter()
        .filter(|r| !r["laws"].as_array().is_none_or(|a| a.is_empty()))
        .collect();
    let unreached: Vec<&Value> = report
        .iter()
        .filter(|r| r["laws"].as_array().is_none_or(|a| a.is_empty()))
        .collect();
    let file_count: BTreeSet<&str> = report.iter().filter_map(|r| r["file"].as_str()).collect();
    let comment_note = if comments > 0 {
        format!(" ({comments} more only in comments)")
    } else {
        String::new()
    };
    println!(
        "{} production functions differ between {base} and {}, in {} files{comment_note}",
        report.len(),
        head.unwrap_or("the working tree"),
        file_count.len()
    );
    if !rows {
        println!(
            "No traces of laws: run cargo lawful check and cargo lawful audit to learn which laws reach them."
        );
    } else if !exact {
        println!(
            "The traces of laws are not of this source: functions are matched by name. Run cargo lawful check and cargo lawful audit for the lines."
        );
    }

    let where_of = |r: &Value| {
        format!(
            "{}:{}-{}",
            r["file"].as_str().unwrap_or(""),
            r["lines"][0].as_u64().unwrap_or(0),
            r["lines"][1].as_u64().unwrap_or(0)
        )
    };

    if !reached.is_empty() {
        println!(
            "\nReached by laws (prove these again, and see whether their statements still say enough):"
        );
    }
    for r in &reached {
        println!(
            "  {}  {}",
            r["function"].as_str().unwrap_or(""),
            where_of(r)
        );
        let laws = r["laws"].as_array().unwrap();
        let modules: BTreeSet<&str> = laws.iter().filter_map(|c| c["module"].as_str()).collect();
        for m in modules {
            let names: Vec<&str> = laws
                .iter()
                .filter(|c| c["module"].as_str() == Some(m))
                .filter_map(|c| c["law"].as_str())
                .collect();
            let s = if names.len() != 1 { "s" } else { "" };
            let r_s = if names.len() == 1 { "s" } else { "" };
            println!(
                "    {} law{s} of {m} run{r_s} it: {}",
                names.len(),
                names.join(", ")
            );
        }
        if let Some(through) = r["through"].as_object() {
            for (law, deps) in through {
                let d: Vec<&str> = deps
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|v| v.as_str())
                    .collect();
                if !d.is_empty() {
                    println!(
                        "    {} more rely on it through the refinement {law}: {}",
                        d.len(),
                        d.join(", ")
                    );
                }
            }
        }
    }
    if !unreached.is_empty() {
        println!(
            "\nReached by no law (candidates for a new law: cargo lawful probe <file>:<line> tells whether one extracts):"
        );
    }
    for r in &unreached {
        let async_tag = if r["is_async"].as_bool().unwrap_or(false) {
            "  async"
        } else {
            ""
        };
        println!(
            "  {}  {}{async_tag}",
            r["function"].as_str().unwrap_or(""),
            where_of(r)
        );
    }
    if !removed.is_empty() {
        println!(
            "\nNo longer there (a law or a model that named one is out of date): {}",
            removed.join(", ")
        );
    }
    if !outside.is_empty() {
        println!(
            "\nOther Rust files that differ (lawful modules, tests, or without a function that differs): {}",
            outside.join(", ")
        );
    }
    Ok(())
}

struct ProbeFn {
    name: String,
    start: usize,
    end: usize,
    is_async: bool,
    kind: &'static str,
    modules: Vec<String>,
    file: String,
    last: String,
}

fn probe_pattern(
    root: &Path,
    out: &Path,
    cfg: &Config,
    metadata: &Value,
    target: &str,
    selected: Option<&[String]>,
) -> Result<(Value, String, Option<ProbeFn>)> {
    let libs = packages(metadata, None)?;
    let re = Regex::new(r"^(.+\.rs):(\d+)$").unwrap();
    let Some(caps) = re.captures(target) else {
        let Some(sel) = selected else {
            return Err(LawfulError::msg(
                "probe takes <file>:<line>, or a pattern with one -p PACKAGE",
            ));
        };
        if sel.len() != 1 {
            return Err(LawfulError::msg(
                "probe takes <file>:<line>, or a pattern with one -p PACKAGE",
            ));
        }
        let pkg = packages(metadata, Some(sel))?.into_iter().next().unwrap();
        let cr = pkg["crate"].as_str().unwrap_or("");
        let pattern = if let Some(rest) = target.strip_prefix("crate::") {
            format!("{cr}::{rest}")
        } else {
            target.to_string()
        };
        return Ok((pkg, pattern, None));
    };
    let file_arg = &caps[1];
    let line: usize = caps[2].parse().unwrap_or(0);
    let path = fs::canonicalize(std::env::current_dir()?.join(file_arg))
        .map_err(|_| LawfulError::msg(format!("{file_arg} is not a file of the workspace")))?;
    let canon_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    if !path.is_file() || !path.starts_with(&canon_root) {
        return Err(LawfulError::msg(format!(
            "{file_arg} is not a file of the workspace"
        )));
    }
    let relative = path
        .strip_prefix(&canon_root)
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let fns = production_functions(root, std::slice::from_ref(&relative), Some(cfg));
    let inside: Vec<&Function> = fns
        .get(&relative)
        .into_iter()
        .flatten()
        .filter(|f| f.lines.0 <= line && line <= f.lines.1)
        .collect();
    let Some(function) = inside.first() else {
        return Err(LawfulError::msg(format!(
            "no production function of {relative} holds line {line}"
        )));
    };
    let owners: Vec<&Value> = libs
        .iter()
        .filter(|p| {
            let src_dir = Path::new(p["manifest_path"].as_str().unwrap_or(""))
                .parent()
                .unwrap_or(Path::new(""))
                .join("src");
            let canon_src = fs::canonicalize(&src_dir).unwrap_or(src_dir);
            path.starts_with(&canon_src)
        })
        .collect();
    let Some(package) = owners
        .into_iter()
        .max_by_key(|p| p["manifest_path"].as_str().unwrap_or("").len())
    else {
        return Err(LawfulError::msg(format!(
            "{relative} is in the src directory of no library package"
        )));
    };
    let src_dir = Path::new(package["manifest_path"].as_str().unwrap_or(""))
        .parent()
        .unwrap_or(Path::new(""))
        .join("src");
    let canon_src = fs::canonicalize(&src_dir).unwrap_or(src_dir);
    let rel_src = path.strip_prefix(&canon_src).unwrap().with_extension("");
    let mut parts: Vec<String> = rel_src
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    if parts.last().is_some_and(|s| s == "mod" || s == "lib") {
        parts.pop();
    }
    let last = function
        .name
        .rsplit("::")
        .next()
        .unwrap_or(&function.name)
        .to_string();
    let pf = ProbeFn {
        name: function.name.clone(),
        start: function.lines.0,
        end: function.lines.1,
        is_async: function.is_async,
        kind: function.kind,
        modules: function.modules.clone(),
        file: relative,
        last: last.clone(),
    };
    if pf.kind == "method" {
        let pat = method_start(root, out, cfg, package, &pf)?;
        return Ok((package.clone(), pat, Some(pf)));
    }
    let mut segs = vec![package["crate"].as_str().unwrap_or("").to_string()];
    segs.extend(parts);
    segs.extend(pf.modules.clone());
    if pf.kind == "trait" {
        segs.push(pf.name.split("::").next().unwrap_or("").to_string());
    }
    segs.push(last);
    Ok((package.clone(), segs.join("::"), Some(pf)))
}

fn method_start(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    function: &ProbeFn,
) -> Result<String> {
    document(root, out, cfg, std::slice::from_ref(package), None, None)?;
    let crate_name = package["crate"].as_str().unwrap_or("");
    let doc_path = out.join("cargo/doc").join(format!("{crate_name}.json"));
    let doc: Value = serde_json::from_slice(&fs::read(&doc_path)?)?;
    let target_file =
        fs::canonicalize(root.join(&function.file)).unwrap_or_else(|_| root.join(&function.file));
    let index = doc["index"]
        .as_object()
        .ok_or_else(|| LawfulError::msg("invalid rustdoc JSON: missing index"))?;
    let mut found_ids: Vec<Value> = Vec::new();
    for item in index.values() {
        if item["crate_id"].as_u64() != Some(0) {
            continue;
        }
        if item["name"].as_str() != Some(function.last.as_str()) {
            continue;
        }
        if item["inner"].get("function").is_none() {
            continue;
        }
        let Some(fname) = item.pointer("/span/filename").and_then(|v| v.as_str()) else {
            continue;
        };
        let item_file = fs::canonicalize(root.join(fname)).unwrap_or_else(|_| root.join(fname));
        let begin_line = item
            .pointer("/span/begin/0")
            .and_then(|v| v.as_u64())
            .unwrap_or(0) as usize;
        if item_file == target_file && function.start <= begin_line && begin_line <= function.end {
            found_ids.push(item["id"].clone());
        }
    }
    let mut impls: Vec<&Value> = Vec::new();
    for item in index.values() {
        if let Some(imp) = item["inner"].get("impl") {
            let items = imp["items"].as_array();
            if items.is_some_and(|arr| found_ids.iter().any(|id| arr.contains(id))) {
                impls.push(imp);
            }
        }
    }
    let where_ = format!("{}:{}", function.file, function.start);
    if impls.len() != 1 {
        return Err(LawfulError::msg(format!(
            "the documentation of {} has {} implementations with a method {} at {where_}: is it compiled with cfg(lawful) and without features?",
            package["name"].as_str().unwrap_or(""),
            impls.len(),
            function.last
        )));
    }
    let imp = impls[0];
    let path_of = |ty: Option<&Value>| -> Option<String> {
        let id = ty?.get("id")?;
        let key = match id {
            Value::Number(n) => n.to_string(),
            Value::String(s) => s.clone(),
            _ => return None,
        };
        let known = doc["paths"].get(&key)?;
        let parts: Vec<&str> = known["path"]
            .as_array()?
            .iter()
            .filter_map(|v| v.as_str())
            .collect();
        Some(parts.join("::"))
    };
    let owner = path_of(imp["for"].get("resolved_path"));
    if imp.get("trait").is_none_or(|v| v.is_null()) {
        let Some(owner) = owner else {
            return Err(LawfulError::msg(format!(
                "{where_}: the implementation is of no named type; name the method by a pattern with -p"
            )));
        };
        return Ok(format!("{owner}::{}", function.last));
    }
    let tr = path_of(imp.get("trait"))
        .or_else(|| imp["trait"]["path"].as_str().map(String::from))
        .unwrap_or_default();
    Ok(format!(
        "{{impl {tr} for {}}}",
        owner.as_deref().unwrap_or("_")
    ))
}

pub fn probe(
    root: &Path,
    out: &Path,
    cfg: &Config,
    metadata: &Value,
    target: &str,
    selected: Option<&[String]>,
    part: Option<&str>,
) -> Result<bool> {
    let (package, mut pattern, function) =
        probe_pattern(root, out, cfg, metadata, target, selected)?;
    let pkg_name = package["name"].as_str().unwrap_or("");
    let crate_name = package["crate"].as_str().unwrap_or("");
    let name = match part {
        Some(pt) => {
            let has_part = cfg
                .package
                .get(pkg_name)
                .is_some_and(|t| t.part.contains_key(pt));
            if !has_part {
                return Err(LawfulError::msg(format!(
                    "[package.{pkg_name}] has no part {pt}"
                )));
            }
            format!("{pkg_name}.{pt}")
        }
        None => pkg_name.to_string(),
    };
    status("Probing", &format!("{pattern} of {pkg_name}"));
    if let Some(f) = &function
        && f.is_async
    {
        status_color(
            "Note",
            &format!(
                "{} is async: Charon and Aeneas translate no async code, so expect a failure, or a function left without a body",
                f.name
            ),
            "1;33",
        );
    }
    let entry_pkg = format!("{name}{PROBE}");
    let entry = json!({
        "package": entry_pkg,
        "cargo": pkg_name,
        "crate": crate_name,
        "manifest": package["manifest_path"],
        "lib": format!("{}Probe", camel(crate_name)),
        "impls": [],
        "contracts": [],
        "laws": [{"module": pattern, "laws": [], "assumes": {}}],
    });
    if let Some(mut saved) = load::<Value>(&out.join("derived.json"))?
        && saved
            .get_mut("charon")
            .and_then(|v| v.as_object_mut())
            .and_then(|m| m.remove(&entry_pkg))
            .is_some()
    {
        save(&out.join("derived.json"), &saved)?;
    }
    let mut probe_cfg = cfg.clone();
    probe_cfg.probe = true;
    if let Err(error) = derive_and_extract(root, out, &probe_cfg, &package, &entry) {
        if let Some(output) = error.output() {
            hints(output);
        }
        let shared = shared_options(cfg, pkg_name);
        if !shared.is_empty() {
            let preview = shared
                .iter()
                .take(8)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            status_color(
                "Hint",
                &format!(
                    "{CONFIG} has no [package.{pkg_name}], and the probe ran without options. Other packages give Charon: {preview}. Add the table with those that name what this function reaches, and probe again"
                ),
                "1;36",
            );
        }
        let msg = error.to_string();
        if !msg.contains("no derived option repairs it") {
            status_color("Failed", &msg, "1;31");
        }
        return Err(LawfulError::msg(format!("{pattern} does not extract")));
    }

    let llbc_val: Value =
        serde_json::from_slice(&fs::read(out.join(format!("{crate_name}.llbc")))?)?;
    let krate = &llbc_val["translated"];
    let is_opaque = |decl: &Value| {
        decl["body"].as_str() == Some("Opaque")
            || decl["body"]
                .as_object()
                .is_some_and(|m| m.contains_key("Opaque"))
    };
    let decls: Vec<&Value> = krate["fun_decls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|d| !d.is_null())
        .collect();

    let targets: Vec<&Value> = if let Some(f) = &function {
        let mut file_map: BTreeMap<u64, &str> = BTreeMap::new();
        for fl in krate["files"].as_array().into_iter().flatten() {
            if let (Some(id), Some(local)) = (
                fl["id"].as_u64(),
                fl["name"].get("Local").and_then(|v| v.as_str()),
            ) {
                file_map.insert(id, local);
            }
        }
        let here = fs::canonicalize(root.join(&f.file)).unwrap_or_else(|_| root.join(&f.file));
        let ts: Vec<&Value> = decls
            .iter()
            .copied()
            .filter(|decl| {
                let Some((fid, beg, _)) = span_of(&decl["item_meta"]) else {
                    return false;
                };
                let Some(local) = file_map.get(&fid) else {
                    return false;
                };
                let resolved =
                    fs::canonicalize(root.join(local)).unwrap_or_else(|_| root.join(local));
                let last_ident = decl["item_meta"]["name"]
                    .as_array()
                    .and_then(|a| a.last())
                    .and_then(|e| e.get("Ident"))
                    .and_then(|v| v.as_array())
                    .and_then(|a| a.first())
                    .and_then(|s| s.as_str());
                resolved == here
                    && (f.start as u64) <= beg.0
                    && beg.0 <= (f.end as u64)
                    && last_ident == Some(f.last.as_str())
            })
            .collect();
        if let Some(first) = ts.first()
            && let Some(arr) = first["item_meta"]["name"].as_array()
        {
            pattern = name_pattern(arr);
        }
        ts
    } else {
        decls
            .iter()
            .copied()
            .filter(|decl| {
                decl["item_meta"]["name"]
                    .as_array()
                    .is_some_and(|arr| pattern_matches(&pattern, arr))
            })
            .collect()
    };

    if targets.is_empty() {
        let elems = pattern_elements(&pattern);
        let last = elems.last().map(String::as_str).unwrap_or("");
        let mut near = BTreeSet::new();
        for d in &decls {
            if let Some(arr) = d["item_meta"]["name"].as_array() {
                let li = arr
                    .last()
                    .and_then(|e| e.get("Ident"))
                    .and_then(|v| v.as_array())
                    .and_then(|a| a.first())
                    .and_then(|s| s.as_str());
                if li == Some(last) {
                    near.insert(name_pattern(arr));
                }
            }
        }
        let hint = if near.is_empty() {
            String::new()
        } else {
            format!(
                "; did you mean {}?",
                near.into_iter().take(4).collect::<Vec<_>>().join(", ")
            )
        };
        return Err(LawfulError::msg(format!(
            "{pattern} names no function of the translation{hint}"
        )));
    }

    let bodies: Vec<&Value> = targets.iter().copied().filter(|d| !is_opaque(d)).collect();
    let generated = out.join("gen").join(&entry_pkg);
    let derived: Vec<String> = load::<Value>(&out.join("derived.json"))?
        .and_then(|v| v.pointer(&format!("/charon/{entry_pkg}")).cloned())
        .and_then(|v| v.as_array().cloned())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(String::from))
        .collect();
    for opt in derived {
        status_color("Needed", &opt, "1;33");
    }
    let mut left = opaque_functions(out, &entry)?;
    let prefix = format!("{crate_name}::");
    left.sort_by(|a, b| {
        (!a.starts_with(&prefix), a.as_str()).cmp(&(!b.starts_with(&prefix), b.as_str()))
    });
    for item in left.iter().take(12) {
        status_color("Opaque", item, "1;33");
    }
    if !left.is_empty() {
        let workspace: HashSet<String> = packages(metadata, None)?
            .into_iter()
            .filter_map(|p| p["crate"].as_str().map(String::from))
            .collect();
        let own_cnt = left
            .iter()
            .filter(|i| tier_of(i, &workspace) == "target")
            .count();
        status_color(
            "Opaque",
            &format!(
                "{own_cnt} of the workspace, {} of its dependencies",
                left.len() - own_cnt
            ),
            "1;33",
        );
        let more = if left.len() > 12 {
            format!("and {} more; ", left.len() - 12)
        } else {
            String::new()
        };
        status_color(
            "Opaque",
            &format!(
                "{more}a proof that reads what one returns needs its --include, a contract or -abstract-externals (all are in {})",
                generated.join("FunsExternal.lean").display()
            ),
            "1;33",
        );
    }
    let funs_text = fs::read_to_string(generated.join("Funs.lean")).unwrap_or_default();
    let sorry_re = Regex::new(r"\bsorry\b").unwrap();
    let sorries = sorry_re.find_iter(&funs_text).count();
    if sorries > 0 {
        status_color(
            "Note",
            &format!(
                "Aeneas left {sorries} sorry in {}: bodies it could not translate",
                generated.join("Funs.lean").display()
            ),
            "1;33",
        );
    }
    if bodies.is_empty() {
        return Err(LawfulError::msg(format!(
            "{pattern} is translated without a body: no law can read what it does"
        )));
    }
    status(
        "Extracts",
        &format!(
            "{pattern}: {} of {} functions it names have a body, with {} functions in all, {} of them opaque (see {})",
            bodies.len(),
            targets.len(),
            decls.len(),
            left.len(),
            generated.display()
        ),
    );
    Ok(true)
}
