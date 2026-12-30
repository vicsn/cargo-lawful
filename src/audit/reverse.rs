//! Report which public entrypoints of a crate reach functions that lawful laws cover.

use crate::audit::links::id_to_string;
use crate::audit::roles::is_lawful;
use crate::error::Result;
use regex::Regex;
use serde::Serialize;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Traits whose implementations are not entrypoints worth reporting.
pub const SKIPPED_TRAITS: &[&str] = &[
    "Clone",
    "Debug",
    "Display",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Hash",
    "Default",
    "Drop",
];

/// The path from the crate's `src` directory's parent, e.g. `storage/src/x.rs`.
pub fn norm(path: &str) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"(?:^|/)([\w-]+/src/.*)$").unwrap());
    let replaced = path.replace('\\', "/");
    if let Some(caps) = re.captures(&replaced) {
        caps[1].to_string()
    } else {
        replaced
    }
}

/// The type's path within its crate, as rustdoc's `paths` gives it.
fn type_name(ty: &Value, paths: &Map<String, Value>) -> String {
    if let Some(obj) = ty.as_object() {
        if let Some(resolved) = obj.get("resolved_path") {
            let id_key = resolved.get("id").map(id_to_string).unwrap_or_default();
            if let Some(arr) = paths
                .get(&id_key)
                .and_then(|e| e.get("path"))
                .and_then(|p| p.as_array())
            {
                let segs: Vec<&str> = arr.iter().skip(1).filter_map(|v| v.as_str()).collect();
                return segs.join("::");
            }
            if let Some(p) = resolved.get("path").and_then(|s| s.as_str()) {
                return p.to_string();
            }
        }
        if let Some(borrowed) = obj.get("borrowed_ref")
            && let Some(inner_ty) = borrowed.get("type")
        {
            return type_name(inner_ty, paths);
        }
        if let Some(generic) = obj.get("generic").and_then(|s| s.as_str()) {
            return generic.to_string();
        }
    }
    "?".to_string()
}

/// Public functions and methods of the crate: `(name, file, begin, end, kind)`.
pub fn entrypoints(doc: &Value, _prefix: &str) -> Vec<(String, String, u64, u64, String)> {
    let empty = Map::new();
    let index = doc
        .get("index")
        .and_then(|v| v.as_object())
        .unwrap_or(&empty);
    let paths = doc
        .get("paths")
        .and_then(|v| v.as_object())
        .unwrap_or(&empty);

    let mut owner: HashMap<String, (String, Option<String>)> = HashMap::new();
    for item in index.values() {
        let Some(inner) = item.get("inner").and_then(|v| v.as_object()) else {
            continue;
        };
        if let Some(imp) = inner.get("impl") {
            let is_synthetic = imp
                .get("is_synthetic")
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            let has_blanket = imp.get("blanket_impl").is_some_and(|v| !v.is_null());
            if is_synthetic || has_blanket {
                continue;
            }
            let tr = imp
                .get("trait")
                .filter(|v| !v.is_null())
                .and_then(|t| t.get("path"))
                .and_then(|s| s.as_str())
                .map(String::from);
            let ty = type_name(&imp["for"], paths);
            for child in imp
                .get("items")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
            {
                owner.insert(id_to_string(child), (ty.clone(), tr.clone()));
            }
        } else if let Some(tr) = inner.get("trait") {
            let id_key = item.get("id").map(id_to_string).unwrap_or_default();
            let ty = paths
                .get(&id_key)
                .and_then(|e| e.get("path"))
                .and_then(|p| p.as_array())
                .map(|arr| {
                    arr.iter()
                        .skip(1)
                        .filter_map(|v| v.as_str())
                        .collect::<Vec<_>>()
                        .join("::")
                })
                .unwrap_or_else(|| {
                    item.get("name")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string()
                });
            for child in tr
                .get("items")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
            {
                owner.insert(id_to_string(child), (ty.clone(), Some("<default>".into())));
            }
        }
    }

    let mut out = Vec::new();
    for (key, item) in index {
        if item.get("crate_id").and_then(|v| v.as_u64()) != Some(0) {
            continue;
        }
        let Some(func) = item.pointer("/inner/function") else {
            continue;
        };
        if !func
            .get("has_body")
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
        {
            continue;
        }
        let Some(span) = item.get("span").filter(|v| v.is_object()) else {
            continue;
        };
        let item_id = item.get("id").map(id_to_string).unwrap_or_default();
        let item_name = item.get("name").and_then(|v| v.as_str()).unwrap_or("");
        let visibility = item
            .get("visibility")
            .and_then(|v| v.as_str())
            .unwrap_or("");

        let (name, kind) = if let Some((ty, tr)) = owner.get(&item_id).or_else(|| owner.get(key)) {
            if let Some(t) = tr {
                let last = t.rsplit("::").next().unwrap_or(t);
                if SKIPPED_TRAITS.contains(&last) {
                    continue;
                }
            } else if visibility != "public" {
                continue;
            }
            match tr.as_deref() {
                None => (format!("{ty}::{item_name}"), "method".to_string()),
                Some("<default>") => (format!("{ty}::{item_name}"), "trait default".to_string()),
                Some(t) => (
                    format!("<{ty} as {t}>::{item_name}"),
                    "trait impl".to_string(),
                ),
            }
        } else {
            if visibility != "public" {
                continue;
            }
            let name = paths
                .get(key)
                .or_else(|| paths.get(&item_id))
                .and_then(|e| e.get("path"))
                .and_then(|p| p.as_array())
                .map(|arr| {
                    arr.iter()
                        .skip(1)
                        .filter_map(|v| v.as_str())
                        .collect::<Vec<_>>()
                        .join("::")
                })
                .unwrap_or_else(|| item_name.to_string());
            (name, "function".to_string())
        };

        let filename = span.get("filename").and_then(|v| v.as_str()).unwrap_or("");
        let begin = span
            .pointer("/begin/0")
            .and_then(|v| v.as_u64())
            .unwrap_or(0);
        let end = span.pointer("/end/0").and_then(|v| v.as_u64()).unwrap_or(0);
        out.push((name, norm(filename), begin, end, kind));
    }
    out
}

/// The graph node among `candidates` whose span best fits lines `lo..=hi`.
pub fn best(candidates: &[(usize, u64, u64)], lo: u64, hi: u64) -> Option<usize> {
    candidates
        .iter()
        .filter(|&&(_, n_lo, n_hi)| n_lo <= hi && n_hi >= lo)
        .max_by_key(|&&(node, n_lo, n_hi)| {
            let overlap = (n_hi.min(hi) as i64) - (n_lo.max(lo) as i64);
            let neg_len = -((n_hi as i64) - (n_lo as i64));
            (overlap, neg_len, node)
        })
        .map(|&(node, _, _)| node)
}

/// Report the public functions of a crate that reach covered production code, from its call graph
/// and the traces of the laws.
pub fn run_reverse(
    crate_name: &str,
    rustdoc_path: &Path,
    graph_path: &Path,
    law_tsvs: &[PathBuf],
    only: &str,
    json_out: Option<&Path>,
) -> Result<()> {
    let graph: Value = serde_json::from_str(&fs::read_to_string(graph_path)?)?;
    let nodes = graph
        .get("nodes")
        .and_then(|v| v.as_array())
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let mut succ: HashMap<usize, Vec<(usize, String)>> = HashMap::new();
    let mut pred: HashMap<usize, Vec<usize>> = HashMap::new();
    for edge in graph
        .get("edges")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        if let Some(arr) = edge.as_array()
            && arr.len() >= 3
        {
            let caller = arr[0].as_u64().unwrap_or(0) as usize;
            let callee = arr[1].as_u64().unwrap_or(0) as usize;
            let how = arr[2].as_str().unwrap_or("").to_string();
            succ.entry(caller).or_default().push((callee, how));
            pred.entry(callee).or_default().push(caller);
        }
    }

    let mut by_file: HashMap<String, Vec<(usize, u64, u64)>> = HashMap::new();
    for (i, node) in nodes.iter().enumerate() {
        let has_body = node.get("body").and_then(|v| v.as_bool()).unwrap_or(false);
        if has_body && let Some(file) = node.get("file").and_then(|v| v.as_str()) {
            let lo = node.get("lo").and_then(|v| v.as_u64()).unwrap_or(0);
            let hi = node.get("hi").and_then(|v| v.as_u64()).unwrap_or(0);
            by_file.entry(norm(file)).or_default().push((i, lo, hi));
        }
    }
    let fn_by_file: HashMap<String, Vec<(usize, u64, u64)>> = by_file
        .iter()
        .map(|(f, cs)| {
            let filtered = cs
                .iter()
                .copied()
                .filter(|&(idx, _, _)| {
                    matches!(
                        nodes[idx].get("kind").and_then(|v| v.as_str()),
                        Some("Fn" | "AssocFn")
                    )
                })
                .collect();
            (f.clone(), filtered)
        })
        .collect();

    // The covered functions: graph nodes of production files that a law reaches.
    let mut covered: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    let mut unmatched: BTreeSet<(String, String, String)> = BTreeSet::new();
    for tsv in law_tsvs {
        for line in fs::read_to_string(tsv)?.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() != 8 || !matches!(fields[0], "fn" | "type") {
                continue;
            }
            let (law, rust, file, lo_str, hi_str) =
                (fields[1], fields[3], fields[4], fields[5], fields[6]);
            if file.starts_with('/') {
                continue;
            }
            let norm_file = norm(file);
            if is_lawful(&norm_file) {
                continue;
            }
            let lo: u64 = lo_str.parse().unwrap_or(0);
            let hi: u64 = hi_str.parse().unwrap_or(0);
            let cand = by_file.get(&norm_file).map(Vec::as_slice).unwrap_or(&[]);
            match best(cand, lo, hi) {
                None => {
                    unmatched.insert((rust.to_string(), norm_file, lo_str.to_string()));
                }
                Some(node) => {
                    covered.entry(node).or_default().insert(law.to_string());
                }
            }
        }
    }

    // Nodes that reach a covered function.
    let mut leads: HashSet<usize> = covered.keys().copied().collect();
    let mut stack: Vec<usize> = covered.keys().copied().collect();
    while let Some(n) = stack.pop() {
        if let Some(ps) = pred.get(&n) {
            for &p in ps {
                if leads.insert(p) {
                    stack.push(p);
                }
            }
        }
    }

    let local = |n: usize| -> bool {
        nodes[n].get("crate").and_then(|v| v.as_str()) == Some(crate_name)
            && nodes[n]
                .get("body")
                .and_then(|v| v.as_bool())
                .unwrap_or(false)
    };
    let node_name = |n: usize| -> String {
        nodes[n]
            .get("name")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string()
    };

    let rustdoc: Value = serde_json::from_str(&fs::read_to_string(rustdoc_path)?)?;
    let mut results: Vec<Value> = Vec::new();
    for (name, file, lo, hi, kind) in entrypoints(&rustdoc, only) {
        if !only.is_empty() && !file.starts_with(only) {
            continue;
        }
        let cand = fn_by_file.get(&file).map(Vec::as_slice).unwrap_or(&[]);
        let Some(entry) = best(cand, lo, hi) else {
            results.push(json!({
                "entry": name,
                "file": format!("{file}:{lo}"),
                "kind": kind,
                "matched": false,
            }));
            continue;
        };

        let mut seen: HashSet<usize> = HashSet::from([entry]);
        let mut dfs = vec![entry];
        let mut assumed: HashSet<usize> = HashSet::new();
        let mut escapes: HashSet<usize> = HashSet::new();
        while let Some(n) = dfs.pop() {
            let n_covered = covered.contains_key(&n);
            if let Some(edges) = succ.get(&n) {
                for (m, how) in edges {
                    let m = *m;
                    if n_covered {
                        if how == "dispatch" {
                            assumed.insert(m);
                            continue;
                        }
                        if !covered.contains_key(&m) {
                            if local(m) {
                                escapes.insert(m);
                            }
                            continue;
                        }
                    }
                    if seen.insert(m) {
                        dfs.push(m);
                    }
                }
            }
        }

        let reached: Vec<usize> = seen
            .iter()
            .copied()
            .filter(|n| covered.contains_key(n))
            .collect();
        let mut covered_names: Vec<String> = reached.iter().map(|&n| node_name(n)).collect();
        covered_names.sort();

        let mut law_set: BTreeSet<String> = BTreeSet::new();
        for &n in &reached {
            if let Some(ls) = covered.get(&n) {
                for c in ls {
                    law_set.insert(c.clone());
                }
            }
        }

        let mut glue_names: Vec<String> = seen
            .iter()
            .copied()
            .filter(|&n| !covered.contains_key(&n) && leads.contains(&n) && local(n))
            .map(node_name)
            .collect();
        glue_names.sort();

        let mut assumed_names: Vec<String> = assumed.into_iter().map(node_name).collect();
        assumed_names.sort();

        let mut escape_names: Vec<String> = escapes.into_iter().map(node_name).collect();
        escape_names.sort();

        let other_count = seen
            .iter()
            .copied()
            .filter(|&n| !covered.contains_key(&n) && !leads.contains(&n) && local(n))
            .count();

        results.push(json!({
            "entry": name,
            "file": format!("{file}:{lo}"),
            "kind": kind,
            "matched": true,
            "covered": covered_names,
            "laws": law_set.into_iter().collect::<Vec<_>>(),
            "glue": glue_names,
            "assumed": assumed_names,
            "escapes": escape_names,
            "other_uncovered": other_count,
        }));
    }

    if let Some(out_path) = json_out {
        let mut buf = Vec::new();
        let formatter = serde_json::ser::PrettyFormatter::with_indent(b" ");
        let mut ser = serde_json::Serializer::with_formatter(&mut buf, formatter);
        results.serialize(&mut ser)?;
        fs::write(out_path, buf)?;
    }

    let matched: Vec<&Value> = results
        .iter()
        .filter(|r| r.get("matched").and_then(|v| v.as_bool()) == Some(true))
        .collect();
    let mut touching: Vec<&Value> = matched
        .iter()
        .copied()
        .filter(|r| {
            r.get("covered")
                .and_then(|v| v.as_array())
                .is_some_and(|a| !a.is_empty())
        })
        .collect();

    println!(
        "entrypoints: {} ({} not found in the call graph)",
        results.len(),
        results.len() - matched.len()
    );
    println!("reaching a covered function: {}", touching.len());
    println!("covered production functions: {}", covered.len());

    let mut covered_sorted: Vec<usize> = covered.keys().copied().collect();
    covered_sorted.sort_by_key(|&n| node_name(n));
    for n in covered_sorted {
        let ls: Vec<&str> = covered[&n].iter().map(String::as_str).collect();
        println!("  {}  [{}]", node_name(n), ls.join(", "));
    }
    if !unmatched.is_empty() {
        println!(
            "law definitions without a graph node (constants, or bodies MIR lacks): {}",
            unmatched.len()
        );
        for (rust, file, lo) in &unmatched {
            println!("  {rust} ({file}:{lo})");
        }
    }
    println!();

    touching.sort_by(|a, b| {
        let a_glue = a
            .get("glue")
            .and_then(|v| v.as_array())
            .map(|x| x.len())
            .unwrap_or(0);
        let b_glue = b
            .get("glue")
            .and_then(|v| v.as_array())
            .map(|x| x.len())
            .unwrap_or(0);
        let a_entry = a.get("entry").and_then(|v| v.as_str()).unwrap_or("");
        let b_entry = b.get("entry").and_then(|v| v.as_str()).unwrap_or("");
        (a_glue, a_entry).cmp(&(b_glue, b_entry))
    });

    for r in touching {
        let entry = r.get("entry").and_then(|v| v.as_str()).unwrap_or("");
        let kind = r.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        let file = r.get("file").and_then(|v| v.as_str()).unwrap_or("");
        let str_list = |key: &str| -> Vec<&str> {
            r.get(key)
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str())
                .collect()
        };
        let cov = str_list("covered");
        let glue = str_list("glue");
        let assumed = str_list("assumed");
        let escapes = str_list("escapes");
        let other = r
            .get("other_uncovered")
            .and_then(|v| v.as_u64())
            .unwrap_or(0);

        println!("{entry}  ({kind}, {file})");
        println!("  covered: {}", cov.join(", "));
        let glue_preview: Vec<&str> = glue.iter().take(12).copied().collect();
        let ellipsis = if glue.len() > 12 { " ..." } else { "" };
        println!(
            "  glue ({}): {}{ellipsis}",
            glue.len(),
            glue_preview.join(", ")
        );
        println!("  assumed ({}): {}", assumed.len(), assumed.join(", "));
        if !escapes.is_empty() {
            println!(
                "  uncovered bodies called from covered code: {}",
                escapes.join(", ")
            );
        }
        println!("  other uncovered reached: {other}");
    }

    Ok(())
}
