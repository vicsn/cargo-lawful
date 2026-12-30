//! cargo lawful reduce: which options of lawful.toml that assume something can go, and what
//! going without each would cost. It tries, proves nothing and changes nothing.

use crate::assumptions::{
    TIERS, classify_options, covers, match_external_pattern, segments, tier_name, tier_of, weight,
};
use crate::auditing::{entry_traces, workspace_crates};
use crate::config::{Config, REDUCE, bundle_dir, package_cfg, packages};
use crate::derive::{derive_and_extract, derived_key};
use crate::error::{LawfulError, Result};
use crate::lean::extraction_project;
use crate::models::model_inputs;
use crate::patterns::simple_pattern;
use crate::store::{files, fingerprint, load, save, source_inputs};
use crate::term::{session, status, status_color};
use regex::Regex;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

pub const VERDICTS: &[&str] = &[
    "dead",
    "redundant",
    "positive",
    "neutral",
    "negative",
    "needed",
    "blocked",
];
pub const FREE: &[&str] = &["dead", "redundant", "positive"];
const ABSTRACT: &str = "it returns on every input, and its result depends only on its arguments";
const PURE_DROP: &str = "dropping a value of it has no effect and does not panic";

pub struct ReduceOptions {
    pub static_only: bool,
    pub options: Vec<String>,
    pub depth: usize,
    pub timeout: u64,
    pub json: bool,
}

pub struct Reach {
    pub paths: HashMap<String, BTreeSet<String>>,
    pub externals: HashMap<String, BTreeSet<String>>,
    pub opaque_types: HashMap<String, BTreeSet<String>>,
}

impl Reach {
    pub fn new(traces: &[Value], abstracted: &[String]) -> Result<Self> {
        let mut paths: HashMap<String, BTreeSet<String>> = HashMap::new();
        let mut externals: HashMap<String, BTreeSet<String>> = HashMap::new();
        let mut opaque_types: HashMap<String, BTreeSet<String>> = HashMap::new();
        for trace in traces {
            let Some(p) = trace["path"].as_str() else {
                continue;
            };
            let text = fs::read_to_string(p)?;
            for line in text.lines() {
                let fields: Vec<&str> = line.split('\t').collect();
                if matches!(fields.first().copied(), Some("fn" | "type")) && fields.len() == 8 {
                    paths
                        .entry(fields[3].to_string())
                        .or_default()
                        .insert(fields[1].to_string());
                } else if fields.first().copied() == Some("external") && fields.len() == 5 {
                    let rust_doc = if fields[4].is_empty() {
                        None
                    } else {
                        Some(fields[4])
                    };
                    let key = match_external_pattern(fields[3], rust_doc, abstracted)
                        .unwrap_or(fields[3])
                        .to_string();
                    externals
                        .entry(key)
                        .or_default()
                        .insert(fields[1].to_string());
                } else if fields.first().copied() == Some("opaque_type") && fields.len() == 7 {
                    let key = if !fields[3].is_empty() {
                        fields[3]
                    } else {
                        fields[2]
                    };
                    opaque_types
                        .entry(key.to_string())
                        .or_default()
                        .insert(fields[1].to_string());
                }
            }
        }
        Ok(Self {
            paths,
            externals,
            opaque_types,
        })
    }

    pub fn running(&self, pattern: &str) -> Vec<String> {
        let mut out = BTreeSet::new();
        for (path, laws) in &self.paths {
            if covers(pattern, path) {
                for l in laws {
                    out.insert(l.clone());
                }
            }
        }
        out.into_iter().collect()
    }

    pub fn reaching(&self, paths: &[String]) -> Vec<String> {
        let mut out = BTreeSet::new();
        for p in paths {
            if let Some(laws) = self.paths.get(p) {
                for l in laws {
                    out.insert(l.clone());
                }
            }
        }
        out.into_iter().collect()
    }
}

#[derive(Debug, Clone)]
pub struct Candidate {
    pub kind: String,
    pub option: String,
    pub pattern: Option<String>,
    pub tier: String,
    pub assumption: String,
    pub laws: Vec<String>,
    pub derived: Option<String>,
}

pub fn candidates(
    pcfg: &Config,
    derived: &[String],
    why: &BTreeMap<String, String>,
    reach: &Reach,
    workspace: &HashSet<String>,
) -> (Vec<Candidate>, Vec<String>) {
    let (assumptions, opaque, abstracted) =
        classify_options(pcfg.silence, &pcfg.charon, &pcfg.aeneas, workspace);
    let mut found: Vec<Candidate> = abstracted
        .iter()
        .map(|pat| Candidate {
            kind: "abstract".into(),
            option: format!("-abstract-externals {pat}"),
            pattern: Some(pat.clone()),
            tier: tier_of(pat, workspace).into(),
            assumption: ABSTRACT.into(),
            laws: Vec::new(),
            derived: None,
        })
        .collect();
    for a in assumptions {
        found.push(Candidate {
            kind: a.kind,
            option: a.option,
            pattern: a.pattern,
            tier: a.tier,
            assumption: a.assumption,
            laws: Vec::new(),
            derived: None,
        });
    }
    let mut given: Vec<(String, bool)> = opaque.into_iter().map(|p| (p, false)).collect();
    for opt in derived {
        if let Some(pat) = opt.strip_prefix("--opaque=") {
            given.push((pat.to_string(), true));
        }
    }
    let mut sorted_opaque: Vec<(&String, &BTreeSet<String>)> = reach.opaque_types.iter().collect();
    sorted_opaque.sort_by_key(|(k, _)| k.as_str());
    for (path, laws) in sorted_opaque {
        let name = segments(path).join("::");
        if let Some((pat, was_derived)) = given.iter().find(|(p, _)| covers(p, path)) {
            let opt_str = format!("--opaque={pat}");
            if !found.iter().any(|c| c.option == opt_str) {
                let d_reason = if *was_derived {
                    Some(
                        why.get(&opt_str)
                            .cloned()
                            .unwrap_or_else(|| "an extraction that failed".into()),
                    )
                } else {
                    None
                };
                found.push(Candidate {
                    kind: "opaque-type".into(),
                    option: opt_str,
                    pattern: Some(pat.clone()),
                    tier: tier_of(&name, workspace).into(),
                    assumption: PURE_DROP.into(),
                    laws: laws.iter().cloned().collect(),
                    derived: d_reason,
                });
            }
        }
    }
    (found, abstracted)
}

pub fn static_verdict(c: &Candidate, reach: &Reach) -> Option<(&'static str, String, Vec<String>)> {
    match c.kind.as_str() {
        "abstract" => {
            let laws: Vec<String> = c
                .pattern
                .as_deref()
                .and_then(|p| reach.externals.get(p))
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            if laws.is_empty() {
                Some(("dead", "no law reaches the function".into(), Vec::new()))
            } else {
                None
            }
        }
        "charon-std-include" => {
            let laws = c
                .pattern
                .as_deref()
                .map(|p| reach.running(p))
                .unwrap_or_default();
            if !laws.is_empty() {
                Some((
                    "needed",
                    "laws run its body: without it the function is opaque".into(),
                    laws,
                ))
            } else {
                None
            }
        }
        "charon-other" | "aeneas-other" => Some((
            "needed",
            "an unclassified option: no trial knows how to do without it".into(),
            Vec::new(),
        )),
        "opaque-type" => c.derived.as_ref().map(|d| {
            (
                "blocked",
                format!("cargo lawful derived it: {d}"),
                c.laws.clone(),
            )
        }),
        _ => None,
    }
}

pub fn without(
    pcfg: &Config,
    c: &Candidate,
    includes: &[String],
) -> (Vec<String>, Vec<String>, bool) {
    let mut charon = pcfg.charon.clone();
    let mut aeneas = pcfg.aeneas.clone();
    let mut silent = pcfg.silence;
    if c.kind == "abstract" {
        let pat = c.pattern.as_deref().unwrap_or("");
        if let Some(at) = (0..aeneas.len().saturating_sub(1))
            .find(|&i| aeneas[i] == "-abstract-externals" && aeneas[i + 1] == pat)
        {
            aeneas.drain(at..at + 2);
        }
        charon.push(format!("--include={}", simple_pattern(pat)));
    } else if c.kind == "silence-tracing" {
        silent = false;
    } else if let Some(pos) = charon.iter().position(|o| o == &c.option) {
        charon.remove(pos);
    }
    for pat in includes {
        let opt = format!("--include={pat}");
        if !charon.contains(&opt) {
            charon.push(opt);
        }
    }
    (charon, aeneas, silent)
}

pub fn flattened(
    cfg: &Config,
    name: &str,
    charon: Vec<String>,
    aeneas: Vec<String>,
    silent: bool,
) -> Config {
    let (pkg_name, part) = match name.split_once('.') {
        Some((p, pt)) => (p, Some(pt)),
        None => (name, None),
    };
    let mut out = cfg.clone();
    out.charon.clear();
    out.aeneas.clear();
    let table = out.package.entry(pkg_name.to_string()).or_default();
    if let Some(pt_name) = part {
        if let Some(pt) = table.part.get_mut(pt_name) {
            pt.charon = charon;
            pt.aeneas = aeneas;
        }
        table.silence_tracing = silent;
    } else {
        table.charon = charon;
        table.aeneas = aeneas;
        table.silence_tracing = silent;
    }
    out
}

fn trial(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    entry: &Value,
    options: (Vec<String>, Vec<String>, bool),
    seed: &[String],
    timeout: u64,
) -> Result<(Option<String>, Vec<String>)> {
    let entry_pkg = entry["package"].as_str().unwrap_or("");
    let name = format!("{entry_pkg}{REDUCE}");
    let other = flattened(cfg, entry_pkg, options.0, options.1, options.2);
    let path = out.join("derived.json");
    let kept = if path.exists() {
        Some(fs::read(&path)?)
    } else {
        None
    };
    save(
        &path,
        &json!({
            "key": derived_key(root, &other)?,
            "charon": { &name: seed },
        }),
    )?;

    let mut trial_entry = entry.clone();
    let lib = entry["lib"].as_str().unwrap_or("");
    trial_entry
        .as_object_mut()
        .unwrap()
        .insert("package".into(), Value::String(name.clone()));
    trial_entry
        .as_object_mut()
        .unwrap()
        .insert("lib".into(), Value::String(format!("{lib}Reduce")));

    let deadline = Instant::now() + Duration::from_secs(timeout);
    session().lock().unwrap().deadline = Some(deadline);
    let res = derive_and_extract(root, out, &other, package, &trial_entry);
    session().lock().unwrap().deadline = None;

    let error = match res {
        Ok(_) => None,
        Err(e) => {
            if Instant::now() >= deadline {
                Some(format!("the extraction ran for more than {timeout} s"))
            } else {
                Some(e.to_string())
            }
        }
    };

    let added: Vec<String> = load::<Value>(&path)?
        .and_then(|v| v.pointer(&format!("/charon/{name}")).cloned())
        .and_then(|v| v.as_array().cloned())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(String::from))
        .filter(|o| !seed.contains(o))
        .collect();

    if let Some(bytes) = kept {
        fs::write(&path, bytes)?;
    } else {
        let _ = fs::remove_file(&path);
    }

    Ok((error, added))
}

fn blocks(path: &Path) -> BTreeMap<String, String> {
    let Ok(text) = fs::read_to_string(path) else {
        return BTreeMap::new();
    };
    let mut map = BTreeMap::new();
    let mut current_head: Option<String> = None;
    let mut current_body = String::new();
    for line in text.split_inclusive('\n') {
        if line.starts_with("/-- [") {
            if let Some(head) = current_head.take() {
                map.insert(head, std::mem::take(&mut current_body));
            }
            current_head = Some(line.trim_end_matches(['\r', '\n']).to_string());
            current_body.push_str(line);
        } else if current_head.is_some() {
            current_body.push_str(line);
        }
    }
    if let Some(head) = current_head {
        map.insert(head, current_body);
    }
    map
}

fn rust_path(head: &str) -> String {
    let re = Regex::new(r"^/-- \[(.*)\]").unwrap();
    re.captures(head)
        .map(|c| c[1].to_string())
        .unwrap_or_else(|| head.to_string())
}

pub fn compare(
    out: &Path,
    entry: &Value,
    removed: &HashSet<String>,
    opaque: &[String],
    repairs: &[String],
    workspace: &HashSet<String>,
) -> (bool, Vec<String>, usize, Vec<(String, String)>) {
    let pkg = entry["package"].as_str().unwrap_or("");
    let lib = entry["lib"].as_str().unwrap_or("");
    let lib_reduce = format!("{lib}Reduce");
    let base = out.join("gen").join(pkg);
    let tried = out.join("gen").join(format!("{pkg}{REDUCE}"));

    let read_norm = |dir: &Path, name: &str| {
        fs::read_to_string(dir.join(format!("{name}.lean")))
            .unwrap_or_default()
            .replace(&lib_reduce, lib)
    };
    let same = ["Types", "Funs"]
        .iter()
        .all(|n| read_norm(&base, n) == read_norm(&tried, n));

    let before = blocks(&base.join("Funs.lean"));
    let after = blocks(&tried.join("Funs.lean"));
    let mut changed_set = BTreeSet::new();
    for (head, piece) in &after {
        let b_norm = before
            .get(head)
            .map(|s| s.replace(&lib_reduce, lib))
            .unwrap_or_default();
        if b_norm != piece.replace(&lib_reduce, lib) {
            changed_set.insert(rust_path(head));
        }
    }
    let gained = after.keys().filter(|k| !before.contains_key(*k)).count();

    let mut introduced_set: BTreeSet<(String, String)> = BTreeSet::new();
    for head in before.keys() {
        if !after.contains_key(head) {
            let p = rust_path(head);
            introduced_set.insert((p.clone(), tier_of(&p, workspace).into()));
        }
    }
    for opt in repairs {
        if let Some(pat) = opt
            .strip_prefix("--opaque=")
            .or_else(|| opt.strip_prefix("--hide-traits="))
        {
            introduced_set.insert((pat.to_string(), tier_of(pat, workspace).into()));
        }
    }
    for name in ["FunsExternal", "TypesExternal"] {
        let known: HashSet<String> = blocks(&base.join(format!("{name}.lean")))
            .keys()
            .map(|h| rust_path(h))
            .collect();
        for head in blocks(&tried.join(format!("{name}.lean"))).keys() {
            let p = rust_path(head);
            if known.contains(&p) || removed.contains(&p) {
                continue;
            }
            let tier = if opaque.iter().any(|pat| covers(pat, &p)) {
                "held"
            } else {
                tier_of(&p, workspace)
            };
            introduced_set.insert((p, tier.into()));
        }
    }
    (
        same,
        changed_set.into_iter().collect(),
        gained,
        introduced_set.into_iter().collect(),
    )
}

pub fn judge(tier: &str, introduced: &[(String, String)]) -> &'static str {
    let tw = weight(tier);
    if introduced.iter().any(|(_, t)| weight(t) < tw) {
        "negative"
    } else if introduced.iter().any(|(_, t)| weight(t) == tw) {
        "neutral"
    } else {
        "positive"
    }
}

#[allow(clippy::too_many_arguments)]
fn attempt_without(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    entry: &Value,
    pcfg: &Config,
    candidate: &Candidate,
    seed: &[String],
    reach: &Reach,
    workspace: &HashSet<String>,
    opts: &ReduceOptions,
) -> Result<Value> {
    let opaque: Vec<String> = pcfg
        .charon
        .iter()
        .chain(seed.iter())
        .filter_map(|o| o.strip_prefix("--opaque=").map(String::from))
        .collect();
    let mut removed = HashSet::new();
    if let Some(p) = &candidate.pattern {
        removed.insert(p.clone());
    }
    let mut includes: Vec<String> = Vec::new();
    let mut result: Option<Value> = None;

    for depth in 0..opts.depth {
        let options = without(pcfg, candidate, &includes);
        let replace: Vec<String> = options
            .0
            .iter()
            .filter(|o| !pcfg.charon.contains(o))
            .cloned()
            .collect();
        let (error, added) = trial(root, out, cfg, package, entry, options, seed, opts.timeout)?;
        if let Some(err) = error {
            if let Some(mut prev) = result {
                let r = prev["reason"].as_str().unwrap_or("").to_string();
                prev.as_object_mut().unwrap().insert(
                    "reason".into(),
                    Value::String(format!("{r}; with those included too, {err}")),
                );
                return Ok(prev);
            }
            return Ok(json!({
                "verdict": "blocked",
                "reason": err,
                "timed_out": err.contains("ran for more than"),
            }));
        }
        let (same, changed, gained, introduced) =
            compare(out, entry, &removed, &opaque, &added, workspace);
        if same && candidate.kind != "abstract" {
            return Ok(json!({
                "verdict": "redundant",
                "reason": "the extraction is the same without it",
            }));
        }
        let verdict = judge(&candidate.tier, &introduced);
        let mut law_set: BTreeSet<String> = reach.reaching(&changed).into_iter().collect();
        if let Some(p) = &candidate.pattern
            && let Some(ext_laws) = reach.externals.get(p)
        {
            law_set.extend(ext_laws.iter().cloned());
        }
        let reason = if depth > 0 {
            format!("it extracts without it, {depth} deeper")
        } else {
            "it extracts without it".to_string()
        };
        let deeper: Vec<String> = introduced
            .iter()
            .filter(|(_, t)| t != "held" && weight(t) <= weight(&candidate.tier))
            .map(|(p, _)| simple_pattern(&segments(p).join("::")))
            .collect();
        result = Some(json!({
            "verdict": verdict,
            "introduced": introduced,
            "gained": gained,
            "laws": law_set.into_iter().collect::<Vec<_>>(),
            "needed": added,
            "replace": replace,
            "reason": reason,
        }));
        if verdict == "positive" || deeper.is_empty() {
            break;
        }
        for pat in deeper {
            if !includes.contains(&pat) {
                includes.push(pat);
            }
        }
    }
    Ok(result.unwrap_or_else(|| json!({"verdict": "blocked", "reason": "no depth"})))
}

pub fn cached<F>(out: &Path, key: &str, compute: F) -> Result<Value>
where
    F: FnOnce() -> Result<Value>,
{
    let path = out.join("reduce/trials.json");
    let mut kept = load::<Value>(&path)?.unwrap_or_else(|| json!({}));
    if let Some(found) = kept.get(key) {
        let mut v = found.clone();
        v.as_object_mut()
            .unwrap()
            .insert("cached".into(), Value::Bool(true));
        return Ok(v);
    }
    let started = Instant::now();
    let mut res = compute()?;
    let secs = (started.elapsed().as_secs_f64() * 10.0).round() / 10.0;
    res.as_object_mut()
        .unwrap()
        .insert("seconds".into(), json!(secs));
    if !res["timed_out"].as_bool().unwrap_or(false) {
        kept = load::<Value>(&path)?.unwrap_or_else(|| json!({}));
        kept.as_object_mut()
            .unwrap()
            .insert(key.to_string(), res.clone());
        save(&path, &kept)?;
    }
    Ok(res)
}

#[allow(clippy::too_many_arguments)]
fn reduce_entry(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    entry: &Value,
    traces: &[Value],
    workspace: &HashSet<String>,
    inputs: &Value,
    opts: &ReduceOptions,
) -> Result<Vec<Value>> {
    let entry_pkg = entry["package"].as_str().unwrap_or("");
    let pcfg = package_cfg(cfg, entry_pkg);
    let saved = load::<Value>(&out.join("derived.json"))?.unwrap_or_else(|| json!({}));
    let seed: Vec<String> = saved
        .pointer(&format!("/charon/{entry_pkg}"))
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(String::from))
        .collect();
    let why: BTreeMap<String, String> = saved
        .pointer(&format!("/why/{entry_pkg}"))
        .and_then(|v| v.as_object())
        .into_iter()
        .flatten()
        .filter_map(|(k, v)| v.as_str().map(|s| (k.clone(), s.to_string())))
        .collect();
    let mut abstracted = Vec::new();
    for i in 0..pcfg.aeneas.len().saturating_sub(1) {
        if pcfg.aeneas[i] == "-abstract-externals" {
            abstracted.push(pcfg.aeneas[i + 1].clone());
        }
    }
    let reach = Reach::new(traces, &abstracted)?;
    let (found, _) = candidates(&pcfg, &seed, &why, &reach, workspace);
    let mut rows = Vec::new();
    for candidate in &found {
        if !opts.options.is_empty() && !opts.options.iter().any(|p| candidate.option.contains(p)) {
            continue;
        }
        let mut row = json!({
            "entry": entry_pkg,
            "option": candidate.option,
            "kind": candidate.kind,
            "tier": candidate.tier,
            "assumption": candidate.assumption,
        });
        if let Some((verdict, reason, laws)) = static_verdict(candidate, &reach) {
            let obj = row.as_object_mut().unwrap();
            obj.insert("verdict".into(), json!(verdict));
            obj.insert("reason".into(), json!(reason));
            obj.insert("laws".into(), json!(laws));
            obj.insert("static".into(), json!(true));
        } else if opts.static_only {
            let laws: Vec<String> = candidate
                .pattern
                .as_deref()
                .and_then(|p| reach.externals.get(p))
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            let obj = row.as_object_mut().unwrap();
            obj.insert("verdict".into(), json!("untried"));
            obj.insert("reason".into(), json!("it needs a trial extraction"));
            obj.insert("static".into(), json!(true));
            obj.insert("laws".into(), json!(laws));
        } else {
            status(
                "Trying",
                &format!("{entry_pkg} without {}", candidate.option),
            );
            let key_bytes =
                serde_json::to_vec(&json!([inputs, entry_pkg, candidate.option, opts.depth]))?;
            let key = format!("{:x}", Sha256::digest(&key_bytes));
            let res = cached(out, &key, || {
                attempt_without(
                    root, out, cfg, package, entry, &pcfg, candidate, &seed, &reach, workspace,
                    opts,
                )
            })?;
            if let Some(map) = res.as_object() {
                for (k, v) in map {
                    row.as_object_mut().unwrap().insert(k.clone(), v.clone());
                }
            }
            let verdict = row["verdict"].as_str().unwrap_or("blocked");
            let color = if matches!(verdict, "positive" | "redundant") {
                "1;32"
            } else {
                "1;33"
            };
            let suffix = if row["cached"].as_bool().unwrap_or(false) {
                " (kept from an earlier run)".to_string()
            } else {
                format!(" ({} s)", row["seconds"])
            };
            let mut chars = verdict.chars();
            let cap = match chars.next() {
                Some(c) => c.to_uppercase().to_string() + chars.as_str(),
                None => String::new(),
            };
            status_color(
                &cap,
                &format!("{}{suffix}", row["reason"].as_str().unwrap_or("")),
                color,
            );
        }
        rows.push(row);
    }
    Ok(rows)
}

pub fn tally(rows: &[Value]) -> BTreeMap<&'static str, [usize; 2]> {
    let mut now: HashMap<&str, usize> = HashMap::new();
    let mut then: HashMap<&str, usize> = HashMap::new();
    let mut came: HashMap<(String, String), String> = HashMap::new();
    for row in rows {
        let tier = row["tier"].as_str().unwrap_or("");
        let verdict = row["verdict"].as_str().unwrap_or("");
        *now.entry(tier).or_insert(0) += 1;
        if !FREE.contains(&verdict) {
            *then.entry(tier).or_insert(0) += 1;
        }
        if verdict == "positive" {
            let entry = row["entry"].as_str().unwrap_or("");
            for pair in row["introduced"].as_array().into_iter().flatten() {
                if let (Some(path), Some(t)) = (pair[0].as_str(), pair[1].as_str())
                    && t != "held"
                {
                    came.insert((entry.to_string(), path.to_string()), t.to_string());
                }
            }
        }
    }
    for t in came.values() {
        for &tier in TIERS {
            if tier == t {
                *then.entry(tier).or_insert(0) += 1;
            }
        }
    }
    TIERS
        .iter()
        .map(|&t| (t, [*now.get(t).unwrap_or(&0), *then.get(t).unwrap_or(&0)]))
        .collect()
}

fn show(rows: &[Value]) {
    let mut order: HashMap<&str, usize> =
        VERDICTS.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    order.insert("untried", VERDICTS.len());

    let mut entries = Vec::new();
    for r in rows {
        let e = r["entry"].as_str().unwrap_or("").to_string();
        if !entries.contains(&e) {
            entries.push(e);
        }
    }
    for entry in &entries {
        println!("## {entry}\n");
        let mut erows: Vec<&Value> = rows
            .iter()
            .filter(|r| r["entry"].as_str() == Some(entry.as_str()))
            .collect();
        erows.sort_by_key(|r| {
            (
                *order
                    .get(r["verdict"].as_str().unwrap_or(""))
                    .unwrap_or(&99),
                r["option"].as_str().unwrap_or(""),
            )
        });
        for r in erows {
            let verdict = r["verdict"].as_str().unwrap_or("");
            let option = r["option"].as_str().unwrap_or("");
            let tier = r["tier"].as_str().unwrap_or("");
            println!("{verdict:>10}  {option}");
            println!(
                "{:>12}assumes of {}: {}",
                "",
                tier_name(tier),
                r["assumption"].as_str().unwrap_or("")
            );
            println!("{:>12}{}", "", r["reason"].as_str().unwrap_or(""));
            if let Some(intro) = r["introduced"].as_array().filter(|a| !a.is_empty()) {
                let parts: Vec<String> = intro
                    .iter()
                    .filter_map(|p| {
                        Some(format!(
                            "{} ({})",
                            p[0].as_str()?,
                            tier_name(p[1].as_str()?)
                        ))
                    })
                    .collect();
                println!("{:>12}leaves opaque: {}", "", parts.join(", "));
            }
            if let Some(rep) = r["replace"].as_array().filter(|a| !a.is_empty()) {
                let parts: Vec<&str> = rep.iter().filter_map(|v| v.as_str()).collect();
                let gained = r["gained"].as_u64().unwrap_or(0);
                let g_str = if gained > 0 {
                    format!("; {gained} definitions gain a body")
                } else {
                    String::new()
                };
                println!("{:>12}write instead: {}{g_str}", "", parts.join(" "));
            }
            if let Some(needed) = r["needed"].as_array().filter(|a| !a.is_empty()) {
                let parts: Vec<&str> = needed.iter().filter_map(|v| v.as_str()).collect();
                println!("{:>12}the extraction then needs: {}", "", parts.join(" "));
            }
            if let Some(laws) = r["laws"].as_array().filter(|a| !a.is_empty())
                && !matches!(verdict, "dead" | "redundant")
            {
                let parts: Vec<&str> = laws.iter().filter_map(|v| v.as_str()).collect();
                println!("{:>12}laws: {}", "", parts.join(", "));
            }
        }
        println!();
    }

    let mut counts: HashMap<&str, usize> = HashMap::new();
    for r in rows {
        *counts
            .entry(r["verdict"].as_str().unwrap_or(""))
            .or_insert(0) += 1;
    }
    let summary: Vec<String> = VERDICTS
        .iter()
        .copied()
        .chain(std::iter::once("untried"))
        .filter_map(|v| {
            counts
                .get(v)
                .filter(|&&c| c > 0)
                .map(|c| format!("{c} {v}"))
        })
        .collect();
    let plural = if rows.len() != 1 { "s" } else { "" };
    let verb_s = if rows.len() == 1 { "s" } else { "" };
    println!(
        "{} option{plural} that assume{verb_s} something: {}",
        rows.len(),
        summary.join(", ")
    );
    println!(
        "Assumptions by whose code they are about, now and with every dead, redundant and positive option taken:"
    );
    let t = tally(rows);
    for &tier in TIERS {
        let [now, then] = t[tier];
        println!("  {:<22}{:>4} -> {then}", tier_name(tier), now);
    }
}

pub fn reduce(
    root: &Path,
    out: &Path,
    cfg: &Config,
    metadata: &Value,
    artifacts: &Path,
    result: &Value,
    opts: &ReduceOptions,
) -> Result<()> {
    let entries: Vec<Value> = result["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|e| {
            !e["laws"].as_array().is_none_or(|a| a.is_empty())
                || !e["impls"].as_array().is_none_or(|a| a.is_empty())
        })
        .cloned()
        .collect();
    if entries.is_empty() {
        return Err(LawfulError::msg(
            "reduce needs an Aeneas extraction with laws or lawful implementations",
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
    let mut traced: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for entry in &entries {
        let pkg = entry["package"].as_str().unwrap_or("").to_string();
        let (tr, _) = entry_traces(&lean, &dest, entry, &models, None)?;
        traced.insert(pkg, tr);
    }
    let workspace: HashSet<String> = workspace_crates(metadata).into_iter().collect();
    let all_pkgs = packages(metadata, None)?;
    let by_name: BTreeMap<&str, &Value> = all_pkgs
        .iter()
        .map(|p| (p["name"].as_str().unwrap_or(""), p))
        .collect();
    let bundle = bundle_dir();
    let inputs = json!([
        source_inputs(root, out, artifacts)?,
        fingerprint(&bundle, &files(&bundle)?, &BTreeMap::new())?,
        model_inputs(root, cfg)?,
    ]);
    let mut rows = Vec::new();
    for entry in &entries {
        let cargo = entry["cargo"].as_str().unwrap_or("");
        let pkg = entry["package"].as_str().unwrap_or("");
        rows.extend(reduce_entry(
            root,
            out,
            cfg,
            by_name[cargo],
            entry,
            &traced[pkg],
            &workspace,
            &inputs,
            opts,
        )?);
    }
    if opts.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "options": rows,
                "tiers": tally(&rows),
            }))?
        );
    } else {
        show(&rows);
    }
    Ok(())
}
