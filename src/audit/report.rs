//! Export a trusted-code audit report for one or more crates from cargo lawful's extraction.

use crate::assumptions::{
    Assumption, TIERS, classify_options, match_external_pattern, pattern_to_regex, tier_name,
    tier_of,
};
use crate::audit::links::{
    FunctionNode, PublicCrate, crate_of, frontier, id_to_string, link, models_run, read_policy,
    strip,
};
use crate::audit::roles::{ROLES, is_lawful, repo_path, role};
use crate::error::{LawfulError, Result};
use crate::patterns::pattern_elements;
use quote::ToTokens;
use regex::Regex;
use serde_json::{Map, Value, json};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::Command;
use std::sync::OnceLock;
use syn::spanned::Spanned;

pub const REPORT_TYP: &str = include_str!("../../audit/report.typ");

#[derive(Debug, Clone)]
struct TraceFn {
    rust: String,
    file: String,
    lo: u64,
    hi: u64,
    calls: Vec<String>,
}

#[derive(Debug, Clone, Default)]
struct AuditItem {
    fns: HashMap<String, TraceFn>,
    types: HashSet<String>,
    fn_order: Vec<String>,
    assumed_traits: Vec<Value>,
    externals: Vec<ExternalRow>,
    opaque_types: Vec<OpaqueRow>,
    opaque_fns: Vec<OpaqueRow>,
}

#[derive(Debug, Clone)]
struct ExternalRow {
    #[allow(dead_code)]
    ext_struct: String,
    field: String,
    rust: String,
}

#[derive(Debug, Clone)]
struct OpaqueRow {
    lean: String,
    rust: String,
    #[allow(dead_code)]
    file: String,
    #[allow(dead_code)]
    lo: u64,
    #[allow(dead_code)]
    hi: u64,
}

#[derive(Debug, Clone)]
struct ModelSourceInfo {
    crate_name: String,
    source: Option<String>,
    versions: Value,
}

#[derive(Debug, Default)]
struct ExternalSummary {
    pattern: Option<String>,
    comment: Option<String>,
    tier: String,
    laws: BTreeSet<String>,
}

#[derive(Debug, Default)]
struct OpaqueSummary {
    rust: Option<String>,
    lean: String,
    source: String,
    tier: String,
    laws: BTreeSet<String>,
}

/// If `file` is a rewritten model path `/models/<crate>/<rel>`, return `(crate, rel)`.
pub fn parse_model_path(file: &str) -> Option<(String, String)> {
    let rest = file.strip_prefix("/models/")?;
    let (cr, rel) = rest.split_once('/')?;
    if !cr.is_empty() && !rel.is_empty() {
        Some((cr.to_string(), rel.to_string()))
    } else {
        None
    }
}

/// Extract `#` comment blocks immediately above option strings in `lawful.toml`.
pub fn extract_toml_comments(config_path: Option<&Path>) -> HashMap<String, String> {
    let Some(path) = config_path.filter(|p| p.is_file()) else {
        return HashMap::new();
    };
    let Ok(text) = fs::read_to_string(path) else {
        return HashMap::new();
    };
    static QUOTED_RE: OnceLock<Regex> = OnceLock::new();
    let quoted_re = QUOTED_RE.get_or_init(|| Regex::new(r#""([^"]+)""#).unwrap());

    let mut comments = HashMap::new();
    let mut block: Vec<String> = Vec::new();
    for line in text.lines() {
        let stripped = line.trim();
        if stripped.starts_with('#') {
            block.push(stripped.trim_start_matches('#').trim().to_string());
            continue;
        }
        if !stripped.is_empty() {
            for caps in quoted_re.captures_iter(stripped) {
                let quoted = &caps[1];
                if !block.is_empty() && !comments.contains_key(quoted) {
                    comments.insert(quoted.to_string(), block.join(" "));
                }
            }
            if stripped.starts_with('[')
                || !(stripped.starts_with("aeneas") || stripped.starts_with("charon"))
            {
                block.clear();
            }
        } else {
            block.clear();
        }
    }
    comments
}

/// Parse tagged rows from `#law_audit` / `#lawful_impl_audit`, preserving item order.
fn parse_audit_tsv(path: &Path, module: &str) -> Result<Vec<(String, AuditItem)>> {
    let text = fs::read_to_string(path)?;
    let mut order: Vec<String> = Vec::new();
    let mut map: HashMap<String, AuditItem> = HashMap::new();

    let ensure = |order: &mut Vec<String>, map: &mut HashMap<String, AuditItem>, name: &str| {
        if !map.contains_key(name) {
            order.push(name.to_string());
            map.insert(name.to_string(), AuditItem::default());
        }
    };

    for raw in text.lines() {
        let fields: Vec<&str> = raw.split('\t').collect();
        if fields.is_empty() {
            continue;
        }
        let tag = fields[0];
        if matches!(tag, "fn" | "type") && fields.len() == 8 {
            let (item, lean, rust, file, lo, hi, calls) = (
                fields[1], fields[2], fields[3], fields[4], fields[5], fields[6], fields[7],
            );
            ensure(&mut order, &mut map, item);
            let rec = map.get_mut(item).unwrap();
            if tag == "type" {
                rec.types.insert(lean.to_string());
            }
            if !rec.fns.contains_key(lean) {
                rec.fn_order.push(lean.to_string());
            }
            rec.fns.insert(
                lean.to_string(),
                TraceFn {
                    rust: rust.to_string(),
                    file: file.to_string(),
                    lo: lo.parse().unwrap_or(0),
                    hi: hi.parse().unwrap_or(0),
                    calls: calls.split_whitespace().map(String::from).collect(),
                },
            );
        } else if tag == "assumed_trait" && fields.len() == 8 {
            let (item, tr, trait_law, rust, file, lo, hi) = (
                fields[1], fields[2], fields[3], fields[4], fields[5], fields[6], fields[7],
            );
            ensure(&mut order, &mut map, item);
            let file_val = if file.is_empty() {
                Value::Null
            } else {
                repo_path(module, file)
                    .map(Value::String)
                    .unwrap_or(Value::Null)
            };
            map.get_mut(item).unwrap().assumed_traits.push(json!({
                "trait": tr,
                "trait_law": trait_law,
                "rust": rust,
                "file": file_val,
                "lo": lo.parse::<u64>().unwrap_or(0),
                "hi": hi.parse::<u64>().unwrap_or(0),
            }));
        } else if tag == "external" && fields.len() == 5 {
            let (item, ext_struct, field, rust) = (fields[1], fields[2], fields[3], fields[4]);
            ensure(&mut order, &mut map, item);
            map.get_mut(item).unwrap().externals.push(ExternalRow {
                ext_struct: ext_struct.to_string(),
                field: field.to_string(),
                rust: rust.to_string(),
            });
        } else if matches!(tag, "opaque_type" | "opaque_fn") && fields.len() == 7 {
            let (item, lean, rust, file, lo, hi) = (
                fields[1], fields[2], fields[3], fields[4], fields[5], fields[6],
            );
            ensure(&mut order, &mut map, item);
            let row = OpaqueRow {
                lean: lean.to_string(),
                rust: rust.to_string(),
                file: file.to_string(),
                lo: lo.parse().unwrap_or(0),
                hi: hi.parse().unwrap_or(0),
            };
            let rec = map.get_mut(item).unwrap();
            if tag == "opaque_type" {
                rec.opaque_types.push(row);
            } else {
                rec.opaque_fns.push(row);
            }
        }
    }

    Ok(order
        .into_iter()
        .filter_map(|name| map.remove(&name).map(|rec| (name, rec)))
        .collect())
}

/// Extract `LazyLock`/`OnceLock` globals and opaque type names from a Charon `.llbc` file.
pub fn llbc_info(llbc_path: Option<&Path>) -> (Vec<String>, HashSet<String>) {
    let Some(path) = llbc_path.filter(|p| p.is_file()) else {
        return (Vec::new(), HashSet::new());
    };
    let Ok(bytes) = fs::read(path) else {
        return (Vec::new(), HashSet::new());
    };
    let Ok(val) = serde_json::from_slice::<Value>(&bytes) else {
        return (Vec::new(), HashSet::new());
    };
    let Some(crate_val) = val.get("translated") else {
        return (Vec::new(), HashSet::new());
    };

    let path_of = |name: &[Value]| -> String {
        name.iter()
            .map(|e| {
                e.get("Ident")
                    .and_then(|v| v.as_array())
                    .and_then(|a| a.first())
                    .and_then(|s| s.as_str())
                    .unwrap_or("{}")
            })
            .collect::<Vec<_>>()
            .join("::")
    };

    let mut lazy_type_ids: HashSet<String> = HashSet::new();
    let mut opaque_types: HashSet<String> = HashSet::new();
    for t in crate_val
        .get("type_decls")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        if t.is_null() {
            continue;
        }
        let Some(tid) = t.get("def_id").map(id_to_string) else {
            continue;
        };
        let p = t
            .pointer("/item_meta/name")
            .and_then(|v| v.as_array())
            .map(|arr| path_of(arr))
            .unwrap_or_default();
        if p.ends_with("::LazyLock") || p.ends_with("::OnceLock") {
            lazy_type_ids.insert(tid);
        }
        if t.get("kind").and_then(|v| v.as_str()) == Some("Opaque") {
            opaque_types.insert(p);
        }
    }

    let mut lazy_globals: BTreeSet<String> = BTreeSet::new();
    for g in crate_val
        .get("global_decls")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        if g.is_null() {
            continue;
        }
        let Some(mut ty) = g.get("ty") else {
            continue;
        };
        if let Some(val_arr) = ty.get("Value").and_then(|v| v.as_array())
            && let Some(inner) = val_arr.get(1)
        {
            ty = inner;
        }
        if let Some(adt_id) = ty.pointer("/Adt/id").map(id_to_string)
            && lazy_type_ids.contains(&adt_id)
            && let Some(arr) = g.pointer("/item_meta/name").and_then(|v| v.as_array())
        {
            lazy_globals.insert(path_of(arr));
        }
    }

    (lazy_globals.into_iter().collect(), opaque_types)
}

fn build_public_links(
    manifest: &Value,
    all_law_traces: &BTreeMap<(String, String), AuditItem>,
) -> Result<BTreeMap<(String, String), String>> {
    let rustdoc_paths: Vec<&str> = manifest
        .get("rustdoc")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect();
    if rustdoc_paths.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut public: HashMap<String, PublicCrate> = HashMap::new();
    for p in rustdoc_paths {
        let path = Path::new(p);
        if !path.is_file() {
            continue;
        }
        let doc: Value = serde_json::from_str(&fs::read_to_string(path)?)?;
        let root_key = doc.get("root").map(id_to_string).unwrap_or_default();
        if let Some(name) = doc
            .get("index")
            .and_then(|idx| idx.get(&root_key))
            .and_then(|r| r.get("name"))
            .and_then(|s| s.as_str())
        {
            public.insert(name.to_string(), PublicCrate::new(&doc));
        }
    }
    if public.is_empty() {
        return Ok(BTreeMap::new());
    }

    let policy = match manifest
        .get("config_path")
        .and_then(|v| v.as_str())
        .map(Path::new)
        .filter(|p| p.is_file())
    {
        Some(cfg_path) => read_policy(cfg_path)?,
        None => Default::default(),
    };

    let mut laws: BTreeMap<
        (String, String),
        (Option<String>, String, HashMap<String, FunctionNode>),
    > = BTreeMap::new();
    for ((module, law), rec) in all_law_traces {
        let mut reached: HashMap<String, FunctionNode> = HashMap::new();
        let mut root_lean: Option<String> = None;
        let suffix = format!("::laws::{law}");
        for lean in &rec.fn_order {
            let f = &rec.fns[lean];
            let rp = repo_path(module, &f.file);
            if root_lean.is_none()
                && f.rust.ends_with(&suffix)
                && rp.as_deref().is_some_and(is_lawful)
            {
                root_lean = Some(lean.clone());
            }
            reached.insert(
                lean.clone(),
                FunctionNode {
                    rust: f.rust.clone(),
                    path: rp,
                    lo: f.lo,
                    hi: f.hi,
                    calls: f.calls.clone(),
                },
            );
        }
        if root_lean.is_none() {
            root_lean = rec.fn_order.first().cloned();
        }
        if let Some(rl) = root_lean {
            let root_path = reached.get(&rl).and_then(|n| n.path.clone());
            laws.insert((module.clone(), law.clone()), (root_path, rl, reached));
        }
    }

    let ws_root = manifest
        .get("workspace_root")
        .and_then(|v| v.as_str())
        .map(Path::new);
    let mut direct_public: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    for (key, (_, root_lean, reached)) in &laws {
        let mut found = BTreeSet::new();
        for func in frontier(root_lean, reached) {
            let Some(file) = &func.path else {
                continue;
            };
            let resolved = match ws_root {
                Some(root) => root.join(file).to_string_lossy().into_owned(),
                None => file.clone(),
            };
            if let Some(cr) = crate_of(&resolved)
                && let Some(pub_crate) = public.get(&cr)
                && let Some(display) = pub_crate.find(func)
            {
                found.insert(display);
            }
        }
        direct_public.insert(key.clone(), found);
    }

    let mut bridges: HashMap<String, HashMap<String, Vec<(String, String)>>> = HashMap::new();
    for (module, ref_law, model_fn, pub_display) in &policy.refinements {
        let key = (module.clone(), ref_law.clone());
        if let Some((_, _, reached)) = laws.get(&key)
            && direct_public
                .get(&key)
                .is_some_and(|s| s.contains(pub_display))
        {
            let reached_rust: HashSet<String> = reached
                .values()
                .map(|f| strip(&f.rust).join("::"))
                .collect();
            if reached_rust.contains(model_fn) {
                bridges
                    .entry(module.clone())
                    .or_default()
                    .entry(model_fn.clone())
                    .or_default()
                    .push((pub_display.clone(), ref_law.clone()));
            }
        }
    }

    let mut known: HashMap<String, HashMap<String, bool>> = HashMap::new();
    let modules: HashSet<&String> = laws.keys().map(|(m, _)| m).collect();
    for module in modules {
        let mut m_known: HashMap<String, bool> = HashMap::new();
        if let Some(bmap) = bridges.get(module) {
            for model in bmap.keys() {
                m_known.insert(model.clone(), true);
            }
        }
        for ((m, model), stands) in &policy.models {
            if m == module && stands != "helper" {
                m_known.insert(model.clone(), false);
            }
        }
        known.insert(module.clone(), m_known);
    }

    let empty_known = HashMap::new();
    let mut out = BTreeMap::new();
    for ((module, law), (_, root_lean, reached)) in &laws {
        let key = (module.clone(), law.clone());
        let direct = &direct_public[&key];
        let mut proved: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut unlinked: BTreeSet<String> = BTreeSet::new();
        let m_known = known.get(module).unwrap_or(&empty_known);
        for model in models_run(root_lean, reached, m_known) {
            if let Some(entries) = bridges.get(module).and_then(|b| b.get(&model)) {
                for (pub_display, ref_law) in entries {
                    if !direct.contains(pub_display) {
                        proved
                            .entry(pub_display.clone())
                            .or_default()
                            .insert(ref_law.clone());
                    }
                }
            } else {
                unlinked.insert(model);
            }
        }
        let reason = policy.exceptions.get(&key).map(String::as_str);
        out.insert(key, link(direct, &proved, &unlinked, reason));
    }
    Ok(out)
}

fn load_derived(path: Option<&Path>) -> HashMap<String, Vec<String>> {
    let Some(p) = path.filter(|p| p.is_file()) else {
        return HashMap::new();
    };
    let Ok(text) = fs::read_to_string(p) else {
        return HashMap::new();
    };
    let Ok(val) = serde_json::from_str::<Value>(&text) else {
        return HashMap::new();
    };
    let mut out = HashMap::new();
    if let Some(pkgs) = val.get("packages").and_then(|v| v.as_object()) {
        for (k, v) in pkgs {
            let list: Vec<String> = v
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|s| s.as_str().map(String::from))
                .collect();
            out.insert(k.clone(), list);
        }
    }
    out
}

fn model_sources_of(manifest: &Value) -> HashMap<String, ModelSourceInfo> {
    let mut out = HashMap::new();
    for src in manifest
        .get("models")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        let source = src.get("source").and_then(|v| v.as_str()).map(String::from);
        for cr in src
            .get("crates")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str())
        {
            let versions = src
                .get("versions")
                .and_then(|v| v.get(cr))
                .cloned()
                .unwrap_or_else(|| json!({}));
            out.insert(
                cr.replace('-', "_"),
                ModelSourceInfo {
                    crate_name: cr.to_string(),
                    source: source.clone(),
                    versions,
                },
            );
        }
    }
    out
}

type ParsedTraces = HashMap<(String, String, String), Vec<(String, AuditItem)>>;

fn parse_traces(manifest: &Value) -> Result<(ParsedTraces, BTreeMap<(String, String), AuditItem>)> {
    let mut parsed: ParsedTraces = HashMap::new();
    let mut laws: BTreeMap<(String, String), AuditItem> = BTreeMap::new();
    for pkg in manifest
        .get("packages")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        for entry in pkg
            .get("entries")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let entry_name = entry
                .get("entry")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();
            for tr in entry
                .get("traces")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
            {
                let path = Path::new(tr.get("path").and_then(|v| v.as_str()).unwrap_or(""));
                let kind = tr
                    .get("kind")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string();
                let module = tr
                    .get("module")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string();
                let items = parse_audit_tsv(path, &module)?;
                if kind == "law" {
                    for (law_name, rec) in &items {
                        laws.insert((module.clone(), law_name.clone()), rec.clone());
                    }
                }
                parsed.insert((entry_name.clone(), kind, module), items);
            }
        }
    }
    Ok((parsed, laws))
}

fn sorted_functions(files: &BTreeMap<String, Vec<Value>>) -> Vec<Value> {
    files
        .iter()
        .map(|(f, fns)| {
            let mut sorted = fns.clone();
            sorted.sort_by(|a, b| {
                let a_lo = a.get("lo").and_then(|v| v.as_u64()).unwrap_or(0);
                let b_lo = b.get("lo").and_then(|v| v.as_u64()).unwrap_or(0);
                let a_rust = a.get("rust").and_then(|v| v.as_str()).unwrap_or("");
                let b_rust = b.get("rust").and_then(|v| v.as_str()).unwrap_or("");
                (a_lo, a_rust).cmp(&(b_lo, b_rust))
            });
            json!({ "file": f, "functions": sorted })
        })
        .collect()
}

#[derive(Default)]
struct Checklist {
    lawful: HashMap<&'static str, BTreeSet<String>>,
    models: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
    cfg_lawful: BTreeMap<String, Vec<Value>>,
    externals: BTreeMap<String, ExternalSummary>,
    opaque: BTreeMap<String, OpaqueSummary>,
    lazy: BTreeSet<String>,
    assumptions: Vec<Value>,
    seen: HashSet<(String, String)>,
}

impl Checklist {
    fn entry(&mut self, name: &str, assumptions: &[Assumption], lazy: &[String]) {
        for a in assumptions {
            if self.seen.insert((name.to_string(), a.option.clone())) {
                let mut obj = serde_json::to_value(a).unwrap_or_else(|_| json!({}));
                if let Some(m) = obj.as_object_mut() {
                    m.insert("entry".into(), Value::String(name.to_string()));
                }
                self.assumptions.push(obj);
            }
        }
        for g in lazy {
            self.lazy.insert(g.clone());
        }
    }

    fn tiers(&self) -> Map<String, Value> {
        let mut counts: HashMap<&str, usize> = HashMap::new();
        for v in self.externals.values() {
            *counts.entry(v.tier.as_str()).or_insert(0) += 1;
        }
        for v in self.opaque.values() {
            *counts.entry(v.tier.as_str()).or_insert(0) += 1;
        }
        for a in &self.assumptions {
            if let Some(t) = a.get("tier").and_then(|v| v.as_str()) {
                *counts.entry(t).or_insert(0) += 1;
            }
        }
        if !self.cfg_lawful.is_empty() {
            *counts.entry("target").or_insert(0) += self.cfg_lawful.len();
        }
        let mut out = Map::new();
        for &tier in TIERS {
            out.insert(
                tier.to_string(),
                Value::Number((*counts.get(tier).unwrap_or(&0) as u64).into()),
            );
        }
        out
    }

    fn summary(&self, model_sources: &HashMap<String, ModelSourceInfo>) -> Map<String, Value> {
        let mut lawful_by_role = Map::new();
        for &r in ROLES {
            if let Some(files) = self.lawful.get(r)
                && !files.is_empty()
            {
                lawful_by_role.insert(
                    r.to_string(),
                    Value::Array(files.iter().cloned().map(Value::String).collect()),
                );
            }
        }

        let model_crates: Vec<Value> = self
            .models
            .iter()
            .map(|(mc, fmap)| {
                let info = model_sources.get(mc);
                let mut files_obj = Map::new();
                for (f, fns) in fmap {
                    files_obj.insert(
                        f.clone(),
                        Value::Array(fns.iter().cloned().map(Value::String).collect()),
                    );
                }
                json!({
                    "crate": info.map(|i| i.crate_name.as_str()).unwrap_or(mc.as_str()),
                    "source": info.and_then(|i| i.source.as_deref()),
                    "versions": info.map(|i| i.versions.clone()).unwrap_or_else(|| json!({})),
                    "files": files_obj,
                })
            })
            .collect();

        let abstract_externals: Vec<Value> = self
            .externals
            .iter()
            .map(|(k, v)| {
                json!({
                    "key": k,
                    "pattern": v.pattern,
                    "comment": v.comment,
                    "tier": v.tier,
                    "laws": v.laws.iter().cloned().collect::<Vec<_>>(),
                })
            })
            .collect();

        let opaque_types: Vec<Value> = self
            .opaque
            .values()
            .map(|v| {
                json!({
                    "rust": v.rust,
                    "lean": v.lean,
                    "source": v.source,
                    "tier": v.tier,
                    "laws": v.laws.iter().cloned().collect::<Vec<_>>(),
                })
            })
            .collect();

        let mut out = Map::new();
        let cfg_lawful_changes: Vec<Value> = self
            .cfg_lawful
            .iter()
            .map(|(f, items)| json!({ "file": f, "items": items }))
            .collect();
        out.insert("lawful_files_by_role".into(), Value::Object(lawful_by_role));
        out.insert("model_crates".into(), Value::Array(model_crates));
        out.insert(
            "cfg_lawful_changes".into(),
            Value::Array(cfg_lawful_changes),
        );
        out.insert(
            "abstract_externals".into(),
            Value::Array(abstract_externals),
        );
        out.insert("opaque_types".into(), Value::Array(opaque_types));
        out.insert(
            "lazy_globals".into(),
            Value::Array(self.lazy.iter().cloned().map(Value::String).collect()),
        );
        out.insert(
            "package_assumptions".into(),
            Value::Array(self.assumptions.clone()),
        );
        out.insert("tiers".into(), Value::Object(self.tiers()));
        out
    }
}

/// A Rust type or trait as its last names: without the modules of its paths, and without its
/// generic arguments.
pub fn short(text: &str) -> String {
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    let mod_re = MOD_RE.get_or_init(|| Regex::new(r"(?:\w+::)+").unwrap());
    let mut out = String::new();
    let mut depth = 0i32;
    for c in text.chars() {
        if c == '<' {
            depth += 1;
        }
        if depth == 0 {
            out.push(c);
        }
        if c == '>' {
            depth -= 1;
        }
    }
    mod_re.replace_all(&out, "").into_owned()
}

/// What a reached definition is, and the name the report shows for it.
pub fn describe(rust: &str, is_type: bool) -> (&'static str, String) {
    let elements = pattern_elements(rust);
    let last = elements.last().map(String::as_str).unwrap_or("");
    if last.starts_with("{impl ") && last.ends_with('}') {
        return ("impl", short(&last[1..last.len() - 1]));
    }
    if is_type {
        return ("type", format!("type {}", short(last)));
    }
    if last.starts_with('{') && elements.len() > 1 {
        return (
            "fn",
            format!("{}::{last}", short(&elements[elements.len() - 2])),
        );
    }
    ("fn", short(last))
}

fn meta_mentions_lawful(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::Path(p) => p.is_ident("lawful"),
        syn::Meta::List(list) => list
            .parse_args_with(
                syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
            )
            .is_ok_and(|nested| nested.iter().any(meta_mentions_lawful)),
        syn::Meta::NameValue(_) => false,
    }
}

fn item_attrs(item: &syn::Item) -> &[syn::Attribute] {
    match item {
        syn::Item::Const(i) => &i.attrs,
        syn::Item::Enum(i) => &i.attrs,
        syn::Item::ExternCrate(i) => &i.attrs,
        syn::Item::Fn(i) => &i.attrs,
        syn::Item::ForeignMod(i) => &i.attrs,
        syn::Item::Impl(i) => &i.attrs,
        syn::Item::Macro(i) => &i.attrs,
        syn::Item::Mod(i) => &i.attrs,
        syn::Item::Static(i) => &i.attrs,
        syn::Item::Struct(i) => &i.attrs,
        syn::Item::Trait(i) => &i.attrs,
        syn::Item::TraitAlias(i) => &i.attrs,
        syn::Item::Type(i) => &i.attrs,
        syn::Item::Union(i) => &i.attrs,
        syn::Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

fn is_lawful_wiring(item: &syn::Item) -> bool {
    match item {
        syn::Item::Mod(m) => {
            if m.ident == "lawful" {
                return true;
            }
            m.attrs.iter().any(|a| {
                a.path().is_ident("path") && a.meta.to_token_stream().to_string().contains("lawful")
            })
        }
        syn::Item::Use(u) => u.tree.to_token_stream().to_string().contains("lawful"),
        _ => false,
    }
}

fn is_pure_test_cfg(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("cfg")
            && a.parse_args::<syn::Meta>()
                .is_ok_and(|m| matches!(m, syn::Meta::Path(ref p) if p.is_ident("test")))
    })
}

fn format_cfg(attr: &syn::Attribute) -> String {
    let raw = attr.to_token_stream().to_string();
    raw.replace(" (", "(")
        .replace("( ", "(")
        .replace(" )", ")")
        .replace(" ,", ",")
        .replace("# [", "#[")
        .replace(" ]", "]")
}

fn first_doc_line(attrs: &[syn::Attribute]) -> Option<String> {
    for attr in attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        if let syn::Meta::NameValue(nv) = &attr.meta
            && let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) = &nv.value
        {
            let trimmed = s.value().trim().to_string();
            if !trimmed.is_empty() {
                return Some(trimmed);
            }
        }
    }
    None
}

fn item_label(item: &syn::Item) -> String {
    match item {
        syn::Item::Struct(i) => format!("struct {}", i.ident),
        syn::Item::Enum(i) => format!("enum {}", i.ident),
        syn::Item::Union(i) => format!("union {}", i.ident),
        syn::Item::Fn(i) => format!("fn {}", i.sig.ident),
        syn::Item::Trait(i) => format!("trait {}", i.ident),
        syn::Item::TraitAlias(i) => format!("trait {}", i.ident),
        syn::Item::Type(i) => format!("type {}", i.ident),
        syn::Item::Const(i) => format!("const {}", i.ident),
        syn::Item::Static(i) => format!("static {}", i.ident),
        syn::Item::Mod(i) => format!("mod {}", i.ident),
        syn::Item::Impl(i) => {
            let self_ty = short(&i.self_ty.to_token_stream().to_string().replace(' ', ""));
            if let Some((_, path, _)) = &i.trait_ {
                let tr = short(&path.to_token_stream().to_string().replace(' ', ""));
                format!("impl {tr} for {self_ty}")
            } else {
                format!("impl {self_ty}")
            }
        }
        syn::Item::Macro(i) => i
            .ident
            .as_ref()
            .map(|id| format!("macro {id}"))
            .unwrap_or_else(|| "macro".into()),
        _ => "item".into(),
    }
}

fn collect_cfg_lawful_items(items: &[syn::Item], out: &mut Vec<Value>) {
    for item in items {
        let attrs = item_attrs(item);
        if is_pure_test_cfg(attrs) {
            continue;
        }
        let lawful_cfgs: Vec<String> = attrs
            .iter()
            .filter(|a| {
                a.path().is_ident("cfg")
                    && a.parse_args::<syn::Meta>()
                        .is_ok_and(|m| meta_mentions_lawful(&m))
            })
            .map(format_cfg)
            .collect();
        if !lawful_cfgs.is_empty() {
            if !is_lawful_wiring(item) {
                let span = item.span();
                let lo = span.start().line as u64;
                let hi = span.end().line as u64;
                out.push(json!({
                    "cfg": lawful_cfgs.join(" "),
                    "item": item_label(item),
                    "lo": lo,
                    "hi": hi,
                    "doc": first_doc_line(attrs),
                }));
            }
            continue;
        }
        if let syn::Item::Mod(m) = item
            && let Some((_, inner)) = &m.content
        {
            collect_cfg_lawful_items(inner, out);
        }
    }
}

/// Find production items gated by a `#[cfg(...)]` mentioning `lawful` (excluding `mod lawful`
/// and `use ...lawful...` wiring) in a Rust source file.
pub fn cfg_lawful_items(path: &Path) -> Vec<Value> {
    let Ok(src) = fs::read_to_string(path) else {
        return Vec::new();
    };
    let Ok(parsed) = syn::parse_file(&src) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    collect_cfg_lawful_items(&parsed.items, &mut out);
    out
}

#[allow(clippy::type_complexity)]
fn reached_code(
    module: &str,
    rec: &AuditItem,
    checklist: &mut Checklist,
) -> (
    HashMap<&'static str, BTreeMap<String, Vec<Value>>>,
    BTreeMap<String, BTreeMap<String, Vec<Value>>>,
    BTreeSet<String>,
    Option<String>,
    Option<[u64; 2]>,
) {
    let mut lawful: HashMap<&'static str, BTreeMap<String, Vec<Value>>> = HashMap::new();
    let mut models: BTreeMap<String, BTreeMap<String, Vec<Value>>> = BTreeMap::new();
    let mut prod_files: BTreeSet<String> = BTreeSet::new();
    let mut item_file: Option<String> = None;
    let mut item_lines: Option<[u64; 2]> = None;

    for lean in &rec.fn_order {
        let f = &rec.fns[lean];
        if item_file.is_none() && !f.file.is_empty() {
            item_file = Some(repo_path(module, &f.file).unwrap_or_else(|| f.file.clone()));
            item_lines = Some([f.lo, f.hi]);
        }
        let (kind, name) = describe(&f.rust, rec.types.contains(lean));
        let function = json!({
            "rust": f.rust,
            "kind": kind,
            "name": name,
            "lo": f.lo,
            "hi": f.hi,
        });
        if let Some((mcrate, mfile)) = parse_model_path(&f.file) {
            models
                .entry(mcrate.clone())
                .or_default()
                .entry(mfile.clone())
                .or_default()
                .push(function);
            checklist
                .models
                .entry(mcrate)
                .or_default()
                .entry(mfile)
                .or_default()
                .insert(f.rust.clone());
            continue;
        }
        if let Some(rp) = repo_path(module, &f.file) {
            if is_lawful(&rp) {
                let r = role(&rp);
                lawful
                    .entry(r)
                    .or_default()
                    .entry(rp.clone())
                    .or_default()
                    .push(function);
                checklist.lawful.entry(r).or_default().insert(rp);
            } else if rp.ends_with(".rs") {
                prod_files.insert(rp);
            }
        }
    }

    (lawful, models, prod_files, item_file, item_lines)
}

fn externals_used(
    item_name: &str,
    rec: &AuditItem,
    patterns: &[String],
    comments: &HashMap<String, String>,
    checklist: &mut Checklist,
    workspace: &HashSet<String>,
) -> Vec<Value> {
    let mut used = Vec::new();
    for ext in &rec.externals {
        let rust_opt = if ext.rust.is_empty() {
            None
        } else {
            Some(ext.rust.as_str())
        };
        let pat = match_external_pattern(&ext.field, rust_opt, patterns).map(String::from);
        let comment = pat.as_deref().and_then(|p| comments.get(p)).cloned();
        let tier_target = pat.as_deref().or(rust_opt).unwrap_or("");
        let tier = tier_of(tier_target, workspace).to_string();
        used.push(json!({
            "field": ext.field,
            "rust": rust_opt,
            "pattern": pat,
            "comment": comment,
            "tier": tier,
        }));
        let key = pat.clone().unwrap_or_else(|| ext.field.clone());
        let noted = checklist.externals.entry(key).or_default();
        noted.pattern = pat;
        noted.tier = tier;
        if let Some(c) = comment {
            noted.comment = Some(c);
        }
        noted.laws.insert(item_name.to_string());
    }
    used
}

fn opaque_types_used(
    item_name: &str,
    rec: &AuditItem,
    explicit: &[Regex],
    derived: &[Regex],
    checklist: &mut Checklist,
    workspace: &HashSet<String>,
) -> Vec<Value> {
    let mut used = Vec::new();
    for ot in &rec.opaque_types {
        let target = if !ot.rust.is_empty() {
            strip(&ot.rust).join("::")
        } else {
            ot.lean.clone()
        };
        let src = if explicit.iter().any(|rx| rx.is_match(&target)) {
            "explicit (lawful.toml)"
        } else if derived.iter().any(|rx| rx.is_match(&target)) {
            "derived (derived.json)"
        } else {
            "external"
        };
        let rust_opt = if ot.rust.is_empty() {
            None
        } else {
            Some(ot.rust.clone())
        };
        let tier = tier_of(&target, workspace).to_string();
        used.push(json!({
            "rust": rust_opt,
            "lean": ot.lean,
            "source": src,
            "tier": tier,
        }));
        let key = rust_opt.clone().unwrap_or_else(|| ot.lean.clone());
        let entry = checklist
            .opaque
            .entry(key)
            .or_insert_with(|| OpaqueSummary {
                rust: rust_opt,
                lean: ot.lean.clone(),
                source: src.to_string(),
                tier,
                laws: BTreeSet::new(),
            });
        entry.laws.insert(item_name.to_string());
    }
    used
}

struct Context<'a> {
    comments: &'a HashMap<String, String>,
    derived_data: &'a HashMap<String, Vec<String>>,
    model_sources: &'a HashMap<String, ModelSourceInfo>,
    parsed_traces: &'a ParsedTraces,
    links: &'a BTreeMap<(String, String), String>,
    workspace: &'a HashSet<String>,
    workspace_root: Option<&'a Path>,
    cfg_lawful_cache: RefCell<HashMap<String, Vec<Value>>>,
}

fn analyze_entry(entry: &Value, ctx: &Context<'_>, checklist: &mut Checklist) -> Vec<Value> {
    let entry_name = entry.get("entry").and_then(|v| v.as_str()).unwrap_or("");
    let silence_tracing = entry
        .get("silence_tracing")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let charon: Vec<String> = entry
        .get("charon")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(String::from))
        .collect();
    let aeneas: Vec<String> = entry
        .get("aeneas")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(String::from))
        .collect();

    let (pkg_assumptions, explicit_opaque, abstract_externals) =
        classify_options(silence_tracing, &charon, &aeneas, ctx.workspace);
    let derived_opaque: Vec<&str> = ctx
        .derived_data
        .get(entry_name)
        .into_iter()
        .flatten()
        .filter_map(|o| o.strip_prefix("--opaque="))
        .collect();
    let explicit_re: Vec<Regex> = explicit_opaque
        .iter()
        .map(|p| pattern_to_regex(p))
        .collect();
    let derived_re: Vec<Regex> = derived_opaque.iter().map(|p| pattern_to_regex(p)).collect();

    let llbc_path = entry.get("llbc").and_then(|v| v.as_str()).map(Path::new);
    let (lazy_globals, _) = llbc_info(llbc_path);
    checklist.entry(entry_name, &pkg_assumptions, &lazy_globals);

    let pkg_assumptions_json: Vec<Value> = pkg_assumptions
        .iter()
        .map(|a| serde_json::to_value(a).unwrap_or_else(|_| json!({})))
        .collect();

    let mut laws = Vec::new();
    for tr in entry
        .get("traces")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        let kind = tr.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        let module = tr.get("module").and_then(|v| v.as_str()).unwrap_or("");
        let key = (entry_name.to_string(), kind.to_string(), module.to_string());
        let Some(items) = ctx.parsed_traces.get(&key) else {
            continue;
        };
        for (item_name, rec) in items {
            let (lawful, models, prod_files, item_file, item_lines) =
                reached_code(module, rec, checklist);
            let mut cfg_lawful_changes = Vec::new();
            if let Some(ws_root) = ctx.workspace_root {
                for pf in &prod_files {
                    let found = {
                        let mut cache = ctx.cfg_lawful_cache.borrow_mut();
                        cache
                            .entry(pf.clone())
                            .or_insert_with(|| cfg_lawful_items(&ws_root.join(pf)))
                            .clone()
                    };
                    if !found.is_empty() {
                        checklist
                            .cfg_lawful
                            .entry(pf.clone())
                            .or_insert_with(|| found.clone());
                        cfg_lawful_changes.push(json!({ "file": pf, "items": found }));
                    }
                }
            }
            let mut lawful_code = Map::new();
            for &r in ROLES {
                if let Some(files) = lawful.get(r)
                    && !files.is_empty()
                {
                    lawful_code.insert(r.to_string(), Value::Array(sorted_functions(files)));
                }
            }
            let model_crates: Vec<Value> = models
                .iter()
                .map(|(mcrate, files)| {
                    let info = ctx.model_sources.get(mcrate);
                    json!({
                        "crate": info.map(|i| i.crate_name.as_str()).unwrap_or(mcrate.as_str()),
                        "source": info.and_then(|i| i.source.as_deref()),
                        "versions": info.map(|i| i.versions.clone()).unwrap_or_else(|| json!({})),
                        "files": sorted_functions(files),
                    })
                })
                .collect();
            let link_str = if kind == "law" {
                ctx.links
                    .get(&(module.to_string(), item_name.clone()))
                    .cloned()
                    .unwrap_or_default()
            } else {
                String::new()
            };
            laws.push(json!({
                "name": item_name,
                "kind": kind,
                "module": module,
                "entry": entry_name,
                "file": item_file,
                "lines": item_lines,
                "link_to_production": link_str,
                "assumed_traits": rec.assumed_traits,
                "lawful_code": lawful_code,
                "model_crates": model_crates,
                "cfg_lawful_changes": cfg_lawful_changes,
                "abstract_externals": externals_used(
                    item_name,
                    rec,
                    &abstract_externals,
                    ctx.comments,
                    checklist,
                    ctx.workspace,
                ),
                "opaque_types": opaque_types_used(
                    item_name,
                    rec,
                    &explicit_re,
                    &derived_re,
                    checklist,
                    ctx.workspace,
                ),
                "opaque_fns_count": rec.opaque_fns.len(),
                "lazy_globals": lazy_globals,
                "package_assumptions": pkg_assumptions_json,
            }));
        }
    }
    laws
}

/// Keep the links of the laws of `modules` in the TSV file at `path`, beside those that it holds
/// of other modules: module, law and link.
pub fn save_links(
    path: &Path,
    links: &BTreeMap<(String, String), String>,
    modules: &HashSet<String>,
) -> Result<()> {
    let mut rows: Vec<[String; 3]> = Vec::new();
    if path.is_file() {
        for line in fs::read_to_string(path)?.lines() {
            let parts: Vec<&str> = line.splitn(3, '\t').collect();
            if parts.len() == 3 && !modules.contains(parts[0]) {
                rows.push([
                    parts[0].to_string(),
                    parts[1].to_string(),
                    parts[2].to_string(),
                ]);
            }
        }
    }
    for ((module, law), text) in links {
        let link_text = if text.is_empty() {
            "NONE".to_string()
        } else {
            text.clone()
        };
        rows.push([module.clone(), law.clone(), link_text]);
    }
    rows.sort();
    let mut out = String::new();
    for row in rows {
        out.push_str(&row[0]);
        out.push('\t');
        out.push_str(&row[1]);
        out.push('\t');
        out.push_str(&row[2]);
        out.push('\n');
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, out)?;
    Ok(())
}

/// Produce the structured audit report JSON value from the input manifest.
pub fn analyze(manifest: &Value, links_path: Option<&Path>) -> Result<Value> {
    let model_sources = model_sources_of(manifest);
    let (parsed_traces, law_traces) = parse_traces(manifest)?;
    let links = build_public_links(manifest, &law_traces)?;
    if let Some(lp) = links_path {
        let modules: HashSet<String> = law_traces.keys().map(|(m, _)| m.clone()).collect();
        save_links(lp, &links, &modules)?;
    }
    let config_path = manifest
        .get("config_path")
        .and_then(|v| v.as_str())
        .map(Path::new);
    let derived_path = manifest
        .get("derived_path")
        .and_then(|v| v.as_str())
        .map(Path::new);
    let comments = extract_toml_comments(config_path);
    let derived_data = load_derived(derived_path);
    let workspace: HashSet<String> = manifest
        .get("workspace_crates")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str().map(String::from))
        .collect();

    let workspace_root = manifest
        .get("workspace_root")
        .and_then(|v| v.as_str())
        .map(Path::new);
    let ctx = Context {
        comments: &comments,
        derived_data: &derived_data,
        model_sources: &model_sources,
        parsed_traces: &parsed_traces,
        links: &links,
        workspace: &workspace,
        workspace_root,
        cfg_lawful_cache: RefCell::new(HashMap::new()),
    };

    let mut packages = Vec::new();
    for pkg in manifest
        .get("packages")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        let mut checklist = Checklist::default();
        let mut laws = Vec::new();
        let mut entry_names = Vec::new();
        let mut contracts: BTreeSet<String> = BTreeSet::new();
        for entry in pkg
            .get("entries")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            if let Some(en) = entry.get("entry").and_then(|v| v.as_str()) {
                entry_names.push(en.to_string());
            }
            for c in entry
                .get("contracts")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str())
            {
                contracts.insert(c.to_string());
            }
            laws.extend(analyze_entry(entry, &ctx, &mut checklist));
        }
        let contracts_list: Vec<String> = contracts.into_iter().collect();
        let specs = pkg
            .get("specs")
            .and_then(|v| v.as_array())
            .cloned()
            .unwrap_or_default();
        let mut spec_by_law: HashMap<String, Value> = HashMap::new();
        for sp in &specs {
            if let Some(law_name) = sp.get("law").and_then(|v| v.as_str()) {
                let short = law_name.rsplit("::").next().unwrap_or(law_name);
                spec_by_law.insert(short.to_string(), sp.clone());
            }
        }
        for law in &mut laws {
            if let Some(name) = law.get("name").and_then(|v| v.as_str())
                && let Some(sp) = spec_by_law.get(name)
                && let Some(obj) = law.as_object_mut()
            {
                obj.insert("spec".into(), sp.clone());
            }
        }
        let mut summary = checklist.summary(&model_sources);
        summary.insert(
            "laws_count".into(),
            Value::Number((laws.len() as u64).into()),
        );
        packages.push(json!({
            "package": pkg.get("package").cloned().unwrap_or(Value::Null),
            "crate": pkg.get("crate").cloned().unwrap_or(Value::Null),
            "entries": entry_names,
            "contracts": contracts_list,
            "summary": summary,
            "specs": specs,
            "laws": laws,
        }));
    }

    Ok(json!({
        "schema_version": 1,
        "metadata": {
            "git_rev": manifest.get("git_rev").cloned().unwrap_or(Value::Null),
            "proved": manifest.get("proved").and_then(|v| v.as_bool()).unwrap_or(false),
            "spec_checked": manifest.get("spec_checked").and_then(|v| v.as_bool()).unwrap_or(false),
            "cargo_lawful_version": manifest.get("cargo_lawful_version").cloned().unwrap_or(Value::Null),
            "release": manifest.get("release").cloned().unwrap_or(Value::Null),
            "lean_models": manifest.get("lean_models").cloned().unwrap_or(Value::Null),
            "lint_diff_baseline": manifest.get("lint_diff_baseline").cloned().unwrap_or(Value::Null),
            "models": manifest.get("models").cloned().unwrap_or_else(|| json!([])),
        },
        "packages": packages,
    }))
}

fn code(items: &[String]) -> String {
    items
        .iter()
        .map(|item| format!("`{item}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_header(report: &Value) -> Vec<String> {
    let meta = &report["metadata"];
    let pkg_names: Vec<&str> = report["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|p| p.get("package").and_then(|v| v.as_str()))
        .collect();
    let proved = meta
        .get("proved")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let mut out = vec![
        format!("# Lawful Audit Report: {}", pkg_names.join(", ")),
        String::new(),
        "## Shared Trusted Computing Base".to_string(),
        String::new(),
        format!(
            "- **Proved (current proofs):** {}",
            if proved { "yes" } else { "no (extracted only)" }
        ),
    ];
    if meta.get("spec_checked").and_then(|v| v.as_bool()).unwrap_or(false) {
        let all_specs: Vec<&Value> = report["packages"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|p| p.get("specs").and_then(|v| v.as_array()))
            .flatten()
            .collect();
        let verified = all_specs
            .iter()
            .filter(|s| s.get("verified").and_then(|v| v.as_bool()) == Some(true))
            .count();
        out.push(format!(
            "- **Functional specifications (`--spec`):** checked ({verified}/{} verified)",
            all_specs.len()
        ));
    }
    if let Some(rev) = meta.get("git_rev").and_then(|v| v.as_str())
        && !rev.is_empty()
    {
        out.push(format!("- **Workspace revision:** `{rev}`"));
    }
    let version = meta
        .get("cargo_lawful_version")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let release = meta.get("release").and_then(|v| v.as_str()).unwrap_or("");
    out.push(format!("- **cargo-lawful:** `{version}`"));
    out.push(format!("- **Charon / Aeneas release:** `{release}`"));
    if let Some(baseline) = meta.get("lint_diff_baseline").and_then(|v| v.as_str())
        && !baseline.is_empty()
    {
        out.push(format!("- **Production diff baseline:** `{baseline}`"));
    }
    if let Some(lm) = meta.get("lean_models").and_then(|v| v.as_str())
        && !lm.is_empty()
    {
        out.push(format!("- **Lean models:** `{lm}`"));
    }
    if let Some(models) = meta.get("models").and_then(|v| v.as_array())
        && !models.is_empty()
    {
        out.push("- **Rust crate models:**".to_string());
        for m in models {
            let src = m.get("source").and_then(|v| v.as_str()).unwrap_or("");
            let crates: Vec<String> = m
                .get("crates")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str().map(String::from))
                .collect();
            let rendered_crates = if crates.is_empty() {
                "(none)".to_string()
            } else {
                code(&crates)
            };
            out.push(format!("  - {src}: {rendered_crates}"));
        }
    }
    out.push(String::new());
    out
}

fn render_table(laws: &[Value]) -> Vec<String> {
    let has_specs = laws.iter().any(|l| l.get("spec").is_some_and(|v| !v.is_null()));
    let mut out = if has_specs {
        vec![
            "| Law | Link to production | Functional spec | Model crates | `-abstract-externals` | Opaque types |"
                .to_string(),
            "| --- | --- | --- | --- | ---: | ---: |".to_string(),
        ]
    } else {
        vec![
            "| Law | Link to production | Model crates | `-abstract-externals` | Opaque types |"
                .to_string(),
            "| --- | --- | --- | ---: | ---: |".to_string(),
        ]
    };
    for law in laws {
        let name = law.get("name").and_then(|v| v.as_str()).unwrap_or("");
        let kind = law.get("kind").and_then(|v| v.as_str()).unwrap_or("");
        let label = if kind == "trait_law" {
            format!("`{name}` _(trait law)_")
        } else {
            format!("`{name}`")
        };
        let link_str = law
            .get("link_to_production")
            .and_then(|v| v.as_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("—");
        let mc_names: Vec<String> = law
            .get("model_crates")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
            .filter_map(|m| m.get("crate").and_then(|v| v.as_str()).map(String::from))
            .collect();
        let mc_str = if mc_names.is_empty() {
            "—".to_string()
        } else {
            code(&mc_names)
        };
        let ext_len = law
            .get("abstract_externals")
            .and_then(|v| v.as_array())
            .map(|a| a.len())
            .unwrap_or(0);
        let opq_len = law
            .get("opaque_types")
            .and_then(|v| v.as_array())
            .map(|a| a.len())
            .unwrap_or(0);
        if has_specs {
            let sp_cell = law
                .get("spec")
                .filter(|v| !v.is_null())
                .map(|sp| {
                    let mode = sp.get("unambiguity").and_then(|v| v.as_str()).unwrap_or("");
                    let cnt = sp.get("proved_count").and_then(|v| v.as_u64()).unwrap_or(0);
                    format!("{mode} ({cnt}/5)")
                })
                .unwrap_or_else(|| "—".to_string());
            out.push(format!(
                "| {label} | {link_str} | {sp_cell} | {mc_str} | {ext_len} | {opq_len} |"
            ));
        } else {
            out.push(format!(
                "| {label} | {link_str} | {mc_str} | {ext_len} | {opq_len} |"
            ));
        }
    }
    out.push(String::new());
    out
}

fn render_tiers(summary: &Value) -> Vec<String> {
    let counts = &summary["tiers"];
    let parts: Vec<String> = TIERS
        .iter()
        .map(|&tier| {
            let n = counts.get(tier).and_then(|v| v.as_u64()).unwrap_or(0);
            format!("{n} about {}", tier_name(tier))
        })
        .collect();
    vec![
        format!("**Assumptions:** {}.", parts.join(", ")),
        String::new(),
    ]
}

fn render_shared(summary: &Value) -> Vec<String> {
    let mut out = Vec::new();
    for g in summary
        .get("lazy_globals")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
    {
        out.push(format!(
            "- **`LazyLock` / `OnceLock` static (assumed deterministic and effect-free):** `{g}`"
        ));
    }
    for a in summary
        .get("package_assumptions")
        .and_then(|v| v.as_array())
        .into_iter()
        .flatten()
    {
        let opt = a.get("option").and_then(|v| v.as_str()).unwrap_or("");
        let entry = a.get("entry").and_then(|v| v.as_str()).unwrap_or("");
        let tier = a.get("tier").and_then(|v| v.as_str()).unwrap_or("");
        let assumption = a.get("assumption").and_then(|v| v.as_str()).unwrap_or("");
        out.push(format!(
            "- **Option** `{opt}` ({entry}, about {}): {assumption}",
            tier_name(tier)
        ));
    }
    if out.is_empty() {
        Vec::new()
    } else {
        let mut res = vec!["#### Every law".to_string(), String::new()];
        res.extend(out);
        res.push(String::new());
        res
    }
}

fn by_comment(externals: &[Value]) -> Vec<((String, Option<String>), Vec<String>)> {
    let mut groups: Vec<((String, Option<String>), Vec<String>)> = Vec::new();
    let mut idx: HashMap<(String, Option<String>), usize> = HashMap::new();
    for ext in externals {
        let tier = ext
            .get("tier")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let comment = ext
            .get("comment")
            .and_then(|v| v.as_str())
            .map(String::from);
        let name = ext
            .get("pattern")
            .and_then(|v| v.as_str())
            .or_else(|| ext.get("field").and_then(|v| v.as_str()))
            .unwrap_or("")
            .to_string();
        let key = (tier, comment);
        if let Some(&pos) = idx.get(&key) {
            groups[pos].1.push(name);
        } else {
            idx.insert(key.clone(), groups.len());
            groups.push((key, vec![name]));
        }
    }
    groups
}

fn render_functions(prefix: &str, files: &[Value]) -> Vec<String> {
    files
        .iter()
        .map(|f| {
            let file = f.get("file").and_then(|v| v.as_str()).unwrap_or("");
            let fns: Vec<String> = f
                .get("functions")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .map(|func| {
                    let name = func.get("name").and_then(|v| v.as_str()).unwrap_or("");
                    let lo = func.get("lo").and_then(|v| v.as_u64()).unwrap_or(0);
                    let hi = func.get("hi").and_then(|v| v.as_u64()).unwrap_or(0);
                    format!("`{name}` ({lo}-{hi})")
                })
                .collect();
            format!("  - {prefix}`{file}`: {}", fns.join(", "))
        })
        .collect()
}

fn render_law(law: &Value) -> Vec<String> {
    let name = law.get("name").and_then(|v| v.as_str()).unwrap_or("");
    let loc = match (
        law.get("file").and_then(|v| v.as_str()),
        law.get("lines").and_then(|v| v.as_array()),
    ) {
        (Some(f), Some(lines)) if !f.is_empty() && lines.len() >= 2 => {
            let lo = lines[0].as_u64().unwrap_or(0);
            let hi = lines[1].as_u64().unwrap_or(0);
            format!(" (`{f}:{lo}-{hi}`)")
        }
        _ => String::new(),
    };
    let mut out = vec![format!("#### `{name}`{loc}"), String::new()];

    if let Some(link_str) = law.get("link_to_production").and_then(|v| v.as_str())
        && !link_str.is_empty()
    {
        out.push(format!("- **Link to production:** {link_str}"));
    }

    if let Some(sp) = law.get("spec").filter(|v| !v.is_null()) {
        let mode = sp.get("unambiguity").and_then(|v| v.as_str()).unwrap_or("");
        let cnt = sp.get("proved_count").and_then(|v| v.as_u64()).unwrap_or(0);
        let cks = sp.get("checks").and_then(|v| v.as_object());
        let detail = [
            "non_vacuity",
            "domain_coverage",
            "existence",
            "unambiguity",
            "conformance",
        ]
        .iter()
        .map(|k| {
            let v = cks
                .and_then(|m| m.get(*k))
                .and_then(|v| v.as_str())
                .unwrap_or("missing");
            format!("{k}={v}")
        })
        .collect::<Vec<_>>()
        .join(", ");
        let circ = sp
            .get("circular")
            .and_then(|v| v.as_array())
            .is_some_and(|a| !a.is_empty());
        out.push(format!(
            "- **Functional specification:** {mode} ({cnt}/5 proved: {detail}; circular: {})",
            if circ { "yes" } else { "no" }
        ));
    }

    if let Some(ats) = law.get("assumed_traits").and_then(|v| v.as_array())
        && !ats.is_empty()
    {
        out.push("- **Assumed traits:**".to_string());
        for at in ats {
            let tr = at.get("trait").and_then(|v| v.as_str()).unwrap_or("");
            let tl = at.get("trait_law").and_then(|v| v.as_str()).unwrap_or("");
            let at_loc = match at.get("file").and_then(|v| v.as_str()) {
                Some(f) if !f.is_empty() => {
                    let lo = at.get("lo").and_then(|v| v.as_u64()).unwrap_or(0);
                    let hi = at.get("hi").and_then(|v| v.as_u64()).unwrap_or(0);
                    format!(" (`{f}:{lo}-{hi}`)")
                }
                _ => String::new(),
            };
            out.push(format!("  - `{tr}::{tl}`{at_loc}"));
        }
    }

    if let Some(lc) = law.get("lawful_code").and_then(|v| v.as_object())
        && !lc.is_empty()
    {
        out.push("- **Trusted `lawful/` code:**".to_string());
        for &r in ROLES {
            if let Some(files) = lc.get(r).and_then(|v| v.as_array()) {
                out.extend(render_functions(&format!("[{r}] "), files));
            }
        }
    }

    if let Some(mcs) = law.get("model_crates").and_then(|v| v.as_array())
        && !mcs.is_empty()
    {
        out.push("- **Third-party crate models:**".to_string());
        for mc in mcs {
            let cr = mc.get("crate").and_then(|v| v.as_str()).unwrap_or("");
            if let Some(files) = mc.get("files").and_then(|v| v.as_array()) {
                out.extend(render_functions(&format!("`{cr}` / "), files));
            }
        }
    }

    if let Some(changes) = law.get("cfg_lawful_changes").and_then(|v| v.as_array())
        && !changes.is_empty()
    {
        out.push("- **Production `cfg(lawful)` changes:**".to_string());
        for entry in changes {
            let file = entry.get("file").and_then(|v| v.as_str()).unwrap_or("");
            let items: Vec<String> = entry
                .get("items")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .map(|i| {
                    let cfg = i.get("cfg").and_then(|v| v.as_str()).unwrap_or("");
                    let item = i.get("item").and_then(|v| v.as_str()).unwrap_or("");
                    let lo = i.get("lo").and_then(|v| v.as_u64()).unwrap_or(0);
                    let hi = i.get("hi").and_then(|v| v.as_u64()).unwrap_or(0);
                    format!("`{cfg}` `{item}` ({lo}-{hi})")
                })
                .collect();
            out.push(format!("  - `{file}`: {}", items.join(", ")));
        }
    }

    if let Some(exts) = law.get("abstract_externals").and_then(|v| v.as_array()) {
        for ((tier, comment), names) in by_comment(exts) {
            let suffix = match comment {
                Some(c) if !c.is_empty() => format!(" — {c}"),
                _ => String::new(),
            };
            out.push(format!(
                "- **`-abstract-externals` (about {}):** {}{suffix}",
                tier_name(&tier),
                code(&names)
            ));
        }
    }

    if let Some(ots) = law.get("opaque_types").and_then(|v| v.as_array())
        && !ots.is_empty()
    {
        let items: Vec<String> = ots
            .iter()
            .map(|ot| {
                let display = ot
                    .get("rust")
                    .and_then(|v| v.as_str())
                    .filter(|s| !s.is_empty())
                    .or_else(|| ot.get("lean").and_then(|v| v.as_str()))
                    .unwrap_or("");
                let src = ot.get("source").and_then(|v| v.as_str()).unwrap_or("");
                let tier = ot.get("tier").and_then(|v| v.as_str()).unwrap_or("");
                format!("`{display}` [{src}, {}]", tier_name(tier))
            })
            .collect();
        out.push(format!(
            "- **Reachable opaque types (pure-drop assumption):** {}",
            items.join(", ")
        ));
    }

    out.push(String::new());
    out
}

/// Render the audit report JSON value as Markdown.
pub fn render_markdown(report: &Value) -> String {
    let mut out = render_header(report);
    for pkg in report["packages"].as_array().into_iter().flatten() {
        let pkg_name = pkg.get("package").and_then(|v| v.as_str()).unwrap_or("");
        out.push(format!("## Crate `{pkg_name}`"));
        out.push(String::new());
        let laws = pkg
            .get("laws")
            .and_then(|v| v.as_array())
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if laws.is_empty() {
            out.push("_No laws or lawful trait implementations found._".to_string());
            out.push(String::new());
            continue;
        }
        out.extend(render_table(laws));
        out.extend(render_tiers(&pkg["summary"]));
        let pkg_contracts: Vec<String> = pkg
            .get("contracts")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str().map(String::from))
            .collect();
        if !pkg_contracts.is_empty() {
            out.push(format!("**Method contracts:** {}.", code(&pkg_contracts)));
            out.push(String::new());
        }
        out.push("### What Each Law Reaches".to_string());
        out.push(String::new());
        out.extend(render_shared(&pkg["summary"]));
        for law in laws {
            out.extend(render_law(law));
        }
    }
    let mut joined = out.join("\n");
    while joined.ends_with('\n')
        || joined.ends_with(' ')
        || joined.ends_with('\t')
        || joined.ends_with('\r')
    {
        joined.pop();
    }
    joined.push('\n');
    joined
}

/// Typeset the report as a PDF with Typst, using the embedded `audit/report.typ`.
pub fn render_pdf(report: &Value, output: &Path) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let work = dir.path();
    fs::write(work.join("report.json"), serde_json::to_string(report)?)?;
    fs::write(work.join("report.typ"), REPORT_TYP)?;

    let out = match Command::new("typst")
        .arg("compile")
        .arg("--root")
        .arg(work)
        .arg("--input")
        .arg("data=report.json")
        .arg(work.join("report.typ"))
        .arg(work.join("report.pdf"))
        .output()
    {
        Ok(o) => o,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(LawfulError::msg(
                "audit: --format pdf needs Typst on PATH (https://github.com/typst/typst); \
                 the formats md and json need nothing",
            ));
        }
        Err(e) => return Err(e.into()),
    };

    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(LawfulError::msg(format!("audit: typst failed:\n{stderr}")));
    }
    if let Some(parent) = output.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::copy(work.join("report.pdf"), output)?;
    Ok(())
}

/// Analyze `manifest` and write the report in `format` (`"md"`, `"json"`, or `"pdf"`).
pub fn write_report(
    manifest: &Value,
    format: &str,
    output: Option<&Path>,
    links_path: Option<&Path>,
) -> Result<()> {
    let report = analyze(manifest, links_path)?;
    if format == "pdf" {
        let Some(out_path) = output else {
            return Err(LawfulError::msg(
                "--format pdf needs --output: a PDF is not written to the terminal",
            ));
        };
        return render_pdf(&report, out_path);
    }
    let rendered = if format == "json" {
        format!("{}\n", serde_json::to_string_pretty(&report)?)
    } else {
        render_markdown(&report)
    };
    if let Some(out_path) = output {
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(out_path, rendered)?;
    } else {
        let mut stdout = std::io::stdout().lock();
        stdout.write_all(rendered.as_bytes())?;
        stdout.flush()?;
    }
    Ok(())
}
