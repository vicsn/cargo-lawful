//! How a law is linked to the public library functions of production, for the audit report.
//!
//! A law's production frontier is what the law and its plumbing reach first outside the lawful
//! modules: starting from the law, the walk goes through every function defined in a lawful module
//! (`lawful.rs` or `lawful/`) whose role (`roles.rs`) is not an assumption, and stops at the first
//! function defined anywhere else.

use crate::audit::roles::{ASSUMPTIONS, is_lawful, role};
use crate::error::{LawfulError, Result};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

#[derive(Debug, Clone)]
pub struct FunctionNode {
    pub rust: String,
    pub path: Option<String>,
    pub lo: u64,
    pub hi: u64,
    pub calls: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct Policy {
    pub exceptions: HashMap<(String, String), String>,
    pub refinements: Vec<(String, String, String, String)>,
    pub models: HashMap<(String, String), String>,
}

pub(crate) fn id_to_string(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        Value::Number(n) => n.to_string(),
        other => other.to_string(),
    }
}

/// The crate (as rustdoc names it) of the repository file `path`, from its `Cargo.toml`.
pub fn crate_of(path: &str) -> Option<String> {
    static CACHE: OnceLock<Mutex<HashMap<String, Option<String>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(cached) = cache.lock().unwrap().get(path) {
        return cached.clone();
    }
    let result = compute_crate_of(path);
    cache
        .lock()
        .unwrap()
        .insert(path.to_string(), result.clone());
    result
}

fn compute_crate_of(path: &str) -> Option<String> {
    let mut cur = Path::new(path).parent();
    while let Some(dir) = cur {
        let manifest = dir.join("Cargo.toml");
        if manifest.is_file()
            && let Ok(text) = fs::read_to_string(&manifest)
            && let Ok(cfg) = toml::from_str::<toml::Table>(&text)
            && let Some(pkg) = cfg.get("package").and_then(|v| v.as_table())
        {
            let name = cfg
                .get("lib")
                .and_then(|v| v.as_table())
                .and_then(|t| t.get("name"))
                .and_then(|v| v.as_str())
                .or_else(|| pkg.get("name").and_then(|v| v.as_str()))?;
            return Some(name.replace('-', "_"));
        }
        cur = dir.parent();
    }
    None
}

/// The name of a type as rustdoc gives it, without its module.
pub fn type_name(ty: &Value, paths: &Map<String, Value>) -> String {
    if let Some(obj) = ty.as_object() {
        if let Some(resolved) = obj.get("resolved_path") {
            let id_key = resolved.get("id").map(id_to_string).unwrap_or_default();
            if let Some(last) = paths
                .get(&id_key)
                .and_then(|e| e.get("path"))
                .and_then(|p| p.as_array())
                .and_then(|arr| arr.last())
                .and_then(|s| s.as_str())
            {
                return last.to_string();
            }
            if let Some(p) = resolved.get("path").and_then(|s| s.as_str()) {
                return p.rsplit("::").next().unwrap_or(p).to_string();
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

/// For each item rustdoc documents, a path from the crate root, through modules and re-exports.
pub fn public_paths(doc: &Value) -> HashMap<String, Vec<String>> {
    let Some(index) = doc.get("index").and_then(|v| v.as_object()) else {
        return HashMap::new();
    };
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    let mut queue: VecDeque<(String, Vec<String>)> = VecDeque::new();
    if let Some(root) = doc.get("root") {
        queue.push_back((id_to_string(root), Vec::new()));
    }
    while let Some((key, path)) = queue.pop_front() {
        if out.contains_key(&key) || !index.contains_key(&key) {
            continue;
        }
        out.insert(key.clone(), path.clone());
        let Some(items) = index[&key]
            .pointer("/inner/module/items")
            .and_then(|v| v.as_array())
        else {
            continue;
        };
        for child in items {
            let child_key = id_to_string(child);
            let item = index.get(&child_key);
            let use_obj = item
                .and_then(|i| i.get("inner"))
                .and_then(|inn| inn.get("use"))
                .filter(|v| !v.is_null());
            match use_obj {
                None => {
                    let mut next = path.clone();
                    next.push(
                        item.and_then(|i| i.get("name"))
                            .and_then(|s| s.as_str())
                            .unwrap_or("")
                            .to_string(),
                    );
                    queue.push_back((child_key, next));
                }
                Some(u) => {
                    let Some(use_id_val) = u.get("id").filter(|v| !v.is_null()) else {
                        continue;
                    };
                    let use_id = id_to_string(use_id_val);
                    if u.get("is_glob").and_then(|b| b.as_bool()) == Some(true) {
                        if let Some(grandchildren) = index
                            .get(&use_id)
                            .and_then(|m| m.pointer("/inner/module/items"))
                            .and_then(|v| v.as_array())
                        {
                            for gc in grandchildren {
                                let gc_key = id_to_string(gc);
                                let gc_name = index
                                    .get(&gc_key)
                                    .and_then(|i| i.get("name"))
                                    .and_then(|s| s.as_str())
                                    .unwrap_or("");
                                let mut next = path.clone();
                                next.push(gc_name.to_string());
                                queue.push_back((gc_key, next));
                            }
                        }
                    } else {
                        let use_name = u.get("name").and_then(|s| s.as_str()).unwrap_or("");
                        let mut next = path.clone();
                        next.push(use_name.to_string());
                        queue.push_back((use_id, next));
                    }
                }
            }
        }
    }
    out
}

/// A Rust path without its generic arguments, as a vector of segments.
pub fn strip(path: &str) -> Vec<String> {
    let mut depth = 0i32;
    let mut out = String::new();
    for c in path.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ => {}
        }
        if depth == 0 && c != '>' {
            out.push(c);
        }
    }
    out.trim().split("::").map(String::from).collect()
}

/// What downstream users of a crate can call, from its rustdoc JSON.
pub struct PublicCrate {
    pub types: HashSet<Vec<String>>,
    pub traits: HashSet<Vec<String>>,
    pub functions: HashMap<String, Vec<(u64, u64, String, String)>>,
}

impl PublicCrate {
    pub fn new(doc: &Value) -> Self {
        let empty = Map::new();
        let index = doc
            .get("index")
            .and_then(|v| v.as_object())
            .unwrap_or(&empty);
        let paths = doc
            .get("paths")
            .and_then(|v| v.as_object())
            .unwrap_or(&empty);
        let reachable = public_paths(doc);

        let mut types = HashSet::new();
        let mut traits = HashSet::new();
        for (key, entry) in paths {
            let crate_id = entry.get("crate_id").and_then(|v| v.as_u64()).unwrap_or(0);
            let kind = entry.get("kind").and_then(|v| v.as_str()).unwrap_or("");
            let segs: Vec<String> = entry
                .get("path")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .filter_map(|s| s.as_str().map(String::from))
                .collect();
            if crate_id != 0 {
                if kind == "trait" {
                    traits.insert(segs);
                }
            } else if index.contains_key(key) {
                if matches!(kind, "struct" | "enum" | "union") {
                    types.insert(segs);
                } else if kind == "trait" {
                    traits.insert(segs);
                }
            }
        }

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
                let ty = type_name(&imp["for"], paths);
                let tr = imp
                    .get("trait")
                    .filter(|v| !v.is_null())
                    .and_then(|t| t.get("path"))
                    .and_then(|s| s.as_str())
                    .map(|p| p.rsplit("::").next().unwrap_or(p).to_string());
                let owner_display = match &tr {
                    Some(t) => format!("<{ty} as {t}>"),
                    None => ty,
                };
                for child in imp
                    .get("items")
                    .and_then(|v| v.as_array())
                    .into_iter()
                    .flatten()
                {
                    owner.insert(id_to_string(child), (owner_display.clone(), tr.clone()));
                }
            } else if let Some(tr) = inner.get("trait") {
                let item_name = item
                    .get("name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string();
                for child in tr
                    .get("items")
                    .and_then(|v| v.as_array())
                    .into_iter()
                    .flatten()
                {
                    owner.insert(id_to_string(child), (item_name.clone(), None));
                }
            }
        }

        let mut functions: HashMap<String, Vec<(u64, u64, String, String)>> = HashMap::new();
        for (key, item) in index {
            if item.get("crate_id").and_then(|v| v.as_u64()) != Some(0) {
                continue;
            }
            if item
                .get("inner")
                .and_then(|v| v.as_object())
                .is_none_or(|m| !m.contains_key("function"))
            {
                continue;
            }
            let Some(span) = item.get("span").filter(|v| v.is_object()) else {
                continue;
            };
            let item_name = item.get("name").and_then(|v| v.as_str()).unwrap_or("");
            let display = if let Some((own, tr)) = owner.get(key) {
                // No caller can call Drop::drop.
                if tr.as_deref() == Some("Drop") {
                    continue;
                }
                format!("{own}::{item_name}")
            } else if let Some(segs) = reachable.get(key) {
                segs.join("::")
            } else {
                item_name.to_string()
            };
            let filename = span
                .get("filename")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();
            let begin = span
                .pointer("/begin/0")
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
            let end = span.pointer("/end/0").and_then(|v| v.as_u64()).unwrap_or(0);
            functions.entry(filename).or_default().push((
                begin,
                end,
                item_name.to_string(),
                display,
            ));
        }

        Self {
            types,
            traits,
            functions,
        }
    }

    /// The display name of the public function that `function` is, or `None`.
    pub fn find(&self, function: &FunctionNode) -> Option<String> {
        static IMPL_RE: OnceLock<Regex> = OnceLock::new();
        let impl_re = IMPL_RE.get_or_init(|| Regex::new(r"^(.*)::\{impl (.*)\}::(\w+)$").unwrap());
        let caps = impl_re.captures(&function.rust);
        let name = caps
            .as_ref()
            .and_then(|c| c.get(3))
            .map(|m| m.as_str())
            .unwrap_or_else(|| function.rust.rsplit("::").next().unwrap_or(&function.rust));

        if let Some(path) = &function.path
            && let Some(entries) = self.functions.get(path)
        {
            for (begin, end, item, display) in entries {
                if item == name && *begin <= function.hi && *end >= function.lo {
                    return Some(display.clone());
                }
            }
        }

        // rustdoc leaves out the implementations of a type defined in a private module even when
        // a public type alias names it, so a method of a trait implementation is also public when
        // rustdoc documents both its type and its trait.
        if let Some(caps) = caps
            && name != "drop"
        {
            let header = &caps[2];
            let mut depth = 0i32;
            for (i, c) in header.char_indices() {
                match c {
                    '<' => depth += 1,
                    '>' => depth -= 1,
                    _ => {}
                }
                if depth == 0 && header[i..].starts_with(" for ") {
                    let tr = strip(&header[..i]);
                    let ty = strip(&header[i + 5..]);
                    if self.traits.contains(&tr) && self.types.contains(&ty) {
                        let ty_tail = last_two(&ty);
                        let tr_tail = last_two(&tr);
                        return Some(format!("<{ty_tail} as {tr_tail}>::{name}"));
                    }
                    break;
                }
            }
        }
        None
    }
}

fn last_two(segs: &[String]) -> String {
    let start = segs.len().saturating_sub(2);
    segs[start..].join("::")
}

/// The functions outside the lawful modules that `root` reaches first, through lawful ones
/// other than the assumptions (attacker and model).
pub fn frontier<'a>(
    root: &str,
    reached: &'a HashMap<String, FunctionNode>,
) -> Vec<&'a FunctionNode> {
    let mut seen: HashSet<String> = HashSet::new();
    seen.insert(root.to_string());
    let mut stack = vec![root.to_string()];
    let mut out = Vec::new();
    while let Some(cur) = stack.pop() {
        let Some(node) = reached.get(&cur) else {
            continue;
        };
        for callee in &node.calls {
            if !seen.insert(callee.clone()) {
                continue;
            }
            let Some(callee_node) = reached.get(callee) else {
                continue;
            };
            if let Some(path) = &callee_node.path
                && is_lawful(path)
            {
                if !ASSUMPTIONS.contains(&role(path)) {
                    stack.push(callee.clone());
                }
                continue;
            }
            out.push(callee_node);
        }
    }
    out
}

/// The names in `known` of the model functions that `root` runs. The walk goes through every
/// lawful function, and stops at one that `known` maps to a public function.
pub fn models_run(
    root: &str,
    reached: &HashMap<String, FunctionNode>,
    known: &HashMap<String, bool>,
) -> BTreeSet<String> {
    let mut seen: HashSet<String> = HashSet::new();
    seen.insert(root.to_string());
    let mut stack = vec![root.to_string()];
    let mut out = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        let Some(node) = reached.get(&cur) else {
            continue;
        };
        for callee in &node.calls {
            if !seen.insert(callee.clone()) {
                continue;
            }
            let Some(callee_node) = reached.get(callee) else {
                continue;
            };
            let Some(path) = &callee_node.path else {
                continue;
            };
            if !is_lawful(path) {
                continue;
            }
            let name = strip(&callee_node.rust).join("::");
            if let Some(&is_proved) = known.get(&name) {
                out.insert(name);
                if is_proved {
                    continue;
                }
            }
            stack.push(callee.clone());
        }
    }
    out
}

/// The text that says how a law is linked to production.
pub fn link(
    direct: &BTreeSet<String>,
    proved: &BTreeMap<String, BTreeSet<String>>,
    unlinked: &BTreeSet<String>,
    reason: Option<&str>,
) -> String {
    let mut parts = Vec::new();
    if !direct.is_empty() {
        let items: Vec<String> = direct.iter().map(|f| format!("`{f}`")).collect();
        parts.push(format!("calls {}", items.join(", ")));
    }
    if !proved.is_empty() {
        let items: Vec<String> = proved
            .iter()
            .map(|(f, cs)| {
                let laws: Vec<String> = cs.iter().map(|c| format!("`{c}`")).collect();
                format!("`{f}` proved ({})", laws.join(", "))
            })
            .collect();
        parts.push(items.join(", "));
    }
    if !unlinked.is_empty() {
        let items: Vec<String> = unlinked
            .iter()
            .map(|m| format!("`{}`", m.rsplit("::").next().unwrap_or(m)))
            .collect();
        parts.push(format!("{} MODEL ONLY", items.join(", ")));
    }
    if let Some(r) = reason {
        parts.push(format!("no proved link ({r})"));
    }
    parts.join("; ")
}

/// What `[coverage]` of `lawful.toml`, which cargo-lawful validated, says about laws.
pub fn read_policy(path: &Path) -> Result<Policy> {
    let text = fs::read_to_string(path)?;
    let raw: toml::Table = toml::from_str(&text)?;
    let mut policy = Policy::default();

    let Some(coverage) = raw.get("coverage").and_then(|v| v.as_table()) else {
        return Ok(policy);
    };

    let add = |out: &mut HashMap<(String, String), String>,
               key: (String, String),
               value: String|
     -> Result<()> {
        if out.contains_key(&key) {
            return Err(LawfulError::msg(format!(
                "{}: {} of {} is listed twice",
                path.display(),
                key.1,
                key.0
            )));
        }
        out.insert(key, value);
        Ok(())
    };

    if let Some(exceptions) = coverage.get("exceptions").and_then(|v| v.as_array()) {
        for entry in exceptions {
            let Some(tbl) = entry.as_table() else {
                continue;
            };
            let module = tbl
                .get("module")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();
            let reason = tbl
                .get("reason")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();
            for law in tbl
                .get("laws")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str())
            {
                add(
                    &mut policy.exceptions,
                    (module.clone(), law.to_string()),
                    reason.clone(),
                )?;
            }
        }
    }

    if let Some(models) = coverage.get("models").and_then(|v| v.as_array()) {
        for entry in models {
            let Some(tbl) = entry.as_table() else {
                continue;
            };
            let module = tbl
                .get("module")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();
            for (key, stands) in [("unlinked", "-"), ("helpers", "helper")] {
                for model in tbl
                    .get(key)
                    .and_then(|v| v.as_array())
                    .into_iter()
                    .flatten()
                    .filter_map(|v| v.as_str())
                {
                    add(
                        &mut policy.models,
                        (module.clone(), model.to_string()),
                        stands.to_string(),
                    )?;
                }
            }
        }
    }

    if let Some(refinements) = coverage.get("refinements").and_then(|v| v.as_array()) {
        for entry in refinements {
            let Some(tbl) = entry.as_table() else {
                continue;
            };
            policy.refinements.push((
                tbl.get("module")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                tbl.get("law")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                tbl.get("model")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                tbl.get("function")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
            ));
        }
    }

    Ok(policy)
}
