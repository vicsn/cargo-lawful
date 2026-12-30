//! The options that repair an extraction, derived from the failures of Charon, Aeneas and Lean.

use crate::config::{Config, VERSION, capped_rustflags, package_cfg};
use crate::error::{LawfulError, Result};
use crate::extraction::{charon_options, extract, extraction_root, implied_opaque};
use crate::lean::project;
use crate::models::{build_models, model_crates};
use crate::patterns::{STD, hints, name_pattern, simple_pattern, span_of, trait_path};
use crate::store::{load, save};
use crate::term::{Progress, ansi_re, quietly, run, show_failure, status_color};
use crate::tools::tools_paths;
use regex::Regex;
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const ROUNDS: usize = 12;

fn location_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?m)^Source: '([^']*)', lines (\d+):(\d+)-(\d+):(\d+)").unwrap())
}

fn lean_error_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?m)^error: \S*?/Gen/(\w+)\.lean:(\d+):\d+: (.*)$").unwrap())
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn split_log_blocks(text: &str) -> Vec<String> {
    let mut blocks = Vec::new();
    let mut current = String::new();
    for line in text.split_inclusive('\n') {
        if (line.starts_with("[Error]")
            || line.starts_with("[Warn ]")
            || line.starts_with("[Info ]"))
            && !current.is_empty()
        {
            blocks.push(std::mem::take(&mut current));
        }
        current.push_str(line);
    }
    if !current.is_empty() {
        blocks.push(current);
    }
    blocks
}

/// The methods, by the path of their trait, that no code reachable from where the extraction
/// starts calls or names. A call of a method that is not resolved may run that of every
/// implementation that reachable code names. Were the answer wrong, Charon would report the call
/// of a method that is left out.
pub fn uncalled_methods(crate_val: &Value) -> BTreeMap<String, BTreeSet<String>> {
    // Charon interns types, trait references and spans apart, each from the number 0: a trait
    // reference is what a binder or a call of a method holds. Spans name nothing.
    let mut interned: HashMap<i64, Vec<&Value>> = HashMap::new();
    let mut stack: Vec<&Value> = vec![crate_val];
    while let Some(node) = stack.pop() {
        match node {
            Value::Object(map) => {
                if let Some(pair) = map.get("Value").and_then(|v| v.as_array())
                    && pair.len() == 2
                    && let Some(id) = pair[0].as_i64()
                {
                    interned.entry(id).or_default().push(&pair[1]);
                }
                for v in map.values() {
                    stack.push(v);
                }
            }
            Value::Array(arr) => {
                for v in arr {
                    stack.push(v);
                }
            }
            _ => {}
        }
    }

    let shared = |node: &Value, reference: bool| -> Vec<&Value> {
        let Some(id) = node.get("Deduplicated").and_then(|v| v.as_i64()) else {
            return Vec::new();
        };
        interned
            .get(&id)
            .into_iter()
            .flatten()
            .copied()
            .filter(|v| (v.is_object() && v.get("trait_decl_ref").is_some()) == reference)
            .collect()
    };

    let mut traits: HashMap<i64, String> = HashMap::new();
    for t in crate_val["trait_decls"].as_array().into_iter().flatten() {
        if !t.is_null()
            && let Some(id) = t["def_id"].as_i64()
        {
            traits.insert(id, trait_path(t));
        }
    }

    let mut impls: HashMap<i64, &Value> = HashMap::new();
    for i in crate_val["trait_impls"].as_array().into_iter().flatten() {
        if !i.is_null()
            && let (Some(def_id), Some(tid)) = (
                i["def_id"].as_i64(),
                i.pointer("/impl_trait/id").and_then(|v| v.as_i64()),
            )
            && traits.contains_key(&tid)
        {
            impls.insert(def_id, i);
        }
    }

    let mut functions: HashMap<i64, &Value> = HashMap::new();
    for f in crate_val["fun_decls"].as_array().into_iter().flatten() {
        if !f.is_null()
            && let Some(id) = f["def_id"].as_i64()
        {
            functions.insert(id, f);
        }
    }

    // function -> the methods it is: a call that Charon resolved names the function.
    let mut methods_of: HashMap<i64, HashSet<(String, usize)>> = HashMap::new();
    let trait_decls_iter = crate_val["trait_decls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|t| !t.is_null());
    for decl in trait_decls_iter.chain(impls.values().copied()) {
        let tid = decl
            .pointer("/impl_trait/id")
            .and_then(|v| v.as_i64())
            .or_else(|| decl["def_id"].as_i64());
        let Some(trait_name) = tid.and_then(|id| traits.get(&id)) else {
            continue;
        };
        for (index, method) in decl["methods"].as_array().into_iter().flatten().enumerate() {
            if method.is_null() {
                continue;
            }
            let skip = method.get("skip_binder");
            let body = skip.and_then(|b| {
                if b.get("signature").is_some() {
                    b.get("default")
                } else {
                    Some(b)
                }
            });
            if let Some(body_id) = body.and_then(|b| b.get("id")).and_then(|v| v.as_i64()) {
                methods_of
                    .entry(body_id)
                    .or_default()
                    .insert((trait_name.clone(), index));
            }
        }
    }

    struct Walker<'a> {
        traits: &'a HashMap<i64, String>,
        impls: &'a HashMap<i64, &'a Value>,
        functions: &'a HashMap<i64, &'a Value>,
        called: HashSet<(String, usize)>,
        used: HashSet<i64>,
        seen: HashSet<i64>,
        shown: HashSet<(i64, bool)>,
        nodes: Vec<(&'a Value, bool)>,
    }

    impl<'a> Walker<'a> {
        fn reach(&mut self, function: i64) {
            if !self.seen.contains(&function)
                && let Some(f) = self.functions.get(&function)
            {
                self.seen.insert(function);
                self.nodes.push((&f["body"], false));
            }
        }

        fn run_method(&mut self, impl_val: &'a Value, index: usize) {
            if let Some(methods) = impl_val["methods"].as_array()
                && let Some(m) = methods.get(index)
                && !m.is_null()
                && let Some(id) = m.pointer("/skip_binder/id").and_then(|v| v.as_i64())
            {
                self.reach(id);
            }
        }

        fn call(&mut self, key: (String, usize)) {
            if self.called.insert(key.clone()) {
                let used_ids: Vec<i64> = self.used.iter().copied().collect();
                for impl_id in used_ids {
                    let impl_val = self.impls[&impl_id];
                    let tid = impl_val["impl_trait"]["id"].as_i64().unwrap_or(-1);
                    if self.traits.get(&tid).map(String::as_str) == Some(key.0.as_str()) {
                        self.run_method(impl_val, key.1);
                    }
                }
            }
        }

        fn use_impl(&mut self, impl_id: i64) {
            if let Some(&impl_val) = self.impls.get(&impl_id)
                && self.used.insert(impl_id)
            {
                let tid = impl_val["impl_trait"]["id"].as_i64().unwrap_or(-1);
                let tname = self.traits.get(&tid).cloned().unwrap_or_default();
                let matching: Vec<usize> = self
                    .called
                    .iter()
                    .filter(|(n, _)| *n == tname)
                    .map(|(_, idx)| *idx)
                    .collect();
                for idx in matching {
                    self.run_method(impl_val, idx);
                }
                self.nodes.push((&impl_val["implied_trait_refs"], true));
            }
        }
    }

    let mut walker = Walker {
        traits: &traits,
        impls: &impls,
        functions: &functions,
        called: HashSet::new(),
        used: HashSet::new(),
        seen: HashSet::new(),
        shown: HashSet::new(),
        nodes: Vec::new(),
    };

    for f in functions.values() {
        if f.pointer("/item_meta/started_from")
            .and_then(|v| v.as_bool())
            == Some(true)
            && let Some(id) = f["def_id"].as_i64()
        {
            walker.reach(id);
        }
    }
    for constant in crate_val["global_decls"].as_array().into_iter().flatten() {
        if !constant.is_null()
            && let Some(init) = constant.get("init").and_then(|v| v.as_i64())
        {
            walker.reach(init);
        }
    }

    while let Some((node, reference)) = walker.nodes.pop() {
        if let Some(arr) = node.as_array() {
            for child in arr {
                walker.nodes.push((child, reference));
            }
            continue;
        }
        let Some(obj) = node.as_object() else {
            continue;
        };
        for (key, child) in obj {
            if key != "span" {
                walker
                    .nodes
                    .push((child, key == "skip_binder" || key == "Trait"));
            }
        }
        if let Some(fun_id) = obj.get("Fun").and_then(|v| v.as_i64()) {
            walker.reach(fun_id);
            if let Some(keys) = methods_of.get(&fun_id) {
                for key in keys {
                    walker.call(key.clone());
                }
            }
        }
        if let Some(ti_id) = obj
            .get("TraitImpl")
            .and_then(|v| v.get("id"))
            .and_then(|v| v.as_i64())
        {
            walker.use_impl(ti_id);
        }
        if let Some(pair) = obj.get("Trait").and_then(|v| v.as_array())
            && pair.len() == 2
            && pair[0].is_object()
            && let Some(method_idx) = pair[1].as_u64()
        {
            let refs: Vec<&Value> =
                if let Some(val_arr) = pair[0].get("Value").and_then(|v| v.as_array()) {
                    val_arr.get(1).into_iter().collect()
                } else if pair[0].get("Deduplicated").is_some() {
                    shared(&pair[0], true)
                } else {
                    vec![&pair[0]]
                };
            for r in refs {
                if let Some(tid) = r.pointer("/trait_decl_ref/id").and_then(|v| v.as_i64())
                    && let Some(tname) = traits.get(&tid)
                {
                    walker.call((tname.clone(), method_idx as usize));
                }
            }
        }
        if let Some(number) = obj.get("Deduplicated").and_then(|v| v.as_i64())
            && walker.shown.insert((number, reference))
        {
            for value in shared(node, reference) {
                walker.nodes.push((value, false));
            }
        }
    }

    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for t in crate_val["trait_decls"].as_array().into_iter().flatten() {
        if t.is_null() {
            continue;
        }
        let path = trait_path(t);
        // The compiler calls the methods of these traits where values are dropped.
        if matches!(path.rsplit("::").next(), Some("Drop" | "Destruct")) {
            continue;
        }
        for (index, method) in t["methods"].as_array().into_iter().flatten().enumerate() {
            if !method.is_null()
                && !walker.called.contains(&(path.clone(), index))
                && let Some(mname) = method.pointer("/skip_binder/name").and_then(|v| v.as_str())
            {
                found
                    .entry(path.clone())
                    .or_default()
                    .insert(mname.to_string());
            }
        }
    }
    found
}

/// The Charon options that repair the failures of one extraction, and the failures they
/// cannot repair. A failure in a dependency first leaves that whole crate opaque, as most
/// dependencies serve the trait laws only through the signatures of their functions; then it
/// hides a failing trait or leaves a failing item opaque. The crate under proof, the crates of
/// the trait laws, the modeled crates and the standard library are never left opaque as a whole,
/// and the items where the extraction starts never become opaque.
pub struct Diagnosis {
    pub out: PathBuf,
    pub entry: Value,
    pub cfg: Config,
    pub repairs: Vec<(String, String)>,
    pub stuck: Vec<String>,
    pub crate_val: Option<Value>,
    pub protected: HashSet<String>,
    funs: Vec<(String, (u64, u64), (u64, u64), Value)>,
    traits: HashMap<String, String>,
}

impl Diagnosis {
    pub fn new(out: &Path, entry: &Value, cfg: Config) -> Self {
        let crate_name = entry["crate"].as_str().unwrap_or("");
        let llbc = out.join(format!("{crate_name}.llbc"));
        let crate_val = if llbc.exists() {
            fs::read(&llbc)
                .ok()
                .and_then(|b| serde_json::from_slice::<Value>(&b).ok())
                .map(|mut v| v["translated"].take())
        } else {
            None
        };

        let mut protected: HashSet<String> = STD.iter().map(|s| (*s).to_string()).collect();
        for c in model_crates(&cfg) {
            protected.insert(c.replace('-', "_"));
        }
        protected.insert(crate_name.to_string());
        for i in entry["impls"].as_array().into_iter().flatten() {
            if let Some(t) = i["trait"].as_str()
                && let Some(head) = t.split("::").next()
            {
                protected.insert(head.to_string());
            }
        }

        let mut diag = Self {
            out: out.to_path_buf(),
            entry: entry.clone(),
            cfg,
            repairs: Vec::new(),
            stuck: Vec::new(),
            crate_val,
            protected,
            funs: Vec::new(),
            traits: HashMap::new(),
        };

        let Some(ref cr) = diag.crate_val else {
            let entry_pkg = entry["package"].as_str().unwrap_or("");
            diag.stuck.push(format!(
                "Charon wrote no translation of {entry_pkg} (see {})",
                out.join("charon.log").display()
            ));
            return diag;
        };

        let mut files: HashMap<u64, String> = HashMap::new();
        for f in cr["files"].as_array().into_iter().flatten() {
            if let (Some(id), Some(local)) = (
                f["id"].as_u64(),
                f.pointer("/name/Local").and_then(|v| v.as_str()),
            ) {
                files.insert(id, local.to_string());
            }
        }
        for decl in cr["fun_decls"].as_array().into_iter().flatten() {
            if decl.is_null() {
                continue;
            }
            if let Some((fid, beg, end)) = span_of(&decl["item_meta"])
                && let Some(file) = files.get(&fid)
            {
                diag.funs
                    .push((file.clone(), beg, end, decl["item_meta"].clone()));
            }
        }
        for decl in cr["trait_decls"].as_array().into_iter().flatten() {
            if decl.is_null() {
                continue;
            }
            let path: Vec<&str> = decl["item_meta"]["name"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|e| {
                    e.get("Ident")
                        .and_then(|v| v.as_array())
                        .and_then(|a| a.first())
                        .and_then(|s| s.as_str())
                })
                .collect();
            diag.traits.insert(path.join("."), path.join("::"));
        }
        diag
    }

    fn insert_repair(&mut self, option: String, why: String) {
        if !self.repairs.iter().any(|(k, _)| *k == option) {
            self.repairs.push((option, why));
        }
    }

    /// Record the option that leaves `pattern` out, or that it is stuck: a whole crate that is
    /// not protected becomes opaque, a trait is hidden, an item becomes opaque, and what the
    /// extraction starts from or what already has the option can only be reported.
    pub fn blame(&mut self, pattern: &str, why: &str, is_trait: bool, started: bool) {
        // Charon names the n-th anonymous item of a module (const _: () = ...) _#n, which its
        // patterns cannot say: _ matches it.
        static ANON_RE: OnceLock<Regex> = OnceLock::new();
        let anon_re = ANON_RE.get_or_init(|| Regex::new(r"\b_#\d+\b").unwrap());
        let pattern = anon_re.replace_all(pattern, "_").into_owned();
        let cr = pattern.split("::").next().unwrap_or("");
        let whole = format!("--opaque={cr}::*");
        let whole_inc = format!("--include={cr}::*");
        if !self.protected.contains(cr)
            && !self.cfg.charon.contains(&whole)
            && !self.cfg.charon.contains(&whole_inc)
        {
            self.insert_repair(whole, why.to_string());
        } else if started {
            self.stuck
                .push(format!("{pattern}, where extraction starts: {why}"));
        } else {
            let option = if is_trait {
                format!("--hide-traits={pattern}")
            } else {
                format!("--opaque={pattern}")
            };
            if self.cfg.charon.contains(&option) {
                self.stuck
                    .push(format!("{pattern} ({option} given): {why}"));
            } else {
                self.insert_repair(option, why.to_string());
            }
        }
    }

    /// The traits that Charon or Aeneas rejects, or a method of which.
    pub fn rejected_traits(&self) -> HashSet<String> {
        let Some(ref cr) = self.crate_val else {
            return HashSet::new();
        };
        let mut found = HashSet::new();
        for t in cr["trait_decls"].as_array().into_iter().flatten() {
            if t.is_null() {
                continue;
            }
            let has_err = t.pointer("/item_meta/has_errors").and_then(|v| v.as_bool())
                == Some(true)
                || t["methods"].as_array().into_iter().flatten().any(|m| {
                    !m.is_null()
                        && m.pointer("/skip_binder/item_meta/has_errors")
                            .and_then(|v| v.as_bool())
                            == Some(true)
                });
            if has_err {
                found.insert(trait_path(t));
            }
        }

        let text = self.aeneas_log();
        let mut files: HashMap<u64, String> = HashMap::new();
        for f in cr["files"].as_array().into_iter().flatten() {
            if let (Some(id), Some(name_obj)) = (f["id"].as_u64(), f["name"].as_object())
                && let Some(first_val) = name_obj.values().next().and_then(|v| v.as_str())
            {
                files.insert(id, first_val.to_string());
            }
        }
        let mut spans: Vec<(Option<&str>, (u64, u64), (u64, u64), String)> = Vec::new();
        for t in cr["trait_decls"].as_array().into_iter().flatten() {
            if t.is_null() {
                continue;
            }
            if let Some((fid, first, last)) = span_of(&t["item_meta"]) {
                spans.push((
                    files.get(&fid).map(String::as_str),
                    first,
                    last,
                    trait_path(t),
                ));
            }
        }
        for block in split_log_blocks(&text) {
            if block.starts_with("[Error]") {
                for caps in location_re().captures_iter(&block) {
                    let path = &caps[1];
                    let beg = (caps[2].parse().unwrap_or(0), caps[3].parse().unwrap_or(0));
                    let end = (caps[4].parse().unwrap_or(0), caps[5].parse().unwrap_or(0));
                    for (file, first, last, tr) in &spans {
                        if *file == Some(path) && *first <= beg && end <= *last {
                            found.insert(tr.clone());
                        }
                    }
                }
            }
        }
        found
    }

    /// Leave out the methods that no law or trait law reaches of the traits that are rejected, or
    /// of a trait of the standard library, which has a model with the other methods, only the
    /// methods that are. A call of a method that is left out would be an error, so this assumes
    /// nothing.
    pub fn uncalled(&mut self, output: &str) {
        if self.crate_val.is_none() {
            return;
        }
        static NAMED_RE: OnceLock<Regex> = OnceLock::new();
        let named_re = NAMED_RE
            .get_or_init(|| Regex::new(r"the method '(\w+)' of the trait '([\w:]*\w)").unwrap());
        let log = self.aeneas_log();
        let named: HashSet<(String, String)> = named_re
            .captures_iter(&log)
            .map(|c| (c[1].to_string(), c[2].to_string()))
            .collect();
        let mut rejected = if lean_error_re().is_match(output) {
            self.lean_rejects(output)
        } else {
            let mut r = self.rejected_traits();
            for (_, tr) in &named {
                r.insert(tr.clone());
            }
            r
        };
        let methods = if rejected.is_empty() {
            BTreeMap::new()
        } else {
            uncalled_methods(self.crate_val.as_ref().unwrap())
        };
        let mut sorted_rejected: Vec<String> = rejected.drain().collect();
        sorted_rejected.sort();
        for tr in sorted_rejected {
            if let Some(ms) = methods.get(&tr) {
                for method in ms {
                    let tr_crate = tr.split("::").next().unwrap_or("");
                    if STD.contains(&tr_crate) && !named.contains(&(method.clone(), tr.clone())) {
                        continue;
                    }
                    let option = format!("--exclude={tr}::{method}");
                    if !self.cfg.charon.contains(&option) {
                        self.insert_repair(
                            option,
                            format!("{tr} is rejected, and nothing calls it"),
                        );
                    }
                }
            }
        }
    }

    /// Whether an item of the crate under proof may become opaque: a closure, or a method of
    /// an implementation of a standard library trait (From, Debug, ...). Its other functions
    /// are what the trait laws are about.
    pub fn disposable(&self, meta: &Value) -> bool {
        let Some(ref cr) = self.crate_val else {
            return false;
        };
        for elem in meta["name"].as_array().into_iter().flatten() {
            if let Some(trait_impl_id) = elem.pointer("/Impl/Trait").and_then(|v| v.as_i64()) {
                let found = cr["trait_impls"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .find(|d| !d.is_null() && d["def_id"].as_i64() == Some(trait_impl_id));
                if let Some(impl_decl) = found
                    && let Some(tid) = impl_decl.pointer("/impl_trait/id").and_then(|v| v.as_u64())
                    && let Some(tr) = cr["trait_decls"]
                        .as_array()
                        .and_then(|a| a.get(tid as usize))
                    && let Some(arr) = tr.pointer("/item_meta/name").and_then(|v| v.as_array())
                {
                    let name = name_pattern(arr);
                    let head = name.split("::").next().unwrap_or("");
                    if STD.contains(&head) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Blame the item of `meta`, unless it is a function of the crate under proof that may not
    /// become opaque.
    pub fn blame_meta(&mut self, meta: &Value, why: &str, is_trait: bool) {
        let name_arr = meta["name"].as_array().map(Vec::as_slice).unwrap_or(&[]);
        let pattern = name_pattern(name_arr);
        let entry_crate = self.entry["crate"].as_str().unwrap_or("");
        if pattern.split("::").next() == Some(entry_crate) && !is_trait && !self.disposable(meta) {
            self.stuck.push(format!(
                "{pattern}, a function of the crate under proof: {why}"
            ));
            return;
        }
        let started = meta["started_from"].as_bool().unwrap_or(false);
        self.blame(&pattern, why, is_trait, started);
    }

    /// The innermost function of the translation that holds the span, if any.
    pub fn innermost(&self, path: &str, beg: (u64, u64), end: (u64, u64)) -> Option<&Value> {
        self.funs
            .iter()
            .filter(|(f_path, f_beg, f_end, _)| f_path == path && *f_beg <= beg && end <= *f_end)
            .max_by_key(|(_, f_beg, f_end, _)| (*f_beg, Reverse(*f_end)))
            .map(|(_, _, _, meta)| meta)
    }

    /// Hide the traits whose clauses Charon could not find, which fail the items using them.
    pub fn missing_clauses(&mut self) {
        let mut text = String::new();
        for f in ["charon.log", "aeneas.log"] {
            let p = self.out.join(f);
            if p.exists()
                && let Ok(s) = fs::read_to_string(&p)
            {
                text.push_str(&s);
            }
        }
        static CLAUSE_RE: OnceLock<Regex> = OnceLock::new();
        let re = CLAUSE_RE.get_or_init(|| {
            Regex::new(
                r"Could not find a clause for `Binder \{ value: <\S+ as ([\w:]+)(?:<[^>]*>)?>",
            )
            .unwrap()
        });
        let paths: BTreeSet<String> = re.captures_iter(&text).map(|c| c[1].to_string()).collect();
        let hidden = self.hidden();
        let trait_vals: Vec<String> = self.traits.values().cloned().collect();
        let trait_set: HashSet<&str> = trait_vals.iter().map(String::as_str).collect();
        for path in paths {
            let last = path.rsplit("::").next().unwrap_or("");
            if text.contains("trait is hidden") && hidden.contains(last) {
                continue;
            }
            // The message may name the trait by a reexport: find its declaration.
            let known: Vec<&str> = trait_vals
                .iter()
                .map(String::as_str)
                .filter(|p| p.rsplit("::").next() == Some(last))
                .collect();
            let target = if trait_set.contains(path.as_str()) || known.len() != 1 {
                path.clone()
            } else {
                known[0].to_string()
            };
            let option = format!("--hide-traits={target}");
            if !self.cfg.charon.contains(&option) {
                self.insert_repair(option, "Charon could not find its clauses".into());
            }
        }
    }

    /// The last names of the traits that the options hide.
    pub fn hidden(&self) -> HashSet<String> {
        self.cfg
            .charon
            .iter()
            .filter_map(|o| o.strip_prefix("--hide-traits="))
            .map(|p| p.rsplit("::").next().unwrap_or("").to_string())
            .collect()
    }

    /// Blame what Charon failed on: the traits whose clauses it could not find, or else the
    /// items it marks with errors.
    pub fn charon(&mut self) {
        self.missing_clauses();
        if !self.repairs.is_empty() {
            return;
        }
        let mut to_blame: Vec<(Value, bool)> = Vec::new();
        if let Some(ref cr) = self.crate_val {
            for kind in [
                "fun_decls",
                "type_decls",
                "global_decls",
                "trait_decls",
                "trait_impls",
            ] {
                for decl in cr[kind].as_array().into_iter().flatten() {
                    if !decl.is_null()
                        && decl
                            .pointer("/item_meta/has_errors")
                            .and_then(|v| v.as_bool())
                            == Some(true)
                    {
                        to_blame.push((decl["item_meta"].clone(), kind == "trait_decls"));
                    }
                }
            }
        }
        for (meta, is_trait) in to_blame {
            self.blame_meta(&meta, "Charon failed on it", is_trait);
        }
    }

    /// The log of Aeneas as plain text, one message per line.
    pub fn aeneas_log(&self) -> String {
        let log = self.out.join("aeneas.log");
        let raw = if log.exists() {
            fs::read_to_string(&log).unwrap_or_default()
        } else {
            String::new()
        };
        // Progress bars share lines with the messages: split them off, and drop the colors.
        let text = ansi_re().replace_all(&raw, "").replace('\r', "\n");
        static TAG_RE: OnceLock<Regex> = OnceLock::new();
        let tag_re = TAG_RE.get_or_init(|| Regex::new(r"(\[(?:Error|Warn |Info )\])").unwrap());
        tag_re.replace_all(&text, "\n$1").into_owned()
    }

    /// Blame the function where Aeneas failed, not the ones that fail because they use it;
    /// when it is in the standard library, blame the uses Aeneas lists instead.
    pub fn aeneas(&mut self) {
        static OPAQUE_RE: OnceLock<Regex> = OnceLock::new();
        static NAME_PAT_RE: OnceLock<Regex> = OnceLock::new();
        let opaque_re = OPAQUE_RE.get_or_init(|| {
            Regex::new(r"the type '([^'<]+)[^']*' because its definition is opaque").unwrap()
        });
        let name_pat_re =
            NAME_PAT_RE.get_or_init(|| Regex::new(r"(?m)^Name pattern: '(.+)'$").unwrap());

        let text = self.aeneas_log();
        let blocks = split_log_blocks(&text);
        let locate = |this: &Self, block: &str| -> Vec<(Value, String)> {
            let mut out = Vec::new();
            for caps in location_re().captures_iter(block) {
                let path = &caps[1];
                let beg = (caps[2].parse().unwrap_or(0), caps[3].parse().unwrap_or(0));
                let end = (caps[4].parse().unwrap_or(0), caps[5].parse().unwrap_or(0));
                if let Some(meta) = this.innermost(path, beg, end) {
                    out.push((
                        meta.clone(),
                        format!("Aeneas failed at {path}:{}", &caps[2]),
                    ));
                }
            }
            out
        };

        for (index, block) in blocks.iter().enumerate() {
            if !block.starts_with("[Error]") || block.contains("previous error") {
                continue;
            }
            if let Some(caps) = opaque_re.captures(block) {
                // Code that must stay reads the fields of an opaque type: extract the type.
                let ty = &caps[1];
                let option = format!("--include={ty}");
                if self.cfg.charon.contains(&option) {
                    self.stuck.push(format!("{ty} stays opaque with {option}"));
                } else {
                    self.insert_repair(option, "Aeneas reads its fields".into());
                }
                continue;
            }
            let found = locate(self, block);
            if found.is_empty() {
                // The location is in no function of the translation (a provided method, a
                // macro): the next message names the function whose body failed.
                let after = blocks.get(index + 1).map(String::as_str).unwrap_or("");
                if let Some(named) = name_pat_re.captures(after)
                    && !named[1].contains("could not compute")
                {
                    let pat = simple_pattern(&named[1]);
                    self.blame(&pat, "Aeneas failed in its body", false, false);
                }
                continue;
            }
            let (first, why) = &found[0];
            let name_arr = first["name"].as_array().map(Vec::as_slice).unwrap_or(&[]);
            let pattern = name_pattern(name_arr);
            let head = pattern.split("::").next().unwrap_or("");
            if !STD.contains(&head) {
                self.blame_meta(first, why, false);
                continue;
            }
            let last = pattern.rsplit("::").next().unwrap_or("");
            for other in &blocks {
                if let Some((_, uses)) = other.split_once("used at the following locations")
                    && other.contains(last)
                {
                    for (meta, where_) in locate(self, uses) {
                        self.blame_meta(&meta, &format!("{where_}, a use of {pattern}"), false);
                    }
                }
            }
        }
    }

    /// The kind and the path of the generated declaration at a line, as its doc comment has them.
    pub fn declaration(&self, module: &str, line: usize) -> (String, String) {
        static HEAD_RE: OnceLock<Regex> = OnceLock::new();
        static FALLBACK_RE: OnceLock<Regex> = OnceLock::new();
        let head_re = HEAD_RE.get_or_init(|| Regex::new(r"^/-- ([^:]+): \[(.*)\]:?$").unwrap());
        let fallback_re = FALLBACK_RE.get_or_init(|| Regex::new(r"^/-- \[(.*)\]:?$").unwrap());

        let entry_pkg = self.entry["package"].as_str().unwrap_or("");
        let path = self
            .out
            .join("gen")
            .join(entry_pkg)
            .join(format!("{module}.lean"));
        let content = fs::read_to_string(&path).unwrap_or_default();
        let lines: Vec<&str> = content.lines().take(line).collect();
        let doc = lines
            .iter()
            .rev()
            .copied()
            .find(|t| t.starts_with("/-- "))
            .unwrap_or("");
        if let Some(caps) = head_re.captures(doc) {
            (caps[1].to_string(), caps[2].to_string())
        } else {
            (String::new(), fallback_re.replace(doc, "$1").into_owned())
        }
    }

    /// The traits that Lean rejects, or an implementation or a provided method of which.
    pub fn lean_rejects(&self, output: &str) -> HashSet<String> {
        static IMPL_RE: OnceLock<Regex> = OnceLock::new();
        let impl_re = IMPL_RE.get_or_init(|| Regex::new(r"\{impl ([\w:]+)").unwrap());

        let mut found = HashSet::new();
        let known: HashSet<String> = self
            .crate_val
            .as_ref()
            .and_then(|cr| cr["trait_decls"].as_array())
            .into_iter()
            .flatten()
            .filter(|t| !t.is_null())
            .map(trait_path)
            .collect();
        for caps in lean_error_re().captures_iter(output) {
            let module = &caps[1];
            let line: usize = caps[2].parse().unwrap_or(0);
            let (kind, mut path) = self.declaration(module, line);
            if kind == "Trait implementation"
                && let Some(tr) = impl_re.captures(&path)
            {
                path = tr[1].to_string();
            }
            for tr in &known {
                if path == *tr || path.starts_with(&format!("{tr}::")) {
                    found.insert(tr.clone());
                }
            }
        }
        found
    }

    /// Blame the generated declarations Lean rejects, or the trait of a dependency that one
    /// names but Aeneas did not write.
    pub fn lean(&mut self, output: &str) {
        static DEF_RE: OnceLock<Regex> = OnceLock::new();
        static UNKNOWN_RE: OnceLock<Regex> = OnceLock::new();
        static HEAD_RE: OnceLock<Regex> = OnceLock::new();
        static PAT_RE: OnceLock<Regex> = OnceLock::new();
        static FIELDS_RE: OnceLock<Regex> = OnceLock::new();
        static IMPL_RE: OnceLock<Regex> = OnceLock::new();

        let def_re = DEF_RE.get_or_init(|| {
            Regex::new(r"^(?:structure|inductive|def|opaque|axiom|class) ([\w.]+)").unwrap()
        });
        let unknown_re =
            UNKNOWN_RE.get_or_init(|| Regex::new(r"^Unknown identifier `([\w.]+)`").unwrap());
        let head_re = HEAD_RE.get_or_init(|| Regex::new(r"^/-- ([^:]+): \[(.*)\]$").unwrap());
        let pat_re = PAT_RE.get_or_init(|| Regex::new(r"^\s*Name pattern: \[(.*)\]$").unwrap());
        let fields_re = FIELDS_RE.get_or_init(|| {
            Regex::new(r"^impl_def: could not resolve recursive fields: \[(.*)\]").unwrap()
        });
        let impl_re = IMPL_RE.get_or_init(|| Regex::new(r"\{impl ([\w:]+)").unwrap());

        let entry_pkg = self.entry["package"].as_str().unwrap_or("").to_string();
        let entry_crate = self.entry["crate"].as_str().unwrap_or("").to_string();
        let mut sources: HashMap<PathBuf, Vec<String>> = HashMap::new();
        let mut defined: HashMap<String, usize> = HashMap::new();

        for caps in lean_error_re().captures_iter(output) {
            let module = &caps[1];
            let line_str = &caps[2];
            let line: usize = line_str.parse().unwrap_or(0);
            let message = &caps[3];
            let path = self
                .out
                .join("gen")
                .join(&entry_pkg)
                .join(format!("{module}.lean"));
            if !sources.contains_key(&path) {
                let file_lines: Vec<String> = fs::read_to_string(&path)
                    .unwrap_or_default()
                    .lines()
                    .map(String::from)
                    .collect();
                for (number, text) in file_lines.iter().enumerate() {
                    if let Some(m) = def_re.captures(text) {
                        defined.entry(m[1].to_string()).or_insert(number + 1);
                    }
                }
                sources.insert(path.clone(), file_lines);
            }
            let lines = &sources[&path];
            let unknown = unknown_re.captures(message).map(|c| c[1].to_string());
            if let Some(ref u) = unknown
                && defined.get(u).copied().unwrap_or(usize::MAX) < line
            {
                // An earlier declaration that Lean rejected: blame it, not its uses.
                continue;
            }
            let start_idx = line.min(lines.len());
            let doc: Option<&[String]> = (0..start_idx)
                .rev()
                .find(|&i| lines[i].starts_with("/-- "))
                .map(|i| &lines[i..(i + 4).min(lines.len())]);
            let head = doc.and_then(|d| {
                head_re
                    .captures(&d[0])
                    .map(|c| (c[1].to_string(), c[2].to_string()))
            });
            let pattern = doc.and_then(|d| {
                d.iter()
                    .find_map(|l| pat_re.captures(l).map(|c| c[1].to_string()))
            });

            if let Some(ref u) = unknown
                && let Some(tr_path) = self.traits.get(u).cloned()
            {
                let stays = head.as_ref().is_none_or(|(_, p)| {
                    self.protected.contains(p.split("::").next().unwrap_or(""))
                });
                if stays {
                    // A declaration that must stay names a trait that Aeneas did not write.
                    self.blame(&tr_path, &format!("Lean: {message}"), true, false);
                    continue;
                }
            }

            let Some((kind, decl_path)) = head else {
                self.stuck
                    .push(format!("Lean rejects {module}.lean:{line_str}: {message}"));
                continue;
            };

            if kind == "Trait declaration" {
                self.blame(&decl_path, &format!("Lean: {message}"), true, false);
            } else if let (Some(fields), Some(tr)) =
                (fields_re.captures(message), impl_re.captures(&decl_path))
            {
                // The instance defines methods by the trait's provided methods, which are
                // opaque: extract them.
                for method in fields[1].split(',') {
                    let option = format!("--include={}::{}", &tr[1], method.trim());
                    if self.cfg.charon.contains(&option) {
                        self.stuck
                            .push(format!("{decl_path} ({option} given): Lean: {message}"));
                    } else {
                        self.insert_repair(option, format!("Lean: {message}"));
                    }
                }
            } else if decl_path.split("::").next() == Some(entry_crate.as_str()) {
                // An item of the crate under proof stays. When it implements a trait other than
                // a lawful one, the trait laws may not need the trait: hide it.
                let tr = impl_re.captures(&decl_path).map(|c| c[1].to_string());
                if kind == "Trait implementation"
                    && tr
                        .as_deref()
                        .is_some_and(|t| !t.rsplit("::").next().unwrap_or("").starts_with("Lawful"))
                {
                    let t = tr.unwrap();
                    self.blame(
                        &t,
                        &format!("Lean rejects its implementation: {message}"),
                        true,
                        false,
                    );
                } else {
                    self.stuck.push(format!(
                        "{decl_path}, of the crate under proof: Lean: {message}"
                    ));
                }
            } else {
                let target = pattern.as_deref().unwrap_or(&decl_path);
                self.blame(target, &format!("Lean: {message}"), false, false);
            }
        }
    }
}

/// The patterns of the functions outside the standard library that the extraction leaves
/// opaque: the candidates for `-abstract-externals`.
pub fn opaque_functions(out: &Path, entry: &Value) -> Result<Vec<String>> {
    let crate_name = entry["crate"].as_str().unwrap_or("");
    let llbc = out.join(format!("{crate_name}.llbc"));
    let val: Value = serde_json::from_slice(&fs::read(&llbc)?)?;
    let mut found = BTreeSet::new();
    for decl in val["translated"]["fun_decls"]
        .as_array()
        .into_iter()
        .flatten()
    {
        if decl.is_null() {
            continue;
        }
        let is_opaque = decl["body"].as_str() == Some("Opaque")
            || decl["body"]
                .as_object()
                .is_some_and(|m| m.contains_key("Opaque"));
        if is_opaque && let Some(name) = decl.pointer("/item_meta/name").and_then(|v| v.as_array())
        {
            let head = name
                .first()
                .and_then(|e| e.get("Ident"))
                .and_then(|v| v.as_array())
                .and_then(|a| a.first())
                .and_then(|s| s.as_str())
                .unwrap_or("");
            if !STD.contains(&head) {
                found.insert(name_pattern(name));
            }
        }
    }
    Ok(found.into_iter().collect())
}

/// What the derived options start over on: the options of Charon, the release, features and
/// models, `Cargo.lock` and the version of cargo lawful. They keep up with changes of the
/// sources, which only add options, and of `-abstract-externals`, which only leave opaque what
/// is.
pub fn derived_key(root: &Path, cfg: &Config) -> Result<String> {
    let mut tables = Map::new();
    for (name, tbl) in &cfg.package {
        let mut t = Map::new();
        t.insert("charon".into(), serde_json::to_value(&tbl.charon)?);
        if let Some(ref f) = tbl.features {
            t.insert("features".into(), serde_json::to_value(f)?);
        }
        if !tbl.part.is_empty() {
            t.insert("part".into(), serde_json::to_value(&tbl.part)?);
        }
        tables.insert(name.clone(), Value::Object(t));
    }
    let payload = json!([
        &cfg.charon,
        &cfg.release,
        &cfg.features,
        &cfg.models,
        tables,
        VERSION,
    ]);
    let mut digest = Sha256::new();
    digest.update(serde_json::to_vec(&payload)?);
    let lock_hash = Sha256::digest(fs::read(root.join("Cargo.lock"))?);
    digest.update(lock_hash);
    Ok(hex_encode(&digest.finalize()))
}

/// Build the extraction with Lean, without proofs: Lean rejecting it is a failure to repair
/// like one of Charon or Aeneas.
pub fn check_lean(root: &Path, out: &Path, cfg: &Config, entry: &Value) -> Result<()> {
    let empty = out.join("empty");
    fs::create_dir_all(&empty)?;
    let mut entry_copy = entry.clone();
    if let Some(obj) = entry_copy.as_object_mut() {
        obj.insert(
            "proofs".into(),
            Value::String(empty.to_string_lossy().into_owned()),
        );
    }
    let lean = project(root, out, cfg, &[entry_copy])?;
    let lib = entry["lib"].as_str().unwrap_or("");
    let mut progress = Progress::new("Checking");
    let res = run(
        &lean,
        &["lake".into(), "build".into(), format!("{lib}.Gen.Funs")],
        false,
        Some(&mut progress),
        (0.0, 1.0),
        &[],
    );
    progress.clear();
    res.map(|_| ())
}

/// Extract, repairing each failure of Charon, Aeneas or Lean with a derived Charon option
/// (see `Diagnosis`), until Lean builds the extraction. The derived options are kept in
/// `derived.json` in the output directory for the next extraction.
pub fn derive_and_extract(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    entry: &Value,
) -> Result<String> {
    let path = out.join("derived.json");
    let key = derived_key(root, cfg)?;
    let mut saved: Value = load(&path)?.unwrap_or_else(|| json!({}));
    if saved["key"].as_str() != Some(key.as_str()) {
        saved = json!({ "key": key, "charon": {} });
    }
    let entry_pkg = entry["package"].as_str().unwrap_or("");
    let pkg_name = package["name"].as_str().unwrap_or("");
    let mut options: Vec<String> = saved
        .pointer(&format!("/charon/{entry_pkg}"))
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default();
    if saved.get("charon").and_then(|v| v.as_object()).is_none() {
        saved["charon"] = json!({});
    }
    if saved["charon"].get(entry_pkg).is_none() {
        saved["charon"][entry_pkg] = json!([]);
    }

    let pkg_cfg = package_cfg(cfg, entry_pkg);
    let _q = quietly(true);
    for _ in 0..ROUNDS {
        let attempt_res = extract(root, out, &pkg_cfg, package, entry, &options)
            .and_then(|generated| check_lean(root, out, &pkg_cfg, entry).map(|()| generated));
        let err = match attempt_res {
            Ok(generated) => return Ok(generated),
            Err(e) => e,
        };
        let failure_msg = err.to_string();
        let output = err.output().unwrap_or("").to_string();

        let mut given_cfg = pkg_cfg.clone();
        given_cfg.charon.extend(implied_opaque(&pkg_cfg));
        given_cfg.charon.extend(options.iter().cloned());

        let mut diagnosis = Diagnosis::new(out, entry, given_cfg);
        diagnosis.uncalled(&output);
        if diagnosis.repairs.is_empty() {
            if lean_error_re().is_match(&output) {
                diagnosis.lean(&output);
            } else {
                diagnosis.charon();
                diagnosis.aeneas();
            }
        }
        if diagnosis.repairs.is_empty() {
            for line in &diagnosis.stuck {
                status_color("Unrepaired", line, "1;31");
            }
            show_failure(&output);
            hints(&output);
            return Err(LawfulError::failure(
                format!("{failure_msg}, and no derived option repairs it"),
                output,
            ));
        }
        for (option, _) in &diagnosis.repairs {
            options.push(option.clone());
        }
        saved["charon"][entry_pkg] = serde_json::to_value(&options)?;
        if saved.get("why").and_then(|v| v.as_object()).is_none() {
            saved["why"] = json!({});
        }
        if saved["why"]
            .get(entry_pkg)
            .and_then(|v| v.as_object())
            .is_none()
        {
            saved["why"][entry_pkg] = json!({});
        }
        if let Some(why_map) = saved["why"][entry_pkg].as_object_mut() {
            for (opt, why) in &diagnosis.repairs {
                why_map.insert(opt.clone(), Value::String(why.clone()));
            }
        }
        save(&path, &saved)?;
        for (option, _) in &diagnosis.repairs {
            let (verb, item) = option.split_once('=').unwrap_or((option.as_str(), ""));
            let label = match verb {
                "--hide-traits" => "Hidden",
                "--include" => "Included",
                "--exclude" => "Excluded",
                _ => "Opaque",
            };
            status_color(label, item, "1;33");
        }
    }
    Err(LawfulError::msg(format!(
        "the extraction of {pkg_name} still fails after {ROUNDS} rounds of derived options"
    )))
}

/// The configuration without `-abstract-externals`, which init derives.
pub fn without_assumptions(cfg: &Config) -> Config {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < cfg.aeneas.len() {
        if cfg.aeneas[i] == "-abstract-externals" {
            i += 2;
            continue;
        }
        kept.push(cfg.aeneas[i].clone());
        i += 1;
    }
    let mut out = cfg.clone();
    out.aeneas = kept;
    out
}

fn collect_fun_ids(val: &Value, out: &mut Vec<i64>) {
    let mut stack = vec![val];
    while let Some(node) = stack.pop() {
        match node {
            Value::Object(map) => {
                if let Some(id) = map.get("Fun").and_then(|v| v.as_i64()) {
                    out.push(id);
                }
                for v in map.values() {
                    stack.push(v);
                }
            }
            Value::Array(arr) => {
                for v in arr {
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
}

/// The opaque functions that the trait laws reach: a function the trait laws call must return
/// for a trait law to return true. Charon translates with `--monomorphize` from the lawful
/// implementations, so each call is resolved to the function it runs and only the functions the
/// trait laws reach are translated. The standard library (modeled in Aeneas's library), the
/// modeled crates and the glue of the compiler (drops) are left out.
///
/// The standard library also calls back into the crate: `PartialEq::ne` calls `eq`,
/// `Option::map` its closure. A translation that leaves its bodies opaque misses those calls,
/// and one that extracts them misses the calls of bodies Charon fails on. The list is the union
/// of both: every opaque function of the first, and of the second those that code outside the
/// standard library calls, as the standard library itself reaches libc and the like.
pub fn derive_assumptions(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    entry: &Value,
) -> Result<Vec<String>> {
    let entry_pkg = entry["package"].as_str().unwrap_or("");
    let entry_cargo = entry["cargo"].as_str().unwrap_or("");
    let crate_name = package["crate"].as_str().unwrap_or("");
    let pkg_cfg = package_cfg(cfg, entry_pkg);
    let (charon, _) = tools_paths(&pkg_cfg)?;
    let derived: Vec<String> = load::<Value>(&out.join("derived.json"))?
        .and_then(|v| {
            v.pointer(&format!("/charon/{entry_pkg}"))
                .and_then(|a| a.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|x| x.as_str().map(String::from))
                        .collect()
                })
        })
        .unwrap_or_default();
    let models = build_models(root, out, &pkg_cfg, Some(entry_cargo))?;
    let mut skip: HashSet<String> = STD.iter().map(|s| (*s).to_string()).collect();
    for c in model_crates(&pkg_cfg) {
        skip.insert(c.replace('-', "_"));
    }

    let mut progress = Progress::new("Deriving");
    let mut found = BTreeSet::new();
    let steps: [&[&str]; 2] = [
        &[],
        &[
            "--include=core::*",
            "--include=alloc::*",
            "--include=std::*",
        ],
    ];
    let target_dir = out.join("cache/charon").to_string_lossy().into_owned();
    let rustflags = capped_rustflags();

    let res = (|| -> Result<()> {
        let ext_root = extraction_root(root, out, &pkg_cfg)?;
        for (step, extra) in steps.iter().enumerate() {
            let llbc = out.join(format!("{crate_name}.mono{step}.llbc"));
            // The preset of Aeneas shares tuple declarations, which --monomorphize cannot.
            let mut args = vec![
                charon.to_string_lossy().into_owned(),
                "cargo".into(),
                "--monomorphize".into(),
            ];
            args.extend(extra.iter().map(|s| (*s).to_string()));
            args.extend(["--dest-file".into(), llbc.to_string_lossy().into_owned()]);
            args.extend(charon_options(&pkg_cfg, package, entry, &models, &derived));
            run(
                &ext_root,
                &args,
                false,
                Some(&mut progress),
                (step as f64 / 2.0, (step + 1) as f64 / 2.0),
                &[("CARGO_TARGET_DIR", &target_dir), ("RUSTFLAGS", &rustflags)],
            )?;

            let val: Value = serde_json::from_slice(&fs::read(&llbc)?)?;
            let mut funs: HashMap<i64, &Value> = HashMap::new();
            for f in val["translated"]["fun_decls"]
                .as_array()
                .into_iter()
                .flatten()
            {
                if !f.is_null()
                    && let Some(id) = f["def_id"].as_i64()
                {
                    funs.insert(id, f);
                }
            }

            let has_body = |f: &Value| -> bool {
                f["body"]
                    .as_object()
                    .is_some_and(|m| m.contains_key("Structured") || m.contains_key("Unstructured"))
            };

            fn crate_of(f: &Value) -> &str {
                f.pointer("/item_meta/name/0/Ident/0")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
            }

            let assumed = |f: &Value| -> Option<String> {
                let name = f.pointer("/item_meta/name")?.as_array()?;
                if has_body(f)
                    || skip.contains(crate_of(f))
                    || name.iter().any(|e| e.get("Builtin").is_some())
                {
                    return None;
                }
                let parts: Vec<&str> = name
                    .iter()
                    .filter(|e| e.get("Instantiated").is_none())
                    .map(|e| {
                        e.get("Ident")
                            .and_then(|v| v.as_array())
                            .and_then(|a| a.first())
                            .and_then(|s| s.as_str())
                            .unwrap_or("_")
                    })
                    .collect();
                Some(parts.join("::"))
            };

            if extra.is_empty() {
                for f in funs.values() {
                    if let Some(p) = assumed(f) {
                        found.insert(p);
                    }
                }
                continue;
            }

            let traits: Vec<String> = entry["impls"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|i| i["trait"].as_str().map(|t| format!("{t}::")))
                .collect();
            let mut todo: Vec<(i64, Option<i64>)> = Vec::new();
            for (&id, f) in &funs {
                let started = f
                    .pointer("/item_meta/started_from")
                    .and_then(|v| v.as_bool())
                    == Some(true);
                let pat = f
                    .pointer("/item_meta/name")
                    .and_then(|v| v.as_array())
                    .map(|a| name_pattern(a))
                    .unwrap_or_default();
                if started || traits.iter().any(|t| pat.starts_with(t)) {
                    todo.push((id, None));
                }
            }
            let mut seen: HashSet<i64> = HashSet::new();
            while let Some((i, caller)) = todo.pop() {
                let Some(f) = funs.get(&i) else {
                    continue;
                };
                if !has_body(f) {
                    if let (Some(p), Some(caller_id)) = (assumed(f), caller)
                        && let Some(caller_f) = funs.get(&caller_id)
                        && !STD.contains(&crate_of(caller_f))
                    {
                        found.insert(p);
                    }
                    continue;
                }
                if seen.insert(i) {
                    let mut callees = Vec::new();
                    collect_fun_ids(&f["body"], &mut callees);
                    for c in callees {
                        todo.push((c, Some(i)));
                    }
                }
            }
        }
        Ok(())
    })();
    progress.clear();
    res?;
    Ok(found.into_iter().collect())
}

/// The span of the brackets of the top-level array `key` in TOML text, or `None`.
pub fn array_span(text: &str, key: &str) -> Option<(usize, usize)> {
    let re = Regex::new(&format!(r"(?m)^{}\s*=\s*\[", regex::escape(key))).ok()?;
    let m = re.find(text)?;
    let bytes = text.as_bytes();
    let mut i = m.end();
    while i < bytes.len() && bytes[i] != b']' {
        if bytes[i] == b'#' {
            match text[i..].find('\n') {
                Some(nl) => i += nl,
                None => return None,
            }
        } else if bytes[i] == b'"' || bytes[i] == b'\'' {
            let quote = bytes[i];
            i += 1;
            while i < bytes.len() && bytes[i] != quote {
                if bytes[i] == b'\\' && quote == b'"' {
                    i += 2;
                } else {
                    i += 1;
                }
            }
        }
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b']' {
        Some((m.end() - 1, i + 1))
    } else {
        None
    }
}

/// Replace the `-abstract-externals` of `lawful.toml` with the derived ones, keeping its other
/// options of Aeneas.
pub fn write_assumptions(path: &Path, cfg: &Config, patterns: &[String]) -> Result<()> {
    let kept = without_assumptions(cfg).aeneas;
    let mut body = String::new();
    for o in &kept {
        body.push_str(&format!("  {},\n", serde_json::to_string(o)?));
    }
    body.push_str("  # Derived by cargo lawful init (--monomorphize): the opaque functions the trait laws reach.\n");
    body.push_str(
        "  # Each is an assumption that the function is deterministic and returns on every\n",
    );
    body.push_str("  # input: review it, or --include the function and prove it instead.\n");
    for p in patterns {
        body.push_str(&format!(
            "  \"-abstract-externals\", {},\n",
            serde_json::to_string(p)?
        ));
    }
    let text = fs::read_to_string(path)?;
    let updated = if let Some((start, end)) = array_span(&text, "aeneas") {
        format!("{}[\n{body}]{}", &text[..start], &text[end..])
    } else {
        static TABLE_RE: OnceLock<Regex> = OnceLock::new();
        let table_re = TABLE_RE.get_or_init(|| Regex::new(r"(?m)^\[").unwrap());
        let at = table_re
            .find(&text)
            .map(|m| m.start())
            .unwrap_or(text.len());
        format!("{}aeneas = [\n{body}]\n\n{}", &text[..at], &text[at..])
    };
    fs::write(path, updated)?;
    Ok(())
}
