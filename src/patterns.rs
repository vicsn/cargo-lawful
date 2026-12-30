//! The name patterns of Charon, and what to try on a known failure.

use crate::config::Config;
use crate::term::{ansi_re, session, status_color};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const STD: &[&str] = &["core", "alloc", "std"];
pub const MATCHED: &[&str] = &["--include"];

pub fn span_of(meta: &Value) -> Option<(u64, (u64, u64), (u64, u64))> {
    let span = meta.get("span")?;
    let data = span
        .get("Untagged")
        .or_else(|| span.get("Tagged"))
        .unwrap_or(span)
        .get("data")?;
    let file_id = data.get("file_id")?.as_u64()?;
    let beg = (data["beg"]["line"].as_u64()?, data["beg"]["col"].as_u64()?);
    let end = (data["end"]["line"].as_u64()?, data["end"]["col"].as_u64()?);
    Some((file_id, beg, end))
}

pub fn name_pattern(name: &[Value]) -> String {
    name.iter()
        .map(|e| {
            e.get("Ident")
                .and_then(|v| v.as_array())
                .and_then(|a| a.first())
                .and_then(|s| s.as_str())
                .unwrap_or("_")
        })
        .collect::<Vec<_>>()
        .join("::")
}

pub fn simple_pattern(pattern: &str) -> String {
    let mut out = String::new();
    let mut depth = 0i32;
    for c in pattern.chars() {
        if c == '{' {
            if depth == 0 {
                out.push('_');
            }
            depth += 1;
        } else if c == '}' {
            depth -= 1;
        } else if depth == 0 {
            out.push(c);
        }
    }
    out
}

pub fn trait_path(decl: &Value) -> String {
    decl["item_meta"]["name"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|e| {
            e.get("Ident")
                .and_then(|v| v.as_array())
                .and_then(|a| a.first())
                .and_then(|s| s.as_str())
        })
        .collect::<Vec<_>>()
        .join("::")
}

const HINTS: &[(&str, &str)] = &[
    (
        r"Breaks to outer loops are not supported",
        "Aeneas can not structure this loop: try --mir=elaborated in charon of the package's table",
    ),
    (
        r"failed to synthesize(?:.*\n){0,3}?.*Discriminant",
        "Lean has no Discriminant instance for an enum that the code compares through a helper of the standard library (Result::is_err, a derived Ord): leave the helper opaque with --opaque=<item> if no proof reads it, or call a modeled one (is_ok) in lawful code",
    ),
    (
        r"Found unexpected constant: \(\)",
        "Aeneas does not translate an inlined Iterator method that breaks with ControlFlow<(), ()> (any, all, find): remove its --inline, and state the law on the path before the call",
    ),
    (
        r"can't find crate for",
        "the cache of Charon is stale: delete <output>/cache/charon and extract again",
    ),
    (
        r"Can not instantiate a type parameter with `([\w:]+)[^`]*`: the trait object type",
        "lawful.toml accepts no -ignore-drop-code. {0} holds a trait object, whose drop Aeneas can not see: if no proof reads a value of the type, leave it opaque with --opaque={0} in charon of the package's table, and write beside it what that assumes (dropping it returns and has no effect)",
    ),
    (
        r"Can not instantiate a type parameter with `([\w:]+)[^`]*`: the type `[^`]*` is opaque and its drop code is unknown",
        "lawful.toml accepts no -ignore-drop-code. Model {0} in safe Rust (in [models]) if it is a dependency type, or state the law on the path before a value of that type is passed to generic code",
    ),
    (
        r"failed to synthesize\s+Decidable \w+",
        "Aeneas wrote a comparison as a proposition where the code binds a bool: the value of an if or a match with a branch that ends in a comparison (let b = if c { true } else { x <= y }). In lawful code write that branch as if x <= y { true } else { false }; a production function that does it stays out of reach until Aeneas is fixed: state the law on what it calls",
    ),
    (
        r"(?i)\bcoroutine\b|async (?:fn|block|closure)s? (?:is|are) not supported",
        "Charon and Aeneas translate no async code: state the law on a synchronous function that it calls, or on a model that another law or a test links to production",
    ),
];

pub fn hints(output: &str) {
    let clean = ansi_re().replace_all(output, "");
    for (pattern, advice) in HINTS {
        let re = Regex::new(pattern).unwrap();
        for caps in re.captures_iter(&clean) {
            let said = if let Some(g1) = caps.get(1) {
                advice.replace("{0}", g1.as_str())
            } else {
                (*advice).to_string()
            };
            let mut s = session().lock().unwrap();
            if s.hinted.insert(said.clone()) {
                drop(s);
                status_color("Hint", &said, "1;36");
            }
        }
    }
}

pub fn shared_options(cfg: &Config, name: &str) -> Vec<String> {
    if cfg.package.contains_key(name) {
        return Vec::new();
    }
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut order: Vec<String> = Vec::new();
    for table in cfg.package.values() {
        let mut seen = BTreeSet::new();
        for opt in &table.charon {
            if seen.insert(opt.clone()) {
                if !counts.contains_key(opt) {
                    order.push(opt.clone());
                }
                *counts.entry(opt.clone()).or_insert(0) += 1;
            }
        }
    }
    order
        .into_iter()
        .filter(|opt| counts.get(opt).copied().unwrap_or(0) > 1)
        .collect()
}

pub fn pattern_elements(pattern: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    let bytes = pattern.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if depth == 0 && pattern[i..].starts_with("::") {
            out.push(std::mem::take(&mut current));
            i += 2;
            continue;
        }
        let ch = pattern[i..].chars().next().unwrap();
        if matches!(ch, '{' | '<' | '(' | '[') {
            depth += 1;
        } else if matches!(ch, '}' | '>' | ')' | ']')
            && !(ch == '>' && i > 0 && bytes[i - 1] == b'-')
        {
            depth -= 1;
        }
        current.push(ch);
        i += ch.len_utf8();
    }
    out.push(current);
    out
}

pub fn pattern_matches(pattern: &str, name: &[Value]) -> bool {
    for (i, element) in pattern_elements(pattern).iter().enumerate() {
        if element == "*" {
            return true;
        }
        if i >= name.len() {
            return false;
        }
        let ident = name[i]
            .get("Ident")
            .and_then(|v| v.as_array())
            .and_then(|a| a.first())
            .and_then(|s| s.as_str());
        if element == "_" {
            continue;
        }
        if element.starts_with('{') {
            if ident.is_some() {
                return false;
            }
        } else if ident != Some(element.split('<').next().unwrap_or(element)) {
            return false;
        }
    }
    true
}

pub fn item_names(crate_val: &Value) -> Vec<Vec<Value>> {
    let mut names = Vec::new();
    for key in [
        "fun_decls",
        "type_decls",
        "trait_decls",
        "trait_impls",
        "global_decls",
    ] {
        for d in crate_val[key].as_array().into_iter().flatten() {
            if let Some(arr) = d.pointer("/item_meta/name").and_then(|v| v.as_array()) {
                names.push(arr.clone());
            }
        }
    }
    for t in crate_val["trait_decls"].as_array().into_iter().flatten() {
        for m in t["methods"].as_array().into_iter().flatten() {
            if let Some(arr) = m
                .pointer("/skip_binder/item_meta/name")
                .and_then(|v| v.as_array())
            {
                names.push(arr.clone());
            }
        }
    }
    names
}

pub fn unmatched_patterns(options: &[String], crate_val: &Value) -> Vec<(String, Vec<String>)> {
    let names = item_names(crate_val);
    let mut found = Vec::new();
    for option in options {
        let Some((verb, pattern)) = option.split_once('=') else {
            continue;
        };
        if !MATCHED.contains(&verb) || names.iter().any(|n| pattern_matches(pattern, n)) {
            continue;
        }
        let elems = pattern_elements(pattern);
        let last = elems
            .last()
            .map(|s| s.split('<').next().unwrap_or(s))
            .unwrap_or("");
        let mut near: BTreeSet<String> = BTreeSet::new();
        for n in &names {
            let last_ident = n
                .last()
                .and_then(|e| e.get("Ident"))
                .and_then(|v| v.as_array())
                .and_then(|a| a.first())
                .and_then(|s| s.as_str());
            if last_ident == Some(last) {
                near.insert(name_pattern(n));
            }
        }
        found.push((option.clone(), near.into_iter().take(4).collect()));
    }
    found
}

pub fn warn_unmatched(cfg: &Config, llbc: &Path) {
    let options: Vec<String> = {
        let s = session().lock().unwrap();
        cfg.charon
            .iter()
            .filter(|o| MATCHED.iter().any(|m| o.starts_with(m)) && !s.warned.contains(*o))
            .cloned()
            .collect()
    };
    if options.is_empty() || !llbc.exists() || cfg.probe {
        return;
    }
    let Ok(bytes) = fs::read(llbc) else {
        return;
    };
    let Ok(val): std::result::Result<Value, _> = serde_json::from_slice(&bytes) else {
        return;
    };
    for (option, near) in unmatched_patterns(&options, &val["translated"]) {
        session().lock().unwrap().warned.insert(option.clone());
        let suffix = if near.is_empty() {
            ": nothing that the extraction reaches has this path".to_string()
        } else {
            format!("; did you mean {}?", near.join(", "))
        };
        status_color(
            "Unmatched",
            &format!("{option} names no item of the translation{suffix}"),
            "1;33",
        );
    }
}
