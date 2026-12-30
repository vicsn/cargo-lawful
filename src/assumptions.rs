//! The options of lawful.toml that assume something, and whose code each assumption is about.

use crate::patterns::{STD, pattern_elements};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::sync::OnceLock;

pub const SOUND_CHARON_PREFIXES: &[&str] = &[
    "--opaque=",
    "--include=",
    "--hide-traits=",
    "--dissolve-traits=",
    "--remove-unused-clauses-of=",
    "--duplicate-defaulted-methods",
    "--monomorphize-mut",
    "--keep-called-closures",
    "--mir=",
];

pub const STD_PREFIXES: &[&str] = &["core::", "alloc::", "std::"];
pub const TIERS: &[&str] = &["target", "dependency", "std"];

pub fn tier_name(tier: &str) -> &'static str {
    match tier {
        "target" => "target code",
        "dependency" => "a dependency",
        "std" => "the standard library",
        "held" => "already assumed",
        _ => "unknown",
    }
}

pub fn weight(tier: &str) -> usize {
    match tier {
        "target" => 0,
        "dependency" => 1,
        "std" => 2,
        "held" => 3,
        _ => 4,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Assumption {
    pub kind: String,
    pub option: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pattern: Option<String>,
    pub tier: String,
    pub assumption: String,
}

pub fn segments(path: &str) -> Vec<String> {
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

pub fn crate_of(pattern: &str) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE
        .get_or_init(|| Regex::new(r"^\{impl(?:<[^>]*>)? ([A-Za-z_]\w*)|^([A-Za-z_]\w*)").unwrap());
    if let Some(caps) = re.captures(pattern.trim()) {
        caps.get(1)
            .or_else(|| caps.get(2))
            .map(|m| m.as_str().to_string())
            .unwrap_or_default()
    } else {
        String::new()
    }
}

pub fn tier_of(pattern: &str, workspace: &HashSet<String>) -> &'static str {
    let cr = crate_of(pattern);
    if STD.contains(&cr.as_str()) {
        "std"
    } else if workspace.contains(&cr) || cr == "crate" {
        "target"
    } else {
        "dependency"
    }
}

pub fn pattern_to_regex(pattern: &str) -> Regex {
    let mut parts = Vec::new();
    for part in pattern_elements(pattern) {
        if part == "*" {
            parts.push(".*".to_string());
            break;
        }
        if part == "_" || part.starts_with('{') {
            parts.push(r"(?:\{[^}]*\}|[^:]+)".to_string());
        } else {
            let head = part.split('<').next().unwrap_or(&part);
            parts.push(format!("{}(?:<[^>]*>)?", regex::escape(head)));
        }
    }
    Regex::new(&format!("^{}(?:::|$)", parts.join("::"))).unwrap()
}

pub fn implemented(element: &str) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re =
        RE.get_or_init(|| Regex::new(r"^\{impl(?:<[^{}]*?>)? ([\w:]+)(?:<.*>)? for ").unwrap());
    re.captures(element).map(|c| c[1].to_string())
}

pub fn covers(pattern: &str, path: &str) -> bool {
    let mut elements = pattern_elements(path);
    let parts = pattern_elements(pattern);
    if parts.first().is_some_and(|p| p.starts_with('{')) {
        if let Some(pos) = elements.iter().position(|e| e.starts_with('{')) {
            elements = elements[pos..].to_vec();
        } else {
            elements.clear();
        }
    }
    for (i, part) in parts.iter().enumerate() {
        if part == "*" {
            return true;
        }
        if i >= elements.len() {
            return false;
        }
        if part == "_" {
            continue;
        }
        if part.starts_with('{') {
            if !elements[i].starts_with('{') {
                return false;
            }
            let p_impl = implemented(part);
            if p_impl.is_some() && p_impl != implemented(&elements[i]) {
                return false;
            }
        } else if part.split('<').next() != elements[i].split('<').next() {
            return false;
        }
    }
    true
}

pub fn match_external_pattern<'a>(
    field: &str,
    rust_doc: Option<&str>,
    patterns: &'a [String],
) -> Option<&'a str> {
    if let Some(doc) = rust_doc {
        let stripped = segments(doc).join("::");
        for pat in patterns {
            if pattern_to_regex(pat).is_match(&stripped) {
                return Some(pat.as_str());
            }
        }
    }
    static TOK: OnceLock<Regex> = OnceLock::new();
    let tok_re = TOK.get_or_init(|| Regex::new(r"[^A-Za-z0-9]+").unwrap());
    let field_tokens: Vec<String> = tok_re
        .split(field)
        .filter(|t| !t.is_empty() && !t.chars().all(|c| c.is_ascii_digit()))
        .map(|t| t.to_ascii_lowercase())
        .collect();
    let mut best: Option<&'a str> = None;
    let mut best_score = 0usize;
    for pat in patterns {
        let pat_tokens: Vec<String> = tok_re
            .split(pat)
            .filter(|t| !t.is_empty() && *t != "_")
            .map(|t| t.to_ascii_lowercase())
            .collect();
        let Some(last) = pat_tokens.last() else {
            continue;
        };
        if !field_tokens.contains(last) {
            continue;
        }
        let score = pat_tokens
            .iter()
            .filter(|t| field_tokens.contains(*t))
            .count();
        if score > best_score {
            best_score = score;
            best = Some(pat.as_str());
        }
    }
    best
}

pub fn classify_options(
    silence_tracing: bool,
    charon: &[String],
    aeneas: &[String],
    workspace: &HashSet<String>,
) -> (Vec<Assumption>, Vec<String>, Vec<String>) {
    let mut assumptions = Vec::new();
    let mut explicit_opaque = Vec::new();
    let mut abstract_externals = Vec::new();

    if silence_tracing {
        assumptions.push(Assumption {
            kind: "silence-tracing".into(),
            option: "silence-tracing = true".into(),
            pattern: None,
            tier: "dependency".into(),
            assumption:
                "logging, and computing what is logged, changes nothing that a law observes".into(),
        });
    }

    for opt in charon {
        if let Some(pat) = opt.strip_prefix("--opaque=") {
            explicit_opaque.push(pat.to_string());
        } else if let Some(pat) = opt.strip_prefix("--inline=") {
            assumptions.push(Assumption {
                kind: "charon-inline".into(),
                option: opt.clone(),
                pattern: Some(pat.to_string()),
                tier: tier_of(pat, workspace).into(),
                assumption: "implementations that override a provided trait method do the same; for stdlib items, specializations match the generic body".into(),
            });
        } else if opt.starts_with("--inline-mut=") || opt == "--inline-mut-closures" {
            let pat = opt.split_once('=').map(|(_, p)| p).unwrap_or("");
            if pat.is_empty() || STD_PREFIXES.iter().any(|p| pat.starts_with(p)) {
                assumptions.push(Assumption {
                    kind: "charon-inline-mut".into(),
                    option: opt.clone(),
                    pattern: Some(pat.to_string()),
                    tier: "std".into(),
                    assumption: "for stdlib items, specializations match the generic body".into(),
                });
            }
        } else if let Some(pat) = opt.strip_prefix("--include=") {
            if STD_PREFIXES.iter().any(|p| pat.starts_with(p)) {
                assumptions.push(Assumption {
                    kind: "charon-std-include".into(),
                    option: opt.clone(),
                    pattern: Some(pat.to_string()),
                    tier: "std".into(),
                    assumption:
                        "specializations of this standard-library item match its generic body"
                            .into(),
                });
            }
        } else if !SOUND_CHARON_PREFIXES.iter().any(|p| opt.starts_with(p)) {
            assumptions.push(Assumption {
                kind: "charon-other".into(),
                option: opt.clone(),
                pattern: None,
                tier: "target".into(),
                assumption: "unclassified Charon option (audit manually)".into(),
            });
        }
    }

    let mut i = 0;
    while i < aeneas.len() {
        let opt = &aeneas[i];
        if opt == "-abstract-externals" && i + 1 < aeneas.len() {
            abstract_externals.push(aeneas[i + 1].clone());
            i += 2;
        } else {
            assumptions.push(Assumption {
                kind: "aeneas-other".into(),
                option: opt.clone(),
                pattern: None,
                tier: "target".into(),
                assumption: "unclassified Aeneas option (audit manually)".into(),
            });
            i += 1;
        }
    }

    (assumptions, explicit_opaque, abstract_externals)
}
