//! The roles of the files of a lawful module, by which the audit report sorts what a law reaches.
//!
//! A file is lawful if it lies in a lawful module (`lawful.rs` or `lawful/`), which an auditor reads
//! rather than Lean proves about, and production otherwise. Lawful files have a role:
//!   statement   `laws.rs` and the rest of `laws/` (inputs, terms): what the law says
//!   attacker    `laws/attacker.rs`: what the adversary controls
//!   model       `environment/model` and the shared hash model: what production does not compute
//!   harness     `environment/harness`: plumbing that runs production
//!   extract     `environment/extract`: searches whose result the law checks
//!   other       any other file of a lawful module

use std::path::Path;

pub const ROLES: &[&str] = &[
    "statement",
    "attacker",
    "model",
    "harness",
    "extract",
    "other",
];

/// The roles that a law assumes rather than runs production through.
pub const ASSUMPTIONS: &[&str] = &["attacker", "model"];

/// Whether a path of the repository is in a lawful module.
pub fn is_lawful(path: &str) -> bool {
    path.ends_with("/lawful.rs") || path.contains("/lawful/")
}

/// The role of a file of a lawful module, from its path below `lawful/`.
pub fn role(path: &str) -> &'static str {
    let rest = path.split_once("/lawful/").map(|(_, r)| r).unwrap_or("");
    // The attacker lives in laws/ but is an assumption, not the statement.
    if rest == "laws/attacker.rs" || rest.starts_with("laws/attacker/") {
        return "attacker";
    }
    if rest == "laws.rs" || rest.starts_with("laws/") {
        return "statement";
    }
    if rest == "environment.rs" || rest.starts_with("environment/model") {
        return "model";
    }
    if rest.starts_with("environment/harness") {
        return "harness";
    }
    if rest.starts_with("environment/extract") {
        return "extract";
    }
    "other"
}

fn normpath(file: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for seg in file.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if let Some(&last) = parts.last() {
                    if last != ".." {
                        parts.pop();
                    } else {
                        parts.push("..");
                    }
                } else {
                    parts.push("..");
                }
            }
            other => parts.push(other),
        }
    }
    if parts.is_empty() {
        ".".to_string()
    } else {
        parts.join("/")
    }
}

/// The path of `file` from the repository root, or `None` if it lies outside it.
pub fn repo_path(_target: &str, file: &str) -> Option<String> {
    if Path::new(file).is_absolute() {
        return None;
    }
    // cargo lawful runs Charon at the repository root, so the extraction records paths from it.
    let path = normpath(file);
    if path.starts_with("..") {
        None
    } else {
        Some(path)
    }
}
