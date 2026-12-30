//! Check that lawful modules follow one file layout.
//!
//! A lawful module states the laws that cargo lawful proves in Lean: a `lawful.rs` beside the
//! code under proof, with its files in `lawful/`. Aeneas names every extracted function after its
//! module path, so the layout is also how the proofs name what they prove.
//!
//! Rules:
//! 1. A `lawful/` directory sits beside a `lawful.rs` that declares its files, and a `lawful.rs`
//!    has a `lawful/` directory beside it.
//! 2. The files of `lawful/` are named for their role: `laws.rs` (required unless
//!    `environment.rs` is the only file), and optionally `environment.rs`, `fuzz.rs` and
//!    `tests.rs`. What the adversary controls, if anything, is `laws/attacker.rs` (or
//!    `laws/attacker/`), and nowhere else.
//! 3. A file that outgrows itself becomes a directory of the same name beside it: `environment.rs`
//!    declares the files of `environment/`, which are named for what they hold, such as
//!    `environment/model.rs` (never `environment_model.rs`).
//! 4. Every file is declared by its parent as `#[path = "<parent>/<name>.rs"] mod <name>;`, so a
//!    file's name is its module's name. No `mod.rs`, no undeclared file, and no file module
//!    without `#[path]`. A lawful module may share the model of another one: the path of
//!    `model.rs` may lead to the `environment/model.rs` of another `lawful/` directory.
//! 5. Names are `snake_case`.
//! 6. `cargo lawful` compiles a lawful module with `cfg(lawful)`: a `#[cfg(...)]` on the
//!    declaration of a lawful module (`mod lawful;`) or of an import from one (`use ...lawful...;`,
//!    other than its fuzz glue) outside `lawful/`, or on the `stability_scope!` around it, names
//!    `lawful`, so that extraction never depends on a feature.
//! 7. A lawful module with laws allows dead code under `cfg(lawful)`
//!    (`#![cfg_attr(lawful, allow(dead_code))]`).
//! 8. In `lawful.toml`, the table of a package that has `-abstract-externals` has a comment that
//!    says `Assumption`, which states what they assume.

use crate::error::{LawfulError, Result};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const ROLES: &[&str] = &["laws", "environment", "fuzz", "tests"];
// The only place of the attacker, relative to lawful/.
const ATTACKER: &str = "laws";
const REQUIRED: &[&str] = &["laws"];

fn name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[a-z][a-z0-9]*(_[a-z0-9]+)*$").unwrap())
}

// Outer attributes, then a file module declaration `mod name;`.
fn declaration_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;",
        )
        .unwrap()
    })
}

fn path_attr_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r#"#\[path\s*=\s*"([^"]*)"\]"#).unwrap())
}

fn attr_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"#\[[^\]]*\]").unwrap())
}

// A cfg attribute, and the head of a stability_scope! block up to its opening brace.
fn cfg_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?s)#\[cfg\((.*?)\)\]\s*$").unwrap())
}

fn scope_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"stability_scope!\s*\(([^{]*)\{").unwrap())
}

// An import from a lawful module, with its outer attributes.
fn import_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?use\s+[^;]*\blawful\b[^;]*;")
            .unwrap()
    })
}

fn lawful_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\blawful\b").unwrap())
}

fn lawful_fuzz_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\blawful::fuzz\b").unwrap())
}

fn package_table_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?m)^\[package\.([^\]]+)\]\s*$").unwrap())
}

fn assumption_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\s*#.*\bAssumptions?\b").unwrap())
}

/// Result of checking the lawful layout of a repository.
#[derive(Debug, Clone)]
pub struct LayoutReport {
    pub modules: usize,
    pub problems: Vec<String>,
}

/// Run git in the repository and return its stdout.
fn git(root: &Path, args: &[&str]) -> Result<String> {
    let output = Command::new("git").args(args).current_dir(root).output()?;
    if !output.status.success() {
        return Err(LawfulError::msg(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Rust files that git tracks or would track.
fn source_files(root: &Path) -> Result<Vec<PathBuf>> {
    let out = git(
        root,
        &[
            "ls-files",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "*.rs",
        ],
    )?;
    Ok(out
        .lines()
        .map(|line| root.join(line))
        .filter(|p| p.is_file())
        .collect())
}

/// The text of a file without its line comments.
fn stripped(path: &Path) -> Result<String> {
    let content = fs::read_to_string(path)?;
    Ok(content
        .lines()
        .map(|line| line.split("//").next().unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n"))
}

/// The file modules that `path` declares: `(module name, its #[path] or None)`.
fn declarations(path: &Path) -> Result<Vec<(String, Option<String>)>> {
    let text = stripped(path)?;
    let mut found = Vec::new();
    for caps in declaration_re().captures_iter(&text) {
        let attrs = caps.get(1).map_or("", |m| m.as_str());
        let name = caps.get(2).map_or("", |m| m.as_str()).to_string();
        let last_path = path_attr_re()
            .captures_iter(attrs)
            .filter_map(|c| c.get(1).map(|m| m.as_str().to_string()))
            .last();
        found.push((name, last_path));
    }
    Ok(found)
}

/// The `stability_scope!` blocks of `text`: `(start, end, head)` by byte offset.
fn scopes(text: &str) -> Vec<(usize, usize, String)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for caps in scope_re().captures_iter(text) {
        let m = caps.get(0).unwrap();
        let head = caps.get(1).map_or("", |g| g.as_str()).to_string();
        let mut depth: i32 = 1;
        let mut i = m.end();
        while depth > 0 && i < bytes.len() {
            match bytes[i] {
                b'{' => depth += 1,
                b'}' => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        found.push((m.start(), i, head));
    }
    found
}

fn posix_rel(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    rel.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

struct Checker {
    root: PathBuf,
    problems: Vec<String>,
}

impl Checker {
    fn new(root: PathBuf) -> Self {
        Self {
            root,
            problems: Vec::new(),
        }
    }

    fn rel(&self, path: &Path) -> String {
        posix_rel(&self.root, path)
    }

    fn report(&mut self, path: &Path, message: impl AsRef<str>) {
        self.problems
            .push(format!("{}: {}", self.rel(path), message.as_ref()));
    }

    /// Whether `value` leads from `parent` to the model, elsewhere, of another lawful module.
    fn shared_model(&self, parent: &Path, name: &str, value: &str) -> bool {
        if name != "model" || !value.starts_with("../") {
            return false;
        }
        let Some(parent_dir) = parent.parent() else {
            return false;
        };
        let Ok(target) = fs::canonicalize(parent_dir.join(value)) else {
            return false;
        };
        if !target.is_file() {
            return false;
        }
        let parts: Vec<String> = target
            .components()
            .filter_map(|c| match c {
                Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
                _ => None,
            })
            .collect();
        parts.len() >= 3
            && parts[parts.len() - 3] == "lawful"
            && parts[parts.len() - 2] == "environment"
            && parts[parts.len() - 1] == "model.rs"
    }

    /// Check `directory`, whose files `parent` (the `.rs` file beside it) declares.
    ///
    /// `where_` is the path of `directory` below `lawful/`, empty for `lawful/` itself.
    fn directory(&mut self, parent: &Path, directory: &Path, where_: &str) -> Result<()> {
        let top = where_.is_empty();
        let roles = ROLES.join(", ");
        let dir_name = directory
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();

        let mut entries: Vec<PathBuf> = fs::read_dir(directory)?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        entries.sort();

        let mut files: BTreeMap<String, PathBuf> = BTreeMap::new();
        for entry in entries {
            let ext = entry.extension().and_then(|e| e.to_str());
            if top && entry.is_file() && ext == Some("md") {
                continue;
            }
            let stem = entry
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            let entry_name = entry
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default();
            let misplaced = stem == "attacker" && where_ != ATTACKER;
            if misplaced {
                self.report(
                    &entry,
                    format!("the attacker belongs in {ATTACKER}/attacker.rs"),
                );
            }
            if entry.is_dir() {
                if !directory.join(format!("{entry_name}.rs")).is_file() {
                    self.report(
                        &entry,
                        format!("no {entry_name}.rs beside it to declare its files"),
                    );
                } else if top && !ROLES.contains(&entry_name.as_str()) && !misplaced {
                    self.report(
                        &entry,
                        format!("directory of a file that is not a role ({roles})"),
                    );
                }
            } else if ext != Some("rs") {
                self.report(&entry, "not a Rust file");
            } else if stem == "mod" {
                self.report(
                    &entry,
                    format!("use {dir_name}.rs beside the directory, not mod.rs"),
                );
            } else if !name_re().is_match(&stem) {
                self.report(&entry, "name is not snake_case");
            } else {
                files.insert(stem.clone(), entry.clone());
                if top && !ROLES.contains(&stem.as_str()) && !misplaced {
                    let role = ROLES
                        .iter()
                        .copied()
                        .find(|r| stem.starts_with(&format!("{r}_")));
                    let hint = match role {
                        Some(r) => format!("; move it to {r}/{}.rs", &stem[r.len() + 1..]),
                        None => String::new(),
                    };
                    self.report(&entry, format!("not a role ({roles}){hint}"));
                }
            }
        }

        // A module with only an environment, such as the shared hash model, has no laws.
        if top && !(files.len() == 1 && files.contains_key("environment")) {
            for role in REQUIRED {
                if !files.contains_key(*role) {
                    self.report(directory, format!("missing {role}.rs"));
                }
            }
        }

        let mut declared: BTreeSet<String> = BTreeSet::new();
        for (name, value) in declarations(parent)? {
            let expected = format!("{dir_name}/{name}.rs");
            match value {
                None => {
                    self.report(
                        parent,
                        format!(r#"mod {name}; needs #[path = "{expected}"]"#),
                    );
                }
                Some(ref val) if self.shared_model(parent, &name, val) => {
                    declared.insert(name);
                }
                Some(ref val) if val != &expected => {
                    self.report(
                        parent,
                        format!(r#"mod {name} has #[path = "{val}"], expected "{expected}""#),
                    );
                }
                Some(_) if declared.contains(&name) => {
                    self.report(parent, format!("declares mod {name} twice"));
                }
                Some(_) => {
                    declared.insert(name.clone());
                    if !files.contains_key(&name) {
                        self.report(parent, format!("declares {expected}, which does not exist"));
                    }
                }
            }
        }

        let parent_rel = self.rel(parent);
        for (stem, file) in &files {
            if !declared.contains(stem) {
                self.report(file, format!("not declared by {parent_rel}"));
            }
        }

        for (stem, file) in &files {
            let nested = directory.join(stem);
            if nested.is_dir() {
                let next_where = if where_.is_empty() {
                    stem.clone()
                } else {
                    format!("{where_}/{stem}")
                };
                self.directory(file, &nested, &next_where)?;
            } else {
                for (name, _) in declarations(file)? {
                    self.report(
                        file,
                        format!("declares mod {name} but has no {stem}/ directory"),
                    );
                }
            }
        }
        Ok(())
    }
}

/// Rule 6: the cfg gates of lawful modules and imports from them, outside `lawful/`, name
/// `lawful`.
fn gates(checker: &mut Checker, path: &Path) -> Result<()> {
    let text = stripped(path)?;
    let blocks = scopes(&text);

    let mut items: Vec<(usize, String, String)> = Vec::new();
    for caps in declaration_re().captures_iter(&text) {
        let name = caps.get(2).map_or("", |m| m.as_str());
        if name == "lawful" {
            let start = caps.get(0).unwrap().start();
            let attrs = caps.get(1).map_or("", |m| m.as_str()).to_string();
            items.push((start, attrs, format!("mod {name}")));
        }
    }
    // The fuzz glue of a lawful module runs only under a fuzzer, which enables its features.
    for caps in import_re().captures_iter(&text) {
        let full = caps.get(0).unwrap();
        if !lawful_fuzz_re().is_match(full.as_str()) {
            let attrs = caps.get(1).map_or("", |m| m.as_str()).to_string();
            items.push((
                full.start(),
                attrs,
                "an import from a lawful module".to_string(),
            ));
        }
    }

    for (start, attrs, what) in items {
        let mut cfgs: Vec<String> = Vec::new();
        for attr_match in attr_re().find_iter(&attrs) {
            for cfg_caps in cfg_re().captures_iter(attr_match.as_str()) {
                if let Some(c) = cfg_caps.get(1) {
                    cfgs.push(c.as_str().to_string());
                }
            }
        }
        for (b_start, b_end, head) in &blocks {
            if *b_start < start && start < *b_end && head.contains("cfg(") {
                cfgs.push(head.clone());
            }
        }
        for cfg in cfgs {
            if !lawful_re().is_match(&cfg) {
                let line = text[..start].bytes().filter(|&b| b == b'\n').count() + 1;
                let collapsed = cfg.split_whitespace().collect::<Vec<_>>().join(" ");
                checker.report(
                    path,
                    format!("line {line}: the cfg of {what} does not name lawful: {collapsed}"),
                );
            }
        }
    }
    Ok(())
}

/// Rule 8: a package of `lawful.toml` with `-abstract-externals` states what they assume.
fn check_abstract_externals(checker: &mut Checker, root: &Path) -> Result<()> {
    let lawful_toml = root.join("lawful.toml");
    if !lawful_toml.is_file() {
        return Ok(());
    }
    let text = fs::read_to_string(&lawful_toml)?;
    let tables: Vec<(usize, usize, String)> = package_table_re()
        .captures_iter(&text)
        .map(|c| {
            let m = c.get(0).unwrap();
            let name = c.get(1).map_or("", |g| g.as_str()).trim().to_string();
            (m.start(), m.end(), name)
        })
        .collect();
    for (i, &(_, body_start, ref name)) in tables.iter().enumerate() {
        let end = tables.get(i + 1).map_or(text.len(), |t| t.0);
        let lines: Vec<&str> = text[body_start..end].lines().collect();
        let used = lines.iter().any(|line| {
            line.split('#')
                .next()
                .unwrap_or("")
                .contains("\"-abstract-externals\"")
        });
        let stated = lines.iter().any(|line| assumption_re().is_match(line));
        if used && !stated {
            checker.report(
                &lawful_toml,
                format!("no comment states the Assumption of the -abstract-externals of {name}"),
            );
        }
    }
    Ok(())
}

/// Check the layout of every lawful module of the repository at `root`.
pub fn check(root: &Path) -> Result<LayoutReport> {
    let root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let mut checker = Checker::new(root.clone());
    let files = source_files(&root)?;

    let mut modules: Vec<PathBuf> = files
        .iter()
        .filter(|p| p.file_name().and_then(|n| n.to_str()) == Some("lawful.rs"))
        .cloned()
        .collect();
    modules.sort();

    let mut directories: BTreeSet<PathBuf> = BTreeSet::new();
    for path in &files {
        if let Ok(rel) = path.strip_prefix(&root) {
            let parent_parts: Vec<String> = rel
                .parent()
                .map(|p| {
                    p.components()
                        .filter_map(|c| match c {
                            Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
                            _ => None,
                        })
                        .collect()
                })
                .unwrap_or_default();
            if let Some(pos) = parent_parts.iter().position(|p| p == "lawful") {
                let mut dir = root.clone();
                for part in &parent_parts[..=pos] {
                    dir.push(part);
                }
                directories.insert(dir);
            }
        }
    }

    for directory in &directories {
        if !directory
            .parent()
            .is_some_and(|p| p.join("lawful.rs").is_file())
        {
            checker.report(directory, "no lawful.rs beside it");
        }
    }

    for module in &modules {
        let directory = module.parent().unwrap().join("lawful");
        if directory.join("laws.rs").is_file() {
            let content = fs::read_to_string(module)?;
            if !content.contains("#![cfg_attr(lawful, allow(dead_code))]") {
                checker.report(module, "needs #![cfg_attr(lawful, allow(dead_code))]");
            }
        }
        if directory.is_dir() {
            checker.directory(module, &directory, "")?;
        } else {
            checker.report(module, "no lawful/ directory beside it");
        }
    }

    for path in &files {
        let is_lawful_rs = path.file_name().and_then(|n| n.to_str()) == Some("lawful.rs");
        let in_lawful_dir = path
            .strip_prefix(&root)
            .ok()
            .and_then(|rel| rel.parent())
            .is_some_and(|parent| {
                parent
                    .components()
                    .any(|c| matches!(c, Component::Normal(s) if s == "lawful"))
            });
        if !in_lawful_dir && !is_lawful_rs {
            gates(&mut checker, path)?;
        }
    }

    check_abstract_externals(&mut checker, &root)?;

    Ok(LayoutReport {
        modules: modules.len(),
        problems: checker.problems,
    })
}

/// Check the layout of every lawful module of the repository, print each violation to stderr or
/// the summary to stdout, and return whether the layout passed.
pub fn run(root: &Path) -> Result<bool> {
    let report = check(root)?;
    for problem in &report.problems {
        eprintln!("{problem}");
    }
    if !report.problems.is_empty() {
        eprintln!("{} lawful layout problem(s)", report.problems.len());
        return Ok(false);
    }
    println!("{} lawful modules follow the layout", report.modules);
    Ok(true)
}
