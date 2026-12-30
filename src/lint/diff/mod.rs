//! Fails when the production code of a crate differs from a baseline.
//!
//! The lawful work must not change what ships. This compares every production source file of the
//! workspace with the same file at the baseline revision, after [`normalize`] removed the items that
//! only the lawful builds compile (items under `cfg(lawful)`, `cfg(test)` and the ignored
//! features), formatting and comments. Visibility changes are not ignored, and are reported apart
//! from other changes.
//!
//! An exempt crate or file is not checked. The exemption is a ratchet: a crate or file that
//! matches the baseline must leave the list.

pub mod functions;
pub mod normalize;

pub use functions::{Function, functions};
pub use normalize::normalize;

use crate::error::{LawfulError, Result};
use similar::{ChangeTag, TextDiff};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

/// Path components and file names that are not production code: lawful modules, fuzz glue, tests
/// and benchmarks, all of which sit behind a lawful or test cfg on their `mod` declaration.
const NOT_PRODUCTION_DIRS: &[&str] = &["lawful", "fuzz", "test", "tests", "benches"];
const NOT_PRODUCTION_FILES: &[&str] = &[
    "lawful.rs",
    "fuzz.rs",
    "test.rs",
    "tests.rs",
    "conformance.rs",
];

/// Options for running the production-code diff linter.
#[derive(Debug, Clone, Default)]
pub struct DiffOptions {
    pub base: String,
    pub report: bool,
    pub ignored_features: Vec<String>,
    pub exempt_crates: BTreeSet<String>,
    pub exempt_files: BTreeSet<String>,
}

/// Result of listing production functions across a set of files.
#[derive(Debug, Clone, Default)]
pub struct ListedFunctions {
    pub functions: BTreeMap<String, Vec<Function>>,
    pub parse_errors: Vec<(String, String)>,
}

fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let output = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|err| LawfulError::msg(format!("git {args:?}: {err}")))?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(LawfulError::msg(format!(
            "git {args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        )))
    }
}

/// The crate directory of a production source file, or `None` if the path is not one.
pub fn crate_of(path: &str) -> Option<&str> {
    if !path.ends_with(".rs") || path.starts_with('.') {
        return None;
    }
    let (krate, rest) = match path.strip_prefix("src/") {
        Some(rest) => (".", rest),
        None => path.split_once("/src/")?,
    };
    let mut parts = rest.split('/').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_some() {
            if NOT_PRODUCTION_DIRS.contains(&part) {
                return None;
            }
        } else if NOT_PRODUCTION_FILES.contains(&part) {
            return None;
        }
    }
    if krate
        .split('/')
        .any(|part| NOT_PRODUCTION_DIRS.contains(&part))
    {
        return None;
    }
    Some(krate)
}

#[derive(Default)]
struct FileChange {
    /// Changed lines of the normalized file: (removed, added).
    removed: usize,
    added: usize,
    /// The change is gone once visibilities are erased from both sides? Then it is only a
    /// visibility change.
    visibility_only: bool,
    diff: String,
}

fn unified(base: &str, head: &str) -> (FileChange, String) {
    let diff = TextDiff::from_lines(base, head);
    let mut change = FileChange::default();
    for op in diff.iter_all_changes() {
        match op.tag() {
            ChangeTag::Delete => change.removed += 1,
            ChangeTag::Insert => change.added += 1,
            ChangeTag::Equal => {}
        }
    }
    let text = diff
        .unified_diff()
        .context_radius(2)
        .header("baseline", "head")
        .to_string();
    (change, text)
}

/// List the production functions of `paths` relative to `directory`.
///
/// Non-production files (lawful modules, fuzz glue, tests, benchmarks) are skipped. Files that
/// cannot be read or parsed are recorded in `parse_errors`.
pub fn list_functions<S: AsRef<str>>(
    directory: &Path,
    paths: &[S],
    ignored_features: &[String],
) -> ListedFunctions {
    let mut out = ListedFunctions::default();
    for path in paths {
        let path = path.as_ref();
        if crate_of(path).is_none() {
            continue;
        }
        let listed = fs::read_to_string(directory.join(path))
            .map_err(|err| err.to_string())
            .and_then(|source| functions::functions(&source, ignored_features));
        match listed {
            Ok(found) => {
                if !found.is_empty() {
                    out.functions.insert(path.to_string(), found);
                }
            }
            Err(err) => {
                out.parse_errors.push((path.to_string(), err));
            }
        }
    }
    out
}

/// Compare every production source file in `root` against `options.base` after normalizing away
/// lawful-only items, formatting, and comments.
///
/// Prints the diff summary to stdout and returns `Ok(true)` if `options.report` is set or if
/// there are zero violations and zero stale exemptions.
pub fn run_diff(root: &Path, options: &DiffOptions) -> Result<bool> {
    if options.base.is_empty() {
        return Err(LawfulError::msg("--base is required"));
    }
    let (base, exempt_crates, exempt_files) =
        (&options.base, &options.exempt_crates, &options.exempt_files);
    // A tree serves as well as a commit: cargo lawful lint diff --pr compares with the tree of the
    // baseline after the changes of a pull request.
    let commit = format!("{base}^{{tree}}");
    git(root, &["rev-parse", "--verify", "--quiet", &commit]).map_err(|_| {
        LawfulError::msg(format!(
            "baseline {base} is not in this clone; fetch its history (git fetch --unshallow)"
        ))
    })?;

    // Every production file that exists at the baseline or at the working tree.
    let mut paths: BTreeSet<String> = BTreeSet::new();
    for listing in [
        git(root, &["ls-tree", "-r", "--name-only", base])?,
        git(
            root,
            &["ls-files", "--cached", "--others", "--exclude-standard"],
        )?,
    ] {
        for line in String::from_utf8_lossy(&listing).lines() {
            if crate_of(line).is_some() {
                paths.insert(line.to_string());
            }
        }
    }

    // The crates that are scanned, with their number of production files.
    let mut scanned: BTreeMap<&str, usize> = BTreeMap::new();
    for path in &paths {
        *scanned
            .entry(crate_of(path).expect("filtered"))
            .or_default() += 1;
    }

    // Git compares the files first, so that only those that differ are read.
    let mut changed = BTreeSet::new();
    for listing in [
        git(
            root,
            &[
                "diff",
                "--name-only",
                "--no-renames",
                "--no-ext-diff",
                "--relative",
                base,
            ],
        )?,
        git(root, &["ls-files", "--others", "--exclude-standard"])?,
    ] {
        changed.extend(
            String::from_utf8_lossy(&listing)
                .lines()
                .map(str::to_string),
        );
    }

    let mut crates: BTreeMap<String, BTreeMap<String, std::result::Result<FileChange, String>>> =
        BTreeMap::new();
    for path in paths.intersection(&changed) {
        let krate = crate_of(path).expect("filtered").to_string();
        let head = fs::read_to_string(root.join(path)).ok();
        let old = git(root, &["show", &format!("{base}:./{path}")])
            .ok()
            .map(|bytes| String::from_utf8_lossy(&bytes).into_owned());
        if head == old {
            continue;
        }
        let norm = |source: &Option<String>, visibility: bool| match source {
            Some(source) => normalize(source, visibility, &options.ignored_features),
            None => Ok(String::new()),
        };
        let result = (|| {
            let (old_norm, head_norm) = (norm(&old, false)?, norm(&head, false)?);
            if old_norm == head_norm {
                return Ok(None);
            }
            let (mut change, diff) = unified(&old_norm, &head_norm);
            change.diff = diff;
            change.visibility_only = norm(&old, true)? == norm(&head, true)?;
            Ok::<_, String>(Some(change))
        })();
        match result {
            Ok(Some(change)) => {
                crates
                    .entry(krate)
                    .or_default()
                    .insert(path.clone(), Ok(change));
            }
            Ok(None) => {}
            Err(err) => {
                crates
                    .entry(krate)
                    .or_default()
                    .insert(path.clone(), Err(err));
            }
        }
    }

    let github = std::env::var_os("GITHUB_ACTIONS").is_some();
    let mut violations = 0usize;
    println!(
        "{:<34} {:>5} {:>6} {:>6}  status",
        "crate", "files", "-lines", "+lines"
    );
    for (krate, files) in &crates {
        let (mut removed, mut added) = (0, 0);
        for change in files.values().flatten() {
            removed += change.removed;
            added += change.added;
        }
        let is_exempt = exempt_crates.contains(krate);
        println!(
            "{krate:<34} {:>5} {removed:>6} {added:>6}  {}",
            files.len(),
            if is_exempt {
                "exempt"
            } else if files.keys().all(|path| exempt_files.contains(path)) {
                "files exempt"
            } else {
                "VIOLATION"
            }
        );
        for (path, change) in files {
            let file_exempt = is_exempt || exempt_files.contains(path);
            match change {
                Err(err) => {
                    println!("  {path}: cannot parse: {err}");
                    if !file_exempt {
                        violations += 1;
                    }
                }
                Ok(change) => {
                    let kind = if change.visibility_only {
                        "visibility change"
                    } else {
                        "production change"
                    };
                    if file_exempt && !options.report {
                        continue;
                    }
                    if !file_exempt {
                        violations += 1;
                        if github {
                            println!(
                                "::error file={path}::{kind} outside cfg(lawful): -{} +{} normalized lines",
                                change.removed, change.added
                            );
                        }
                    }
                    println!("  {path}: {kind} (-{} +{})", change.removed, change.added);
                    if !file_exempt || options.report {
                        for line in change
                            .diff
                            .lines()
                            .take(if options.report { 40 } else { 200 })
                        {
                            println!("    {line}");
                        }
                    }
                }
            }
        }
    }

    let mut stale = 0usize;
    let changed_files: BTreeSet<&String> = crates.values().flat_map(BTreeMap::keys).collect();
    for name in exempt_crates
        .iter()
        .filter(|krate| !crates.contains_key(*krate))
        .chain(
            exempt_files
                .iter()
                .filter(|path| !changed_files.contains(path)),
        )
    {
        stale += 1;
        println!("STALE: {name} matches the baseline; remove its exemption");
    }
    println!(
        "{} crates differ, {violations} violations, {stale} stale exemptions",
        crates.len()
    );
    println!(
        "scanned {} crates ({} production files)",
        scanned.len(),
        scanned.values().sum::<usize>()
    );
    Ok(options.report || (violations == 0 && stale == 0))
}
