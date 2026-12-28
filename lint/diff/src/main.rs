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
//!
//! Run in the root of the workspace:
//!
//!   lawful-diff --base REV [--ignore-feature NAME]... [--exempt-crate DIR]... [--exempt-file PATH]...
//!   --report       print the changes of every crate, and exit 0
//!
//! --base takes a commit or a tree. With --functions instead, it lists the production functions of
//! the given files, one per line as tab-separated fields: the file, the first and last line, `async`
//! or `sync`, `fn`, `method` or `trait`, the inline modules around it, its name, and a digest
//! of its tokens without doc comments:
//!
//!   lawful-diff --functions [--ignore-feature NAME]... PATH...

mod functions;
mod normalize;

use normalize::{IGNORED_FEATURES, normalize};
use similar::{ChangeTag, TextDiff};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    process::{Command, exit},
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

fn git(args: &[&str]) -> Result<Vec<u8>, String> {
    let output = Command::new("git")
        .args(args)
        .output()
        .map_err(|err| format!("git {args:?}: {err}"))?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(format!(
            "git {args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

/// The crate directory of a production source file, or `None` if the path is not one.
fn crate_of(path: &str) -> Option<&str> {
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
struct Args {
    report: bool,
    functions: bool,
    paths: Vec<String>,
    base: String,
    ignored_features: Vec<String>,
    exempt_crates: BTreeSet<String>,
    exempt_files: BTreeSet<String>,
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

fn parse(mut raw: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut args = Args::default();
    while let Some(arg) = raw.next() {
        if arg == "--report" {
            args.report = true;
            continue;
        }
        if arg == "--functions" {
            args.functions = true;
            continue;
        }
        if args.functions && !arg.starts_with("--") {
            args.paths.push(arg);
            continue;
        }
        let value = raw.next().ok_or_else(|| format!("{arg} needs a value"))?;
        match arg.as_str() {
            "--base" => args.base = value,
            "--ignore-feature" => args.ignored_features.push(value),
            "--exempt-crate" => {
                args.exempt_crates.insert(value);
            }
            "--exempt-file" => {
                args.exempt_files.insert(value);
            }
            _ => return Err(format!("unknown argument {arg}")),
        }
    }
    if args.functions {
        return Ok(args);
    }
    if args.base.is_empty() {
        return Err("--base is required".into());
    }
    Ok(args)
}

fn main() {
    match parse(std::env::args().skip(1)).and_then(run) {
        Ok(ok) => exit(if ok { 0 } else { 1 }),
        Err(err) => {
            eprintln!("error: {err}");
            exit(2);
        }
    }
}

/// Prints the production functions of the files, and the files that do not parse.
fn list_functions(args: &Args) -> bool {
    let mut ok = true;
    for path in &args.paths {
        if crate_of(path).is_none() {
            continue;
        }
        let listed = fs::read_to_string(path)
            .map_err(|err| err.to_string())
            .and_then(|source| functions::functions(&source));
        match listed {
            Ok(found) => {
                for function in found {
                    println!(
                        "{path}\t{}\t{}\t{}\t{}\t{}\t{}\t{:016x}",
                        function.lines.0,
                        function.lines.1,
                        if function.is_async { "async" } else { "sync" },
                        function.kind,
                        function.modules.join("::"),
                        function.name,
                        function.digest
                    );
                }
            }
            Err(err) => {
                ok = false;
                eprintln!("{path}: cannot parse: {err}");
            }
        }
    }
    ok
}

fn run(args: Args) -> Result<bool, String> {
    IGNORED_FEATURES.get_or_init(|| args.ignored_features.clone());
    if args.functions {
        return Ok(list_functions(&args));
    }
    let (base, exempt_crates, exempt_files) = (&args.base, &args.exempt_crates, &args.exempt_files);
    // A tree serves as well as a commit: cargo lawful lint diff --pr compares with the tree of the
    // baseline after the changes of a pull request.
    let commit = format!("{base}^{{tree}}");
    git(&["rev-parse", "--verify", "--quiet", &commit]).map_err(|_| {
        format!("baseline {base} is not in this clone; fetch its history (git fetch --unshallow)")
    })?;

    // Every production file that exists at the baseline or at the working tree.
    let mut paths: BTreeSet<String> = BTreeSet::new();
    for listing in [
        git(&["ls-tree", "-r", "--name-only", base])?,
        git(&["ls-files", "--cached", "--others", "--exclude-standard"])?,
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
        git(&[
            "diff",
            "--name-only",
            "--no-renames",
            "--no-ext-diff",
            "--relative",
            base,
        ])?,
        git(&["ls-files", "--others", "--exclude-standard"])?,
    ] {
        changed.extend(
            String::from_utf8_lossy(&listing)
                .lines()
                .map(str::to_string),
        );
    }

    let mut crates: BTreeMap<String, BTreeMap<String, Result<FileChange, String>>> =
        BTreeMap::new();
    for path in paths.intersection(&changed) {
        let krate = crate_of(path).expect("filtered").to_string();
        let head = fs::read_to_string(path).ok();
        let old = git(&["show", &format!("{base}:./{path}")])
            .ok()
            .map(|bytes| String::from_utf8_lossy(&bytes).into_owned());
        if head == old {
            continue;
        }
        let norm = |source: &Option<String>, visibility: bool| match source {
            Some(source) => normalize(source, visibility),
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
                    if file_exempt && !args.report {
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
                    if !file_exempt || args.report {
                        for line in change.diff.lines().take(if args.report { 40 } else { 200 }) {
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
    Ok(args.report || (violations == 0 && stale == 0))
}
