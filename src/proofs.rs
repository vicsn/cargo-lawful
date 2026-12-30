//! Building the proofs, the verdict on each trait law and law, and the goals of a package without proofs.

use crate::config::Config;
use crate::error::{LawfulError, Result};
use crate::lean::{lean_name, project};
use crate::patterns::hints;
use crate::term::{Progress, attempt, quietly, run, session, show_failure, status, status_color};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::hash::Hash;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// The budget of each generated theorem: `lawful_auto` splits and steps through whole programs.
pub const HEARTBEATS: &str = "set_option maxHeartbeats 1000000 in";

fn roster_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"lawful roster: (\[.*\])").unwrap())
}

fn contracts_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"lawful contracts: (\[.*\])").unwrap())
}

fn native_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\b(bv_decide|native_decide)\b").unwrap())
}

fn sorry_or_error_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?m)declaration uses .sorry|^error").unwrap())
}

fn sorry_warning_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^warning: .*declaration uses .sorry").unwrap())
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let ft = entry.file_type()?;
        if ft.is_dir() {
            collect_lean_files(&path, out)?;
        } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

fn resolve_proofs_dir(out: &Path, entry: &Value) -> PathBuf {
    let proofs_str = entry["proofs"].as_str().unwrap_or("");
    if Path::new(proofs_str).is_absolute() {
        PathBuf::from(proofs_str)
    } else {
        out.join(proofs_str)
    }
}

fn extract_lean_errors(output: &str) -> String {
    let mut blocks = Vec::new();
    let lines: Vec<&str> = output.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if line.starts_with("error") || sorry_warning_re().is_match(line) {
            let mut block = vec![line];
            i += 1;
            while i < lines.len() {
                let next = lines[i];
                let starts_marker = next.starts_with('✔')
                    || next.starts_with('✖')
                    || next.starts_with('⣿')
                    || next.starts_with("info:")
                    || next.starts_with("warning:")
                    || next.starts_with("error:")
                    || next.starts_with("Build ");
                if starts_marker {
                    break;
                }
                block.push(next);
                i += 1;
            }
            blocks.push(block.join("\n"));
        } else {
            i += 1;
        }
    }
    blocks.join("\n")
}

/// The implementations and trait laws that `#check_lawful` will require, from the extraction.
pub fn roster(lean: &Path, entry: &Value, verb: &str) -> Result<Vec<Value>> {
    let lib = entry["lib"].as_str().unwrap_or("");
    let crate_name = entry["crate"].as_str().unwrap_or("");
    let mut progress = Progress::new(verb);
    let build_res = run(
        lean,
        &[
            "lake".into(),
            "build".into(),
            "LawfulCheck.Roster".into(),
            format!("{lib}.Gen.Funs"),
        ],
        false,
        Some(&mut progress),
        (0.0, 1.0),
        &[],
    );
    progress.clear();
    build_res?;

    let script_name = format!("Roster{lib}.lean");
    let script = lean.join(&script_name);
    fs::write(
        &script,
        format!("import LawfulCheck.Roster\nimport {lib}.Gen.Funs\n#lawful_roster {crate_name}\n"),
    )?;
    let output_res = run(
        lean,
        &["lake".into(), "lean".into(), script_name],
        true,
        None,
        (0.0, 1.0),
        &[],
    );
    let _ = fs::remove_file(&script);
    let output = output_res?;
    let caps = roster_re()
        .captures(&output)
        .ok_or_else(|| LawfulError::failure("no lawful roster in Lean output", output.clone()))?;
    let parsed: Vec<Value> = serde_json::from_str(&caps[1])?;
    Ok(parsed)
}

/// The contracts of the extraction: their Lean names, and whether `contract_spec%` states a step
/// spec of each.
pub fn contracts_of(lean: &Path, entry: &Value) -> Result<Vec<Value>> {
    let lib = entry["lib"].as_str().unwrap_or("");
    let crate_name = entry["crate"].as_str().unwrap_or("");
    let mut progress = Progress::new("Scaffolding");
    let build_res = run(
        lean,
        &[
            "lake".into(),
            "build".into(),
            "LawfulCheck.Contract".into(),
            format!("{lib}.Gen.Funs"),
        ],
        false,
        Some(&mut progress),
        (0.0, 1.0),
        &[],
    );
    progress.clear();
    build_res?;

    let script_name = format!("Contracts{lib}.lean");
    let script = lean.join(&script_name);
    fs::write(
        &script,
        format!(
            "import LawfulCheck.Contract\nimport {lib}.Gen.Funs\n#lawful_contracts {crate_name}\n"
        ),
    )?;
    let output_res = run(
        lean,
        &["lake".into(), "lean".into(), script_name],
        true,
        None,
        (0.0, 1.0),
        &[],
    );
    let _ = fs::remove_file(&script);
    let output = output_res?;
    let caps = contracts_re().captures(&output).ok_or_else(|| {
        LawfulError::failure("no lawful contracts in Lean output", output.clone())
    })?;
    let parsed: Vec<Value> = serde_json::from_str(&caps[1])?;
    Ok(parsed)
}

/// The text of `Contracts.lean` and the line of each theorem `holds`: for each group of
/// contracts, the theorem `holds` of each, whose proof is `body(contract)`, then the step spec
/// of each for which `spec(contract)`. After `prefix`, the text of an existing `Contracts.lean`,
/// if given. Each group is proved with the specs of the groups before it only, as `lawful_auto`
/// proved it.
pub fn contracts_module<F, G>(
    entry: &Value,
    groups: &[Vec<String>],
    body: F,
    spec: G,
    prefix: Option<&str>,
) -> (String, BTreeMap<usize, String>)
where
    F: Fn(&str) -> String,
    G: Fn(&str) -> bool,
{
    let lib = entry["lib"].as_str().unwrap_or("");
    let mut lines: Vec<String> = if let Some(pref) = prefix {
        let mut l: Vec<String> = pref
            .trim_end_matches('\n')
            .split('\n')
            .map(String::from)
            .collect();
        l.push(String::new());
        l
    } else {
        vec![
            "import LawfulCheck.Auto".into(),
            "import LawfulCheck.Contract".into(),
            format!("import {lib}.Gen.Funs"),
            String::new(),
            "-- Written by cargo lawful: prove each contract, replacing skip. A proved contract".into(),
            "-- is a step spec of the function it calls first, for the contracts after it and the trait laws.".into(),
            String::new(),
        ]
    };
    let mut at = BTreeMap::new();
    for group in groups {
        for c in group {
            at.insert(lines.len() + 2, c.clone());
            lines.push(HEARTBEATS.into());
            lines.push(format!("theorem {c}.holds : law% {c} := by"));
            lines.push(format!("  {}", body(c)));
            lines.push(String::new());
        }
        for c in group {
            if spec(c) {
                lines.push(format!(
                    "@[step] theorem {c}.spec : contract_spec% {c} := by"
                ));
                lines.push(format!("  contract_spec_of {c}.holds"));
                lines.push(String::new());
            }
        }
    }
    (lines.join("\n"), at)
}

/// Builds the module `name` with `text` beside the files `keep` of the proofs and the files
/// `extra` (name to text), and returns the Lean output.
pub fn trial_build(
    root: &Path,
    out: &Path,
    cfg: &Config,
    entry: &Value,
    name: &str,
    text: &str,
    keep: &[&str],
    extra: Option<&BTreeMap<String, String>>,
) -> Result<String> {
    let proofs = resolve_proofs_dir(out, entry);
    let trial = out.join("scaffold");
    let _ = fs::remove_dir_all(&trial);
    fs::create_dir_all(&trial)?;
    for k in keep {
        let src = proofs.join(k);
        if src.exists() {
            fs::copy(&src, trial.join(k))?;
        }
    }
    if let Some(extra_map) = extra {
        for (other, content) in extra_map {
            fs::write(trial.join(other), content)?;
        }
    }
    fs::write(trial.join(format!("{name}.lean")), text)?;

    let mut trial_entry = entry.clone();
    if let Some(obj) = trial_entry.as_object_mut() {
        obj.insert(
            "proofs".into(),
            Value::String(trial.to_string_lossy().into_owned()),
        );
    }
    let lean = project(root, out, cfg, &[trial_entry])?;
    let lib = entry["lib"].as_str().unwrap_or("");
    let mut progress = Progress::new("Trying lawful_auto");
    let res = {
        let _q = quietly(true);
        attempt(
            &lean,
            &["lake".into(), "build".into(), format!("{lib}.{name}")],
            Some(&mut progress),
            (0.0, 1.0),
            &[],
        )
    };
    progress.clear();
    let _ = fs::remove_dir_all(&trial);
    let (_, output) = res?;
    Ok(output)
}

/// The goals of the module `name`, whose theorems start at the lines `at`, that a build closed:
/// none if the build failed outside of them.
pub fn closed<T: Clone + Eq + Hash>(
    output: &str,
    name: &str,
    at: &BTreeMap<usize, T>,
) -> HashSet<T> {
    let escaped = regex::escape(name);
    let sorry_re = Regex::new(&format!(
        r"{escaped}\.lean:(\d+):\d+: declaration uses .sorry"
    ))
    .unwrap();
    let err_re = Regex::new(&format!(r"error: [^\n]*?{escaped}\.lean:(\d+):\d+")).unwrap();

    let mut open_lines: HashSet<usize> = sorry_re
        .captures_iter(output)
        .filter_map(|c| c[1].parse::<usize>().ok())
        .collect();
    let errors: Vec<usize> = err_re
        .captures_iter(output)
        .filter_map(|c| c[1].parse::<usize>().ok())
        .collect();
    // An error is on the line of a theorem, of its set_option or of its proof.
    for &n in &errors {
        if n > 0 {
            open_lines.insert(n - 1);
        }
        open_lines.insert(n);
        open_lines.insert(n + 1);
    }
    let all_errors_in_at = errors.iter().all(|&n| {
        (n > 0 && at.contains_key(&(n - 1))) || at.contains_key(&n) || at.contains_key(&(n + 1))
    });
    if !output.contains(name) || !all_errors_in_at {
        return HashSet::new();
    }
    at.iter()
        .filter(|(line, _)| !open_lines.contains(line))
        .map(|(_, v)| v.clone())
        .collect()
}

/// `Contracts.lean`, with the theorem of every contract, or the theorems of the contracts that an
/// existing `Contracts.lean` lacks, after it. `lawful_auto` is tried on each, again and again
/// while it closes more: a closed contract is a step spec for the others. Returns the text the
/// trait laws are tried with, or `None` when there is nothing to add.
pub fn scaffold_contracts(
    root: &Path,
    out: &Path,
    cfg: &Config,
    entry: &Value,
) -> Result<Option<String>> {
    let proofs = resolve_proofs_dir(out, entry);
    let contracts_path = proofs.join("Contracts.lean");
    let existing = if contracts_path.exists() {
        Some(fs::read_to_string(&contracts_path)?)
    } else {
        None
    };

    let empty = out.join("empty");
    fs::create_dir_all(&empty)?;
    let mut empty_entry = entry.clone();
    if let Some(obj) = empty_entry.as_object_mut() {
        obj.insert(
            "proofs".into(),
            Value::String(empty.to_string_lossy().into_owned()),
        );
    }
    let lean = project(root, out, cfg, &[empty_entry])?;
    let mut found = contracts_of(&lean, entry)?;
    if let Some(ref ex) = existing {
        found.retain(|c| {
            let name = c["contract"].as_str().unwrap_or("");
            !ex.contains(&format!("{name}.holds"))
        });
        if found.is_empty() {
            return Ok(None);
        }
    }

    let contracts: Vec<String> = found
        .iter()
        .filter_map(|c| c["contract"].as_str().map(String::from))
        .collect();
    let has_spec: HashSet<String> = found
        .iter()
        .filter(|c| c["spec"].as_bool() == Some(true))
        .filter_map(|c| c["contract"].as_str().map(String::from))
        .collect();

    let mut rounds: Vec<Vec<String>> = Vec::new();
    loop {
        let proved: HashSet<String> = rounds.iter().flatten().cloned().collect();
        let rest: Vec<String> = contracts
            .iter()
            .filter(|c| !proved.contains(*c))
            .cloned()
            .collect();
        let mut groups = rounds.clone();
        groups.push(rest.clone());
        let (text, at) = contracts_module(
            entry,
            &groups,
            |c| {
                if proved.contains(c) {
                    "lawful_auto".into()
                } else {
                    "first | lawful_auto | sorry".into()
                }
            },
            |c| proved.contains(c) && has_spec.contains(c),
            existing.as_deref(),
        );
        let out_text = trial_build(root, out, cfg, entry, "Contracts", &text, &[], None)?;
        let closed_set = closed(&out_text, "Contracts", &at);
        let new_proved: Vec<String> = rest
            .into_iter()
            .filter(|c| closed_set.contains(c))
            .collect();
        if new_proved.is_empty() {
            break;
        }
        rounds.push(new_proved);
    }

    let proved: HashSet<String> = rounds.iter().flatten().cloned().collect();
    let remaining: Vec<String> = contracts
        .iter()
        .filter(|c| !proved.contains(*c))
        .cloned()
        .collect();
    let mut groups = rounds;
    groups.push(remaining);

    let (text, _) = contracts_module(
        entry,
        &groups,
        |c| {
            if proved.contains(c) {
                "lawful_auto".into()
            } else {
                "skip".into()
            }
        },
        |c| has_spec.contains(c),
        existing.as_deref(),
    );
    fs::create_dir_all(&proofs)?;
    fs::write(&contracts_path, text)?;

    // What the trait laws may use while the open contracts are unproved: the specs of the proved ones.
    let (trial, _) = contracts_module(
        entry,
        &groups,
        |c| {
            if proved.contains(c) {
                "lawful_auto".into()
            } else {
                "sorry".into()
            }
        },
        |c| proved.contains(c) && has_spec.contains(c),
        existing.as_deref(),
    );
    status(
        "Scaffolded",
        &format!(
            "{} open contracts in {}, {} closed by lawful_auto",
            contracts.len() - proved.len(),
            contracts_path.display(),
            proved.len()
        ),
    );
    Ok(Some(trial))
}

/// The text of `Holds.lean` with one theorem per goal, whose proof is `body(goal)`, and the line
/// of each theorem. A goal is `(namespace, name, statement)`: a trait law of an implementation,
/// in the namespace of the implementation, or a law, in the namespace of its module.
pub fn holds_module<F>(
    entry: &Value,
    goals: &[(String, String, String)],
    body: F,
) -> (String, BTreeMap<usize, (String, String, String)>)
where
    F: Fn(&(String, String, String)) -> String,
{
    let lib = entry["lib"].as_str().unwrap_or("");
    let mut lines = vec![
        "import LawfulCheck.Auto".into(),
        "import LawfulCheck.Check".into(),
        format!("import {lib}.Gen.Funs"),
    ];
    if entry["contracts"].as_array().is_some_and(|a| !a.is_empty()) {
        lines.push(format!("import {lib}.Contracts"));
    }
    lines.push(String::new());
    lines.push("-- Written by cargo lawful: prove each trait law and law, replacing skip.".into());
    lines.push(String::new());

    let mut at = BTreeMap::new();
    let mut namespaces: Vec<&str> = Vec::new();
    for (ns, _, _) in goals {
        if !namespaces.contains(&ns.as_str()) {
            namespaces.push(ns.as_str());
        }
    }
    for ns in namespaces {
        lines.push(format!("namespace {ns}"));
        lines.push(String::new());
        for goal in goals {
            if goal.0 == ns {
                at.insert(lines.len() + 2, goal.clone());
                lines.push(HEARTBEATS.into());
                lines.push(format!("theorem {}.holds : {} := by", goal.1, goal.2));
                lines.push(format!("  {}", body(goal)));
                lines.push(String::new());
            }
        }
        lines.push(format!("end {ns}"));
        lines.push(String::new());
    }
    (lines.join("\n"), at)
}

/// Goals for every trait law of every implementation and every law, for a package without proofs
/// yet. Each is first tried with `lawful_auto`: the goals it closes are proved, the others are
/// left open.
pub fn scaffold(
    root: &Path,
    out: &Path,
    cfg: &Config,
    entry: &Value,
    contracts: Option<&str>,
) -> Result<()> {
    let proofs = resolve_proofs_dir(out, entry);
    let empty = out.join("empty");
    fs::create_dir_all(&empty)?;
    let mut empty_entry = entry.clone();
    if let Some(obj) = empty_entry.as_object_mut() {
        obj.insert(
            "proofs".into(),
            Value::String(empty.to_string_lossy().into_owned()),
        );
    }
    let lean = project(root, out, cfg, &[empty_entry])?;

    let mut goals: Vec<(String, String, String)> = Vec::new();
    if entry["impls"].as_array().is_some_and(|a| !a.is_empty()) {
        for found in roster(&lean, entry, "Scaffolding")? {
            let inst = found["instance"].as_str().unwrap_or("").to_string();
            for trait_law in found["trait_laws"].as_array().into_iter().flatten() {
                if let Some(tl) = trait_law.as_str() {
                    goals.push((inst.clone(), tl.to_string(), format!("lawful% {inst} {tl}")));
                }
            }
        }
    }
    for m in entry["laws"].as_array().into_iter().flatten() {
        let ns = lean_name(m["module"].as_str().unwrap_or(""));
        for c in m["laws"].as_array().into_iter().flatten() {
            if let Some(law) = c.as_str() {
                let path = format!("{}::{law}", m["module"].as_str().unwrap_or(""));
                let statement = match entry["bindings"][&path].as_str() {
                    Some(model) => format!("bound_law% {law} using {model}"),
                    None => format!("law% {law}"),
                };
                goals.push((ns.clone(), law.to_string(), statement));
            }
        }
    }

    let (text, at) = holds_module(entry, &goals, |_| "first | lawful_auto | sorry".into());
    // A goal is open when its theorem uses sorry or has an error (on its line or its proof's). An
    // error elsewhere leaves every goal open. The proved contracts are step specs.
    let mut extra_map = BTreeMap::new();
    let (keep, extra): (&[&str], Option<&BTreeMap<String, String>>) = if let Some(c) = contracts {
        extra_map.insert("Contracts.lean".into(), c.to_string());
        (&[], Some(&extra_map))
    } else {
        (&["Contracts.lean"], None)
    };
    let out_text = trial_build(root, out, cfg, entry, "Holds", &text, keep, extra)?;
    let proved = closed(&out_text, "Holds", &at);
    let (text, _) = holds_module(entry, &goals, |goal| {
        if proved.contains(goal) {
            "lawful_auto".into()
        } else {
            "skip".into()
        }
    });
    fs::create_dir_all(&proofs)?;
    let holds_path = proofs.join("Holds.lean");
    fs::write(&holds_path, text)?;
    status(
        "Scaffolded",
        &format!(
            "{} open goals in {}, {} closed by lawful_auto",
            goals.len() - proved.len(),
            holds_path.display(),
            proved.len()
        ),
    );
    Ok(())
}

/// Build the proofs of each entry and report every implementation and law, or only `law`.
/// The entries are built one by one, so that the proofs of one that fail leave the verdicts of
/// the others. With `module`, build only that module of the proofs, which checks no law.
pub fn prove(
    root: &Path,
    out: &Path,
    cfg: &Config,
    entries: &[Value],
    law: Option<&str>,
    module: Option<&str>,
) -> Result<()> {
    let lean = project(root, out, cfg, entries)?;
    for entry in entries {
        let proofs = Path::new(entry["proofs"].as_str().unwrap_or(""));
        native_axioms(proofs);
    }
    let mut failures = Vec::new();
    for entry in entries {
        if !prove_entry(&lean, entry, law, module)? {
            failures.push(entry["package"].as_str().unwrap_or("").to_string());
        }
    }
    if !failures.is_empty() {
        let suffix = if entries.len() > 1 {
            format!(": {}", failures.join(", "))
        } else {
            String::new()
        };
        return Err(LawfulError::msg(format!(
            "the Lean build failed or a proof uses sorry{suffix}"
        )));
    }
    Ok(())
}

/// Warn of the tactics whose proofs rest on an axiom of their own: each module builds with
/// them, and the check of a trait law or a law that uses the theorem rejects it only at the end.
pub fn native_axioms(proofs: &Path) {
    if !proofs.is_dir() {
        return;
    }
    let mut lean_files = Vec::new();
    if collect_lean_files(proofs, &mut lean_files).is_err() {
        return;
    }
    lean_files.sort();
    for path in lean_files {
        let Ok(rel) = path.strip_prefix(proofs) else {
            continue;
        };
        if rel
            .components()
            .any(|c| c.as_os_str().to_str() == Some("Gen"))
        {
            continue;
        }
        let Ok(content) = fs::read_to_string(&path) else {
            continue;
        };
        for (idx, line) in content.lines().enumerate() {
            let code_part = line.split("--").next().unwrap_or("");
            if let Some(caps) = native_re().captures(code_part) {
                status_color(
                    "Warning",
                    &format!(
                        "{}:{} uses {}, which adds an axiom: the check rejects a trait law or a law whose proof depends on it. Use decide, or prove the fact by its bits",
                        path.display(),
                        idx + 1,
                        &caps[1]
                    ),
                    "1;33",
                );
            }
        }
    }
}

/// Build the proofs of one entry, or one module of them, and print the verdict on each
/// implementation and law: Proved, Failed when the errors name it, Unchecked otherwise.
/// Returns whether the build succeeded.
pub fn prove_entry(
    lean: &Path,
    entry: &Value,
    law: Option<&str>,
    module: Option<&str>,
) -> Result<bool> {
    let lib = entry["lib"].as_str().unwrap_or("");
    let target = match module {
        Some(m) => format!("{lib}.{m}"),
        None => lib.to_string(),
    };
    let mut progress = Progress::new("Proving");
    let res = {
        let _q = quietly(true);
        attempt(
            lean,
            &["lake".into(), "build".into(), target.clone()],
            Some(&mut progress),
            (0.0, 1.0),
            &[],
        )
    };
    progress.clear();
    let (code, output) = res?;

    let failed = code != 0 || sorry_or_error_re().is_match(&output);
    let errors = extract_lean_errors(&output);

    // One line per implementation, from the roster the root module prints before #check_lawful.
    // When a proof module fails to build, the root module does not run: take the roster from the
    // extraction, and blame the implementations named in the files with errors.
    let mut found_all: Vec<Value> = Vec::new();
    for caps in roster_re().captures_iter(&output) {
        if let Ok(arr) = serde_json::from_str::<Vec<Value>>(&caps[1]) {
            found_all.extend(arr);
        }
    }
    let mut blame = errors.clone();
    if failed && found_all.is_empty() {
        if entry["impls"].as_array().is_some_and(|a| !a.is_empty())
            && let Ok(items) = roster(lean, entry, "Proving")
        {
            found_all.extend(items);
        }
        static ERR_FILE_RE: OnceLock<Regex> = OnceLock::new();
        let err_file_re =
            ERR_FILE_RE.get_or_init(|| Regex::new(r"(?m)^error: ([^:\n]+\.lean):\d+").unwrap());
        let err_files: HashSet<String> = err_file_re
            .captures_iter(&output)
            .map(|c| c[1].to_string())
            .collect();
        for rel_path in err_files {
            let full = lean.join(&rel_path);
            if full.is_file()
                && let Ok(text) = fs::read_to_string(&full)
            {
                blame.push('\n');
                blame.push_str(&text);
            }
        }
    }

    if module.is_some() && !failed {
        status(
            "Built",
            &format!("{target}: its proofs build, which checks no law; run prove without --module"),
        );
        return Ok(true);
    }

    let mut listed: HashSet<String> = HashSet::new();
    for found in &found_all {
        let inst = found["instance"].as_str().unwrap_or("");
        let has_laws = found["trait_laws"]
            .as_array()
            .is_some_and(|a| !a.is_empty());
        if !has_laws || !listed.insert(inst.to_string()) {
            continue;
        }
        let tr = found["trait"]
            .as_str()
            .unwrap_or("")
            .rsplit('.')
            .next()
            .unwrap_or("");
        let for_type = match inst.split_once(".Insts.") {
            Some((prefix, _)) => prefix.replace('.', "::"),
            None => inst.to_string(),
        };
        let line = format!("{tr} for {for_type}");
        if !failed {
            status("Proved", &line);
        } else if blame.contains(inst) {
            status_color("Failed", &line, "1;31");
        } else {
            status_color("Unchecked", &line, "1;33");
        }
    }

    // One line per law. #check_laws names the law it rejects; a proof that does not build
    // names it in its theorem.
    for found in entry["laws"].as_array().into_iter().flatten() {
        let mod_path = found["module"].as_str().unwrap_or("");
        let lean_mod = lean_name(mod_path);
        for c in found["laws"].as_array().into_iter().flatten() {
            let Some(c_str) = c.as_str() else {
                continue;
            };
            let full_law = format!("{mod_path}::{c_str}");
            listed.insert(full_law.clone());
            let line = match entry["bindings"][&full_law].as_str() {
                Some(model) => format!("law {full_law} with {model}"),
                None => format!("law {full_law}"),
            };
            if let Some(filter) = law
                && filter != c_str
                && filter != full_law
            {
                continue;
            }
            if !failed {
                status("Proved", &line);
            } else if blame.contains(&format!("{lean_mod}.{c_str}"))
                || blame.contains(&format!(" {c_str}.holds"))
            {
                status_color("Failed", &line, "1;31");
            } else {
                status_color("Unchecked", &line, "1;33");
            }
        }
    }

    if failed {
        if listed.is_empty() {
            let entry_pkg = entry["package"].as_str().unwrap_or("");
            status_color(
                "Failed",
                &format!("the proofs of {entry_pkg} do not build"),
                "1;31",
            );
        }
        let verbose = session().lock().unwrap().verbose;
        if !verbose {
            if !errors.is_empty() {
                show_failure(&errors);
            } else {
                show_failure(&output);
            }
        }
        hints(&output);
    }

    Ok(!failed)
}
