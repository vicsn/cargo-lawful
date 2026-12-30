//! Charon and Aeneas on a package: the options and the generated Lean.

use crate::config::{AENEAS, Config, IGNORED, SILENCE, capped_rustflags, features, silence};
use crate::error::{LawfulError, Result};
use crate::models::build_models;
use crate::patterns::{simple_pattern, warn_unmatched};
use crate::store::{files, fingerprint};
use crate::term::{Progress, attempt, run, status};
use crate::tools::tools_paths;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

fn copy_dir_preserving_times(src: &Path, dst: &Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        let ft = entry.file_type()?;
        if ft.is_dir() {
            copy_dir_preserving_times(&from, &to)?;
        } else if ft.is_file() {
            let meta = fs::metadata(&from)?;
            fs::copy(&from, &to)?;
            if let (Ok(atime), Ok(mtime)) = (meta.accessed(), meta.modified()) {
                let times = fs::FileTimes::new().set_accessed(atime).set_modified(mtime);
                let _ = fs::File::open(&to).and_then(|f| f.set_times(times));
            }
        }
    }
    Ok(())
}

/// The workspace to run Charon in: `root`, or, when `cfg` (the package's, `package_cfg`) silences
/// tracing, a view of `root` whose `[patch]` replaces `tracing` by a copy of its locked version
/// without events. The view links to the files of `root`, and its `Cargo.lock` differs only by
/// the source of `tracing`, so `--locked` still checks the versions.
pub fn extraction_root(root: &Path, out: &Path, cfg: &Config) -> Result<PathBuf> {
    if !cfg.silence {
        return Ok(root.to_path_buf());
    }
    let meta_args: Vec<String> = ["cargo", "metadata", "--locked", "--format-version", "1"]
        .into_iter()
        .map(String::from)
        .collect();
    let meta_out = run(root, &meta_args, true, None, (0.0, 1.0), &[])?;
    let metadata: Value = serde_json::from_str(&meta_out)?;
    let found: Vec<&Value> = metadata["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|p| {
            p["name"].as_str() == Some("tracing")
                && p["source"].as_str().unwrap_or("").starts_with("registry+")
        })
        .collect();
    if found.len() != 1 {
        return Err(LawfulError::msg(format!(
            "{SILENCE} needs exactly one version of tracing from a registry in Cargo.lock, which has {}",
            found.len()
        )));
    }
    let manifest_path = found[0]["manifest_path"]
        .as_str()
        .ok_or_else(|| LawfulError::msg("tracing package metadata missing manifest_path"))?;
    let source = Path::new(manifest_path)
        .parent()
        .ok_or_else(|| LawfulError::msg("tracing manifest_path has no parent"))?;
    let copy = out.join("tracing");
    if copy.exists() {
        fs::remove_dir_all(&copy)?;
    }
    // The copy keeps the times of the files, on which Cargo decides what to compile again.
    copy_dir_preserving_times(source, &copy)?;
    let macros = source.join("src/macros.rs");
    let macros_meta = fs::metadata(&macros)?;
    let text = silence(&fs::read_to_string(&macros)?)?;
    let copy_macros = copy.join("src/macros.rs");
    let _ = fs::remove_file(&copy_macros);
    fs::write(&copy_macros, text)?;
    if let (Ok(atime), Ok(mtime)) = (macros_meta.accessed(), macros_meta.modified()) {
        let times = fs::FileTimes::new().set_accessed(atime).set_modified(mtime);
        fs::File::open(&copy_macros)?.set_times(times)?;
    }

    let lock_re =
        Regex::new(r#"(?m)(^name = "tracing"\nversion = ".*"\n)source = .*\n(?:checksum = .*\n)?"#)
            .unwrap();
    let lock_text = fs::read_to_string(root.join("Cargo.lock"))?;
    if lock_re.find_iter(&lock_text).count() != 1 {
        return Err(LawfulError::msg(
            "Cargo.lock has an unexpected entry for tracing",
        ));
    }
    let lock = lock_re.replace_all(&lock_text, "$1").into_owned();

    let manifest_text = fs::read_to_string(root.join("Cargo.toml"))?;
    let copy_json = serde_json::to_string(&copy.to_string_lossy().as_ref())?;
    let patch = format!("tracing = {{ path = {copy_json} }}\n");
    let header = "[patch.crates-io]\n";
    let manifest = if manifest_text.contains(&format!("\n{header}")) {
        manifest_text.replacen(header, &format!("{header}{patch}"), 1)
    } else {
        format!("{manifest_text}\n{header}{patch}")
    };

    let view = out.join("workspace");
    if view.exists() {
        fs::remove_dir_all(&view)?;
    }
    fs::create_dir_all(&view)?;
    // Cargo also reads the .cargo/config.toml of the directories above, so root's when out is in root.
    let mut skipped: HashSet<&str> = IGNORED.iter().copied().collect();
    skipped.insert("Cargo.toml");
    skipped.insert("Cargo.lock");
    if out.starts_with(root) {
        skipped.insert(".cargo");
    }
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        if let Some(s) = name.to_str()
            && skipped.contains(s)
        {
            continue;
        }
        if out.starts_with(&path) {
            continue;
        }
        std::os::unix::fs::symlink(&path, view.join(&name))?;
    }
    fs::write(view.join("Cargo.toml"), manifest)?;
    fs::write(view.join("Cargo.lock"), lock)?;
    Ok(view)
}

/// The trait laws of the assumed traits of the laws, as pairs of a trait and a method.
pub fn assumed_laws(entry: &Value) -> Vec<(String, String)> {
    let mut pairs = BTreeSet::new();
    for module in entry["laws"].as_array().into_iter().flatten() {
        if let Some(assumes) = module["assumes"].as_object() {
            for (trait_name, found) in assumes {
                for trait_law in found.as_array().into_iter().flatten() {
                    if let Some(law) = trait_law.as_str() {
                        pairs.insert((trait_name.clone(), law.to_string()));
                    }
                }
            }
        }
    }
    pairs.into_iter().collect()
}

/// The modules of the lawful and assumed traits defined in other crates, whose provided methods
/// are the trait laws: Charon translates the bodies of foreign items only when included.
pub fn law_includes(entry: &Value) -> Vec<String> {
    let local = format!("{}::", entry["crate"].as_str().unwrap_or(""));
    let mut traits: Vec<String> = entry["impls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|i| i["trait"].as_str().map(String::from))
        .collect();
    for (trait_name, _) in assumed_laws(entry) {
        traits.push(trait_name);
    }
    let mut includes = BTreeSet::new();
    for trait_name in traits {
        if let Some((prefix, _)) = trait_name.rsplit_once("::")
            && !trait_name.starts_with(&local)
        {
            includes.insert(format!("--include={prefix}::*"));
        }
    }
    includes.into_iter().collect()
}

/// An abstracted function is opaque: `-abstract-externals PATTERN` implies `--opaque` of
/// `PATTERN`, with `_` for each implementation block, as Charon does not parse every pattern of
/// Aeneas.
pub fn implied_opaque(cfg: &Config) -> Vec<String> {
    let names = &cfg.aeneas;
    let mut out = Vec::new();
    for i in 0..names.len().saturating_sub(1) {
        if names[i] == "-abstract-externals" {
            out.push(format!("--opaque={}", simple_pattern(&names[i + 1])));
        }
    }
    out
}

/// The options of Charon on a package, after `--dest-file`: start from its lawful
/// implementations, contracts, modules of laws and what the laws assume, with the options of
/// `lawful.toml` (`cfg` is the package's, `package_cfg`) and the derived ones.
pub fn charon_options(
    cfg: &Config,
    package: &Value,
    entry: &Value,
    models: &[String],
    derived: &[String],
) -> Vec<String> {
    let impl_starts: BTreeSet<String> = entry["impls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|i| i["trait"].as_str())
        .map(|t| format!("--start-from={{impl {t} for _}}"))
        .collect();
    let mut options: Vec<String> = impl_starts.into_iter().collect();
    for c in entry["contracts"].as_array().into_iter().flatten() {
        if let Some(s) = c.as_str() {
            options.push(format!("--start-from={s}"));
        }
    }
    for m in entry["laws"].as_array().into_iter().flatten() {
        if let Some(s) = m["module"].as_str() {
            options.push(format!("--start-from={s}"));
        }
    }
    // No law calls what it assumes, but the statement of its theorem names it.
    for (trait_name, trait_law) in assumed_laws(entry) {
        options.push(format!("--start-from={trait_name}::{trait_law}"));
    }
    options.extend(law_includes(entry));
    options.extend(implied_opaque(cfg));
    options.extend(models.iter().cloned());
    options.extend(cfg.charon.iter().cloned());
    options.extend(derived.iter().cloned());
    options.extend([
        "--".to_string(),
        "--locked".to_string(),
        "--lib".to_string(),
        "-p".to_string(),
        package["name"].as_str().unwrap_or("").to_string(),
    ]);
    options.extend(features(cfg, package));
    options
}

/// Charon and Aeneas on the production crate, starting from its lawful implementations, with
/// the options of `lawful.toml` and the derived ones.
pub fn extract(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: &Value,
    entry: &Value,
    derived: &[String],
) -> Result<String> {
    let (charon, aeneas) = tools_paths(cfg)?;
    let lib = entry["lib"].as_str().unwrap_or("");
    let pkg_name = package["name"].as_str().unwrap_or("");
    let crate_name = package["crate"].as_str().unwrap_or("");
    let entry_pkg = entry["package"].as_str().unwrap_or("");
    let models = build_models(root, out, cfg, Some(pkg_name))?;
    let mut progress = Progress::new("Extracting");
    let stage_dir = tempfile::tempdir_in(out)?;
    let stage = stage_dir.path();
    let kept = out.join(format!("{crate_name}.llbc"));
    let _ = fs::remove_file(&kept);
    let _ = fs::remove_file(out.join("aeneas.log"));

    let llbc = stage.join(format!("{crate_name}.llbc"));
    let ext_root = extraction_root(root, out, cfg)?;
    let mut charon_args = vec![
        charon.to_string_lossy().into_owned(),
        "cargo".into(),
        "--preset=aeneas".into(),
        "--dest-file".into(),
        llbc.to_string_lossy().into_owned(),
    ];
    charon_args.extend(charon_options(cfg, package, entry, &models, derived));
    let target_dir = out.join("cache/charon").to_string_lossy().into_owned();
    let rustflags = capped_rustflags();
    let (code, output) = attempt(
        &ext_root,
        &charon_args,
        Some(&mut progress),
        (0.0, 0.7),
        &[("CARGO_TARGET_DIR", &target_dir), ("RUSTFLAGS", &rustflags)],
    )?;
    fs::write(out.join("charon.log"), &output)?;
    // The translation, for running Aeneas by hand on it and for init to diagnose.
    if llbc.exists() {
        fs::copy(&llbc, &kept)?;
        let entry_llbc = out.join("llbc").join(format!("{entry_pkg}.llbc"));
        if let Some(parent) = entry_llbc.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::copy(&llbc, &entry_llbc)?;
    }
    if code != 0 {
        progress.clear();
        return Err(LawfulError::failure(
            format!("Charon failed on {pkg_name} (exit {code})"),
            output,
        ));
    }
    progress.clear();
    warn_unmatched(cfg, &kept);

    // Aeneas still writes the files when it fails to translate a body, which it replaces
    // with sorry: install them and report the failure, so that it stays visible.
    let mut aeneas_args = vec![aeneas.to_string_lossy().into_owned()];
    aeneas_args.extend(AENEAS.iter().map(|s| (*s).to_string()));
    aeneas_args.extend(cfg.aeneas.iter().cloned());
    aeneas_args.extend([
        "-dest".into(),
        stage.to_string_lossy().into_owned(),
        "-subdir".into(),
        format!("{lib}/Gen"),
        llbc.to_string_lossy().into_owned(),
    ]);
    let (code, output) = attempt(root, &aeneas_args, Some(&mut progress), (0.7, 1.0), &[])?;
    fs::write(out.join("aeneas.log"), &output)?;
    let generated = stage.join(lib).join("Gen");
    if code != 0 && !generated.join("Types.lean").exists() {
        progress.clear();
        return Err(LawfulError::failure(
            format!("Aeneas failed on {pkg_name} (exit {code}) and wrote no extraction"),
            output,
        ));
    }
    let target = out.join("gen").join(entry_pkg);
    if target.exists() {
        fs::remove_dir_all(&target)?;
    }
    fs::create_dir_all(&target)?;
    for name in ["Types", "Funs"] {
        fs::copy(
            generated.join(format!("{name}.lean")),
            target.join(format!("{name}.lean")),
        )?;
    }
    // Aeneas declares the items it neither extracts nor models as axioms in templates. They
    // become opaque constants, which Lean does not count as axioms: proofs hold for every
    // definition of them, so these files trust nothing.
    let template_re = Regex::new(r"(?m)^-- This is a template file: .*$").unwrap();
    let axiom_re = Regex::new(r"(?m)^axiom( |$)").unwrap();
    for name in ["TypesExternal", "FunsExternal"] {
        let template = generated.join(format!("{name}_Template.lean"));
        if template.exists() {
            let text = fs::read_to_string(&template)?;
            let text = template_re.replace_all(
                &text,
                "-- Written by cargo lawful from the template of Aeneas: each axiom is an opaque constant.",
            );
            let text = axiom_re.replace_all(&text, "noncomputable opaque$1");
            fs::write(target.join(format!("{name}.lean")), text.as_ref())?;
        }
    }
    drop(stage_dir);
    progress.clear();
    if code != 0 {
        return Err(LawfulError::failure(
            format!(
                "Aeneas failed on {pkg_name} (exit {code}); see {}",
                target.display()
            ),
            output,
        ));
    }
    status("Extracted", entry_pkg);
    fingerprint(&target, &files(&target)?, &BTreeMap::new())
}
