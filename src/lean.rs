//! The Lake project that checks the proofs against the extraction.

use crate::config::{CONFIG, Config, checker_dir};
use crate::error::{LawfulError, Result};
use crate::store::copytree;
use crate::term::{Progress, run};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn copy_dir_all(src: &Path, dst: &Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_dir_all(&from, &to)?;
        } else {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if !dir.exists() {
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

pub(crate) fn lean_models_path(root: &Path) -> Result<Option<String>> {
    let path = root.join(CONFIG);
    if !path.is_file() {
        return Ok(None);
    }
    let raw: toml::Table = toml::from_str(&fs::read_to_string(&path)?)?;
    Ok(raw
        .get("lean-models")
        .and_then(|v| v.as_str())
        .map(String::from))
}

/// Where Lake keeps the checker's dependencies (Aeneas, Mathlib), shared by every workspace
/// and keyed by the checker's manifest, so that each is fetched and built once.
pub fn packages_dir() -> Result<PathBuf> {
    let cache = std::env::var("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            std::env::var("HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|_| PathBuf::from("."))
                .join(".cache")
        });
    let manifest_bytes = fs::read(checker_dir().join("lake-manifest.json"))?;
    let key = &hex_encode(&Sha256::digest(&manifest_bytes))[..16];
    Ok(cache
        .join("cargo-lawful")
        .join("lake")
        .join(key)
        .join("packages"))
}

/// Assemble the Lake project: the bundled checker, the models, each package's proofs and
/// fresh extraction, and a root module per package that runs `#check_lawful`, `#check_contracts`
/// and `#check_laws` on what the package has.
pub fn project(root: &Path, out: &Path, _cfg: &Config, entries: &[Value]) -> Result<PathBuf> {
    let lean = out.join("lean");
    fs::create_dir_all(&lean)?;
    let checker = checker_dir();
    fs::copy(checker.join("lean-toolchain"), lean.join("lean-toolchain"))?;
    copytree(&checker, &lean.join("checker"))?;

    let mut requires: Vec<(String, String)> = vec![("lawful_check".into(), "checker".into())];
    if let Some(lean_models) = lean_models_path(root)? {
        let models = root.join(lean_models);
        copytree(&models, &lean.join("models"))?;
        let lake_tbl: toml::Table =
            toml::from_str(&fs::read_to_string(models.join("lakefile.toml"))?)?;
        let name = lake_tbl
            .get("name")
            .and_then(|v| v.as_str())
            .ok_or_else(|| LawfulError::msg("lean-models lakefile.toml missing name"))?
            .to_string();
        requires.push((name, "models".into()));
    }

    let mut libs = Vec::new();
    for entry in entries {
        let lib = entry["lib"].as_str().unwrap_or("");
        libs.push(lib.to_string());
        let modules = lean.join(lib);
        let proofs_str = entry["proofs"].as_str().unwrap_or("");
        let proofs = if Path::new(proofs_str).is_absolute() {
            PathBuf::from(proofs_str)
        } else {
            out.join(proofs_str)
        };
        copytree(&proofs, &modules)?;
        let gen_dst = modules.join("Gen");
        if gen_dst.exists() {
            fs::remove_dir_all(&gen_dst)?;
        }
        let entry_pkg = entry["package"].as_str().unwrap_or("");
        copy_dir_all(&out.join("gen").join(entry_pkg), &gen_dst)?;

        let mut lean_files = Vec::new();
        collect_lean_files(&modules, &mut lean_files)?;
        let mut imports = BTreeSet::new();
        for p in lean_files {
            if let Ok(rel) = p.strip_prefix(&modules) {
                let no_ext = rel.with_extension("");
                let mut parts = vec![lib.to_string()];
                for comp in no_ext.components() {
                    if let Some(s) = comp.as_os_str().to_str() {
                        parts.push(s.to_string());
                    }
                }
                imports.insert(parts.join("."));
            }
        }

        let mut content = String::from(
            "-- Written by cargo lawful.\nimport LawfulCheck.Check\nimport LawfulCheck.Contract\nimport LawfulCheck.Roster\n",
        );
        for m in &imports {
            content.push_str(&format!("import {m}\n"));
        }
        content.push('\n');
        let crate_name = entry["crate"].as_str().unwrap_or("");
        if entry["impls"].as_array().is_some_and(|a| !a.is_empty()) {
            content.push_str(&format!(
                "#lawful_roster {crate_name}\n#check_lawful {crate_name}\n"
            ));
        }
        if entry["contracts"].as_array().is_some_and(|a| !a.is_empty()) {
            content.push_str(&format!("#check_contracts {crate_name}\n"));
        }
        for m in entry["laws"].as_array().into_iter().flatten() {
            if let Some(mod_path) = m["module"].as_str() {
                let mut bindings = Vec::new();
                for (path, model) in entry["bindings"].as_object().into_iter().flatten() {
                    if let Some((module, law)) = path.rsplit_once("::")
                        && module == mod_path
                    {
                        bindings.push(format!("{law} => {}", model.as_str().unwrap()));
                    }
                }
                content.push_str(&format!("#check_laws {}", lean_name(mod_path)));
                if !bindings.is_empty() {
                    content.push_str(&format!(" with [{}]", bindings.join(", ")));
                }
                content.push('\n');
            }
        }
        fs::write(lean.join(format!("{lib}.lean")), content)?;
    }

    let pkg_dir = packages_dir()?;
    let pkg_dir_line = format!(
        "packagesDir = {}",
        serde_json::to_string(&pkg_dir.to_string_lossy().as_ref())?
    );
    let mut lakefile = vec![
        r#"name = "lawful""#.to_string(),
        format!("defaultTargets = {}", serde_json::to_string(&libs)?),
        pkg_dir_line.clone(),
        String::new(),
    ];
    for (name, path) in &requires {
        lakefile.push("[[require]]".into());
        lakefile.push(format!("name = \"{name}\""));
        lakefile.push(format!("path = \"{path}\""));
        lakefile.push(String::new());
    }
    for lib in &libs {
        lakefile.push("[[lean_lib]]".into());
        lakefile.push(format!("name = \"{lib}\""));
        lakefile.push(String::new());
    }
    fs::write(lean.join("lakefile.toml"), lakefile.join("\n"))?;

    let mut req_lines = vec![pkg_dir_line];
    for (n, p) in &requires {
        req_lines.push(format!("{n}={p}"));
    }
    resolve_dependencies(&lean, &req_lines.join("\n"))?;
    Ok(lean)
}

/// Have Lake resolve the pinned dependencies from the checker's manifest, when the project has
/// no manifest of them or the pins or the requirements changed since. Lake then writes the
/// packages that every workspace shares, their Git configuration and the first build of the
/// library of Aeneas: one process at a time does so, under a lock. A project whose manifest is
/// current only reads them, and builds beside the others.
pub fn resolve_dependencies(lean: &Path, requires: &str) -> Result<()> {
    let manifest = lean.join("lake-manifest.json");
    let stamp = lean.join(".resolved");
    let pkg_dir = packages_dir()?;
    let shared = pkg_dir
        .parent()
        .ok_or_else(|| LawfulError::msg("packages_dir has no parent"))?;
    let mut hasher = Sha256::new();
    hasher.update(fs::read(checker_dir().join("lake-manifest.json"))?);
    hasher.update(requires.as_bytes());
    let key = hex_encode(&hasher.finalize());

    if manifest.exists()
        && stamp.exists()
        && fs::read_to_string(&stamp).ok().as_deref() == Some(key.as_str())
        && shared.join("built").exists()
    {
        return Ok(());
    }

    let _ = fs::remove_file(&stamp);
    let _ = fs::remove_file(&manifest);
    fs::create_dir_all(shared)?;

    let mut progress = Progress::new("Resolving");
    let res = (|| -> Result<()> {
        let lock_file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(shared.join("lock"))?;
        // SAFETY: lock_file is a valid open file descriptor; LOCK_EX acquires an exclusive lock.
        if unsafe { libc::flock(lock_file.as_raw_fd(), libc::LOCK_EX) } != 0 {
            return Err(std::io::Error::last_os_error().into());
        }
        run(
            lean,
            &["lake".into(), "update".into()],
            false,
            Some(&mut progress),
            (0.0, 0.2),
            &[],
        )?;
        if !shared.join("built").exists() {
            run(
                lean,
                &["lake".into(), "build".into(), "LawfulCheck".into()],
                false,
                Some(&mut progress),
                (0.2, 1.0),
                &[],
            )?;
            let _ = fs::OpenOptions::new()
                .create(true)
                .write(true)
                .open(shared.join("built"))?;
        }
        drop(lock_file);
        Ok(())
    })();
    progress.clear();
    res?;
    fs::write(&stamp, &key)?;
    Ok(())
}

/// The Lean name Aeneas gives the Rust path.
pub fn lean_name(path: &str) -> String {
    path.replace("::", ".")
}

/// The Lake project of the extraction of entries alone, without proofs: what the reports over
/// an extraction read.
pub fn extraction_project(
    root: &Path,
    out: &Path,
    cfg: &Config,
    entries: &[Value],
) -> Result<PathBuf> {
    let empty = out.join("empty");
    fs::create_dir_all(&empty)?;
    let empty_str = empty.to_string_lossy().into_owned();
    let modified: Vec<Value> = entries
        .iter()
        .map(|e| {
            let mut copy = e.clone();
            if let Some(obj) = copy.as_object_mut() {
                obj.insert("proofs".into(), Value::String(empty_str.clone()));
            }
            copy
        })
        .collect();
    project(root, out, cfg, &modified)
}

/// Run a command of the checker's module `LawfulCheck.<module>` on the extraction of the library
/// `lib`, and return what it prints.
pub fn lean_report(lean: &Path, lib: &str, module: &str, command: &str) -> Result<String> {
    let driver_name = format!("{module}.lean");
    let driver = lean.join(&driver_name);
    fs::write(
        &driver,
        format!("import {lib}.Gen.Funs\nimport LawfulCheck.{module}\n{command}\n"),
    )?;
    run(
        lean,
        &["lake".into(), "lean".into(), driver_name],
        true,
        None,
        (0.0, 1.0),
        &[],
    )
}

/// The file of the Rust item `rust` as the reports name it. The path of a file of a model is
/// relative to the model crate: keep it apart from the workspace, which may also have a file of
/// that name, as `/models/<crate>/<path>`.
pub fn model_file(models: &HashSet<String>, rust: &str, file: &str) -> String {
    let cr = rust.split("::").next().unwrap_or("");
    if models.contains(cr) && !Path::new(file).is_absolute() {
        format!("/models/{cr}/{file}")
    } else {
        file.to_string()
    }
}
