//! The models of dependencies in safe Rust that Charon swaps in.

use crate::config::{CONFIG, Config, FEATURES, ModelSource, satisfies};
use crate::error::{LawfulError, Result};
use crate::store::{files, fingerprint};
use crate::term::{Progress, run, status};
use crate::tools::tools_paths;
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Use the models of `directories` (`--models`, repeatable) instead of the model directories of
/// `lawful.toml`.
pub fn with_models(mut cfg: Config, directories: &[PathBuf]) -> Result<Config> {
    if directories.is_empty() {
        return Ok(cfg);
    }
    let mut sources = Vec::with_capacity(directories.len());
    for directory in directories {
        if !directory.is_dir() {
            return Err(LawfulError::msg(format!(
                "--models: {} is not a directory",
                directory.display()
            )));
        }
        let resolved = fs::canonicalize(directory)?;
        sources.push(ModelSource {
            path: Some(resolved.to_string_lossy().into_owned()),
            git: None,
            rev: None,
            crates: Vec::new(),
        });
    }
    cfg.models = Some(sources);
    Ok(cfg)
}

/// A model directory as a message names it: its path, or its repository and commit.
pub fn describe_models(source: &ModelSource) -> String {
    if let Some(path) = &source.path {
        path.clone()
    } else {
        format!(
            "{} at {}",
            source.git.as_deref().unwrap_or(""),
            source.rev.as_deref().unwrap_or("")
        )
    }
}

/// The crates that the model directories model, once resolved.
pub fn model_crates(cfg: &Config) -> Vec<String> {
    cfg.models
        .iter()
        .flatten()
        .flat_map(|source| source.crates.iter().cloned())
        .collect()
}

/// The versions that `Cargo.lock` locks of each package, by name.
pub fn locked_versions(root: &Path) -> Result<BTreeMap<String, Vec<String>>> {
    let text = fs::read_to_string(root.join("Cargo.lock"))?;
    let lock: toml::Table = toml::from_str(&text)?;
    let mut locked: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if let Some(pkgs) = lock.get("package").and_then(|v| v.as_array()) {
        for pkg in pkgs {
            if let Some(tbl) = pkg.as_table()
                && let (Some(name), Some(version)) = (
                    tbl.get("name").and_then(|v| v.as_str()),
                    tbl.get("version").and_then(|v| v.as_str()),
                )
            {
                locked
                    .entry(name.to_string())
                    .or_default()
                    .push(version.to_string());
            }
        }
    }
    Ok(locked)
}

/// Fill in what `lawful.toml` leaves out: the features named `lawful` of the workspace's packages,
/// and, for each model directory that does not list its crates, the crates whose model there
/// covers every version the workspace locks. Two directories must not model the same crate:
/// Charon would swap in either.
pub fn resolve(root: &Path, metadata: &Value, mut cfg: Config) -> Result<Config> {
    if cfg.features.is_none() {
        let mut feats = BTreeSet::new();
        for pkg in metadata["packages"].as_array().into_iter().flatten() {
            if let Some(pkg_feats) = pkg["features"].as_object() {
                for f in pkg_feats.keys() {
                    if FEATURES.contains(&f.as_str()) {
                        feats.insert(f.clone());
                    }
                }
            }
        }
        cfg.features = Some(feats.into_iter().collect());
    }
    if cfg.models.is_none() {
        cfg.models = Some(Vec::new());
    }
    if let Some(models) = cfg.models.as_mut() {
        for source in models.iter_mut() {
            if source.crates.is_empty() {
                source.crates = available_models(root, source)?;
            }
        }
    }
    let mut owners: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for source in cfg.models.iter().flatten() {
        let desc = describe_models(source);
        for crate_name in &source.crates {
            owners
                .entry(crate_name.clone())
                .or_default()
                .push(desc.clone());
        }
    }
    let conflicts: Vec<String> = owners
        .into_iter()
        .filter(|(_, o)| o.len() > 1)
        .map(|(c, o)| format!("{c} in {}", o.join(", ")))
        .collect();
    if !conflicts.is_empty() {
        return Err(LawfulError::msg(format!(
            "more than one model of the same crate: {}. List crates in each [[models]] of {CONFIG} so that each crate has one model",
            conflicts.join("; ")
        )));
    }
    Ok(cfg)
}

/// The directory of the models of one source, with one crate per model: the directory of `path`
/// (relative to the workspace root) or of a commit of the Git repository `git`, fetched once into
/// the cache; its subdirectory `models/` if it has one, as in `vicsn/aeneas-models`.
pub fn models_root(root: &Path, source: &ModelSource) -> Result<PathBuf> {
    let base = models_checkout(root, source)?;
    let sub = base.join("models");
    Ok(if sub.is_dir() { sub } else { base })
}

/// The directory of a model source: its path, or a checkout of its commit in the cache, fetched
/// once.
pub fn models_checkout(root: &Path, models: &ModelSource) -> Result<PathBuf> {
    if let Some(p) = &models.path {
        let joined = root.join(p);
        let path = fs::canonicalize(&joined).unwrap_or(joined);
        if !path.is_dir() {
            return Err(LawfulError::msg(format!(
                "{CONFIG}: models.path {} is not a directory",
                path.display()
            )));
        }
        return Ok(path);
    }
    let cache = std::env::var("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            std::env::var("HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|_| PathBuf::from("."))
                .join(".cache")
        });
    let git = models.git.as_deref().unwrap_or("");
    let rev = models.rev.as_deref().unwrap_or("");
    let digest = Sha256::digest(git.as_bytes());
    let mut key = String::with_capacity(16);
    for b in &digest[..8] {
        use std::fmt::Write;
        let _ = write!(&mut key, "{b:02x}");
    }
    let path = cache
        .join("cargo-lawful")
        .join("models")
        .join(format!("{key}-{rev}"));
    if !path.join(".git").exists() {
        let parent = path
            .parent()
            .ok_or_else(|| LawfulError::msg("invalid models cache path"))?;
        fs::create_dir_all(parent)?;
        let stage_dir = tempfile::tempdir_in(parent)?;
        let stage = stage_dir.path();
        run(
            stage,
            &["git".into(), "init".into(), "-q".into()],
            false,
            None,
            (0.0, 1.0),
            &[],
        )?;
        run(
            stage,
            &[
                "git".into(),
                "fetch".into(),
                "-q".into(),
                "--depth".into(),
                "1".into(),
                git.into(),
                rev.into(),
            ],
            false,
            None,
            (0.0, 1.0),
            &[],
        )?;
        run(
            stage,
            &[
                "git".into(),
                "-c".into(),
                "advice.detachedHead=false".into(),
                "checkout".into(),
                "-q".into(),
                "FETCH_HEAD".into(),
            ],
            false,
            None,
            (0.0, 1.0),
            &[],
        )?;
        let stage_path = stage_dir.keep();
        fs::rename(&stage_path, &path)?;
    }
    Ok(path)
}

/// What the extraction depends on in the models: of each source, the commit, or the files of a
/// path.
pub fn model_inputs(root: &Path, cfg: &Config) -> Result<Vec<Value>> {
    let mut inputs = Vec::new();
    for models in cfg.models.iter().flatten() {
        let mut crates_sorted = models.crates.clone();
        crates_sorted.sort();
        if models.git.is_some() {
            inputs.push(json!({
                "git": models.git,
                "rev": models.rev,
                "crates": crates_sorted,
            }));
            continue;
        }
        let base = models_root(root, models)?;
        // Charon writes a lock file beside each model.
        let mut crates_map = Map::new();
        let empty = BTreeMap::new();
        for c in crates_sorted {
            let dir = base.join(&c);
            let model_files: Vec<PathBuf> = files(&dir)?
                .into_iter()
                .filter(|p| p.file_name().and_then(|n| n.to_str()) != Some("Cargo.lock"))
                .collect();
            let fp = fingerprint(&dir, &model_files, &empty)?;
            crates_map.insert(c, Value::String(fp));
        }
        inputs.push(json!({
            "path": base.to_string_lossy(),
            "crates": Value::Object(crates_map),
        }));
    }
    Ok(inputs)
}

/// The versions of every crate that a package of the workspace depends on, by name. A workspace
/// may lock several versions of a crate, of which the package uses one.
pub fn reachable_versions(lock: &toml::Table, package: &str) -> BTreeMap<String, Vec<String>> {
    let mut by_name: BTreeMap<&str, Vec<&toml::Table>> = BTreeMap::new();
    if let Some(pkgs) = lock.get("package").and_then(|v| v.as_array()) {
        for p in pkgs {
            if let Some(tbl) = p.as_table()
                && let Some(name) = tbl.get("name").and_then(|v| v.as_str())
            {
                by_name.entry(name).or_default().push(tbl);
            }
        }
    }
    let mut todo: Vec<&toml::Table> = by_name.get(package).cloned().unwrap_or_default();
    let mut seen: HashSet<(&str, &str, Option<&str>)> = HashSet::new();
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    while let Some(p) = todo.pop() {
        let name = p.get("name").and_then(|v| v.as_str()).unwrap_or("");
        let version = p.get("version").and_then(|v| v.as_str()).unwrap_or("");
        let source = p.get("source").and_then(|v| v.as_str());
        if !seen.insert((name, version, source)) {
            continue;
        }
        found
            .entry(name.to_string())
            .or_default()
            .push(version.to_string());
        if let Some(deps) = p.get("dependencies").and_then(|v| v.as_array()) {
            for dep in deps {
                let Some(dep_str) = dep.as_str() else {
                    continue;
                };
                // "name", "name version" if the name is ambiguous, or "name version (source)".
                let mut parts = dep_str.split(' ');
                let dep_name = parts.next().unwrap_or("");
                let dep_version = parts.next();
                if let Some(candidates) = by_name.get(dep_name) {
                    for d in candidates {
                        let d_ver = d.get("version").and_then(|v| v.as_str());
                        if dep_version.is_none() || d_ver == dep_version {
                            todo.push(d);
                        }
                    }
                }
            }
        }
    }
    found
}

/// Translate each model with Charon, after checking that it models the version of its crate that
/// the workspace locks, or that `package` uses. Returns the options that make Charon use them.
pub fn build_models(
    root: &Path,
    out: &Path,
    cfg: &Config,
    package: Option<&str>,
) -> Result<Vec<String>> {
    let mut chosen = Vec::new();
    for source in cfg.models.iter().flatten() {
        let base = models_root(root, source)?;
        for name in &source.crates {
            chosen.push((base.clone(), name.clone()));
        }
    }
    if chosen.is_empty() {
        return Ok(Vec::new());
    }
    let names: Vec<String> = chosen.iter().map(|(_, n)| n.clone()).collect();
    let (charon, _) = tools_paths(cfg)?;
    let lock_text = fs::read_to_string(root.join("Cargo.lock"))?;
    let lock: toml::Table = toml::from_str(&lock_text)?;
    let locked: BTreeMap<String, Vec<String>> = if let Some(pkg) = package {
        reachable_versions(&lock, pkg)
    } else {
        let mut map: BTreeMap<String, Vec<String>> = BTreeMap::new();
        if let Some(pkgs) = lock.get("package").and_then(|v| v.as_array()) {
            for p in pkgs {
                if let Some(tbl) = p.as_table()
                    && let (Some(n), Some(v)) = (
                        tbl.get("name").and_then(|v| v.as_str()),
                        tbl.get("version").and_then(|v| v.as_str()),
                    )
                {
                    map.entry(n.to_string()).or_default().push(v.to_string());
                }
            }
        }
        map
    };

    let mut progress = Progress::new("Modeling");
    let mut options = Vec::with_capacity(chosen.len());
    let total = chosen.len() as f64;
    let cache_dir = out.join("cache/models").to_string_lossy().into_owned();
    let charon_str = charon.to_string_lossy().into_owned();

    for (done, (base, name)) in chosen.iter().enumerate() {
        let directory = base.join(name);
        let manifest = directory.join("Cargo.toml");
        if !manifest.is_file() {
            return Err(LawfulError::msg(format!(
                "no model of {name} in {}",
                base.display()
            )));
        }
        let manifest_tbl: toml::Table = toml::from_str(&fs::read_to_string(&manifest)?)?;
        let requirement = manifest_tbl
            .get("package")
            .and_then(|v| v.as_table())
            .and_then(|t| t.get("metadata"))
            .and_then(|v| v.as_table())
            .and_then(|t| t.get("model"))
            .and_then(|v| v.as_table())
            .and_then(|t| t.get("versions"))
            .and_then(|v| v.as_str())
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                LawfulError::msg(format!(
                    "the model of {name} does not state the versions it models"
                ))
            })?;
        for version in locked.get(name).into_iter().flatten() {
            if !satisfies(version, requirement)? {
                return Err(LawfulError::msg(format!(
                    "the workspace locks {name} {version}, but its model is of versions {requirement}"
                )));
            }
        }
        let llbc = out.join("models").join(format!("{name}.llbc"));
        if let Some(parent) = llbc.parent() {
            fs::create_dir_all(parent)?;
        }
        let llbc_str = llbc.to_string_lossy().into_owned();
        let args = vec![
            charon_str.clone(),
            "cargo".into(),
            "--preset=aeneas".into(),
            "--translate-all-methods".into(),
            "--dest-file".into(),
            llbc_str.clone(),
        ];
        run(
            &directory,
            &args,
            false,
            Some(&mut progress),
            (done as f64 / total, (done + 1) as f64 / total),
            &[("CARGO_TARGET_DIR", &cache_dir)],
        )?;
        options.push(format!("--models={llbc_str}"));
    }
    progress.clear();
    status("Modeled", &names.join(", "));
    Ok(options)
}

/// The crates of a model directory whose model covers every version the workspace locks.
pub fn available_models(root: &Path, source: &ModelSource) -> Result<Vec<String>> {
    let base = models_root(root, source)?;
    let locked = locked_versions(root)?;
    let mut manifests = Vec::new();
    for entry in fs::read_dir(&base)? {
        let entry = entry?;
        let manifest = entry.path().join("Cargo.toml");
        if manifest.is_file() {
            manifests.push(manifest);
        }
    }
    manifests.sort();
    let mut found = Vec::new();
    for manifest in manifests {
        let Some(name) = manifest
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
        else {
            continue;
        };
        let tbl: toml::Table = toml::from_str(&fs::read_to_string(&manifest)?)?;
        let requirement = tbl
            .get("package")
            .and_then(|v| v.as_table())
            .and_then(|t| t.get("metadata"))
            .and_then(|v| v.as_table())
            .and_then(|t| t.get("model"))
            .and_then(|v| v.as_table())
            .and_then(|t| t.get("versions"))
            .and_then(|v| v.as_str())
            .filter(|s| !s.is_empty());
        if let (Some(versions), Some(req)) = (locked.get(name), requirement)
            && !versions.is_empty()
        {
            let mut all_ok = true;
            for v in versions {
                if !satisfies(v, req)? {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                found.push(name.to_string());
            }
        }
    }
    Ok(found)
}
