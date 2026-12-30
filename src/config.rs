//! The constants of cargo lawful, and lawful.toml: reading it, checking it and what it leaves out.

use crate::error::{LawfulError, Result};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const CONFIG: &str = "lawful.toml";
pub const VERSION: &str = "0.41.0";
pub const KEYS: &[&str] = &[
    "version",
    "release",
    "charon",
    "aeneas",
    "features",
    "models",
    "lean-models",
    "package",
    "artifacts",
    "coverage",
    "lint",
];
pub const PACKAGE_KEYS: &[&str] = &["charon", "aeneas", "features"];
pub const SILENCE: &str = "silence-tracing";
pub const PART_KEYS: &[&str] = &["laws", "charon", "aeneas", "bindings"];
pub const MODEL_KEYS: &[&str] = &["path", "git", "rev", "crates"];
pub const DERIVED: &[&str] = &["--exclude", "--start-from"];
pub const DROPS: &[&str] = &["-assume-pure-drop", "-ignore-drop-code"];
pub const REPORT_KEYS: &[&str] = &["coverage", "lint"];
pub const LINTERS: &[&str] = &["layout", "diff"];
pub const PROBE: &str = "@probe";
pub const REDUCE: &str = "@reduce";
pub const AENEAS: &[&str] = &[
    "-backend",
    "lean",
    "-split-files",
    "-loops-to-rec",
    "-extra-includes",
    "LawfulCheck.Prelude",
    "-filter-trait-methods",
];
pub const IGNORED: &[&str] = &[".git", ".lake", "target", "__pycache__"];
pub const DEFAULT_RELEASE: &str = "build-rust-models.local";
pub const FEATURES: &[&str] = &["lawful"];
pub const LAWS_MODULE: &str = "lawful::laws";
pub const LAWFUL_CFG: &str = "--cfg lawful";
pub const REMOVED_WINDOW: u32 = 5;

pub fn removed_entries() -> &'static [(&'static str, &'static str, &'static str)] {
    &[(
        "coverage.models.tested",
        "0.35.0",
        "a model that no law proves to match production is a model only, whether a test compares the two or not. List it in unlinked",
    )]
}

/// Locate the cargo-lawful repository/bundle directory (containing `lean/`, `audit/`, `install.sh`).
pub fn bundle_dir() -> PathBuf {
    static BUNDLE: OnceLock<PathBuf> = OnceLock::new();
    BUNDLE
        .get_or_init(|| {
            if let Ok(env_dir) = std::env::var("CARGO_LAWFUL_ROOT") {
                let p = PathBuf::from(env_dir);
                if p.join("lean").is_dir() {
                    return p;
                }
            }
            if let Ok(exe) = std::env::current_exe() {
                let mut cur = exe.parent().map(Path::to_path_buf);
                while let Some(dir) = cur {
                    if dir.join("lean").join("lakefile.toml").is_file() {
                        return dir;
                    }
                    cur = dir.parent().map(Path::to_path_buf);
                }
            }
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        })
        .clone()
}

pub fn checker_dir() -> PathBuf {
    bundle_dir().join("lean")
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ModelSource {
    pub path: Option<String>,
    pub git: Option<String>,
    pub rev: Option<String>,
    #[serde(default)]
    pub crates: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PartTable {
    #[serde(default)]
    pub bindings: BTreeMap<String, String>,
    #[serde(default)]
    pub laws: Vec<String>,
    #[serde(default)]
    pub charon: Vec<String>,
    #[serde(default)]
    pub aeneas: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PackageTable {
    #[serde(default)]
    pub charon: Vec<String>,
    #[serde(default)]
    pub aeneas: Vec<String>,
    pub features: Option<Vec<String>>,
    #[serde(default)]
    pub silence_tracing: bool,
    #[serde(default)]
    pub part: BTreeMap<String, PartTable>,
    #[serde(default)]
    pub spec: Vec<crate::specs::SpecConfig>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CoverageException {
    pub module: String,
    pub laws: Vec<String>,
    pub reason: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CoverageRefinement {
    pub module: String,
    pub law: String,
    pub model: String,
    pub function: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CoverageModel {
    pub module: String,
    #[serde(default)]
    pub unlinked: Vec<String>,
    #[serde(default)]
    pub helpers: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CoverageConfig {
    pub packages: Option<Vec<String>>,
    #[serde(default)]
    pub exceptions: Vec<CoverageException>,
    #[serde(default)]
    pub refinements: Vec<CoverageRefinement>,
    #[serde(default)]
    pub models: Vec<CoverageModel>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LintDiffConfig {
    pub baseline: String,
    #[serde(default)]
    pub ignored_features: Vec<String>,
    #[serde(default)]
    pub exempt_crates: Vec<String>,
    #[serde(default)]
    pub exempt_files: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LintConfig {
    pub diff: Option<LintDiffConfig>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Config {
    pub version: String,
    pub release: String,
    pub charon: Vec<String>,
    pub aeneas: Vec<String>,
    pub features: Option<Vec<String>>,
    pub models: Option<Vec<ModelSource>>,
    pub artifacts: Option<String>,
    pub package: BTreeMap<String, PackageTable>,
    pub coverage: CoverageConfig,
    pub lint: LintConfig,
    // Runtime fields populated by package_cfg / probe.
    pub silence: bool,
    pub probe: bool,
}

fn removed_err(key: &str) -> LawfulError {
    for (k, since, advice) in removed_entries() {
        if *k == key {
            return LawfulError::msg(format!("{CONFIG}: {key} is gone since {since}: {advice}"));
        }
    }
    LawfulError::msg(format!("{CONFIG}: {key} is removed"))
}

enum FieldKind {
    Str,
    List,
    Any,
}

fn check_table(
    value: &toml::Value,
    where_: &str,
    required: &[(&str, FieldKind)],
    optional: &[(&str, FieldKind)],
) -> Result<()> {
    let Some(tbl) = value.as_table() else {
        let mut req_names: Vec<&str> = required.iter().map(|(k, _)| *k).collect();
        req_names.sort();
        let mut opt_names: Vec<&str> = optional.iter().map(|(k, _)| *k).collect();
        opt_names.sort();
        return Err(LawfulError::msg(format!(
            "{CONFIG}: {where_} must be a table with the keys {req_names:?} and may have {opt_names:?}"
        )));
    };
    let mut allowed: HashSet<&str> = HashSet::new();
    for (k, _) in required.iter().chain(optional.iter()) {
        allowed.insert(*k);
    }
    let missing = required.iter().any(|(k, _)| !tbl.contains_key(*k));
    let unknown = tbl.keys().any(|k| !allowed.contains(k.as_str()));
    if missing || unknown {
        let mut req_names: Vec<&str> = required.iter().map(|(k, _)| *k).collect();
        req_names.sort();
        let mut opt_names: Vec<&str> = optional.iter().map(|(k, _)| *k).collect();
        opt_names.sort();
        return Err(LawfulError::msg(format!(
            "{CONFIG}: {where_} must be a table with the keys {req_names:?} and may have {opt_names:?}"
        )));
    }
    for (k, kind) in required.iter().chain(optional.iter()) {
        if let Some(item) = tbl.get(*k) {
            match kind {
                FieldKind::Str => {
                    if item.as_str().is_none_or(|s| s.is_empty()) {
                        return Err(LawfulError::msg(format!(
                            "{CONFIG}: {k} of {where_} must be a string"
                        )));
                    }
                }
                FieldKind::List => {
                    if !item
                        .as_array()
                        .is_some_and(|a| a.iter().all(|i| i.is_str()))
                    {
                        return Err(LawfulError::msg(format!(
                            "{CONFIG}: {k} of {where_} must be a list of strings"
                        )));
                    }
                }
                FieldKind::Any => {}
            }
        }
    }
    Ok(())
}

fn get_str_list(tbl: &toml::Table, key: &str) -> Vec<String> {
    tbl.get(key)
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default()
}

fn check_reports(raw: &toml::Table) -> Result<(CoverageConfig, LintConfig)> {
    let mut cov_cfg = CoverageConfig::default();
    if let Some(cov_val) = raw.get("coverage") {
        check_table(
            cov_val,
            "[coverage]",
            &[],
            &[
                ("packages", FieldKind::List),
                ("exceptions", FieldKind::Any),
                ("refinements", FieldKind::Any),
                ("models", FieldKind::Any),
            ],
        )?;
        let cov_tbl = cov_val.as_table().unwrap();
        if cov_tbl.contains_key("packages") {
            cov_cfg.packages = Some(get_str_list(cov_tbl, "packages"));
        }
        if let Some(v) = cov_tbl.get("exceptions") {
            let Some(arr) = v.as_array() else {
                return Err(LawfulError::msg(format!(
                    "{CONFIG}: coverage.exceptions must be an array of tables"
                )));
            };
            for entry in arr {
                check_table(
                    entry,
                    "[[coverage.exceptions]]",
                    &[
                        ("module", FieldKind::Str),
                        ("laws", FieldKind::List),
                        ("reason", FieldKind::Str),
                    ],
                    &[],
                )?;
                let t = entry.as_table().unwrap();
                cov_cfg.exceptions.push(CoverageException {
                    module: t["module"].as_str().unwrap().to_string(),
                    laws: get_str_list(t, "laws"),
                    reason: t["reason"].as_str().unwrap().to_string(),
                });
            }
        }
        if let Some(v) = cov_tbl.get("refinements") {
            let Some(arr) = v.as_array() else {
                return Err(LawfulError::msg(format!(
                    "{CONFIG}: coverage.refinements must be an array of tables"
                )));
            };
            for entry in arr {
                check_table(
                    entry,
                    "[[coverage.refinements]]",
                    &[
                        ("module", FieldKind::Str),
                        ("law", FieldKind::Str),
                        ("model", FieldKind::Str),
                        ("function", FieldKind::Str),
                    ],
                    &[],
                )?;
                let t = entry.as_table().unwrap();
                cov_cfg.refinements.push(CoverageRefinement {
                    module: t["module"].as_str().unwrap().to_string(),
                    law: t["law"].as_str().unwrap().to_string(),
                    model: t["model"].as_str().unwrap().to_string(),
                    function: t["function"].as_str().unwrap().to_string(),
                });
            }
        }
        if let Some(v) = cov_tbl.get("models") {
            let Some(arr) = v.as_array() else {
                return Err(LawfulError::msg(format!(
                    "{CONFIG}: coverage.models must be an array of tables"
                )));
            };
            for entry in arr {
                if let Some(t) = entry.as_table()
                    && t.contains_key("tested")
                {
                    return Err(removed_err("coverage.models.tested"));
                }
                check_table(
                    entry,
                    "[[coverage.models]]",
                    &[("module", FieldKind::Str)],
                    &[("unlinked", FieldKind::List), ("helpers", FieldKind::List)],
                )?;
                let t = entry.as_table().unwrap();
                cov_cfg.models.push(CoverageModel {
                    module: t["module"].as_str().unwrap().to_string(),
                    unlinked: get_str_list(t, "unlinked"),
                    helpers: get_str_list(t, "helpers"),
                });
            }
        }
    }

    let mut lint_cfg = LintConfig::default();
    if let Some(lint_val) = raw.get("lint") {
        check_table(lint_val, "[lint]", &[], &[("diff", FieldKind::Any)])?;
        let lint_tbl = lint_val.as_table().unwrap();
        if let Some(diff_val) = lint_tbl.get("diff") {
            check_table(
                diff_val,
                "[lint.diff]",
                &[("baseline", FieldKind::Str)],
                &[
                    ("ignored-features", FieldKind::List),
                    ("exempt-crates", FieldKind::List),
                    ("exempt-files", FieldKind::List),
                ],
            )?;
            let dt = diff_val.as_table().unwrap();
            lint_cfg.diff = Some(LintDiffConfig {
                baseline: dt["baseline"].as_str().unwrap().to_string(),
                ignored_features: get_str_list(dt, "ignored-features"),
                exempt_crates: get_str_list(dt, "exempt-crates"),
                exempt_files: get_str_list(dt, "exempt-files"),
            });
        }
    }

    Ok((cov_cfg, lint_cfg))
}

fn check_option_list(charon: &[String], aeneas: &[String]) -> Result<()> {
    for a in charon {
        if DERIVED.iter().any(|p| a.starts_with(p)) {
            return Err(LawfulError::msg(format!(
                "{CONFIG}: remove {a}: cargo lawful derives --exclude and --start-from, and accepts none"
            )));
        }
    }
    for a in aeneas {
        let normalized = a
            .strip_prefix("--")
            .map(|s| format!("-{s}"))
            .unwrap_or_else(|| a.clone());
        if DROPS.iter().any(|p| normalized.starts_with(p)) {
            return Err(LawfulError::msg(format!(
                "{CONFIG}: remove {a}: cargo lawful accepts no assumption about drops; model the type in safe Rust instead"
            )));
        }
    }
    Ok(())
}

/// Read and validate `lawful.toml`.
pub fn config(root: &Path, missing_ok: bool) -> Result<Config> {
    let path = root.join(CONFIG);
    let raw: toml::Table = if path.is_file() {
        toml::from_str(&fs::read_to_string(&path)?)?
    } else if missing_ok {
        let mut t = toml::Table::new();
        t.insert("version".into(), toml::Value::String(VERSION.into()));
        t
    } else {
        return Err(LawfulError::msg(format!(
            "no {CONFIG} at the workspace root {}",
            root.display()
        )));
    };

    let known: HashSet<&str> = KEYS.iter().copied().collect();
    let mut unknown: Vec<&str> = raw
        .keys()
        .map(String::as_str)
        .filter(|k| !known.contains(k))
        .collect();
    unknown.sort();
    if !unknown.is_empty() {
        return Err(LawfulError::msg(format!(
            "unknown keys in {CONFIG}: {unknown:?}"
        )));
    }

    let version_val = raw.get("version").and_then(|v| v.as_str());
    if version_val != Some(VERSION) {
        return Err(LawfulError::msg(format!(
            "{CONFIG} names cargo lawful version {version_val:?}, this is {VERSION}: set version = \"{VERSION}\" or use that version"
        )));
    }

    let (coverage, lint) = check_reports(&raw)?;

    let release = match raw.get("release") {
        None => DEFAULT_RELEASE.to_string(),
        Some(v) => v
            .as_str()
            .ok_or_else(|| {
                LawfulError::msg(format!(
                    "{CONFIG} must name the build of Charon and Aeneas in release"
                ))
            })?
            .to_string(),
    };

    for key in ["charon", "aeneas", "features"] {
        if let Some(v) = raw.get(key)
            && !v.as_array().is_some_and(|a| a.iter().all(|i| i.is_str()))
        {
            return Err(LawfulError::msg(format!(
                "{CONFIG}: {key} must be a list of strings"
            )));
        }
    }
    let charon = get_str_list(&raw, "charon");
    let aeneas = get_str_list(&raw, "aeneas");
    let features = if raw.contains_key("features") {
        Some(get_str_list(&raw, "features"))
    } else {
        None
    };

    let artifacts = match raw.get("artifacts") {
        None => None,
        Some(v) => Some(
            v.as_str()
                .ok_or_else(|| {
                    LawfulError::msg(format!(
                        "{CONFIG}: artifacts must be the path of the directory of the proofs"
                    ))
                })?
                .to_string(),
        ),
    };

    let part_re = Regex::new(r"^[a-z][a-z0-9_-]*$").unwrap();
    let mut packages_map = BTreeMap::new();
    if let Some(pkg_val) = raw.get("package") {
        let Some(pkg_tbl) = pkg_val.as_table() else {
            return Err(LawfulError::msg(format!(
                "{CONFIG}: package must be a table"
            )));
        };
        for (name, table_val) in pkg_tbl {
            let Some(table) = table_val.as_table() else {
                return Err(LawfulError::msg(format!(
                    "{CONFIG}: [package.{name}] must be a table"
                )));
            };
            let allowed: HashSet<&str> = PACKAGE_KEYS
                .iter()
                .copied()
                .chain(["part", "spec", SILENCE])
                .collect();
            if table.keys().any(|k| !allowed.contains(k.as_str())) {
                return Err(LawfulError::msg(format!(
                    "{CONFIG}: [package.{name}] may set only {:?}, [package.<name>.part.<part>], and [[package.<name>.spec]]",
                    ["aeneas", "charon", "features", SILENCE]
                )));
            }
            for key in PACKAGE_KEYS {
                if let Some(v) = table.get(*key)
                    && !v.as_array().is_some_and(|a| a.iter().all(|i| i.is_str()))
                {
                    return Err(LawfulError::msg(format!(
                        "{CONFIG}: the keys of [package.{name}] are lists of strings"
                    )));
                }
            }
            let silence_tracing = match table.get(SILENCE) {
                None => false,
                Some(v) => v.as_bool().ok_or_else(|| {
                    LawfulError::msg(format!(
                        "{CONFIG}: {SILENCE} of [package.{name}] must be true or false"
                    ))
                })?,
            };
            let mut parts_map = BTreeMap::new();
            if let Some(part_val) = table.get("part") {
                let Some(part_tbl) = part_val.as_table() else {
                    return Err(LawfulError::msg(format!(
                        "{CONFIG}: [package.{name}.part] must be a table"
                    )));
                };
                for (part_name, opts_val) in part_tbl {
                    let Some(opts) = opts_val.as_table() else {
                        return Err(LawfulError::msg(format!(
                            "{CONFIG}: [package.{name}.part.{part_name}] must be a table"
                        )));
                    };
                    let part_allowed: HashSet<&str> = PART_KEYS.iter().copied().collect();
                    let laws_ok = opts
                        .get("laws")
                        .and_then(|v| v.as_array())
                        .is_some_and(|a| !a.is_empty());
                    let all_str_lists = opts
                        .iter()
                        .filter_map(|(key, value)| (key != "bindings").then_some(value))
                        .all(|v| v.as_array().is_some_and(|a| a.iter().all(|i| i.is_str())));
                    if opts.keys().any(|k| !part_allowed.contains(k.as_str()))
                        || !laws_ok
                        || !part_re.is_match(part_name)
                        || !all_str_lists
                    {
                        return Err(LawfulError::msg(format!(
                            "{CONFIG}: [package.{name}.part.{part_name}] must set laws, and may set only {PART_KEYS:?}, bindings is a table and other entries are lists of strings"
                        )));
                    }
                    let bindings: BTreeMap<String, String> = opts
                        .get("bindings")
                        .map(|v| v.clone().try_into())
                        .transpose()?
                        .unwrap_or_default();
                    for model in bindings.values() {
                        if !model.split('.').all(|s| {
                            s.starts_with(|c: char| c.is_ascii_alphabetic())
                                && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        }) {
                            return Err(LawfulError::msg(format!(
                                "invalid Lean binding name {model:?}"
                            )));
                        }
                    }
                    let pt = PartTable {
                        bindings,
                        laws: get_str_list(opts, "laws"),
                        charon: get_str_list(opts, "charon"),
                        aeneas: get_str_list(opts, "aeneas"),
                    };
                    check_option_list(&pt.charon, &pt.aeneas)?;
                    parts_map.insert(part_name.clone(), pt);
                }
            }
            let spec = match table.get("spec") {
                None => Vec::new(),
                Some(v) => crate::specs::parse_package_specs(name, v)?,
            };
            let pt = PackageTable {
                charon: get_str_list(table, "charon"),
                aeneas: get_str_list(table, "aeneas"),
                features: if table.contains_key("features") {
                    Some(get_str_list(table, "features"))
                } else {
                    None
                },
                silence_tracing,
                part: parts_map,
                spec,
            };
            check_option_list(&pt.charon, &pt.aeneas)?;
            packages_map.insert(name.clone(), pt);
        }
    }

    check_option_list(&charon, &aeneas)?;

    for f in features.iter().flatten().chain(
        packages_map
            .values()
            .filter_map(|t| t.features.as_ref())
            .flatten(),
    ) {
        if f.contains('/') {
            return Err(LawfulError::msg(format!(
                "{CONFIG}: {f} is a feature of a dependency, which is not supported. To leave out log events, set {SILENCE} = true in [package.<name>]"
            )));
        }
    }

    let models = match raw.get("models") {
        None => None,
        Some(m_val) => {
            let sources: Vec<&toml::Value> = if m_val.is_table() {
                vec![m_val]
            } else if let Some(arr) = m_val.as_array() {
                arr.iter().collect()
            } else {
                return Err(LawfulError::msg(format!(
                    "{CONFIG}: models must be a table or an array of tables"
                )));
            };
            let allowed: HashSet<&str> = MODEL_KEYS.iter().copied().collect();
            let mut out = Vec::new();
            for s in sources {
                let Some(tbl) = s.as_table() else {
                    return Err(LawfulError::msg(format!(
                        "{CONFIG}: each models must be a table with keys among {MODEL_KEYS:?}"
                    )));
                };
                if tbl.keys().any(|k| !allowed.contains(k.as_str())) {
                    return Err(LawfulError::msg(format!(
                        "{CONFIG}: each models must be a table with keys among {MODEL_KEYS:?}"
                    )));
                }
                if tbl.is_empty() {
                    continue;
                }
                let has_path = tbl.contains_key("path");
                let has_git = tbl.contains_key("git");
                let has_rev = tbl.contains_key("rev");
                if has_path == has_git || has_git != has_rev {
                    return Err(LawfulError::msg(format!(
                        "{CONFIG}: each models needs either path, or git and rev"
                    )));
                }
                if let Some(cv) = tbl.get("crates")
                    && !cv.as_array().is_some_and(|a| a.iter().all(|i| i.is_str()))
                {
                    return Err(LawfulError::msg(format!(
                        "{CONFIG}: models.crates must be a list of crate names"
                    )));
                }
                out.push(ModelSource {
                    path: tbl.get("path").and_then(|v| v.as_str()).map(String::from),
                    git: tbl.get("git").and_then(|v| v.as_str()).map(String::from),
                    rev: tbl.get("rev").and_then(|v| v.as_str()).map(String::from),
                    crates: get_str_list(tbl, "crates"),
                });
            }
            Some(out)
        }
    };

    Ok(Config {
        version: VERSION.to_string(),
        release,
        charon,
        aeneas,
        features,
        models,
        artifacts,
        package: packages_map,
        coverage,
        lint,
        silence: false,
        probe: false,
    })
}

/// Configuration for one package or its part `<name>.<part>`.
pub fn package_cfg(cfg: &Config, name: &str) -> Config {
    let base = name.split('@').next().unwrap_or(name);
    let (pkg_name, part) = match base.split_once('.') {
        Some((p, pt)) => (p, Some(pt)),
        None => (base, None),
    };
    let mut out = cfg.clone();
    if let Some(table) = cfg.package.get(pkg_name) {
        if let Some(pt_name) = part {
            if let Some(pt) = table.part.get(pt_name) {
                out.charon.extend(pt.charon.iter().cloned());
                out.aeneas.extend(pt.aeneas.iter().cloned());
            }
        } else {
            out.charon.extend(table.charon.iter().cloned());
            out.aeneas.extend(table.aeneas.iter().cloned());
        }
        if let Some(feats) = &table.features {
            out.features = Some(feats.clone());
        }
        out.silence = table.silence_tracing;
    }
    out
}

/// Preserve workspace build flags when setting RUSTFLAGS and RUSTDOCFLAGS.
pub fn workspace_flags(root: &Path) -> Result<()> {
    let path = root.join(".cargo/config.toml");
    if !path.is_file() {
        return Ok(());
    }
    let raw: toml::Table = toml::from_str(&fs::read_to_string(&path)?)?;
    if let Some(build) = raw.get("build").and_then(|v| v.as_table()) {
        for key in ["rustflags", "rustdocflags"] {
            if let Some(flags) = build.get(key) {
                let env_key = key.to_uppercase();
                if std::env::var_os(&env_key).is_none() {
                    let val = if let Some(arr) = flags.as_array() {
                        arr.iter()
                            .filter_map(|v| v.as_str())
                            .collect::<Vec<_>>()
                            .join(" ")
                    } else if let Some(s) = flags.as_str() {
                        s.to_string()
                    } else {
                        String::new()
                    };
                    if !val.is_empty() {
                        // SAFETY: called during single-threaded startup before spawning threads.
                        unsafe {
                            std::env::set_var(&env_key, val);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

pub fn rustflags(variable: &str) -> String {
    match std::env::var(variable) {
        Ok(v) if !v.is_empty() => format!("{v} {LAWFUL_CFG}"),
        _ => LAWFUL_CFG.to_string(),
    }
}

pub fn capped_rustflags() -> String {
    format!("{} --cap-lints warn", rustflags("RUSTFLAGS"))
}

pub fn camel(name: &str) -> String {
    name.split(['_', '-'])
        .filter(|p| !p.is_empty())
        .map(|p| {
            let mut chars = p.chars();
            match chars.next() {
                Some(first) => first.to_uppercase().to_string() + chars.as_str(),
                None => String::new(),
            }
        })
        .collect()
}

pub fn split_parts(cfg: &Config, entry: &Value) -> Result<Vec<Value>> {
    let cargo_name = entry["cargo"].as_str().unwrap_or("");
    let lib_name = entry["lib"].as_str().unwrap_or("");
    let mut rest: Vec<Value> = entry["laws"].as_array().cloned().unwrap_or_default();
    let mut entries = Vec::new();

    if let Some(pkg) = cfg.package.get(cargo_name) {
        for (part_name, options) in &pkg.part {
            let mine: Vec<Value> = rest
                .iter()
                .filter(|m| {
                    let module = m["module"].as_str().unwrap_or("");
                    options
                        .laws
                        .iter()
                        .any(|c| module.ends_with(&format!("::{c}")))
                })
                .cloned()
                .collect();
            let missing: Vec<&String> = options
                .laws
                .iter()
                .filter(|c| {
                    !mine.iter().any(|m| {
                        m["module"]
                            .as_str()
                            .unwrap_or("")
                            .ends_with(&format!("::{c}"))
                    })
                })
                .collect();
            if !missing.is_empty() {
                return Err(LawfulError::msg(format!(
                    "[package.{cargo_name}.part.{part_name}] names the modules {missing:?}, which hold no law that another part does not have"
                )));
            }
            rest.retain(|m| !mine.contains(m));
            let mut part_entry = entry.clone();
            let obj = part_entry.as_object_mut().unwrap();
            obj.insert(
                "package".into(),
                Value::String(format!("{cargo_name}.{part_name}")),
            );
            obj.insert(
                "lib".into(),
                Value::String(format!("{lib_name}{}", camel(part_name))),
            );
            obj.insert("impls".into(), Value::Array(Vec::new()));
            obj.insert("contracts".into(), Value::Array(Vec::new()));
            for path in options.bindings.keys() {
                let known = mine.iter().any(|module| {
                    module["laws"].as_array().into_iter().flatten().any(|law| {
                        path == &format!(
                            "{}::{}",
                            module["module"].as_str().unwrap_or_default(),
                            law.as_str().unwrap_or_default()
                        )
                    })
                });
                if !known {
                    return Err(LawfulError::msg(format!(
                        "binding for unknown law {path} in {cargo_name}.{part_name}"
                    )));
                }
            }
            if !options.bindings.is_empty() {
                obj.insert("bindings".into(), serde_json::to_value(&options.bindings)?);
            }
            obj.insert("laws".into(), Value::Array(mine));
            entries.push(part_entry);
        }
    }

    let has_impls = entry["impls"].as_array().is_some_and(|a| !a.is_empty());
    let mut out = Vec::new();
    if !rest.is_empty() || has_impls {
        let mut whole = entry.clone();
        whole
            .as_object_mut()
            .unwrap()
            .insert("laws".into(), Value::Array(rest));
        out.push(whole);
    }
    out.extend(entries);
    Ok(out)
}

/// Library packages of the workspace (selected or all).
pub fn packages(metadata: &Value, selected: Option<&[String]>) -> Result<Vec<Value>> {
    let members: HashSet<&str> = metadata["workspace_members"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect();
    let mut found: BTreeMap<String, Value> = BTreeMap::new();
    for pkg in metadata["packages"].as_array().into_iter().flatten() {
        let id = pkg["id"].as_str().unwrap_or("");
        if !members.contains(id) {
            continue;
        }
        let lib = pkg["targets"].as_array().into_iter().flatten().find(|t| {
            t["kind"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|k| k.as_str())
                .any(|k| matches!(k, "lib" | "rlib" | "proc-macro"))
        });
        if let Some(lib) = lib {
            let is_proc_macro = lib["kind"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|k| k.as_str() == Some("proc-macro"));
            if !is_proc_macro {
                let name = pkg["name"].as_str().unwrap_or("").to_string();
                let mut enriched = pkg.clone();
                let obj = enriched.as_object_mut().unwrap();
                let crate_name = lib["name"].as_str().unwrap_or("").replace('-', "_");
                obj.insert("crate".into(), Value::String(crate_name));
                obj.insert("src".into(), lib["src_path"].clone());
                found.insert(name, enriched);
            }
        }
    }
    if let Some(sel) = selected
        && !sel.is_empty()
    {
        let mut out = Vec::new();
        for name in sel {
            let Some(pkg) = found.get(name) else {
                return Err(LawfulError::msg(format!(
                    "{name} is not a library package of the workspace"
                )));
            };
            out.push(pkg.clone());
        }
        return Ok(out);
    }
    Ok(found.into_values().collect())
}

pub fn features(cfg: &Config, package: &Value) -> Vec<String> {
    let pkg_feats = package["features"].as_object();
    let enabled: Vec<&str> = cfg
        .features
        .iter()
        .flatten()
        .map(String::as_str)
        .filter(|f| pkg_feats.is_some_and(|m| m.contains_key(*f)))
        .collect();
    if enabled.is_empty() {
        Vec::new()
    } else {
        vec!["--features".into(), enabled.join(",")]
    }
}

pub fn silence(macros: &str) -> Result<String> {
    let head = "macro_rules! event {\n";
    if macros.matches(head).count() != 1 {
        return Err(LawfulError::msg(format!(
            "the locked version of tracing defines event! in a way that {SILENCE} does not know"
        )));
    }
    Ok(macros.replacen(
        head,
        &format!(
            "{head}    ($($event:tt)*) => {{{{}}}};
"
        ),
        1,
    ))
}

pub fn version_tuple(text: &str) -> Result<(u64, u64, u64)> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^(\d+)(?:\.(\d+))?(?:\.(\d+))?").unwrap());
    let Some(caps) = re.captures(text.trim()) else {
        return Err(LawfulError::msg(format!("not a version: {text:?}")));
    };
    let a = caps[1].parse().unwrap_or(0);
    let b = caps
        .get(2)
        .and_then(|m| m.as_str().parse().ok())
        .unwrap_or(0);
    let c = caps
        .get(3)
        .and_then(|m| m.as_str().parse().ok())
        .unwrap_or(0);
    Ok((a, b, c))
}

pub fn satisfies(version: &str, requirement: &str) -> Result<bool> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^\s*(>=|<=|>|<|=)?\s*(\S+)\s*$").unwrap());
    let value = version_tuple(version)?;
    for part in requirement.split(',') {
        let Some(caps) = re.captures(part) else {
            return Err(LawfulError::msg(format!(
                "cannot read the version requirement {requirement:?}"
            )));
        };
        let op = caps.get(1).map(|m| m.as_str()).unwrap_or("=");
        let bound = version_tuple(&caps[2])?;
        let ok = match op {
            ">=" => value >= bound,
            "<=" => value <= bound,
            ">" => value > bound,
            "<" => value < bound,
            "=" => value == bound,
            _ => false,
        };
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}
