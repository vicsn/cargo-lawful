//! cargo lawful init: the first lawful.toml, with the options and assumptions it derives.

use crate::config::{CONFIG, VERSION, config, packages};
use crate::derive::{derive_assumptions, opaque_functions, without_assumptions, write_assumptions};
use crate::error::Result;
use crate::models::{resolve, with_models};
use crate::scaffold::scaffold_impls;
use crate::steps::pipeline;
use crate::store::load;
use crate::term::{status, status_color};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

fn skeleton() -> String {
    format!(
        r#"# cargo lawful (https://github.com/vicsn/cargo-lawful) extracts every implementation of a
# Lawful* trait to Lean with Charon and Aeneas and checks the proof of each of its trait laws. It
# derives the rest (release, features, models, and the Charon options the extraction needs) and
# keeps it in its output directory, derived.json.

version = "{VERSION}"

# Options of Charon that cargo lawful does not derive: --include of the bodies of functions of
# dependencies that the proofs need.
charon = [
]

# Options of Aeneas: -abstract-externals PATTERN for each opaque function that the trait laws may
# assume deterministic and returning on every input. Each is an assumption to review.
aeneas = [
]
"#
    )
}

pub fn init(
    root: &Path,
    out: &Path,
    metadata: &Value,
    selected: Option<&[String]>,
    artifacts: &Path,
    laws_module: &str,
    models: &[PathBuf],
) -> Result<()> {
    let path = root.join(CONFIG);
    if !path.exists() {
        fs::write(&path, skeleton())?;
        status("Created", &path.display().to_string());
    }
    let cfg = resolve(root, metadata, with_models(config(root, false)?, models)?)?;
    scaffold_impls(root, out, &cfg, selected.unwrap_or(&[]))?;
    let bare = without_assumptions(&cfg);
    pipeline(
        "track-laws",
        root,
        out,
        &bare,
        selected,
        metadata,
        artifacts,
        laws_module,
        None,
        None,
        None,
    )?;
    pipeline(
        "extract",
        root,
        out,
        &bare,
        selected,
        metadata,
        artifacts,
        laws_module,
        None,
        None,
        None,
    )?;
    let manifest_val = load::<Value>(&out.join("manifest.json"))?.unwrap_or(Value::Null);
    let manifest_pkgs = manifest_val["packages"]
        .as_object()
        .cloned()
        .unwrap_or_default();
    let cargo_names: Vec<String> = manifest_pkgs
        .values()
        .filter_map(|e| e["cargo"].as_str().map(String::from))
        .collect();
    let pkg_list = packages(metadata, Some(&cargo_names))?;
    let by_name: BTreeMap<&str, &Value> = pkg_list
        .iter()
        .map(|p| (p["name"].as_str().unwrap_or(""), p))
        .collect();
    let mut pattern_set = BTreeSet::new();
    for entry in manifest_pkgs.values() {
        let cargo = entry["cargo"].as_str().unwrap_or("");
        for p in derive_assumptions(root, out, &bare, by_name[cargo], entry)? {
            pattern_set.insert(p);
        }
    }
    let patterns: Vec<String> = pattern_set.iter().cloned().collect();
    let re = Regex::new(r#"(?m)^s*"-abstract-externals", "([^"]+)""#).unwrap();
    let existing_text = fs::read_to_string(&path)?;
    let before: BTreeSet<String> = re
        .captures_iter(&existing_text)
        .map(|c| c[1].to_string())
        .collect();
    write_assumptions(&path, &cfg, &patterns)?;
    for pattern in &patterns {
        status_color(
            if before.contains(pattern) {
                "Assumed"
            } else {
                "New"
            },
            pattern,
            "1;33",
        );
    }
    for pattern in before.difference(&pattern_set) {
        status_color("Dropped", pattern, "1;33");
    }
    let cfg = resolve(root, metadata, with_models(config(root, false)?, models)?)?;
    pipeline(
        "track-laws",
        root,
        out,
        &cfg,
        selected,
        metadata,
        artifacts,
        laws_module,
        None,
        None,
        None,
    )?;
    pipeline(
        "extract",
        root,
        out,
        &cfg,
        selected,
        metadata,
        artifacts,
        laws_module,
        None,
        None,
        None,
    )?;
    for entry in manifest_pkgs.values() {
        let opaque = opaque_functions(out, entry)?;
        let pkg = entry["package"].as_str().unwrap_or("");
        let listing = out.join(format!("opaque-{pkg}.txt"));
        let mut content = String::new();
        for p in opaque {
            content.push_str(&p);
            content.push('\n');
        }
        fs::write(listing, content)?;
    }
    status(
        "Initialized",
        &format!(
            "{}: {} assumptions (-abstract-externals) to review",
            path.display(),
            patterns.len()
        ),
    );
    Ok(())
}
