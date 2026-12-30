//! What the output directory records: digests of the sources, and JSON files.

use crate::config::{CONFIG, IGNORED, REPORT_KEYS};
use crate::error::Result;
use crate::term::run;
use serde::Serialize;
use serde::de::DeserializeOwned;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

/// A digest of the files `paths`, with `contents` overrides by path instead of what is on disk.
pub fn fingerprint(
    root: &Path,
    paths: &[PathBuf],
    contents: &BTreeMap<PathBuf, Vec<u8>>,
) -> Result<String> {
    let mut sorted = paths.to_vec();
    sorted.sort();
    let mut digest = Sha256::new();
    for path in sorted {
        let rel = path.strip_prefix(root).unwrap_or(&path);
        digest.update(rel.as_os_str().as_bytes());
        digest.update(b"\0");
        let file_hash = if let Some(data) = contents.get(&path) {
            Sha256::digest(data)
        } else {
            Sha256::digest(fs::read(&path)?)
        };
        digest.update(file_hash);
    }
    Ok(hex_encode(&digest.finalize()))
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

/// The digest of the sources that an extraction depends on.
pub fn source_inputs(root: &Path, out: &Path, artifacts: &Path) -> Result<String> {
    let srcs = sources(root, &[out, artifacts])?;
    let mut overrides = BTreeMap::new();
    overrides.insert(root.join(CONFIG), extraction_config(root)?);
    fingerprint(root, &srcs, &overrides)
}

/// What an extraction depends on in lawful.toml: neither its comments nor its reports.
pub fn extraction_config(root: &Path) -> Result<Vec<u8>> {
    let text = fs::read_to_string(root.join(CONFIG))?;
    let table: toml::Table = toml::from_str(&text)?;
    let mut filtered = serde_json::Map::new();
    for (k, v) in table {
        if !REPORT_KEYS.contains(&k.as_str()) {
            filtered.insert(k, toml_to_json(v));
        }
    }
    // serde_json::Map is backed by BTreeMap by default (preserve_order is not enabled), so keys are sorted.
    Ok(serde_json::to_vec(&serde_json::Value::Object(filtered))?)
}

fn toml_to_json(v: toml::Value) -> serde_json::Value {
    match v {
        toml::Value::String(s) => serde_json::Value::String(s),
        toml::Value::Integer(i) => serde_json::Value::Number(i.into()),
        toml::Value::Float(f) => serde_json::Number::from_f64(f)
            .map(serde_json::Value::Number)
            .unwrap_or_else(|| serde_json::Value::String(f.to_string())),
        toml::Value::Boolean(b) => serde_json::Value::Bool(b),
        toml::Value::Datetime(dt) => serde_json::Value::String(dt.to_string()),
        toml::Value::Array(arr) => {
            serde_json::Value::Array(arr.into_iter().map(toml_to_json).collect())
        }
        toml::Value::Table(tbl) => {
            let mut m = serde_json::Map::new();
            for (k, val) in tbl {
                m.insert(k, toml_to_json(val));
            }
            serde_json::Value::Object(m)
        }
    }
}

/// The files under a directory, outside Git, Lake and build directories.
pub fn files(root: &Path) -> Result<Vec<PathBuf>> {
    if !root.exists() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    collect_files(root, root, &mut out)?;
    Ok(out)
}

fn collect_files(base: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if let Some(name) = path.file_name().and_then(|n| n.to_str())
            && IGNORED.contains(&name)
        {
            continue;
        }
        let ft = entry.file_type()?;
        if ft.is_dir() {
            collect_files(base, &path, out)?;
        } else if ft.is_file() {
            out.push(path);
        }
    }
    Ok(())
}

/// The files of the workspace that Git tracks or would, outside the excluded directories.
pub fn sources(root: &Path, excluded: &[&Path]) -> Result<Vec<PathBuf>> {
    let args: Vec<String> = [
        "git",
        "ls-files",
        "-z",
        "--cached",
        "--others",
        "--exclude-standard",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let names = run(root, &args, true, None, (0.0, 1.0), &[])?;
    let mut result = Vec::new();
    for name in names.split('\0') {
        if name.is_empty() {
            continue;
        }
        let p = root.join(name);
        if excluded.iter().any(|d| p.starts_with(d)) {
            continue;
        }
        if let Ok(meta) = fs::symlink_metadata(&p)
            && !meta.file_type().is_symlink()
            && meta.is_file()
        {
            result.push(p);
        }
    }
    Ok(result)
}

/// Write data as JSON atomically, so that a reader never sees half of it.
pub fn save<T: Serialize>(path: &Path, data: &T) -> Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension("tmp");
    let mut text = serde_json::to_string_pretty(data)?;
    text.push('\n');
    fs::write(&tmp, text)?;
    fs::rename(&tmp, path)?;
    Ok(())
}

/// Read JSON from a file, or Ok(None) if the file does not exist.
pub fn load<T: DeserializeOwned>(path: &Path) -> Result<Option<T>> {
    if !path.exists() {
        return Ok(None);
    }
    let text = fs::read_to_string(path)?;
    Ok(Some(serde_json::from_str(&text)?))
}

/// Replace dst with a copy of src, keeping the Lake build of dst.
pub fn copytree(src: &Path, dst: &Path) -> Result<()> {
    if dst.exists() {
        for entry in fs::read_dir(dst)? {
            let entry = entry?;
            let path = entry.path();
            if path.file_name().and_then(|n| n.to_str()) == Some(".lake") {
                continue;
            }
            if entry.file_type()?.is_dir() {
                fs::remove_dir_all(&path)?;
            } else {
                fs::remove_file(&path)?;
            }
        }
    }
    copy_dir_filtered(src, dst)
}

fn copy_dir_filtered(src: &Path, dst: &Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        if let Some(s) = name.to_str()
            && IGNORED.contains(&s)
        {
            continue;
        }
        let from = entry.path();
        let to = dst.join(&name);
        let ft = entry.file_type()?;
        if ft.is_dir() {
            copy_dir_filtered(&from, &to)?;
        } else if ft.is_file() {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}
