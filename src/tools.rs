//! The binaries of Charon and Aeneas of the release, and the standard library that Charon reads.

use crate::config::{Config, bundle_dir};
use crate::error::{LawfulError, Result};
use crate::term::{record, session};
use regex::Regex;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn check_sysroot(charon: &Path) -> Result<()> {
    let key = charon.to_string_lossy().into_owned();
    if session().lock().unwrap().sysroots.contains(&key) {
        return Ok(());
    }
    let out = Command::new(charon).arg("print-sysroot").output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let combined = format!("{stderr}{stdout}");
    record(&[key.clone(), "print-sysroot".into()], &combined);

    if !out.status.success() || stderr.contains("falling back to rustc's default sysroot") {
        let re = Regex::new(r"run `(rustup component add [^`]*)`").unwrap();
        let advice = re
            .captures(&stderr)
            .map(|c| format!("run {}", &c[1]))
            .unwrap_or_else(|| {
                format!(
                    "install the components miri and rust-src of the toolchain that {} names",
                    charon
                        .parent()
                        .unwrap_or(Path::new("."))
                        .join("rust-toolchain")
                        .display()
                )
            });
        let first_line = stderr
            .trim()
            .lines()
            .next()
            .map(|l| {
                let mut end = l.len().min(300);
                while !l.is_char_boundary(end) {
                    end -= 1;
                }
                &l[..end]
            })
            .unwrap_or("no output");
        return Err(LawfulError::msg(format!(
            "Charon found no standard library built by Miri, and rustc's own would change the extraction: {advice} ({first_line})"
        )));
    }
    session().lock().unwrap().sysroots.insert(key);
    Ok(())
}

pub fn tools_paths(cfg: &Config) -> Result<(PathBuf, PathBuf)> {
    let cache = std::env::var("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            std::env::var("HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|_| PathBuf::from("."))
                .join(".cache")
        });
    let release = cache.join("hax/tools/aeneas").join(&cfg.release);
    let charon = std::env::var("CHARON")
        .map(PathBuf::from)
        .unwrap_or_else(|_| release.join("charon"));
    let aeneas = std::env::var("AENEAS")
        .map(PathBuf::from)
        .unwrap_or_else(|_| release.join("aeneas"));
    for tool in [&charon, &aeneas] {
        if !tool.is_file() {
            return Err(LawfulError::msg(format!(
                "missing {}: install the release {} of Charon and Aeneas with\n  sh {} {}\nor set CHARON and AENEAS to the paths of your own builds",
                tool.display(),
                cfg.release,
                bundle_dir().join("install.sh").display(),
                cfg.release
            )));
        }
    }
    check_sysroot(&charon)?;
    Ok((charon, aeneas))
}
