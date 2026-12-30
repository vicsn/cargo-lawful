//! `cargo lawful lint`: the layout of lawful modules and the diff of production with a baseline.

use crate::config::{CONFIG, Config, LINTERS};
use crate::error::{LawfulError, Result};
use crate::lint::diff::{DiffOptions, run_diff};
use crate::lint::layout;
use crate::term::status_color;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

struct RemoveOnDrop(PathBuf);

impl Drop for RemoveOnDrop {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// The tree of the baseline after the changes of a pull request: of the commit `pr`, or of the
/// range `A..B`. Production must then be that of this tree, so the only changes of production are
/// those of the pull request.
pub fn baseline_with(root: &Path, out: &Path, baseline: &str, pr: &str) -> Result<String> {
    let (first, last) = match pr.split_once("..") {
        Some((f, l)) => (f.to_string(), l.to_string()),
        None => (format!("{pr}^"), pr.to_string()),
    };

    let top_out = Command::new("git")
        .args(["rev-parse", "--show-toplevel"])
        .current_dir(root)
        .output()?;
    if !top_out.status.success() {
        return Err(LawfulError::msg(format!(
            "git rev-parse --show-toplevel: {}",
            String::from_utf8_lossy(&top_out.stderr).trim()
        )));
    }
    let top = PathBuf::from(String::from_utf8_lossy(&top_out.stdout).trim());

    let index = out.join("lint-pr.index");
    let _ = fs::remove_file(&index);
    let _guard = RemoveOnDrop(index.clone());

    let git = |args: &[&str], stdin_bytes: Option<&[u8]>| -> Result<Vec<u8>> {
        let mut cmd = Command::new("git");
        cmd.args(args)
            .current_dir(&top)
            .env("GIT_INDEX_FILE", &index)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if stdin_bytes.is_some() {
            cmd.stdin(Stdio::piped());
        }
        let mut child = cmd.spawn()?;
        if let Some(bytes) = stdin_bytes
            && let Some(mut stdin) = child.stdin.take()
        {
            stdin.write_all(bytes)?;
        }
        let output = child.wait_with_output()?;
        if !output.status.success() {
            return Err(LawfulError::msg(format!(
                "git {}: {}",
                args.join(" "),
                String::from_utf8_lossy(&output.stderr).trim()
            )));
        }
        Ok(output.stdout)
    };

    git(&["read-tree", baseline], None)?;
    let patch = git(
        &[
            "diff",
            "--binary",
            "--no-renames",
            "--no-ext-diff",
            &first,
            &last,
        ],
        None,
    )?;
    if patch.iter().all(|b| b.is_ascii_whitespace()) {
        return Err(LawfulError::msg(format!(
            "--pr {pr}: the pull request changes nothing"
        )));
    }
    match git(
        &["apply", "--cached", "--3way", "--whitespace=nowarn", "-"],
        Some(&patch),
    ) {
        Ok(_) => {
            let tree = git(&["write-tree"], None)?;
            Ok(String::from_utf8_lossy(&tree).trim().to_string())
        }
        Err(error) => Err(LawfulError::msg(format!(
            "the changes of {pr} do not apply to the baseline {baseline}: merge upstream and set the baseline to it instead ({error})"
        ))),
    }
}

/// Run the linters, all that `lawful.toml` configures by default. They read the source alone:
/// neither an extraction nor proofs.
pub fn lint(
    root: &Path,
    out: &Path,
    cfg: &Config,
    linters: &[String],
    report: bool,
    pr: Option<&str>,
) -> Result<()> {
    let diff = cfg.lint.diff.as_ref();
    let has_diff = linters.iter().any(|l| l == "diff");
    if has_diff && diff.is_none() {
        return Err(LawfulError::msg(format!(
            "lint diff needs a table [lint.diff] with a baseline in {CONFIG}"
        )));
    }
    if pr.is_some() && !linters.is_empty() && !has_diff {
        return Err(LawfulError::msg("--pr is an option of lint diff"));
    }

    let selected: Vec<&str> = if linters.is_empty() {
        LINTERS
            .iter()
            .copied()
            .filter(|&name| name != "diff" || diff.is_some())
            .collect()
    } else {
        linters.iter().map(String::as_str).collect()
    };

    let mut failures: Vec<&str> = Vec::new();
    for linter in selected {
        let ok = if linter == "layout" {
            match layout::run(root) {
                Ok(passed) => passed,
                Err(err) => {
                    eprintln!("error: {err}");
                    false
                }
            }
        } else {
            let diff_cfg = diff.ok_or_else(|| {
                LawfulError::msg(format!(
                    "lint diff needs a table [lint.diff] with a baseline in {CONFIG}"
                ))
            })?;
            let base = match pr {
                Some(pr_spec) => baseline_with(root, out, &diff_cfg.baseline, pr_spec)?,
                None => diff_cfg.baseline.clone(),
            };
            let options = DiffOptions {
                base,
                report,
                ignored_features: diff_cfg.ignored_features.clone(),
                exempt_crates: diff_cfg.exempt_crates.iter().cloned().collect(),
                exempt_files: diff_cfg.exempt_files.iter().cloned().collect(),
            };
            match run_diff(root, &options) {
                Ok(passed) => passed,
                Err(err) => {
                    eprintln!("error: {err}");
                    false
                }
            }
        };
        status_color(
            if ok { "Passed" } else { "Failed" },
            &format!("lint {linter}"),
            if ok { "1;32" } else { "1;31" },
        );
        if !ok {
            failures.push(linter);
        }
    }

    if !failures.is_empty() {
        return Err(LawfulError::msg(format!(
            "lint {} failed",
            failures.join(" ")
        )));
    }
    Ok(())
}
