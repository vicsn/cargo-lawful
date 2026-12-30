use cargo_lawful::config::VERSION;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::{TempDir, tempdir};

const GATE: &str = "#[cfg(any(test, lawful))]\nmod lawful;\n";
const PRODUCTION: &str = "pub fn f() -> u8 {\n    1\n}\n";
const LAWFUL_RS: &str = "#![cfg_attr(lawful, allow(dead_code))]\n#[path = \"lawful/laws.rs\"]\nmod laws;\n#[path = \"lawful/environment.rs\"]\nmod environment;\n";

struct Workspace {
    _dir: TempDir,
    root: PathBuf,
    base: String,
}

impl Workspace {
    fn new() -> Self {
        let dir = tempdir().unwrap();
        let root = fs::canonicalize(dir.path()).unwrap();
        let mut ws = Self {
            _dir: dir,
            root,
            base: String::new(),
        };
        ws.git(&["init", "-q"]);
        ws.write(
            "Cargo.toml",
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[workspace]\n",
        );
        ws.write(
            "Cargo.lock",
            "version = 4\n\n[[package]]\nname = \"demo\"\nversion = \"0.1.0\"\n",
        );
        ws.write("src/lib.rs", PRODUCTION);
        ws.write("src/lawful.rs", LAWFUL_RS);
        ws.write(
            "src/lawful/laws.rs",
            "#[path = \"laws/inputs.rs\"]\nmod inputs;\n",
        );
        ws.write("src/lawful/laws/inputs.rs", "");
        ws.write("src/lawful/environment.rs", "");
        ws.write("src/lawful/README.md", "");
        ws.git(&["add", "-A"]);
        ws.git(&[
            "-c",
            "user.name=a",
            "-c",
            "user.email=a@a",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "baseline",
        ]);
        ws.base = ws.git(&["rev-parse", "HEAD"]).trim().to_string();
        ws.write("src/lib.rs", &format!("{PRODUCTION}{GATE}"));
        ws.configure("", "");
        ws
    }

    fn git(&self, args: &[&str]) -> String {
        let out = Command::new("git")
            .args(args)
            .current_dir(&self.root)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_SYSTEM", "/dev/null")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    }

    fn write(&self, rel: &str, content: &str) {
        let path = self.root.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, content).unwrap();
    }

    fn configure(&self, diff: &str, package: &str) {
        self.write(
            "lawful.toml",
            &format!(
                "version = \"{VERSION}\"\n{package}\n[lint.diff]\nbaseline = \"{}\"\n{diff}\n",
                self.base
            ),
        );
    }

    fn lint(&self, args: &[&str]) -> (i32, String) {
        let bin = env!("CARGO_BIN_EXE_cargo-lawful");
        let out = Command::new(bin)
            .arg("lint")
            .args(args)
            .current_dir(&self.root)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_SYSTEM", "/dev/null")
            .output()
            .unwrap();
        let code = out.status.code().unwrap_or(-1);
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        (code, combined)
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.root.join(rel)
    }
}

#[test]
fn layout_valid_module_passes() {
    let ws = Workspace::new();
    let (code, out) = ws.lint(&["layout"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("1 lawful modules follow the layout"), "{out}");
}

#[test]
fn layout_checks_all_eight_rules() {
    let ws = Workspace::new();
    let opaque = "[package.demo]\naeneas = [\"-abstract-externals\", \"demo::f\"]\n";
    let without_allow = LAWFUL_RS.split_once('\n').unwrap().1;
    let cases = [
        ("src/other/lawful/laws.rs", "", "no lawful.rs beside it"),
        ("src/other/lawful.rs", "", "no lawful/ directory beside it"),
        ("src/lawful/proofs.rs", "", "not a role"),
        (
            "src/lawful/attacker.rs",
            "",
            "the attacker belongs in laws/attacker.rs",
        ),
        (
            "src/lawful/environment_model.rs",
            "",
            "move it to environment/model.rs",
        ),
        (
            "src/lawful/environment/model.rs",
            "",
            "not declared by src/lawful/environment.rs",
        ),
        (
            "src/lawful/environment.rs",
            "mod model;\n",
            "declares mod model but has no environment/",
        ),
        (
            "src/lawful/laws.rs",
            "mod inputs;\n",
            "needs #[path = \"laws/inputs.rs\"]",
        ),
        ("src/lawful/laws/mod.rs", "", "not mod.rs"),
        ("src/lawful/laws/Terms.rs", "", "not snake_case"),
        (
            "src/lib.rs",
            "#[cfg(feature = \"fuzz\")]\nmod lawful;\n",
            "does not name lawful",
        ),
        ("src/lawful.rs", without_allow, "needs #![cfg_attr(lawful"),
        (
            "lawful.toml",
            &format!("version = \"{VERSION}\"\n{opaque}"),
            "no comment states the Assumption",
        ),
    ];

    for (rel, content, expected) in cases {
        let path = ws.path(rel);
        let before = fs::read_to_string(&path).ok();
        ws.write(rel, content);
        let (code, out) = ws.lint(&["layout"]);
        assert_eq!(code, 1, "expected failure for {rel} ({expected}):\n{out}");
        assert!(
            out.contains(expected),
            "expected '{expected}' for {rel}, got:\n{out}"
        );
        match before {
            Some(prev) => fs::write(&path, prev).unwrap(),
            None => {
                fs::remove_file(&path).unwrap();
                cleanup_empty_parents(path.parent().unwrap(), &ws.root);
            }
        }
    }

    let (code, out) = ws.lint(&["layout"]);
    assert_eq!(code, 0, "{out}");
}

fn cleanup_empty_parents(mut dir: &Path, stop: &Path) {
    while dir != stop {
        if fs::read_dir(dir)
            .map(|mut d| d.next().is_none())
            .unwrap_or(false)
        {
            let _ = fs::remove_dir(dir);
            match dir.parent() {
                Some(p) => dir = p,
                None => break,
            }
        } else {
            break;
        }
    }
}

#[test]
fn diff_gated_items_are_no_change() {
    let ws = Workspace::new();
    let (code, out) = ws.lint(&["diff"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("scanned 1 crates (1 production files)"),
        "{out}"
    );
}

#[test]
fn diff_production_and_visibility_changes_and_report() {
    let ws = Workspace::new();
    ws.write(
        "src/lib.rs",
        &format!("{PRODUCTION}{GATE}").replace('1', "2"),
    );
    let (code, out) = ws.lint(&["diff"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("src/lib.rs: production change"), "{out}");

    let (code_rep, out_rep) = ws.lint(&["diff", "--report"]);
    assert_eq!(code_rep, 0, "{out_rep}");

    ws.write("src/lib.rs", &PRODUCTION.replace("pub ", ""));
    let (code_vis, out_vis) = ws.lint(&["diff"]);
    assert_eq!(code_vis, 1, "{out_vis}");
    assert!(
        out_vis.contains("src/lib.rs: visibility change"),
        "{out_vis}"
    );
}

#[test]
fn diff_ignored_features() {
    let ws = Workspace::new();
    ws.write(
        "src/lib.rs",
        &format!("{PRODUCTION}#[cfg(feature = \"fuzz\")]\npub fn g() {{}}\n"),
    );
    assert_eq!(ws.lint(&["diff"]).0, 1);
    ws.configure("ignored-features = [\"fuzz\"]", "");
    let (code, out) = ws.lint(&["diff"]);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn diff_exemptions_are_a_ratchet() {
    let ws = Workspace::new();
    for (exemption, name) in [
        ("exempt-crates = [\".\"]", "."),
        ("exempt-files = [\"src/lib.rs\"]", "src/lib.rs"),
    ] {
        ws.configure(exemption, "");
        ws.write("src/lib.rs", &PRODUCTION.replace('1', "2"));
        let (code, out) = ws.lint(&["diff"]);
        assert_eq!(code, 0, "{out}");

        ws.write("src/lib.rs", PRODUCTION);
        let (code, out) = ws.lint(&["diff"]);
        assert_eq!(code, 1, "{out}");
        assert!(
            out.contains(&format!("STALE: {name} matches the baseline")),
            "{out}"
        );
    }
}

#[test]
fn diff_pr_changes_are_no_violation() {
    let ws = Workspace::new();
    let changed = PRODUCTION.replace('1', "2");
    ws.write("src/lib.rs", &changed);
    ws.git(&["add", "-A"]);
    ws.git(&[
        "-c",
        "user.name=a",
        "-c",
        "user.email=a@a",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-qm",
        "the pull request",
    ]);
    let request = ws.git(&["rev-parse", "HEAD"]).trim().to_string();
    ws.write("src/lib.rs", &format!("{changed}{GATE}"));
    assert_eq!(ws.lint(&["diff"]).0, 1);

    let range = format!("{}..{request}", ws.base);
    for rev in [request.as_str(), range.as_str()] {
        let (code, out) = ws.lint(&["diff", "--pr", rev]);
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("0 crates differ"), "{out}");
    }

    // Extra production change still fails.
    ws.write(
        "src/lib.rs",
        &format!("{}{GATE}", changed.replace("u8", "u16")),
    );
    let (code, out) = ws.lint(&["diff", "--pr", &request]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("src/lib.rs: production change"), "{out}");

    // Leaving out the PR change also fails.
    ws.write("src/lib.rs", &format!("{PRODUCTION}{GATE}"));
    assert_eq!(ws.lint(&["diff", "--pr", &request]).0, 1);

    // --pr on layout fails.
    let (code, out) = ws.lint(&["layout", "--pr", &request]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("--pr is an option of lint diff"), "{out}");
}

#[test]
fn diff_pr_that_does_not_apply_and_unknown_baseline() {
    let mut ws = Workspace::new();
    ws.write("src/lib.rs", &PRODUCTION.replace('1', "2"));
    ws.git(&["add", "-A"]);
    ws.git(&[
        "-c",
        "user.name=a",
        "-c",
        "user.email=a@a",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-qm",
        "upstream",
    ]);
    ws.write("src/lib.rs", &PRODUCTION.replace('1', "3"));
    ws.git(&["add", "-A"]);
    ws.git(&[
        "-c",
        "user.name=a",
        "-c",
        "user.email=a@a",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-qm",
        "the pull request",
    ]);
    let (code, out) = ws.lint(&["diff", "--pr", "HEAD"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("do not apply to the baseline"), "{out}");

    ws.base = "0".repeat(40);
    ws.configure("", "");
    let (code, out) = ws.lint(&["diff"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("is not in this clone"), "{out}");
}

#[test]
fn lint_command_runs_configured_linters() {
    let ws = Workspace::new();
    ws.write(
        "src/lib.rs",
        &format!("{PRODUCTION}{GATE}").replace('1', "2"),
    );
    ws.write("src/lawful/proofs.rs", "");
    let (code, out) = ws.lint(&[]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("lint layout diff failed"), "{out}");

    fs::remove_file(ws.path("src/lawful/proofs.rs")).unwrap();
    ws.write("lawful.toml", &format!("version = \"{VERSION}\"\n"));
    let (code, out) = ws.lint(&[]);
    assert_eq!(code, 0, "{out}");

    let (code, out) = ws.lint(&["diff"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("needs a table [lint.diff]"), "{out}");

    let (code, out) = ws.lint(&["spelling"]);
    assert_ne!(code, 0, "{out}");
}
