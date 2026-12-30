use cargo_lawful::changes::changed_functions;
use cargo_lawful::config::{Config, PackageTable, PartTable, REDUCE, VERSION, package_cfg};
use cargo_lawful::reducing::{
    Reach, cached, candidates, compare, flattened, judge, static_verdict, tally, without,
};
use serde_json::json;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::{TempDir, tempdir};

const LAWS: &str = "demo::lawful::laws";
const BASE: &str = "pub struct Store;\n\nimpl Store {\n    /// Checks.\n    pub fn check(&self, x: u8) -> bool {\n        x < 3\n    }\n\n    pub fn decode(&self) -> u8 {\n        1\n    }\n\n    /// Old comment.\n    pub fn idle(&self) -> u8 {\n        7\n    }\n}\n\npub fn free() -> u8 {\n    1\n}\n";

fn head_source() -> String {
    let mut s = BASE
        .replace("x < 3", "x < 4")
        .replace("        1\n    }", "        2\n    }")
        .replace("Old comment", "New comment");
    s.push_str("\nimpl Store {\n    pub async fn put(&self) {}\n}\n");
    s
}

fn trace_row(law: &str, rust: &str, file: &str, start: usize, stop: usize) -> String {
    format!(
        "fn\t{law}\t{}\t{rust}\t{file}\t{start}\t{stop}\t\n",
        rust.replace("::", ".")
    )
}

struct ImpactWorkspace {
    _dir: TempDir,
    root: PathBuf,
    base: String,
}

impl ImpactWorkspace {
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
        ws.write("src/lib.rs", BASE);
        ws.write("src/lawful/laws.rs", "");
        ws.write(".gitignore", "target\n");
        ws.base = ws.commit("base");
        ws.write("src/lib.rs", &head_source());
        ws.write("src/lawful/laws.rs", "// changed\n");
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

    fn commit(&self, msg: &str) -> String {
        self.git(&["add", "-A"]);
        self.git(&[
            "-c",
            "user.name=a",
            "-c",
            "user.email=a@a",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            msg,
        ]);
        self.git(&["rev-parse", "HEAD"]).trim().to_string()
    }

    fn write(&self, rel: &str, content: &str) {
        let path = self.root.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, content).unwrap();
    }

    fn add_traces(&self) {
        let audit = self.root.join("target/lawful/audit");
        fs::create_dir_all(&audit).unwrap();
        fs::write(self.root.join("target/lawful/.cargo-lawful"), "").unwrap();
        fs::write(
            audit.join("demo.demo.lawful.laws.tsv"),
            format!(
                "{}{}",
                trace_row(
                    "matches",
                    &format!("{LAWS}::matches"),
                    "src/lawful/laws.rs",
                    1,
                    2
                ),
                trace_row("matches", "demo::{demo::Store}::check", "src/lib.rs", 4, 7),
            ),
        )
        .unwrap();
        fs::write(
            audit.join("links.tsv"),
            format!(
                "{LAWS}\tmatches\tcalls `Store::check`\n{LAWS}\tbinds\t`Store::check` proved (`matches`); `decode` MODEL ONLY\n"
            ),
        )
        .unwrap();
        self.write(
            "lawful.toml",
            &format!(
                "version = \"{VERSION}\"\n[[coverage.refinements]]\nmodule = \"{LAWS}\"\nlaw = \"matches\"\nmodel = \"demo::lawful::environment::rules::check\"\nfunction = \"Store::check\"\n"
            ),
        );
    }

    fn run_impact(&self, args: &[&str]) -> (i32, String) {
        let bin = env!("CARGO_BIN_EXE_cargo-lawful");
        let out = Command::new(bin)
            .arg("impact")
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
}

#[test]
fn impact_changed_functions_comment_only_and_async() {
    let ws = ImpactWorkspace::new();
    let out = ws.root.join("target/lawful");
    let report = changed_functions(&ws.root, &out, None, &ws.base, false).unwrap();
    assert_eq!(report["traces"], "none");
    assert_eq!(report["only_comments"], 1);
    assert_eq!(report["removed"], json!([]));
    assert_eq!(report["other_files"], json!(["src/lawful/laws.rs"]));

    let fns: Vec<(&str, Vec<u64>, bool)> = report["functions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| {
            let lines: Vec<u64> = f["lines"]
                .as_array()
                .unwrap()
                .iter()
                .map(|n| n.as_u64().unwrap())
                .collect();
            (
                f["function"].as_str().unwrap(),
                lines,
                f["is_async"].as_bool().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        fns,
        vec![
            ("Store::check", vec![4, 7], false),
            ("Store::decode", vec![9, 11], false),
            ("Store::put", vec![24, 24], true),
        ]
    );
}

#[test]
fn impact_traces_refinements_revisions_and_removed() {
    let ws = ImpactWorkspace::new();
    ws.add_traces();

    let (code, out) = ws.run_impact(&[&ws.base]);
    assert_eq!(code, 0, "{out}");
    let (reached, unreached) = out.split_once("Reached by no law").unwrap();
    assert!(reached.contains("3 production functions differ"), "{out}");
    assert!(reached.contains("(1 more only in comments)"), "{out}");
    assert!(reached.contains("functions are matched by name"), "{out}");
    assert!(reached.contains("Store::check  src/lib.rs:4-7"), "{out}");
    assert!(
        reached.contains(&format!("1 law of {LAWS} runs it: matches")),
        "{out}"
    );
    assert!(
        reached.contains("1 more rely on it through the refinement matches: binds"),
        "{out}"
    );
    assert!(
        unreached.contains("Store::decode  src/lib.rs:9-11"),
        "{out}"
    );
    assert!(
        unreached.contains("Store::put  src/lib.rs:24-24  async"),
        "{out}"
    );
    assert!(!out.contains("idle"), "{out}");
    assert!(!out.contains("free"), "{out}");

    // Between two revisions and from baseline with removed function.
    let head = ws.commit("head");
    ws.write("src/lib.rs", BASE);
    let (code, out) = ws.run_impact(&[&format!("{}..{head}", ws.base)]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("3 production functions differ"), "{out}");

    // Without baseline in lawful.toml, impact with no args asks for BASE.
    let (_, no_base_out) = ws.run_impact(&[]);
    assert!(no_base_out.contains("needs BASE"), "{no_base_out}");

    ws.write(
        "lawful.toml",
        &format!("version = \"{VERSION}\"\n[lint.diff]\nbaseline = \"{head}\"\n"),
    );
    let (code, out) = ws.run_impact(&[]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains(&format!(
            "2 production functions differ between {head} and the working tree"
        )),
        "{out}"
    );
    assert!(out.contains("(1 more only in comments)"), "{out}");
    assert!(
        out.contains(
            "No longer there (a law or a model that named one is out of date): Store::put of src/lib.rs"
        ),
        "{out}"
    );
}

fn reduce_pcfg() -> Config {
    Config {
        charon: [
            "--opaque=dep::Handle",
            "--include=core::option::_::map",
            "--include=core::option::_::zip",
            "--inline=demo::Scheme::check",
            "--include=demo_store::get",
            "--mir=elaborated",
            "--frobnicate",
        ]
        .into_iter()
        .map(String::from)
        .collect(),
        aeneas: [
            "-abstract-externals",
            "demo_store::tree::_::verify",
            "-abstract-externals",
            "dep::log",
        ]
        .into_iter()
        .map(String::from)
        .collect(),
        silence: true,
        ..Default::default()
    }
}

#[test]
fn reduce_candidates_static_verdict_without_and_flattened() {
    let dir = tempdir().unwrap();
    let trace_path = dir.path().join("trace.tsv");
    fs::write(
        &trace_path,
        [
            "fn\tholds\tdemo.lawful.laws.holds\tdemo::lawful::laws::holds\tsrc/lawful/laws.rs\t1\t2\t",
            "fn\tholds\tdemo.core.option.Option.map\tcore::option::{core::option::Option<T>}::map\t/rustc/option.rs\t1\t2\t",
            "external\tholds\tdemo.Externals\ttree_Proof_verify\tdemo_store::tree::{demo_store::tree::Proof<D>}::verify",
            "opaque_type\tholds\tdemo.dep.Handle\tdep::Handle\t/cargo/dep.rs\t1\t1",
            "opaque_type\tholds\tdemo.dep.Lock\tdep::Lock<T>\t/cargo/dep.rs\t2\t2",
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    let workspace: HashSet<String> = ["demo", "demo_store"]
        .into_iter()
        .map(String::from)
        .collect();
    let pcfg = reduce_pcfg();
    let abstracted = vec![
        "demo_store::tree::_::verify".to_string(),
        "dep::log".to_string(),
    ];
    let reach = Reach::new(
        &[json!({"path": trace_path.to_string_lossy()})],
        &abstracted,
    )
    .unwrap();
    let why = BTreeMap::from([(
        "--opaque=dep::Lock".to_string(),
        "Aeneas reads its fields".to_string(),
    )]);
    let (found, _) = candidates(
        &pcfg,
        &["--opaque=dep::Lock".to_string()],
        &why,
        &reach,
        &workspace,
    );
    let by_opt: HashMap<&str, &cargo_lawful::reducing::Candidate> =
        found.iter().map(|c| (c.option.as_str(), c)).collect();

    let tiers: BTreeMap<&str, &str> = by_opt.iter().map(|(&o, c)| (o, c.tier.as_str())).collect();
    assert_eq!(
        tiers,
        BTreeMap::from([
            ("-abstract-externals demo_store::tree::_::verify", "target"),
            ("-abstract-externals dep::log", "dependency"),
            ("silence-tracing = true", "dependency"),
            ("--include=core::option::_::map", "std"),
            ("--include=core::option::_::zip", "std"),
            ("--inline=demo::Scheme::check", "target"),
            ("--frobnicate", "target"),
            ("--opaque=dep::Handle", "dependency"),
            ("--opaque=dep::Lock", "dependency"),
        ])
    );

    let verdicts: BTreeMap<&str, Option<&str>> = by_opt
        .iter()
        .map(|(&o, c)| (o, static_verdict(c, &reach).map(|(v, _, _)| v)))
        .collect();
    assert_eq!(
        verdicts,
        BTreeMap::from([
            ("-abstract-externals demo_store::tree::_::verify", None),
            ("-abstract-externals dep::log", Some("dead")),
            ("silence-tracing = true", None),
            ("--include=core::option::_::map", Some("needed")),
            ("--include=core::option::_::zip", None),
            ("--inline=demo::Scheme::check", None),
            ("--frobnicate", Some("needed")),
            ("--opaque=dep::Handle", None),
            ("--opaque=dep::Lock", Some("blocked")),
        ])
    );
    let (_, reason, _) = static_verdict(by_opt["--opaque=dep::Lock"], &reach).unwrap();
    assert!(reason.contains("Aeneas reads its fields"), "{reason}");

    // without()
    let (charon, aeneas, silent) = without(
        &pcfg,
        by_opt["-abstract-externals demo_store::tree::_::verify"],
        &["demo_store::hash".to_string()],
    );
    assert_eq!(aeneas, vec!["-abstract-externals", "dep::log"]);
    assert_eq!(
        &charon[charon.len() - 2..],
        &[
            "--include=demo_store::tree::_::verify".to_string(),
            "--include=demo_store::hash".to_string(),
        ]
    );
    assert!(silent);

    let (charon, aeneas, silent) = without(&pcfg, by_opt["silence-tracing = true"], &[]);
    assert_eq!(charon, pcfg.charon);
    assert_eq!(aeneas, pcfg.aeneas);
    assert!(!silent);

    let (charon, _, _) = without(&pcfg, by_opt["--inline=demo::Scheme::check"], &[]);
    assert!(!charon.contains(&"--inline=demo::Scheme::check".to_string()));

    // flattened()
    let mut cfg = Config {
        charon: vec!["--a".into()],
        ..Default::default()
    };
    let mut parts = BTreeMap::new();
    parts.insert(
        "tree".into(),
        PartTable {
            bindings: BTreeMap::new(),
            laws: vec!["tree::laws".into()],
            charon: vec!["--c".into()],
            aeneas: vec![],
        },
    );
    cfg.package.insert(
        "demo".into(),
        PackageTable {
            charon: vec!["--b".into()],
            part: parts,
            ..Default::default()
        },
    );
    cfg.package.insert(
        "other".into(),
        PackageTable {
            charon: vec!["--d".into()],
            ..Default::default()
        },
    );
    for name in ["demo", "demo.tree"] {
        let other = flattened(&cfg, name, vec!["--x".into()], vec!["-y".into()], true);
        let found = package_cfg(&other, &format!("{name}{REDUCE}"));
        assert_eq!(found.charon, vec!["--x"]);
        assert_eq!(found.aeneas, vec!["-y"]);
        assert!(found.silence);
        assert_eq!(package_cfg(&other, "other").charon, vec!["--d"]);
    }
}

fn write_gen(out: &Path, name: &str, funs: &[(&str, &str)], external: &[&str]) {
    let target = out.join("gen").join(name);
    fs::create_dir_all(&target).unwrap();
    fs::write(target.join("Types.lean"), "import Demo\n").unwrap();
    let funs_text: String = funs
        .iter()
        .map(|(path, body)| format!("/-- [{path}]:\n    Source: 'a.rs' -/\ndef {body}\n\n"))
        .collect();
    fs::write(target.join("Funs.lean"), funs_text).unwrap();
    let ext_text: String = external
        .iter()
        .enumerate()
        .map(|(i, path)| {
            format!("/-- [{path}]:\n    Source: 'b.rs' -/\nnoncomputable opaque f{i} : Nat\n\n")
        })
        .collect();
    fs::write(target.join("FunsExternal.lean"), ext_text).unwrap();
}

#[test]
fn reduce_compare_judge_tally_and_cached() {
    let dir = tempdir().unwrap();
    let out = dir.path();
    let entry = json!({"package": "demo", "lib": "Demo"});

    write_gen(
        out,
        "demo",
        &[
            ("demo::check", "check := verify"),
            ("demo::other", "other := 1"),
            ("demo::gone", "gone := 3"),
        ],
        &["dep::log"],
    );
    write_gen(
        out,
        "demo@reduce",
        &[
            ("demo::check", "check := tree.verify"),
            ("demo::other", "other := 1"),
            (
                "demo_store::tree::{demo_store::tree::Proof<D>}::verify",
                "tree.verify := 2",
            ),
        ],
        &[
            "dep::log",
            "alloc::string::{impl alloc::string::ToString for T}::to_string",
            "demo_store::hash",
            "dep::fmt::{impl core::fmt::Display for dep::D}::fmt",
        ],
    );

    let removed = HashSet::from(["demo_store::tree::_::verify".to_string()]);
    let opaque = vec!["{impl core::fmt::Display for _}".to_string()];
    let repairs = vec![
        "--opaque=demo::lost".to_string(),
        "--include=dep::Thing".to_string(),
    ];
    let workspace = HashSet::from(["demo".to_string(), "demo_store".to_string()]);

    let (same, changed, gained, introduced) =
        compare(out, &entry, &removed, &opaque, &repairs, &workspace);
    assert!(!same);
    assert_eq!(
        changed,
        vec![
            "demo::check".to_string(),
            "demo_store::tree::{demo_store::tree::Proof<D>}::verify".to_string(),
        ]
    );
    assert_eq!(gained, 1);
    let intro_map: BTreeMap<String, String> = introduced.into_iter().collect();
    assert_eq!(
        intro_map,
        BTreeMap::from([
            (
                "alloc::string::{impl alloc::string::ToString for T}::to_string".to_string(),
                "std".to_string(),
            ),
            ("demo_store::hash".to_string(), "target".to_string()),
            (
                "dep::fmt::{impl core::fmt::Display for dep::D}::fmt".to_string(),
                "held".to_string(),
            ),
            ("demo::gone".to_string(), "target".to_string()),
            ("demo::lost".to_string(), "target".to_string()),
        ])
    );

    // judge()
    let pair = |t: &str| ("a".to_string(), t.to_string());
    assert_eq!(judge("target", &[]), "positive");
    assert_eq!(
        judge("target", &[pair("std"), pair("dependency"), pair("held")]),
        "positive"
    );
    assert_eq!(judge("target", &[pair("std"), pair("target")]), "neutral");
    assert_eq!(judge("dependency", &[pair("target")]), "negative");
    assert_eq!(judge("std", &[pair("std")]), "neutral");
    assert_eq!(judge("std", &[pair("held")]), "positive");

    // tally()
    let rows = vec![
        json!({"entry": "demo", "tier": "target", "verdict": "positive", "introduced": [["alloc::to_string", "std"], ["dep::fmt", "held"]]}),
        json!({"entry": "demo", "tier": "target", "verdict": "positive", "introduced": [["alloc::to_string", "std"]]}),
        json!({"entry": "demo", "tier": "target", "verdict": "neutral", "introduced": [["demo::hash", "target"]]}),
        json!({"entry": "demo", "tier": "std", "verdict": "dead"}),
        json!({"entry": "demo", "tier": "dependency", "verdict": "blocked"}),
    ];
    let t = tally(&rows);
    assert_eq!(t["target"], [3, 1]);
    assert_eq!(t["dependency"], [1, 1]);
    assert_eq!(t["std"], [1, 1]);

    // cached()
    let mut calls = 0usize;
    let first = cached(out, "key", || {
        calls += 1;
        Ok(json!({"verdict": "positive"}))
    })
    .unwrap();
    let again = cached(out, "key", || {
        calls += 1;
        Ok(json!({"verdict": "negative"}))
    })
    .unwrap();
    assert_eq!(first["verdict"], "positive");
    assert_eq!(again["verdict"], "positive");
    assert_eq!(again["cached"], true);
    assert_eq!(calls, 1);
}
