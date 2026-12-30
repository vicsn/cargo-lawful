use cargo_lawful::audit::links::{
    FunctionNode, PublicCrate, frontier, link, models_run, read_policy,
};
use cargo_lawful::audit::report::{analyze, render_markdown, write_report};
use cargo_lawful::audit::reverse::{best, entrypoints, norm, run_reverse};
use cargo_lawful::audit::roles::{is_lawful, repo_path, role};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

const TARGET: &str = "demo::lawful::laws";
const RULES: &str = "demo::lawful::environment::rules::";
const LAWS: &str = "src/lawful/laws.rs";
const RULES_RS: &str = "src/lawful/environment/rules.rs";

#[test]
fn roles_classification_and_repo_path() {
    assert!(is_lawful("src/lawful.rs"));
    assert!(is_lawful("crate/src/lawful/laws.rs"));
    assert!(!is_lawful("src/lib.rs"));

    assert_eq!(role("src/lawful/laws.rs"), "statement");
    assert_eq!(role("src/lawful/laws/inputs.rs"), "statement");
    assert_eq!(role("src/lawful/laws/attacker.rs"), "attacker");
    assert_eq!(role("src/lawful/laws/attacker/net.rs"), "attacker");
    assert_eq!(role("src/lawful/environment.rs"), "model");
    assert_eq!(role("src/lawful/environment/model.rs"), "model");
    assert_eq!(role("src/lawful/environment/harness.rs"), "harness");
    assert_eq!(role("src/lawful/environment/extract.rs"), "extract");
    assert_eq!(role("src/lawful/misc.rs"), "other");

    assert_eq!(
        repo_path(TARGET, "src/./lawful/../lib.rs"),
        Some("src/lib.rs".to_string())
    );
    assert_eq!(repo_path(TARGET, "../outside.rs"), None);
    assert_eq!(repo_path(TARGET, "/abs/path.rs"), None);
}

#[test]
fn links_frontier_models_run_link_and_read_policy() {
    let mut reached = HashMap::new();
    reached.insert(
        "law".into(),
        FunctionNode {
            rust: "demo::lawful::laws::law".into(),
            path: Some("src/lawful/laws.rs".into()),
            lo: 1,
            hi: 5,
            calls: vec!["harness".into(), "model_fn".into()],
        },
    );
    reached.insert(
        "harness".into(),
        FunctionNode {
            rust: "demo::lawful::environment::harness::run".into(),
            path: Some("src/lawful/environment/harness.rs".into()),
            lo: 1,
            hi: 5,
            calls: vec!["prod".into()],
        },
    );
    reached.insert(
        "model_fn".into(),
        FunctionNode {
            rust: "demo::lawful::environment::model::step<T>".into(),
            path: Some("src/lawful/environment/model.rs".into()),
            lo: 1,
            hi: 5,
            calls: vec!["model_inner".into(), "hidden_prod".into()],
        },
    );
    reached.insert(
        "model_inner".into(),
        FunctionNode {
            rust: "demo::lawful::environment::model::inner".into(),
            path: Some("src/lawful/environment/model.rs".into()),
            lo: 6,
            hi: 10,
            calls: vec![],
        },
    );
    reached.insert(
        "prod".into(),
        FunctionNode {
            rust: "demo::prod".into(),
            path: Some("src/lib.rs".into()),
            lo: 1,
            hi: 5,
            calls: vec![],
        },
    );
    reached.insert(
        "hidden_prod".into(),
        FunctionNode {
            rust: "demo::hidden".into(),
            path: Some("src/lib.rs".into()),
            lo: 10,
            hi: 12,
            calls: vec![],
        },
    );

    // frontier walks through statement/harness, stops at model (assumption) and production.
    let f = frontier("law", &reached);
    let f_names: Vec<&str> = f.iter().map(|n| n.rust.as_str()).collect();
    assert_eq!(f_names, vec!["demo::prod"]);

    // models_run stops at proved model function, continues through unproved ones.
    let known_proved = HashMap::from([
        ("demo::lawful::environment::model::step".to_string(), true),
        ("demo::lawful::environment::model::inner".to_string(), false),
    ]);
    assert_eq!(
        models_run("law", &reached, &known_proved),
        BTreeSet::from(["demo::lawful::environment::model::step".to_string()])
    );

    let known_unproved = HashMap::from([
        ("demo::lawful::environment::model::step".to_string(), false),
        ("demo::lawful::environment::model::inner".to_string(), false),
    ]);
    assert_eq!(
        models_run("law", &reached, &known_unproved),
        BTreeSet::from([
            "demo::lawful::environment::model::inner".to_string(),
            "demo::lawful::environment::model::step".to_string(),
        ])
    );

    // link formatting.
    let direct = BTreeSet::from(["check".to_string()]);
    let mut proved = BTreeMap::new();
    proved.insert(
        "verify".to_string(),
        BTreeSet::from(["matches".to_string()]),
    );
    let unlinked = BTreeSet::from(["demo::rules::decode".to_string()]);
    assert_eq!(
        link(&direct, &proved, &unlinked, Some("why")),
        "calls `check`; `verify` proved (`matches`); `decode` MODEL ONLY; no proved link (why)"
    );

    // PublicCrate::find with trait impl fallback.
    let doc = json!({
        "root": 0,
        "index": {
            "0": {"crate_id": 0, "name": "demo", "inner": {"module": {"items": [1]}}, "span": null},
            "1": {"crate_id": 0, "name": "Switch", "inner": {"struct": {}}, "span": null},
        },
        "paths": {
            "1": {"crate_id": 0, "kind": "struct", "path": ["demo", "Switch"]},
            "2": {"crate_id": 1, "kind": "trait", "path": ["parent", "LawfulToggle"]},
        }
    });
    let pub_crate = PublicCrate::new(&doc);
    let impl_node = FunctionNode {
        rust: "demo::{impl parent::LawfulToggle for demo::Switch}::toggle".into(),
        path: Some("src/private.rs".into()),
        lo: 1,
        hi: 3,
        calls: vec![],
    };
    assert_eq!(
        pub_crate.find(&impl_node),
        Some("<demo::Switch as parent::LawfulToggle>::toggle".to_string())
    );

    // read_policy parses exceptions, models, refinements and rejects duplicates.
    let dir = tempdir().unwrap();
    let cfg_path = dir.path().join("lawful.toml");
    fs::write(
        &cfg_path,
        format!(
            "[[coverage.exceptions]]\nmodule = \"{TARGET}\"\nlaws = [\"a\"]\nreason = \"r\"\n[[coverage.models]]\nmodule = \"{TARGET}\"\nunlinked = [\"m1\"]\nhelpers = [\"h1\"]\n[[coverage.refinements]]\nmodule = \"{TARGET}\"\nlaw = \"l\"\nmodel = \"m\"\nfunction = \"f\"\n"
        ),
    )
    .unwrap();
    let policy = read_policy(&cfg_path).unwrap();
    assert_eq!(
        policy.exceptions.get(&(TARGET.into(), "a".into())),
        Some(&"r".to_string())
    );
    assert_eq!(
        policy.models.get(&(TARGET.into(), "m1".into())),
        Some(&"-".to_string())
    );
    assert_eq!(
        policy.models.get(&(TARGET.into(), "h1".into())),
        Some(&"helper".to_string())
    );
    assert_eq!(policy.refinements.len(), 1);

    fs::write(
        &cfg_path,
        format!(
            "[[coverage.exceptions]]\nmodule = \"{TARGET}\"\nlaws = [\"a\", \"a\"]\nreason = \"r\"\n"
        ),
    )
    .unwrap();
    assert!(
        read_policy(&cfg_path)
            .unwrap_err()
            .to_string()
            .contains("listed twice")
    );
}

fn demo_rustdoc() -> Value {
    json!({
        "root": 0,
        "index": {
            "0": {"crate_id": 0, "name": "demo", "inner": {"module": {"items": [1, 2, 3]}}, "span": null},
            "1": {"crate_id": 0, "name": "check", "inner": {"function": {}}, "span": {"filename": "src/lib.rs", "begin": [1, 0], "end": [1, 9]}},
            "2": {"crate_id": 0, "name": "encode", "inner": {"function": {}}, "span": {"filename": "src/lib.rs", "begin": [2, 0], "end": [2, 9]}},
            "3": {"crate_id": 0, "name": "decode", "inner": {"function": {}}, "span": {"filename": "src/lib.rs", "begin": [3, 0], "end": [3, 9]}},
        },
        "paths": {}
    })
}

fn build_trace(calls: &BTreeMap<&str, Vec<&str>>) -> String {
    let mut rows = Vec::new();
    for &law in calls.keys().filter(|k| !k.contains("::")) {
        let mut seen = Vec::new();
        let mut stack = vec![law];
        while let Some(func) = stack.pop() {
            if seen.contains(&func) {
                continue;
            }
            seen.push(func);
            if let Some(callees) = calls.get(func) {
                stack.extend(callees.iter().copied());
            }
        }
        for func in seen {
            let (rust, file) = if let Some(rest) = func.strip_prefix("rules::") {
                (format!("{RULES}{rest}"), RULES_RS)
            } else if func == "check" {
                (format!("demo::{func}"), "src/lib.rs")
            } else {
                (format!("{TARGET}::{func}"), LAWS)
            };
            let callees = calls.get(func).map(|v| v.join(" ")).unwrap_or_default();
            rows.push(format!(
                "fn\t{law}\t{func}\t{rust}\t{file}\t1\t1\t{callees}"
            ));
        }
    }
    rows.join("\n") + "\n"
}

fn run_links_report(
    root: &Path,
    calls: &BTreeMap<&str, Vec<&str>>,
    excused: &[&str],
    unlinked: &[&str],
    helpers: &[&str],
) -> BTreeMap<String, String> {
    let unlinked_full: Vec<String> = unlinked.iter().map(|m| format!("{RULES}{m}")).collect();
    let helpers_full: Vec<String> = helpers.iter().map(|m| format!("{RULES}{m}")).collect();
    fs::write(
        root.join("lawful.toml"),
        format!(
            "[[coverage.exceptions]]\nmodule = \"{TARGET}\"\nlaws = {}\nreason = \"the reason\"\n[[coverage.refinements]]\nmodule = \"{TARGET}\"\nlaw = \"matches\"\nmodel = \"{RULES}check\"\nfunction = \"check\"\n[[coverage.models]]\nmodule = \"{TARGET}\"\nunlinked = {}\nhelpers = {}\n",
            serde_json::to_string(excused).unwrap(),
            serde_json::to_string(&unlinked_full).unwrap(),
            serde_json::to_string(&helpers_full).unwrap(),
        ),
    )
    .unwrap();
    fs::write(root.join("trace.tsv"), build_trace(calls)).unwrap();
    let manifest = json!({
        "workspace_root": root.to_string_lossy(),
        "config_path": root.join("lawful.toml").to_string_lossy(),
        "rustdoc": [root.join("doc.json").to_string_lossy()],
        "packages": [{
            "package": "demo",
            "crate": "demo",
            "entries": [{
                "entry": "demo",
                "part": null,
                "lib": "Demo",
                "charon": [],
                "aeneas": [],
                "silence_tracing": false,
                "llbc": null,
                "traces": [{"kind": "law", "module": TARGET, "path": root.join("trace.tsv").to_string_lossy()}],
            }]
        }]
    });
    let links_path = root.join("links.tsv");
    let report = analyze(&manifest, Some(&links_path)).unwrap();
    let laws = report["packages"][0]["laws"].as_array().unwrap();
    let found: BTreeMap<String, String> = laws
        .iter()
        .map(|l| {
            (
                l["name"].as_str().unwrap().to_string(),
                l["link_to_production"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    let kept: BTreeMap<String, String> = fs::read_to_string(&links_path)
        .unwrap()
        .lines()
        .filter_map(|line| {
            let mut parts = line.splitn(3, '\t');
            let m = parts.next()?;
            let l = parts.next()?;
            let v = parts.next()?;
            if m == TARGET {
                Some((l.to_string(), v.to_string()))
            } else {
                None
            }
        })
        .collect();
    let expected_kept: BTreeMap<String, String> = found
        .iter()
        .map(|(k, v)| {
            (
                k.clone(),
                if v.is_empty() {
                    "NONE".to_string()
                } else {
                    v.clone()
                },
            )
        })
        .collect();
    assert_eq!(kept, expected_kept);
    found
}

#[test]
fn report_links_each_kind_helpers_none_and_preservation() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
    fs::write(
        root.join("doc.json"),
        serde_json::to_string(&demo_rustdoc()).unwrap(),
    )
    .unwrap();

    let mut calls: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    calls.insert("matches", vec!["check", "rules::check"]);
    calls.insert("binds", vec!["rules::check"]);
    calls.insert("decodes", vec!["rules::check", "rules::decode"]);
    calls.insert("decodes_only", vec!["rules::decode"]);
    calls.insert("chunk", vec!["check", "rules::chunk"]);
    calls.insert("rules::decode", vec!["rules::encode"]);

    let found = run_links_report(root, &calls, &["decodes_only"], &["chunk", "decode"], &[]);
    assert_eq!(found["matches"], "calls `check`");
    assert_eq!(found["binds"], "`check` proved (`matches`)");
    assert_eq!(
        found["decodes"],
        "`check` proved (`matches`); `decode` MODEL ONLY"
    );
    assert_eq!(
        found["decodes_only"],
        "`decode` MODEL ONLY; no proved link (the reason)"
    );
    assert_eq!(found["chunk"], "calls `check`; `chunk` MODEL ONLY");

    // Helper is not shown.
    let mut with_helper = calls.clone();
    with_helper.insert("binds", vec!["rules::check", "rules::fits"]);
    let found_h = run_links_report(
        root,
        &with_helper,
        &["decodes_only"],
        &["chunk", "decode"],
        &["fits"],
    );
    assert_eq!(found_h["binds"], "`check` proved (`matches`)");

    // Law without a link has empty string.
    let found_no_exc = run_links_report(root, &calls, &[], &["chunk", "decode"], &[]);
    assert_eq!(found_no_exc["decodes_only"], "`decode` MODEL ONLY");

    let alone = BTreeMap::from([("alone", vec![])]);
    assert_eq!(run_links_report(root, &alone, &[], &[], &[])["alone"], "");

    // Links of other modules are kept, stale ones of TARGET removed.
    fs::write(
        root.join("links.tsv"),
        format!("other::lawful::laws\theld\tcalls `f`\n{TARGET}\tgone\tNONE\n"),
    )
    .unwrap();
    run_links_report(root, &calls, &["decodes_only"], &["chunk", "decode"], &[]);
    let kept = fs::read_to_string(root.join("links.tsv")).unwrap();
    assert!(kept.contains("other::lawful::laws\theld\tcalls `f`\n"));
    assert!(!kept.contains("gone"));
}

#[test]
fn report_analyze_and_markdown_without_drops() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/lawful/environment")).unwrap();
    fs::create_dir_all(root.join("src/lawful/laws")).unwrap();
    fs::write(root.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
    fs::write(
        root.join("lawful.toml"),
        "version = \"0.41.0\"\nrelease = \"build-test\"\n\n[package.demo]\nsilence-tracing = true\ncharon = [\n  \"--opaque=dep::ExplicitOpaque\",\n  \"--inline=core::cmp::PartialOrd::lt\",\n  \"--include=core::option::_::unwrap\",\n  \"--hide-traits=dep::UnusedTrait\",\n]\n# Assumption, audited: metric_inc returns on every input and is deterministic.\naeneas = [\n  \"-abstract-externals\", \"dep::metrics::_::metric_inc\",\n  \"-abstract-externals\", \"dep::metrics::_::metric_dec\",\n]\n",
    )
    .unwrap();
    fs::write(
        root.join("derived.json"),
        serde_json::to_string(&json!({
            "packages": {
                "demo": ["--opaque=dep::DerivedOpaque", "--hide-traits=dep::Other"],
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        root.join("demo.llbc"),
        serde_json::to_string(&json!({
            "translated": {
                "type_decls": [{
                    "def_id": 1,
                    "item_meta": {"name": [
                        {"Ident": ["std", 0]}, {"Ident": ["sync", 0]},
                        {"Ident": ["lazy_lock", 0]}, {"Ident": ["LazyLock", 0]},
                    ]},
                    "kind": "Opaque",
                }],
                "global_decls": [{
                    "def_id": 10,
                    "item_meta": {"name": [{"Ident": ["demo", 0]}, {"Ident": ["GLOBAL_TABLE", 0]}]},
                    "ty": {"Adt": {"id": 1}},
                }],
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        root.join("audit.tsv"),
        [
            "assumed_trait\tlaw_a\tdemo.AssumedHash\thash_ok\tdemo::lawful::AssumedHash::hash_ok\tsrc/lawful/environment/model.rs\t1\t5",
            "fn\tlaw_a\tdemo.lawful.laws.law_a\tdemo::lawful::laws::law_a\tsrc/lawful/laws.rs\t10\t20\tdemo.lawful.environment.model.step demo.prod_fn",
            "fn\tlaw_a\tdemo.lawful.environment.model.step\tdemo::lawful::environment::model::step\tsrc/lawful/environment/model.rs\t30\t40\tbytes.Bytes.len",
            "fn\tlaw_a\tdemo.prod_fn\tdemo::prod_fn\tsrc/lib.rs\t1\t30\t",
            "type\tlaw_a\tdemo.lawful.environment.model.State\tdemo::lawful::environment::model::State\tsrc/lawful/environment/model.rs\t3\t3\t",
            "fn\tlaw_a\tdemo.lawful.environment.model.State.Insts.Step\tdemo::lawful::environment::model::{impl demo::lawful::environment::model::Step<dep::T> for demo::lawful::environment::model::State<H>}\tsrc/lawful/environment/model.rs\t5\t8\t",
            "fn\tlaw_a\tbytes.Bytes.len\tbytes::Bytes::len\t/models/bytes/src/bytes.rs\t5\t9\t",
            "external\tlaw_a\tdemo.Externals\tdep_metrics_Gauge_metric_inc\t",
            "opaque_type\tlaw_a\tdemo.ExplicitOpaque\tdep::ExplicitOpaque\t/cargo/dep/src/lib.rs\t1\t1",
            "opaque_type\tlaw_a\tdemo.DerivedOpaque\tdep::DerivedOpaque\t/cargo/dep/src/lib.rs\t2\t2",
            "opaque_fn\tlaw_a\tdemo.some_opaque_fn\tdep::some_opaque_fn\t/cargo/dep/src/lib.rs\t3\t3",
            "fn\tlaw_b\tdemo.lawful.laws.law_b\tdemo::lawful::laws::law_b\tsrc/lawful/laws.rs\t50\t55\tdemo.prod_fn",
            "fn\tlaw_b\tdemo.prod_fn\tdemo::prod_fn\tsrc/lib.rs\t1\t30\t",
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    let manifest = json!({
        "workspace_root": root.to_string_lossy(),
        "workspace_crates": ["demo"],
        "git_rev": "deadbeef",
        "cargo_lawful_version": "0.41.0",
        "release": "build-test",
        "proved": true,
        "lean_models": null,
        "lint_diff_baseline": "cafebabe",
        "models": [{
            "source": "https://github.com/vicsn/aeneas-models at 1234567",
            "crates": ["bytes"],
            "versions": {"bytes": {"locked": ["1.10.1"], "requirement": ">=1.0, <2.0"}},
        }],
        "config_path": root.join("lawful.toml").to_string_lossy(),
        "derived_path": root.join("derived.json").to_string_lossy(),
        "rustdoc": [],
        "packages": [{
            "package": "demo",
            "crate": "demo",
            "entries": [{
                "entry": "demo",
                "part": null,
                "lib": "Demo",
                "charon": [
                    "--opaque=dep::ExplicitOpaque",
                    "--inline=core::cmp::PartialOrd::lt",
                    "--include=core::option::_::unwrap",
                    "--hide-traits=dep::UnusedTrait",
                ],
                "aeneas": [
                    "-abstract-externals", "dep::metrics::_::metric_inc",
                    "-abstract-externals", "dep::metrics::_::metric_dec",
                ],
                "silence_tracing": true,
                "llbc": root.join("demo.llbc").to_string_lossy(),
                "traces": [{
                    "kind": "law",
                    "module": "demo::lawful::laws",
                    "path": root.join("audit.tsv").to_string_lossy(),
                }],
            }],
        }],
    });

    let data = analyze(&manifest, None).unwrap();
    assert_eq!(data["schema_version"], 1);
    assert_eq!(data["metadata"]["proved"], true);
    let pkg = &data["packages"][0];
    let laws = pkg["laws"].as_array().unwrap();
    let by_name: HashMap<&str, &Value> = laws
        .iter()
        .map(|l| (l["name"].as_str().unwrap(), l))
        .collect();

    let law_a = by_name["law_a"];
    assert!(law_a["lawful_code"].get("statement").is_some());
    assert!(law_a["lawful_code"].get("model").is_some());
    assert_eq!(law_a["model_crates"][0]["crate"], "bytes");
    assert_eq!(law_a["model_crates"][0]["files"][0]["file"], "src/bytes.rs");
    assert_eq!(
        law_a["abstract_externals"][0]["pattern"],
        "dep::metrics::_::metric_inc"
    );
    assert!(
        law_a["abstract_externals"][0]["comment"]
            .as_str()
            .unwrap()
            .contains("metric_inc returns")
    );
    let opaque_sources: BTreeMap<&str, &str> = law_a["opaque_types"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| (o["rust"].as_str().unwrap(), o["source"].as_str().unwrap()))
        .collect();
    assert_eq!(
        opaque_sources,
        BTreeMap::from([
            ("dep::ExplicitOpaque", "explicit (lawful.toml)"),
            ("dep::DerivedOpaque", "derived (derived.json)"),
        ])
    );
    assert_eq!(law_a["opaque_fns_count"], 1);
    assert_eq!(law_a["assumed_traits"].as_array().unwrap().len(), 1);
    assert_eq!(law_a["assumed_traits"][0]["trait"], "demo.AssumedHash");
    assert_eq!(law_a["lazy_globals"], json!(["demo::GLOBAL_TABLE"]));
    assert!(law_a.get("verified_drops").is_none());

    let pkg_opts: BTreeSet<&str> = law_a["package_assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["option"].as_str().unwrap())
        .collect();
    assert!(pkg_opts.contains("silence-tracing = true"));
    assert!(pkg_opts.contains("--inline=core::cmp::PartialOrd::lt"));
    assert!(pkg_opts.contains("--include=core::option::_::unwrap"));
    assert!(!pkg_opts.contains("--hide-traits=dep::UnusedTrait"));

    let law_b = by_name["law_b"];
    assert_eq!(law_b["abstract_externals"], json!([]));
    assert_eq!(law_b["model_crates"], json!([]));
    assert_eq!(law_b["opaque_types"], json!([]));

    let model_file = law_a["lawful_code"]["model"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["file"].as_str().unwrap().ends_with("model.rs"))
        .unwrap();
    let model_fns: Vec<(&str, &str)> = model_file["functions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| (f["kind"].as_str().unwrap(), f["name"].as_str().unwrap()))
        .collect();
    assert_eq!(
        model_fns,
        vec![
            ("type", "type State"),
            ("impl", "impl Step for State"),
            ("fn", "step"),
        ]
    );

    // Markdown rendering without drops.
    let md = render_markdown(&data);
    assert!(md.contains("# Lawful Audit Report: demo"), "{md}");
    assert!(md.contains("## Shared Trusted Computing Base"), "{md}");
    assert!(md.contains("### What Each Law Reaches"), "{md}");
    assert!(!md.contains("Checklist"), "{md}");
    assert!(
        md.contains("`-abstract-externals` (about a dependency):"),
        "{md}"
    );
    assert!(md.contains("(demo, about the standard library)"), "{md}");
    assert!(
        md.contains("**Assumptions:** 0 about target code, 4 about a dependency, 2 about the standard library."),
        "{md}"
    );
    assert_eq!(md.matches("metric_inc returns").count(), 1);
    assert_eq!(md.matches("silence-tracing = true").count(), 1);
    assert!(md.contains("`bytes`"), "{md}");
    assert!(md.contains("dep::metrics::_::metric_inc"), "{md}");
    assert!(!md.contains("dep::metrics::_::metric_dec"), "{md}");
    assert!(md.contains("demo::GLOBAL_TABLE"), "{md}");
    assert!(
        md.contains("`type State` (3-3), `impl Step for State` (5-8), `step` (30-40)"),
        "{md}"
    );

    // PDF without output errors clearly.
    let err = write_report(&manifest, "pdf", None, None)
        .unwrap_err()
        .to_string();
    assert!(err.contains("--format pdf needs --output"), "err: {err}");
}

#[test]
fn reverse_audit_helpers_and_call_graph() {
    assert_eq!(norm("/abs/repo/demo/src/lib.rs"), "demo/src/lib.rs");
    assert_eq!(norm("demo\\src\\ops.rs"), "demo/src/ops.rs");

    assert_eq!(best(&[(0, 1, 20), (1, 5, 10)], 6, 9), Some(1));
    assert_eq!(best(&[(0, 1, 4)], 10, 12), None);

    let dir = tempdir().unwrap();
    let root = dir.path();

    let rustdoc = json!({
        "root": 0,
        "index": {
            "0": {"crate_id": 0, "name": "demo", "inner": {"module": {"items": [1, 2, 3]}}, "span": null},
            "1": {
                "id": 1, "crate_id": 0, "name": "entry_ok", "visibility": "public",
                "inner": {"function": {"has_body": true}},
                "span": {"filename": "demo/src/lib.rs", "begin": [1, 0], "end": [5, 0]}
            },
            "2": {
                "id": 2, "crate_id": 0, "name": "entry_missing", "visibility": "public",
                "inner": {"function": {"has_body": true}},
                "span": {"filename": "demo/src/lib.rs", "begin": [50, 0], "end": [55, 0]}
            },
            "3": {
                "id": 3, "crate_id": 0, "name": "private_fn", "visibility": "default",
                "inner": {"function": {"has_body": true}},
                "span": {"filename": "demo/src/lib.rs", "begin": [20, 0], "end": [25, 0]}
            },
        },
        "paths": {
            "1": {"path": ["demo", "entry_ok"]},
            "2": {"path": ["demo", "entry_missing"]},
        }
    });
    let eps = entrypoints(&rustdoc, "");
    assert_eq!(eps.len(), 2);

    let graph = json!({
        "nodes": [
            {"name": "demo::entry_ok", "crate": "demo", "kind": "Fn", "body": true, "file": "demo/src/lib.rs", "lo": 1, "hi": 5},
            {"name": "demo::glue_fn", "crate": "demo", "kind": "Fn", "body": true, "file": "demo/src/lib.rs", "lo": 7, "hi": 10},
            {"name": "demo::covered_fn", "crate": "demo", "kind": "Fn", "body": true, "file": "demo/src/lib.rs", "lo": 12, "hi": 16},
            {"name": "demo::escape_fn", "crate": "demo", "kind": "Fn", "body": true, "file": "demo/src/lib.rs", "lo": 18, "hi": 20},
            {"name": "dep::Trait::method", "crate": "dep", "kind": "AssocFn", "body": false, "file": "dep/src/lib.rs", "lo": 1, "hi": 2},
            {"name": "demo::side_uncovered", "crate": "demo", "kind": "Fn", "body": true, "file": "demo/src/lib.rs", "lo": 22, "hi": 25},
        ],
        "edges": [
            [0, 1, "direct"],
            [0, 5, "direct"],
            [1, 2, "direct"],
            [2, 3, "direct"],
            [2, 4, "dispatch"],
        ]
    });

    let rustdoc_path = root.join("doc.json");
    let graph_path = root.join("graph.json");
    let tsv_path = root.join("law.tsv");
    let out_json = root.join("reverse.json");
    fs::write(&rustdoc_path, serde_json::to_string(&rustdoc).unwrap()).unwrap();
    fs::write(&graph_path, serde_json::to_string(&graph).unwrap()).unwrap();
    fs::write(
        &tsv_path,
        "fn\tmy_law\tdemo.covered_fn\tdemo::covered_fn\tdemo/src/lib.rs\t12\t16\t\n",
    )
    .unwrap();

    run_reverse(
        "demo",
        &rustdoc_path,
        &graph_path,
        &[tsv_path],
        "",
        Some(&out_json),
    )
    .unwrap();
    let results: Vec<Value> =
        serde_json::from_str(&fs::read_to_string(&out_json).unwrap()).unwrap();
    let by_entry: HashMap<&str, &Value> = results
        .iter()
        .map(|r| (r["entry"].as_str().unwrap(), r))
        .collect();

    assert_eq!(by_entry["entry_missing"]["matched"], false);
    let ok = by_entry["entry_ok"];
    assert_eq!(ok["matched"], true);
    assert_eq!(ok["covered"], json!(["demo::covered_fn"]));
    assert_eq!(ok["laws"], json!(["my_law"]));
    assert_eq!(ok["glue"], json!(["demo::entry_ok", "demo::glue_fn"]));
    assert_eq!(ok["assumed"], json!(["dep::Trait::method"]));
    assert_eq!(ok["escapes"], json!(["demo::escape_fn"]));
    assert_eq!(ok["other_uncovered"], 1);
}

#[test]
fn report_surfaces_cfg_lawful_production_changes() {
    use cargo_lawful::audit::report::cfg_lawful_items;

    let tmp = tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Production file with cfg(lawful)/cfg(not(lawful)) trusted model + lawful wiring (ignored).
    fs::write(
        root.join("src/secret.rs"),
        r#"#[cfg(lawful)]
mod lawful;
#[cfg(lawful)]
use crate::lawful::helper;

#[cfg(not(lawful))]
pub struct Secret<T>(std::mem::MaybeUninit<T>);

/// Trusted model without Drop.
#[cfg(lawful)]
pub struct Secret<T>(T);

#[cfg(not(lawful))]
impl<T> Drop for Secret<T> {
    fn drop(&mut self) {}
}

#[cfg(test)]
mod tests {
    #[test]
    fn ignored() {}
}
"#,
    )
    .unwrap();

    // Unreached production file with cfg(lawful) change (must not appear in report).
    fs::write(
        root.join("src/unused.rs"),
        "#[cfg(lawful)]
pub fn unused_model() {}
",
    )
    .unwrap();

    let items = cfg_lawful_items(&root.join("src/secret.rs"));
    let labels: Vec<(&str, &str)> = items
        .iter()
        .map(|i| (i["cfg"].as_str().unwrap(), i["item"].as_str().unwrap()))
        .collect();
    assert_eq!(
        labels,
        vec![
            ("#[cfg(not(lawful))]", "struct Secret"),
            ("#[cfg(lawful)]", "struct Secret"),
            ("#[cfg(not(lawful))]", "impl Drop for Secret"),
        ]
    );
    assert_eq!(
        items[1]["doc"].as_str(),
        Some("Trusted model without Drop.")
    );

    fs::write(
        root.join("audit.tsv"),
        [
            "fn	law_secret	demo.lawful.laws.law_secret	demo::lawful::laws::law_secret	src/lawful/laws.rs	1	5	demo.secret.Secret.new",
            "fn	law_secret	demo.secret.Secret.new	demo::secret::Secret::new	src/secret.rs	10	12	",
        ]
        .join("
")
            + "
",
    )
    .unwrap();

    let manifest = json!({
        "workspace_root": root.to_string_lossy(),
        "workspace_crates": ["demo"],
        "git_rev": "deadbeef",
        "cargo_lawful_version": "0.41.0",
        "release": "build-test",
        "proved": true,
        "lean_models": null,
        "lint_diff_baseline": null,
        "models": [],
        "config_path": null,
        "derived_path": null,
        "rustdoc": [],
        "packages": [{
            "package": "demo",
            "crate": "demo",
            "entries": [{
                "entry": "demo",
                "part": null,
                "lib": "Demo",
                "charon": [],
                "aeneas": [],
                "silence_tracing": false,
                "llbc": null,
                "traces": [{
                    "kind": "law",
                    "module": "demo::lawful::laws",
                    "path": root.join("audit.tsv").to_string_lossy(),
                }],
            }],
        }],
    });

    let data = analyze(&manifest, None).unwrap();
    let pkg = &data["packages"][0];
    let law = &pkg["laws"][0];
    let changes = law["cfg_lawful_changes"].as_array().unwrap();
    assert_eq!(changes.len(), 1);
    assert_eq!(changes[0]["file"], "src/secret.rs");
    assert_eq!(changes[0]["items"].as_array().unwrap().len(), 3);
    assert_eq!(
        pkg["summary"]["cfg_lawful_changes"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(pkg["summary"]["tiers"]["target"], 1);

    let md = render_markdown(&data);
    assert!(md.contains("Production `cfg(lawful)` changes:"), "{md}");
    assert!(md.contains("`src/secret.rs`"), "{md}");
    assert!(md.contains("`#[cfg(lawful)]` `struct Secret`"), "{md}");
    assert!(
        md.contains("`#[cfg(not(lawful))]` `impl Drop for Secret`"),
        "{md}"
    );
    assert!(!md.contains("src/unused.rs"), "{md}");
}
