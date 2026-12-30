use cargo_lawful::audit::report;
use cargo_lawful::specs::{
    evaluate_spec_results, generate_lean_check_file, parse_package_specs, resolve_spec,
};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::fs;
use tempfile::TempDir;

#[test]
fn minimal_spec_derives_module_domain_run_and_allows_from_trace() {
    let td = TempDir::new().unwrap();
    let trace = td.path().join("demo.tsv");
    fs::write(
        &trace,
        "fn\txor_one_functional_contract\tdemo.lawful.laws.xor_one_functional_contract\tdemo::lawful::laws::xor_one_functional_contract\tsrc/lawful/laws.rs\t1\t5\tdemo.lawful.laws.terms.xor_one_domain demo.lawful.laws.terms.xor_one_run demo.lawful.laws.terms.xor_one_allows\n",
    )
    .unwrap();

    let raw_val: toml::Value = toml::from_str(
        r#"
        spec = [{ law = "xor_one_functional_contract" }]
        "#,
    )
    .unwrap();
    let parsed = parse_package_specs("demo", raw_val.get("spec").unwrap()).unwrap();
    assert_eq!(parsed.len(), 1);
    let resolved = resolve_spec(&parsed[0], "Demo", &[trace]).unwrap();
    assert_eq!(resolved.module, "Demo.Specs");
    assert_eq!(resolved.domain_fn, "demo.lawful.laws.terms.xor_one_domain");
    assert_eq!(resolved.run_fn, "demo.lawful.laws.terms.xor_one_run");
    assert_eq!(resolved.clauses.len(), 1);
    assert_eq!(
        resolved.clauses[0].allows_fn,
        "demo.lawful.laws.terms.xor_one_allows"
    );

    let driver = generate_lean_check_file("Demo", &[resolved]);
    assert!(driver.contains(
        "#probe_spec \"demo::xor_one_functional_contract::unambiguous\" Demo.Specs.unambiguous"
    ));

    let (parsed_checks, parsed_deps) = cargo_lawful::specs::parse_lean_check_output(
        r#"info: spec check: {"label":"demo::k","status":"proved","theorem":"Demo.Specs.k"}
info: spec deps: {"label":"demo::run","constant":"demo.run","deps":[]}"#,
    );
    assert_eq!(parsed_checks["demo::k"]["status"], "proved");
    assert_eq!(parsed_deps["demo::run"]["constant"], "demo.run");
}

#[test]
fn full_projected_and_circularity_evaluation() {
    let raw_val: toml::Value = toml::from_str(
        r#"
        [[spec]]
        law = "op_contract"
        module = "Demo.Specs"
        domain = "demo.terms.dom"
        run = "demo.terms.run"
        allows = ["demo.terms.allows"]
        "#,
    )
    .unwrap();
    let parsed = parse_package_specs("demo", raw_val.get("spec").unwrap()).unwrap();
    let sp = resolve_spec(&parsed[0], "Demo", &[]).unwrap();
    let sid = &sp.id;

    let mut checks = HashMap::new();
    for k in [
        "nonempty_domain",
        "domain_coverage",
        "existence",
        "unambiguous",
        "conformance",
    ] {
        checks.insert(
            format!("{sid}::{k}"),
            json!({"label": format!("{sid}::{k}"), "theorem": format!("Demo.Specs.{k}"), "status": "proved"}),
        );
    }

    // Shared Lean _proof_N lemmas must not trigger a false circularity error.
    let mut deps_ok = HashMap::new();
    deps_ok.insert(
        format!("{sid}::run"),
        json!({"constant": "demo.terms.run", "deps": ["demo.prod_fn", "demo.other._proof_3"]}),
    );
    deps_ok.insert(
        format!("{sid}::allows::0"),
        json!({"constant": "demo.terms.allows", "deps": ["demo.other._proof_3"]}),
    );
    let (summaries, errors) = evaluate_spec_results(&[sp.clone()], &checks, &deps_ok);
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(summaries[0]["verified"], true);
    assert_eq!(summaries[0]["proved_count"], 5);

    // Real circularity (allows calling prod_fn) must be rejected.
    let mut deps_circ = HashMap::new();
    deps_circ.insert(
        format!("{sid}::run"),
        json!({"constant": "demo.terms.run", "deps": ["demo.prod_fn"]}),
    );
    deps_circ.insert(
        format!("{sid}::allows::0"),
        json!({"constant": "demo.terms.allows", "deps": ["demo.prod_fn"]}),
    );
    let (_, circ_errors) = evaluate_spec_results(&[sp], &checks, &deps_circ);
    assert!(
        circ_errors.iter().any(|e| e.contains("circular")),
        "{circ_errors:?}"
    );
}

#[test]
fn audit_report_notes_checked_functional_specs() {
    let td = TempDir::new().unwrap();
    let trace = td.path().join("audit.tsv");
    fs::write(
        &trace,
        "fn\tlaw_a\tdemo.lawful.laws.law_a\tdemo::lawful::laws::law_a\tsrc/lawful/laws.rs\t1\t5\tdemo.prod_fn\n         fn\tlaw_a\tdemo.prod_fn\tdemo::prod_fn\tsrc/lib.rs\t1\t10\t\n",
    )
    .unwrap();

    let manifest = json!({
        "workspace_root": td.path().to_string_lossy(),
        "workspace_crates": ["demo"],
        "git_rev": "deadbeef",
        "cargo_lawful_version": "0.41.0",
        "release": "build-test",
        "proved": true,
        "spec_checked": true,
        "lean_models": Value::Null,
        "lint_diff_baseline": Value::Null,
        "models": [],
        "config_path": Value::Null,
        "derived_path": Value::Null,
        "rustdoc": [],
        "packages": [{
            "package": "demo",
            "crate": "demo",
            "specs": [{
                "id": "demo::law_a",
                "law": "law_a",
                "function": Value::Null,
                "module": "Demo.Specs",
                "domain": "demo.terms.dom",
                "run": "demo.terms.run",
                "allows": ["demo.terms.allows"],
                "unambiguity": "full",
                "proved_count": 5,
                "checks": {
                    "non_vacuity": "proved",
                    "domain_coverage": "proved",
                    "existence": "proved",
                    "unambiguity": "proved",
                    "conformance": "proved",
                },
                "circular": [],
                "verified": true,
            }],
            "entries": [{
                "entry": "demo",
                "part": Value::Null,
                "lib": "Demo",
                "charon": [],
                "aeneas": [],
                "silence_tracing": false,
                "llbc": Value::Null,
                "traces": [{"kind": "law", "module": "demo::lawful::laws", "path": trace.to_string_lossy()}],
            }],
        }],
    });

    let rep = report::analyze(&manifest, None).unwrap();
    assert_eq!(rep["metadata"]["spec_checked"], true);
    assert_eq!(rep["packages"][0]["laws"][0]["spec"]["proved_count"], 5);

    let md = report::render_markdown(&rep);
    assert!(md.contains("Functional specifications (`--spec`):"), "{md}");
    assert!(md.contains("checked (1/1 verified)"), "{md}");
    assert!(md.contains("| Functional spec |"), "{md}");
    assert!(md.contains("| full (5/5) |"), "{md}");
    assert!(md.contains("**Functional specification:** full (5/5 proved:"), "{md}");
}
