use cargo_lawful::assumptions::{
    classify_options, covers, crate_of, match_external_pattern, tier_of,
};
use cargo_lawful::config::{
    DEFAULT_RELEASE, VERSION, config, package_cfg, satisfies, silence, split_parts, version_tuple,
};
use cargo_lawful::derive::{uncalled_methods, without_assumptions, write_assumptions};
use cargo_lawful::extraction::{implied_opaque, law_includes};
use cargo_lawful::models::{model_crates, model_inputs, models_root, resolve, with_models};
use cargo_lawful::patterns::{
    name_pattern, pattern_elements, pattern_matches, shared_options, simple_pattern,
    unmatched_patterns,
};
use cargo_lawful::rustdoc::{assumed_traits, public_path};
use cargo_lawful::scaffold::{generic_header, imports, insert_mod, source_text};
use cargo_lawful::store::extraction_config;
use cargo_lawful::tools::check_sysroot;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn write_config(dir: &Path, body: &str) {
    fs::write(
        dir.join("lawful.toml"),
        format!("version = \"{VERSION}\"\n{body}"),
    )
    .unwrap();
}

#[test]
fn config_defaults_and_missing_ok() {
    let dir = tempdir().unwrap();
    assert!(config(dir.path(), false).is_err());
    let missing_cfg = config(dir.path(), true).unwrap();
    assert_eq!(missing_cfg.release, DEFAULT_RELEASE);
    assert!(missing_cfg.features.is_none());
    assert!(missing_cfg.models.is_none());

    write_config(dir.path(), "");
    let cfg = config(dir.path(), false).unwrap();
    assert_eq!(cfg.version, VERSION);
    assert_eq!(cfg.release, DEFAULT_RELEASE);
    assert!(cfg.features.is_none());
    assert!(cfg.models.is_none());
}

#[test]
fn config_version_check() {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("lawful.toml"), "version = \"0.1.0\"\n").unwrap();
    let err = config(dir.path(), false).unwrap_err().to_string();
    assert!(err.contains(VERSION), "unexpected error: {err}");

    fs::write(dir.path().join("lawful.toml"), "release = \"r\"\n").unwrap();
    assert!(config(dir.path(), false).is_err());
}

#[test]
fn config_removed_keys_and_malformed_tables() {
    let dir = tempdir().unwrap();
    write_config(
        dir.path(),
        "[[coverage.models]]\nmodule = \"m\"\ntested = [\"f\"]\n",
    );
    let err = config(dir.path(), false).unwrap_err().to_string();
    assert!(err.contains("coverage.models.tested"), "err: {err}");
    assert!(err.contains("gone since"), "err: {err}");

    let malformed = [
        "backend = \"anneal\"\n",
        "[lint.diff]\n",
        "[lint.diff]\nbaseline = 1\n",
        "[lint.other]\n",
        "[lint.diff]\nbaseline = \"a\"\nexempt = []\n",
        "[lint.diff]\nbaseline = \"a\"\nexempt-files = \"b\"\n",
        "[coverage]\nexceptions = \"lawful/exceptions.txt\"\n",
        "[[coverage.exceptions]]\nmodule = \"m\"\nlaws = [\"c\"]\n",
        "[models]\ngit = \"https://example.com/m\"\ncrates = [\"bytes\"]\n",
        "[models]\npath = \"m\"\ngit = \"g\"\nrev = \"r\"\n",
        "[[models]]\npath = \"a\"\n[[models]]\ncrates = [\"bytes\"]\n",
        "[models]\npath = \"m\"\nfeatures = []\n",
        "[models]\npath = \"m\"\ncrates = \"bytes\"\n",
    ];
    for body in malformed {
        write_config(dir.path(), body);
        assert!(
            config(dir.path(), false).is_err(),
            "expected error for malformed config:\n{body}"
        );
    }
}

#[test]
fn config_rejects_derived_and_drop_options() {
    let dir = tempdir().unwrap();
    let tables = [
        "",
        "[package.demo]\n",
        "[package.demo.part.tree]\nlaws = [\"a\"]\n",
    ];

    for option in [
        "--exclude=demo::T::a",
        "--start-from=demo::f",
        "--start-from-pub",
    ] {
        for table in tables {
            write_config(dir.path(), &format!("{table}charon = [\"{option}\"]\n"));
            let err = config(dir.path(), false).unwrap_err().to_string();
            assert!(
                err.contains(&format!("remove {option}")),
                "expected 'remove {option}' in: {err}"
            );
        }
    }

    for option in [
        "\"-assume-pure-drop\", \"demo::T\"",
        "\"--assume-pure-drop\", \"demo::T\"",
        "\"-ignore-drop-code\"",
    ] {
        for table in tables {
            write_config(dir.path(), &format!("{table}aeneas = [{option}]\n"));
            let err = config(dir.path(), false).unwrap_err().to_string();
            assert!(err.contains("remove -"), "expected 'remove -' in: {err}");
        }
    }
}

#[test]
fn config_silence_tracing_and_dependency_features() {
    let dir = tempdir().unwrap();
    write_config(dir.path(), "[package.demo]\nsilence-tracing = true\n");
    let cfg = config(dir.path(), false).unwrap();
    assert!(cfg.package["demo"].silence_tracing);

    for body in [
        "features = [\"tracing/max_level_off\"]\n",
        "[package.demo]\nfeatures = [\"tracing/max_level_off\"]\n",
    ] {
        write_config(dir.path(), body);
        let err = config(dir.path(), false).unwrap_err().to_string();
        assert!(err.contains("silence-tracing = true"), "err: {err}");
    }

    for body in [
        "[package.demo]\nsilence-tracing = 1\n",
        "silence-tracing = true\n",
    ] {
        write_config(dir.path(), body);
        assert!(config(dir.path(), false).is_err());
    }

    let macros = "#[macro_export]\nmacro_rules! event {\n    ($e:expr) => { log($e) };\n}\n";
    let silenced = silence(macros).unwrap();
    assert!(silenced.contains("($($event:tt)*) => {{}};"));
    assert!(silence("macro_rules! other {\n}\n").is_err());
}

#[test]
fn bindings_must_name_a_law_in_the_part_and_a_lean_constant() {
    let dir = tempdir().unwrap();
    let part = r#"[package.demo.part.disk]
laws = ["disk::laws"]
[package.demo.part.disk.bindings]
"demo::disk::laws::read" = "Disk.model"
"#;
    write_config(dir.path(), part);
    let cfg = config(dir.path(), false).unwrap();
    let mut entry = json!({"cargo": "demo", "lib": "Demo",
        "laws": [{"module":"demo::disk::laws", "laws": ["read"]}]});
    let parts = split_parts(&cfg, &entry).unwrap();
    assert_eq!(parts[0]["bindings"]["demo::disk::laws::read"], "Disk.model");
    entry["laws"][0]["laws"] = json!(["write"]);
    assert!(
        split_parts(&cfg, &entry)
            .unwrap_err()
            .to_string()
            .contains("unknown law")
    );
    write_config(dir.path(), &part.replace("Disk.model", "Disk.model]"));
    assert!(config(dir.path(), false).is_err());
}

#[test]
fn config_parts_and_extraction_digest() {
    let dir = tempdir().unwrap();
    let part_toml =
        "[package.a-b.part.tables]\nlaws = [\"tables::laws\"]\ncharon = [\"--inline=a_b::f\"]\n";
    write_config(
        dir.path(),
        &format!(
            "charon = [\"--x\"]\n[package.a-b]\ncharon = [\"--y\"]\nfeatures = [\"f\"]\n{part_toml}"
        ),
    );
    let cfg = config(dir.path(), false).unwrap();
    assert_eq!(package_cfg(&cfg, "a-b").charon, vec!["--x", "--y"]);
    let part_cfg = package_cfg(&cfg, "a-b.tables");
    assert_eq!(part_cfg.charon, vec!["--x", "--inline=a_b::f"]);
    assert_eq!(part_cfg.features, Some(vec!["f".to_string()]));

    let entry = json!({
        "package": "a-b",
        "cargo": "a-b",
        "lib": "AB",
        "impls": [],
        "contracts": [],
        "laws": [{"module": "a_b::laws"}, {"module": "a_b::tables::laws"}],
    });
    let parts = split_parts(&cfg, &entry).unwrap();
    assert_eq!(parts.len(), 2);
    assert_eq!(parts[0]["laws"][0]["module"], "a_b::laws");
    assert_eq!(parts[1]["package"], "a-b.tables");
    assert_eq!(parts[1]["lib"], "ABTables");
    assert_eq!(parts[1]["cargo"], "a-b");
    assert_eq!(parts[1]["laws"][0]["module"], "a_b::tables::laws");

    let missing_entry = json!({
        "package": "a-b",
        "cargo": "a-b",
        "lib": "AB",
        "impls": [],
        "contracts": [],
        "laws": [{"module": "a_b::laws"}],
    });
    let err = split_parts(&cfg, &missing_entry).unwrap_err().to_string();
    assert!(err.contains("hold no law"), "err: {err}");

    write_config(dir.path(), "[package.a-b.part.tables]\ncharon = []\n");
    let err = config(dir.path(), false).unwrap_err().to_string();
    assert!(err.contains("must set laws"), "err: {err}");

    // Reports and comments do not affect extraction_config digest.
    write_config(dir.path(), "charon = [\"--include=a\"]\n");
    let plain = extraction_config(dir.path()).unwrap();
    write_config(
        dir.path(),
        "# comment\ncharon = [\"--include=a\"]\n[lint.diff]\nbaseline = \"a\"\n[coverage]\npackages = [\"b\"]\n",
    );
    assert_eq!(plain, extraction_config(dir.path()).unwrap());
    write_config(dir.path(), "charon = [\"--include=b\"]\n");
    assert_ne!(plain, extraction_config(dir.path()).unwrap());
}

#[test]
fn config_models_and_directory_resolution() {
    let dir = tempdir().unwrap();
    let root = dir.path().join("ws");
    fs::create_dir_all(&root).unwrap();
    fs::write(
        root.join("Cargo.lock"),
        "version = 4\n[[package]]\nname = \"bytes\"\nversion = \"1.12.1\"\n[[package]]\nname = \"serde\"\nversion = \"1.0.0\"\n",
    )
    .unwrap();

    let make_model = |base: &Path, name: &str, versions: &str| {
        let d = base.join(name);
        fs::create_dir_all(&d).unwrap();
        fs::write(
            d.join("Cargo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.0.0\"\n[package.metadata.model]\nversions = \"{versions}\"\n"
            ),
        )
        .unwrap();
    };

    // Valid models config shapes.
    write_config(&root, "[models]\npath = \"m\"\ncrates = [\"bytes\"]\n");
    let cfg = config(&root, false).unwrap();
    assert_eq!(cfg.models.as_ref().unwrap().len(), 1);
    assert_eq!(cfg.models.as_ref().unwrap()[0].crates, vec!["bytes"]);

    write_config(
        &root,
        "[[models]]\npath = \"a\"\n[[models]]\ngit = \"g\"\nrev = \"r\"\n",
    );
    let cfg = config(&root, false).unwrap();
    assert_eq!(cfg.models.as_ref().unwrap().len(), 2);

    write_config(&root, "[models]\n");
    assert_eq!(config(&root, false).unwrap().models.unwrap().len(), 0);

    // Flat directory resolution.
    let flat = dir.path().join("flat");
    make_model(&flat, "bytes", ">=1.12.1, <2");
    make_model(&flat, "serde", ">=2");
    make_model(&flat, "num-traits", ">=0");
    write_config(&root, "[models]\npath = \"../flat\"\n");
    let resolved = resolve(
        &root,
        &json!({"packages": []}),
        config(&root, false).unwrap(),
    )
    .unwrap();
    assert_eq!(model_crates(&resolved), vec!["bytes"]);
    assert_eq!(
        models_root(&root, &resolved.models.as_ref().unwrap()[0]).unwrap(),
        fs::canonicalize(&flat).unwrap()
    );

    // Subdirectory models/.
    let repo = dir.path().join("repo");
    make_model(&repo.join("models"), "bytes", ">=1");
    write_config(&root, &format!("[models]\npath = \"{}\"\n", repo.display()));
    let resolved = resolve(
        &root,
        &json!({"packages": []}),
        config(&root, false).unwrap(),
    )
    .unwrap();
    assert_eq!(model_crates(&resolved), vec!["bytes"]);
    assert_eq!(
        models_root(&root, &resolved.models.as_ref().unwrap()[0]).unwrap(),
        fs::canonicalize(repo.join("models")).unwrap()
    );

    // Conflict when two directories model the same crate.
    let a = dir.path().join("a");
    let b = dir.path().join("b");
    make_model(&a, "bytes", ">=1");
    make_model(&b, "bytes", ">=1.12");
    make_model(&b, "serde", "1");
    write_config(
        &root,
        "[[models]]\npath = \"../a\"\n[[models]]\npath = \"../b\"\n",
    );
    let err = resolve(
        &root,
        &json!({"packages": []}),
        config(&root, false).unwrap(),
    )
    .unwrap_err()
    .to_string();
    assert!(
        err.contains("more than one model of the same crate: bytes in ../a, ../b"),
        "err: {err}"
    );
    assert!(!err.contains("serde"), "err: {err}");

    // Conflict resolved by listing crates.
    write_config(
        &root,
        "[[models]]\npath = \"../a\"\n[[models]]\npath = \"../b\"\ncrates = [\"serde\"]\n",
    );
    let resolved = resolve(
        &root,
        &json!({"packages": []}),
        config(&root, false).unwrap(),
    )
    .unwrap();
    assert_eq!(model_crates(&resolved), vec!["bytes", "serde"]);

    // with_models flag.
    let base_cfg = config(&root, false).unwrap();
    let replaced = with_models(base_cfg.clone(), &[a.clone(), b.clone()]).unwrap();
    assert_eq!(replaced.models.as_ref().unwrap().len(), 2);
    assert!(with_models(base_cfg, &[dir.path().join("missing")]).is_err());

    // model_inputs changes when model files change.
    let before = model_inputs(&root, &resolved).unwrap();
    fs::write(a.join("bytes/lib.rs"), "pub fn x() {}\n").unwrap();
    let after = model_inputs(&root, &resolved).unwrap();
    assert_ne!(before, after);
}

#[test]
fn version_satisfies_and_tuple() {
    assert_eq!(version_tuple("1.12.1").unwrap(), (1, 12, 1));
    assert_eq!(version_tuple("2").unwrap(), (2, 0, 0));
    assert!(version_tuple("abc").is_err());

    assert!(satisfies("1.12.1", ">=1.12.1, <2").unwrap());
    assert!(satisfies("1.99.0", ">=1.12.1, <2").unwrap());
    assert!(!satisfies("1.11.0", ">=1.12.1, <2").unwrap());
    assert!(!satisfies("2.0.0", ">=1.12.1, <2").unwrap());
    assert!(satisfies("0.2.19", "=0.2.19").unwrap());
    assert!(!satisfies("0.2.20", "0.2.19").unwrap());
    assert!(satisfies("1.0.0", "<=1.0.0, >0.9.0").unwrap());
}

fn charon_name(elements: &[&str]) -> Vec<Value> {
    elements
        .iter()
        .map(|&e| {
            if e == "_" {
                json!({"Impl": {}})
            } else {
                json!({"Ident": [e, 0]})
            }
        })
        .collect()
}

#[test]
fn patterns_matching_and_unmatched() {
    assert_eq!(
        pattern_elements("a::{impl x::T for y::U<_>}::f"),
        vec!["a", "{impl x::T for y::U<_>}", "f"]
    );
    assert_eq!(
        simple_pattern("a::m::{a::m::T<&'0 S>, @S>}::f"),
        "a::m::_::f"
    );
    assert_eq!(
        name_pattern(&[
            json!({"Ident": ["krate", 0]}),
            json!({"Impl": {"Trait": 3}}),
            json!({"Ident": ["read", 0]}),
        ]),
        "krate::_::read"
    );

    let target = charon_name(&["dep", "rate", "_", "supports"]);
    for (pat, expected) in [
        ("dep::rate::_::supports", true),
        ("dep::rate::{impl dep::Rate for _}::supports", true),
        ("dep::rate", true),
        ("dep::*", true),
        ("dep::rate::supports", false),
        ("dep::rate::_::supports::more", false),
        ("dep::{impl T for U}", false),
    ] {
        assert_eq!(pattern_matches(pat, &target), expected, "pattern: {pat}");
    }

    let crate_val = json!({
        "fun_decls": [
            {"item_meta": {"name": charon_name(&["dep", "rate", "_", "supports"])}},
            {"item_meta": {"name": charon_name(&["demo", "check"])}},
            null,
        ],
        "trait_decls": [
            {
                "item_meta": {"name": charon_name(&["dep", "Rate"])},
                "methods": [
                    {"skip_binder": {"item_meta": {"name": charon_name(&["dep", "Rate", "limit"])}}}
                ]
            }
        ]
    });
    let options: Vec<String> = [
        "--include=dep::Rate::supports",
        "--include=dep::Rate::limit",
        "--inline=demo::absent",
        "--opaque=demo::absent",
        "--include=demo::gone",
        "--inline-mut-closures",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    assert_eq!(
        unmatched_patterns(&options, &crate_val),
        vec![
            (
                "--include=dep::Rate::supports".to_string(),
                vec!["dep::rate::_::supports".to_string()]
            ),
            ("--include=demo::gone".to_string(), vec![]),
        ]
    );

    // shared_options
    let mut cfg = cargo_lawful::config::Config::default();
    cfg.package.insert(
        "a".into(),
        cargo_lawful::config::PackageTable {
            charon: vec!["--opaque=x::E".into(), "--include=a::f".into()],
            ..Default::default()
        },
    );
    cfg.package.insert(
        "b".into(),
        cargo_lawful::config::PackageTable {
            charon: vec!["--opaque=x::E".into()],
            ..Default::default()
        },
    );
    cfg.package.insert(
        "c".into(),
        cargo_lawful::config::PackageTable {
            charon: vec!["--include=c::g".into()],
            ..Default::default()
        },
    );
    assert_eq!(shared_options(&cfg, "d"), vec!["--opaque=x::E"]);
    assert!(shared_options(&cfg, "a").is_empty());
}

#[test]
fn assumptions_and_classify_options() {
    let ws: HashSet<String> = ["demo", "demo_store"]
        .into_iter()
        .map(String::from)
        .collect();

    assert_eq!(crate_of("demo::f"), "demo");
    assert_eq!(crate_of("{impl core::fmt::Display for dep::D}"), "core");
    assert_eq!(tier_of("demo::f", &ws), "target");
    assert_eq!(tier_of("crate::f", &ws), "target");
    assert_eq!(tier_of("core::option::Option", &ws), "std");
    assert_eq!(tier_of("dep::Handle", &ws), "dependency");

    assert!(covers(
        "{impl core::fmt::Display for _}",
        "dep::fmt::{impl core::fmt::Display for dep::D}::fmt"
    ));
    assert!(!covers(
        "{impl core::fmt::Debug for _}",
        "dep::fmt::{impl core::fmt::Display for dep::D}::fmt"
    ));
    assert!(covers("dep::*", "dep::a::b"));

    let pats = vec![
        "dep::metrics::_::metric_inc".to_string(),
        "dep::metrics::_::metric_dec".to_string(),
    ];
    assert_eq!(
        match_external_pattern("dep_metrics_Gauge_metric_inc", None, &pats),
        Some("dep::metrics::_::metric_inc")
    );
    assert_eq!(
        match_external_pattern(
            "anything",
            Some("dep::metrics::{dep::metrics::Gauge<T>}::metric_dec"),
            &pats
        ),
        Some("dep::metrics::_::metric_dec")
    );

    let charon: Vec<String> = [
        "--opaque=dep::ExplicitOpaque",
        "--inline=core::cmp::PartialOrd::lt",
        "--inline=demo::Scheme::check",
        "--include=core::option::_::unwrap",
        "--include=demo_store::get",
        "--hide-traits=dep::UnusedTrait",
        "--mir=elaborated",
        "--frobnicate",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let aeneas: Vec<String> = [
        "-abstract-externals",
        "dep::metrics::_::metric_inc",
        "-unknown-flag",
    ]
    .into_iter()
    .map(String::from)
    .collect();

    let (assumptions, opaque, abstracted) = classify_options(true, &charon, &aeneas, &ws);
    assert_eq!(opaque, vec!["dep::ExplicitOpaque"]);
    assert_eq!(abstracted, vec!["dep::metrics::_::metric_inc"]);

    let by_opt: BTreeMap<String, (&str, &str)> = assumptions
        .iter()
        .map(|a| (a.option.clone(), (a.kind.as_str(), a.tier.as_str())))
        .collect();
    assert_eq!(
        by_opt.get("silence-tracing = true"),
        Some(&("silence-tracing", "dependency"))
    );
    assert_eq!(
        by_opt.get("--inline=core::cmp::PartialOrd::lt"),
        Some(&("charon-inline", "std"))
    );
    assert_eq!(
        by_opt.get("--inline=demo::Scheme::check"),
        Some(&("charon-inline", "target"))
    );
    assert_eq!(
        by_opt.get("--include=core::option::_::unwrap"),
        Some(&("charon-std-include", "std"))
    );
    assert_eq!(by_opt.get("--include=demo_store::get"), None);
    assert_eq!(by_opt.get("--hide-traits=dep::UnusedTrait"), None);
    assert_eq!(by_opt.get("--mir=elaborated"), None);
    assert_eq!(
        by_opt.get("--frobnicate"),
        Some(&("charon-other", "target"))
    );
    assert_eq!(
        by_opt.get("-unknown-flag"),
        Some(&("aeneas-other", "target"))
    );
}

#[test]
fn implied_opaque_and_write_assumptions() {
    let mut cfg = cargo_lawful::config::Config::default();
    cfg.aeneas = vec![
        "-split-files".into(),
        "-abstract-externals".into(),
        "a::{impl a::X<@T> for a::Y<@T>}::f".into(),
        "-abstract-externals".into(),
        "b::g".into(),
        "-x".into(),
    ];
    assert_eq!(
        implied_opaque(&cfg),
        vec!["--opaque=a::_::f", "--opaque=b::g"]
    );
    assert_eq!(without_assumptions(&cfg).aeneas, vec!["-split-files", "-x"]);

    let dir = tempdir().unwrap();
    let path = dir.path().join("lawful.toml");
    fs::write(
        &path,
        "version = \"1\"\n# about\naeneas = [\n  # old\n  \"-abstract-externals\", \"a::{impl X for Y]}::f\",\n  \"-x\",\n]\n\n[models]\ncrates = []\n",
    )
    .unwrap();
    let mut write_cfg = cargo_lawful::config::Config::default();
    write_cfg.aeneas = vec![
        "-abstract-externals".into(),
        "a::{impl X for Y]}::f".into(),
        "-x".into(),
    ];
    write_assumptions(&path, &write_cfg, &["b::g".into(), "c::_::h".into()]).unwrap();
    let text = fs::read_to_string(&path).unwrap();
    let parsed: toml::Table = toml::from_str(&text).unwrap();
    let aeneas: Vec<&str> = parsed["aeneas"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        aeneas,
        vec![
            "-x",
            "-abstract-externals",
            "b::g",
            "-abstract-externals",
            "c::_::h"
        ]
    );
    assert!(text.contains("# about"));
}

#[test]
fn derive_uncalled_methods_and_scaffold_helpers() {
    let meta = |name: &str, started_from: bool| {
        let parts: Vec<Value> = name.split("::").map(|p| json!({"Ident": [p, 0]})).collect();
        json!({"name": parts, "started_from": started_from})
    };
    let crate_val = json!({
        "fun_decls": [
            {"def_id": 0, "item_meta": meta("demo::f0", true), "body": [{"Trait": [{"kind": {"Clause": 0}, "trait_decl_ref": {"id": 0}}, 0]}]},
            {"def_id": 1, "item_meta": meta("demo::f1", false), "body": [{"Trait": [{"kind": {"Clause": 0}, "trait_decl_ref": {"id": 0}}, 1]}]},
        ],
        "trait_decls": [
            {"def_id": 0, "item_meta": meta("demo::T", false), "methods": [
                {"skip_binder": {"name": "a", "signature": {}, "default": null}},
                {"skip_binder": {"name": "b", "signature": {}, "default": null}},
            ]},
            {"def_id": 1, "item_meta": meta("core::ops::drop::Drop", false), "methods": [
                {"skip_binder": {"name": "drop", "signature": {}, "default": null}},
            ]},
        ],
        "trait_impls": [],
        "global_decls": [],
    });
    let uncalled = uncalled_methods(&crate_val);
    let mut expected = BTreeMap::new();
    expected.insert("demo::T".to_string(), BTreeSet::from(["b".to_string()]));
    assert_eq!(uncalled, expected);

    // law_includes
    let entry = json!({
        "crate": "child",
        "impls": [
            {"trait": "parent::laws::LawfulToggle"},
            {"trait": "parent::LawfulOther"},
            {"trait": "child::LawfulLocal"},
        ],
        "laws": [],
    });
    assert_eq!(
        law_includes(&entry),
        vec!["--include=parent::*", "--include=parent::laws::*"]
    );

    // scaffold helpers
    let text = "use a::{b::Faults, N3f1};\npub(crate) use c::X;\n";
    assert!(imports(text, "N3f1"));
    assert!(imports(text, "X"));
    assert!(!imports(text, "N5f1"));

    let dir = tempdir().unwrap();
    let block = dir.path().join("block.rs");
    fs::write(&block, "pub struct Block;\n\n#[cfg(test)]\nmod tests {}\n").unwrap();
    insert_mod(&block, "lawful").unwrap();
    insert_mod(&block, "lawful").unwrap();
    assert_eq!(
        fs::read_to_string(&block).unwrap(),
        "pub struct Block;\n\nmod lawful;\n\n#[cfg(test)]\nmod tests {}\n"
    );

    fs::write(
        dir.path().join("a.rs"),
        "trait T {\n    fn f(\n        x: u64,\n    ) -> u64;\n}\n",
    )
    .unwrap();
    assert_eq!(
        source_text(dir.path(), "a.rs", (2, 5), (4, 13)).unwrap(),
        "    fn f(\n        x: u64,\n    ) -> u64;"
    );

    fs::write(
        dir.path().join("b.rs"),
        "impl<T, F: Fn() -> u8> Blocks for H<T, F>\nwhere\n    T: S,\n{\n    type B = u8;\n}\n",
    )
    .unwrap();
    assert_eq!(
        generic_header(
            dir.path(),
            &json!({"filename": "b.rs", "begin": [1, 1], "end": [6, 1]}),
            "LawfulX"
        )
        .unwrap(),
        "impl<T, F: Fn() -> u8> LawfulX for H<T, F>\nwhere\n    T: S,\n{"
    );

    // public_path follows reexports
    let doc = json!({
        "root": 0,
        "paths": {"3": {"path": ["k", "faults", "N3f1"]}},
        "index": {
            "0": {"name": "k", "visibility": "public", "inner": {"module": {"items": [1, 2]}}},
            "1": {"name": "faults", "visibility": "default", "inner": {"module": {"items": [3]}}},
            "2": {"name": null, "visibility": "public", "inner": {"use": {"id": 3, "name": "N3f1", "is_glob": false}}},
            "3": {"name": "N3f1", "visibility": "public", "inner": {"struct": {}}},
        }
    });
    assert_eq!(public_path(&doc, &json!(3)), Some("k::N3f1".to_string()));

    // assumed_traits for another crate
    let doc2 = json!({
        "paths": {"100": {"crate_id": 1, "kind": "trait", "path": ["other", "model", "AssumedFamily"]}},
        "index": {
            "law": {
                "crate_id": 0,
                "name": "law",
                "inner": {
                    "function": {
                        "generics": {
                            "params": [{"name": "T", "kind": {"type": {"bounds": [{"trait_bound": {"trait": {"path": "AssumedFamily", "id": 100}}}]}}}]
                        }
                    }
                }
            }
        }
    });
    let fns = vec![&doc2["index"]["law"]];
    let assumed = assumed_traits(&doc2, &fns);
    assert_eq!(assumed.get("other::model::AssumedFamily"), Some(&None));
}

#[cfg(unix)]
#[test]
fn check_sysroot_detects_missing_miri() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempdir().unwrap();
    let ok_bin = dir.path().join("charon_ok");
    fs::write(&ok_bin, "#!/bin/sh\necho /cache/miri-sysroot\n").unwrap();
    fs::set_permissions(&ok_bin, fs::Permissions::from_mode(0o755)).unwrap();
    check_sysroot(&ok_bin).unwrap();

    let bad_bin = dir.path().join("charon_bad");
    fs::write(
        &bad_bin,
        "#!/bin/sh\necho \"warning: cargo miri setup failed; falling back to rustc's default sysroot\" >&2\necho 'help: run `rustup component add --toolchain nightly-x miri` to install it' >&2\necho /toolchain\n",
    )
    .unwrap();
    fs::set_permissions(&bad_bin, fs::Permissions::from_mode(0o755)).unwrap();
    let err = check_sysroot(&bad_bin).unwrap_err().to_string();
    assert!(
        err.contains("run rustup component add --toolchain nightly-x miri"),
        "err: {err}"
    );
}
