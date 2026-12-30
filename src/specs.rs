//! Per-function functional specification verification for `cargo lawful audit --spec`.
//!
//! Functions that achieve a functional specification opt in under `[[package.<name>.spec]]` in
//! `lawful.toml`. Derivable fields (`module`, `domain`, `run`, `allows`, `guards`) are inferred
//! automatically from the package's Lean library (`<Lib>.Specs`) and the law's direct calls in
//! `#law_audit`, so an entry typically needs only `law = "..."` (plus optional `unambiguity`).

use crate::error::{LawfulError, Result};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::PathBuf;
use std::sync::OnceLock;

const VALID_UNAMBIGUITY: &[&str] = &["full", "projected", "none"];
const SPEC_KEYS: &[&str] = &[
    "law",
    "function",
    "module",
    "domain",
    "run",
    "allows",
    "guards",
    "same",
    "same_expr",
    "valid_expr",
    "trigger",
    "unambiguity",
    "proofs",
];

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SpecConfig {
    pub id: String,
    pub package: String,
    pub law: Option<String>,
    pub function: Option<String>,
    pub module: Option<String>,
    pub domain: Option<String>,
    pub run: Option<String>,
    pub allows: Option<Vec<String>>,
    pub guards: Option<Vec<String>>,
    pub same: Option<String>,
    pub same_expr: Option<String>,
    pub valid_expr: Option<String>,
    pub trigger: Option<String>,
    pub unambiguity: String,
    #[serde(default)]
    pub proofs: BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct SpecClause {
    pub guard_fn: String,
    pub allows_fn: String,
}

#[derive(Debug, Clone)]
pub struct ResolvedSpec {
    pub id: String,
    pub law: Option<String>,
    pub function: Option<String>,
    pub module: String,
    pub domain_fn: String,
    pub run_fn: String,
    pub clauses: Vec<SpecClause>,
    pub same_fn: Option<String>,
    pub same_expr: Option<String>,
    pub valid_expr: Option<String>,
    pub trigger_fn: Option<String>,
    pub unambiguity: String,
    pub proofs: BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct LeanObligation {
    pub name: String,
    pub theorem: String,
    pub expected_type: String,
    pub probe: bool,
}

fn spec_check_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"spec check: (\{.*\})").unwrap())
}

fn spec_deps_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"spec deps: (\{.*\})").unwrap())
}

fn opt_non_empty_str(tbl: &toml::Table, key: &str, spec_id: &str) -> Result<Option<String>> {
    match tbl.get(key) {
        None => Ok(None),
        Some(v) => match v.as_str() {
            Some(s) if !s.is_empty() => Ok(Some(s.to_string())),
            _ => Err(LawfulError::msg(format!(
                "lawful.toml: spec {spec_id} {key} must be a non-empty string"
            ))),
        },
    }
}

fn opt_str_list(tbl: &toml::Table, key: &str, spec_id: &str) -> Result<Option<Vec<String>>> {
    match tbl.get(key) {
        None => Ok(None),
        Some(v) => {
            let Some(arr) = v.as_array() else {
                return Err(LawfulError::msg(format!(
                    "lawful.toml: spec {spec_id} {key} must be a list of strings"
                )));
            };
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let Some(s) = item.as_str().filter(|s| !s.is_empty()) else {
                    return Err(LawfulError::msg(format!(
                        "lawful.toml: spec {spec_id} {key} must be a list of non-empty strings"
                    )));
                };
                out.push(s.to_string());
            }
            Ok(Some(out))
        }
    }
}

/// Validate and parse `[[package.<name>.spec]]` entries from `lawful.toml`.
pub fn parse_package_specs(package: &str, val: &toml::Value) -> Result<Vec<SpecConfig>> {
    let Some(arr) = val.as_array() else {
        return Err(LawfulError::msg(format!(
            "lawful.toml: [package.{package}].spec must be an array of tables"
        )));
    };
    let allowed: HashSet<&str> = SPEC_KEYS.iter().copied().collect();
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(arr.len());

    for (idx, item) in arr.iter().enumerate() {
        let Some(tbl) = item.as_table() else {
            return Err(LawfulError::msg(format!(
                "lawful.toml: package.{package}.spec[{idx}] must be a table"
            )));
        };
        let mut unknown: Vec<&str> = tbl
            .keys()
            .map(String::as_str)
            .filter(|k| !allowed.contains(k))
            .collect();
        unknown.sort();
        if !unknown.is_empty() {
            return Err(LawfulError::msg(format!(
                "lawful.toml: package.{package}.spec[{idx}] has unknown keys {unknown:?}"
            )));
        }

        let placeholder = format!("{package}::spec[{idx}]");
        let law = opt_non_empty_str(tbl, "law", &placeholder)?;
        let function = opt_non_empty_str(tbl, "function", &placeholder)?;
        let label = function
            .as_deref()
            .or(law.as_deref())
            .ok_or_else(|| {
                LawfulError::msg(format!(
                    "lawful.toml: package.{package}.spec[{idx}] requires law or function"
                ))
            })?;
        let spec_id = format!("{package}::{label}");
        if !seen.insert(spec_id.clone()) {
            return Err(LawfulError::msg(format!(
                "lawful.toml: duplicate spec entry for {spec_id}"
            )));
        }

        let unambiguity = opt_non_empty_str(tbl, "unambiguity", &spec_id)?
            .unwrap_or_else(|| "full".to_string());
        if !VALID_UNAMBIGUITY.contains(&unambiguity.as_str()) {
            return Err(LawfulError::msg(format!(
                "lawful.toml: spec {spec_id} unambiguity must be one of {VALID_UNAMBIGUITY:?}"
            )));
        }

        let mut proofs = BTreeMap::new();
        if let Some(p_val) = tbl.get("proofs") {
            let Some(p_tbl) = p_val.as_table() else {
                return Err(LawfulError::msg(format!(
                    "lawful.toml: spec {spec_id} proofs must be a table of strings"
                )));
            };
            for (k, v) in p_tbl {
                let Some(s) = v.as_str().filter(|s| !s.is_empty()) else {
                    return Err(LawfulError::msg(format!(
                        "lawful.toml: spec {spec_id} proofs.{k} must be a non-empty string"
                    )));
                };
                proofs.insert(k.clone(), s.to_string());
            }
        }

        out.push(SpecConfig {
            id: spec_id.clone(),
            package: package.to_string(),
            law,
            function,
            module: opt_non_empty_str(tbl, "module", &spec_id)?,
            domain: opt_non_empty_str(tbl, "domain", &spec_id)?,
            run: opt_non_empty_str(tbl, "run", &spec_id)?,
            allows: opt_str_list(tbl, "allows", &spec_id)?,
            guards: opt_str_list(tbl, "guards", &spec_id)?,
            same: opt_non_empty_str(tbl, "same", &spec_id)?,
            same_expr: opt_non_empty_str(tbl, "same_expr", &spec_id)?,
            valid_expr: opt_non_empty_str(tbl, "valid_expr", &spec_id)?,
            trigger: opt_non_empty_str(tbl, "trigger", &spec_id)?,
            unambiguity,
            proofs,
        });
    }
    Ok(out)
}

/// Read the direct Lean callees of `law_name` from `#law_audit` TSV trace files.
pub fn law_direct_calls(trace_paths: &[PathBuf], law_name: &str) -> Vec<String> {
    let short = law_name.rsplit("::").next().unwrap_or(law_name);
    for path in trace_paths {
        let Ok(text) = fs::read_to_string(path) else {
            continue;
        };
        for line in text.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() == 8 && fields[0] == "fn" && fields[1] == short {
                let lean_const = fields[2];
                if lean_const == short || lean_const.ends_with(&format!(".{short}")) {
                    return fields[7].split_whitespace().map(String::from).collect();
                }
            }
        }
    }
    Vec::new()
}

/// Fill in derivable fields (`module`, `domain`, `run`, `allows`, `guards`) from the
/// package's Lean library and the law's direct calls in `#law_audit`.
pub fn resolve_spec(spec: &SpecConfig, lib: &str, trace_paths: &[PathBuf]) -> Result<ResolvedSpec> {
    let module = spec
        .module
        .clone()
        .unwrap_or_else(|| format!("{lib}.Specs"));
    let calls = spec
        .law
        .as_deref()
        .map(|l| law_direct_calls(trace_paths, l))
        .unwrap_or_default();

    let domain_fn = match &spec.domain {
        Some(d) => d.clone(),
        None => {
            let doms: Vec<&String> = calls
                .iter()
                .filter(|c| c.rsplit('.').next().is_some_and(|s| s.ends_with("_domain")))
                .collect();
            if doms.len() == 1 {
                doms[0].clone()
            } else {
                return Err(LawfulError::msg(format!(
                    "spec {}: cannot derive domain from law calls {calls:?}; set domain in lawful.toml",
                    spec.id
                )));
            }
        }
    };

    let run_fn = match &spec.run {
        Some(r) => r.clone(),
        None => {
            let runs: Vec<&String> = calls
                .iter()
                .filter(|c| c.rsplit('.').next().is_some_and(|s| s.ends_with("_run")))
                .collect();
            if runs.len() == 1 {
                runs[0].clone()
            } else {
                return Err(LawfulError::msg(format!(
                    "spec {}: cannot derive run from law calls {calls:?}; set run in lawful.toml",
                    spec.id
                )));
            }
        }
    };

    let allows_fns = match &spec.allows {
        Some(a) if !a.is_empty() => a.clone(),
        _ => {
            let found: Vec<String> = calls
                .iter()
                .filter(|c| c.rsplit('.').next().is_some_and(|s| s.ends_with("_allows")))
                .cloned()
                .collect();
            if !found.is_empty() {
                found
            } else {
                return Err(LawfulError::msg(format!(
                    "spec {}: cannot derive allows from law calls {calls:?}; set allows in lawful.toml",
                    spec.id
                )));
            }
        }
    };

    let guards = spec.guards.as_deref().unwrap_or(&[]);
    let clauses = allows_fns
        .into_iter()
        .enumerate()
        .map(|(i, allows_fn)| SpecClause {
            guard_fn: guards.get(i).cloned().unwrap_or_else(|| domain_fn.clone()),
            allows_fn,
        })
        .collect();

    Ok(ResolvedSpec {
        id: spec.id.clone(),
        law: spec.law.clone(),
        function: spec.function.clone(),
        module,
        domain_fn,
        run_fn,
        clauses,
        same_fn: spec.same.clone(),
        same_expr: spec.same_expr.clone(),
        valid_expr: spec.valid_expr.clone(),
        trigger_fn: spec.trigger.clone(),
        unambiguity: spec.unambiguity.clone(),
        proofs: spec.proofs.clone(),
    })
}

/// Automatically derive every well-defined Lean obligation from a resolved spec.
pub fn derive_lean_obligations(spec: &ResolvedSpec) -> Vec<LeanObligation> {
    let same_expr = spec.same_expr.clone().unwrap_or_else(|| {
        spec.same_fn
            .as_deref()
            .map(|f| format!("(LawfulSpec.RustSame {f})"))
            .unwrap_or_else(|| "Eq".to_string())
    });
    let valid_suffix = spec
        .valid_expr
        .as_deref()
        .map(|v| format!(" {v}"))
        .unwrap_or_default();
    let clauses_list = format!(
        "[{}]",
        spec.clauses
            .iter()
            .map(|c| format!("({}, {})", c.guard_fn, c.allows_fn))
            .collect::<Vec<_>>()
            .join(", ")
    );

    let mut derived = Vec::new();
    let mut add = |ob_name: &str, expected_type: String| {
        if let Some(thm) = spec.proofs.get(ob_name) {
            derived.push(LeanObligation {
                name: ob_name.to_string(),
                theorem: thm.clone(),
                expected_type,
                probe: false,
            });
        } else {
            derived.push(LeanObligation {
                name: ob_name.to_string(),
                theorem: format!("{}.{ob_name}", spec.module),
                expected_type,
                probe: true,
            });
        }
    };

    let d = &spec.domain_fn;
    let r = &spec.run_fn;
    add("nonempty_domain", format!("LawfulSpec.DomainNonEmpty {d}"));
    for (idx, c) in spec.clauses.iter().enumerate() {
        add(
            &format!("clause_nonvacuous_{idx}"),
            format!("LawfulSpec.ClauseNonVacuous {d} {}", c.guard_fn),
        );
    }
    add(
        "domain_coverage",
        format!("LawfulSpec.DomainCoverage {d} {clauses_list}"),
    );
    add(
        "domain_gap",
        format!("LawfulSpec.DomainGap {d} {clauses_list}"),
    );
    add(
        "existence",
        format!("LawfulSpec.Existence {d} {clauses_list}{valid_suffix}"),
    );
    add(
        "existence_hole",
        format!("LawfulSpec.ExistenceHole {d} {clauses_list}{valid_suffix}"),
    );
    add(
        "unambiguous",
        format!("LawfulSpec.Unambiguous {d} {clauses_list} {same_expr}{valid_suffix}"),
    );
    add(
        "ambiguous",
        format!("LawfulSpec.Ambiguous {d} {clauses_list} {same_expr}{valid_suffix}"),
    );
    add(
        "conformance",
        format!("LawfulSpec.Conformance {d} {r} {clauses_list}{valid_suffix}"),
    );

    if let Some(trig) = &spec.trigger_fn {
        add(
            "trigger_reachable",
            format!("LawfulSpec.TriggerReachable {d} {r} {trig}"),
        );
        add(
            "trigger_unreachable",
            format!("LawfulSpec.TriggerUnreachable {d} {r} {trig}"),
        );
    }
    if same_expr != "Eq" {
        add("equiv_laws", format!("LawfulSpec.EquivLaws {same_expr}"));
    }

    derived
}

/// Generate a Lean driver checking all derived obligations and dependency traces for `lib`.
pub fn generate_lean_check_file(lib: &str, specs: &[ResolvedSpec]) -> String {
    let mut imports = vec![format!("import {lib}"), "import LawfulCheck.Spec".to_string()];
    for sp in specs {
        let line = format!("import {}", sp.module);
        if !imports.contains(&line) {
            imports.push(line);
        }
    }

    let mut lines = vec!["-- Generated by cargo lawful audit --spec. Do not edit.".to_string()];
    lines.extend(imports);
    lines.push(String::new());

    for sp in specs {
        for ob in derive_lean_obligations(sp) {
            let label = format!("{}::{}", sp.id, ob.name);
            if ob.probe {
                lines.push(format!(
                    "#probe_spec \"{label}\" {} : {}",
                    ob.theorem, ob.expected_type
                ));
            } else {
                lines.push(format!(
                    "#check_spec \"{label}\" {} : {}",
                    ob.theorem, ob.expected_type
                ));
                lines.push(format!("#spec_deps \"{label}::proof\" {}", ob.theorem));
            }
        }
        for (idx, clause) in sp.clauses.iter().enumerate() {
            lines.push(format!(
                "#spec_deps \"{}::allows::{idx}\" {}",
                sp.id, clause.allows_fn
            ));
        }
        lines.push(format!("#spec_deps \"{}::run\" {}", sp.id, sp.run_fn));
    }
    lines.push(String::new());
    lines.join("\n")
}

/// Parse `#check_spec` / `#probe_spec` and `#spec_deps` JSON lines from Lean output.
pub fn parse_lean_check_output(output: &str) -> (HashMap<String, Value>, HashMap<String, Value>) {
    let mut checks = HashMap::new();
    let mut deps = HashMap::new();
    for cap in spec_check_re().captures_iter(output) {
        if let Ok(obj) = serde_json::from_str::<Value>(&cap[1])
            && let Some(label) = obj.get("label").and_then(|v| v.as_str())
        {
            checks.insert(label.to_string(), obj);
        }
    }
    for cap in spec_deps_re().captures_iter(output) {
        if let Ok(obj) = serde_json::from_str::<Value>(&cap[1])
            && let Some(label) = obj.get("label").and_then(|v| v.as_str())
        {
            deps.insert(label.to_string(), obj);
        }
    }
    (checks, deps)
}

/// Reject `allows` predicates that call `run` or any non-formal production dependency of `run`.
pub fn detect_circularity(spec: &ResolvedSpec, deps: &HashMap<String, Value>) -> Vec<String> {
    let run_key = format!("{}::run", spec.id);
    let mut forbidden = HashSet::new();
    if let Some(run_info) = deps.get(&run_key) {
        if let Some(c) = run_info.get("constant").and_then(|v| v.as_str()) {
            forbidden.insert(c.to_string());
        } else {
            forbidden.insert(spec.run_fn.clone());
        }
        for d in run_info
            .get("deps")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str())
        {
            let leaf = d.rsplit('.').next().unwrap_or(d);
            if !d.contains(".formal.") && !d.contains(".lawful.") && !leaf.starts_with("_proof_") {
                forbidden.insert(d.to_string());
            }
        }
    } else {
        forbidden.insert(spec.run_fn.clone());
    }

    let mut hits = Vec::new();
    for idx in 0..spec.clauses.len() {
        let key = format!("{}::allows::{idx}", spec.id);
        let Some(info) = deps.get(&key) else {
            continue;
        };
        let allows_const = info.get("constant").and_then(|v| v.as_str()).unwrap_or("");
        let mut allows_deps: HashSet<String> = info
            .get("deps")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str().map(String::from))
            .collect();
        if !allows_const.is_empty() {
            allows_deps.insert(allows_const.to_string());
        }
        let mut matched: Vec<&String> = allows_deps.intersection(&forbidden).collect();
        matched.sort();
        for hit in matched {
            hits.push(format!("allows[{idx}] ({allows_const}) calls {hit}"));
        }
    }
    hits
}

/// Evaluate Lean check results for every spec entry; return `(summaries, errors)`.
pub fn evaluate_spec_results(
    specs: &[ResolvedSpec],
    checks: &HashMap<String, Value>,
    deps: &HashMap<String, Value>,
) -> (Vec<Value>, Vec<String>) {
    let mut summaries = Vec::new();
    let mut errors = Vec::new();

    for sp in specs {
        let sid = &sp.id;
        let has_custom_same = sp.same_fn.is_some() || sp.same_expr.is_some();

        let status_of = |pos: &str, neg: Option<&str>| -> &'static str {
            if let Some(n) = neg
                && let Some(rc) = checks.get(&format!("{sid}::{n}"))
                && rc.get("status").and_then(|v| v.as_str()) == Some("proved")
            {
                return "refuted";
            }
            if let Some(pc) = checks.get(&format!("{sid}::{pos}"))
                && pc.get("status").and_then(|v| v.as_str()) == Some("proved")
            {
                return "proved";
            }
            "missing"
        };

        let mut c1 = status_of("nonempty_domain", None);
        if sp.trigger_fn.is_some() && c1 == "proved" {
            c1 = status_of("trigger_reachable", Some("trigger_unreachable"));
        }
        let c2 = status_of("domain_coverage", Some("domain_gap"));
        let c3 = status_of("existence", Some("existence_hole"));
        let c4 = status_of("unambiguous", Some("ambiguous"));
        let c5 = status_of("conformance", None);

        let err_start = errors.len();
        let circular_hits = detect_circularity(sp, deps);
        if !circular_hits.is_empty() {
            errors.push(format!(
                "{sid}: circular specification ({})",
                circular_hits.join("; ")
            ));
        }

        for (num, label, st) in [
            (1, "non-vacuity", c1),
            (2, "domain coverage", c2),
            (3, "existence", c3),
            (5, "conformance", c5),
        ] {
            if st != "proved" {
                errors.push(format!("{sid}: check {num} ({label}) is {st}"));
            }
        }

        match sp.unambiguity.as_str() {
            "full" => {
                if has_custom_same {
                    errors.push(format!(
                        "{sid}: full unambiguity requires Eq (set unambiguity = 'projected' for custom same)"
                    ));
                }
                if c4 != "proved" {
                    errors.push(format!("{sid}: check 4 (unambiguity) is {c4}"));
                }
            }
            "projected" => {
                if !matches!(c4, "proved" | "refuted") {
                    errors.push(format!("{sid}: check 4 (projected unambiguity) is {c4}"));
                }
                if has_custom_same && status_of("equiv_laws", None) != "proved" {
                    errors.push(format!(
                        "{sid}: custom equivalence relation missing proved equiv_laws"
                    ));
                }
            }
            _ => {}
        }

        let verified = errors.len() == err_start;
        let proved_count = [c1, c2, c3, c4, c5]
            .into_iter()
            .filter(|&s| s == "proved")
            .count();
        let allows: Vec<&str> = sp.clauses.iter().map(|c| c.allows_fn.as_str()).collect();
        summaries.push(json!({
            "id": sid,
            "law": sp.law,
            "function": sp.function,
            "module": sp.module,
            "domain": sp.domain_fn,
            "run": sp.run_fn,
            "allows": allows,
            "unambiguity": sp.unambiguity,
            "proved_count": proved_count,
            "checks": {
                "non_vacuity": c1,
                "domain_coverage": c2,
                "existence": c3,
                "unambiguity": c4,
                "conformance": c5,
            },
            "circular": circular_hits,
            "verified": verified,
        }));
    }

    (summaries, errors)
}
