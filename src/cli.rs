//! The command line of cargo lawful: one subcommand per command, each with the options it takes.

use crate::auditing::{AuditOptions, audit};
use crate::changes::{impact, probe};
use crate::config::{CONFIG, Config, LAWS_MODULE, VERSION, bundle_dir, config, workspace_flags};
use crate::error::{LawfulError, Result};
use crate::initialize::init;
use crate::linters::lint;
use crate::models::{resolve, with_models};
use crate::reducing::{ReduceOptions, reduce};
use crate::steps::{own, pipeline, proofs_dir};
use crate::term::{run, session, status, status_color};
use clap::{Args, Parser, Subcommand};
use regex::Regex;
use serde_json::Value;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};

#[derive(Parser, Debug)]
#[command(
    name = "cargo lawful",
    version = VERSION,
    about = "Find, extract and prove the implementations of Lawful* traits and the laws of a Cargo workspace."
)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Args, Debug, Clone)]
pub struct CommonArgs {
    /// A workspace package (repeatable); default: the whole workspace
    #[arg(short = 'p', long = "package")]
    pub package: Vec<String>,

    /// A dedicated directory for what cargo lawful derives; default: lawful/ in Cargo's target directory
    #[arg(long = "output-dir")]
    pub output_dir: Option<PathBuf>,

    /// The directory of the proofs: <dir>/<Lib>; default: artifacts of lawful.toml
    #[arg(long = "artifacts")]
    pub artifacts: Option<PathBuf>,

    /// The module whose functions returning bool are laws, by the end of its path
    #[arg(long = "laws-module", default_value = LAWS_MODULE)]
    pub laws_module: String,

    /// A directory of models of dependencies in safe Rust (repeatable)
    #[arg(long = "models", value_name = "DIR")]
    pub models: Vec<PathBuf>,

    /// Show the output of Cargo, Charon, Aeneas and Lake
    #[arg(short = 'v', long = "verbose")]
    pub verbose: bool,
}

#[derive(Subcommand, Debug)]
pub enum Commands {
    /// Write lawful.toml, derive its assumptions and extract with them
    Init {
        #[command(flatten)]
        common: CommonArgs,
    },
    /// Record the lawful implementations, the contracts and the laws
    #[command(name = "track-laws")]
    TrackLaws {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "json")]
        json: bool,
    },
    /// Say whether the extraction and the proofs are current
    Status {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "part", value_name = "NAME")]
        part: Vec<String>,
        #[arg(long = "law", value_name = "NAME")]
        law: Option<String>,
        #[arg(long = "json")]
        json: bool,
    },
    /// Translate the packages to Lean with Charon and Aeneas
    Extract {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "part", value_name = "NAME")]
        part: Vec<String>,
        #[arg(long = "law", value_name = "NAME")]
        law: Option<String>,
        #[arg(long = "json")]
        json: bool,
    },
    /// Build the proofs against the extraction
    Prove {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "part", value_name = "NAME")]
        part: Vec<String>,
        #[arg(long = "law", value_name = "NAME")]
        law: Option<String>,
        #[arg(long = "json")]
        json: bool,
        /// Build only the module <Lib>.NAME of the proofs, such as Holds
        #[arg(long = "module", value_name = "NAME")]
        module: Option<String>,
    },
    /// track-laws, extract and prove
    Check {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "part", value_name = "NAME")]
        part: Vec<String>,
        #[arg(long = "law", value_name = "NAME")]
        law: Option<String>,
        #[arg(long = "json")]
        json: bool,
    },
    /// Export a report of the trusted code of each crate
    Audit {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "law", value_name = "NAME")]
        law: Option<String>,
        #[arg(long = "json")]
        json: bool,
        #[arg(long = "format", default_value = "md", value_parser = ["md", "json", "pdf"])]
        format: String,
        #[arg(short = 'o', long = "output")]
        output: Option<PathBuf>,
        #[arg(long = "reverse")]
        reverse: bool,
        #[arg(long = "only", default_value = "", value_name = "PREFIX")]
        only: String,
        #[arg(long = "spec")]
        spec: bool,
    },
    /// Tell which options that assume something the extraction does without
    Reduce {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "part", value_name = "NAME")]
        part: Vec<String>,
        #[arg(long = "json")]
        json: bool,
        #[arg(long = "static")]
        static_only: bool,
        #[arg(long = "option", value_name = "TEXT")]
        option: Vec<String>,
        #[arg(long = "depth", default_value_t = 1, value_name = "N")]
        depth: usize,
        #[arg(long = "timeout", default_value_t = 900, value_name = "SECONDS")]
        timeout: u64,
    },
    /// Run the linters
    Lint {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(value_name = "LINTER", value_parser = ["layout", "diff"])]
        linters: Vec<String>,
        #[arg(long = "report")]
        report: bool,
        #[arg(long = "pr", value_name = "REV")]
        pr: Option<String>,
    },
    /// List the production functions that a change touches
    Impact {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(long = "json")]
        json: bool,
        #[arg(value_name = "BASE[..HEAD]")]
        revisions: Option<String>,
    },
    /// Tell whether one function extracts
    Probe {
        #[command(flatten)]
        common: CommonArgs,
        #[arg(value_name = "TARGET")]
        target: String,
        #[arg(long = "part", value_name = "NAME")]
        part: Option<String>,
    },
}

impl Commands {
    fn common(&self) -> &CommonArgs {
        match self {
            Self::Init { common }
            | Self::TrackLaws { common, .. }
            | Self::Status { common, .. }
            | Self::Extract { common, .. }
            | Self::Prove { common, .. }
            | Self::Check { common, .. }
            | Self::Audit { common, .. }
            | Self::Reduce { common, .. }
            | Self::Lint { common, .. }
            | Self::Impact { common, .. }
            | Self::Probe { common, .. } => common,
        }
    }
}

struct Workspace {
    metadata: Value,
    root: PathBuf,
    out: PathBuf,
}

impl Workspace {
    fn new(common: &CommonArgs) -> Result<Self> {
        let cwd = std::env::current_dir()?;
        let args: Vec<String> = [
            "cargo",
            "metadata",
            "--locked",
            "--no-deps",
            "--format-version",
            "1",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let stdout = run(&cwd, &args, true, None, (0.0, 1.0), &[])?;
        let metadata: Value = serde_json::from_str(&stdout)?;
        let root = PathBuf::from(metadata["workspace_root"].as_str().unwrap_or("."));
        workspace_flags(&root)?;
        let raw_out = common.output_dir.clone().unwrap_or_else(|| {
            PathBuf::from(metadata["target_directory"].as_str().unwrap_or("target")).join("lawful")
        });
        let out = if raw_out.is_absolute() {
            raw_out
        } else {
            cwd.join(raw_out)
        };
        let canon_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
        let canon_out = fs::canonicalize(&out).unwrap_or_else(|_| out.clone());
        let canon_bundle = fs::canonicalize(bundle_dir()).unwrap_or_else(|_| bundle_dir());
        if canon_root.starts_with(&canon_out) || canon_bundle.starts_with(&canon_out) {
            return Err(LawfulError::msg("choose a dedicated output directory"));
        }
        Ok(Self {
            metadata,
            root,
            out,
        })
    }

    fn config(&self, common: &CommonArgs, missing_ok: bool) -> Result<Config> {
        let base = config(&self.root, missing_ok)?;
        let with_m = with_models(base, &common.models)?;
        resolve(&self.root, &self.metadata, with_m)
    }

    fn artifacts(&self, common: &CommonArgs) -> Result<PathBuf> {
        let found = proofs_dir(&self.root, common.artifacts.as_deref())?;
        let canon_found = fs::canonicalize(&found).unwrap_or_else(|_| found.clone());
        let canon_out = fs::canonicalize(&self.out).unwrap_or_else(|_| self.out.clone());
        let canon_root = fs::canonicalize(&self.root).unwrap_or_else(|_| self.root.clone());
        if canon_found.starts_with(&canon_out)
            || canon_out.starts_with(&canon_found)
            || canon_root.starts_with(&canon_found)
        {
            return Err(LawfulError::msg(
                "--artifacts must be a directory of its own, apart from the output directory and containing no workspace",
            ));
        }
        Ok(found)
    }

    fn with_lock<T, F: FnOnce() -> Result<T>>(&self, log: bool, f: F) -> Result<T> {
        let marker = own(&self.out)?;
        let lock = OpenOptions::new().create(true).append(true).open(&marker)?;
        lock.lock()?;
        if log {
            let log_path = self.out.join("lawful.log");
            fs::write(&log_path, "")?;
            session().lock().unwrap().log = Some(log_path);
        }
        f()
    }
}

fn current_extraction(
    action: &str,
    common: &CommonArgs,
    ws: &Workspace,
    cfg: &Config,
    artifacts: &Path,
    parts: Option<&[String]>,
    law: Option<&str>,
) -> Result<Value> {
    let sel = if common.package.is_empty() {
        None
    } else {
        Some(common.package.as_slice())
    };
    let result = pipeline(
        action,
        &ws.root,
        &ws.out,
        cfg,
        sel,
        &ws.metadata,
        artifacts,
        &common.laws_module,
        parts,
        law,
        None,
    )?;
    if !result["extracted"].as_bool().unwrap_or(false) {
        return Err(LawfulError::msg(
            "missing or stale extraction: rerun extract",
        ));
    }
    Ok(result)
}

pub fn run_cli(argv: Vec<String>) -> Result<()> {
    // Cargo invokes `cargo lawful ...` as `cargo-lawful lawful ...`.
    let mut normalized = Vec::with_capacity(argv.len());
    if let Some(first) = argv.first() {
        normalized.push(first.clone());
    }
    if argv.get(1).map(String::as_str) == Some("lawful") {
        normalized.extend(argv.into_iter().skip(2));
    } else {
        normalized.extend(argv.into_iter().skip(1));
    }

    let cli = Cli::parse_from(normalized);
    let common = cli.command.common().clone();

    let lm_re = Regex::new(r"^\w+(::\w+)*$").unwrap();
    if !lm_re.is_match(&common.laws_module) {
        return Err(LawfulError::msg(format!(
            "--laws-module: not a module path: {:?}",
            common.laws_module
        )));
    }
    if let Commands::Audit {
        only,
        reverse,
        law,
        json,
        output,
        format,
        ..
    } = &cli.command
    {
        if !only.is_empty() && !*reverse {
            return Err(LawfulError::msg("--only requires --reverse"));
        }
        if *reverse && (law.is_some() || *json || output.is_some() || format != "md") {
            return Err(LawfulError::msg(
                "--reverse takes neither --law nor a format or an output",
            ));
        }
    }

    session().lock().unwrap().verbose = common.verbose;
    let ws = Workspace::new(&common)?;

    match cli.command {
        Commands::Lint {
            linters,
            report,
            pr,
            ..
        } => {
            own(&ws.out)?;
            let cfg = config(&ws.root, false)?;
            lint(&ws.root, &ws.out, &cfg, &linters, report, pr.as_deref())?;
        }
        Commands::Impact {
            common,
            json,
            revisions,
        } => {
            let cfg = config(&ws.root, true)?;
            let rev = revisions
                .or_else(|| cfg.lint.diff.as_ref().map(|d| d.baseline.clone()))
                .ok_or_else(|| {
                    LawfulError::msg(format!(
                        "impact needs BASE or BASE..HEAD, or a baseline of [lint.diff] in {CONFIG}"
                    ))
                })?;
            ws.with_lock(false, || {
                let current = (|| -> Result<bool> {
                    let full_cfg = ws.config(&common, false)?;
                    let artifacts = proofs_dir(&ws.root, common.artifacts.as_deref())?;
                    let sel = if common.package.is_empty() {
                        None
                    } else {
                        Some(common.package.as_slice())
                    };
                    let res = pipeline(
                        "extracted",
                        &ws.root,
                        &ws.out,
                        &full_cfg,
                        sel,
                        &ws.metadata,
                        &artifacts,
                        &common.laws_module,
                        None,
                        None,
                        None,
                    )?;
                    Ok(res["extracted"].as_bool().unwrap_or(false))
                })()
                .unwrap_or(false);
                impact(&ws.root, &ws.out, Some(&cfg), &rev, current, json)
            })?;
        }
        Commands::Probe {
            common,
            target,
            part,
        } => {
            let cfg = ws.config(&common, true)?;
            let sel = if common.package.is_empty() {
                None
            } else {
                Some(common.package.as_slice())
            };
            ws.with_lock(true, || {
                probe(
                    &ws.root,
                    &ws.out,
                    &cfg,
                    &ws.metadata,
                    &target,
                    sel,
                    part.as_deref(),
                )?;
                Ok(())
            })?;
        }
        Commands::Init { common } => {
            let artifacts = ws.artifacts(&common)?;
            let sel = if common.package.is_empty() {
                None
            } else {
                Some(common.package.as_slice())
            };
            ws.with_lock(true, || {
                init(
                    &ws.root,
                    &ws.out,
                    &ws.metadata,
                    sel,
                    &artifacts,
                    &common.laws_module,
                    &common.models,
                )?;
                let log = session()
                    .lock()
                    .unwrap()
                    .log
                    .as_ref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_default();
                status("Finished", &format!("init (log: {log})"));
                Ok(())
            })?;
        }
        Commands::Audit {
            common,
            law,
            json,
            format,
            output,
            reverse,
            only,
            spec,
        } => {
            if reverse && spec {
                return Err(LawfulError::msg("--reverse cannot be combined with --spec"));
            }
            let cfg = ws.config(&common, false)?;
            let artifacts = ws.artifacts(&common)?;
            ws.with_lock(true, || {
                let result = current_extraction(
                    "audit",
                    &common,
                    &ws,
                    &cfg,
                    &artifacts,
                    None,
                    law.as_deref(),
                )?;
                let opts = AuditOptions {
                    law,
                    format,
                    json,
                    output,
                    reverse,
                    only,
                    spec,
                };
                audit(&ws.root, &ws.out, &cfg, &ws.metadata, &result, &opts)
            })?;
        }
        Commands::Reduce {
            common,
            part,
            json,
            static_only,
            option,
            depth,
            timeout,
        } => {
            let cfg = ws.config(&common, false)?;
            let artifacts = ws.artifacts(&common)?;
            let parts = if part.is_empty() {
                None
            } else {
                Some(part.as_slice())
            };
            ws.with_lock(true, || {
                let result =
                    current_extraction("audit", &common, &ws, &cfg, &artifacts, parts, None)?;
                let opts = ReduceOptions {
                    static_only,
                    options: option,
                    depth,
                    timeout,
                    json,
                };
                reduce(
                    &ws.root,
                    &ws.out,
                    &cfg,
                    &ws.metadata,
                    &artifacts,
                    &result,
                    &opts,
                )
            })?;
        }
        Commands::TrackLaws { common, json } => {
            run_steps("track-laws", &common, &ws, None, None, None, json)?;
        }
        Commands::Status {
            common,
            part,
            law,
            json,
        } => {
            run_steps(
                "status",
                &common,
                &ws,
                if part.is_empty() { None } else { Some(&part) },
                law.as_deref(),
                None,
                json,
            )?;
        }
        Commands::Extract {
            common,
            part,
            law,
            json,
        } => {
            run_steps(
                "extract",
                &common,
                &ws,
                if part.is_empty() { None } else { Some(&part) },
                law.as_deref(),
                None,
                json,
            )?;
        }
        Commands::Prove {
            common,
            part,
            law,
            json,
            module,
        } => {
            run_steps(
                "prove",
                &common,
                &ws,
                if part.is_empty() { None } else { Some(&part) },
                law.as_deref(),
                module.as_deref(),
                json,
            )?;
        }
        Commands::Check {
            common,
            part,
            law,
            json,
        } => {
            run_steps(
                "check",
                &common,
                &ws,
                if part.is_empty() { None } else { Some(&part) },
                law.as_deref(),
                None,
                json,
            )?;
        }
    }
    Ok(())
}

fn run_steps(
    action: &str,
    common: &CommonArgs,
    ws: &Workspace,
    parts: Option<&[String]>,
    law: Option<&str>,
    module: Option<&str>,
    as_json: bool,
) -> Result<()> {
    let cfg = ws.config(common, false)?;
    let artifacts = ws.artifacts(common)?;
    let sel = if common.package.is_empty() {
        None
    } else {
        Some(common.package.as_slice())
    };
    ws.with_lock(true, || {
        let mut result = pipeline(
            action,
            &ws.root,
            &ws.out,
            &cfg,
            sel,
            &ws.metadata,
            &artifacts,
            &common.laws_module,
            parts,
            law,
            module,
        )?;
        if as_json {
            result.as_object_mut().unwrap().insert(
                "output".into(),
                Value::String(ws.out.to_string_lossy().into_owned()),
            );
            println!("{}", serde_json::to_string_pretty(&result)?);
        } else if action == "track-laws" {
            for entry in result["packages"].as_array().into_iter().flatten() {
                for imp in entry["impls"].as_array().into_iter().flatten() {
                    let tr = imp["trait"]
                        .as_str()
                        .unwrap_or("")
                        .rsplit("::")
                        .next()
                        .unwrap_or("");
                    let target = imp["implementation"].as_str().unwrap_or("");
                    status("Found", &format!("{tr} for {target}"));
                }
                for m in entry["laws"].as_array().into_iter().flatten() {
                    let mod_name = m["module"].as_str().unwrap_or("");
                    for l in m["laws"].as_array().into_iter().flatten() {
                        if let Some(lname) = l.as_str() {
                            status("Found", &format!("law {mod_name}::{lname}"));
                        }
                    }
                }
            }
        } else if action == "status" {
            for key in ["extracted", "proved"] {
                let good = result[key].as_bool().unwrap_or(false);
                let mut chars = key.chars();
                let verb = match chars.next() {
                    Some(c) => c.to_uppercase().to_string() + chars.as_str(),
                    None => String::new(),
                };
                status_color(
                    &verb,
                    if good { "yes" } else { "no" },
                    if good { "1;32" } else { "1;33" },
                );
            }
        }
        let log = session()
            .lock()
            .unwrap()
            .log
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_default();
        status("Finished", &format!("{action} (log: {log})"));
        Ok(())
    })
}

pub fn entry() {
    let argv: Vec<String> = std::env::args().collect();
    if let Err(err) = run_cli(argv) {
        eprintln!("cargo lawful: {err}");
        std::process::exit(1);
    }
}
