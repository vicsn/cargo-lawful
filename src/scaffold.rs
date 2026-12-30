//! Templates of the lawful implementations that a workspace lacks, written into its sources.

use crate::config::Config;
use crate::error::{LawfulError, Result};
use crate::rustdoc::{document_packages, full_metadata, id_key, public_path, render};
use crate::term::{attempt, status, status_color};
use regex::Regex;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub const ALLOW_UNUSED: &str =
    "#[allow(unused_variables, reason = \"a template of cargo lawful init\")]\n";

fn join_path(arr: &Value) -> String {
    arr.as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("::")
}

fn dedent(text: &str) -> String {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut margin: Option<&str> = None;
    for line in &lines {
        if line.trim().is_empty() {
            continue;
        }
        let ws_len = line.len() - line.trim_start_matches([' ', '\t']).len();
        let ws = &line[..ws_len];
        margin = Some(match margin {
            None => ws,
            Some(m) => {
                let common = m
                    .bytes()
                    .zip(ws.bytes())
                    .take_while(|(a, b)| a == b)
                    .count();
                &m[..common]
            }
        });
    }
    let mlen = margin.map_or(0, str::len);
    lines
        .into_iter()
        .map(|line| {
            if line.trim().is_empty() {
                ""
            } else {
                &line[mlen.min(line.len())..]
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn indent(text: &str, prefix: &str) -> String {
    text.split('\n')
        .map(|line| {
            if line.trim().is_empty() {
                line.to_string()
            } else {
                format!("{prefix}{line}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn span_coords(span: &Value) -> Result<(&str, (usize, usize), (usize, usize))> {
    let filename = span["filename"]
        .as_str()
        .ok_or_else(|| LawfulError::msg("missing filename in rustdoc span"))?;
    let begin = (
        span["begin"][0].as_u64().unwrap_or(1) as usize,
        span["begin"][1].as_u64().unwrap_or(1) as usize,
    );
    let end = (
        span["end"][0].as_u64().unwrap_or(1) as usize,
        span["end"][1].as_u64().unwrap_or(1) as usize,
    );
    Ok((filename, begin, end))
}

/// The source between two rustdoc span positions (lines and columns from 1), with the indentation
/// of its first line.
pub fn source_text(
    root: &Path,
    filename: &str,
    begin: (usize, usize),
    end: (usize, usize),
) -> Result<String> {
    let p = Path::new(filename);
    let path = if p.is_absolute() {
        p.to_path_buf()
    } else {
        root.join(p)
    };
    let text = fs::read_to_string(&path)?;
    let all_lines: Vec<&str> = text.lines().collect();
    let start_idx = begin.0.saturating_sub(1).min(all_lines.len());
    let end_idx = end.0.min(all_lines.len());
    let mut lines: Vec<String> = all_lines[start_idx..end_idx]
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    if lines.is_empty() {
        return Ok(String::new());
    }
    if let Some(last) = lines.last_mut() {
        *last = last.chars().take(end.1).collect();
    }
    let skip = begin.1.saturating_sub(1);
    let first_tail: String = lines[0].chars().skip(skip).collect();
    lines[0] = format!("{}{first_tail}", " ".repeat(skip));
    Ok(lines.join("\n"))
}

/// Whether a module's text imports `name` with a `use` declaration.
pub fn imports(text: &str, name: &str) -> bool {
    let use_re = Regex::new(r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?use\s[^;]*;").unwrap();
    let name_re = Regex::new(&format!(r"\b{}\b", regex::escape(name))).unwrap();
    use_re.find_iter(text).any(|m| name_re.is_match(m.as_str()))
}

/// Declare the child module `name` in `path`, before its test module.
pub fn insert_mod(path: &Path, name: &str) -> Result<()> {
    let text = fs::read_to_string(path)?;
    let mod_re = Regex::new(&format!(
        r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+{}\b",
        regex::escape(name)
    ))
    .unwrap();
    if mod_re.is_match(&text) {
        return Ok(());
    }
    let test_re = Regex::new(r"(?m)^#\[cfg\(test\)\]").unwrap();
    let test = test_re.find(&text);
    let at = test.map_or(text.len(), |m| m.start());
    let head = text[..at].trim_end_matches('\n');
    let tail = if test.is_some() {
        format!("\n{}", &text[at..])
    } else {
        String::new()
    };
    fs::write(path, format!("{head}\n\nmod {name};\n{tail}"))?;
    Ok(())
}

/// The header of a generic implementation of a base, with its generics, type and where clause, for
/// the lawful trait instead: `impl<T: B> Base for S<T> {` becomes
/// `impl<T: B> LawfulTrait for S<T> {`.
pub fn generic_header(root: &Path, span: &Value, trait_name: &str) -> Result<String> {
    let (filename, begin, end) = span_coords(span)?;
    let raw = dedent(&source_text(root, filename, begin, end)?);
    let brace = raw.find('{').ok_or_else(|| {
        LawfulError::msg(format!(
            "cannot parse the implementation at {filename}:{}",
            begin.0
        ))
    })?;
    let text = &raw[..=brace];
    let impl_pos = text.find("impl").ok_or_else(|| {
        LawfulError::msg(format!(
            "cannot parse the implementation at {filename}:{}",
            begin.0
        ))
    })?;
    let bytes = text.as_bytes();
    let mut i = impl_pos + 4;
    let mut depth = 0i32;
    let mut start: Option<usize> = None;
    while i < bytes.len() {
        let ch = text[i..].chars().next().unwrap();
        if ch == '<' {
            depth += 1;
        } else if ch == '>' && i > 0 && bytes[i - 1] != b'-' {
            depth -= 1;
            if depth == 0 && start.is_none() {
                start = Some(i + 1);
            }
        } else if depth == 0 && start.is_none() && !ch.is_whitespace() {
            start = Some(i);
        }
        if let Some(st) = start
            && depth == 0
            && text[i..].starts_with(" for ")
        {
            return Ok(format!(
                "{} {trait_name}{}",
                text[..st].trim_end(),
                &text[i..]
            ));
        }
        i += ch.len_utf8();
    }
    Err(LawfulError::msg(format!(
        "cannot parse the implementation at {filename}:{}",
        begin.0
    )))
}

/// The required methods, with the signatures of their declarations and `todo!()` bodies.
pub fn stubs(root: &Path, required: &[Value]) -> Result<Vec<String>> {
    let mut methods = Vec::with_capacity(required.len());
    for method in required {
        let (filename, begin, end) = span_coords(&method["span"])?;
        let signature = dedent(&source_text(root, filename, begin, end)?)
            .trim_end()
            .trim_end_matches(';')
            .to_string();
        methods.push(format!(
            "{} {{\n        todo!()\n    }}\n",
            indent(&signature, "    ")
        ));
    }
    Ok(methods)
}

/// The methods of a trait of `doc` that have no body: those an implementation must supply.
pub fn required_methods(doc: &Value, trait_inner: &Value) -> Vec<Value> {
    let mut out = Vec::new();
    for item_id in trait_inner["items"].as_array().into_iter().flatten() {
        let Some(key) = id_key(item_id) else {
            continue;
        };
        let Some(item) = doc["index"].get(&key) else {
            continue;
        };
        let Some(func) = item.pointer("/inner/function") else {
            continue;
        };
        if func.get("has_body").and_then(|v| v.as_bool()) == Some(false) {
            out.push(item.clone());
        }
    }
    out
}

/// The lawful bounds on associated types of the other supertraits of a trait, such as
/// `Read<Cfg: LawfulBlockCfg<Self>>`: the supertrait, the associated type, the lawful trait and
/// its arguments.
pub fn lawful_constraints(doc: &Value, trait_inner: &Value) -> Vec<Value> {
    let mut constraints = Vec::new();
    for bound in trait_inner["bounds"].as_array().into_iter().flatten() {
        let Some(outer) = bound.pointer("/trait_bound/trait") else {
            continue;
        };
        let Some(outer_id_key) = outer.get("id").and_then(id_key) else {
            continue;
        };
        let Some(outer_path_entry) = doc["paths"].get(&outer_id_key) else {
            continue;
        };
        for c in outer
            .pointer("/args/angle_bracketed/constraints")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            for inner in c
                .pointer("/binding/constraint")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
            {
                let Some(t) = inner.pointer("/trait_bound/trait") else {
                    continue;
                };
                if t["path"]
                    .as_str()
                    .unwrap_or("")
                    .rsplit("::")
                    .next()
                    .unwrap_or("")
                    .starts_with("Lawful")
                {
                    let args: Vec<String> = t
                        .pointer("/args/angle_bracketed/args")
                        .and_then(|v| v.as_array())
                        .into_iter()
                        .flatten()
                        .map(|x| render(x.get("type").unwrap_or(&Value::Null), &doc["paths"]))
                        .collect();
                    constraints.push(json!({
                        "bound": join_path(&outer_path_entry["path"]),
                        "name": c["name"],
                        "id": t["id"],
                        "args": args,
                    }));
                }
            }
        }
    }
    constraints
}

#[derive(Clone)]
pub struct TraitInfo {
    pub pid: String,
    pub doc: Rc<Value>,
    pub item: Value,
    pub id: Value,
    pub path: String,
    pub base: String,
    pub base_pid: Option<String>,
    pub required: Vec<Value>,
    pub constraints: Vec<Value>,
}

#[derive(Clone)]
pub struct ImplInfo {
    pub pid: String,
    pub doc: Rc<Value>,
    pub item: Value,
    pub trait_path: String,
    pub ty: Value,
    pub ty_path: String,
    pub generic: bool,
}

#[derive(Clone)]
pub struct PlaceInfo {
    pub file: PathBuf,
    pub parent: Option<PathBuf>,
    pub beside: bool,
    pub trait_name: String,
    pub ty_name: String,
    pub edition: String,
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let ft = entry.file_type()?;
        if ft.is_dir() {
            collect_rs_files(&path, out)?;
        } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The packages of a workspace and their dependencies, for writing the templates of the lawful
/// implementations that the selected packages lack.
pub struct Scaffolder {
    pub root: PathBuf,
    pub out: PathBuf,
    pub cfg: Config,
    pub by_id: BTreeMap<String, Value>,
    pub members: BTreeSet<String>,
    pub crate_of: BTreeMap<String, Option<String>>,
    pub by_crate: BTreeMap<String, String>,
    pub deps: BTreeMap<String, BTreeSet<String>>,
    pub chosen: BTreeSet<String>,
}

impl Scaffolder {
    pub fn new(root: &Path, out: &Path, cfg: &Config, selected: &[String]) -> Result<Self> {
        let meta = full_metadata(root)?;
        let mut by_id = BTreeMap::new();
        let mut crate_of = BTreeMap::new();
        let mut by_crate = BTreeMap::new();
        for p in meta["packages"].as_array().into_iter().flatten() {
            let pid = p["id"].as_str().unwrap_or("").to_string();
            let crate_name = p["targets"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|t| {
                    t["kind"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .any(|k| matches!(k.as_str(), Some("lib" | "rlib")))
                })
                .and_then(|t| t["name"].as_str())
                .map(|n| n.replace('-', "_"));
            if let Some(ref c) = crate_name {
                by_crate.entry(c.clone()).or_insert_with(|| pid.clone());
            }
            crate_of.insert(pid.clone(), crate_name);
            by_id.insert(pid, p.clone());
        }
        let members: BTreeSet<String> = meta["workspace_members"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|v| v.as_str().map(String::from))
            .collect();
        let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for n in meta
            .pointer("/resolve/nodes")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let nid = n["id"].as_str().unwrap_or("").to_string();
            let dset: BTreeSet<String> = n["deps"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|d| d["pkg"].as_str().map(String::from))
                .collect();
            deps.insert(nid, dset);
        }
        let sel_set: HashSet<&str> = selected.iter().map(String::as_str).collect();
        let chosen: BTreeSet<String> = members
            .iter()
            .filter(|pid| {
                crate_of.get(*pid).and_then(|c| c.as_ref()).is_some()
                    && (sel_set.is_empty()
                        || by_id
                            .get(*pid)
                            .and_then(|p| p["name"].as_str())
                            .is_some_and(|n| sel_set.contains(n)))
            })
            .cloned()
            .collect();
        Ok(Self {
            root: root.to_path_buf(),
            out: out.to_path_buf(),
            cfg: cfg.clone(),
            by_id,
            members,
            crate_of,
            by_crate,
            deps,
            chosen,
        })
    }

    /// Write the private rustdoc JSON of the packages `pids`.
    pub fn document(&self, pids: &BTreeSet<String>) -> Result<()> {
        let mut specs: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for p in pids {
            if let Some(pkg) = self.by_id.get(p) {
                let key = format!(
                    "{}@{}",
                    pkg["name"].as_str().unwrap_or(""),
                    pkg["version"].as_str().unwrap_or("")
                );
                let feats = pkg["features"]
                    .as_object()
                    .map(|m| m.keys().cloned().collect())
                    .unwrap_or_default();
                specs.insert(key, feats);
            }
        }
        document_packages(&self.root, &self.out, &self.cfg, &specs)
    }

    /// The private rustdoc JSON of a package, which `document` wrote.
    pub fn doc_of(&self, pid: &str) -> Result<Rc<Value>> {
        let crate_name = self
            .crate_of
            .get(pid)
            .and_then(|c| c.as_deref())
            .ok_or_else(|| LawfulError::msg(format!("no library crate for {pid}")))?;
        let data = fs::read(
            self.out
                .join("cargo/doc")
                .join(format!("{crate_name}.json")),
        )?;
        Ok(Rc::new(serde_json::from_slice(&data)?))
    }

    /// The crates that define `Lawful*` traits: the chosen packages and their dependencies whose
    /// source declares one.
    pub fn lawful_crates(&self) -> Result<BTreeSet<String>> {
        let mut reach: BTreeSet<String> = BTreeSet::new();
        let mut todo: Vec<String> = self.chosen.iter().cloned().collect();
        while let Some(pid) = todo.pop() {
            if reach.insert(pid.clone())
                && let Some(dset) = self.deps.get(&pid)
            {
                todo.extend(dset.iter().cloned());
            }
        }
        let trait_re = Regex::new(r"\btrait\s+Lawful").unwrap();
        let mut lawful = BTreeSet::new();
        for pid in reach {
            if self.crate_of.get(&pid).and_then(|c| c.as_ref()).is_none() {
                continue;
            }
            let Some(manifest) = self
                .by_id
                .get(&pid)
                .and_then(|p| p["manifest_path"].as_str())
            else {
                continue;
            };
            let src = Path::new(manifest)
                .parent()
                .unwrap_or(Path::new("."))
                .join("src");
            if !src.is_dir() {
                continue;
            }
            let mut rs_files = Vec::new();
            collect_rs_files(&src, &mut rs_files)?;
            let mut has_trait = false;
            for p in rs_files {
                let bytes = fs::read(&p)?;
                let text = String::from_utf8_lossy(&bytes);
                if trait_re.is_match(&text) {
                    has_trait = true;
                    break;
                }
            }
            if has_trait {
                lawful.insert(pid);
            }
        }
        Ok(lawful)
    }

    /// Each `Lawful*` trait of the crates `lawful` that has a base: its first supertrait that is
    /// not lawful itself, which names the types the trait is for.
    pub fn traits(&self, lawful: &BTreeSet<String>) -> Result<Vec<TraitInfo>> {
        let mut traits = Vec::new();
        for lpid in lawful {
            let doc = self.doc_of(lpid)?;
            let Some(index) = doc["index"].as_object() else {
                continue;
            };
            for (tid, item) in index {
                let Some(trait_inner) = item.pointer("/inner/trait") else {
                    continue;
                };
                if item["crate_id"].as_u64() != Some(0)
                    || !item["name"].as_str().unwrap_or("").starts_with("Lawful")
                {
                    continue;
                }
                let base = trait_inner["bounds"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|b| b.pointer("/trait_bound/trait"))
                    .find(|t| {
                        !t["path"]
                            .as_str()
                            .unwrap_or("")
                            .rsplit("::")
                            .next()
                            .unwrap_or("")
                            .starts_with("Lawful")
                    });
                let base_known = base
                    .and_then(|b| b.get("id"))
                    .and_then(id_key)
                    .and_then(|k| doc["paths"].get(&k));
                let Some(known) = base_known else {
                    status_color(
                        "Unmatched",
                        &format!(
                            "{}: no supertrait names the types it is for",
                            item["name"].as_str().unwrap_or("")
                        ),
                        "1;33",
                    );
                    continue;
                };
                let known_crate_id = known["crate_id"].as_u64().unwrap_or(0);
                let base_crate = if known_crate_id != 0 {
                    doc["external_crates"]
                        .get(known_crate_id.to_string())
                        .and_then(|c| c["name"].as_str())
                        .unwrap_or("")
                        .to_string()
                } else {
                    self.crate_of
                        .get(lpid)
                        .and_then(|c| c.as_deref())
                        .unwrap_or("")
                        .to_string()
                };
                let id_val = tid
                    .parse::<u64>()
                    .map(|n| Value::Number(n.into()))
                    .unwrap_or_else(|_| Value::String(tid.clone()));
                let path = doc["paths"]
                    .get(tid)
                    .map(|p| join_path(&p["path"]))
                    .unwrap_or_default();
                traits.push(TraitInfo {
                    pid: lpid.clone(),
                    doc: Rc::clone(&doc),
                    item: item.clone(),
                    id: id_val,
                    path,
                    base: join_path(&known["path"]),
                    base_pid: self.by_crate.get(&base_crate).cloned(),
                    required: required_methods(&doc, trait_inner),
                    constraints: lawful_constraints(&doc, trait_inner),
                });
            }
        }
        Ok(traits)
    }

    /// The local implementations of traits for named types in the packages `pids`: of each base,
    /// to match, and of each `Lawful*` trait, to skip.
    pub fn implementations(&self, pids: &BTreeSet<String>) -> Result<Vec<ImplInfo>> {
        let mut impls = Vec::new();
        for pid in pids {
            let doc = self.doc_of(pid)?;
            let Some(index) = doc["index"].as_object() else {
                continue;
            };
            for item in index.values() {
                let Some(impl_obj) = item.pointer("/inner/impl") else {
                    continue;
                };
                if item["crate_id"].as_u64() != Some(0)
                    || impl_obj.get("trait").is_none_or(|v| v.is_null())
                    || impl_obj.get("blanket_impl").is_some_and(|v| !v.is_null())
                    || impl_obj.get("is_synthetic").and_then(|v| v.as_bool()) == Some(true)
                {
                    continue;
                }
                let trait_known = impl_obj
                    .pointer("/trait/id")
                    .and_then(id_key)
                    .and_then(|k| doc["paths"].get(&k));
                let ty = impl_obj.pointer("/for/resolved_path");
                let (Some(trait_entry), Some(ty_obj)) = (trait_known, ty) else {
                    continue;
                };
                let ty_path = ty_obj
                    .get("id")
                    .and_then(id_key)
                    .and_then(|k| doc["paths"].get(&k))
                    .map(|known| join_path(&known["path"]))
                    .unwrap_or_else(|| ty_obj["path"].as_str().unwrap_or("").to_string());
                let has_params = impl_obj
                    .pointer("/generics/params")
                    .and_then(|v| v.as_array())
                    .is_some_and(|a| !a.is_empty());
                let has_args = ty_obj.get("args").is_some_and(|v| !v.is_null());
                impls.push(ImplInfo {
                    pid: pid.clone(),
                    doc: Rc::clone(&doc),
                    item: item.clone(),
                    trait_path: join_path(&trait_entry["path"]),
                    ty: ty_obj.clone(),
                    ty_path,
                    generic: has_params || has_args,
                });
            }
        }
        Ok(impls)
    }

    /// Where the template of `trait_info` for the type of `impl_info` goes, and how it names the
    /// trait and the type there: beside the type (in `lawful.rs`, which `parent` then declares)
    /// when the type's crate depends on the trait's, and after the trait otherwise. `None`, with
    /// the reason reported, when no workspace crate names both.
    pub fn place(&self, trait_info: &TraitInfo, impl_info: &ImplInfo) -> Result<Option<PlaceInfo>> {
        let name = trait_info.item["name"].as_str().unwrap_or("");
        let host = &impl_info.pid;
        let lpid = &trait_info.pid;
        let beside = host != lpid
            && self.members.contains(host)
            && self.deps.get(host).is_some_and(|d| d.contains(lpid));
        if !beside && !self.members.contains(lpid) {
            status_color(
                "Skipped",
                &format!(
                    "{name} for {}: no workspace crate names both",
                    impl_info.ty_path
                ),
                "1;33",
            );
            return Ok(None);
        }
        let ty_crate = impl_info.ty_path.split("::").next().unwrap_or("");
        let (file, parent, trait_name) = if beside {
            let span_file = Path::new(impl_info.item["span"]["filename"].as_str().unwrap_or(""));
            let parent_path = if span_file.is_absolute() {
                span_file.to_path_buf()
            } else {
                self.root.join(span_file)
            };
            let parent_dir = parent_path.parent().unwrap_or(Path::new("."));
            let file_name = parent_path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("");
            let file_path = if matches!(file_name, "lib.rs" | "mod.rs" | "main.rs") {
                parent_dir.join("lawful.rs")
            } else {
                let stem = parent_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("");
                parent_dir.join(stem).join("lawful.rs")
            };
            let tname =
                public_path(&trait_info.doc, &trait_info.id).unwrap_or_else(|| name.to_string());
            (file_path, Some(parent_path), tname)
        } else {
            let span_file = Path::new(trait_info.item["span"]["filename"].as_str().unwrap_or(""));
            let file_path = if span_file.is_absolute() {
                span_file.to_path_buf()
            } else {
                self.root.join(span_file)
            };
            (file_path, None, name.to_string())
        };

        let short = impl_info.ty_path.rsplit("::").next().unwrap_or("");
        let defined_filename = impl_info
            .ty
            .get("id")
            .and_then(id_key)
            .and_then(|k| impl_info.doc["index"].get(&k))
            .and_then(|i| i.pointer("/span/filename"))
            .and_then(|v| v.as_str());
        let impl_filename = impl_info
            .item
            .pointer("/span/filename")
            .and_then(|v| v.as_str());
        let file_text = if file.exists() {
            fs::read_to_string(&file)?
        } else {
            String::new()
        };
        let target_pid = if beside { host } else { lpid };
        let target_crate = self
            .crate_of
            .get(target_pid)
            .and_then(|c| c.as_deref())
            .unwrap_or("");

        let ty_name = if beside && defined_filename.is_some() && defined_filename == impl_filename {
            format!("super::{short}")
        } else if imports(&file_text, short) {
            short.to_string()
        } else if ty_crate == target_crate {
            let rest: Vec<&str> = impl_info.ty_path.split("::").skip(1).collect();
            format!("crate::{}", rest.join("::"))
        } else {
            let impl_crate = self
                .crate_of
                .get(&impl_info.pid)
                .and_then(|c| c.as_deref())
                .unwrap_or("");
            let pub_ty = if impl_crate == ty_crate {
                public_path(&impl_info.doc, &impl_info.ty["id"])
            } else {
                None
            };
            pub_ty.unwrap_or_else(|| impl_info.ty_path.clone())
        };
        let edition = self
            .by_id
            .get(target_pid)
            .and_then(|p| p["edition"].as_str())
            .unwrap_or("2021")
            .to_string();
        Ok(Some(PlaceInfo {
            file,
            parent,
            beside,
            trait_name,
            ty_name,
            edition,
        }))
    }

    /// The text of the implementation of `trait_info` for the type of `impl_info`, each required
    /// method a `todo!()`, followed by those of the lawful traits that `trait_info` requires of
    /// its associated types.
    pub fn template(
        &self,
        trait_info: &TraitInfo,
        impl_info: &ImplInfo,
        impls: &[ImplInfo],
        place: &PlaceInfo,
    ) -> Result<String> {
        let short = impl_info.ty_path.rsplit("::").next().unwrap_or("");
        let methods = stubs(&self.root, &trait_info.required)?;
        let base_short = trait_info.base.rsplit("::").next().unwrap_or("");
        let base = if base_short == short {
            trait_info.base.as_str()
        } else {
            base_short
        };
        let todo = if !methods.is_empty() {
            "Replace\n/// each `todo!()` with what production computes, then prove the trait laws with\n/// `cargo lawful check`.\n"
        } else {
            "Prove its\n/// trait laws with `cargo lawful check`, or remove it if they do not hold of the type.\n"
        };
        let header = if impl_info.generic {
            generic_header(&self.root, &impl_info.item["span"], &place.trait_name)?
        } else {
            format!("impl {} for {} {{", place.trait_name, place.ty_name)
        };
        let mut out = format!(
            "/// Scaffolded by `cargo lawful init`: `{short}` implements `{base}`. {todo}{}{header}{}}}\n",
            if methods.is_empty() { "" } else { ALLOW_UNUSED },
            if methods.is_empty() {
                String::new()
            } else {
                format!("\n{}", methods.join("\n"))
            }
        );
        for c in &trait_info.constraints {
            out.push_str(&self.constraint_template(trait_info, impl_info, impls, place, c)?);
        }
        Ok(out)
    }

    /// The implementation of the lawful trait of the constraint `c` for the associated type that
    /// the type of `impl_info` gives it, or nothing, with the reason reported.
    pub fn constraint_template(
        &self,
        trait_info: &TraitInfo,
        impl_info: &ImplInfo,
        impls: &[ImplInfo],
        place: &PlaceInfo,
        c: &Value,
    ) -> Result<String> {
        let name = trait_info.item["name"].as_str().unwrap_or("");
        let short = impl_info.ty_path.rsplit("::").next().unwrap_or("");
        let c_bound = c["bound"].as_str().unwrap_or("");
        let c_name = c["name"].as_str().unwrap_or("");
        let bound = impls
            .iter()
            .find(|i| i.trait_path == c_bound && i.ty_path == impl_info.ty_path);
        let assoc = bound.and_then(|b| {
            b.item
                .pointer("/inner/impl/items")
                .and_then(|v| v.as_array())
                .into_iter()
                .flatten()
                .filter_map(|i| {
                    let k = id_key(i)?;
                    impl_info.doc["index"].get(&k)
                })
                .find(|x| {
                    x["name"].as_str() == Some(c_name) && x.pointer("/inner/assoc_type").is_some()
                })
        });
        let ctrait = c
            .get("id")
            .and_then(id_key)
            .and_then(|k| trait_info.doc["index"].get(&k));
        let assoc_ty = assoc
            .and_then(|a| a.pointer("/inner/assoc_type/type"))
            .filter(|v| !v.is_null());
        let (Some(assoc_ty), Some(ctrait)) = (assoc_ty, ctrait) else {
            let label = ctrait
                .and_then(|t| t["name"].as_str())
                .map(String::from)
                .unwrap_or_else(|| id_key(&c["id"]).unwrap_or_default());
            status_color(
                "Skipped",
                &format!(
                    "{label} for the {c_name} of {}: write it by hand",
                    impl_info.ty_path
                ),
                "1;33",
            );
            return Ok(String::new());
        };
        let target = render(assoc_ty, &impl_info.doc["paths"]);
        let ctrait_name = ctrait["name"].as_str().unwrap_or("");
        let cname = if place.beside {
            public_path(&trait_info.doc, &c["id"]).unwrap_or_else(|| ctrait_name.to_string())
        } else {
            ctrait_name.to_string()
        };
        let args: String = c["args"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|x| x.as_str())
            .map(|x| {
                if x == "Self" {
                    place.ty_name.as_str()
                } else {
                    x
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        let cmethods = stubs(
            &self.root,
            &required_methods(&trait_info.doc, &ctrait["inner"]["trait"]),
        )?;
        let generics = if args.is_empty() {
            String::new()
        } else {
            format!("<{args}>")
        };
        let body = if cmethods.is_empty() {
            String::new()
        } else {
            format!("\n{}", cmethods.join("\n"))
        };
        Ok(format!(
            "\n/// Scaffolded by `cargo lawful init`: `{name}` requires the `{c_name}` of `{short}`\n/// to implement `{ctrait_name}`. Its defaults say the trait laws hold of every value: override\n/// a method where they do not.\n{}impl {cname}{generics} for {target} {{{body}}}\n",
            if cmethods.is_empty() {
                ""
            } else {
                ALLOW_UNUSED
            }
        ))
    }

    /// Write the templates `items` of one file: `(the line after which one goes, or None for the
    /// end, the template, the file that must declare the module)`. With `use_parent` the file
    /// names what its parent module names.
    pub fn write(
        &self,
        file: &Path,
        items: &[(Option<usize>, String, Option<PathBuf>)],
        use_parent: bool,
        edition: &str,
    ) -> Result<()> {
        let mut lines: Vec<String> = if file.exists() {
            let content = fs::read_to_string(file)?;
            content.split_inclusive('\n').map(String::from).collect()
        } else {
            vec![
                "//! Implementations of lawful traits, scaffolded by `cargo lawful init`.\n".into(),
            ]
        };
        let use_super_re = Regex::new(r"^\s*use super::\*;").unwrap();
        if use_parent && !lines.iter().any(|l| use_super_re.is_match(l)) {
            let at = lines
                .iter()
                .position(|l| !l.starts_with("//!"))
                .unwrap_or(lines.len());
            lines.splice(at..at, ["\n".to_string(), "use super::*;\n".to_string()]);
        }
        // Reversed, so templates after the same line keep their order.
        let mut positioned: Vec<(usize, &str)> = items
            .iter()
            .rev()
            .filter_map(|(after, tpl, _)| after.map(|a| (a, tpl.as_str())))
            .collect();
        positioned.sort_by(|a, b| b.0.cmp(&a.0));
        for (after, template) in positioned {
            let idx = after.min(lines.len());
            lines.splice(idx..idx, ["\n".to_string(), template.to_string()]);
        }
        let mut text = lines.concat();
        for (after, template, _) in items {
            if after.is_none() {
                text = format!("{}\n\n{template}", text.trim_end_matches('\n'));
            }
        }
        if let Some(parent) = file.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(file, text)?;
        for (_, _, parent) in items {
            if let Some(p) = parent {
                insert_mod(p, "lawful")?;
            }
        }
        // Lay out the templates as rustfmt does; the configuration of the workspace applies.
        let _ = attempt(
            &self.root,
            &[
                "rustfmt".into(),
                "--edition".into(),
                edition.to_string(),
                file.to_string_lossy().into_owned(),
            ],
            None,
            (0.0, 1.0),
            &[],
        )?;
        Ok(())
    }
}

/// Write a template implementation of each `Lawful*` trait for each type that implements the
/// trait's base, its first supertrait that is not lawful itself (`Block` for `LawfulBlock`), when
/// the type has none yet. Each required method of a template is `todo!()`, so its trait laws are
/// unprovable until it is filled in. A template goes into a module `lawful` beside the type when
/// the type's crate depends on the trait's, and after the trait otherwise.
pub fn scaffold_impls(root: &Path, out: &Path, cfg: &Config, selected: &[String]) -> Result<()> {
    let scaffolder = Scaffolder::new(root, out, cfg, selected)?;
    let chosen = scaffolder.chosen.clone();
    let lawful = scaffolder.lawful_crates()?;
    if lawful.is_empty() {
        return Ok(());
    }
    let chosen_or_lawful: BTreeSet<String> = chosen.union(&lawful).cloned().collect();
    scaffolder.document(&chosen_or_lawful)?;
    let traits = scaffolder.traits(&lawful)?;
    if traits.is_empty() {
        return Ok(());
    }
    let bases: BTreeSet<String> = traits
        .iter()
        .filter_map(|t| t.base_pid.clone())
        .filter(|pid| !chosen_or_lawful.contains(pid))
        .collect();
    scaffolder.document(&bases)?;
    let all_pids: BTreeSet<String> = chosen_or_lawful.union(&bases).cloned().collect();
    let mut impls = scaffolder.implementations(&all_pids)?;
    let mut done: HashSet<(String, String)> = impls
        .iter()
        .map(|i| (i.trait_path.clone(), i.ty_path.clone()))
        .collect();
    impls.sort_by(|a, b| a.ty_path.cmp(&b.ty_path));

    // Files of generic templates beside their type, which name what the parent module names.
    let mut edits: BTreeMap<PathBuf, Vec<(Option<usize>, String, Option<PathBuf>)>> =
        BTreeMap::new();
    let mut glob: HashSet<PathBuf> = HashSet::new();
    let mut editions: BTreeMap<PathBuf, String> = BTreeMap::new();

    for trait_info in &traits {
        let name = trait_info.item["name"].as_str().unwrap_or("");
        for impl_info in &impls {
            if impl_info.trait_path != trait_info.base
                || done.contains(&(trait_info.path.clone(), impl_info.ty_path.clone()))
                || (!chosen.contains(&impl_info.pid) && !chosen.contains(&trait_info.pid))
            {
                continue;
            }
            if impl_info.generic && !chosen.contains(&impl_info.pid) {
                status_color(
                    "Skipped",
                    &format!("{name} for generic {}: write it by hand", impl_info.ty_path),
                    "1;33",
                );
                continue;
            }
            let Some(place) = scaffolder.place(trait_info, impl_info)? else {
                continue;
            };
            let file = place.file.clone();
            let after = if place.beside {
                None
            } else {
                Some(trait_info.item["span"]["end"][0].as_u64().unwrap_or(0) as usize)
            };
            let tpl = scaffolder.template(trait_info, impl_info, &impls, &place)?;
            edits
                .entry(file.clone())
                .or_default()
                .push((after, tpl, place.parent.clone()));
            if impl_info.generic && place.beside {
                glob.insert(file.clone());
            }
            editions.insert(file.clone(), place.edition.clone());
            done.insert((trait_info.path.clone(), impl_info.ty_path.clone()));
            let shown = file.strip_prefix(root).unwrap_or(&file);
            status(
                "Scaffolded",
                &format!("{name} for {} in {}", impl_info.ty_path, shown.display()),
            );
        }
    }
    for (file, items) in &edits {
        let edition = editions.get(file).map(String::as_str).unwrap_or("2021");
        scaffolder.write(file, items, glob.contains(file), edition)?;
    }
    Ok(())
}
