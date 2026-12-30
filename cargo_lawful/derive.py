"""The options that repair an extraction, derived from the failures of Charon, Aeneas and Lean."""

import hashlib
import json
import re

from .config import capped_rustflags, package_cfg, VERSION
from .term import Failure, Progress, quietly, run, show_failure, status
from .store import load, save
from .tools import tools_paths
from .patterns import hints, name_pattern, simple_pattern, span_of, STD, trait_path
from .models import build_models, model_crates
from .lean import project
from .extraction import charon_options, extract, extraction_root, implied_opaque

# cargo lawful init writes lawful.toml for a workspace and the Charon options its extraction
# needs. The rest of the options are choices about the proofs, which it does not make: which
# functions of dependencies to extract rather than leave opaque (--include) and which opaque
# functions the trait laws may assume deterministic and total (-abstract-externals).

ROUNDS = 12
# A location that Aeneas reports with an error, or as a use of a definition it could not
# translate, and an error of Lean in the generated code.
LOCATION = re.compile(r"^Source: '([^']*)', lines (\d+):(\d+)-(\d+):(\d+)", re.M)
LEAN_ERROR = re.compile(r"^error: \S*?/Gen/(\w+)\.lean:(\d+):\d+: (.*)$", re.M)


def uncalled_methods(crate):
    """The methods, by the path of their trait, that no code reachable from where the extraction
    starts calls or names. A call of a method that is not resolved may run that of every
    implementation that reachable code names. Were the answer wrong, Charon would report the call of
    a method that is left out."""
    # Charon interns types, trait references and spans apart, each from the number 0: a trait
    # reference is what a binder or a call of a method holds. Spans name nothing.
    interned = {}

    def shared(node, reference):
        """The values that an interned node may stand for."""
        return [v for v in interned.get(node.get("Deduplicated"), ())
                if (isinstance(v, dict) and "trait_decl_ref" in v) == reference]

    nodes = [crate]
    while nodes:
        node = nodes.pop()
        if isinstance(node, dict):
            pair = node.get("Value")
            if isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], int):
                interned.setdefault(pair[0], []).append(pair[1])
            nodes.extend(node.values())
        elif isinstance(node, list):
            nodes.extend(node)
    traits = {t["def_id"]: trait_path(t) for t in crate["trait_decls"] if t}
    impls = {i["def_id"]: i for i in crate["trait_impls"] if i and i["impl_trait"]["id"] in traits}
    functions = {f["def_id"]: f for f in crate["fun_decls"] if f}
    methods_of = {}  # function -> the methods it is: a call that Charon resolved names the function
    for decl in [t for t in crate["trait_decls"] if t] + list(impls.values()):
        trait = traits[decl["impl_trait"]["id"] if "impl_trait" in decl else decl["def_id"]]
        for index, method in enumerate(decl["methods"]):
            body = method and method["skip_binder"]
            body = body and (body.get("default") if "signature" in body else body)
            if body:
                methods_of.setdefault(body["id"], set()).add((trait, index))

    called, used, seen, shown = set(), set(), set(), set()
    # The parts of reachable code that are still to be read, and whether each is a trait reference
    # when it is interned.
    nodes = []

    def reach(function):
        if function not in seen and function in functions:
            seen.add(function)
            nodes.append((functions[function]["body"], False))

    def run(impl, index):
        methods = impl["methods"]
        if index < len(methods) and methods[index]:
            reach(methods[index]["skip_binder"]["id"])

    def call(key):
        if key not in called:
            called.add(key)
            for impl in used:
                if traits[impls[impl]["impl_trait"]["id"]] == key[0]:
                    run(impls[impl], key[1])

    def use(impl):
        if impl in impls and impl not in used:
            used.add(impl)
            for name, index in called:
                if name == traits[impls[impl]["impl_trait"]["id"]]:
                    run(impls[impl], index)
            nodes.append((impls[impl]["implied_trait_refs"], True))

    for function in functions.values():
        if function["item_meta"].get("started_from"):
            reach(function["def_id"])
    for constant in crate["global_decls"]:
        if constant and isinstance(constant.get("init"), int):
            reach(constant["init"])
    while nodes:
        node, reference = nodes.pop()
        if isinstance(node, list):
            nodes.extend((child, reference) for child in node)
        if not isinstance(node, dict):
            continue
        nodes.extend((child, key in ("skip_binder", "Trait")) for key, child in node.items()
                     if key != "span")
        if isinstance(node.get("Fun"), int):
            reach(node["Fun"])
            for key in methods_of.get(node["Fun"], ()):
                call(key)
        if isinstance(node.get("TraitImpl"), dict):
            use(node["TraitImpl"].get("id"))
        pair = node.get("Trait")
        if isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], dict) \
                and isinstance(pair[1], int):
            refs = [pair[0]["Value"][1]] if "Value" in pair[0] else \
                shared(pair[0], True) if "Deduplicated" in pair[0] else [pair[0]]
            for ref in refs:
                if (trait := ref["trait_decl_ref"]["id"]) in traits:
                    call((traits[trait], pair[1]))
        if (number := node.get("Deduplicated")) is not None and (number, reference) not in shown:
            shown.add((number, reference))
            nodes.extend((value, False) for value in shared(node, reference))
    found = {}
    for trait in crate["trait_decls"]:
        path = trait and trait_path(trait)
        # The compiler calls the methods of these traits where values are dropped.
        if not trait or path.split("::")[-1] in ("Drop", "Destruct"):
            continue
        for index, method in enumerate(trait["methods"]):
            if method and (path, index) not in called:
                found.setdefault(path, set()).add(method["skip_binder"]["name"])
    return found


class Diagnosis:
    """The Charon options that repair the failures of one extraction, and the failures they
    cannot repair. A failure in a dependency first leaves that whole crate opaque, as most
    dependencies serve the trait laws only through the signatures of their functions; then it hides a
    failing trait or leaves a failing item opaque. The crate under proof, the crates of the trait laws,
    the modeled crates and the standard library are never left opaque as a whole, and the items
    where the extraction starts never become opaque."""

    def __init__(self, out, entry, cfg):
        self.out, self.entry, self.cfg = out, entry, cfg
        self.repairs, self.stuck = {}, []
        llbc = out / f"{entry['crate']}.llbc"
        self.crate = json.loads(llbc.read_bytes())["translated"] if llbc.exists() else None
        models = {c.replace("-", "_") for c in model_crates(cfg)}
        self.protected = STD | models | {entry["crate"]} | {i["trait"].split("::")[0]
                                                           for i in entry["impls"]}
        self.funs, self.traits = [], {}
        if not self.crate:
            self.stuck.append(f"Charon wrote no translation of {entry['package']} "
                              f"(see {out / 'charon.log'})")
            return
        files = {f["id"]: f["name"]["Local"] for f in self.crate["files"]
                 if isinstance(f.get("name"), dict) and "Local" in f["name"]}
        for decl in self.crate["fun_decls"]:
            if decl and (where := span_of(decl["item_meta"])) and where[0] in files:
                self.funs.append((files[where[0]], where[1], where[2], decl["item_meta"]))
        for decl in self.crate["trait_decls"]:
            if decl:
                path = [e["Ident"][0] for e in decl["item_meta"]["name"] if "Ident" in e]
                self.traits[".".join(path)] = "::".join(path)

    def blame(self, pattern, why, trait=False, started=False):
        # Charon names the n-th anonymous item of a module (const _: () = ...) _#n, which its
        # patterns cannot say: _ matches it.
        """Record the option that leaves pattern out, or that it is stuck: a whole crate that is not
        protected becomes opaque, a trait is hidden, an item becomes opaque, and what the
        extraction starts from or what already has the option can only be reported."""
        pattern = re.sub(r"\b_#\d+\b", "_", pattern)
        crate = pattern.split("::")[0]
        whole = f"--opaque={crate}::*"
        if crate not in self.protected and whole not in self.cfg["charon"] \
                and f"--include={crate}::*" not in self.cfg["charon"]:
            self.repairs.setdefault(whole, why)
        elif started:
            self.stuck.append(f"{pattern}, where extraction starts: {why}")
        else:
            option = f"--hide-traits={pattern}" if trait else f"--opaque={pattern}"
            if option in self.cfg["charon"]:
                self.stuck.append(f"{pattern} ({option} given): {why}")
            else:
                self.repairs.setdefault(option, why)

    def rejected_traits(self):
        """The traits that Charon or Aeneas rejects, or a method of which."""
        found = {trait_path(t) for t in self.crate["trait_decls"]
                 if t and (t["item_meta"].get("has_errors") or any(
                     m and m["skip_binder"]["item_meta"].get("has_errors") for m in t["methods"]))}
        text = self.aeneas_log()
        files = {f["id"]: next(iter(f["name"].values())) for f in self.crate["files"]
                 if isinstance(f.get("name"), dict)}
        spans = [(files.get(where[0]), where[1], where[2], trait_path(t))
                 for t in self.crate["trait_decls"] if t and (where := span_of(t["item_meta"]))]
        for block in re.split(r"^(?=\[(?:Error|Warn |Info )\])", text, flags=re.M):
            if block.startswith("[Error]"):
                for match in LOCATION.finditer(block):
                    path, *n = match.groups()
                    beg, end = (int(n[0]), int(n[1])), (int(n[2]), int(n[3]))
                    found |= {trait for file, first, last, trait in spans
                              if file == path and first <= beg and end <= last}
        return found

    def uncalled(self, output=""):
        """Leave out the methods that no law or trait law reaches of the traits that are rejected, or of a
        trait of the standard library, which has a model with the other methods, only the methods
        that are. A call of a method that is left out would be an error, so this assumes nothing."""
        if not self.crate:
            return
        named = set(re.findall(r"the method '(\w+)' of the trait '([\w:]*\w)", self.aeneas_log()))
        rejected = (self.lean_rejects(output) if LEAN_ERROR.search(output)
                    else self.rejected_traits() | {trait for _, trait in named})
        methods = uncalled_methods(self.crate) if rejected else {}
        for trait in sorted(rejected):
            for method in sorted(methods.get(trait, ())):
                if trait.split("::")[0] in STD and (method, trait) not in named:
                    continue
                option = f"--exclude={trait}::{method}"
                if option not in self.cfg["charon"]:
                    self.repairs.setdefault(option, f"{trait} is rejected, and nothing calls it")

    def disposable(self, meta):
        """Whether an item of the crate under proof may become opaque: a closure, or a method of
        an implementation of a standard library trait (From, Debug, ...). Its other functions
        are what the trait laws are about."""
        for elem in meta["name"]:
            impl = elem.get("Impl", {})
            if "Trait" in impl:
                found = next((d for d in self.crate["trait_impls"]
                              if d and d["def_id"] == impl["Trait"]), None)
                trait = found and self.crate["trait_decls"][found["impl_trait"]["id"]]
                name = trait and name_pattern(trait["item_meta"]["name"])
                if name and (name.split("::")[0] in STD):
                    return True
        return False

    def blame_meta(self, meta, why, trait=False):
        """Blame the item of meta, unless it is a function of the crate under proof that may not
        become opaque."""
        pattern = name_pattern(meta["name"])
        if pattern.split("::")[0] == self.entry["crate"] and not trait \
                and not self.disposable(meta):
            self.stuck.append(f"{pattern}, a function of the crate under proof: {why}")
            return
        self.blame(pattern, why, trait, meta.get("started_from", False))

    def innermost(self, path, beg, end):
        """The innermost function of the translation that holds the span, if any."""
        within = [f for f in self.funs if f[0] == path and f[1] <= beg and end <= f[2]]
        return max(within, key=lambda f: (f[1], tuple(-x for x in f[2])))[3] if within else None

    def missing_clauses(self):
        """Hide the traits whose clauses Charon could not find, which fail the items using them."""
        text = "".join((self.out / f).read_text() for f in ("charon.log", "aeneas.log")
                       if (self.out / f).exists())
        for path in sorted(set(re.findall(r"Could not find a clause for \x60Binder \{ value: <\S+ as "
                                          r"([\w:]+)(?:<[^>]*>)?>", text))):
            if "trait is hidden" in text and path.split("::")[-1] in self.hidden():
                continue
            # The message may name the trait by a reexport: find its declaration.
            known = [p for p in self.traits.values() if p.split("::")[-1] == path.split("::")[-1]]
            target = path if path in self.traits.values() or len(known) != 1 else known[0]
            option = f"--hide-traits={target}"
            if option not in self.cfg["charon"]:
                self.repairs.setdefault(option, "Charon could not find its clauses")

    def hidden(self):
        """The last names of the traits that the options hide."""
        return {o.split("=", 1)[1].split("::")[-1] for o in self.cfg["charon"]
                if o.startswith("--hide-traits=")}

    def charon(self):
        """Blame what Charon failed on: the traits whose clauses it could not find, or else the
        items it marks with errors."""
        self.missing_clauses()
        if self.repairs:
            return
        for kind in ("fun_decls", "type_decls", "global_decls", "trait_decls", "trait_impls"):
            for decl in self.crate.get(kind, []) if self.crate else []:
                if decl and decl["item_meta"].get("has_errors"):
                    self.blame_meta(decl["item_meta"], "Charon failed on it", kind == "trait_decls")

    def aeneas_log(self):
        """The log of Aeneas as plain text, one message per line."""
        log = self.out / "aeneas.log"
        # Progress bars share lines with the messages: split them off, and drop the colors.
        text = re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", log.read_text() if log.exists() else "")
        return re.sub(r"(?=\[(?:Error|Warn |Info )\])", "\n", text.replace("\r", "\n"))

    def aeneas(self):
        """Blame the function where Aeneas failed, not the ones that fail because they use it;
        when it is in the standard library, blame the uses Aeneas lists instead."""
        text = self.aeneas_log()

        def located(block):
            for match in LOCATION.finditer(block):
                path, *n = match.groups()
                meta = self.innermost(path, (int(n[0]), int(n[1])), (int(n[2]), int(n[3])))
                if meta:
                    yield meta, f"Aeneas failed at {path}:{n[0]}"

        blocks = re.split(r"^(?=\[(?:Error|Warn |Info )\])", text, flags=re.M)
        for index, block in enumerate(blocks):
            if not block.startswith("[Error]") or "previous error" in block:
                continue
            opaque_type = re.search(r"the type '([^'<]+)[^']*' because its definition is opaque", block)
            if opaque_type:
                # Code that must stay reads the fields of an opaque type: extract the type.
                option = f"--include={opaque_type.group(1)}"
                if option in self.cfg["charon"]:
                    self.stuck.append(f"{opaque_type.group(1)} stays opaque with {option}")
                else:
                    self.repairs.setdefault(option, "Aeneas reads its fields")
                continue
            found = list(located(block))
            if not found:
                # The location is in no function of the translation (a provided method, a
                # macro): the next message names the function whose body failed.
                after = blocks[index + 1] if index + 1 < len(blocks) else ""
                named = re.search(r"^Name pattern: '(.+)'$", after, re.M)
                if named and "could not compute" not in named.group(1):
                    self.blame(simple_pattern(named.group(1)), "Aeneas failed in its body")
                continue
            first, why = found[0]
            pattern = name_pattern(first["name"])
            if pattern.split("::")[0] not in STD:
                self.blame_meta(first, why)
                continue
            for other in blocks:
                if "used at the following locations" in other and pattern.split("::")[-1] in other:
                    uses = other.split("used at the following locations", 1)[1]
                    for meta, where in located(uses):
                        self.blame_meta(meta, f"{where}, a use of {pattern}")

    def declaration(self, module, line):
        """The kind and the path of the generated declaration at a line, as its doc comment has them."""
        path = self.out / "gen" / self.entry["package"] / f"{module}.lean"
        lines = path.read_text().splitlines()[:int(line)] if path.exists() else []
        doc = next((text for text in reversed(lines) if text.startswith("/-- ")), "")
        head = re.match(r"/-- ([^:]+): \[(.*)\]:?$", doc)
        return head.groups() if head else ("", re.sub(r"^/-- \[(.*)\]:?$", r"\1", doc))

    def lean_rejects(self, output):
        """The traits that Lean rejects, or an implementation or a provided method of which."""
        found, known = set(), {trait_path(t) for t in self.crate["trait_decls"] if t}
        for module, line, _ in LEAN_ERROR.findall(output):
            kind, path = self.declaration(module, line)
            if kind == "Trait implementation" and (trait := re.search(r"\{impl ([\w:]+)", path)):
                path = trait.group(1)
            found |= {trait for trait in known if path == trait or path.startswith(trait + "::")}
        return found

    def lean(self, output):
        """Blame the generated declarations Lean rejects, or the trait of a dependency that one
        names but Aeneas did not write."""
        sources, defined = {}, {}
        for module, line, message in LEAN_ERROR.findall(output):
            path = self.out / "gen" / self.entry["package"] / f"{module}.lean"
            if path not in sources:
                sources[path] = path.read_text().splitlines() if path.exists() else []
                for number, text in enumerate(sources[path], 1):
                    if m := re.match(r"(?:structure|inductive|def|opaque|axiom|class) ([\w.]+)", text):
                        defined.setdefault(m.group(1), number)
            lines = sources[path]
            unknown = re.match(r"Unknown identifier \x60([\w.]+)\x60", message)
            if unknown and defined.get(unknown.group(1), 1 << 30) < int(line):
                # An earlier declaration that Lean rejected: blame it, not its uses.
                continue
            doc = next((lines[i:i + 4] for i in range(min(int(line), len(lines)) - 1, -1, -1)
                        if lines[i].startswith("/-- ")), None)
            head = doc and re.match(r"/-- ([^:]+): \[(.*)\]$", doc[0])
            pattern = doc and next((m.group(1) for l in doc
                                    if (m := re.match(r"\s*Name pattern: \[(.*)\]$", l))), None)
            if unknown and unknown.group(1) in self.traits and (
                    not head or head.group(2).split("::")[0] in self.protected):
                # A declaration that must stay names a trait that Aeneas did not write.
                self.blame(self.traits[unknown.group(1)], f"Lean: {message}", trait=True)
            elif not head:
                self.stuck.append(f"Lean rejects {module}.lean:{line}: {message}")
            elif head.group(1) == "Trait declaration":
                self.blame(head.group(2), f"Lean: {message}", trait=True)
            elif (fields := re.match(r"impl_def: could not resolve recursive fields: \[(.*)\]",
                                     message)) and (trait := re.search(r"\{impl ([\w:]+)",
                                                                       head.group(2))):
                # The instance defines methods by the trait's provided methods, which are
                # opaque: extract them.
                for method in fields.group(1).split(","):
                    option = f"--include={trait.group(1)}::{method.strip()}"
                    if option in self.cfg["charon"]:
                        self.stuck.append(f"{head.group(2)} ({option} given): Lean: {message}")
                    else:
                        self.repairs.setdefault(option, f"Lean: {message}")
            elif head.group(2).split("::")[0] == self.entry["crate"]:
                # An item of the crate under proof stays. When it implements a trait other than
                # a lawful one, the trait laws may not need the trait: hide it.
                trait = re.search(r"\{impl ([\w:]+)", head.group(2))
                if head.group(1) == "Trait implementation" and trait \
                        and not trait.group(1).split("::")[-1].startswith("Lawful"):
                    self.blame(trait.group(1), f"Lean rejects its implementation: {message}",
                               trait=True)
                else:
                    self.stuck.append(f"{head.group(2)}, of the crate under proof: Lean: {message}")
            else:
                self.blame(pattern or head.group(2), f"Lean: {message}")


def opaque_functions(out, entry):
    """The patterns of the functions outside the standard library that the extraction leaves
    opaque: the candidates for -abstract-externals."""
    llbc = out / f"{entry['crate']}.llbc"
    crate = json.loads(llbc.read_bytes())["translated"]
    found = set()
    for decl in crate["fun_decls"]:
        if decl and decl["body"] == "Opaque" or (decl and isinstance(decl["body"], dict)
                                                  and "Opaque" in decl["body"]):
            name = decl["item_meta"]["name"]
            if name and name[0].get("Ident", [""])[0] not in ("core", "alloc", "std"):
                found.add(name_pattern(name))
    return sorted(found)


def derived_key(root, cfg):
    """What the derived options start over on: the options of Charon, the release, features and
    models, Cargo.lock and the version of cargo lawful. They keep up with changes of the sources,
    which only add options, and of -abstract-externals, which only leave opaque what is."""
    tables = {n: {k: t[k] for k in ("charon", "features", "part") if k in t}
              for n, t in cfg["package"].items()}
    digest = hashlib.sha256(json.dumps([cfg["charon"], cfg["release"], cfg["features"],
                                        cfg["models"], tables, VERSION]).encode())
    digest.update(hashlib.sha256((root / "Cargo.lock").read_bytes()).digest())
    return digest.hexdigest()


def check_lean(root, out, cfg, entry):
    """Build the extraction with Lean, without proofs: Lean rejecting it is a failure to repair
    like one of Charon or Aeneas."""
    (out / "empty").mkdir(exist_ok=True)
    lean = project(root, out, cfg, [dict(entry, proofs=str(out / "empty"))])
    progress = Progress("Checking")
    try:
        run(lean, "lake", "build", f"{entry['lib']}.Gen.Funs", progress=progress)
    finally:
        progress.clear()


def derive_and_extract(root, out, cfg, package, entry):
    """Extract, repairing each failure of Charon, Aeneas or Lean with a derived Charon option
    (see Diagnosis), until Lean builds the extraction. The derived options are kept in
    derived.json in the output directory for the next extraction."""
    path = out / "derived.json"
    key = derived_key(root, cfg)
    saved = load(path) or {}
    if saved.get("key") != key:
        saved = dict(key=key, charon={})
    options = saved["charon"].setdefault(entry["package"], [])
    cfg = package_cfg(cfg, entry["package"])
    with quietly():
        for _ in range(ROUNDS):
            try:
                generated = extract(root, out, cfg, package, entry, options)
                check_lean(root, out, cfg, entry)
                return generated
            except ValueError as error:
                failure, output = error, getattr(error, "output", "")
            given = cfg["charon"] + implied_opaque(cfg) + options
            diagnosis = Diagnosis(out, entry, dict(cfg, charon=given))
            diagnosis.uncalled(output)
            if diagnosis.repairs:
                pass
            elif LEAN_ERROR.search(output):
                diagnosis.lean(output)
            else:
                diagnosis.charon()
                diagnosis.aeneas()
            if not diagnosis.repairs:
                for line in diagnosis.stuck:
                    status("Unrepaired", line, "1;31")
                show_failure(output)
                hints(output)
                raise Failure(f"{failure}, and no derived option repairs it", output)
            options += list(diagnosis.repairs)
            # Why each option was derived, for the reports that name it.
            saved.setdefault("why", {}).setdefault(entry["package"], {}).update(diagnosis.repairs)
            save(path, saved)
            for option in diagnosis.repairs:
                verb, _, item = option.partition("=")
                status({"--hide-traits": "Hidden", "--include": "Included",
                        "--exclude": "Excluded"}.get(verb, "Opaque"),
                       item, "1;33")
        raise ValueError(f"the extraction of {package['name']} still fails after {ROUNDS} "
                         "rounds of derived options")


def without_assumptions(cfg):
    """The configuration without -abstract-externals, which init derives."""
    names, kept, i = cfg["aeneas"], [], 0
    while i < len(names):
        if names[i] == "-abstract-externals":
            i += 2
            continue
        kept.append(names[i])
        i += 1
    return dict(cfg, aeneas=kept)


def derive_assumptions(root, out, cfg, package, entry):
    """The opaque functions that the trait laws reach: a function the trait laws call must return for a trait law
    to return true. Charon translates with --monomorphize from the lawful implementations, so
    each call is resolved to the function it runs and only the functions the trait laws reach are
    translated. The standard library (modeled in Aeneas's library), the modeled crates and the
    glue of the compiler (drops) are left out.

    The standard library also calls back into the crate: PartialEq::ne calls eq, Option::map
    its closure. A translation that leaves its bodies opaque misses those calls, and one that
    extracts them misses the calls of bodies Charon fails on. The list is the union of both:
    every opaque function of the first, and of the second those that code outside the standard
    library calls, as the standard library itself reaches libc and the like."""
    cfg = package_cfg(cfg, entry["package"])
    charon, _ = tools_paths(cfg)
    derived = (load(out / "derived.json") or {}).get("charon", {}).get(entry["package"], [])
    models = build_models(root, out, cfg, entry["cargo"])
    skip = STD | {c.replace("-", "_") for c in model_crates(cfg)}
    progress = Progress("Deriving")
    found = set()
    for step, extra in enumerate(([], ["--include=core::*", "--include=alloc::*",
                                       "--include=std::*"])):
        llbc = out / f"{package['crate']}.mono{step}.llbc"
        # The preset of Aeneas shares tuple declarations, which --monomorphize cannot.
        run(extraction_root(root, out, cfg), charon, "cargo", "--monomorphize", *extra, "--dest-file", llbc,
            *charon_options(cfg, package, entry, models, derived),
            CARGO_TARGET_DIR=out / "cache/charon", RUSTFLAGS=capped_rustflags(),
            progress=progress,
            span=(step / 2, (step + 1) / 2))
        crate = json.loads(llbc.read_bytes())["translated"]
        funs = {f["def_id"]: f for f in crate["fun_decls"] if f}

        def has_body(f):
            return isinstance(f["body"], dict) and ("Structured" in f["body"]
                                                     or "Unstructured" in f["body"])

        def crate_of(f):
            return f["item_meta"]["name"][0].get("Ident", [""])[0]

        def assumed(f):
            name = f["item_meta"]["name"]
            if has_body(f) or crate_of(f) in skip or any("Builtin" in e for e in name):
                return None
            return "::".join(e["Ident"][0] if "Ident" in e else "_" for e in name
                             if "Instantiated" not in e)

        if not extra:
            found |= {p for f in funs.values() if (p := assumed(f))}
            continue
        traits = tuple(i["trait"] + "::" for i in entry["impls"])
        roots = [i for i, f in funs.items() if f["item_meta"].get("started_from")
                 or name_pattern(f["item_meta"]["name"]).startswith(traits)]
        seen, todo = set(), [(r, None) for r in roots]
        while todo:
            i, caller = todo.pop()
            f = funs.get(i)
            if not f:
                continue
            if not has_body(f):
                if (p := assumed(f)) and caller is not None and crate_of(funs[caller]) not in STD:
                    found.add(p)
                continue
            if i not in seen:
                seen.add(i)
                todo += [(int(x), i) for x in re.findall(r'"Fun": (\d+)', json.dumps(f["body"]))]
    progress.clear()
    return sorted(found)


def array_span(text, key):
    """The span of the brackets of the top-level array key in TOML text, or None."""
    start = re.search(rf"^{re.escape(key)}\s*=\s*\[", text, re.M)
    if not start:
        return None
    i = start.end()
    while text[i] != "]":
        if text[i] == "#":
            i = text.index("\n", i)
        elif text[i] in "\"'":
            quote = text[i]
            i += 1
            while text[i] != quote:
                i += 2 if text[i] == "\\" and quote == '"' else 1
        i += 1
    return start.end() - 1, i + 1


def write_assumptions(path, cfg, patterns):
    """Replace the -abstract-externals of lawful.toml with the derived ones, keeping its other
    options of Aeneas."""
    kept = without_assumptions(cfg)["aeneas"]
    body = "".join(f"  {json.dumps(o)},\n" for o in kept)
    body += ("  # Derived by cargo lawful init (--monomorphize): the opaque functions the trait laws reach.\n"
             "  # Each is an assumption that the function is deterministic and returns on every\n"
             "  # input: review it, or --include the function and prove it instead.\n")
    body += "".join(f'  "-abstract-externals", {json.dumps(p)},\n' for p in patterns)
    text = path.read_text()
    span = array_span(text, "aeneas")
    if span:
        text = text[:span[0]] + "[\n" + body + "]" + text[span[1]:]
    else:
        table = re.search(r"^\[", text, re.M)
        at = table.start() if table else len(text)
        text = text[:at] + "aeneas = [\n" + body + "]\n\n" + text[at:]
    path.write_text(text)
