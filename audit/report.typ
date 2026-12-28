// The audit report of cargo lawful as a PDF: typst compile --input data=<report.json> report.typ.
// The data is the JSON that audit/report.py writes with --format json, beside this file.

#let data = json(sys.inputs.at("data", default: "report.json"))

#let ink = rgb("#111")
#let body = rgb("#333")
#let muted = rgb("#666")
#let rule = rgb("#222")
#let grid-line = rgb("#dedede")
#let panel = rgb("#fafafa")
#let border = rgb("#d6d6d6")
#let baseline = rgb("#c4c4c4")
#let blue = rgb("#2424d4")
#let green = rgb("#0e8f3e")
#let green-tint = rgb("#e9f5ec")
#let red = rgb("#d9251c")
#let red-tint = rgb("#fdecec")
#let neutral = rgb("#555")
#let neutral-tint = rgb("#eceef2")

#set document(title: "Lawful audit report: " + data.packages.map(p => p.package).join(", "))
#set page(
  paper: "a4",
  margin: (x: 16mm, top: 16mm, bottom: 18mm),
  footer: context text(size: 7pt, fill: muted)[
    cargo lawful #data.metadata.cargo_lawful_version
    #h(1fr)
    #counter(page).display("1 / 1", both: true)
  ],
)
#set text(font: "DejaVu Sans Mono", size: 7.5pt, fill: body)
#set par(leading: 0.55em, justify: false)

// A long path breaks after its separators.
#let breakable(s) = s.replace("::", "::\u{200B}").replace("/", "/\u{200B}").replace(",", ",\u{200B}")
#let code(s) = text(fill: ink, breakable(s))
// A long name in a narrow column also breaks after an underscore.
#let name(s) = text(fill: ink, breakable(s).replace("_", "_\u{200B}"))
// Text with `code` spans, as the Markdown report writes it.
#let marked(s) = s.split("`").enumerate().map(((i, part)) => if calc.odd(i) { code(part) } else { part }).join()
#let badge(label, stroke, tint) = box(
  fill: tint, stroke: 0.6pt + stroke, radius: 3pt, inset: (x: 4pt, y: 2pt), baseline: 2pt,
  text(fill: stroke, size: 6.5pt, label),
)
#let title(s) = text(size: 15pt, fill: ink, weight: "bold", s)
#let section(s) = block(above: 16pt, below: 8pt, width: 100%, stroke: (bottom: 1pt + rule), inset: (bottom: 4pt),
  text(size: 11pt, fill: ink, weight: "bold", s))
#let subsection(s) = block(above: 12pt, below: 6pt, text(size: 9pt, fill: ink, weight: "bold", s))
#let label(s) = text(fill: muted, s)
#let location(law) = if law.file != none and law.lines != none {
  label(law.file + ":" + str(law.lines.at(0)) + "-" + str(law.lines.at(1)))
}
// The share of lawful lines as a bar: what an auditor reads, against what Lean proves about.
#let share(counts) = {
  let width = 44pt
  let part = width * counts.lawful_percent / 100
  box(baseline: -1pt, stack(dir: ltr,
    rect(width: part, height: 5pt, fill: blue, radius: (left: 1pt)),
    rect(width: width - part, height: 5pt, fill: baseline, radius: (right: 1pt)),
  ))
  h(4pt)
  text(fill: ink, str(counts.lawful_percent) + "%")
}
#let items(entries) = entries.map(f => [#code(f.name) #label("(" + str(f.lo) + "-" + str(f.hi) + ")")]).join(", ")
#let field(name, value) = grid(columns: (34mm, 1fr), column-gutter: 6pt, row-gutter: 0pt, label(name), value)
#let listing(rows) = stack(spacing: 4pt, ..rows)

#title("Lawful audit report")
#v(2pt)
#text(size: 10pt, fill: body, data.packages.map(p => p.package).join(", "))

#section("Shared trusted computing base")
#let meta = data.metadata
#listing((
  field("Proofs", if meta.proved { badge("proved", green, green-tint) } else { badge("extracted only", red, red-tint) }),
  if meta.git_rev != none { field("Workspace revision", code(meta.git_rev)) },
  field("cargo lawful", code(meta.cargo_lawful_version)),
  field("Charon / Aeneas", code(meta.release)),
  if meta.lint_diff_baseline != none { field("Production baseline", code(meta.lint_diff_baseline)) },
  if meta.lean_models != none { field("Lean models", code(meta.lean_models)) },
  ..meta.models.map(m => field("Crate models", [#m.crates.map(code).join(", ") #linebreak() #label(breakable(m.source))])),
).filter(x => x != none))

#for pkg in data.packages [
  #section("Crate " + pkg.package)
  #if pkg.laws.len() == 0 [
    #label("No laws or lawful trait implementations found.")
  ] else [
    #table(
      columns: (1.4fr, 2.2fr, auto, auto, auto, auto),
      stroke: none,
      inset: (x: 4pt, y: 5pt),
      align: (left, left, left, left, right, right),
      table.hline(stroke: 1pt + rule),
      table.header(label("Law"), label("Link to production"), label("Lawful lines"), label("Models"), label("Externals"), label("Opaque")),
      table.hline(stroke: 0.7pt + grid-line),
      ..pkg.laws.map(law => (
        [#name(law.name)#if law.kind == "trait_law" [ #badge("trait law", neutral, neutral-tint)]],
        if law.link_to_production != "" { marked(law.link_to_production) } else { label("none") },
        share(law.counts),
        if law.model_crates.len() > 0 { law.model_crates.map(m => code(m.crate)).join(", ") } else { label("none") },
        str(law.abstract_externals.len()),
        str(law.opaque_types.len()),
      )).flatten(),
      table.hline(stroke: 1pt + rule),
    )

    #let s = pkg.summary
    #subsection("Audit checklist")
    #listing((
      ..s.lawful_files_by_role.pairs().map(((role, files)) => field("Lawful: " + role, files.map(code).join(linebreak()))),
      ..s.model_crates.map(m => field("Model of " + m.crate, [#m.files.keys().map(code).join(", ")#if m.source != none [ #linebreak() #label(breakable(m.source))]])),
      ..s.abstract_externals.map(e => field("Abstracted", [#code(e.key) #label("used by") #e.laws.map(code).join(", ")#if e.comment != none [ #linebreak() #e.comment]])),
      ..s.opaque_types.map(t => field("Opaque type", [#code(if t.rust != none { t.rust } else { t.lean }) #label("[" + t.source + "]")])),
      ..s.verified_drops.map(d => field("Verified drop", [#code(d.type) #label("(" + d.entry + ")")])),
      ..s.lazy_globals.map(g => field("Lazy static", code(g))),
      ..s.package_assumptions.map(a => field("Option", [#code(a.option) #label("(" + a.entry + ")") #linebreak() #a.assumption])),
    ))

    #subsection("What each law depends on")
    #for law in pkg.laws {
      block(width: 100%, fill: panel, stroke: 0.8pt + border, radius: 4pt, inset: 8pt, above: 8pt, breakable: true, listing((
        [#text(size: 9pt, fill: ink, weight: "bold", law.name) #h(6pt) #location(law)],
        if law.link_to_production != "" { field("Link to production", marked(law.link_to_production)) },
        field("Lines", [#share(law.counts) #h(6pt) #label(str(law.counts.lawful_lines) + " lawful, " + str(law.counts.production_lines) + " production, " + str(law.counts.model_crate_lines) + " in models")]),
        ..law.assumed_traits.map(t => field("Assumed trait", code(t.trait + "::" + t.trait_law))),
        ..law.lawful_code.pairs().map(((role, files)) => files.map(f => field("Lawful: " + role, [#code(f.file) #linebreak() #items(f.functions)]))).flatten(),
        ..law.model_crates.map(m => m.files.map(f => field("Model of " + m.crate, [#code(f.file) #linebreak() #items(f.functions)]))).flatten(),
        ..law.abstract_externals.map(e => field("Abstracted", code(if e.pattern != none { e.pattern } else { e.field }))),
        ..law.opaque_types.map(t => field("Opaque type", [#code(if t.rust != none { t.rust } else { t.lean }) #label("[" + t.source + "]")])),
        if law.package_assumptions.len() > 0 { field("Options", law.package_assumptions.map(a => code(a.option)).join(", ")) },
      ).filter(x => x != none)))
    }
  ]
]
