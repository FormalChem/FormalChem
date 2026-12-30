#!/usr/bin/env python3
"""Regenerate the registry-derived blocks of the FormalChem documentation.

Every figure a reader may quote -- entry counts, kernel-verified theorem counts,
the per-domain matrix, the per-kind and per-layer breakdowns, the per-domain
entry tables -- is computed here from `formalization.yaml` and
`catalog/domains/*.yaml` and written into the Markdown pages that carry a
matching generated block:

    <!-- generated:NAME:begin -->
    ... generated markdown ...
    <!-- generated:NAME:end -->

Prose stays in the Markdown page; only the block body is rewritten. A block's
language follows the page path: pages under a `zh-CN/` directory get the
Chinese labels, everything else the English ones.

The semantic-audit pages (`docs/SEMANTIC_AUDIT.md` and
`docs/zh-CN/SEMANTIC_AUDIT.md`) carry a generated `coverage` block refreshed by
`coverage_outputs()`, which compares `formalization.yaml` with the latest
records in the audit registry.

Usage:
    python3 -B scripts/docs_build.py            # rewrite every block in place
    python3 -B scripts/docs_build.py --check    # exit 1 if any block is stale
    python3 -B scripts/docs_build.py --list     # show block names and pages

The script only reads the registry and the catalog; it never writes outside the
Markdown files that carry a block, and it does not touch `formalization.yaml`.
"""

from __future__ import annotations

import argparse
from functools import cached_property
import posixpath
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "formalization.yaml"
CATALOG = ROOT / "catalog" / "domains"

BLOCK_RE = re.compile(
    r"<!-- generated:(?P<name>[A-Za-z0-9:_.\-]+):begin -->"
    r"(?P<body>.*?)"
    r"<!-- generated:(?P=name):end -->",
    re.S,
)

# One marker per line, which is what `scan` reads.
MARKER_RE = re.compile(
    r"^<!-- generated:([A-Za-z0-9:_.\-]+):(begin|end) -->$", re.M)

# Pages scanned for blocks. Adding a page here is all that is needed for its
# blocks to be refreshed; pages without blocks are skipped.
PAGES = [
    "README.md",
    "README.zh-CN.md",
    "docs/README.md",
    "docs/zh-CN/README.md",
    "docs/zh-CN/domains/README.md",
    "docs/architecture.md",
    "docs/zh-CN/architecture.md",
    "docs/ASSUMPTION_LEDGER.md",
    "docs/zh-CN/ASSUMPTION_LEDGER.md",
    "docs/PROOFS.md",
    "docs/STATEMENTS.md",
]
PAGE_GLOB = ["docs/domains/*.md", "docs/zh-CN/domains/*.md"]

SEMANTIC_PAGES = ("docs/SEMANTIC_AUDIT.md", "docs/zh-CN/SEMANTIC_AUDIT.md")
SEMANTIC_REGISTRY = ROOT / "docs" / "SEMANTIC_AUDIT.md"
AUDIT_BLOCK_RE = re.compile(r"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)
AUDIT_VERDICTS = ("verified_faithful", "verified_with_caveats", "needs_revision")

# The four presentation layers. `catalog/domains/<Domain>.yaml` carries the
# layer of every catalogued domain; the two infrastructure namespaces have no
# catalog file and sit in Layer 1 by convention (they are not chemistry).
LAYER_NAMES = {
    1: ("Mathematical & Systems Foundations", "数学与系统基础"),
    2: ("Core Physical & Theoretical Chemistry", "核心物理与理论化学"),
    3: ("Chemical Subdisciplines & Computation", "化学分支与计算"),
    4: ("Materials, Interfaces & Applied Chemistry", "材料、界面与应用化学"),
}
INFRASTRUCTURE_LAYER = {"Meta": 1}
PREMISE_REGISTRY = ROOT / "catalog" / "premise_structures.yaml"

KIND_ORDER = ("core_library", "paper", "conjecture", "comparator")


class Registry:
    """Count catalog entries once, including those split across support_paths.

    Structures scans all local sources separately and the ledger matches
    declarations by their defining module, including support modules.
    """

    def __init__(self) -> None:
        data = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.lean_version = str(data.get("lean_version", "")).strip()
        self.license = str(data.get("license", "Apache-2.0")).strip()
        self.domains = list(data["domains"])
        self.entries = list(data["entries"])
        self.layer = {}
        for path in sorted(CATALOG.glob("*.yaml")):
            record = yaml.safe_load(path.read_text(encoding="utf-8"))
            self.layer[record["domain"]] = int(record["layer"])
        for domain, layer in INFRASTRUCTURE_LAYER.items():
            self.layer.setdefault(domain, layer)

    @staticmethod
    def declarations(entry: dict, key: str) -> int:
        groups = entry.get(key) or []
        return sum(len(group.get("declarations") or []) for group in groups)

    def verified(self, entry: dict) -> int:
        return self.declarations(entry, "verified_declarations")

    def audited(self, entry: dict) -> int:
        if entry.get("status") != "statement_audited":
            return 0
        return self.declarations(entry, "audited_declarations")

    @property
    def total_verified(self) -> int:
        return sum(self.verified(entry) for entry in self.entries)

    @property
    def total_audited(self) -> int:
        return sum(self.audited(entry) for entry in self.entries)

    def count(self, **fields) -> int:
        return sum(1 for entry in self.entries
                   if all(entry.get(key) == value for key, value in fields.items()))

    def theorems(self, **fields) -> int:
        return sum(self.verified(entry) for entry in self.entries
                   if all(entry.get(key) == value for key, value in fields.items()))

    def audited_theorems(self, **fields) -> int:
        return sum(self.audited(entry) for entry in self.entries
                   if all(entry.get(key) == value for key, value in fields.items()))

    def in_domain(self, domain: str) -> list[dict]:
        return [entry for entry in self.entries if entry["domain"] == domain]

    def by_layer(self, layer: int) -> tuple[int, int, int, int]:
        """(proved entries, audited entries, verified theorems, audited declarations)."""
        proved = audited = theorems = declarations = 0
        for entry in self.entries:
            if self.layer.get(entry["domain"]) != layer:
                continue
            if entry["status"] == "proved":
                proved += 1
                theorems += self.verified(entry)
            elif entry["status"] == "statement_audited":
                audited += 1
                declarations += self.audited(entry)
        return proved, audited, theorems, declarations


def number(value: int) -> str:
    return f"{value:,}"


def label(lang: str, english: str, chinese: str) -> str:
    return chinese if lang == "zh" else english


def render_badges(reg: Registry, lang: str) -> str:
    """The shields.io row: every badge whose text carries a figure is computed."""
    from urllib.parse import quote

    lean = reg.lean_version
    badge = ("https://img.shields.io/badge/{path}-{colour}?style=flat-square")

    def link(path: str, colour: str, alt: str) -> str:
        return f'<img alt="{alt}" src="{badge.format(path=quote(path, safe=""), colour=colour)}">'

    rows = [
        '<a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml">'
        '<img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/'
        'workflows/ci.yml/badge.svg"></a>',
        link(f"Lean-{lean}", "2f4f4f", f"Lean {lean}"),
        link(f"Mathlib-v{lean}", "1f6feb", f"Mathlib v{lean}"),
        link(f"license-{reg.license.replace('-', '--')}", "blue",
             label(lang, "License", "许可")),
        link("PRs-welcome", "brightgreen", label(lang, "PRs welcome", "欢迎 PR")),
    ]
    return "<p>\n  " + "\n  ".join(rows) + "\n</p>"


def render_stats(reg: Registry, lang: str) -> str:
    proved = reg.count(status="proved")
    audited = reg.count(status="statement_audited")
    scientific = len([d for d in reg.domains if d not in INFRASTRUCTURE_LAYER])
    lines = [
        f"- **{number(reg.total_verified)}** "
        + label(lang, "kernel-verified theorems", "条内核验证定理"),
        f"- **{number(proved)}** " + label(lang, "proved entries", "个已证条目")
        + label(lang, f" of **{number(len(reg.entries))}** registry entries",
                f"，共 **{number(len(reg.entries))}** 条登记"),
        f"- **{number(audited)}** "
        + label(lang, "statement-audited entries", "个已审陈述条目")
        + f" (**{number(reg.total_audited)}** "
        + label(lang, "hash-locked audited declarations", "条哈希锁定的已审声明") + ")",
        f"- **{number(len(reg.domains))}** "
        + label(lang, f"registered namespaces ({scientific} not counting the Meta infrastructure namespace)",
                f"个登记命名空间（其中 {scientific} 个非基础设施域，另有 Meta 基础设施命名空间）"),
    ]
    return "\n".join(lines)


def paper_suites(reg: Registry) -> list[dict]:
    """Conjecture-track entries that carry a companion paper directory."""
    return [entry for entry in reg.entries
            if (ROOT / entry["path"].rstrip("/") / "paper").is_dir()]


def render_paper_facts(reg: Registry, lang: str) -> str:
    papers = paper_suites(reg)
    theorems = sum(reg.verified(entry) for entry in papers)
    derivations = len(list(ROOT.glob("Conjectures/*/DERIVATION.md")))
    suites = [entry for entry in reg.entries if entry["kind"] == "paper"]
    suite_theorems = sum(reg.verified(entry) for entry in suites)
    bullets = [
        label(lang,
              f"- **{number(len(papers))} companion papers** with released PDFs, together carrying "
              f"**{number(theorems)} verified theorems**.",
              f"- **{number(len(papers))} 篇伴随论文**已发布 PDF，合计 **{number(theorems)} 条已验证定理**。"),
        label(lang,
              f"- **{number(derivations)} `DERIVATION.md` guides**, one per frontier conjecture suite.",
              f"- **{number(derivations)} 份 `DERIVATION.md` 推导指南**，覆盖全部前沿猜想套件。"),
        label(lang,
              f"- **{number(len(suites))} formalized paper suites** under `Papers/`, holding "
              f"**{number(suite_theorems)} verified theorems**.",
              f"- `Papers/` 下 **{number(len(suites))} 套**已形式化论文，共 **{number(suite_theorems)} 条已验证定理**。"),
    ]
    return "\n".join(bullets)


def render_papers_table(reg: Registry, section: str, lang: str, previous: str,
                        problems: list[str]) -> str:
    """Refresh a papers table from the registry, keeping hand-written columns.

    Section 3 lists every `kind: paper` entry in registry order so newly added
    `Papers/` suites appear automatically, while preserving any hand-edited
    title cell.
    """
    directory = "docs/zh-CN" if lang == "zh" else "docs"
    previous = previous.strip("\n")
    if section == "3":
        kept: dict[str, str] = {}
        for line in previous.splitlines():
            cells = split_row(line)
            if len(cells) >= 3 and cells[0].startswith("`"):
                kept[cells[0].strip("`")] = unescape_cell(cells[2])
        headers = (
            "ID",
            label(lang, "Suite", "套件"),
            label(lang, "Title", "标题"),
            label(lang, "Domain", "域"),
            label(lang, "Theorems", "定理数"),
        )
        lines = ["| " + " | ".join(headers) + " |", "|---|---|---|---|---:|"]
        for entry in reg.entries:
            if entry.get("kind") != "paper":
                continue
            path = entry["path"].rstrip("/") + "/"
            link = posixpath.relpath(path, directory) + "/"
            title = kept.get(entry["id"]) or entry.get("title", "").strip()
            lines.append(
                f"| `{entry['id']}` | [`{path}`]({link}) | {escape_cell(title)} | "
                f"`{entry['domain']}` | {number(reg.verified(entry))} |"
            )
        return "\n".join(lines)
    by_path = {entry["path"].rstrip("/"): entry for entry in reg.entries}
    lines = []
    number_col = None
    for line in previous.splitlines():
        if not line.startswith("|"):
            lines.append(line)
            continue
        cells = split_row(line)
        if not cells:
            lines.append(line)
            continue
        if number_col is None:
            for index, cell in enumerate(cells):
                if cell.lower() in ("thms", "theorems", "定理", "定理数"):
                    number_col = index
            lines.append("| " + " | ".join(cells) + " |")
            continue
        entry = None
        for cell in cells:
            for target in re.findall(r"\]\(([^)]+)\)", cell):
                entry = by_path.get(posixpath.normpath(posixpath.join(directory, target)))
                if entry:
                    break
            if entry:
                break
        if entry is None:
            problems.append(f"papers table {section}: no registry entry for row `{cells[0]}`")
            lines.append("| " + " | ".join(cells) + " |")
            continue
        cells[number_col] = number(reg.verified(entry))
        lines.append("| " + " | ".join(cells) + " |")
    if number_col is None:
        problems.append(f"papers table {section}: no theorem column found")
        return previous
    return "\n".join(lines)


def render_totals(reg: Registry, lang: str) -> str:
    """One-line verified totals for the core library, used by the proof index."""
    entries = reg.count(status="proved")
    audited = reg.count(status="statement_audited")
    head = label(lang, "**Current verified totals:**", "**当前已验证总量：**")
    body = label(
        lang,
        f" {number(reg.total_verified)} kernel-verified theorems across {number(entries)} "
        f"proved core-library entries, all in the `standard_only` axiom profile.",
        f" {number(reg.total_verified)} 条内核验证定理，分布于 {number(entries)} 个已证核心库条目，"
        f"全部为 `standard_only` 公理档位。")
    if audited:
        body += label(lang,
                      f" Plus {number(reg.total_audited)} audited declarations across "
                      f"{number(audited)} statement-audited entries.",
                      f" 另有 {number(reg.total_audited)} 条已审声明，分布于 {number(audited)} 个已审陈述条目。")
    return "> " + head + body


def render_bykind(reg: Registry, lang: str) -> str:
    parts = []
    for kind in KIND_ORDER:
        entries = [e for e in reg.entries if e["kind"] == kind]
        if not entries:
            continue
        proved = sum(1 for e in entries if e["status"] == "proved")
        audited = sum(1 for e in entries if e["status"] == "statement_audited")
        theorems = sum(reg.verified(e) for e in entries if e["status"] == "proved")
        detail = label(lang, f"{proved} proved", f"{proved} 条已证")
        if audited:
            detail += label(lang, f" + {audited} statement-audited",
                            f" + {audited} 条已审陈述")
        parts.append(f"`{kind}` **{number(theorems)}** ({detail})")
    head = label(lang, "By entry kind (verified theorems):", "按条目类型（已验证定理）：")
    return f"{head} " + label(lang, "; ", "；").join(parts) + "."


def render_bylayer(reg: Registry, lang: str) -> str:
    rows = []
    for layer in sorted(LAYER_NAMES):
        proved, audited, theorems, declarations = reg.by_layer(layer)
        if proved == 0 and audited == 0:
            continue
        piece = label(lang, f"Layer {layer} — {number(proved)} proved",
                      f"第 {layer} 层 —— {number(proved)} 条已证")
        if audited:
            piece += label(lang, f" + {audited} audited", f" + {audited} 条已审")
        piece += label(lang, f" entries / {number(theorems)} theorems",
                       f"条目 / {number(theorems)} 条定理")
        if declarations:
            piece += label(lang, f" / {number(declarations)} audited declarations",
                           f" / {number(declarations)} 条已审声明")
        rows.append(piece)
    head = label(lang, "By layer:", "按层：")
    return head + " " + label(lang, "; ", "；").join(rows) + "."


def render_matrix(reg: Registry, lang: str) -> str:
    headers = label(lang, "Domain", "学科域"), label(lang, "Layer", "层"), \
        label(lang, "Proved entries", "已证条目"), label(lang, "Audited entries", "已审条目"), \
        label(lang, "Verified theorems", "已验证定理"), \
        label(lang, "Audited declarations", "已审声明")
    lines = ["| " + " | ".join(headers) + " |",
             "|---|:---:|---:|---:|---:|---:|"]
    proved = audited = theorems = declarations = 0
    order = sorted(range(len(reg.domains)),
                   key=lambda index: (reg.layer.get(reg.domains[index], 1), index))
    for domain in [reg.domains[index] for index in order]:
        entries = reg.in_domain(domain)
        d_proved = sum(1 for e in entries if e["status"] == "proved")
        d_audited = sum(1 for e in entries if e["status"] == "statement_audited")
        d_theorems = sum(reg.verified(e) for e in entries if e["status"] == "proved")
        d_declarations = sum(reg.audited(e) for e in entries if e["status"] == "statement_audited")
        proved += d_proved
        audited += d_audited
        theorems += d_theorems
        declarations += d_declarations
        lines.append(
            f"| `{domain}` | {reg.layer.get(domain, 1)} | {number(d_proved)} | "
            f"{number(d_audited)} | {number(d_theorems)} | {number(d_declarations)} |")
    lines.append(
        f"| **{label(lang, 'Total', '合计')}** | | **{number(proved)}** | "
        f"**{number(audited)}** | **{number(theorems)}** | **{number(declarations)}** |")
    return "\n".join(lines)


def render_domain_summary(reg: Registry, domain: str, lang: str) -> str:
    entries = reg.in_domain(domain)
    proved = sum(1 for e in entries if e["status"] == "proved")
    audited = sum(1 for e in entries if e["status"] == "statement_audited")
    theorems = sum(reg.verified(e) for e in entries if e["status"] == "proved")
    declarations = sum(reg.audited(e) for e in entries if e["status"] == "statement_audited")
    pieces = [label(lang, f"{number(proved)} proved entries",
                    f"{number(proved)} 个已证条目"),
              label(lang, f"{number(theorems)} kernel-verified theorems",
                    f"{number(theorems)} 条内核验证定理")]
    if audited:
        pieces.append(label(lang, f"{number(audited)} statement-audited entries "
                                 f"carrying {number(declarations)} audited declarations",
                            f"{number(audited)} 个已审陈述条目，含 "
                            f"{number(declarations)} 条已审声明"))
    joined = label(lang, "; ", "；").join(pieces) + " "
    return joined + label(lang, f"in the `{domain}` namespace.",
                          f"（命名空间 `{domain}`）。")


def premise_registry() -> tuple[tuple[str, ...], frozenset[str]]:
    if not PREMISE_REGISTRY.is_file():
        return ("Assumptions", "Hypotheses", "Premise", "Regularity"), frozenset()
    data = yaml.safe_load(PREMISE_REGISTRY.read_text(encoding="utf-8"))
    suffixes = tuple(data.get("suffixes", ()))
    extras = frozenset(data.get("extra_structures", ()))
    if not suffixes or not all(isinstance(x, str) and x for x in suffixes):
        raise ValueError("invalid premise structure suffix registry")
    if not all(isinstance(x, str) and x.startswith("FormalChem.") for x in extras):
        raise ValueError("invalid premise structure extra registry")
    return suffixes, extras


LEDGER_SUFFIXES, LEDGER_EXTRAS = premise_registry()
LEDGER_BASE = ".lake/packages/chemlib/Chemlib/Foundations/Premises.lean"

_STRUCTURE = re.compile(
    r"^(?P<indent>[ \t]*)(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)*"
    r"(?:(?P<visibility>private|protected|public)\s+)?"
    r"(?:(?:noncomputable|unsafe|nonrec)\s+)*structure\s+(?P<name>[A-Za-z_][\w'.]*)(?P<header>.*)",
    re.M)
_NAMESPACE = re.compile(r"^namespace\s+([\w.]+)\s*$")
_SECTION = re.compile(r"^(?:noncomputable\s+)?section(?:\s+[\w.]+)?\s*$")
_END = re.compile(r"^end(?:\s+[\w.]+)?\s*$")
_FIELD = re.compile(
    r"^\s*([\w'?]+)"
    r"(?:\s+(?:\{[^{}]*\}|\([^()]*\)|\[[^\[\]]*\]))*"
    r"\s*:\s*(.*)$")


def strip_comments(source: str) -> str:
    """Remove nested block comments and line comments, keeping line numbers."""
    out, depth, i = [], 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if source.startswith("-/", i) and depth:
            depth -= 1
            i += 2
            continue
        if depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
            continue
        out.append(source[i])
        i += 1
    return "".join(out)


class Structures:
    """The premise-bearing structures of `FormalChem`.

    Extraction follows the protocol recorded in the ledger itself: a structure
    counts when its name ends in one of `LEDGER_SUFFIXES`; its `where` block is
    the run of lines indented more deeply than the `structure` keyword; an
    explicit field is a line at that block's minimal indentation whose
    top-level colon separates a name from a type; fields inherited through
    `extends` are counted at the parent.
    """

    def __init__(self) -> None:
        self.rows: list[dict] = []
        self._parents = {}
        for path in sorted((ROOT / "FormalChem").rglob("*.lean")):
            for row in self._scan(path, suffix_only=False):
                self._parents[row["fqn"]] = row
                if row["name"].endswith(LEDGER_SUFFIXES) or row["fqn"] in LEDGER_EXTRAS:
                    self.rows.append(row)
        for row in self._scan(ROOT / LEDGER_BASE, suffix_only=False):
            row["from_base"] = True
            self._parents[row["fqn"]] = row

    @cached_property
    def witnesses(self):
        return find_witnesses(self)

    def _resolve(self, parent: str, child: str) -> dict | None:
        # Resolve relative names in enclosing namespaces before consulting
        # the opened Premises namespace. Never guess by domain or suffix.
        prefix = child.rpartition(".")[0]
        while prefix:
            if row := self._parents.get(prefix + "." + parent):
                return row
            prefix = prefix.rpartition(".")[0]
        return (self._parents.get(parent.removeprefix("_root_.")) or
                self._parents.get("Chemlib.Foundations.Premises." + parent))

    @staticmethod
    def _scan(path: Path, suffix_only: bool = True) -> list[dict]:
        relative = path.relative_to(ROOT).as_posix()
        domain = relative.split("/")[1] if relative.startswith("FormalChem/") else "Foundations"
        code = strip_comments(path.read_text(encoding="utf-8"))
        lines = code.splitlines()
        # Match whole prefixes so a private modifier on its own line is not lost.
        headers = {code.count("\n", 0, m.start("name")): m for m in _STRUCTURE.finditer(code)
                   if m["visibility"] != "private"}
        found: list[dict] = []
        # `section ... end` blocks and `namespace ... end` blocks nest, so a
        # plain counter mislabels structures: the stack records each opener and
        # only namespace entries contribute to a qualified name.
        stack: list[tuple[str, ...]] = []
        index = 0
        while index < len(lines):
            line = lines[index]
            match = _NAMESPACE.match(line)
            if match:
                stack.append(tuple(match.group(1).split(".")))
                index += 1
                continue
            if _SECTION.match(line):
                stack.append(())
                index += 1
                continue
            if _END.match(line):
                if stack:
                    stack.pop()
                index += 1
                continue
            if match := headers.get(index):
                indent, name = len(match["indent"]), match["name"]
                if name.endswith(LEDGER_SUFFIXES) or not suffix_only:
                    namespaces = [part for entry in stack for part in entry]
                    found.append(Structures._record(
                        match["header"], indent, name, lines, index,
                        namespaces, domain, relative))
            index += 1
        return found

    @staticmethod
    def _record(header: str, indent: int, name: str, lines: list[str],
                start: int, namespaces: list[str], domain: str,
                relative: str) -> dict:
        block, index = [], start + 1
        while index < len(lines):
            line = lines[index]
            if not line.strip():
                index += 1
                continue
            if len(line) - len(line.lstrip()) <= indent:
                break
            block.append(line)
            index += 1
        fields: list[tuple[str, str]] = []
        if block:
            least = min(len(line) - len(line.lstrip()) for line in block)
            for line in block:
                if len(line) - len(line.lstrip()) != least:
                    continue
                match = _FIELD.match(line)
                if match:
                    fields.append((match.group(1), match.group(2).strip()))
        clause = " ".join([header, *block]).partition("where")[0]
        # Strip parameter groups before reading the result sort or the
        # head of each (possibly named and parameterized) parent.
        while True:
            flat = re.sub(r"\([^()]*\)|\[[^\[\]]*\]|\{[^{}]*\}", " ", clause)
            if flat == clause:
                break
            clause = flat
        kind = "prop" if re.search(r":\s*Prop\b", clause.partition("extends")[0]) else "data"
        parents = []
        if "extends" in clause:
            for item in clause.split("extends", 1)[1].split(","):
                match = re.match(r"\s*(?:\w+\s*:\s*)?([\w'.]+)", item)
                if match:
                    parents.append(match[1])
        return {
            "fqn": ".".join(namespaces + [name]),
            "name": name,
            "domain": domain,
            "file": relative,
            "line": start + 1,
            "nfields": len(fields),
            "field_names": [field for field, _type in fields],
            "kind": kind,
            "extends": [parent for parent in parents if parent],
        }

    def inherited(self, row: dict, seen: frozenset[str] = frozenset()) -> int:
        """Fields contributed by the shared premise base along the ancestry.

        Only the base file's own structures contribute: when a structure
        extends a local parent that itself extends the base, the parent is
        traversed but its own fields are not counted, because they are already
        part of the parent's local baseline.
        """
        total = 0
        for parent in row["extends"]:
            parent_row = self._resolve(parent, row["fqn"])
            if parent_row is None or parent_row["fqn"] in seen:
                continue
            if parent_row.get("from_base"):
                total += parent_row["nfields"]
            total += self.inherited(parent_row, seen | {parent_row["fqn"]})
        return total

    def in_domain(self, domain: str) -> list[dict]:
        return [row for row in self.rows if row["domain"] == domain]

    @property
    def domains(self) -> list[str]:
        return sorted({row["domain"] for row in self.rows})


# Skip single-line let bindings in the result type before looking for the proof.
_DECLARATION = re.compile(
    r"^(?:public\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def)\s+([\w'.]+)\s*:(?!=)\s*"
    r"(?:let\s+[^\n]*\n\s*)*", re.M)
_RESULT_TOKEN = re.compile(r":=|->|=>|[\w'.]+|\S")


def result_type(code, start):
    """Group arguments so named parameters and nested arrows stay inside their type."""
    groups = [[]]
    for match in _RESULT_TOKEN.finditer(code, start):
        token = match[0]
        if len(groups) == 1 and token in (":=", "where"):
            return groups[0]
        if token in ("(", "[", "{", "⟨"):
            groups.append([])
        elif token in (")", "]", "}", "⟩"):
            if len(groups) == 1:
                break
            inner = groups.pop()
            # Only parentheses can group an entire result type.
            groups[-1].append(tuple(inner) if token == ")" else ())
        else:
            groups[-1].append(token)
    return []


def ungroup(tokens):
    while len(tokens) == 1 and isinstance(tokens[0], tuple):
        tokens = tokens[0]
    return tokens


def structure_application(tokens, names):
    """The structure must be the type constructor, not an argument or operand."""
    tokens = ungroup(tokens)
    return bool(tokens) and tokens[0] in names and all(
        isinstance(arg, tuple) or re.fullmatch(r"[\w'.]+|[!⊤⊥]", arg) for arg in tokens[1:])


def witness_result(tokens, names, pos_reals=frozenset()):
    """Recognize a constructed value, an inhabited type or an existential witness."""
    if isinstance(tokens, str):
        tokens = result_type(tokens + " :=", 0)
    if isinstance(names, str):
        names = {names}
    tokens = ungroup(tokens)
    if not tokens:
        return False
    head = tokens[0]
    if head == "Exists" and len(tokens) == 2:
        tokens = ungroup(tokens[1:])
        if not tokens or tokens[0] != "fun":
            return False
    separator = "=>" if head == "Exists" else ","
    if head in ("∃", "∀", "Exists") and separator in tokens:
        end = tokens.index(separator)
        binders = tokens[1:end]
        if not all(isinstance(b, tuple) for b in binders):
            binders = [binders]
        bound = pos_reals
        for binder in binders:
            if head != "∀":
                if ":" in binder and structure_application(binder[binder.index(":") + 1:], names):
                    return True
                continue
            if ":" not in binder:
                return False
            colon = binder.index(":")
            domain = ungroup(binder[colon + 1:])
            if len(domain) != 1 or domain[0] not in {"ℝ", "Real", "ℕ", "Nat", "ℤ", "Int"}:
                return False
            variables = frozenset(binder[:colon])
            bound = bound - variables
            if domain[0] in ("ℝ", "Real"):
                bound |= variables
        return witness_result(tokens[end + 1:], names, bound)
    # Reject arbitrary conditional witnesses (`False → Nonempty M`, `Nonempty M → Nonempty M`);
    # only allow a strictly positive real domain guard `0 < x` for an outer `∀ x : ℝ`.
    for i, token in enumerate(tokens):
        if token in ("→", "->"):
            lhs = ungroup(tokens[:i])
            if len(lhs) == 3 and lhs[0] == "0" and lhs[1] == "<" and lhs[2] in pos_reals:
                return witness_result(tokens[i + 1:], names, pos_reals)
            return False
        if token in ("∃", "∀"):
            break
        if token in ("↔", "∨", "⟷"):
            return False
    if "∧" in tokens:
        i = tokens.index("∧")
        return witness_result(tokens[:i], names, pos_reals) or witness_result(tokens[i + 1:], names, pos_reals)
    if head == "Nonempty" and len(tokens) == 2:
        return structure_application(tokens[1:], names)
    return structure_application(tokens, names)


def find_witnesses(structures=None) -> dict[str, str]:
    """Select one public candidate per structure. Lean checks its full type and owner."""
    if structures is None:
        structures = Structures()
    by_file = {}
    for row in structures.rows:
        by_file.setdefault(row["file"], []).append(row)
    found = {}
    for path, rows in by_file.items():
        code = strip_comments((ROOT / path).read_text(encoding="utf-8"))
        stack = []
        offset = 0
        for line in code.splitlines(keepends=True):
            if ns := _NAMESPACE.match(line):
                stack.append(ns[1])
            elif _SECTION.match(line):
                stack.append("")
            elif _END.match(line) and stack:
                stack.pop()
            elif decl := _DECLARATION.match(code, offset):
                name = decl[1]
                if name.startswith("_root_."):
                    name = name.removeprefix("_root_.")
                else:
                    name = ".".join(filter(None, [*stack, name]))
                result = result_type(code, decl.end())
                for row in rows:
                    target = row["fqn"]
                    namespace = ".".join(filter(None, stack))
                    names = {target, "_root_." + target}
                    while namespace:
                        if target.startswith(namespace + "."):
                            names.add(target[len(namespace) + 1:])
                        namespace = namespace.rpartition(".")[0]
                    # Prefer named witnesses over earlier generic constructions.
                    if (target not in found or name.endswith(("_nonempty", "_witness"))) and \
                            witness_result(result, names):
                        found[target] = name
            offset += len(line)
    return found


def structure_key(cell: str) -> str:
    """The qualified name inside a ledger cell, ignoring any annotation."""
    match = re.search(r"`([A-Za-z][\w.]*)`", cell)
    return match.group(1) if match else cell.strip().strip("*").strip()


def ledger_counts(structures: Structures) -> dict[str, tuple[int, int, int]]:
    """(structures, modules, local fields) per domain, straight from the sources."""
    counts = {}
    for domain in structures.domains:
        rows = structures.in_domain(domain)
        counts[domain] = (len(rows), len({row["file"] for row in rows}),
                          sum(row["nfields"] for row in rows))
    return counts


def render_ledger_summary(structures: Structures, lang: str, previous: str,
                          problems: list[str]) -> str:
    headers = (label(lang, "Domain", "域"), label(lang, "Structures", "结构体"),
               label(lang, "Modules", "模块"), label(lang, "Local fields", "本地字段"),
               label(lang, "Inherited fields", "继承字段"), "data", "prop",
               label(lang, "Shared-base migrations", "共享底座迁移"),
               label(lang, "Witnessed structures", "有见证的结构体"))
    lines = ["| " + " | ".join(headers) + " |", "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    by_domain = ledger_counts(structures)

    def counts(rows, totals):
        inherited = [structures.inherited(row) for row in rows]
        witnessed = sum(row["fqn"] in structures.witnesses for row in rows)
        values = [*totals, sum(inherited), sum(row["kind"] == "data" for row in rows),
                  sum(row["kind"] == "prop" for row in rows), sum(n > 0 for n in inherited)]
        return [*map(number, values), f"{witnessed}/{len(rows)}"]

    for domain, totals in by_domain.items():
        values = counts(structures.in_domain(domain), totals)
        lines.append(f"| `{domain}` | " + " | ".join(values) + " |")
    total = label(lang, "**Total**", "**合计**")
    values = counts(structures.rows, map(sum, zip(*by_domain.values())))
    lines.append(f"| {total} | " + " | ".join(f"**{v}**" for v in values) + " |")
    return "\n".join(lines)


def render_ledger_table(structures: Structures, domain: str, lang: str,
                        previous: str, problems: list[str], reg: Registry | None = None) -> str:
    """Preserve judged cells and refresh the source and registry columns."""
    headers = (label(lang, "#", "#"),
               label(lang, "Structure (FQN)", "结构体（全名）"),
               label(lang, "Kind", "类型"), label(lang, "Line", "行号"),
               label(lang, "Extends", "继承"), label(lang, "Fields", "字段"),
               label(lang, "Witness", "见证"), label(lang, "Tier", "档位"), label(lang, "Applicability", "适用范围"),
               label(lang, "Registered module declarations", "登记模块声明"),
               label(lang, "Falsification", "被违反时"),
               label(lang, "Validity window", "适用范围窗口"))
    rows = sorted(structures.in_domain(domain), key=lambda row: (row["file"], row["line"]))
    expected = {row["fqn"] for row in rows}
    kept = {}
    lines = previous.strip().splitlines()
    if len(lines) < 2 or tuple(split_row(lines[0])) not in (headers, headers[:6] + headers[7:]):
        problems.append(f"ledger {domain}: invalid header")
        return previous
    width = len(split_row(lines[0]))
    separator = lines[1].strip().strip("|").split("|")
    if len(separator) != width or not all(re.fullmatch(r":?-+:?", c.strip()) for c in separator):
        problems.append(f"ledger {domain}: invalid column separator")
        return previous
    for line in lines[2:]:
        cells = split_row(line)
        if len(cells) != width or not cells[1].startswith("`"):
            problems.append(f"ledger {domain}: invalid row, expected {width} columns")
            continue
        key = structure_key(cells[1])
        if key not in expected or key in kept:
            problems.append(f"ledger {domain}: unexpected or duplicate FQN {key}")
            continue
        if width == 11:
            # Legacy rows retained the witness but lost the validity window.
            if cells[6] not in {"✓", "—", "✗"}:
                problems.append(f"ledger {domain}: ambiguous legacy row {key}")
                continue
            cells.append("—")
        kept[key] = cells
    missing = expected - kept.keys()
    if missing:
        problems.append(f"ledger {domain}: missing rows {sorted(missing)}")
        return previous

    declarations = {}
    for entry in (reg or Registry()).entries:
        for group in entry.get("verified_declarations", []):
            declarations.setdefault(group["module"], []).extend(group["declarations"])
    lines = ["| " + " | ".join(headers) + " |", "|---:|---|---|---:|---|---|---|---|---|---|---|---|"]
    for index, row in enumerate(rows, start=1):
        key = row["fqn"]
        names = row["field_names"]
        fields = f"{row['nfields']} · " + ", ".join(f"`{name}`" for name in names[:3])
        extends = ", ".join(f"`{parent}`" for parent in row["extends"]) or "—"
        witness = "✓" if key in structures.witnesses else "—"
        if witness == "—":
            problems.append(f"ledger {domain}: missing public witness for {key}")
        module = row["file"].removesuffix(".lean").replace("/", ".")
        decls = declarations.get(module, [])
        registered = ", ".join(f"`{name}`" for name in decls[:3]) or "—"
        if len(decls) > 3:
            registered += f" (+{len(decls) - 3} more)"
        cells = kept[key]
        cells[:7] = [str(index), f"`{key}`", f"`{row['kind']}`", str(row["line"]), extends, fields, witness]
        cells[9] = registered
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines)


def escape_cell(text: str) -> str:
    return re.sub(r"(?<!\\)\|", r"\\|", text)


def unescape_cell(text: str) -> str:
    return text.replace(r"\|", "|")


def split_row(line: str) -> list[str]:
    stripped = line.strip()
    if not stripped.startswith("|"):
        return []
    inner = stripped[1:]
    if inner.endswith("|") and not inner.endswith(r"\|"):
        inner = inner[:-1]
    cells = [cell.strip() for cell in re.split(r"(?<!\\)\|", inner)]
    if all(set(cell) <= set("-: ") for cell in cells if cell):
        return []
    return cells


def render_domain_table(reg: Registry, domain: str, lang: str, previous: str,
                        problems: list[str]) -> str:
    previous = previous.strip("\n")

    """Per-entry table for one domain, keeping the hand-written content column.

    Verified theorems and audited declarations are separate columns: an entry
    that is only `statement_audited` contributes no theorem and must not be
    counted as one. A row whose entry has left the registry is preserved and
    reported, never silently dropped, so a move or rename cannot delete a
    hand-written note without anyone noticing.
    """
    content_index = 4
    for line in previous.splitlines():
        cells = split_row(line)
        if cells and cells[0] in ("Entry", "条目"):
            for index, cell in enumerate(cells):
                if cell in ("Content", "内容"):
                    content_index = index
            break
    kept: dict[str, str] = {}
    for line in previous.splitlines():
        cells = split_row(line)
        if len(cells) <= content_index or not cells[0].startswith("`"):
            continue
        kept[cells[0].strip("`")] = " | ".join(cells[content_index:])

    entries = reg.in_domain(domain)
    registered = {entry["id"] for entry in entries}
    headers = label(lang, "Entry", "条目"), label(lang, "Module", "模块"), \
        label(lang, "Verified theorems", "已验证定理"), \
        label(lang, "Audited declarations", "已审声明"), label(lang, "Content", "内容")
    lines = ["| " + " | ".join(headers) + " |", "|---|---|---:|---:|---|"]
    for entry in entries:
        content = kept.get(entry["id"]) or entry.get("title", "").strip()
        lines.append(
            f"| `{entry['id']}` | `{entry['path']}` | {number(reg.verified(entry))} | "
            f"{number(reg.audited(entry))} | {content} |")
    for identifier in sorted(set(kept) - registered):
        problems.append(
            f"{domain}: row `{identifier}` is no longer in the registry; its note is "
            f"kept but the row needs a decision (remove it, or restore the entry)")
        lines.append(f"| `{identifier}` | — | — | — | {kept[identifier]} |")
    return "\n".join(lines)


_STRUCTURES: "Structures | None" = None


def structures() -> "Structures":
    """The premise-structure scan, computed once per run."""
    global _STRUCTURES
    if _STRUCTURES is None:
        _STRUCTURES = Structures()
    return _STRUCTURES


def render(name: str, reg: Registry, lang: str, previous: str,
           problems: list[str]) -> str:
    if name == "ledger-summary":
        return render_ledger_summary(structures(), lang, previous, problems)
    if name.startswith("ledger-table:"):
        return render_ledger_table(structures(), name.split(":", 1)[1], lang,
                                   previous, problems, reg)
    if name == "badges":
        return render_badges(reg, lang)
    if name == "stats":
        return render_stats(reg, lang)
    if name == "bykind":
        return render_bykind(reg, lang)
    if name == "bylayer":
        return render_bylayer(reg, lang)
    if name == "paper-facts":
        return render_paper_facts(reg, lang)
    if name.startswith("papers-table:"):
        return render_papers_table(reg, name.split(":", 1)[1], lang, previous, problems)
    if name == "totals":
        return render_totals(reg, lang)
    if name == "matrix":
        return render_matrix(reg, lang)
    if name.startswith("domain-summary:"):
        return render_domain_summary(reg, name.split(":", 1)[1], lang)
    if name.startswith("domain-table:"):
        return render_domain_table(reg, name.split(":", 1)[1], lang, previous, problems)
    raise KeyError(name)


def allowed(reg: Registry) -> set[str]:
    """The exact block names the build knows how to render."""
    names = {"badges", "stats", "bykind", "bylayer", "matrix", "totals", "paper-facts",
             "papers-table:1", "papers-table:2", "papers-table:3", "ledger-summary"}
    for domain in reg.domains:
        names.add(f"domain-summary:{domain}")
        names.add(f"domain-table:{domain}")
    for domain in structures().domains:
        names.add(f"ledger-table:{domain}")
    return names


def required_blocks(reg: Registry) -> dict[str, list[str]]:
    """Every page that must carry a block, and the blocks it must carry."""
    expected = {page: ["badges"]
                for page in ("README.md", "README.zh-CN.md")}
    expected["docs/PROOFS.md"] = ["totals"]
    expected["docs/domains/README.md"] = ["stats", "bykind", "bylayer", "matrix"]
    expected["docs/zh-CN/domains/README.md"] = ["stats", "bykind", "bylayer", "matrix"]
    for domain in reg.domains:
        expected[f"docs/domains/{domain}.md"] = (
            [f"domain-summary:{domain}"]
            + ([f"domain-table:{domain}"] if reg.in_domain(domain) else []))
    expected["docs/zh-CN/domains/README.md"] = ["stats", "bykind", "bylayer", "matrix"]
    ledger = ["ledger-summary"] + [f"ledger-table:{domain}"
                                   for domain in structures().domains]
    expected["docs/ASSUMPTION_LEDGER.md"] = ledger
    expected["docs/zh-CN/ASSUMPTION_LEDGER.md"] = ledger
    return expected


def pages() -> list[Path]:
    found = {ROOT / page for page in PAGES}
    for pattern in PAGE_GLOB:
        found.update(ROOT.glob(pattern))
    return sorted(found)


def audit_coverage() -> dict:
    """Count active proved entries against the latest audit records."""
    from check_repo import is_active_local

    reg = Registry()
    active = {entry["id"] for entry in reg.entries if is_active_local(entry)}
    total_decls = sum(reg.verified(entry) for entry in reg.entries
                      if entry["id"] in active)
    rows: dict[str, dict] = {}
    versions: dict[str, int] = {}
    baseline = None
    if SEMANTIC_REGISTRY.is_file():
        import audit
        ledger = audit.load_ledger_bytes(ROOT)
        for block in AUDIT_BLOCK_RE.findall(ledger.decode("utf-8")):
            row = yaml.safe_load(block)
            if not isinstance(row, dict):
                continue
            if row.get("audit_kind") == "baseline":
                baseline = row
                continue
            if row.get("audit_kind") not in (
                    "catalog_entry", "infrastructure_module", "promoted_entry"):
                continue
            rid = row.get("record_id")
            match = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid) if isinstance(rid, str) else None
            if not match:
                continue
            key = row.get("entry_id") or match[1]
            version = int(match[2])
            if key not in versions or version > versions[key]:
                versions[key] = version
                rows[key] = row
    promoted = {key for key, row in rows.items() if row["audit_kind"] == "promoted_entry"}
    covered = (active & rows.keys()) - promoted
    verdicts = {verdict: sum(1 for key in covered if rows[key].get("verdict") == verdict)
                for verdict in AUDIT_VERDICTS}
    return {
        "total_entries": len(active),
        "covered_entries": len(covered),
        "total_decls": total_decls,
        "audited_decls": sum(len(rows[key].get("audited_declarations") or []) for key in covered),
        "verdicts": verdicts,
        "baseline": baseline,
        "records": len(rows),
        "promoted": len(promoted),
    }


def render_coverage(lang: str) -> str:
    data = audit_coverage()
    total, covered = data["total_entries"], data["covered_entries"]
    decls, audited = data["total_decls"], data["audited_decls"]
    entry_share = 100.0 * covered / total if total else 0.0
    decl_share = 100.0 * audited / decls if decls else 0.0
    verdicts = data["verdicts"]
    baseline = data["baseline"] or {}
    anchor = baseline.get("baseline_commit", "")
    carried = baseline.get("carried_records_count", 0)
    if lang == "zh":
        catalog = "../../formalization.yaml"
        header = (f"**自动生成的覆盖统计** —— [`formalization.yaml`]({catalog}) 中的活跃 "
                  "`proved` 条目与本登记簿最新 `catalog_entry` 记录的对照：")
        entry_line = (f"- 已审活跃 `proved` 条目：**{number(covered)} / {number(total)}**"
                      f"（{entry_share:.1f}%）")
        ledger_line = (f"- 登记簿共 **{number(data['records'])}** 个条目，其中 "
                       f"**{number(covered)}** 个活跃，**{number(data['promoted'])}** 个已移至上游。")
        verdict_line = (
            f"- 活跃条目审计结论：`verified_faithful`：**{number(verdicts['verified_faithful'])}**，"
            f"`verified_with_caveats`：**{number(verdicts['verified_with_caveats'])}**，"
            f"`needs_revision`：**{number(verdicts['needs_revision'])}**")
        decl_line = (f"- 已审声明：**{number(audited)} / {number(decls)}**（{decl_share:.1f}%）")
        baseline_line = (f"- 压缩基线：`{baseline.get('record_id', '')}`，锚定 `{anchor}`"
                         f"（承接 {number(carried)} 条记录）")
    else:
        catalog = "../formalization.yaml"
        header = ("**Generated coverage** — active `proved` entries in "
                  f"[`formalization.yaml`]({catalog}) compared with the latest "
                  "`catalog_entry` records in this registry:")
        entry_line = (f"- Active `proved` entries audited: **{number(covered)} / {number(total)}** "
                      f"({entry_share:.1f}%)")
        ledger_line = (f"- **{number(covered)}** active entries + "
                       f"**{number(data['promoted'])}** promoted entries = "
                       f"**{number(data['records'])}** total ledger entries.")
        verdict_line = (
            "- Active entry verdicts: "
            f"`verified_faithful`: **{number(verdicts['verified_faithful'])}**, "
            f"`verified_with_caveats`: **{number(verdicts['verified_with_caveats'])}**, "
            f"`needs_revision`: **{number(verdicts['needs_revision'])}**")
        decl_line = (f"- Audited declarations: **{number(audited)} / {number(decls)}** "
                     f"({decl_share:.1f}%)")
        baseline_line = (f"- Compaction baseline: `{baseline.get('record_id', '')}` at `{anchor}` "
                         f"({number(carried)} carried records)")
    return "\n".join((header, "", entry_line, ledger_line, verdict_line, decl_line, baseline_line))


def coverage_outputs(check: bool) -> int:
    """Refresh or verify the generated coverage block on both audit pages."""
    problems = stale = touched = 0
    for relative in SEMANTIC_PAGES:
        page = ROOT / relative
        if not page.is_file():
            print(f"[problem] {relative}: required page is missing", flush=True)
            problems += 1
            continue
        text = page.read_text(encoding="utf-8")
        blocks, page_problems = scan(text)
        for problem in page_problems:
            print(f"[problem] {relative}: {problem}", flush=True)
            problems += 1
        if page_problems:
            continue
        allowed_page_blocks = {"coverage"}
        if relative == "docs/SEMANTIC_AUDIT.md":
            allowed_page_blocks.add("archive")
        if any(name not in allowed_page_blocks for name, _body, _s, _e in blocks):
            print(f"[problem] {relative}: unexpected block on the audit page", flush=True)
            problems += 1
            continue
        matches = [(name, start, end) for name, _body, start, end in blocks if name == "coverage"]
        if len(matches) != 1:
            print(f"[problem] {relative}: expected exactly one coverage block", flush=True)
            problems += 1
            continue
        _name, start, end = matches[0]
        lang = "zh" if "zh-CN" in page.parts else "en"
        marker = ("<!-- generated:coverage:begin -->\n"
                  f"{render_coverage(lang)}\n<!-- generated:coverage:end -->")
        rebuilt = text[:start] + marker + text[end:]
        if rebuilt == text:
            continue
        if check:
            stale += 1
            print(f"[stale] {relative}", flush=True)
        else:
            page.write_text(rebuilt, encoding="utf-8")
            touched += 1
            print(f"[updated] {relative}", flush=True)
    if check:
        if stale or problems:
            print(f"{stale} stale page(s), {problems} coverage problem(s); "
                  "run python3 -B scripts/docs_build.py.", flush=True)
            return 1
        print("Coverage blocks match the registry.", flush=True)
        return 0
    print(f"{touched} coverage page(s) updated.", flush=True)
    return 1 if problems else 0


def scan(text: str) -> tuple[list[tuple[str, str, int, int]], list[str]]:
    """Locate generated blocks and report any structural defect.

    Markers must pair up in order: a begin marker, its body, and the matching
    end marker. A missing end, a name that does not match the open block, and a
    duplicate name in the same page are all defects, because a body that spans
    unrelated prose would let the build overwrite hand-written text.
    """
    problems: list[str] = []
    blocks: list[tuple[str, str, int, int]] = []
    open_name = None
    open_start = 0
    body_start = 0
    for match in MARKER_RE.finditer(text):
        name, kind = match.group(1), match.group(2)
        if kind == "begin":
            if open_name is not None:
                problems.append(
                    f"block `{open_name}` opened twice before it closed")
                return blocks, problems
            open_name, open_start, body_start = name, match.start(), match.end()
        else:
            if open_name is None:
                problems.append(f"block `{name}` closes without opening")
                continue
            if name != open_name:
                problems.append(
                    f"block `{open_name}` closed by `{name}`")
                return blocks, problems
            blocks.append((name, text[body_start:match.start()],
                           open_start, match.end()))
            open_name = None
    if open_name is not None:
        problems.append(f"block `{open_name}` has no closing marker")
    names = [name for name, _body, _s, _e in blocks]
    for name in sorted({name for name in names if names.count(name) > 1}):
        problems.append(f"block `{name}` appears more than once")
    return blocks, problems


def build(check: bool) -> int:
    reg = Registry()
    stale = 0
    touched = 0
    problems: list[str] = []
    expected = required_blocks(reg)
    for page in pages():
        relative = page.relative_to(ROOT).as_posix()
        if not page.exists():
            problems.append(f"{relative}: required page is missing")
            continue
        text = page.read_text(encoding="utf-8")
        chinese = "zh-CN" in page.parts or page.name.endswith(".zh-CN.md")
        lang = "zh" if chinese else "en"
        blocks, page_problems = scan(text)
        for problem in page_problems:
            problems.append(f"{relative}: {problem}")
        names = [name for name, _body, _s, _e in blocks]
        for name in names:
            if name not in allowed(reg):
                problems.append(f"{relative}: unknown block `{name}`")
        for name in expected.get(relative, []):
            if name not in names:
                problems.append(f"{relative}: expected block `{name}` is missing")

        # A page whose markers are malformed is reported, never rewritten: the
        # body boundaries are not trustworthy, so writing could overwrite prose.
        if page_problems:
            continue

        known = allowed(reg)
        problems_before = len(problems)
        rebuilt = text
        for name, body, start, end in reversed(blocks):
            if name not in known:
                continue
            replacement = render(name, reg, lang, body, problems)
            marker = f"<!-- generated:{name}:begin -->\n{replacement}\n<!-- generated:{name}:end -->"
            rebuilt = rebuilt[:start] + marker + rebuilt[end:]
        if rebuilt == text or (not check and len(problems) != problems_before):
            continue
        if check:
            stale += 1
            print(f"[stale] {relative}", flush=True)
        else:
            page.write_text(rebuilt, encoding="utf-8")
            touched += 1
            print(f"[updated] {relative}", flush=True)

    for page in expected:
        if not (ROOT / page).exists():
            problems.append(f"{page}: required page is missing")

    if problems:
        seen = []
        for problem in problems:
            if problem not in seen:
                seen.append(problem)
                print(f"[problem] {problem}", flush=True)
    if check:
        if stale or problems:
            print(f"{stale} stale page(s), {len(set(problems))} structural "
                  f"problem(s); run python3 -B scripts/docs_build.py.",
                  flush=True)
            return 1
        print("Generated blocks match the registry.", flush=True)
        return 0
    print(f"{touched} page(s) updated.", flush=True)
    return 1 if problems else 0


def listing() -> int:
    problems = 0
    for page in pages():
        if not page.exists():
            print(f"[missing] {page.relative_to(ROOT).as_posix()}")
            problems += 1
            continue
        blocks, page_problems = scan(page.read_text(encoding="utf-8"))
        names = [name for name, _body, _s, _e in blocks]
        if names:
            print(f"{page.relative_to(ROOT).as_posix()}: {', '.join(names)}")
        for problem in page_problems:
            print(f"[problem] {page.relative_to(ROOT).as_posix()}: {problem}")
            problems += 1
    for relative in SEMANTIC_PAGES:
        page = ROOT / relative
        if not page.is_file():
            print(f"[missing] {relative}")
            problems += 1
            continue
        blocks, page_problems = scan(page.read_text(encoding="utf-8"))
        names = [name for name, _body, _s, _e in blocks]
        if names:
            print(f"{relative}: {', '.join(names)}")
        for problem in page_problems:
            print(f"[problem] {relative}: {problem}")
            problems += 1
    return 1 if problems else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true",
                        help="report stale blocks instead of rewriting them")
    parser.add_argument("--list", action="store_true",
                        help="list the blocks carried by each page and exit")
    args = parser.parse_args()
    if args.list:
        return listing()
    status = build(args.check)
    if coverage_outputs(args.check):
        status = 1
    return status


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError) as error:
        sys.exit(f"[docs] {error}")
