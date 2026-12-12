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

Usage:
    python3 -B scripts/docs_build.py            # rewrite every block in place
    python3 -B scripts/docs_build.py --check    # exit 1 if any block is stale
    python3 -B scripts/docs_build.py --list     # show block names and pages

The script only reads the registry and the catalog; it never writes outside the
Markdown files that carry a block, and it does not touch `formalization.yaml`.
"""

from __future__ import annotations

import argparse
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
    "PROOFS.md",
    "STATEMENTS.md",
    "PAPERS.md",
    "PAPERS.zh-CN.md",
]
PAGE_GLOB = ["docs/domains/*.md", "docs/zh-CN/domains/*.md"]

# The four presentation layers. `catalog/domains/<Domain>.yaml` carries the
# layer of every catalogued domain; the two infrastructure namespaces have no
# catalog file and sit in Layer 1 by convention (they are not chemistry).
LAYER_NAMES = {
    1: ("Mathematical & Systems Foundations", "数学与系统基础"),
    2: ("Core Physical & Theoretical Chemistry", "核心物理与理论化学"),
    3: ("Chemical Subdisciplines & Computation", "化学分支与计算"),
    4: ("Materials, Interfaces & Applied Chemistry", "材料、界面与应用化学"),
}
INFRASTRUCTURE_LAYER = {"Megatheorems": 1, "Meta": 1}

KIND_ORDER = ("core_library", "paper", "conjecture", "comparator")


class Registry:
    """The counts the documentation quotes, computed from the registry."""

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
            else:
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
        link(f"kernel--verified theorems-{number(reg.total_verified)}", "success",
             label(lang, "Kernel-verified theorems", "内核验证定理")),
        link(f"proved entries-{number(reg.count(status='proved'))}", "informational",
             label(lang, "Proved entries", "已证条目")),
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
        + label(lang, f"registered namespaces ({scientific} not counting the two infrastructure ones)",
                f"个登记命名空间（其中 {scientific} 个非基础设施域）"),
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
    """Refresh the theorem column of a papers table, keeping every hand column."""
    previous = previous.strip("\n")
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
                entry = by_path.get(target.rstrip("/"))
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
    """One-line verified totals, used by the proof index."""
    core = reg.theorems(kind="core_library")
    paper = reg.theorems(kind="paper")
    conjecture = reg.theorems(kind="conjecture")
    comparator = reg.theorems(kind="comparator")
    entries = reg.count(status="proved")
    audited = reg.count(status="statement_audited")
    head = label(lang, "**Current verified totals:**", "**当前已验证总量：**")
    body = label(
        lang,
        f" {number(reg.total_verified)} kernel-verified theorems across {number(entries)} "
        f"proved entries ({number(core)} core library, {number(paper)} paper, "
        f"{number(conjecture)} conjecture and {number(comparator)} comparator), plus "
        f"{number(reg.total_audited)} audited declarations across "
        f"{number(audited)} statement-audited entries.",
        f" {number(reg.total_verified)} 条内核验证定理，分布于 {number(entries)} 个已证条目"
        f"（核心库 {number(core)}、论文 {number(paper)}、猜想 {number(conjecture)}、"
        f"comparator {number(comparator)}），另有 {number(reg.total_audited)} 条已审声明，"
        f"分布于 {number(audited)} 个已审陈述条目。")
    return "> " + head + body


def render_bykind(reg: Registry, lang: str) -> str:
    parts = []
    for kind in KIND_ORDER:
        entries = [e for e in reg.entries if e["kind"] == kind]
        proved = sum(1 for e in entries if e["status"] == "proved")
        audited = len(entries) - proved
        theorems = sum(reg.verified(e) for e in entries)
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
        d_audited = len(entries) - d_proved
        d_theorems = sum(reg.verified(e) for e in entries)
        d_declarations = sum(reg.audited(e) for e in entries)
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
    audited = len(entries) - proved
    theorems = sum(reg.verified(e) for e in entries)
    declarations = sum(reg.audited(e) for e in entries)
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


def split_row(line: str) -> list[str]:
    if not line.startswith("|"):
        return []
    cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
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


def render(name: str, reg: Registry, lang: str, previous: str,
           problems: list[str]) -> str:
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
             "papers-table:1", "papers-table:2", "papers-table:3"}
    for domain in reg.domains:
        names.add(f"domain-summary:{domain}")
        names.add(f"domain-table:{domain}")
    return names


def required_blocks(reg: Registry) -> dict[str, list[str]]:
    """Every page that must carry a block, and the blocks it must carry."""
    expected = {page: ["badges", "stats", "matrix", "bykind", "bylayer"]
                for page in ("README.md", "README.zh-CN.md")}
    expected["PROOFS.md"] = ["totals"]
    expected["PAPERS.md"] = ["totals"]
    expected["PAPERS.zh-CN.md"] = ["totals"]
    expected["docs/domains/README.md"] = ["stats", "bykind", "bylayer", "matrix"]
    expected["docs/zh-CN/domains/README.md"] = ["stats", "bykind", "bylayer", "matrix"]
    for domain in reg.domains:
        expected[f"docs/domains/{domain}.md"] = (
            [f"domain-summary:{domain}"]
            + ([f"domain-table:{domain}"] if reg.in_domain(domain) else []))
    expected["docs/zh-CN/domains/README.md"] = ["stats", "bykind", "bylayer", "matrix"]
    return expected


def pages() -> list[Path]:
    found = {ROOT / page for page in PAGES}
    for pattern in PAGE_GLOB:
        found.update(ROOT.glob(pattern))
    return sorted(found)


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
        rebuilt = text
        for name, body, start, end in reversed(blocks):
            if name not in known:
                continue
            replacement = render(name, reg, lang, body, problems)
            marker = f"<!-- generated:{name}:begin -->\n{replacement}\n<!-- generated:{name}:end -->"
            rebuilt = rebuilt[:start] + marker + rebuilt[end:]
        if rebuilt == text:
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
    return build(args.check)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError) as error:
        sys.exit(f"[docs] {error}")
