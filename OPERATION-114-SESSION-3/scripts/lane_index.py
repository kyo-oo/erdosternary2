#!/usr/bin/env python3
"""Generate LANE-INDEX.md, the navigable index of the core-only Lean lane of Operation 114.

Usage (from any directory; only the Python standard library is used, no Lean toolchain):

    python3 OPERATION-114-SESSION-3/scripts/lane_index.py            # (re)write LANE-INDEX.md
    python3 OPERATION-114-SESSION-3/scripts/lane_index.py --check    # exit 1 when LANE-INDEX.md is stale
    python3 OPERATION-114-SESSION-3/scripts/lane_index.py --dump     # print what was parsed

What the script reads.  Every `OPERATION-114-SESSION-3/lean/*.lean` is read as text.  A small
lexer replaces comments and string literals by blanks (newlines kept, so line numbers survive),
while it keeps the text of every doc comment `/-- ... -/`.  On the blanked source the script finds

  * the declarations: `theorem` / `lemma` (counted as theorems) and `def`, `abbrev`, `structure`,
    `inductive`, `class`, `instance` (counted as definitions), each with its line, its short name
    and the namespace block it sits in (`namespace X ... end X`; a file without a `namespace` block
    declares at the root);
  * the first line of the doc comment that precedes a declaration (a declaration without a doc
    comment is shown with its own first source line);
  * the `#print axioms NAME` lines: NAME is resolved to a declaration of the same file, or (when
    it is qualified, e.g. `R1D.Gate`) to a declaration of any lane module; a name that cannot be
    resolved is reported at the end of the run and in the generated file.

What the script writes.  `OPERATION-114-SESSION-3/LANE-INDEX.md`: the totals at the top (modules,
theorems, definitions, lines, audited declarations), then

  1. the thematic guide (THEMES below): for every theme its modules and the entry-point theorems
     to read first; every entry-point name is checked against the parsed declarations, so a
     renamed theorem makes the run fail instead of silently emptying the guide;
  2. the overview of the modules (compile order, namespace, lines, theorems, definitions, audited
     declarations, imports);
  3. one table per module: its main theorems (the audited declarations `#print axioms`; a file
     without such lines lists all its theorems) with the first line of their doc comments;
  4. the global alphabetical index of the theorem names -> module;
  5. the index of the named propositions (`def NAME ... : Prop := ...`), the hypotheses of the lane;
  6. the check and research scripts of `OPERATION-114-SESSION-3/scripts/` and the modules they name.

The output is deterministic: no date, no path of the working copy.  `--check` regenerates the
text in memory and compares it with the committed file.  The run fails when an entry point of the
guide or a `#print axioms` target cannot be resolved, or when the output contains one of the words
the campaign bans.
"""

from __future__ import annotations

import argparse
import ast
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent        # OPERATION-114-SESSION-3/scripts
SESSION = HERE.parent                         # OPERATION-114-SESSION-3
LANE_DIR = SESSION / "lean"
SCRIPTS_DIR = HERE
OUT_FILE = SESSION / "LANE-INDEX.md"

THEOREM_KEYWORDS = ("theorem", "lemma")
DEFINITION_KEYWORDS = ("def", "abbrev", "structure", "inductive", "class", "instance")
DECL_KEYWORDS = THEOREM_KEYWORDS + DEFINITION_KEYWORDS
MODIFIER_WORDS = ("private", "protected", "noncomputable", "unsafe", "partial", "scoped",
                  "local", "meta", "inline", "extern")

DECL_RE = re.compile(
    r"^(?P<mods>(?:(?:" + "|".join(MODIFIER_WORDS) + r")\s+|@\[[^\]]*\]\s+)*)"
    r"(?P<kw>" + "|".join(DECL_KEYWORDS) + r")\b(?P<rest>.*)$"
)
MODIFIER_ONLY_RE = re.compile(
    r"^(?:(?:" + "|".join(MODIFIER_WORDS) + r")\s+|@\[[^\]]*\]\s*)+$"
)
NAME_RE = re.compile(r"^\s*(?P<name>«[^»]*»|[^\s(\[{:\"«]+)")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+(?P<name>[^\s({]+)")
END_RE = re.compile(r"^\s*end(?:\s+(?P<name>[^\s]+))?\s*$")
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+(?P<name>\S+)")

BANNED_WORDS = ("honestly", "honest", "genuinely", "genuine", "truly", "really", "frankly",
                "legitimately", "literally")


# ----------------------------------------------------------------------------------------------
# The lexer: blank the comments, keep the doc comments
# ----------------------------------------------------------------------------------------------

@dataclass
class Comment:
    start_line: int          # 1-based
    end_line: int            # 1-based (the line of the closing `-/`)
    kind: str                # "doc" (`/--`), "module" (`/-!`), "plain" (`/-`), "line" (`--`)
    text: str

    def first_line(self) -> str:
        """The first non-empty line of the comment, with runs of blanks collapsed."""
        for raw in self.text.splitlines():
            s = " ".join(raw.split())
            if s:
                return s
        return ""


def strip_comments(src: str) -> tuple[list[str], list[Comment]]:
    """Blank every comment and every string literal of `src`, keeping the line structure.

    Returns the blanked source (one string per line) and the list of comments in order.
    Block comments nest as in Lean (`/-` opens, `-/` closes); `/--` is a doc comment, `/-!` a
    module doc, `--` a line comment.
    """
    n = len(src)
    out = list(src)
    comments: list[Comment] = []
    i = 0
    line = 1

    def blank(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = src[i]
        if c == "\n":
            line += 1
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            comments.append(Comment(line, line, "line", src[i + 2:j]))
            blank(i, j)
            i = j
        elif src.startswith("/-", i):
            start_line = line
            if src.startswith("/--", i):
                kind, body = "doc", i + 3
            elif src.startswith("/-!", i):
                kind, body = "module", i + 3
            else:
                kind, body = "plain", i + 2
            depth = 1
            j = body
            text_start = j
            text_end = j
            while j < n and depth > 0:
                if src.startswith("/-", j):
                    depth += 1
                    blank(j, j + 2)
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    if depth == 0:
                        text_end = j
                    blank(j, j + 2)
                    j += 2
                elif src[j] == "\n":
                    line += 1
                    j += 1
                else:
                    blank(j, j + 1)
                    j += 1
            comments.append(Comment(start_line, line, kind, src[text_start:text_end]))
            blank(i, body)
            i = j
        elif c == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    blank(j, j + 2)
                    j += 2
                elif src[j] == '"':
                    blank(j, j + 1)
                    j += 1
                    break
                elif src[j] == "\n":
                    line += 1
                    j += 1
                else:
                    blank(j, j + 1)
                    j += 1
            blank(i, i + 1)
            i = j
        else:
            i += 1
    return "".join(out).split("\n"), comments


# ----------------------------------------------------------------------------------------------
# The declarations of one module
# ----------------------------------------------------------------------------------------------

@dataclass
class Decl:
    module: str
    name: str
    kind: str                  # "theorem", "def", ...
    namespace: str             # "" at the root
    line: int
    doc: str                   # first line of the doc comment, "" when there is none
    stmt: str                  # the first source line of the declaration
    is_prop: bool = False      # `def NAME ... : Prop := ...`

    @property
    def is_theorem(self) -> bool:
        return self.kind in THEOREM_KEYWORDS

    @property
    def qualified(self) -> str:
        return f"{self.namespace}.{self.name}" if self.namespace else self.name

    @property
    def gloss(self) -> str:
        """The first line of the doc comment, or the statement when there is none."""
        if self.doc:
            return self.doc
        return f"(no doc comment) {self.stmt}"


@dataclass
class Module:
    filename: str
    path: Path
    lines: int
    imports: list[str] = field(default_factory=list)
    decls: list[Decl] = field(default_factory=list)
    comments: list[Comment] = field(default_factory=list)
    audited: list[tuple[str, Decl | None]] = field(default_factory=list)
    options: list[str] = field(default_factory=list)

    @property
    def name(self) -> str:
        return self.path.stem

    @property
    def theorems(self) -> list[Decl]:
        return [d for d in self.decls if d.is_theorem]

    @property
    def definitions(self) -> list[Decl]:
        return [d for d in self.decls if not d.is_theorem]

    @property
    def propositions(self) -> list[Decl]:
        return [d for d in self.decls if d.is_prop]

    def namespaces(self) -> dict[str, int]:
        """namespace -> number of declarations declared in it ("" is the root)."""
        counts: dict[str, int] = {}
        for d in self.decls:
            counts[d.namespace] = counts.get(d.namespace, 0) + 1
        return counts

    def main_decls(self) -> list[tuple[str, Decl | None]]:
        """The audited declarations, in source order, without repetition; a file without
        `#print axioms` lines lists all its theorems."""
        if self.audited:
            seen: set[int] = set()
            out: list[tuple[str, Decl | None]] = []
            for target, d in self.audited:
                key = id(d) if d is not None else ("unresolved", target)
                if key in seen:
                    continue
                seen.add(key)
                out.append((target, d))
            return out
        return [(d.name, d) for d in self.theorems]

    def resolve(self, name: str) -> Decl | None:
        for d in self.decls:
            if d.name == name or d.qualified == name:
                return d
        return None


def statement_of(code: list[str], idx: int, max_lines: int = 4, max_chars: int = 240) -> str:
    """The statement of the declaration starting at line `idx` (0-based) of the blanked source:
    the first lines up to the one that carries `:=` or `where`, on one line."""
    parts: list[str] = []
    for k in range(idx, min(idx + max_lines, len(code))):
        s = " ".join(code[k].split())
        if s:
            parts.append(s)
        if ":=" in s or " where" in s:
            break
        if sum(len(p) for p in parts) > max_chars:
            break
    text = " ".join(parts)
    if len(text) > max_chars:
        text = text[:max_chars].rstrip() + " …"
    return text


def parse_module(path: Path) -> Module:
    src = path.read_text(encoding="utf-8")
    lines = src.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    code, comments = strip_comments(src)
    mod = Module(filename=path.name, path=path, lines=len(lines), comments=comments)

    # the comment that ends on a given line
    comment_by_end: dict[int, Comment] = {c.end_line: c for c in comments}

    stack: list[str] = []
    pending_doc: str | None = None
    for idx, raw in enumerate(code):
        lineno = idx + 1
        stripped = raw.strip()
        if stripped == "":
            if lineno in comment_by_end:
                c = comment_by_end[lineno]
                pending_doc = c.first_line() if c.kind == "doc" else None
            continue
        m = NAMESPACE_RE.match(raw)
        if m:
            stack.append(m.group("name"))
            pending_doc = None
            continue
        m = END_RE.match(raw)
        if m:
            name = m.group("name")
            if name is not None:
                # `end X` closes the namespace whose name is X or ends with `.X`; after
                # `namespace A.B ... end B` the namespace `A` stays open
                for k in range(len(stack) - 1, -1, -1):
                    full = stack[k]
                    if full == name:
                        del stack[k:]
                        break
                    if full.endswith("." + name):
                        del stack[k + 1:]
                        stack[k] = full[:-(len(name) + 1)]
                        break
            pending_doc = None
            continue
        if stripped.startswith("import "):
            mod.imports.append(stripped[len("import "):].strip())
            pending_doc = None
            continue
        if stripped.startswith("set_option "):
            mod.options.append(" ".join(stripped.split()))
            pending_doc = None
            continue
        m = PRINT_AXIOMS_RE.match(raw)
        if m:
            mod.audited.append((m.group("name"), None))
            pending_doc = None
            continue
        m = DECL_RE.match(stripped)
        if m:
            kw = m.group("kw")
            nm = NAME_RE.match(m.group("rest"))
            name = nm.group("name") if nm else f"{kw}@{lineno}"
            rest = m.group("rest")[nm.end():] if nm else m.group("rest")
            is_prop = False
            if kw == "def":
                # the signature ends at the first `:=` (or ` where`); a proposition ends with `: Prop`
                stop = len(rest)
                for stop_str in (":=", " where"):
                    p = rest.find(stop_str)
                    if p >= 0:
                        stop = min(stop, p)
                is_prop = bool(re.search(r":\s*Prop\s*$", rest[:stop].rstrip()))
            mod.decls.append(Decl(
                module=mod.name, name=name, kind=kw, namespace=".".join(stack), line=lineno,
                doc=pending_doc or "", stmt=statement_of(code, idx), is_prop=is_prop))
            pending_doc = None
            continue
        if MODIFIER_ONLY_RE.match(stripped):
            continue
        pending_doc = None
    return mod


def parse_lane(lane_dir: Path) -> tuple[list[Module], list[str]]:
    problems: list[str] = []
    modules = [parse_module(p) for p in sorted(lane_dir.glob("*.lean"), key=lambda p: p.name)]
    by_qualified: dict[str, Decl] = {}
    for m in modules:
        for d in m.decls:
            by_qualified.setdefault(d.qualified, d)
    for m in modules:
        resolved: list[tuple[str, Decl | None]] = []
        for target, _ in m.audited:
            d = m.resolve(target)
            if d is None and target in by_qualified:
                d = by_qualified[target]
            if d is None:
                problems.append(f"{m.name}.lean: `#print axioms {target}` names no declaration "
                                f"of the lane")
            resolved.append((target, d))
        m.audited = resolved
    return modules, problems


# ----------------------------------------------------------------------------------------------
# The thematic guide
# ----------------------------------------------------------------------------------------------
# Every entry is (module file, role of the module in the theme, entry points to read first).
# The entry points are declaration names of the module (short or qualified); the generator fails
# when one of them is not found.

THEMES: list[dict] = [
    {
        "title": "The base lane: the earlier campaign's files",
        "text": (
            "Five standalone files of the earlier campaign import nothing and declare at the root "
            "namespace, each with its own copy of the vocabulary `d` and `quiet`. They kill the small "
            "exponents and the odd powers of 2 and state the monolith's certificate; every later "
            "module restates what it needs from them."
        ),
        "modules": [
            ("certificate.lean", "the conditional certificate: the monolith's statement from the two faces",
             ["erdos_ternary_pow4'", "theorem1"]),
            ("theorem1.lean", "the rung 4 ^ (3 m + 2) ≡ 7 (mod 9): every exponent K ≡ 2 (mod 3) is loud at column 1",
             ["theorem1", "theorem1_loud", "face_r2", "unit_form_seven"]),
            ("kills.lean", "the direct kills of the exponents 5 to 13 with their witness columns",
             ["kill_K5", "quiet_powers_small"]),
            ("odd2_lemma.lean", "every odd power of 2 has the digit 2 in column 0",
             ["odd2"]),
            ("mod8_lemma.lean", "the auxiliary law 3 ^ j + 1 = 2 ^ e iff j ∈ {0, 1}",
             ["mod8"]),
        ],
    },
    {
        "title": "The statement and its equivalent forms",
        "text": (
            "`R1D.Gate` is the single open proposition of the lane (see `ROUNDS-SUMMARY.md`). The "
            "modules of this theme state it in the monolith's vocabulary (`noTernaryTwo`, "
            "`ErdosTernary2`), in the quiet tree (`R2B.TreeGate`), as the absence of shadows "
            "(`R4D.Shadow`), as the even-exponent statement (`R10A.EvenLoud`), as the omega-shadow "
            "wave tail (`R8C.TailF`), as the socket (`R6A.ustar_socket`), as the clean-word equation "
            "of `R9C` and as the two cube faces (`R6C.F0`, `R6C.F1`), and they prove that all these "
            "forms are equivalent. Read `R1D.Gate` and `R1D.erdos_ternary_2_of_gate` first; the crown "
            "collects every equivalence in `R9A.equivalent_forms` and the final ledger in "
            "`R14C.ledger_equivalent`."
        ),
        "modules": [
            ("r1d_statement.lean", "the monolith's statement and the gate in core Lean",
             ["quiet", "noTernaryTwo", "Gate", "ErdosTernary2", "erdos_ternary_2_of_gate",
              "erdos_ternary_2_universal", "odd_loud", "loud_below_nine", "gate_of_faces"]),
            ("r1c_tree_gate.lean", "the gate in tree form (finite determination)",
             ["quiet_iff_finite", "quiet_iff_surv", "gate_iff_tree"]),
            ("r2b_least.lean", "the third form of the open proposition",
             ["TreeGate", "tree_gate_iff_gate", "erdos_ternary_2_iff_tree_gate"]),
            ("r6c_cube.lean", "the two cube faces F0 and F1 behind `R1D.gate_of_faces`",
             ["F0", "F1", "repunit_cube", "nk_mem_F0", "cube_digit", "col_mod", "C1_F0", "C1_F1"]),
            ("r8c_omegatail.lean", "the omega-shadow wave tail of the monolith is the gate",
             ["TailF", "shadow_imp_tail", "tailF_iff_gate"]),
            ("r6a_selector.lean", "the socket is the gate",
             ["ustar_socket", "ustar_socket_iff"]),
            ("r9c_separation.lean", "the clean-word equation is the gate",
             ["cleanQuot", "gate_iff_clean_word_equation", "remaining_content_iff_gate"]),
            ("rA10a_climb.lean", "the even-exponent statement is the gate",
             ["EvenLoud", "even_iff_gate", "even_iff_tailF"]),
            ("r9a_crown.lean", "every equivalence in one place",
             ["gate_iff_tree_gate", "gate_iff_erdos_ternary_2", "gate_iff_no_shadow",
              "gate_iff_socket", "gate_iff_tailF", "gate_iff_clean_word_equation", "gate_iff_all",
              "equivalent_forms"]),
            ("rA14c_crown2.lean", "the final ledger, proved",
             ["ledger_equivalent", "ledger_stronger", "ledger_refuted"]),
        ],
    },
    {
        "title": "The quiet tree",
        "text": (
            "`quietN n r` says that the low n ternary digits of 4 ^ r avoid the digit 2; level n + 1 "
            "of the quiet tree is the list `surv (n + 1)` of the residue classes modulo 3 ^ n with "
            "that property. `spine.lean` is the arithmetic base of every other module (the digit "
            "`d`, the stabilised unit `e`, the lifting-the-exponent law for the base 4, Theorem I, "
            "Theorem II and the valuation `v3`) and `quiet_tree.lean` proves the odometer law and "
            "that every level has exactly 2 ^ n classes. The gate says that no integer point K ≥ 5 "
            "lies in level 2 K of the tree (`R2B.TreeGate`); a shadow is an exponent that lies in "
            "every level (`R4D.Shadow`)."
        ),
        "modules": [
            ("spine.lean", "the arithmetic base of the lane: `d`, `e`, LTE for the base 4, Theorems I and II, `v3`",
             ["d", "e", "pow4_3s_eq", "not_dvd_pow4", "theorem_I", "theorem_I_low", "theorem_II",
              "v3_spec"]),
            ("quiet_tree.lean", "the tree at every depth: the odometer law, two lifts, 2 ^ n classes per level",
             ["quietN", "surv", "liftRes", "odometer", "digits_lift", "surv_length", "surv_nodup",
              "quiet_classes_count"]),
            ("residue_kills.lean", "the earlier campaign's kernel tables of the levels 5 to 10",
             ["quiet_mod", "table5", "killed5", "count5", "table10"]),
            ("r1c_tree_gate.lean", "finite determination and the density law",
             ["quiet_iff_finite", "quiet_iff_surv", "quiet_block_bound", "quiet_exponents_bound",
              "quiet_density_zero"]),
            ("r5b_order.lean", "the order of 4 modulo 3 ^ (n + 1), the valuation of 4 ^ n − 1, the cascade unit `e`",
             ["four_pow_congr_iff", "four_pow_order", "v3_four_pow_sub_one", "e_mod_nine",
              "e_mod_27", "e_digits_stable", "lift_low", "odometer_e"]),
            ("r4b_phi.lean", "the bijection `phi` between binary words and the survivors",
             ["phi", "bval", "phi_digits", "surv_bijection", "pow4_phi_mod", "phi_table_4"]),
            ("r4d_element.lean", "a shadow is a survivor at every level; the level-7 table",
             ["Shadow", "quiet_of_window", "shadow_iff_levels", "surv8_eq", "shadow_survivor_seven",
              "loud_of_residue", "shadow_below_three_pow"]),
            ("r7c_records.lean", "level laws of the tree",
             ["surv_mono", "kill_ge_of_surv", "surv_below", "kill_max_surv"]),
            ("r5c_small.lean", "small integers deep in the quiet tree",
             ["small_deep_exist", "deep_count", "phi_ones", "small_deep_ones"]),
            ("r4c2_modpow.lean", "the modular mirror `survM` of the tree",
             ["survM", "survM_eq", "survM_length", "range_filter_mod"]),
            ("rA11b_tables.lean", "the ascending tables of the levels 12, 13 and 14 as kernel receipts",
             ["levelUp", "table_eq_twelve", "table_eq_thirteen", "table_eq_fourteen",
              "shadow_survivor_fourteen", "loud_of_residue_fourteen", "fire_row_fourteen"]),
        ],
    },
    {
        "title": "Digit transducers and tiling",
        "text": (
            "Multiplication by 4, by 16 and 64 and by 4 ^ d, read on the ternary digits, are carry "
            "transducers. `r1b_runs` proves the multiplication law of 4 and the division law "
            "`div_four_iff` (y is quiet iff every alternating state of 4 y is 0 or 1); `r5a_tiling` "
            "rewrites it as a tiling by the blocks 0 and 11 and counts the tilings; "
            "`r4c_transducers` and `r6b_distances` derive the dead distances between two shadows; "
            "`r9b_automaton` (a monolith port; see the theme on the monolith ports) packages the "
            "division pass and the mirror as one automaton."
        ),
        "modules": [
            ("r1b_runs.lean", "the multiplication law of 4, the alternating states, the division law",
             ["digit_mul_four", "quiet_mul_four_iff", "alt", "div_four_iff", "alt_bad_loud"]),
            ("r5a_tiling.lean", "the division law in tiling form; the Fibonacci count of the tilings",
             ["Tiling", "tiling", "div_four_tiling_iff", "even_runs_iff_tiling", "count_tilings",
              "count_pred_survivors_level", "count_succ_survivors"]),
            ("r4c_transducers.lean", "multiplication by 16 and by 64 as carry transducers",
             ["trCar", "trAcc", "digit_mul_sixteen", "sixteen_quiet_iff_zero", "no_gap_two_powers",
              "digit_mul_sixty_four", "loud_succ_three", "no_three_survivors"]),
            ("r6b_distances.lean", "multiplication by 4 ^ d for every d; the dead distances",
             ["digit_mul_pow4", "Half", "dead_of_half", "DeadDist", "dead_distance", "no_shadow_pair",
              "dead_list", "quiet_sixty_four_iff", "cube_force", "cube_shadow_nine"]),
            ("r9b_automaton.lean", "the quiet automaton: the two transducers as one",
             ["passState", "pass_state_step", "alt_eq_pass", "interface_identity",
              "mirror_quiet_iff_no_adjacent", "tiling_iff"]),
        ],
    },
    {
        "title": "The kill column and the bounded-window hypotheses",
        "text": (
            "The kill column `R4A.killColumn K` is the first column of 4 ^ K that carries the digit "
            "2 (`none` exactly for a shadow). A bound on it in terms of the number `R4A.D K` of "
            "ternary digits of K implies the gate: `R7C.KillBound5` (c (K) ≤ 3 D (K) + 3 for "
            "K ≥ 5; the form from K = 1, `R4A.KillBound`, is refuted) and, more generally, any "
            "sub-linear window (`R4A.gate_of_sublinear_window`, reduced to the window f = id "
            "`R12B.WindowId`). The receipts: the kernel for K < 501, modular arithmetic for the "
            "record holders of the kill column. `r8a_twoadic` adds the 2-adic candidate laws: the "
            "ratio law `R8A.TwoadicRatio` implies the gate, the linear law `R8A.TwoadicLaw` is "
            "refuted (`R12B.twoadic_law_refuted`)."
        ),
        "modules": [
            ("r4a_kill.lean", "the kill column, the digit count D, the window law, the kernel receipts K < 501",
             ["firstTwoFrom", "killColumn", "D", "digits_below_mod", "gate_of_window",
              "gate_of_sublinear_window", "KillBound", "kill_bound_501", "kill_bound_tight_567",
              "kill_bound_3D2_refuted"]),
            ("r5c_small.lean", "the low ternary digits of the exponent fix the kill column",
             ["kill_of_lowest_two", "kill_shift", "second_digit", "kill_of_second_digit"]),
            ("r7c_records.lean", "the corrected kill bound `KillBound5` implies the gate; the receipts for every record holder",
             ["KillBound5", "gate_of_kill_bound5", "kill_bound_refuted", "kill_bound5_501",
              "record_4538457", "record_28235272252"]),
            ("r7b_modpow.lean", "the record receipts through modular exponentiation",
             ["record_124984", "record_4538457", "kill_bound_4538457"]),
            ("r8a_twoadic.lean", "the 2-adic valuation of quiet numbers and the two candidate laws",
             ["v2", "v2_spec", "shadow_twoadic", "quiet_v2_ge", "shadow_cancellation",
              "TwoadicRatio", "TwoadicLaw", "gate_of_twoadic_ratio"]),
            ("rA12b_audit.lean", "the window f = id and the status of the kill bound and of the 2-adic laws",
             ["WindowId", "gate_of_window_id", "window_id_of_kill_bound5", "kill_bound5_consistent",
              "twoadic_counterexample", "twoadic_law_refuted"]),
            ("rA14c_crown2.lean", "the ledger's entries that are stronger than the gate",
             ["ledger_stronger", "sublinear_window_iff_window_id"]),
        ],
    },
    {
        "title": "The least counterexample: roofs, cuts and descent (rounds 1 to 3)",
        "text": (
            "A counterexample to the gate can be taken least; `R2B.least_portrait` lists its "
            "necessary conditions (6 ≤ m, m mod 3 in {0, 1}, in every survivor level, no proper "
            "cut). `r1a_roof` proves the roof congruence and the roof-cut descent and states the cut "
            "selector as a hypothesis; `r2a_guarded` exhibits the guarded family, which has no "
            "proper cut, so the cut selector is not a theorem; `r3a_descent` proves the descent "
            "column and the low-digit law of the exponent. The audit shows that the cut selector "
            "and the state selector are equivalent to the gate (`R12B.cut_selector_iff_gate`, "
            "`R12B.state_selector_iff_gate`)."
        ),
        "modules": [
            ("r1a_roof.lean", "the roof congruence, the paid set {0, 1, 4}, the roof-cut descent, the cut selector",
             ["roof_mod", "roof_descent", "ProperCut", "least_counterexample_no_cut",
              "gate_of_cut_selector", "gate_of_selector", "loud_witness"]),
            ("r2a_guarded.lean", "the block law on a paid roof and the guarded family without proper cuts",
             ["block_digits", "copied_roof_two", "guarded", "guarded_no_cut"]),
            ("r2b_least.lean", "the portrait of a least counterexample",
             ["least_six", "least_mod_three", "least_every_level", "least_no_cut", "least_portrait",
              "quiet_below_three_pow"]),
            ("r3a_descent.lean", "the descent column, the state selector, the low-digit law (declares no namespace)",
             ["least_descent_column", "gate_of_state_selector", "low_digit_lift",
              "loud_of_lowest_two", "rung_two"]),
        ],
    },
    {
        "title": "The selector and its lanes",
        "text": (
            "`R6A.selector_exactly_one` sorts every exponent m ≥ 5 into four cases: the class "
            "kernel (off the level-8 table: dead in the kernel, `R6A.kernel_fire_row`), the "
            "six-exclusion case, the parity-staircase case and the u*-stratum. "
            "`R6A.selector_dispatch` kills every shadow once the three lane hypotheses hold "
            "(`R6A.no_shadow_of_dispatch`), and the conjunction of the three lanes is the gate "
            "(`R12B.lanes_iff_gate`). `r10b_rider` and `r9z_r10b_rider_lanes` turn the thin lock of "
            "the two citation lanes into the 3-adic rider core `R10B.riderCore`; `rA11a_ustar` "
            "proves the covered anchor decomposition the selector runs on. The cut selector and the "
            "state selector (the theme on the least counterexample) are the two earlier selectors."
        ),
        "modules": [
            ("r6a_selector.lean", "the four-case selector, the dispatch, the socket",
             ["CoveredAnchor", "Thin", "SixRider", "PinnedRider", "ClassKernelCase",
              "selector_exactly_one", "kernel_fire_row", "selector_dispatch",
              "no_shadow_of_dispatch", "ustar_socket_iff", "SixExclusionLane",
              "ParityStaircaseLane", "UstarLane"]),
            ("r10b_rider.lean", "the 3-adic rider core of the thin lock (the file sorts before every round module)",
             ["ThinLevel", "riderCore", "e_stab", "riderCore_spec", "level_iff_core",
              "riderCore_coherent", "riderCore_four_receipts"]),
            ("r9z_r10b_rider_lanes.lean", "the thin lock is the rider core; the two citation lanes in terms of the rider cores",
             ["thin_iff_all_levels", "thin_unique", "six_exclusion_lane_iff",
              "parity_staircase_lane_iff", "SixExclusionLane5", "small_cores_not_level_four"]),
            ("rA11a_ustar.lean", "the covered anchor decomposition",
             ["CoveredAnchor", "anchorOf_spec", "covered_anchor_decomposition",
              "covered_anchor_unique", "v3_one_of_four"]),
        ],
    },
    {
        "title": "The monolith ports",
        "text": (
            "The objects of the monolith (the Mathlib development of the repository) that the lane "
            "uses are ported to core Lean, each in its own module, and every port proves the "
            "statements of the monolith that it covers. The monolith's `digit3 x p` is the lane's "
            "`d p x`, its `lteCoeff s` is the cascade unit `e s` of `spine.lean` (`R8C.lteCoeff_eq`)."
        ),
        "modules": [
            ("r7a_generator.lean", "the generator law and the shadow logarithm",
             ["cleanList", "pow4_generator_surj", "pow4_generator_inj", "shadowLog",
              "shadowLog_residue", "shadowLog_eq_phi", "shadow_class_iff", "shadow_count_exact",
              "survivors_are_lived_in"]),
            ("r9c_separation.lean", "the separation attack and the perfect binary tree",
             ["cleanQuot", "EternallyShadowed", "eternally_shadowed_iff_clean_quotient",
              "gate_iff_clean_word_equation", "clean_window_bottom_half",
              "dirty_digit_top_escape", "eternally_shadowed_iff_bottom_half",
              "shadow_two_children", "shadow_perfect_binary_tree", "survivor_table7_receipt"]),
            ("r9b_automaton.lean", "the quiet automaton",
             ["Quiet", "passState", "pass_state_step", "pass_accept_iff_quiet_quotient",
              "alt_eq_pass", "interface_identity", "mirror_quiet_iff_no_adjacent",
              "dihedral_monoid", "tiling_iff", "no_three_consecutive_quiet",
              "quiet_tower_bottom_third"]),
            ("rA11a_ustar.lean", "the u* spine: the digit stream, the u*-multiple read, the socket's inverse machinery",
             ["uStarDigit", "e_step_mod", "uStarMod", "uStarMulDigit", "ustar", "ustarInv",
              "Mset", "MsetList", "InStrata", "shadow_core_in_strata"]),
            ("rA13a_stream.lean", "the spine window and the u*-stream",
             ["uStarStream", "spine_window_read_all", "spine_break_law", "spine_break_trap",
              "shadow_iff_ustar_stream_clean", "window_clean_iff_core_in_mset",
              "refuted_window_extension", "multiple_ifs", "decimation_recursion"]),
            ("rA10a_climb.lean", "the climb",
             ["carry4", "HappyCell", "digit_mul_four_carry", "carry4_succ",
              "happy_iff_shared_digit", "no_happy_above_iff_gap_law", "Climb", "gate_of_climb",
              "climb_of_lowest_two", "EvenLoud", "ClimbOfEven"]),
            ("rA12a_happy.lean", "the Happy cells of 4 ^ K: universal families and the obstruction language",
             ["climb_of_shared_two", "climb_of_adjacent_twos", "climb_of_residue",
              "first_two_happy_iff_zero_below", "no_happy_iff", "obstruction_rejects_60",
              "climb_of_obstruction", "first_happy_200"]),
            ("rA14a_tailiso.lean", "the canonical tail-state isomorphism and the direct-residue module of the monolith",
             ["Navigation", "canonical_tail_state_isomorphism", "canonical_tail_happy_iff",
              "navigation_tail_iff", "navigation_iff_shared_digit", "loud_of_navigation",
              "navigation_of_climb", "row_two_single_iff", "no_common_two_forbids_mod9_five_six",
              "pow4_exponent_trit_lift_digit"]),
            ("rA14b_climbfamily.lean", "the receipt module and the climb family of the monolith (parts 0 to 5)",
             ["comparator_iff_even_digit_two", "climb_route", "climb_even_route",
              "THE_REMAINING_CONTENT", "remaining_content_iff_gate", "eternally_shadowed_iff_shadow",
              "CantorianPower", "eternally_shadowed_iff_cantorian", "wave3_deep_member",
              "wave3_deep_unbounded", "prefaced_window_law", "every_row_is_read",
              "no22_of_cascade", "the_completed_read_receipt"]),
            ("rA14b_climbfamily.lean", "the tower laws: the never-firing tower and its extermination (parts 6 to 8)",
             ["NeverFiringTower", "omegaCutWord_one", "omega_cut_word_cube_lift_exact",
              "hwin_of_never_firing", "hdust_of_never_firing", "omega_window_dodge_escalates",
              "omega_dust_shape_middle_third", "never_firing_diagonal_all_ones", "e_stable",
              "never_firing_level5_pin", "never_firing_fire_front", "tower_dust_empty",
              "the_tower_dust_is_empty_receipt"]),
            ("r8c_omegatail.lean", "the cut word and the clauses of the omega tail",
             ["lteCoeff_eq", "omegaCutWord", "omega_cut_factor", "cut_word_decomp",
              "tail_window", "OmegaTail", "base_500"]),
        ],
    },
    {
        "title": "The crown and the final ledger",
        "text": (
            "`r9a_crown` gathers the open proposition in every equivalent form the lane has proved "
            "(`R9A.equivalent_forms`), the sufficient conditions displayed as hypotheses "
            "(`R9A.sufficient_conditions`), the portrait of a shadow (`R9A.shadow_portrait`: every "
            "necessary condition in one conjunction) and the loud majority "
            "(`R9A.loud_majority`). `rA14c_crown2` is its companion for the modules that sort after "
            "it: the corrected status of the 2-adic laws, the full portrait "
            "(`R14C.shadow_portrait_full`) and the final ledger (`R14C.ledger_equivalent`, "
            "`R14C.ledger_stronger`, `R14C.ledger_refuted`), whose comment block lists every "
            "hypothesis with its exact Lean statement and its status."
        ),
        "modules": [
            ("r9a_crown.lean", "the crown: the equivalent forms, the sufficient conditions, the portrait, the loud majority",
             ["equivalent_forms", "sufficient_conditions", "shadow_portrait",
              "least_counterexample_portrait", "loud_majority"]),
            ("rA14c_crown2.lean", "the companion of the crown: the corrected ledger",
             ["twoadic_status_corrected", "shadow_portrait_full", "ledger_equivalent",
              "ledger_stronger", "ledger_refuted", "climb_of_even_iff_gate_imp_climb",
              "climb_of_even_or_gate"]),
        ],
    },
    {
        "title": "Rounds 15 to 20: the monolith ports, the exact lattice, the two halves of the gate",
        "text": (
            "The last rounds port the remaining monolith modules into core Lean (the six "
            "exclusions, the parity staircase, the socket, the negative lane, the dust, the ghost "
            "ray, the Mahler slots), correct the row-survivor lists of the monolith (the dead "
            "class 118 and its lifts), raise the kernel base from 3 ^ 7 to 3 ^ 13, and split the "
            "gate into its row half (`R17B.RowExact 5`, the hard family) and its tower half "
            "(`R19B.TowerHalf`): `R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf`. The arithmetic of "
            "quiet numbers (`R19A`) and the census of the survivor tree by families (`R20B`) are "
            "proved without hypothesis. The audits `R17C` and `R19C` classify every hypothesis by "
            "its relation to the gate; the crown `R20A` gathers the final ledger."
        ),
        "modules": [
            ("rA15d_adjacent.lean", "the adjacent shadows: no exponent K with quiet powers at K and K + 1 is excluded by the gate alone",
             ["NoAdjacentShadows", "no_adjacent_of_gate", "no_adjacent_iff_adjacent_ones",
              "count_pairs_level", "pair_portrait", "no_adjacent_below_three_pow_twelve"]),
            ("rA16a_sixexclusions.lean", "the six exclusions of the monolith: the lane `SixExclusionLane` is proved",
             ["six_exclusion_lane", "gate_iff_stair_ustar", "ghost_lock_thin",
              "full_erdos_of_six_exclusions", "ResidualGhostCompression", "GhostRay"]),
            ("rA16b_parity.lean", "the parity staircase: the two pinned classes modulo 243 are the rider cores",
             ["collapse_level5_slice", "no_third_class", "StaircaseLaw", "NoNaturalPin"]),
            ("rA16c_socket.lean", "the socket of the monolith: `2 ^ L` survivor classes at every level",
             ["surv_census", "strata_ride_iff_shadow", "ustar_socket_iff_gate",
              "gate_of_socket_of_bridge", "UstarSocket", "UstarIrrational"]),
            ("rA17a_neglane.lean", "the negative lane of the monolith (sixteen of seventeen bodies proved)",
             ["negExp_mirror_mod", "all_integer_lane_classification", "NegativeLaneEmpty"]),
            ("rA17b_rowlattice.lean", "the exact row lattice of the hard family and the corrected monolith lists",
             ["dead118", "dead_extra", "mem_rowSurv", "length_rowSurv", "fire243", "monoSurv729_iff",
              "mono_118_facts", "RowExact", "rowExact_of_gate", "exact_row_tower"]),
            ("rA17c_audit2.lean", "the second vacuity audit: `PositionThird` and `SurvivorCount` are theorems",
             ["position_third", "survivor_count", "staircase_law_gives_head_hypotheses",
              "erdos_of_staircase_and_rgc", "gate_of_rgc_and_no_natural_pin"]),
            ("rA17d_dust.lean", "the dust of the monolith: immortal at every finite level; the one-lane dichotomy",
             ["dust_immortal", "floor_identity", "one_lane", "gate_of_one_lane",
              "tower_classes_count", "tower_two_children"]),
            ("rA18b_kernel12.lean", "the kernel base `3 ^ 12` and `3 ^ 13`: the quiet powers below them are 0, 1, 4",
             ["quiet_below_three_pow_twelve", "gate_below_three_pow_thirteen",
              "kill_bound5_below_three_pow_thirteen", "maximiser_thirteen_unique",
              "no_adjacent_below_three_pow_thirteen"]),
            ("rA18c_ghostray.lean", "the ghost ray is one linear congruence; at most one natural core per head rides it",
             ["ghost_iff_linear", "ghost_iff_congr", "ghost_rigid", "ghost_unique_mod_nine",
              "ghost_iff_dust_and_dodge", "gate_of_no_natural_ghost", "every_exponent_fires"]),
            ("rA18d_mahler.lean", "the two named slots `MahlerSharp` and `ScaledCompression`; the pair-read fire laws",
             ["MahlerSharp", "ScaledCompression", "gate_of_mahler_and_compression", "lock_rigid",
              "mahler_crown", "pair_read_formula", "pair_read_fire_general"]),
            ("rA19a_quietarith.lean", "the arithmetic of quiet numbers: sums, doubles, squares, products",
             ["quiet_two_mul", "quiet_add_iff", "quiet_square_iff", "quiet_square_root",
              "no_two_consecutive_quiet_powers", "two_pairs_kill", "quiet_four_mul_iff"]),
            ("rA19b_towerhalf.lean", "the tower half of the gate in its exact form",
             ["TowerHalf", "gate_iff_row_and_tower_half", "TowerPrimitiveExact",
              "tower_primitive_exact_iff", "depth_law", "refuted_dust_gives_quiet_sheet"]),
            ("rA19c_audit3.lean", "the third vacuity audit: the implication graph and the sufficient pairs",
             ["hypothesis_graph", "sufficient_pairs", "scaled_compression_iff_residual_ghost",
              "relative_lock_iff_ghost_ray", "ustar_irrational_implies_mahler_sharp"]),
            ("rA20a_crown3.lean", "the final crown: the ledgers of round 20 and the remaining proposition",
             ["ledger_equivalent_3", "ledger_stronger_3", "ledger_refuted_3",
              "ledger_open_consequences_3", "shadow_portrait_3", "kernel_base_thirteen",
              "ledger_audit3", "the_remaining_proposition"]),
            ("rA20b_census.lean", "the survivor tree by families: the hard half and the multiples of 3",
             ["survivor_split", "half_census", "hard_census_all", "sheet_one_iff",
              "gate_two_families", "quiet_below_count_two_pow"]),
            ("rA20c_towerdata.lean", "exact data of the tower family and the dust tree with kernel receipts",
             ["dust_deepest_one", "fire_deepest_one", "fire_max_sheet_one",
              "tower_half_below_three_pow_twelve", "kill_bound_family_maximisers"]),
        ],
    },
    {
        "title": "The modular tools",
        "text": (
            "The kernel never forms a power with an exponent at or above the default "
            "`exponentiation.threshold` (256); the digits of 4 ^ K at large K are read through "
            "binary modular exponentiation. `R7B.modPow_eq`, `R7B.digitMod_eq` and "
            "`R4C2.quietMod_iff` are the entry points; the modular mirror `survM` of the survivor "
            "tree (`R4C2.survM_eq`, `R8C.survMod12`) and the merge sort `msort` let the kernel "
            "evaluate the ascending tables of the levels 12, 13 and 14 without forming a power. "
            "The scripts `gen_residue_kills.py`, `r4a_gen.py` and `r11b_gen.py` generate the table "
            "literals of `residue_kills.lean`, `r4a_kill.lean` and `rA11b_tables.lean`."
        ),
        "modules": [
            ("r7b_modpow.lean", "kernel-checked modular exponentiation and the digits of 4 ^ K at arbitrary exponents",
             ["modPow", "modPow_eq", "digitMod", "digitMod_eq", "quietMod", "quietMod_iff",
              "surv8_mod"]),
            ("r4c2_modpow.lean", "the modular mirror of the survivor tree and the level-7 table",
             ["modPow", "modPow_eq", "digitMod_eq", "quietMod_iff", "survM", "survM_eq",
              "range_filter_mod"]),
            ("r8c_omegatail.lean", "the modular receipts on the survivor classes of level 13",
             ["cut_residue_modPow", "e_mod_modPow", "liftsMod_eq", "survMod_eq", "survMod12",
              "tail_receipt_kernel"]),
            ("rA11b_tables.lean", "a merge sort the kernel can evaluate; the lift step by the odometer law",
             ["msort", "mem_msort", "asc_filter", "liftResO_eq", "table_eq_twelve",
              "table_eq_thirteen", "table_eq_fourteen"]),
        ],
    },
    {
        "title": "The audit",
        "text": (
            "For every hypothesis H that implies the gate, the audit determines whether H is "
            "equivalent to the gate, stronger than it, or false, from the theorems and the kernel "
            "receipts of the lane, and it collects the receipts that no live hypothesis is refuted "
            "on the range where the kernel can test it. Its exact-arithmetic script is "
            "`../scripts/r12b_audit.py`."
        ),
        "modules": [
            ("rA12b_audit.lean", "the audit of the unproved hypotheses and the consistency receipts",
             ["cut_selector_iff_gate", "state_selector_iff_gate", "selector_iff_gate",
              "faces_iff_gate", "lanes_iff_gate", "NoThinCore", "gate_of_window_id",
              "kill_bound_status", "climb_from_five_refuted", "twoadic_counterexample",
              "twoadic_law_refuted", "twoadic_status", "kill_bound5_consistent",
              "climb_consistent"]),
        ],
    },
]


def check_themes(modules: list[Module], problems: list[str]) -> None:
    by_name = {m.name: m for m in modules}
    for theme in THEMES:
        for filename, _role, entries in theme["modules"]:
            m = by_name.get(Path(filename).stem)
            if m is None:
                problems.append(f"theme '{theme['title']}': unknown module {filename}")
                continue
            for e in entries:
                if m.resolve(e) is None:
                    problems.append(f"theme '{theme['title']}': {filename} has no declaration `{e}`")


# ----------------------------------------------------------------------------------------------
# Rendering
# ----------------------------------------------------------------------------------------------

def md(text: str) -> str:
    return text.replace("|", "\\|").strip()


def kind_label(d: Decl) -> str:
    label = d.kind
    if d.is_prop:
        label += ", Prop"
    return label


def namespace_label(m: Module) -> str:
    parts = []
    for ns, count in m.namespaces().items():
        parts.append(f"`{ns}` ({count})" if ns else f"(root) ({count})")
    return ", ".join(parts)


def definitions_label(m: Module) -> str:
    kinds: dict[str, int] = {}
    for d in m.definitions:
        kinds[d.kind] = kinds.get(d.kind, 0) + 1
    label = f"{len(m.definitions)}"
    extra = ", ".join(f"{v} {k}" for k, v in sorted(kinds.items()) if k != "def")
    if extra:
        label += f" ({extra})"
    return label


def render(modules: list[Module], problems: list[str]) -> str:
    out: list[str] = []
    w = out.append

    thm = sum(len(m.theorems) for m in modules)
    defs = sum(len(m.definitions) for m in modules)
    props = sum(len(m.propositions) for m in modules)
    lines = sum(m.lines for m in modules)
    audited = sum(len(m.audited) for m in modules)
    undocumented = sum(1 for m in modules for d in m.decls if not d.doc)

    w("# LANE-INDEX — the modules of the core-only Lean lane")
    w("")
    w("Generated by `python3 OPERATION-114-SESSION-3/scripts/lane_index.py` from the sources of "
      "`OPERATION-114-SESSION-3/lean/`; regenerate it after every change of a lane module "
      "(`--check` compares the committed file with a fresh generation). Toolchain of the lane: "
      "`leanprover/lean4:v4.33.0-rc2`, Lean 4 core only. Digit convention: `d p x = x / 3 ^ p % 3`, "
      "`quiet x := ∀ p, d p x ≠ 2`. The modules are listed in the compile order of the lane "
      "(the sorted file names). A cold start is `ROUNDS-SUMMARY.md`; the mathematics is in "
      "`SELECTOR-ROUNDS.md`.")
    w("")
    w(f"**Totals.** {len(modules)} modules, {thm} theorems, {defs} definitions "
      f"({props} of them propositions `def … : Prop`), {lines} lines, {audited} audited "
      f"declarations (`#print axioms` lines); {undocumented} declarations without a doc comment "
      "(shown with their first source line).")
    w("")
    w("Contents: 1. Thematic guide · 2. Overview of the modules · 3. One table per module · "
      "4. Alphabetical index of the theorems · 5. The named propositions · 6. The scripts.")
    w("")

    # 1. the thematic guide
    w("## 1. Thematic guide")
    w("")
    w("Each theme lists its modules and, for each module, the declarations to read first; the last "
      "column is the first line of the declaration's doc comment. A module can sit in several "
      "themes, with a different role in each.")
    w("")
    for n, theme in enumerate(THEMES, 1):
        w(f"### 1.{n} {theme['title']}")
        w("")
        w(theme["text"])
        w("")
        w("| module | role in the theme | entry point | what it says |")
        w("|---|---|---|---|")
        by_name = {m.name: m for m in modules}
        for filename, role, entries in theme["modules"]:
            m = by_name.get(Path(filename).stem)
            if m is None:
                w(f"| `{filename}` | {md(role)} | — | (module not in this lane) |")
                continue
            for e in entries:
                d = m.resolve(e)
                if d is None:
                    w(f"| `{filename}` | {md(role)} | `{e}` | (not found) |")
                    continue
                w(f"| `{filename}` | {md(role)} | `{e}` | {md(d.gloss)} |")
        w("")

    # 2. the overview
    w("## 2. Overview of the modules")
    w("")
    w("Compile order of the lane: a module may import only the modules above it. \"audited\" is the "
      "number of `#print axioms` lines of the file; the lane accepts only `does not depend on any "
      "axioms`, `[propext]`, `[propext, Quot.sound]` and `[propext, Classical.choice, Quot.sound]`.")
    w("")
    w("| # | module | namespace (declarations) | lines | theorems | definitions | audited | imports | options |")
    w("|---|---|---|---|---|---|---|---|---|")
    for n, m in enumerate(modules, 1):
        opts = "; ".join(o.replace("set_option ", "") for o in m.options) or "—"
        w(f"| {n} | `{m.filename}` | {namespace_label(m)} | {m.lines} | {len(m.theorems)} | "
          f"{definitions_label(m)} | {len(m.audited)} | {len(m.imports)} | {md(opts)} |")
    w("")
    w("The imports of every module, in compile order:")
    w("")
    for m in modules:
        w(f"* `{m.filename}` imports " + (", ".join(f"`{i}`" for i in m.imports) or "nothing") + ".")
    w("")

    # 3. one table per module
    w("## 3. One table per module")
    w("")
    w("The main theorems of a module are its audited declarations, the targets of its "
      "`#print axioms` lines, in the order of the file; a file without such lines lists all its "
      "theorems. \"def, Prop\" marks a named proposition (`def NAME … : Prop := …`), the "
      "hypotheses of the lane; they are indexed in section 5. A declaration without a doc comment "
      "shows its first source line.")
    w("")
    for n, m in enumerate(modules, 1):
        w(f"### 3.{n} `{m.filename}`")
        w("")
        w(f"Namespace: {namespace_label(m)} · {m.lines} lines · {len(m.theorems)} theorems · "
          f"{definitions_label(m)} definitions · {len(m.audited)} audited declarations · imports: "
          + (", ".join(f"`{i}`" for i in m.imports) or "nothing") + ".")
        if m.options:
            w("")
            w("Options: " + ", ".join(f"`{o}`" for o in m.options) + ".")
        w("")
        w("| declaration | kind | line | first line of its doc comment |")
        w("|---|---|---|---|")
        for target, d in m.main_decls():
            if d is None:
                w(f"| `{target}` | — | — | (not resolved) |")
                continue
            w(f"| `{d.name}` | {kind_label(d)} | {d.line} | {md(d.gloss)} |")
        w("")

    # 4. the alphabetical index of the theorems
    w("## 4. Alphabetical index of the theorems")
    w("")
    w(f"Every theorem name of the lane ({thm} theorems) with the module that declares it; a name "
      "declared in several modules (the standalone files of the base lane repeat the vocabulary) "
      "lists all of them. The namespace of a module is given in section 2.")
    w("")
    index: dict[str, list[str]] = {}
    for m in modules:
        for d in m.theorems:
            index.setdefault(d.name, []).append(m.name)
    names = sorted(index, key=lambda s: (s.lower(), s))
    groups: dict[str, list[str]] = {}
    for name in names:
        groups.setdefault(name[0].lower(), []).append(name)
    PAIRS = 3
    for letter in sorted(groups):
        w(f"### {letter}")
        w("")
        w("| theorem | module " * PAIRS + "|")
        w("|---|---" * PAIRS + "|")
        group = groups[letter]
        for i in range(0, len(group), PAIRS):
            cells = []
            for name in group[i:i + PAIRS]:
                cells.append(f" `{name}` | {', '.join(index[name])} ")
            cells += ["  "] * (2 * (PAIRS - len(cells)))
            w("|" + "|".join(cells) + "|")
        w("")

    # 5. the named propositions
    w("## 5. The named propositions")
    w("")
    w("Every `def NAME … : Prop := …` of the lane: the vocabulary, the hypotheses that imply the "
      "gate and their refuted forms. The status of each hypothesis that implies the gate is in the "
      "final ledger of `rA14c_crown2.lean` (`R14C.ledger_equivalent`, `R14C.ledger_stronger`, "
      "`R14C.ledger_refuted`) and in the audit table of `rA12b_audit.lean`.")
    w("")
    w("| proposition | module | line | first line of its doc comment |")
    w("|---|---|---|---|")
    for d in sorted((d for m in modules for d in m.propositions),
                    key=lambda d: (d.name.lower(), d.module)):
        w(f"| `{d.qualified}` | `{d.module}.lean` | {d.line} | {md(d.gloss)} |")
    w("")

    # 6. the scripts
    w("## 6. The scripts")
    w("")
    w("The exact-arithmetic cross-checks and research scripts of `OPERATION-114-SESSION-3/scripts/`; "
      "the column \"names\" lists the lane modules the script refers to.")
    w("")
    w("| script | lines | names | first line of its docstring |")
    w("|---|---|---|---|")
    module_stems = {m.name for m in modules}
    for p in sorted(SCRIPTS_DIR.glob("*.py")):
        src = p.read_text(encoding="utf-8")
        try:
            doc = (ast.get_docstring(ast.parse(src)) or "").strip()
        except SyntaxError:
            doc = ""
        first = doc.splitlines()[0] if doc else "(no docstring)"
        if p.name == Path(__file__).name:
            named_text = "all (it parses every module)"
        else:
            named_text = ", ".join(sorted({s for s in re.findall(r"\b([A-Za-z0-9_]+)\.lean\b", src)
                                           if s in module_stems})) or "—"
        w(f"| `{p.name}` | {src.count(chr(10))} | {named_text} | {md(first)} |")
    w("")

    if problems:
        w("## Unresolved names")
        w("")
        for p in problems:
            w(f"* {p}")
        w("")
    return "\n".join(out)


def scan_banned(text: str) -> list[str]:
    found = []
    for w in BANNED_WORDS:
        if re.search(rf"\b{w}\w*\b", text, flags=re.I):
            found.append(w)
    return found


# ----------------------------------------------------------------------------------------------
# Command line
# ----------------------------------------------------------------------------------------------

def compute_totals(modules: list[Module]) -> dict[str, int]:
    return {
        "modules": len(modules),
        "theorems": sum(len(m.theorems) for m in modules),
        "definitions": sum(len(m.definitions) for m in modules),
        "propositions": sum(len(m.propositions) for m in modules),
        "lines": sum(m.lines for m in modules),
        "audited": sum(len(m.audited) for m in modules),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--lane-dir", type=Path, default=LANE_DIR)
    ap.add_argument("--out", type=Path, default=OUT_FILE)
    ap.add_argument("--check", action="store_true",
                    help="compare the committed index with a fresh generation, exit 1 if stale")
    ap.add_argument("--dump", action="store_true", help="print the parsed declarations")
    args = ap.parse_args(argv)

    modules, problems = parse_lane(args.lane_dir)
    check_themes(modules, problems)
    if args.dump:
        for m in modules:
            print(f"## {m.name}.lean  lines={m.lines} thm={len(m.theorems)} def={len(m.definitions)} "
                  f"ns={m.namespaces()} imports={m.imports} options={m.options}")
            for d in m.decls:
                flag = " [Prop]" if d.is_prop else ""
                print(f"  {d.line:5d} {d.kind:9s} {d.qualified}{flag}  :: {d.doc}")
            print("  audited:", ", ".join(t for t, _ in m.audited))
        for p in problems:
            print("PROBLEM:", p, file=sys.stderr)
        return 1 if problems else 0
    text = render(modules, problems)
    banned = scan_banned(text)
    for word in banned:
        problems.append(f"the generated text contains the banned word '{word}'")
    for p in problems:
        print("PROBLEM:", p, file=sys.stderr)
    if args.check:
        current = args.out.read_text(encoding="utf-8") if args.out.exists() else ""
        if problems:
            return 1
        if current != text:
            print(f"{args.out} is stale: run python3 {Path(__file__).name}", file=sys.stderr)
            return 1
        print(f"{args.out} is up to date")
        return 0
    if problems:
        print("nothing written: fix the problems above", file=sys.stderr)
        return 1
    args.out.write_text(text, encoding="utf-8")
    totals = compute_totals(modules)
    print(f"wrote {args.out}: {totals['modules']} modules, {totals['theorems']} theorems, "
          f"{totals['definitions']} definitions, {totals['lines']} lines, "
          f"{totals['audited']} audited declarations")
    return 0


if __name__ == "__main__":
    sys.exit(main())
