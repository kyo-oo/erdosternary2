# V07 — Receipts, Batch 1 (Wave V receipt checker, Operation 128)

**Scope:** 5 forge files, statements-only skeletons (Wave F forge, `STATEMENTS ONLY`
output contract). **Checker:** `swarm/forge/v07_receipt_check.py` (Python; Lean
comment/string stripper — nested `/- -/` block comments, `--` line comments —
then regex decl counting at line starts, stack-based bracket/quote balance,
per-declaration sorry-placement split at `:= by`), machine output
`swarm/forge/v07_receipt_check.json`. **Not a lake build** — no local Lean
toolchain exists (campaign law); this is the structural receipt only.

## The table

| # | File | Lines | Theorems | Defs | Sorries (proof / statement / def-body) | Structural status |
|---|------|-------|----------|------|----------------------------------------|-------------------|
| 1 | `GSTUSTARSpine.lean` | 262 | 13 | 6 | 13 / 0 / 0 | **PASS** |
| 2 | `GSTClassKernelDispatch.lean` | 252 | 11 | 6 | 11 / 0 / 0 | **PASS** |
| 3 | `GSTSixExclusions.lean` | 241 | 17 | 6 | 17 / 0 / 0 | **PASS** |
| 4 | `GSTParityStaircase.lean` | 325 | 19 | 9 | 19 / 0 / 0 | **PASS** |
| 5 | `GSTDropLaw.lean` | 250 | 10 | 5 | 10 / 0 / 0 | **PASS** |
| — | **TOTAL (5 files)** | **1330** | **70** | **32** | **70 / 0 / 0** | **5/5 PASS** |

## Structural detail (per file)

All five: exists; `namespace X … end X` balanced (single namespace each:
`GSTUSTARSpine`, `GSTClassKernelDispatch`, `GSTMahlerSix`, `GSTParityStaircase`,
`GSTDropLaw`); round brackets balanced with correct interleaving
(71, 59, 173, 197, 86 pairs resp.); curly braces balanced where present
(Spine 5, DropLaw 2, others 0); square brackets 0 outside comments; string
quotes 0 (no string literals — nothing to unbalance); every theorem proof body
is a **bare `sorry` placeholder** (13/13, 11/11, 17/17, 19/19, 10/10) — the
`STATEMENTS ONLY` contract holds verbatim; no `sorry` in any statement, no
`sorry` in any def body; no nested (non-line-start) `theorem`/`def` keywords.
`GSTUSTARSpine.lean:74` pattern-match def `deg` (arms `| 0 | 1 | _`) handled —
no `:=` by design, not a parse defect. Raw word-grep "sorry" in
`GSTUSTARSpine.lean` = 15, the 2 extras being prose inside the module
docstring ("Every proof body is a `sorry` placeholder … no statement contains
`sorry`") — comments, not code.

## Claimed-count cross-checks (from the files' own docstrings)

- `GSTSixExclusions.lean` header: "the six theorems are hypothesis-driven
  contrapositive engines" → the six exclusion theorems
  `fires_m1_head5 / fires_m7_head8 / fires_mm5_head2 / fires_m5_head7 /
  fires_mm1_head4 / fires_mm7_head1` — **exactly 6 found** (plus 6 first-two
  minimality companions, 3 rider-window laws, 2 assemblies = 17 total) ✓
- `GSTUSTARSpine.lean` header: "Every proof body is a `sorry` placeholder …
  no statement contains `sorry`" → **verified 13/13 + 0** ✓
- All five headers: "STATEMENTS ONLY (Operation 128 output contract)" →
  every theorem's proof is a bare `sorry`; zero non-sorry proofs ✓
- No explicit numeric theorem-count claims exist for the other four files
  (headers and campaign docs checked: LANDING-PLAN, MINOR-REMAINDER,
  FINAL-VERDICT, THE-BREAKTHROUGH, V12-BRANCH-PREP make claims about content,
  not counts); the counts above are the receipts.

## Caveats (not structural defects)

- `GSTSixExclusions.lean` header (line 51) notes `GSTHypothesisKill.lean`
  exists on `origin/main` only — import resolution is a build-time matter
  (Wave V12 branch prep), not a structural one.
- These receipts certify structure only: parse shape, sorry placement, and
  counts. Mathematical content of the 70 statements remains unproven by
  design (70 sorries, sorry-only-in-proofs, sorry count may only decrease per
  campaign law).

**Written by:** `v07_receipt_check.py` run of 2025-12-21 · V07, Wave V,
Operation 128.
