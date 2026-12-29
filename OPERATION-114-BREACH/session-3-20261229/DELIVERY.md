# OPERATION 114 — DELIVERY, SESSIONS OF 2026-12-29 (second edition)

## VERDICT: RESEARCH RESULT (per the brief's delivery contract §7)

The central objective — for every K ≥ 5, the ternary expansion of 4^K contains a digit 2 — is **not proved** and
remains an open problem. This document does not describe closure.

Twelve seats ran in three waves (four at a time, the session's limit), each load-bearing number re-checked by Command,
plus Command's own Lean work. The second session reinstalled the Lean toolchain after a sandbox reset and re-verified
every earlier Lean file.

## 1. Kernel-verified theorems (Lean 4.33.0-rc2, core only; axioms limited to propext, Classical.choice, Quot.sound)

| File | Content | Status |
|---|---|---|
| `spine.lean` | lifting-the-exponent law for base 4; Theorem I (exact spine) for all a, j, s, i; exact edge for every j; Theorem II; trap door | 52 theorems, exit 0, recompiled after the reset |
| `quiet_tree.lean` (new) | for **every** depth n: the odometer law; exactly two of three lifts survive; exactly 2^n residue classes mod 3^n are quiet below column n + 1 | 23 theorems, exit 0 |
| `residue_kills.lean` | depth-5..10 survivor tables and residue-class kills | 34 theorems, exit 0 |
| `separation.lean` (session 3) | separation of admissible scales: `s' ≥ 2s + 1`, nesting of the decompositions, at most `1 + log₂(log₃K + 1)` scales | 13 theorems, exit 0 |
| prior lane | `certificate.lean` (conditional: its hypotheses are the open faces), `theorem1.lean`, `kills.lean`, `mod8_lemma.lean`, `odd2_lemma.lean` | exit 0, standard axioms |

`quiet_tree.lean` supersedes the brute-force tables and the corpus's machine-verified laws
"|R_P| = 2^(P−1)", the odometer law and the branching law, by proofs for all depths. None of these files implies
the objective.

## 2. Results by wave (written proofs, exact machine checks, adversarial review)

| Wave 1 | Result | Review |
|---|---|---|
| A01 | exact zone structure of the nonlinear corrections; free-choice theorem (constraints never contradict) | upheld (I-01); small restatement errors |
| C-AMP | linear socket kills a set of density in [0.5705913, 0.5718913]; OMEGA dead | upheld (I-01) |
| F-CUBE | cube carry recurrence, forced-seed trichotomy, tiling law; quiet-cube census to 3^20 | upheld with corrections (I-02) |
| I-00 | audit of the corpus's constants: all MATCH; two pinned laws FALSE; its own claim against the adjacency law refuted by Command | Command re-check |

| Wave 2 | Result | Review |
|---|---|---|
| A-SOCK | fixed-order sockets have natural densities; coverage 0.59 → 0.78; required order unbounded | upheld (I-03): exhibit corrected to order 81, not 79; one theorem needs the hypothesis 3 ∤ j |
| LEAN-T2 | `spine.lean` | recompiled and numerically cross-checked by Command |
| I-01, I-02 | adversarial reviews of Wave 1 | — |

| Wave 3 | Result | Command check |
|---|---|---|
| I-03 | adversarial review of A-SOCK | — |
| INFINITY | every finite family of constraints derivable from quietness holds on a positive-density set of exponents; the intersection of all of them is the set of quiet powers | low-end part is the `quiet_tree` theorem; independence of the two ends verified on K ≤ 2·10^6 |
| D-01 | the set M_∞ = u*⁻¹E is closed, nowhere dense, of dimension log 2 / log 3, with the brief's self-similarity identity exactly right; D(n) < ∞ for n ≤ 10^7 | records reproduced |
| E-LOCK | the Worldtrace lock is a property of the core alone; it fails for the genuinely quiet powers 4^1 and 4^4 (extra precision constant 4) | recomputed by Command from the corpus definitions |

## 3. Routes closed (falsified alternatives)

1. Attack OMEGA (amplify one counterexample) — dead as a route.
2. Bounded-delay repair of the linear selector — does not exist.
3. Bounded-order socket hierarchy — does not exist.
4. "Cores times shifts" exclusion of powers of 4 — cannot work.
5. Division E's Worldtrace lock — not a consequence of quietness; dead as stated.
6. Attack INFINITY as an intersection of derivable constraints — is the target itself, not a reduction.

## 4. Corrections the corpus must adopt

The brief's pinned "all v" form of Theorem II (false for v ≥ 1); the threshold law (needs a non-quiet core);
F-CUBE's carry bound (holds only for ε = 0); report V61's tree counts; A-SOCK's order-79 exhibit and the missing
hypothesis in its shift theorem; the Fibonacci adjacency law stands (the audit's claim against it was wrong).

## 5. Smallest remaining obstruction

The digit constraints of quietness never contradict each other: the set of 3-adic exponents whose power of 4 has no
digit 2 is a perfect set (kernel-verified tree with 2^n nodes at depth n). Whether an integer exponent lies on it at
every depth is a Mahler-type question about the single 3-adic number u* = log(4)/3. Seat D-01's structural theorems
describe that set completely, but its "3-adic blindness" claim (that no 3-adic identity can settle the question) is a
heuristic, not a proof: closed subsets of Z_3 can perfectly well avoid the integers.

## 6. Evidence (not proof)

4^K contains a digit 2 for every 5 ≤ K ≤ 10^8 (A-SOCK census; samples re-checked by I-03). No n ≤ 10^7 has all
ternary digits of n·u* in {0, 1} (D-01).

## 7. Scope against the 114-seat charter

Twelve seats ran. Not run: Divisions B (16), G (10), H (8); the remaining seats of A, C, D, E, F, I, J. Divisions B
and G rest on the GST, cardinal-worlds and Navigation objects defined in the repository's Mathlib-dependent monolith,
which cannot be compiled in this sandbox; Division H (determinants) was not reached. Mathlib was not installed (disk).
The four source files listed in the brief were not uploaded, so the brief's Theorems III and IV remain unaudited as Lean
source, although Theorems I and II are now independently formalised.
