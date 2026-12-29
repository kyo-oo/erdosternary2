# OPERATION 114 — DELIVERY, SESSIONS OF 2026-12-29 (second edition)

## VERDICT: RESEARCH RESULT (per the brief's delivery contract §7)

The central objective — for every K ≥ 5, the ternary expansion of 4^K contains a digit 2 — is **not proved** and
remains an open problem. This document does not describe closure.

Sessions 1–2 ran twelve seats; session 3 ran a rolling program of 28 further seats, four at a time (ledger in `ROUNDS.md`), each
load-bearing number re-checked by Command or by an adversarial seat, plus Command's own Lean work. The second session reinstalled the Lean toolchain after a sandbox reset and re-verified
every earlier Lean file.

## 0. The problem in the literature (session 3, seat E03; sources opened by Command where marked)

The target is **Erdős's conjecture**: 1, 4 and 256 are the only powers of two whose ternary expansions consist only of 0s
and 1s (so for 4^K, K ≥ 5, exactly the objective). Command opened the abstract of R. I. Saye, "On two conjectures
concerning the ternary digits of powers of two", arXiv:2202.13256 (2022): it attributes the conjecture to Erdős and
verifies it for all 2^n with n ≤ 2·3^45 ≈ 5.9·10^21, i.e. for 4^K with K ≤ 2.95·10^21. Seat E03's report
(`reports/E03.md`) further lists Erdős Problem #406 (open; page blocked to Command), the earlier checks (Gupta 1978,
Vardi 1991), Lagarias 2009 (arXiv:math/0512006) on the absence of a method, and the prior art for this operation's
"low end": the count 2^(P−1) is Gupta 1978 / Narkiewicz 1980 / Lagarias Thm 1.4 and the odometer law is Saye 2022,
Lemma 3.1. Seat E04's deep read (`reports/E04.md`; sources opened by that seat: arXiv:2202.13256, arXiv:math/0512006,
arXiv:2105.06440, arXiv:1308.3133, arXiv:1508.05967) fixes the overlap exactly: the operation's count of quiet
residue classes is a sentence in the proof of Lagarias's Theorem 1.4 and its odometer law is Saye's Lemma 3.1(iii)
restricted to even exponents — both re-proved here in `quiet_tree.lean`, neither new; the closest published theorem
to the target is Dimitrov–Howe, Theorem 1.2 (for x ∉ {0, 2, 8}, 2^x has a digit 2 or at least 26 ones); the
exponential chart (Theorems I–II), the socket theorem, the separation of scales, the T7/T8 classification of seat
F02 and the classifications of seat C01 were not found in that literature; F02's T2/T3 is the explicit M = 4 instance of
a theorem of Abram–Lagarias 2014 (Thm 3.1/3.4), which that paper does not work out. Seat I08 confirmed all five
attributions by opening the sources independently. The same seat proves that the published low-end and high-end counting
bounds combine as a minimum, not a product. Nothing in this delivery is a step toward a proof that the literature
recognises; the finite checks of this operation (to 10^8) are far below the published range.

## 1. Kernel-verified theorems (Lean 4.33.0-rc2, core only; axioms limited to propext, Classical.choice, Quot.sound)

| File | Content | Status |
|---|---|---|
| `spine.lean` | lifting-the-exponent law for base 4; Theorem I (exact spine) for all a, j, s, i; exact edge for every j; Theorem II; trap door | 52 theorems, exit 0, recompiled after the reset |
| `quiet_tree.lean` (re-derivation of a published result: the count is stated in the proof of Lagarias 2009 Thm 1.4, the odometer law is Saye 2022 Lemma 3.1(iii); see §0) | for **every** depth n: the odometer law; exactly two of three lifts survive; exactly 2^n residue classes mod 3^n are quiet below column n + 1 | 23 theorems, exit 0 |
| `residue_kills.lean` | depth-5..10 survivor tables and residue-class kills (in `lean-check/`) | 30 theorems, 9 definitions, exit 0 |
| `separation.lean` (session 3) | separation of admissible scales: `s' ≥ 2s + 1`, nesting of the decompositions, at most `1 + log₂(log₃K + 1)` scales | 13 theorems, exit 0 |
| `f03_digits.lean` (session 3, seat F03) | digit map of multiplication by 4 for quiet inputs (no carry into any column); 4Y quiet iff the word of Y has no factor 11; **a quiet integer Y with 16Y quiet is 0**; the carry recursion for arbitrary inputs | 35 theorems, exit 0 |
| `c03_square.lean` (session 3, seat C03) | **a quiet integer with a quiet square is 0 or a power of 3**; hence 4^(K+K) is loud whenever 4^K is quiet and K ≥ 1 | 18 new theorems (53 with the base), exit 0 |
| `f04_classification.lean` (session 3, seat F04) | for quiet Y: 4Y+1 quiet iff the word of Y starts with 0 and has no factor 11; 4Y+2 never quiet; 4Y+3 quiet iff the word starts with 00 and has no factor 11; for quiet N divisible by 4, N/4 is quiet iff every run of 1s of N has even length | 55 new theorems (90 with the base), exit 0 |
| prior lane | `certificate.lean` (conditional: its hypotheses are the open faces), `theorem1.lean`, `kills.lean`, `mod8_lemma.lean`, `odd2_lemma.lean` | exit 0, standard axioms |

| Session 3, rounds 1–3 | Result | Review |
|---|---|---|
| A05 | longest run of cancelled linear hits inside the two-term zone is exactly s; unbounded across charts | Command |
| F02 | digit map of ×4: no carry for quiet inputs; live language regular with seven minimal forbidden factors; T + T structure | Command re-enumeration matches; F03 Lean port of T1, T2, T7, T8 |
| B01 | separation of admissible scales (s' ≥ 2s + 1), chart transition, largest chart dominates | Theorem S kernel-verified (`separation.lean`); Theorem AR under adversarial review (I05) |
| G01 | cardinal identity v₂(3^(2^j) − 1) = j + 2 and the Navigation recurrence confirmed | — |
| H01 | determinant ledger: DEAD (incompatible credit objects; mod-3⁸ artefact) | adversarial review I05 |
| D02 | champions of the socket: exact structure, D(n) for all n ≤ 10⁸ (max 48); integer-point theorem is not implied by irrationality or transcendence of u* | Command re-check 7/7 values |
| I04 | audit of the corpus's PROVED claims: chain upheld; threshold law and "4Y dominoed" overturned as worded; 11 corrections | — |
| B02 | equivalent reformulations (doubling, (X − 1)/3, balanced ternary, rotation, sumset T + T); no reformulation removes the obstruction | Command re-check A, B, H, J match; adversarial review I06 |
| C01 | a quiet number has a quiet square only if it is 0 or a power of 3; multiplicative amplification dead in every decidable case | Command re-check matches; adversarial review I06 |
| E02 | every polynomial lock witness has eventually constant valuation; Division E closed by a proved obstruction | — |
| I05 | H01 and B01 upheld; three-scale exponents exist (smallest 3^37 + 30) and satisfy the chart-transition theorems; s' = 2s+1 only for (s, s') = (1, 3) | Command re-check of the three-scale example |
| A09 | exact truncation rule and first-carry law of the exponential series; the seven carry transitions compatible with quietness | — |
| F03, F04, C03 | core-Lean ports of the digit map, the classification and the quiet-square theorem | re-compiled by Command; in the session CI |
| E03 | literature: the target is Erdős's conjecture; verified to 2·3^45 by Saye 2022; no method known | Command opened arXiv:2202.13256 |
| E04, I07, B03, G02 | literature overlap fixed (low-end count and odometer law are published; chart, socket, separation and classifications are not); A09 upheld; binomial chart laws proved with a clean negative on pure carry digits; Division G's charter audited (5 items undefined, 5 elementary) and the two-chart compatibility proved | attributions confirmed by I08 (5 of 5) |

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
7. Division E's polynomial lock witnesses (session 3, seat E02) — every witness `3^s·H(u, c(s))` has an eventually constant `v₃ − s` equal to `v₃(H(u, u*))`; a lock for a fixed core is a rationality statement about `u*` and fails on the three quiet cores.
8. Multiplicative amplification of a quiet power (session 3, seat C01) — a quiet number has a quiet square only if it is 0 or a power of 3; `4^(nK)` is loud for every `n ≡ 2 (mod 3)` whenever `4^K` is quiet and `K ≠ 0`.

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

Thirty-four seat reports exist (sessions 1–3), plus Command's five. Division A: A01, A05, A09, A-SOCK. Division B: B01–B03.
Division C: C01–C03. Division D: D-01, D02. Division E: E-LOCK, E02–E04. Division F: F-CUBE, F01–F04. Division G: G01, G02
(G02 audited the whole charter of the division: five items undefined in the repository, five elementary). Division H: H01
(upheld by I05). Division I: I-00 to I-08 (adversarial). Division J: J01, J02. Not run: the remaining numbered seats of each
division; several of them are, per G02 and D02, restatements of the same question in the corpus's vocabulary. Mathlib was not
installed in the sandbox (disk); every Mathlib build ran on GitHub Actions. The four source files listed in the brief were not
uploaded, so the brief's Theorems III and IV remain unaudited as Lean source; Theorems I and II are independently formalised.
The synthesis of the whole operation is seat J01's report (`reports/J01.md`); the audit of these delivery documents is
`reports/J02.md` (41 findings; the serious ones are incorporated here).
