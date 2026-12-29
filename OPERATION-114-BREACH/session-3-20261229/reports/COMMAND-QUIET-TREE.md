# COMMAND REPORT — THE QUIET TREE AT EVERY DEPTH (Lean, kernel-verified)

Seat: Command (GLM), Operation 114, continuation of 2026-12-29. Status: **PROVED and kernel-verified**
(Lean 4.33.0-rc2, core only, importing the previously verified `spine.lean`).

File: `operation-114/lean-tree/quiet_tree.lean` (396 lines, 23 theorems). Compile: `LEAN_PATH=. lean quiet_tree.lean`
→ exit 0, 0 errors, 0 warnings. No `sorry`, `admit`, new axiom or `native_decide`. Every reported theorem depends only
on `propext, Classical.choice, Quot.sound`. Receipt: `operation-114/lean-tree/quiet_tree.log`.

## What is proved (for every natural number n)

Convention: `d p x = x / 3^p % 3`; `quietN n r` := the low n ternary digits of `4^r` contain no 2.
`lift n r t := r + t * 3^n`.

1. `digits_lift` — adding `t * 3^n` to an exponent leaves digits 0..n of its power of 4 unchanged.
2. `odometer` — `d (n+1) (4 ^ (r + t * 3^n)) = (d (n+1) (4^r) + t) % 3`: the next column advances by exactly t.
3. `lifts_length` (branching law) — of the three lifts of any class, exactly two keep column n + 1 free of 2.
4. `quiet_lift_iff` — a lift is quiet below column n + 2 iff its class is quiet below n + 1 and the new column is free of 2.
5. `lift_inj` — a lift determines its class and its digit.
6. `surv_mem`, `surv_length`, `surv_nodup` — the recursively built list `surv (n + 1)` consists exactly of the residue
   classes below 3^n that are quiet below column n + 1, without repetition, and has 2^n entries.
7. **`quiet_classes_count`** — `(List.range (3 ^ n)).filter (fun r => quietB (n + 1) r)).length = 2 ^ n`:
   exactly 2^n of the 3^n residue classes modulo 3^n have no digit 2 in the low n + 1 columns of their power of 4.

Python cross-check of the same statements: holds for n = 0..8. The content of theorems 1–3 had also been
machine-checked by seat I-00 in the previous session (797,160 assertions).

## Why it matters, and what it does not do

- It is a theorem about all exponents and all depths. It replaces the kernel-evaluated tables of `residue_kills.lean`
  (depths 5–10) and the corpus's machine-verified law "|R_P| = 2^(P−1)" (P ≤ 20) by a proof for every depth, and it
  proves the corpus's odometer law and branching law ("Theorem A") in their exact form.
- The branching law is the exponent-side form of the "free-choice" phenomenon: at every column exactly two of the
  three continuations stay quiet, so the digit constraints of quietness never contradict each other. The set of
  3-adic exponents whose power of 4 has no digit 2 at any column is a perfect set (here: the tree has 2^n nodes at
  every depth n and every node continues).
- It does not touch the objective. A counterexample to "every 4^K (K ≥ 5) has a digit 2" would be an integer on
  this tree at every depth simultaneously; the tree itself is infinite and non-empty (it contains the exponents
  0, 1, 4 of the quiet powers 1, 4, 256).

## Method

`4 ^ (3^n) = 1 + 3^(n+1) * e n` with `e n ≡ 1 (mod 3)` (from `spine.lean`). For the two lift laws, expand
`(1 + 3^(n+1) * e n)^t` with the quadratic binomial identity of `spine.lean`: terms of order two or more are
multiples of `3^(2n+2)`, which vanish modulo `3^(n+1)` (lower columns) and, since `2n + 2 ≥ n + 2`, modulo
`3^(n+2)` (column n + 1). The count follows by induction with generic list lemmas written for core Lean
(`Nodup` of a filter, of a flat-map with disjoint images, of an injective map; equal length for duplicate-free lists
with the same members).
