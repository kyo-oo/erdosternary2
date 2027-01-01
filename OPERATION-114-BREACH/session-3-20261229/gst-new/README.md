# gst-new — Boss's laws compiled on the GitHub kernel lane

Every `.lean` file in this folder is compiled on GitHub Actions (Lean 4.33 + Mathlib + the repository's own
modules) by `.github/workflows/operation-114-gst-new.yml`. Standing order: **repository mathematics only** — the GST
framework of `ErdosTernary2.lean`, the root `GST*.lean` files, `modules/`, `ker07-snapshot/`. No external or
classical mathematics, no literature, no named outside theorems.

## Rules of a law file

1. Import only Mathlib modules, the root module `ErdosTernary2`, root modules that the lane already builds
   (the transitive closure of the imports of the files here), and law files in this folder that passed the lane.
2. No `sorry`, `admit`, new `axiom`, `native_decide`. No `set_option` that raises a limit, with one exception:
   a file that revives the monolith's own text may copy the monolith's own file-level options verbatim
   (`set_option maxRecDepth 10000000`, `set_option maxHeartbeats 100000000`, ErdosTernary2.lean L144–145)
   and must say so in its header. End the file with `#print axioms <name>` for every public theorem; only
   `propext`, `Classical.choice`, `Quot.sound` may appear.
3. Mark every theorem in a header comment as RESTATEMENT (of which repository theorem) or NEW.
4. Under Mathlib, `4 ^ 0`, numerals like `9`/`27` against `3 ^ (1+1)` and `1 / 3 ^ p` are not syntactic matches for
   core lemmas: reduce first (`rw [Nat.pow_zero]`, `Nat.zero_add`, `Nat.pow_one`), close numerals with `decide`
   (never on exponents above 256 — split residues with `Nat.pow_mul` / `Nat.pow_mod`), prefer `exact` / `apply`.
5. Never write a tactic after a `rw` that may already have closed the goal (use `try`), and never write
   `x[i]![j]!` — Mathlib lexes `![` as the vector-notation token; write `(x[i]!)[j]!`.
6. Namespaced names need `open` (for example `open GSTGraphV2OmegaWaveLaw (omega_cut_digit)`).
7. Pre-check in the sandbox with core Lean only: a byte-exact harness (definitions copied verbatim, ingredient
   theorems as `axiom` stand-ins with verbatim statements) must report 0 errors before the file is pushed.

## How the lane compiles

Root modules first (dependency-ordered passes), then the law files in import order (dependencies first), with
repeated passes as a fallback. Each per-file log starts with `== law pass N: <file>`. The artifact
`operation-114-gst-new-logs` holds `summary.txt` (PASS / FAIL / UNRESOLVED per file) and the per-file logs.

The target of OPERATION 114 — every `4^K` with `K ≥ 5` has a ternary digit 2 — is **not proved** by anything in
this folder. The campaign reduces to ONE statement of the repository, residual termination
(`GSTResidualOmegaTermination`, ErdosTernary2.lean L7058): `T0TargetLaw.lean`, `D4LevelZeroDescentLaw.lean` and
`R4EvenUniversalLaw.lean` prove that it implies the target (by two independent routes), and `E1ConsequencesLaw.lean`
pays 49 conditional laws of the repository from it. The monolith's former proof of that statement is quarantined
dead text (L7347–L7459); `T2ResidualOmegaRevivalLaw.lean` / `T2bResidualOmegaRevivalLaw.lean` put it on this lane.
A text scan for `theorem <name>` is not evidence: check block comments. The kernel log of this lane is the only yardstick.
