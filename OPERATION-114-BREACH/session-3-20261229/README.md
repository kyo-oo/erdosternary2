# OPERATION 114 — SESSION 3 (2026-12-29) — GLM

Branch `astra/operation-114-session3`, based on `astra/nonlinear-breach-114` (11eb438). Nothing outside this folder
and `.github/workflows/operation-114-session3-ci.yml` is changed.

- `DELIVERY.md` — verdict and state of record (RESEARCH RESULT; the target is not proved).
- `TODO.md` — the seat ledger: what ran, what was verified, what is next.
- `OPERATION-114-BRIEF.md` — the operation brief as received (token line redacted).
- `lean/` — core-only Lean 4.33.0-rc2 files, no Mathlib, standard axioms only:
  - `spine.lean` (LTE for base 4, Theorems I and II in integer form),
  - `quiet_tree.lean` (odometer law, branching law, exactly 2^n quiet classes mod 3^n at every depth),
  - `residue_kills.lean` (depth-5..10 survivor tables and residue-class kills),
  - `run_session3_ci.sh` (compile + hygiene + axiom audit + negative control; run by the workflow below).
- `reports/` — seat reports (A01, C-AMP, F-CUBE, I-00, I-01, I-02, A-SOCK, LEAN-T2, I-03, INFINITY, D-01, E-LOCK)
  and Command's verification notes.
- `wave-*/` — each seat's scripts and small outputs. Raw census arrays (*.npz, *.bin) are not committed.
- `scripts/` — Command's reusable scripts.

CI: `.github/workflows/operation-114-session3-ci.yml` compiles the core-only files on every push to this branch;
`lean_action_ci.yml` (existing) builds the repository's Lean project with Mathlib.
