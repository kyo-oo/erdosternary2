# KG-06 CI BUNDLE — the Lean lane of Operation 114 / K-WAVE, CI-runnable

Assembled by seat KG-06 (adversarial auditor) on 100%-recompiled evidence.
NOT pushed — Command pushes. Every file below was recompiled from the
seats' work dirs by KG-06 before inclusion (see KG-06.md §4).

## Contents
- `lean/` — THE CERTIFICATE TIER (must always compile, axiom-clean):
  - `theorem1.lean`      (KF-01: Theorem 1, the R2 rung — namespace KF01)
  - `alternatives.lean`  (KF-01: compile-tested alternative routes)
  - `mod8_lemma.lean`    (KF-02: 3^j+1 = 2^e ⟺ j ∈ {0,1})
  - `odd2_lemma.lean`    (KF-02: 2^(2u+1) ≡ 2 mod 3; mod 9 ∈ {2,5,8}; faces)
  - `verify_combined.lean` (KF-02: both bodies + charter-shape examples)
  - `kills.lean`         (KF-05: the nine numeral kills K = 5..13 + blocks)
  - `certificate.lean`   (KF-04: Certificates A/B + A→B bridge — the master)
- `receipts/` — RECEIPT TIER (must compile; route/audit records — the
  `nd*` theorems of `kf05_routes_test.lean` legitimately carry per-use
  `native_decide` axioms; they are evaluation-route receipts, never
  certificate inputs):
  - `check_audit.lean`     (KF-01's axiom audit appendix)
  - `kf05_routes_test.lean`(KF-05: rfl / native_decide / omega routes)
  - `kg06_audit_kills.lean` (KF-05's kills + KG-06's appended #print axioms)
  - `kg06_rebuild.lean`     (KG-06's independent rebuild of the R2 rung by a
                             different route + kill_13 at the alternate
                             witness p = 14 + refutation controls)
  - `kg06_probe_shape_ok.lean` (KG-06: certificate accepts strictly
                             stronger L1/L0 shapes — invocation range exact)
  - `kg06_defs_equiv.lean`  (KG-06: quiet "≠2" spelling ⟺ "≤1" spelling + tail
                             vanishing — the def is the mathematical quiet)
- `negative/` — NEGATIVE-CONTROL TIER (must FAIL to compile; the failure IS
  the receipt that the kernel/refiner genuinely evaluates):
  - `probe6_negative.lean` (KF-04: decide refutes d 9 (4^12) = 2, d 11 = 2)
  - `probe7_negative.lean`(KF-04: omega refuses "13 ≤ K → 5 ≤ (K-1)/3" — the
                            K = 13 stall)
  - `probe8_negative.lean`(KF-04: decide refutes (4^12/3^10) % 3 = 1)
  - `kg06_probe_shape_fail.lean` (KG-06: certificate REFUSES a weakened
                            L1-EXCL (v ≥ 5): it genuinely invokes h1 at
                            v ∈ {2,3} ⟺ K ∈ {7,10})

## Run
    ./run_ci.sh                # or: LEAN=/path/to/lean ./run_ci.sh
Exit 0 = all three tiers green. Logs land in `logs/`.

## Toolchain
Lean 4.37.1 (elan, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release).
All certificate-tier files are IMPORT-FREE — no Mathlib, no Batteries, no
Std, no lake, no network: `lean <file>` is the whole build. omega requires
Lean ≥ 4.6-ish; the corpus was developed and audited on 4.37.1 exactly.

## Not in this bundle (on-disk status, audited by KG-06 — do NOT ingest)
- KF-03 `descent.lean` — self-describes as "fully machine-checks … NO sorry"
  but FAILS to compile (30 errors: rewrite failures, type mismatch, unknown
  tactic). KF-03's `min.lean` is truncated (syntax error); `min2.lean` is a
  trivial smoke test (compiles). No KF-03 report exists on disk.
- KF-06 `lean/bridgeb.lean` — honest SORRY LEDGER in the header but ALSO a
  real unsolved-goal error (line 167): does not compile. KF-06 probes: 2/14
  compile, most are scratch (incl. `sorry` in probe13). No KF-06 report on
  disk.
- KF-08: no Lean artifacts (python only). No report on disk.
