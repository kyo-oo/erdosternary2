# LEAN-BUNDLE — the Operation 114 / K-WAVE Lean corpus (push-ready)

Assembled by seat **KH-03** (corpus assembly), from artifacts compiled and
adversarially audited under **Lean 4.37.1** (elan, commit
`6be762c4573d467cf3159beda61a8e74cc269a36`, Release) by seats KF-01, KF-02,
KF-04, KF-05 (authors) and KG-06 (recompile/statement/axiom audit — 100% of
the compile and axiom claims independently reproduced). **NOT pushed —
Command pushes.** Byte-integrity: every file below is byte-identical
(sha256, see `CHECKSUMS.sha256`) to the seat artifact it was copied from;
`run_ci.sh` re-verifies this on every run.

TARGET (Erdős ternary on powers of 4): **∀ K ≥ 5, ∃ p: d p (4^K) = 2**,
with `d p x = (x / 3^p) % 3` (p = 0 = units) and `quiet x :=` all ternary
digits of x in {0,1}. The corpus contains the two CONDITIONAL certificates
(the derivation is fully kernel-checked; the two open lemmas are explicit
theorem parameters — see THE TWO SOCKETS below) plus everything proved
unconditionally along the way.

## Contents

```
lean/        CERTIFICATE TIER — must compile exit 0, hygiene-clean, axiom-clean
  theorem1.lean     KF-01: THEOREM 1 (the r=2 rung) — d 1 (4^(3m+2)) = 2, all m
  mod8_lemma.lean   KF-02: LEMMA MOD8 — 3^j + 1 = 2^e ⟺ j ∈ {0,1}
  odd2_lemma.lean   KF-02: LEMMA ODD2 — 2^(2u+1) % 9 ∈ {2,5,8} (+ faces)
  kills.lean        KF-05: the nine numeral kills K = 5..13 + base block
  certificate.lean KF-04: THE MASTER FILE — Certificates A/B + A→B bridge
negative/    NEGATIVE-CONTROL TIER — must FAIL to compile (failure = receipt)
  probe6_negative.lean      KF-04: decide refutes wrong witnesses (cols 9, 11)
  probe7_negative.lean      KF-04: omega refuses the false stall lemma (K=13)
  probe8_negative.lean      KF-04: decide refutes the wrong digit value
  kg06_probe_shape_fail.lean KG-06: certificate refuses a weakened L1-EXCL
run_ci.sh    the CI runner (adapted from KG-06's audited runner)
lean-toolchain     pins the audited toolchain: leanprover/lean4:v4.37.1
                   (elan resolves the NEAREST lean-toolchain file — inside this
                   directory the pin overrides any repo-root pin, so the
                   corpus always builds with the version it was audited on)
CHECKSUMS.sha256   byte-integrity manifest (checked by run_ci.sh, TIER 0)
STATEMENT-MANIFEST.md  every theorem: statement, status, source, dependencies
README.md    this file
logs/        created by run_ci.sh; per-file compile output (kept: the
             negative-control refusals are receipts)
```

## Module map (who proves what, and what depends on what)

Every module is **import-free** (bare Lean 4 core prelude: no Mathlib, no
Batteries, no Std, no lake, no network). No file imports another; each is
independently CI-checkable with `lean <file>`. The certificate is a
deliberate monolith (KF-04 charter): `certificate.lean` re-implements
Theorem 1 and the kills inline and needs nothing from the siblings.
**Do not concatenate the modules into one file**: as independent root-level
namespaces they legitimately re-declare shared names (`d`, `quiet`,
`kill_12`, `kill_13` appear in both `certificate.lean` and `kills.lean` /
the negative probes) — the no-import architecture expects exactly one
module per `lean` invocation, which is what `run_ci.sh` does.

| module | KB-12 module-map rows | role in the reduction | depends on (mathematical content) |
|---|---|---|---|
| `theorem1.lean` (namespace `KF01`) | row 2 (Theorem 1, r=2 rung) | kills the residue class K ≡ 2 (mod 3), unconditionally, for ALL K ≥ 0 (witness column p = 1) | nothing (standalone; core Nat lemmas + omega/decide) |
| `mod8_lemma.lean` | row 3 (Mod8Lemma; the brief's Catalan replacement in THEOREM PP) | 3^j+1 is a power of 2 ⟺ j ∈ {0,1}; with ODD2 this empties the power-of-2 side of the falsifier forests except the 4^v primitives | nothing (standalone) |
| `odd2_lemma.lean` | row 4 (Odd2) | every odd power of 2 dies in its first two ternary digits; the 2·4^a leg is dead on both faces | nothing (standalone); consumes MOD8 conceptually (KC-07 usage) |
| `kills.lean` | rows 7, 8, 9 (LadderSmall, LadderKills, BaseCases) | the finite base of the induction: K ∈ [5,13], each with an explicit kernel-decided digit witness; the two stall kills K = 12, 13 (the descent can never close these from below because 4^4 is quiet) | nothing (standalone; kernel `decide` on numerals < 2^27) |
| `certificate.lean` | rows 1, 2, 5, 6, 7, 8, 9, 18, 19, 20 (all inline) | THE REDUCTION: Certificates A and B + the A→B bridge + base block + strong induction | the two named open lemmas ONLY (see below); everything else proved in-file |

Negative controls (expected failures — the receipts that the kernel
genuinely evaluates): wrong-witness refusals (probe6, probe8), the false
stall lemma refused with the exact counterexample K = 13, m = 4 (probe7),
and the certificate refusing a weakened L1-EXCL with counterexample
v ∈ {2, 3} ⟺ K ∈ {7, 10} (kg06_probe_shape_fail — the receipt that the
hypotheses are invoked at exactly the claimed values).

## Axiom policy (enforced by run_ci.sh)

- Allowed in the certificate tier: **only Lean's standard classical
  foundation** — `propext`, `Classical.choice`, `Quot.sound` — or subsets
  (`[propext]`), or none. **`sorryAx`: forbidden. `Lean.ofReduceBool` /
  native-only content: forbidden** in anything load-bearing. No `sorry`,
  `admit`, `native_decide`, `axiom` declarations, or `import` statements
  in code (hygiene grep after comment-stripping).
- In-file `#print axioms` coverage: `mod8_lemma.lean` (9 theorems),
  `odd2_lemma.lean` (12), `certificate.lean` (3 mains) — 24/24 lines
  standard-three-or-fewer; `trit_receipts` depends on NO axioms.
- `theorem1.lean` and `kills.lean` carry no in-file axiom commands (they
  are kept byte-identical to the seat artifacts); their axiom audits are
  receipted EXTERNALLY and re-runnable: KF-01's `check_audit.lean`
  (9/9 theorem lines standard-three-or-fewer; KF-01 report §4) and KG-06's
  `kg06_audit_kills.lean` (12/12 theorems — kills and both block theorems —
  depend on NO axioms at all; the primary route is kernel `decide`, not
  native_decide). Both receipts were recompiled exit 0 for this bundle's
  assembly (KH-03 work-dir logs).
- KF-05's `kf05_routes_test.lean` (rfl/native_decide/omega route records)
  is deliberately NOT in this bundle: its `nd*` theorems legitimately carry
  per-use native_decide axioms — route receipts, never certificate inputs.
  It stays in the audit archive at `K-work/KG-06/ci/receipts/` (KG-06's
  fuller three-tier CI, which also carries `alternatives.lean`,
  `verify_combined.lean` and KG-06's independent rebuild/shape-probe
  receipts). This bundle is the LEAN corpus — the certificate tier, the
  negative controls, and nothing that could ever smuggle a non-standard
  axiom into the certificate tier.

## The two sockets (the named open lemmas — the ONLY unproved content)

```
L1_EXCL : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4^(3*v+1))   -- SOCKET #1 (F1 face)
L0_EXCL : ∀ v, 1 ≤ v → ¬ quiet (4^(3*v))             -- SOCKET #2 (F0 face)
```

Everything else in the corpus is proved unconditionally. The two sockets
are ABSORB-TERMINATE's two faces (the window machine's forced +2 at column
first2+1 is never fully absorbed by the digit cycles of 4^v); through the
banked KC-07 reduction they are equivalent to the descent forms
`L1_POWER : ∀ m, 2 ≤ m → quiet (4^(3*m+1)) → quiet (4^m)` and
`L0r_POWER : ∀ m, 2 ≤ m → quiet (4^(3*m)) → quiet (4^m)` (the EXCL↔POWER
bridge is PROVED in `certificate.lean` §9). Machine status: verified to
v = 3000, window machine exhausted first2 ≤ 6; still OPEN.

## Run

```
./run_ci.sh                    # or: LEAN=/path/to/lean ./run_ci.sh
```
Exit 0 = ALL GREEN (byte-integrity + 5 certificate compiles + hygiene +
axiom audit + 4 negative-control refusals). Wall time ≈ 5–6 s on the
pinned toolchain. `lean` is auto-located on PATH or at `~/.elan/bin/lean`;
elan then resolves `lean-toolchain` (this directory) to v4.37.1 — a fresh
host downloads that one toolchain on first run (no Mathlib, no lake).

TOOLCHAIN NOTE for the repo: the repo root's `lean-toolchain`
(v4.33.0-rc2 + Mathlib via lake) governs the GST/Mathlib lane only. This
corpus is deliberately OUTSIDE the lake build (import-free, no lakefile
entry) and carries its own pin — the nearest-file resolution keeps the
two lanes from coupling. The corpus is audited on 4.37.1 exactly; do not
re-pin it without re-running the full audit.

## Future wiring (when ABSORB-TERMINATE is proved)

The certificate is already parametrized over the sockets; the unconditional
Erdős-ternary theorem then lands in ONE line each (append to
`certificate.lean`, or textually include the socket proofs ahead of it —
the corpus is import-free by policy):

```
theorem l1_excl : L1_EXCL := <ABSORB-TERMINATE, F1 face>      -- new
theorem l0_excl : L0_EXCL := <ABSORB-TERMINATE, F0 face>      -- new
theorem erdos_ternary_pow4_UNCONDITIONAL : ∀ K ≥ 5, ∃ p, d p (4^K) = 2 :=
  erdos_ternary_pow4 l1_excl l0_excl                          -- one line
-- equivalently through the descent skeleton:
theorem erdos_ternary_pow4_UNCONDITIONAL' : ∀ K ≥ 5, ∃ p, d p (4^K) = 2 :=
  certificate_B (L1_POWER_of_EXCL l1_excl not_quiet_pow13) (L0r_POWER_of_EXCL l0_excl)
```

The exact socket invocation points inside the proof text (the only lines
where unproved weight enters): rung R1 `h1 m (by omega) hq3m1` and rung R0
`h0 m (by omega) hq3m` in `certificate_B` (§7), and their EXCL-form
counterparts `h1 m (by omega) hm4` / `h0 m (by omega)` in
`erdos_ternary_pow4` (§8). A Mathlib port would additionally want the
`⟨p, by norm_num⟩` spellings noted in `kills.lean`'s porting notes.

## Excluded from this bundle (on-disk status, audited by KG-06 — do NOT ingest)

1. **`K-work/KF-03/descent.lean` — EXCLUDED (BROKEN, falsely self-described).**
   Its header claims it "fully machine-checks (Lean 4 core, NO Mathlib, NO
   sorry) the descent lemma of KA-11"; the file actually FAILS to compile
   with **30 errors** (rewrite failures, a type mismatch `2^w^3` vs
   `(2^w)^3` at 164:47, "unknown tactic" at 193:3, unsolved goals). The
   internal claim is FALSE. No KF-03 report exists on disk, so no
   report-level claim is violated — but the artifact must never be cited
   as compiled. (KF-03's `min.lean` is additionally truncated mid-line.)
   The descent itself is NOT lost: it is Certificate B's skeleton, proved
   inline in `certificate.lean` §7.
2. **`K-work/KF-06/lean/bridgeb.lean` — EXCLUDED (BROKEN, honest WIP).**
   Carries an honestly documented SORRY LEDGER (SORRY-TREE, SORRY-TILE-1/2,
   SORRY-CASC-1/2/3) AND a real unsolved-goal error at 167:29 (a polynomial
   identity in the tree-count law). Does not compile; not a dependency of
   anything in the corpus. No KF-06 report exists on disk.

   Both files must be fixed and re-audited before any future campaign
   ingests them.

## Provenance

- Sources: `K-work/KF-01/theorem1.lean`, `K-work/KF-02/{mod8_lemma,odd2_lemma}.lean`,
  `K-work/KF-04/certificate.lean` (+ `probe6/7/8_negative.lean`),
  `K-work/KF-05/kills.lean`, `K-work/KG-06/kg06_probe_shape_fail.lean` —
  all copied byte-identically (sha256-verified at assembly and re-verified
  on every CI run).
- Audit trail: KF-01/KF-02/KF-04/KF-05 seat reports (mathematical sources
  for every theorem; see STATEMENT-MANIFEST.md; in-repo copies live at
  `OPERATION-114-BREACH/reports/KF-*.md`), KG-06 (the adversarial
  recompile/statement-truth/completeness audit + the CI runner this
  runner is adapted from), KH-03 (this assembly; report
  `/home/z/breach-reports/KH-03.md`).
- Repo destination: `OPERATION-114-BREACH/lean-kwave/` (branch
  `astra/nonlinear-breach-114`) — see KH-03 §4 for the exact push plan.
  NOT pushed by the assembly seat; Command pushes.
