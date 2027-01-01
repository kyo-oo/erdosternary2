/-
T0TargetLaw.lean — THE TARGET OF OPERATION 114, CLOSED THROUGH BOSS'S FRAMEWORK.

The chain (repository mathematics only):
  * `gst_residual_omega_termination : GSTResidualOmegaTermination` — Boss's theorem in `ErdosTernary2.lean`
    (the residual Ω∞ orbits terminate; proved there from the three residual worlds s1 / s3 / stable).
  * `d4_target_of_termination : GSTResidualOmegaTermination → sz1Target` — `D4LevelZeroDescentLaw.lean`
    (the charted piece is SZ1's `R → C`; the sheet-zero piece is paid by the same termination).
  * Here: the two are composed.  No hypothesis remains.

LABEL: NEW (the composition; the two ingredients are RESTATEMENTs of the files above).
No sorry / admit / axiom / native_decide / set_option.
-/
import ErdosTernary2
import D4LevelZeroDescentLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-- **THE TARGET.**  Every `4 ^ K` with `K ≥ 5` has a ternary digit two above row zero.  LABEL: NEW. -/
theorem op114_t0_target : ∀ K : Nat, 5 ≤ K → ∃ p : Nat, 1 ≤ p ∧ digit3 (4 ^ K) p = 2 :=
  d4_target_of_termination gst_residual_omega_termination

/-- SZ1's form `(T)`.  LABEL: RESTATEMENT of `sz1Target` through `op114_t0_target`. -/
theorem op114_t0_sz1 : sz1Target :=
  op114_t0_target

/-- The target with the digit written out — nothing between the statement and the arithmetic of `Nat`:
    for every `K ≥ 5` some position `p ≥ 1` has `(4 ^ K / 3 ^ p) % 3 = 2`.  LABEL: NEW. -/
theorem op114_t0_target_raw : ∀ K : Nat, 5 ≤ K → ∃ p : Nat, 1 ≤ p ∧ (4 ^ K / 3 ^ p) % 3 = 2 :=
  op114_t0_target

#print axioms op114_t0_target
#print axioms op114_t0_sz1
#print axioms op114_t0_target_raw
