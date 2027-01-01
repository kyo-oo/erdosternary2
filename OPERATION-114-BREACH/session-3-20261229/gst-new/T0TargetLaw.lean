/-
T0TargetLaw.lean — THE REDUCTION CERTIFICATE OF OPERATION 114 (CONDITIONAL; the target is NOT proved).

Status, stated plainly:
  * `GSTResidualOmegaTermination` (ErdosTernary2.lean L7058) is NOT proved in the repository.  The monolith's
    former proof block (`gst_omega_termination_s1/_s3/_stable`, `gst_residual_omega_termination`) sits inside
    the comment `/- QUARANTINED LEGACY RESIDUAL OMEGA START` … `QUARANTINED LEGACY RESIDUAL OMEGA END -/`
    (L7347–L7459) and is dead text.  The monolith's live crown `erdos_ternary_2_universal_of_tailF`
    carries an input binder.
  * D4LevelZeroDescentLaw.lean proves, with Boss's definitions, that residual termination ALONE implies
    the target: `d4_target_of_termination : GSTResidualOmegaTermination → sz1Target`.
  * This file records the reduction in the raw arithmetic form, so that one hypothesis is all that
    separates the framework from the target.

LABEL: RESTATEMENT of `d4_target_of_termination` (D4) in the digit-free form.
No sorry / admit / axiom / native_decide / set_option.
-/
import ErdosTernary2
import D4LevelZeroDescentLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-- **The target follows from residual termination.**  If every residual Ω∞ orbit that is not a closed
origin and carries a Navigation witness terminates, then every `4 ^ K` with `K ≥ 5` has a ternary digit two
above row zero.  LABEL: RESTATEMENT of `d4_target_of_termination` (D4LevelZeroDescentLaw.lean). -/
theorem op114_t0_of_termination : GSTResidualOmegaTermination → sz1Target :=
  d4_target_of_termination

/-- The same reduction with the digit written out: nothing between the statement and the arithmetic of `Nat`. -/
theorem op114_t0_of_termination_raw :
    GSTResidualOmegaTermination → ∀ K : Nat, 5 ≤ K → ∃ p : Nat, 1 ≤ p ∧ (4 ^ K / 3 ^ p) % 3 = 2 :=
  op114_t0_of_termination

#print axioms op114_t0_of_termination
#print axioms op114_t0_of_termination_raw
