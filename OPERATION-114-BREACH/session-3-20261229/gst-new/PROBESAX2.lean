-- Operation 114, seat AX2 (Division B -- horizon-dependent dimension emergence): PROBES.
-- Kernel-check of the exact ingredient statements this seat composes (all from the gst-new law modules).
import S4OdometerCutLaw
import PDDivisionDDecimationLaw
import QW1InverseChartLaw
import S7OmegaObservedDigitLaw
import S3ResidueNavigationLaw
import PYResidualFaceLaw

open GSTGraphV2OmegaWaveLaw (omega_cut_digit)  -- REPAIR (wave-18/RX): the name lives in that namespace

-- The dimension law is PD's full-binary-tree count; the projection is QW1's inverse chart; the gate rows
-- are S7's LTE cut (through S4's bridge digit_k Nav(s,b) = digit_{s+k+1} 4^(3^s b)) and S3's residues.
#print axioms op114_pd_surv_length
#print axioms op114_pd_surv_mem
#print axioms op114_pd_exactly_two_lifts
#print axioms op114_pd_decimation
#print axioms op114_qw1_injective
#print axioms op114_qw1_free_iff_recognised
#print axioms op114_qw1_survivor_bijection
#print axioms op114_qw1_recognised_agree
#print axioms omega_cut_digit
#print axioms op114_s3_residue_navigation_law
#print axioms op114_py_termination_forces_parent_two

#check @op114_pd_rows_stable
#check @op114_pd_rows_stabilise_digit
#check @op114_pd_lifts_die
#check @op114_pd_freeB_iff
#check @op114_qw1_recognised_val
#check @op114_qw1_val_trits
#check @op114_s4_navigation_digit_is_power_digit
#check @op114_s4_digit3_eq_gstDigitS
#check @omega_cut_digit

/-- The row-word definitions of the seat elaborate against the repository names. -/
def ax2Word (H b : Nat) : Nat → Nat := fun j => gstDigitS (gstNavigationConstant H b) j

/-- Dimension law at horizon 3, through PD's count. -/
-- REPAIR (wave-19/RY): on the kernel lane `rw [op114_pd_surv_length]` left the numeral goal `2 ^ (3 + 1) = 16`
-- open; the count is now composed explicitly with the closed numeral (same statement).
theorem ax2_probe_dimension_3 : (op114_pd_surv 3).length = 16 :=
  (op114_pd_surv_length 3).trans (by decide)

/-- Gate row 0 (S7 cut law read through the bridge): class 2 mod 3 is dead at every horizon. -/
theorem ax2_probe_gate (H : Nat) : ¬ op114_pd_free H 2 := by
  intro h
  have h0 := h 0 (Nat.zero_le _)
  have hg := omega_cut_digit H 2
  rw [op114_s4_digit3_eq_gstDigitS] at hg
  have hb := op114_s4_navigation_digit_is_power_digit H 2 0
  rw [hb, hg] at h0
  exact h0 rfl
