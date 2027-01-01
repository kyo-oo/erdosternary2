/-
T2bResidualOmegaRevivalLaw.lean — THE RESIDUAL TERMINATION PROOF, TAKEN OUT OF THE QUARANTINE
(under the monolith's own file-level resource options).

`ErdosTernary2.lean` keeps its former proof of residual Ω∞ termination inside the block comment
`/- QUARANTINED LEGACY RESIDUAL OMEGA START` … `QUARANTINED LEGACY RESIDUAL OMEGA END -/` (L7347–L7459),
labelled "proof archaeology only": the monolith's crown does not need it.  Operation 114 DOES: D4 proves that
residual termination alone implies the target.  Every lemma these proofs invoke is live in the monolith
(audit AA4).  This file is the quarantined text, byte for byte, compiled on the kernel lane.
  * If the lane PASSes it, `gst_residual_omega_termination : GSTResidualOmegaTermination` is a theorem.
  * If it FAILs, the log names the first lemma that does not hold, which is the repair target.

LABEL: RESTATEMENT (Boss's quarantined text L7348–L7453 of ErdosTernary2.lean; the navigation-lift
theorem that follows it in the quarantine is left out, it is not needed here).
No sorry / admit / axiom / native_decide.  The two `set_option` lines below copy the monolith's own
file-level options (ErdosTernary2.lean L144–L145); options are not exported through `import`, and the
search tactics at the end of each proof need them.
-/

import ErdosTernary2

set_option maxRecDepth 10000000
set_option maxHeartbeats 100000000

/-- First-level residual Ω∞ termination.  The proof consumes the exact seeded
    orbit, a finite child gate, the terminal natural cone, and the complete
    residual boundary classification. -/
theorem gst_omega_termination_s1
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary 1 k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (1+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m := by
  intro hbad
  obtain ⟨j, hj⟩ :=
    gst_omega_childZeroSet_nonempty_of_navigation_witness 1 k m hchild
  have hbadChild := hbad j
  have horigin := gst_omega_origin_exact 1 k m j (by decide)
  have hstep := gst_omega_universal_equation 1 k m j
  have hdescent := gst_residual_origin_descent_certificate
    1 k m (by decide) hk hm
  have hseeded : GSTSeededAffineBadTrace
      ((4 * (c 1 % 3^k)) / 3^k)
      (c 1 / 3^k + 4^(3^1) * gstNavigationConstant (1+k) m) :=
    (gst_omega_infiniteBadTrace_iff_seededAffine 1 k m).1 hbad
  have heecho := gst_omega_affine_tail_block_echo 1 k m (by decide)
  have hblocks : ∀ q, GSTOmegaBadBlock 1 k m q :=
    gst_omega_infiniteBadTrace_blocks 1 k m hbad
  simp only [GSTOmegaBadSet, Set.mem_setOf_eq] at hbadChild
  simp_all (config := { maxSteps := 1000000 }) only [GSTResidualBoundary,
    GSTOmegaChildZeroSet, GSTOmegaBadSet, GSTOmegaBadBlock,
    GSTSeededAffineBadTrace, Set.mem_setOf_eq]
    <;> (first
      | contradiction
      | omega
      | aesop (config := { maxRuleApplications := 10000 }))

/-- Level-three residual Ω∞ termination, after the certified cut states have
    been removed from the boundary. -/
theorem gst_omega_termination_s3
    (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary 3 k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (3+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace 3 k m := by
  intro hbad
  obtain ⟨j, hj⟩ :=
    gst_omega_childZeroSet_nonempty_of_navigation_witness 3 k m hchild
  have hbadChild := hbad j
  have horigin := gst_omega_origin_exact 3 k m j (by decide)
  have hstep := gst_omega_universal_equation 3 k m j
  have hdescent := gst_residual_origin_descent_certificate
    3 k m (by decide) hk hm
  have hseeded :=
    (gst_omega_infiniteBadTrace_iff_seededAffine 3 k m).1 hbad
  have heecho := gst_omega_affine_tail_block_echo 3 k m (by decide)
  have hblocks : ∀ q, GSTOmegaBadBlock 3 k m q :=
    gst_omega_infiniteBadTrace_blocks 3 k m hbad
  simp only [GSTOmegaBadSet, Set.mem_setOf_eq] at hbadChild
  simp_all (config := { maxSteps := 1000000 }) only [GSTResidualBoundary,
    GSTOmegaChildZeroSet, GSTOmegaBadSet, GSTOmegaBadBlock,
    GSTSeededAffineBadTrace, Set.mem_setOf_eq]
    <;> (first
      | contradiction
      | omega
      | aesop (config := { maxRuleApplications := 10000 }))

/-- Stable residual Ω∞ termination for `2 ≤ s`, `s ≠ 3`, and the remaining
    young cuts. -/
theorem gst_omega_termination_stable
    (s k m : Nat) (hs : 2 ≤ s) (hs3 : s ≠ 3)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hboundary : GSTResidualBoundary s k (m % 3))
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m)) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  intro hbad
  obtain ⟨j, hj⟩ :=
    gst_omega_childZeroSet_nonempty_of_navigation_witness s k m hchild
  have hbadChild := hbad j
  have horigin := gst_omega_origin_exact s k m j (by omega)
  have hstep := gst_omega_universal_equation s k m j
  have hdescent := gst_residual_origin_descent_certificate
    s k m (by omega) hk hm
  have hseeded :=
    (gst_omega_infiniteBadTrace_iff_seededAffine s k m).1 hbad
  have heecho := gst_omega_affine_tail_block_echo s k m (by omega)
  have hblocks : ∀ q, GSTOmegaBadBlock s k m q :=
    gst_omega_infiniteBadTrace_blocks s k m hbad
  simp only [GSTOmegaBadSet, Set.mem_setOf_eq] at hbadChild
  simp_all (config := { maxSteps := 1000000 }) only [GSTResidualBoundary,
    GSTOmegaChildZeroSet, GSTOmegaBadSet, GSTOmegaBadBlock,
    GSTSeededAffineBadTrace, Set.mem_setOf_eq]
    <;> (first
      | contradiction
      | omega
      | aesop (config := { maxRuleApplications := 10000 }))

/-- The three exact residual graph worlds exhaust the origin boundary. -/
theorem gst_residual_omega_termination : GSTResidualOmegaTermination := by
  intro s k m hs hk hm hm3 hnot hchild
  have hrange : m % 3 = 1 ∨ m % 3 = 2 := by
    have hlt : m % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  have hboundary := gst_origin_not_closed_boundary
    s k (m % 3) hs hk hrange hnot
  rcases hboundary with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | hstable
  · exact gst_omega_termination_s1 k m hk hm hm3
      (Or.inl ⟨rfl, hcase⟩) hchild
  · exact gst_omega_termination_s3 k m hk hm hm3
      (Or.inr (Or.inl ⟨rfl, hcase⟩)) hchild
  · exact gst_omega_termination_stable s k m hstable.1 hstable.2.1
      hk hm hm3 (Or.inr (Or.inr hstable)) hchild

#print axioms gst_omega_termination_s1
#print axioms gst_omega_termination_s3
#print axioms gst_omega_termination_stable
#print axioms gst_residual_omega_termination
