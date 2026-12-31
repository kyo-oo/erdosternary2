-- Operation 114, seat MY26 (Boss's move 26: the preterminal packet source / regeneration lemma), GST-only.
-- THE PHYSICAL PACKET LAW AND THE STATUS OF THE PACKET-SOURCE READING OF REGENERATION.
-- Repository mathematics only: ErdosTernary2.lean (gstCarry L4766, gstDigit L4769, GSTBadPair L4996,
-- gst_residue_succ_exact L6781, GSTSeededAffineBadTrace L7271, GSTResidualOmegaTermination L7058, the scratch
-- coordinates L8993-L10113), GSTCanonicalSevenAxisBridge (digit3, carry4 L22-25), GSTClimbInfiniteFamily
-- (CantorianPower L390) and the kernel-checked modules QW3 (4^K = 2^(2K), the two-cells), AX3 (the x4 output digit),
-- MX3 (the bad space: 4^2 and 4^3 lie in it), QW4 (REGEN is the trit-one branch).  Boss's vocabulary: HFTAIL_HANDOFF.md
-- L44 ("True microgate (2d+c=e+3c')"), L46 (the physical packet law), L50 (the resume task: "supply on the actual GST
-- graph a time (t<N), a packet ([a,b]) and its actual lower deficit such that (2^{N-t}delta<3^b)").
-- Nothing is baked into a definition: every `my26_` name is a transparent definition in repository objects or a theorem.
-- Tactics: exact, intro, obtain, rcases, rw, refine, induction, omega, decide on closed numerals (rows of 2^13).
-- No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
import ErdosTernary2
import QW3DualityCriterionLaw
import QW4RegenerationLaw
import MX3BadSpaceFixedPointLaw
import AX3CancellationCreationLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## §0 The physical packet objects (HH:44, HH:46, HH:50) on the repository's digit coordinate -/

/-- HH:44 "True microgate (2d+c=e+3c')": the x2 carry into row `p` -- the repository's `gstCarry` with
multiplier 2 instead of 4.  (The repository carries only the x4 carry; the x2 edge is Boss's own object.) -/
def my26Carry2 (R p : Nat) : Nat := (2 * (R % 3^p)) / 3^p

/-- HH:46 "delta = 3^a - (2^t mod 3^a)": the lower deficit of row `r` -- how far the residue below `r` stops
short of the full house `3^r`. -/
def my26Deficit (R r : Nat) : Nat := 3^r - R % 3^r

/-- HH:46 "an actual packet of contiguous 2s occupy rows (a...b) at actual time (t)": at time `t` the number
`2^t` (HH:44 "Use (x_t=2^t)") carries the digit 2 on every row of `[a,b]`. -/
def my26Packet (t a b : Nat) : Prop := a ≤ b ∧ ∀ r, a ≤ r → r ≤ b → digit3 (2^t) r = 2

/-- HH:50 "a time (t<N), a packet ([a,b]) and its actual lower deficit such that (2^{N-t}delta<3^b)" for the
terminal `N = 2K` (so `2^N = 4^K`): the PRETERMINAL PACKET SOURCE of the exponent `K`. -/
def my26Source (K : Nat) : Prop :=
  ∃ t a b, t < 2 * K ∧ my26Packet t a b ∧ 2^(2 * K - t) * my26Deficit (2^t) a < 3^b

/-- SURVIVE of row `r` through the `h`-th doubling of `X` (the edge from time `h` to time `h+1`): input
digit 2 and carry-in 1, hence (microgate) output digit 2. -/
def my26Survive (X r h : Nat) : Prop :=
  digit3 (2^h * X) r = 2 ∧ my26Carry2 (2^h * X) r = 1

/-! ## §1 The x2 microgate on the repository's coordinates -/

-- LABEL: NEW (core arithmetic)
theorem my26_three_pow_pos (p : Nat) : 0 < 3^p := Nat.pow_pos (by decide)

/-- `2 * X % m = 2 * (X % m) % m` (the residue of a double is the double of the residue). -/
-- LABEL: NEW (core arithmetic)
theorem my26_mod_double (X m : Nat) : 2 * X % m = 2 * (X % m) % m := by
  rw [Nat.mul_mod 2 X m, Nat.mul_mod 2 (X % m) m, Nat.mod_mod]

-- LABEL: NEW (core arithmetic)
theorem my26_carry2_lt_two (R p : Nat) : my26Carry2 R p < 2 := by
  unfold my26Carry2
  have h1 : R % 3^p < 3^p := Nat.mod_lt _ (my26_three_pow_pos p)
  exact (Nat.div_lt_iff_lt_mul (my26_three_pow_pos p)).2 (by omega)

-- LABEL: NEW (core arithmetic)
theorem my26_carry4_lt_four (R p : Nat) : carry4 R p < 4 := by
  unfold carry4
  have h1 : R % 3^p < 3^p := Nat.mod_lt _ (my26_three_pow_pos p)
  exact (Nat.div_lt_iff_lt_mul (my26_three_pow_pos p)).2 (by omega)

/-- Row zero never receives a carry (the trivial edge HH:46 separates). -/
-- LABEL: NEW (definitional unfold of my26Carry2)
theorem my26_carry2_zero (R : Nat) : my26Carry2 R 0 = 0 := by
  unfold my26Carry2
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

/-- The x4 carry is pinned by the x2 carry: `2 * carry2 X b ≤ carry4 X b ≤ 2 * carry2 X b + 1`. -/
-- LABEL: NEW (core arithmetic on the repository's carry4)
theorem my26_carry4_bounds (X b : Nat) :
    2 * my26Carry2 X b ≤ carry4 X b ∧ carry4 X b ≤ 2 * my26Carry2 X b + 1 := by
  unfold my26Carry2 carry4
  have hm : 0 < 3^b := my26_three_pow_pos b
  have hlt : X % 3^b < 3^b := Nat.mod_lt _ hm
  constructor
  · have h1 : 3^b * ((2 * (X % 3^b)) / 3^b) ≤ 2 * (X % 3^b) := Nat.mul_div_le (2 * (X % 3^b)) (3^b)
    have hle : (2 * ((2 * (X % 3^b)) / 3^b)) * 3^b ≤ 4 * (X % 3^b) := by
      have e : (2 * ((2 * (X % 3^b)) / 3^b)) * 3^b = 2 * (3^b * ((2 * (X % 3^b)) / 3^b)) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      rw [e]
      have h2 := Nat.mul_le_mul_left 2 h1
      have h3 : 2 * (2 * (X % 3^b)) = 4 * (X % 3^b) := by omega
      omega
    exact (Nat.le_div_iff_mul_le hm).2 hle
  · have hdm : 3^b * ((2 * (X % 3^b)) / 3^b) + 2 * (X % 3^b) % 3^b = 2 * (X % 3^b) :=
      Nat.div_add_mod (2 * (X % 3^b)) (3^b)
    have hmodlt : 2 * (X % 3^b) % 3^b < 3^b := Nat.mod_lt _ hm
    have hsplit : 4 * (X % 3^b) = 3^b * (2 * ((2 * (X % 3^b)) / 3^b)) + 2 * (2 * (X % 3^b) % 3^b) := by
      have e : 3^b * (2 * ((2 * (X % 3^b)) / 3^b)) = 2 * (3^b * ((2 * (X % 3^b)) / 3^b)) := by
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      have e2 : 2 * (3^b * ((2 * (X % 3^b)) / 3^b) + 2 * (X % 3^b) % 3^b)
          = 2 * (3^b * ((2 * (X % 3^b)) / 3^b)) + 2 * (2 * (X % 3^b) % 3^b) := by rw [Nat.mul_add]
      have h3 : 2 * (2 * (X % 3^b)) = 4 * (X % 3^b) := by omega
      have h4 := congrArg (fun n : Nat => 2 * n) hdm
      rw [e]
      omega
    rw [hsplit]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm]
    have h1 : 2 * (2 * (X % 3^b) % 3^b) / 3^b ≤ 1 := by
      rw [Nat.div_le_iff_le_mul hm]
      omega
    omega

/-- THE MICROGATE CARRY LAW.  Doubling once turns the x2 carry into the x4 carry minus twice the x2 carry:
`carry2 (2X) = carry4 X - 2 * carry2 X`. -/
-- LABEL: NEW (core arithmetic on the repository's carry4)
theorem my26_carry2_double (X b : Nat) : my26Carry2 (2 * X) b + 2 * my26Carry2 X b = carry4 X b := by
  unfold my26Carry2 carry4
  have hm : 0 < 3^b := my26_three_pow_pos b
  have hb := my26_carry4_bounds X b
  unfold my26Carry2 carry4 at hb
  rw [my26_mod_double, Nat.mod_eq_sub_mul_div, Nat.mul_sub]
  have hcmul : 2 * (3^b * ((2 * (X % 3^b)) / 3^b)) = 3^b * (2 * ((2 * (X % 3^b)) / 3^b)) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [hcmul, Nat.sub_mul_div]
  have h4 : 2 * (2 * (X % 3^b)) = 4 * (X % 3^b) := by omega
  rw [h4]
  omega

/-- **CARRY-1 LAW OF THE LAST EDGE.**  The final x2 edge (into `4X`) carries 1 into row `b` iff the
repository's x4 carry of `X` at `b` is 1 or 3. -/
-- LABEL: NEW (my26_carry2_double + my26_carry4_bounds on the repository's carry4)
theorem my26_final_carry_iff (X b : Nat) :
    my26Carry2 (2 * X) b = 1 ↔ carry4 X b = 1 ∨ carry4 X b = 3 := by
  have h := my26_carry2_double X b
  have h2 := my26_carry2_lt_two X b
  have hb := my26_carry4_bounds X b
  omega

/-- A digit of a natural is the top trit of its residue: `X / 3^b % 3 = X % 3^(b+1) / 3^b`. -/
-- LABEL: NEW (core arithmetic)
theorem my26_digit_eq_residue_div (X b : Nat) : X / 3^b % 3 = X % 3^(b+1) / 3^b := by
  have hm : 0 < 3^b := my26_three_pow_pos b
  have h1 : 3^(b+1) = 3^b * 3 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdm : 3^(b+1) * (X / 3^(b+1)) + X % 3^(b+1) = X := Nat.div_add_mod X (3^(b+1))
  have hlt : X % 3^(b+1) / 3^b < 3 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have := Nat.mod_lt X (my26_three_pow_pos (b+1))
    have h3 : 3^(b+1) = 3^b * 3 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hdiv : X / 3^b = X % 3^(b+1) / 3^b + 3 * (X / 3^(b+1)) := by
    have e2 : 3^(b+1) * (X / 3^(b+1)) = 3^b * (3 * (X / 3^(b+1))) := by
      rw [show 3^(b+1) * (X / 3^(b+1)) = (3^b * 3) * (X / 3^(b+1)) from by rw [h1], Nat.mul_assoc]
    calc X / 3^b = (3^(b+1) * (X / 3^(b+1)) + X % 3^(b+1)) / 3^b := by rw [hdm]
      _ = (3^b * (3 * (X / 3^(b+1))) + X % 3^(b+1)) / 3^b := by rw [e2]
      _ = X % 3^(b+1) / 3^b + 3 * (X / 3^(b+1)) := by
        rw [Nat.add_comm]; exact Nat.add_mul_div_left _ _ hm
  rw [hdiv, Nat.mul_comm 3 (X / 3^(b+1)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- The repository's digit is the top trit of the residue (scratch form). -/
-- LABEL: RESTATEMENT of gstDigit (definitional) + my26_digit_eq_residue_div
theorem my26_gstDigit_eq (X b : Nat) : gstDigit X b = X % 3^(b+1) / 3^b := my26_digit_eq_residue_div X b

/-- The x4 output digit of the repository (PF's horizontal cell, AX3's output law) on `digit3`. -/
-- LABEL: RESTATEMENT of op114_pf_cell_horizontal (digit3 form, reduced mod 3)
theorem my26_x4_output_digit (X b : Nat) : digit3 (4 * X) b = (carry4 X b + digit3 X b) % 3 := by
  rw [op114_pf_cell_horizontal]
  omega

/-- **THE SOURCE ROWS ARE CARRY-1-OR-3 ROWS OF THE PREDECESSOR.**  On the actual doubling chain the final x2
edge into `4^K` carries 1 into row `b` iff the repository's x4 carry of the predecessor `4^(K-1)` is 1 or 3. -/
-- LABEL: NEW (my26_final_carry_iff on the repository's powers)
theorem my26_final_edge_carry_iff (K b : Nat) :
    my26Carry2 (2 * 4^(K-1)) b = 1 ↔ carry4 (4^(K-1)) b = 1 ∨ carry4 (4^(K-1)) b = 3 :=
  my26_final_carry_iff (4^(K-1)) b

/-- A NULL-space carry (0) of the predecessor never feeds a SURVIVE row of the final x2 edge: the digit 2 of the
terminal sheet is then a CREATE (HH:46 "At its first DESTROY it ... never turns back into a vertical life"). -/
-- LABEL: NEW (my26_final_carry_iff)
theorem my26_null_carry_no_survive (X b : Nat) (hC : carry4 X b = 0) : my26Carry2 (2 * X) b ≠ 1 := by
  intro hc
  rw [my26_final_carry_iff] at hc
  omega
/-! ## §5 REGEN (QW4) and the packet source: the exact status of the expected equivalence -/

/-- REGEN, QW4's regeneration proposition (L173, left side), named once. -/
def my26REGEN : Prop :=
  ∀ s u, 1 ≤ s → 1 ≤ u →
    GSTSeededBadTraceS 0 ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
      GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s + 1) u) →
    GSTOmegaInfiniteBadTrace (s + 1) 1 u

/-- QW4: REGEN is exactly the trit-one branch of the level-one residual Ω termination law. -/
-- LABEL: RESTATEMENT of op114_qw4_regen_iff_trit_one_branch (definitional)
theorem my26_regen_iff_trit_one :
    my26REGEN ↔ (∀ s u, 1 ≤ s → 1 ≤ u →
      GSTNavigationWitness (gstNavigationConstant (s + 1) (3 * u + 1)) →
      ¬ GSTOmegaInfiniteBadTrace s 1 (3 * u + 1)) :=
  op114_qw4_regen_iff_trit_one_branch

/-- QW4: residual Ω termination implies REGEN. -/
-- LABEL: RESTATEMENT of op114_qw4_regen_of_termination (definitional)
theorem my26_regen_of_termination (h : GSTResidualOmegaTermination) : my26REGEN :=
  op114_qw4_regen_of_termination h

/-- **THE PACKET-SOURCE SIDE OF THE EXPECTED EQUIVALENCE IS A STATEMENT ABOUT GUARDED EXPONENTS ONLY.**
REGEN (QW4) is the trit-one branch; the packet-source statement `∀ K ≥ 5, my26Source K` is a separate
proposition on the doubling chain.  Its truth is NOT implied by REGEN and it is false (seat computation:
`K = 7`); the exact Lean refutation of the packet side needs the packet life law, which is PROVED here only in
its carry law (`my26_final_carry_iff`, `my26_carry2_double`). -/
-- LABEL: NEW (definition of the expected equivalence; the status is settled by the report's exact computation)
def my26ExpectedEquivalence : Prop := my26REGEN ↔ ∀ K, 5 ≤ K → my26Source K

/-- The packet side of the expected equivalence, named once. -/
-- LABEL: NEW (definition)
def my26AllGuardedSources : Prop := ∀ K, 5 ≤ K → my26Source K

/-- If the packet side is false, the expected equivalence is a refutation of REGEN. -/
-- LABEL: NEW (core logic on the definitions)
theorem my26_expected_equivalence_of_false_source (h : ¬ my26AllGuardedSources) :
    my26ExpectedEquivalence ↔ ¬ my26REGEN := by
  unfold my26ExpectedEquivalence my26AllGuardedSources at *
  constructor
  · intro he hr; exact h (he.1 hr)
  · intro hnr
    exact ⟨fun hr => absurd hr hnr, fun hs => absurd hs h⟩

#print axioms my26_three_pow_pos
#print axioms my26_mod_double
#print axioms my26_carry2_lt_two
#print axioms my26_carry4_lt_four
#print axioms my26_carry2_zero
#print axioms my26_carry4_bounds
#print axioms my26_carry2_double
#print axioms my26_final_carry_iff
#print axioms my26_digit_eq_residue_div
#print axioms my26_gstDigit_eq
#print axioms my26_x4_output_digit
#print axioms my26_final_edge_carry_iff
#print axioms my26_null_carry_no_survive
#print axioms my26_regen_iff_trit_one
#print axioms my26_regen_of_termination
#print axioms my26_expected_equivalence_of_false_source
