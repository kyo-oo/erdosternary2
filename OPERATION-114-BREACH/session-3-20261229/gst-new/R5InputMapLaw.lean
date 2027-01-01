/-
R5InputMapLaw.lean — OPERATION 114, seat R5 (wave 20): THE MAP OF INPUTS — which of the repository's three open
inputs implies which, and which of them implies the target.

Status, stated plainly: THE THREE INPUTS ARE NOT PROVED, here or anywhere in the repository.  Nothing in this file
proves any of them, and nothing in this file proves the target unconditionally.
  (R)  `GSTResidualOmegaTermination`                                   ErdosTernary2.lean L7058
  (C)  `GSTInfiniteFourPowerNavigation.four_power_happy_climb`         the input of the live crown
                                                                      `erdos_ternary_2_even_universal` (L16963)
  (T)  `GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF`     the input of the live crown
                                                                      `erdos_ternary_2_universal_of_tailF` (L18344)
The target is SZ1's `sz1Target` (every `4 ^ K`, `K ≥ 5`, owns a ternary digit two above row zero).

THE MAP (every arrow below is a theorem of this file; §-numbers point to the proof):
  R → target → T → crown          §2, §1          (repository: D4, SZ1, E1, the monolith's terminal identity)
  C → R                           §3              (NEW as a theorem: the climb pays the residual Navigation lift
                                                  — the monolith already proves this at L16904 × L7924, and a
                                                  direct proof is given here — and R2 turns the lift into (R))
  C → target → T → crown          §4, §1          (target: SZ1; T and crown from C: NEW here, stated in root files)
  T ↔ target                      §1              (repository: the monolith's terminal identity L18425, SZ1 L183)
  ¬target → ¬R, ¬target → ¬C, ¬R → ¬C, ¬T ↔ ¬target                 §5
The three inputs are therefore NOT three independent problems: R and C each imply the target, hence each imply T;
C implies R; T is the target itself.  What is NOT proved (and not implied by anything in the repository) is listed
at the end of the file: target → R, target → C, R → C.

The content (§3) in words: the climb hands every exponent `a ≥ 8` a Happy row of `4 ^ a` at a row `≥ 3`, which
is a Navigation witness of the full power; rows `1..s` of `4 ^ (3 ^ s * b)` are zero (`gst_navigation_decomposition`),
so the witness sits at a row `s + 1 + j` and is, row for row (`gst_navigation_position_universal`), a Navigation
witness of `gstNavigationConstant s b`; for `b = 1 + 3 ^ k * m` that is the parent of the residual chart
`(s, k, m)`, whatever the origin and whatever the child.  So the climb pays the residual Navigation lift
`GSTResidualNavigationLift` outright, and R2's `op114_r2_residual_termination_of_lift` turns the lift into (R).
The monolith reaches the same lift from the climb through the four-power creation master and the prefix-one
ontological escape (`gst_prefix_one_navigation_lift` L16904, `gst_residual_navigation_lift_of_prefix_one` L7924);
that route is restated beside the direct one.

Repository mathematics only: ErdosTernary2.lean and the law files SZ1ResidualFaceLaw, D4LevelZeroDescentLaw,
R2TerminationExplicitLaw.  No sorry / admit / axiom / native_decide / set_option.
Every theorem carries a `LABEL:` line: RESTATEMENT (of which repository theorem) or NEW (which modules it combines).
Tactics: exact, apply, refine, intro, obtain, rcases, by_cases, rw, simp only, omega, `by decide` on closed numerals.
-/
import ErdosTernary2
import SZ1ResidualFaceLaw
import D4LevelZeroDescentLaw
import R2TerminationExplicitLaw

/-! ## §1 The terminal identity: the input (T) IS the target, and the crowns -/

/-- **(T) ⟺ THE TARGET.**  The repository's terminal input is the target: the monolith's terminal identity
`erdos_even_conjecture_iff_tailF` (L18425) plus the kernel-decided exponents 5, 6, 7.
LABEL: RESTATEMENT of `sz1_tailF_iff_target` in SZ1ResidualFaceLaw.lean. -/
theorem op114_r5_tailF_iff_target :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ↔ sz1Target :=
  sz1_tailF_iff_target

/-- **(T) → THE TARGET.**  LABEL: RESTATEMENT (the right-to-left half of `sz1_tailF_iff_target`, SZ1). -/
theorem op114_r5_target_of_tailF
    (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) : sz1Target :=
  sz1_tailF_iff_target.1 hTailF

/-- **TARGET → THE CROWN.**  Every `2 ^ n` from nine onward fails `noTernaryTwo`, from the target alone: the
target is the even statement from eight onward (SZ1), and the monolith's crown takes the even statement.
LABEL: NEW bridge (`sz1_target_iff_no_two_eight` in SZ1ResidualFaceLaw.lean ×
`erdos_ternary_2_universal_of_even_conjecture` in ErdosTernary2.lean). -/
theorem op114_r5_target_to_crown (h : sz1Target) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false :=
  erdos_ternary_2_universal_of_even_conjecture (sz1_target_iff_no_two_eight.1 h)

/-- **(T) → THE CROWN.**  The monolith's live second-observer crown, verbatim.
LABEL: RESTATEMENT of `erdos_ternary_2_universal_of_tailF` in ErdosTernary2.lean. -/
theorem op114_r5_tailF_to_crown
    (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false :=
  erdos_ternary_2_universal_of_tailF hTailF

/-! ## §2 Residual termination (R) → the target → the terminal input (T) → the crown -/

/-- **(R) → THE TARGET.**  LABEL: RESTATEMENT of `d4_target_of_termination` in D4LevelZeroDescentLaw.lean
(second route: `op114_r4_sz1` in R4EvenUniversalLaw.lean). -/
theorem op114_r5_target_of_termination (hT : GSTResidualOmegaTermination) : sz1Target :=
  d4_target_of_termination hT

/-- **(R) → (T).**  The terminal input is the target (§1), and the target follows from residual termination (§2).
LABEL: RESTATEMENT of `op114_t2_tailF` in E1ConsequencesLaw.lean. -/
theorem op114_r5_tailF_of_termination (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  sz1_tailF_iff_target.2 (d4_target_of_termination hT)

/-- **(R) → THE CROWN**, through the terminal input and the monolith's live crown.
LABEL: RESTATEMENT of `op114_t2_ternary_two_universal` in E1ConsequencesLaw.lean (same statement, this route
runs through `erdos_ternary_2_universal_of_tailF`). -/
theorem op114_r5_crown_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false :=
  erdos_ternary_2_universal_of_tailF (op114_r5_tailF_of_termination hT)

/-! ## §3 The climb (C) pays the residual Navigation lift, hence residual termination (R) -/

/-- Row zero of `4 ^ (3 ^ s * b)` is the digit one.
LABEL: NEW (repository `gst_pow4_mod3_oneS`, ErdosTernary2.lean). -/
theorem op114_r5_row_zero (s b : Nat) : gstDigit (4^(3^s * b)) 0 = 1 := by
  show 4^(3^s * b) / 3^0 % 3 = 1
  rw [Nat.pow_zero, Nat.div_one]
  exact gst_pow4_mod3_oneS (3^s * b)

/-- Rows `1 .. s` of `4 ^ (3 ^ s * b)` are zero: the power is `1 + 3 ^ (s+1) * gstNavigationConstant s b`.
LABEL: NEW (repository `gst_navigation_decomposition`, ErdosTernary2.lean). -/
theorem op114_r5_digit_below (s b q : Nat) (hs : 1 ≤ s) (hq : 1 ≤ q) (hqs : q ≤ s) :
    gstDigit (4^(3^s * b)) q = 0 := by
  have hdec := gst_navigation_decomposition s b hs
  show 4^(3^s * b) / 3^q % 3 = 0
  rw [hdec]
  have hpos : 0 < 3 ^ q := Nat.pow_pos (by decide)
  have hpow : (3 : Nat) ^ (s + 1) = 3 ^ q * 3 ^ (s + 1 - q) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  obtain ⟨e, he⟩ : ∃ e, s + 1 - q = e + 1 := ⟨s - q, by omega⟩
  rw [hpow, he, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos,
    Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]
  simp only [Nat.zero_add, Nat.pow_add, Nat.pow_one, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mul, Nat.zero_mod]

/-- **A Navigation witness of the full power is a Navigation witness of its Navigation Constant.**  Rows `0 .. s`
of `4 ^ (3 ^ s * b)` carry the digits `1, 0, …, 0`, so a digit two sits at a row `s + 1 + j`, and the
repository's position theorem reads row `s + 1 + j` of the power as row `j` of the constant.
LABEL: NEW bridge (`gst_navigation_position_universal` × `gst_navigation_decomposition`, ErdosTernary2.lean). -/
theorem op114_r5_witness_of_full_power (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0)
    (h : GSTNavigationWitness (4^(3^s * b))) : GSTNavigationWitness (gstNavigationConstant s b) := by
  obtain ⟨p, hd, hspace⟩ := h
  have hp : s + 1 ≤ p := by
    rcases Nat.lt_or_ge p (s + 1) with hlt | hge
    · exfalso
      rcases Nat.lt_or_ge p 1 with h0 | h1
      · have hp0 : p = 0 := by omega
        rw [hp0, op114_r5_row_zero s b] at hd
        exact absurd hd (by decide)
      · rw [op114_r5_digit_below s b p hs h1 (by omega)] at hd
        exact absurd hd (by decide)
    · exact hge
  obtain ⟨j, hj⟩ : ∃ j, s + 1 + j = p := ⟨p - (s + 1), by omega⟩
  have hboth := (gst_navigation_position_universal s b j hs hb hb3).1
  rw [hj] at hboth
  exact ⟨j, hboth ⟨hd, hspace⟩⟩

/-- **THE CLIMB'S HAPPY ROW IS A NAVIGATION WITNESS OF THE FULL POWER**: a digit two whose carry is zero or
three is exactly a digit two in NULL or GST+.  (The monolith reaches this only for `a > 500`, through the
ontological adapter, in `gst_power_two_wave_large`.)  LABEL: NEW (definitional). -/
theorem op114_r5_full_power_witness_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (a : Nat) (ha : 8 ≤ a) : GSTNavigationWitness (4^a) := by
  obtain ⟨p, _, ⟨hd, hC⟩⟩ := hClimb a ha
  rcases hC with h0 | h3
  · exact gstNavigationWitness_of_digit_carry_zero (4^a) p hd h0
  · exact gstNavigationWitness_of_digit_carry_three (4^a) p hd h3

/-- The climb pays the Navigation Constant `gstNavigationConstant s b` whenever the exponent `3 ^ s * b` is at
least eight.  LABEL: NEW (composition of the two theorems above). -/
theorem op114_r5_residual_witness_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) (hN : 8 ≤ 3^s * b) :
    GSTNavigationWitness (gstNavigationConstant s b) :=
  op114_r5_witness_of_full_power s b hs hb hb3
    (op114_r5_full_power_witness_of_climb hClimb (3^s * b) hN)

/-- `3 ^ k * m` is a multiple of three for `k ≥ 1`.  LABEL: NEW (arithmetic). -/
theorem op114_r5_pow_three_pow_div (k m : Nat) (hk : 1 ≤ k) : (3 : Nat) ^ k * m % 3 = 0 := by
  have hd : (3 : Nat) ∣ 3 ^ k := by
    simpa only [Nat.pow_one] using Nat.pow_dvd_pow 3 hk
  rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_mul, Nat.zero_mod]

/-- **THE CLIMB PAYS EVERY RESIDUAL NAVIGATION CONSTANT** — the conclusion of the monolith's witness theorem
`gst_navigation_witness_all_of_residual` (L6013), from the climb instead of the lift.  The one exponent below
eight (`s = 1`, `b = 2`) is the repository's own `b ≡ 2` branch.
LABEL: NEW (composition of the theorem above with `gst_navigation_constant_b2_witness`, ErdosTernary2.lean). -/
theorem op114_r5_residual_witness_all_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) →
      GSTNavigationWitness (gstNavigationConstant s b) := by
  intro s b hs hb hb3 hdomain
  have h3 : (3 : Nat) ≤ 3 ^ s := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_of_le (by decide : 1 < 3) hs
  by_cases hb2 : b = 2
  · subst hb2
    exact gst_navigation_constant_b2_witness s 2 hs hb (by decide)
  · apply op114_r5_residual_witness_of_climb hClimb s b hs hb hb3
    rcases hdomain with hs2 | hb1
    · have h9 : (9 : Nat) = 3 ^ 2 := by decide
      have h := Nat.pow_le_pow_of_le (by decide : 1 < 3) hs2
      rw [← h9] at h
      have := Nat.mul_le_mul h hb
      omega
    · have hb4 : 4 ≤ b := by omega
      have := Nat.mul_le_mul h3 hb4
      omega

/-- **THE CLIMB PAYS THE RESIDUAL NAVIGATION LIFT** (direct proof).  For every residual chart `(s, k, m)` the
climb hands a Navigation witness to the parent `gstNavigationConstant s (1 + 3 ^ k * m)` — its exponent is
`3 ^ s * (1 + 3 ^ k * m) ≥ 12` — with no condition on the origin and no child witness.  That is the statement
of `GSTResidualNavigationLift` (ErdosTernary2.lean L6004) with two of its hypotheses left unused.
LABEL: NEW PROOF of an arrow the repository also proves — `gst_prefix_one_navigation_lift` (L16904) ×
`gst_residual_navigation_lift_of_prefix_one` (L7924), through the creation master and the prefix-one
ontological escape; the proof here is direct (the theorem below restates that route). -/
theorem op114_r5_navigation_lift_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : GSTResidualNavigationLift := by
  intro s k m hs hk hm _ _ _
  have h3s : (3 : Nat) ≤ 3 ^ s := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_of_le (by decide : 1 < 3) hs
  have h3k : (3 : Nat) ≤ 3 ^ k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_of_le (by decide : 1 < 3) hk
  have hmul := Nat.mul_le_mul h3k hm
  have hb : 4 ≤ 1 + 3 ^ k * m := by omega
  have hN : 8 ≤ 3 ^ s * (1 + 3 ^ k * m) := by
    have := Nat.mul_le_mul h3s hb
    omega
  have hb3 : (1 + 3 ^ k * m) % 3 ≠ 0 := by
    rw [show (1 + 3 ^ k * m) % 3 = 1 by
      have h0 := op114_r5_pow_three_pow_div k m hk
      omega]
    decide
  exact op114_r5_residual_witness_of_climb hClimb s (1 + 3 ^ k * m) hs (by omega) hb3 hN

/-- **THE SAME ARROW BY THE MONOLITH'S OWN ROUTE.**  The climb gives the prefix-one lift (L16904, through the
four-power creation master and the prefix-one ontological escape), and the prefix-one lift gives the residual
lift (L7924).  LABEL: RESTATEMENT of `gst_residual_navigation_lift_of_prefix_one` applied to
`gst_prefix_one_navigation_lift` (ErdosTernary2.lean). -/
theorem op114_r5_navigation_lift_of_climb_via_prefix_one
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : GSTResidualNavigationLift :=
  gst_residual_navigation_lift_of_prefix_one (gst_prefix_one_navigation_lift hClimb)

/-- **(C) → (R): THE CLIMB IMPLIES RESIDUAL TERMINATION.**  The climb pays the residual Navigation lift
(theorem above); R2's explicit assembly `op114_r2_residual_termination_of_lift` turns the lift into the
repository's termination law (the parent prefix `c s % 3 ^ k` carries no Happy Gate below the shift `k` on the
residual boundary, so the parent witness sits at or beyond the shift, where the parent projection reads it as a
zero of the Ω∞ collision polynomial).
LABEL: NEW (composition with `op114_r2_residual_termination_of_lift`, R2TerminationExplicitLaw.lean). -/
theorem op114_r5_climb_to_termination
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    GSTResidualOmegaTermination :=
  op114_r2_residual_termination_of_lift (op114_r5_navigation_lift_of_climb hClimb)

/-- **(C) → (R) BY THE REPOSITORY'S OWN ROUTE ALONE**: L16904 → L7924 give the lift, R2 turns the lift into
residual termination.  No theorem of the direct proof is used, so the arrow does not depend on any new lemma.
LABEL: NEW (composition of three repository theorems; the same statement as `op114_r5_climb_to_termination`). -/
theorem op114_r5_climb_to_termination_via_prefix_one
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    GSTResidualOmegaTermination :=
  op114_r2_residual_termination_of_lift (op114_r5_navigation_lift_of_climb_via_prefix_one hClimb)

/-! ## §4 The climb (C) → the target → the terminal input (T) → the crown -/

/-- **(C) → EVERY `4 ^ a`, `5 ≤ a`, HAS A TERNARY DIGIT TWO** — the monolith's live climb crown, verbatim.
LABEL: RESTATEMENT of `erdos_ternary_2_even_universal` in ErdosTernary2.lean. -/
theorem op114_r5_even_universal_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (a : Nat) (ha : 5 ≤ a) :
    hasTernaryTwo (4^a) = true :=
  erdos_ternary_2_even_universal hClimb a ha

/-- **(C) → THE TARGET.**  LABEL: RESTATEMENT of `sz1_climb_to_target` in SZ1ResidualFaceLaw.lean. -/
theorem op114_r5_target_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : sz1Target :=
  sz1_climb_to_target hClimb

/-- **(C) → (R) → THE TARGET**: the second route from the climb to the target, through residual termination.
LABEL: NEW (composition of `op114_r5_climb_to_termination` with `d4_target_of_termination`). -/
theorem op114_r5_target_of_climb_via_termination
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : sz1Target :=
  d4_target_of_termination (op114_r5_climb_to_termination hClimb)

/-- **(C) → (T).**  The climb gives the target (SZ1), and the target is the terminal input (§1).
LABEL: NEW (`sz1_climb_to_target` × `sz1_tailF_iff_target`; the root file GSTTailFProof.lean states the same
arrow as `hTailF`). -/
theorem op114_r5_tailF_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  sz1_tailF_iff_target.2 (sz1_climb_to_target hClimb)

/-- **(C) → THE CROWN**, through the terminal input and the monolith's live crown.  LABEL: NEW (composition; the
root file GSTClimbTruthValue.lean states the same arrow as `erdos_ternary_full_of_climb`). -/
theorem op114_r5_crown_of_climb
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false :=
  erdos_ternary_2_universal_of_tailF (op114_r5_tailF_of_climb hClimb)

/-! ## §5 The map as theorems: the arrows, their contrapositives, and the form of the open converses -/

/-- **THE CLIMB PAYS EVERYTHING RESIDUAL TERMINATION PAYS**: the residual Navigation lift, residual termination,
the target, the terminal input and the crown.  LABEL: NEW (conjunction of §3–§4). -/
theorem op114_r5_climb_pays_all
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    GSTResidualNavigationLift ∧ GSTResidualOmegaTermination ∧ sz1Target ∧
      GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ∧
      (∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false) :=
  ⟨op114_r5_navigation_lift_of_climb hClimb, op114_r5_climb_to_termination hClimb,
   op114_r5_target_of_climb hClimb, op114_r5_tailF_of_climb hClimb, op114_r5_crown_of_climb hClimb⟩

/-- **THE MAP OF INPUTS**, as one statement: each of the three inputs implies the crown; residual termination and
the climb each imply the target and the terminal input; the climb implies residual termination; the terminal
input IS the target.  LABEL: NEW (conjunction of §1–§4). -/
theorem op114_r5_input_map :
    (GSTResidualOmegaTermination → sz1Target) ∧
      (GSTResidualOmegaTermination → GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) ∧
      (GSTInfiniteFourPowerNavigation.four_power_happy_climb → GSTResidualOmegaTermination) ∧
      (GSTInfiniteFourPowerNavigation.four_power_happy_climb → sz1Target) ∧
      (GSTInfiniteFourPowerNavigation.four_power_happy_climb →
        GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) ∧
      (GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ↔ sz1Target) ∧
      (GSTResidualOmegaTermination → ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false) ∧
      (GSTInfiniteFourPowerNavigation.four_power_happy_climb → ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false) ∧
      (GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF → ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false) :=
  ⟨op114_r5_target_of_termination, op114_r5_tailF_of_termination, op114_r5_climb_to_termination,
   op114_r5_target_of_climb, op114_r5_tailF_of_climb, op114_r5_tailF_iff_target,
   op114_r5_crown_of_termination, op114_r5_crown_of_climb, op114_r5_tailF_to_crown⟩

/-- **¬(R) → ¬(C)**: a failure of residual termination refutes the climb (the contrapositive of §3).
LABEL: NEW (logic). -/
theorem op114_r5_no_climb_of_no_termination
    (h : ¬ GSTResidualOmegaTermination) :
    ¬ GSTInfiniteFourPowerNavigation.four_power_happy_climb :=
  fun hClimb => h (op114_r5_climb_to_termination hClimb)

/-- **¬TARGET → ¬(R)**: a counterexample to the target refutes residual termination.
LABEL: NEW (contrapositive of `d4_target_of_termination`). -/
theorem op114_r5_no_termination_of_no_target (h : ¬ sz1Target) : ¬ GSTResidualOmegaTermination :=
  fun hT => h (d4_target_of_termination hT)

/-- **¬TARGET → ¬(C)**: a counterexample to the target refutes the climb.
LABEL: NEW (contrapositive of `sz1_climb_to_target`). -/
theorem op114_r5_no_climb_of_no_target
    (h : ¬ sz1Target) : ¬ GSTInfiniteFourPowerNavigation.four_power_happy_climb :=
  fun hClimb => h (sz1_climb_to_target hClimb)

/-- **¬(T) ⟺ ¬TARGET**: the failure of the terminal input is a counterexample to the target.
LABEL: NEW (logic × `sz1_tailF_iff_target`). -/
theorem op114_r5_not_tailF_iff_not_target :
    ¬ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ↔ ¬ sz1Target :=
  ⟨fun h hT => h (sz1_tailF_iff_target.2 hT), fun h hTailF => h (sz1_tailF_iff_target.1 hTailF)⟩

/-- **THE OPEN CONVERSES IN NORMAL FORM.**  Since the terminal input IS the target, "does the terminal input
imply (R)?" is exactly "does the target imply (R)?", and the same for (C).  The three unproved arrows from the
terminal input and from the target are therefore TWO questions: `sz1Target → GSTResidualOmegaTermination` and
`sz1Target → four_power_happy_climb`.  LABEL: NEW (logic × `sz1_tailF_iff_target`). -/
theorem op114_r5_converse_normalization :
    ((GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF → GSTResidualOmegaTermination) ↔
        (sz1Target → GSTResidualOmegaTermination)) ∧
      ((GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF →
          GSTInfiniteFourPowerNavigation.four_power_happy_climb) ↔
        (sz1Target → GSTInfiniteFourPowerNavigation.four_power_happy_climb)) :=
  ⟨⟨fun h hT => h (sz1_tailF_iff_target.2 hT), fun h hTailF => h (sz1_tailF_iff_target.1 hTailF)⟩,
   ⟨fun h hT => h (sz1_tailF_iff_target.2 hT), fun h hTailF => h (sz1_tailF_iff_target.1 hTailF)⟩⟩

/-! ### NOT THEOREMS of this file (open; listed so that nothing is rounded up)
Three arrows among the inputs are not proved here and are not implied by any law of the repository:
  target → (R)   [equivalently (T) → (R), by `op114_r5_converse_normalization`].  The missing link is a
                 CONVERSE FORCING: from a digit two of `4 ^ (3 ^ s * (1 + 3 ^ k * m))` (any carry) to a Happy
                 Gate of the residual parent `gstNavigationConstant s (1 + 3 ^ k * m)` at a row ≥ k.  The
                 repository's forcing is one-way (a quiet power forces a complete-bad Ω∞ orbit); the lift of §3
                 runs from a HAPPY row, which the target does not provide.
  target → (C)   [equivalently (T) → (C)].  The missing link: a digit two of `4 ^ K` (`K ≥ 8`) at a row ≥ 3
                 whose carry is zero or three.  The climb is the PAIR demand; the target asks only for the digit.
  (R) → (C).     The missing link: on every exponent `K ≥ 8` (not only the residual ones `3 ^ s * (1 + 3 ^ k * m)`
                 reached by the lift), a Happy Gate at a row ≥ 3.
The inputs (R), (C), (T) and the target remain open. -/

/-! ## Axiom audit (every public theorem) -/
#print axioms op114_r5_tailF_iff_target
#print axioms op114_r5_target_of_tailF
#print axioms op114_r5_target_to_crown
#print axioms op114_r5_tailF_to_crown
#print axioms op114_r5_target_of_termination
#print axioms op114_r5_tailF_of_termination
#print axioms op114_r5_crown_of_termination
#print axioms op114_r5_row_zero
#print axioms op114_r5_digit_below
#print axioms op114_r5_witness_of_full_power
#print axioms op114_r5_full_power_witness_of_climb
#print axioms op114_r5_residual_witness_of_climb
#print axioms op114_r5_pow_three_pow_div
#print axioms op114_r5_residual_witness_all_of_climb
#print axioms op114_r5_navigation_lift_of_climb
#print axioms op114_r5_navigation_lift_of_climb_via_prefix_one
#print axioms op114_r5_climb_to_termination
#print axioms op114_r5_climb_to_termination_via_prefix_one
#print axioms op114_r5_even_universal_of_climb
#print axioms op114_r5_target_of_climb
#print axioms op114_r5_target_of_climb_via_termination
#print axioms op114_r5_tailF_of_climb
#print axioms op114_r5_crown_of_climb
#print axioms op114_r5_climb_pays_all
#print axioms op114_r5_input_map
#print axioms op114_r5_no_climb_of_no_termination
#print axioms op114_r5_no_termination_of_no_target
#print axioms op114_r5_no_climb_of_no_target
#print axioms op114_r5_not_tailF_iff_not_target
#print axioms op114_r5_converse_normalization
