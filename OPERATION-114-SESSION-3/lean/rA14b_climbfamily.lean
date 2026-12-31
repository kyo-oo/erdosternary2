/-
rA14b_climbfamily.lean — SELECTOR ROUND r14b — THE RECEIPT MODULE AND THE CLIMB FAMILY OF THE MONOLITH
IN CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`, `r1c_tree_gate`,
`r1d_statement`, `r3a_descent`, `r4d_element`, `r5b_order`, `r7a_generator`, `r8c_omegatail`,
`r9c_separation`, `r10b_rider`, `rA10a_climb`; every imported module sorts before this file).  No
placeholders, no new axioms, no kernel-bypass tactics, no `exponentiation.threshold` option (the
kernel evaluations below form `4 ^ K` for K ≤ 174, `e 4 = (4 ^ 81 − 1) / 3 ^ 5` and `3 ^ p` for
p ≤ 13 only).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The monolith's `lteCoeff v` is the stabilised unit `e v` of spine.lean (`R8C.lteCoeff_eq`), its
`omegaCutWord` is `R8C.omegaCutWord`, its `four_power_happy_climb` is `R10A.Climb`, its `the_act` is
`R10A.EvenLoud`, its `four_power_omega_shadow_wave_tailF` is `R8C.TailF`.

This file ports `GSTShadowGapReceipt.lean` completely and the theorems of `GSTClimbInfiniteFamily.lean`
that the lane's tools support.

  Part 0 — the receipt (`GSTShadowGapReceipt.lean`, all eight declarations):
    `comparator_of_even_digit_two`, `even_digit_two_of_comparator`, `comparator_iff_even_digit_two`,
    `climb_route`, `climb_even_route`, `EternallyShadowed`, `eternally_shadowed_iff_no_digit_two`,
    `THE_REMAINING_CONTENT`, with its agreement with the lane: `remaining_content_iff_gate`
    (the monolith's statement is `R1D.Gate`), `remaining_content_iff_r9c`,
    `eternally_shadowed_iff_shadow` (the lane's `R4D.Shadow`), `eternally_shadowed_iff_r9c`.
  Part 1 — the Cantorian core (§4 of the monolith): `CantorianPower`, `eternally_shadowed_iff_cantorian`
    (through `d 0 (4 ^ K) = 1`), `cantorian_iff_shadow`, `pow4_mod3`, `noTernaryTwo_of_forall_digit`,
    `cantorian_no_two`, `the_act_iff_no_cantorian`, `hTailF_of_no_cantorian`, the paid memberships
    `cantorian_zero`, `cantorian_one`, `cantorian_four`, the non-memberships `not_cantorian_two`,
    `not_cantorian_three`, `not_cantorian_five`, `not_cantorian_six`, `not_cantorian_seven`,
    `cantorian_survivors_below_eight`, and the set forms with the lane (`cantorian_below_three_pow`,
    `cantorian_set_iff_erdos`).
  Part 2 — the infinite climb family (§1): `front_law`, `pair_law`, `wave3_deep_member`,
    `climb_member_of_wave3_deep`, `member_eighteen`, `climb_witness_eighteen`, `pow_ge_self`,
    `wave3_deep_unbounded`.
  Part 3 — the prefaced read (§2): `prefaced_window_law`, `prefaced_window_full`,
    `prefaced_window_sliced`, `every_row_is_read`.
  Part 4 — the cascade (§3): `digit3_one_of_mod9`, `digit3_one_of_preface`, `dust_row_two`,
    `dust_row_three`, `dust_row_four_one`, `dust_row_four_four`, `dust_fire_row_two`,
    `dust_fire_row_three`, `dust_fire_row_four`, `no22_of_digit_two`, `no22_of_cascade`.
  Part 5 — the completed read, assembled (§5): `the_completed_read_receipt`.
  Part 6 — the never-firing tower (§6): `omegaCutWord_one`, `digit3_eq_mod_slice`,
    `digit3_of_top_third`, `digit3_of_mid_range`, `NeverFiringTower`, `omega_geo_mod3`,
    `omega_cut_word_mod3`, `omega_cut_word_cube_lift_exact`, `omega_cut_word_lift_one`,
    `hwin_of_never_firing`, `hdust_of_never_firing`, `omega_window_dodge_escalates`,
    `omega_dust_shape_middle_third`, `never_firing_diagonal_all_ones`, `mod_slice_up`,
    `mul_congr_mod`, `add_congr_mod`.
  Part 7 — the six-point pin and the extermination (§7): `e_stable`, `never_firing_level5_pin`,
    `pin_of_113`, `pin_of_113'`, `lteCoeff_one`, `lteCoeff_four_mod`, `four_pow_174_mod`,
    `four_pow_129_mod`, `never_firing_fire_front`, `never_firing_fire_frozen`,
    `never_firing_fire_deepA`, `never_firing_fire_deepB`, `tower_dust_empty`.
  Part 8 — the tower dust receipt (§8): `the_tower_dust_is_empty_receipt`.

All 62 declarations of `GSTClimbInfiniteFamily.lean` are ported (the three definitions with the
monolith's bodies, the 59 theorems with the monolith's statements in the lane's vocabulary: `digit3`
is `d`, `lteCoeff` is `e`, `omegaCutWord` is `R8C.omegaCutWord`, `the_act` is `R10A.EvenLoud`, the
residual input is `R8C.TailF`, the climb is `R10A.Climb`).  No statement needed a corrected form.
The conditional theorems keep their hypothesis, as in the monolith: `climb_route` and
`climb_even_route` assume the climb `R10A.Climb`, `hTailF_of_no_cantorian` assumes that no
exponent from 8 on is Cantorian, and the tower theorems assume a never-firing tower
`NeverFiringTower core` (`hwin_of_never_firing`, `hdust_of_never_firing`,
`never_firing_diagonal_all_ones`, `never_firing_level5_pin`, the four `never_firing_fire_*`) or the
window and dust conditions that it yields (`omega_window_dodge_escalates`,
`omega_dust_shape_middle_third`); none of these hypotheses is proved on the lane.
The monolith's auxiliary inputs that the file imports are replaced by the lane's theorems
(`R8C.cut_digits`, `R8C.cut_word_linear`, `R8C.window_two`, `R9C.mod_pow_split`, `R10B.e_stab`,
`R5B.e_mod_nine`) or proved here (`front_law`, `omega_cut_word_mod3`, the cube lift, the +1 lift
law, the escalation law, the dust shape, `e_stable`).

Every statement was checked with exact integer arithmetic (`../scripts/r14b_check.py`, `python3 -I`):
on all exponents below 3 ^ 12 for the statements over one exponent (the digits of 4 ^ m are read
through its residue modulo 3 ^ 38, which exhibits a digit 2 for every m < 3 ^ 12 outside {0, 1, 4},
the largest kill column being 36), on all tuples below 3 ^ 12 or on the displayed samples for the
statements with several parameters; 9 666 431 MATCH, 0 MISMATCH.  The theorems whose hypothesis is
a never-firing tower (or the climb) are implications whose hypothesis has no instance below 3 ^ 12
(every three-free core below 3 ^ 12 has a firing sheet among its first five); their conclusions
were checked on the instances of the antecedents their proofs use.
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1c_tree_gate
import r1d_statement
import r3a_descent
import r4d_element
import r5b_order
import r7a_generator
import r8c_omegatail
import r9c_separation
import r10b_rider
import rA10a_climb

set_option maxHeartbeats 4000000

namespace R14B

/-! ### Part 0 — the receipt module of the monolith -/

/-- The comparator statement implies the bare even digit-two statement: every `4 ^ m` with `m ≥ 5`
owns a ternary digit two (the monolith's `comparator_of_even_digit_two`). -/
theorem comparator_of_even_digit_two
    (h : ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2) :
    ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn
  refine R1D.erdos_ternary_2_of_gate ?_ n hn
  intro K hK hq
  obtain ⟨p, hp⟩ := h K hK
  exact R1D.loud_of_digit hp hq

/-- The bare even digit-two statement implies the comparator statement: the odd rows are loud and
the even rows are the powers of four, `2 ^ (2 * m) = 4 ^ m` (the monolith's
`even_digit_two_of_comparator`). -/
theorem even_digit_two_of_comparator (h : ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false) :
    ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2 := by
  intro m hm
  have hn := h (2 * m) (by omega)
  rw [R1D.two_pow_two_mul m] at hn
  exact (R1D.noTernaryTwo_false_iff (4 ^ m)).mp hn

/-- **THE EQUIVALENCE** (the monolith's `comparator_iff_even_digit_two`): the comparator statement
and the bare even digit-two statement are one object.  The statement is the lane's
`R9C.comparator_iff_even_digit_two`. -/
theorem comparator_iff_even_digit_two :
    (∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false) ↔
    (∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2) :=
  ⟨even_digit_two_of_comparator, comparator_of_even_digit_two⟩

/-- **THE CLIMB ROUTE** (the monolith's `climb_route`): the climb `R10A.Climb` (the monolith's
`four_power_happy_climb`) delivers the comparator statement. -/
theorem climb_route (htail : R10A.Climb) : ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false :=
  R10A.erdos_ternary_2_of_climb htail

/-- The climb route also delivers the bare even statement directly (the monolith's
`climb_even_route`). -/
theorem climb_even_route (htail : R10A.Climb) : ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2 :=
  fun m hm => R1D.exists_digit_of_not_quiet (4 ^ m) (R10A.gate_of_climb htail m hm)

/-- An exponent is **eternally shadowed** when its window is clean at every scale — no ternary digit
two anywhere in `4 ^ m` (the monolith's `EternallyShadowed`, verbatim). -/
def EternallyShadowed (m : Nat) : Prop :=
  ∀ L p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2

/-- An exponent is eternally shadowed exactly when no digit of its power is two (the monolith's
`eternally_shadowed_iff_no_digit_two`). -/
theorem eternally_shadowed_iff_no_digit_two (m : Nat) :
    EternallyShadowed m ↔ (∀ p : Nat, d p (4 ^ m) ≠ 2) := by
  constructor
  · intro h p
    exact h p p (by omega)
  · intro h L p _
    exact h p

/-- **THE REMAINING CONTENT** (the monolith's `THE_REMAINING_CONTENT`): the comparator statement is
equivalent to the statement that no exponent `m ≥ 5` is eternally shadowed. -/
theorem THE_REMAINING_CONTENT :
    (∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false) ↔
    (∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m) := by
  rw [comparator_iff_even_digit_two]
  constructor
  · intro h m hm hshadow
    obtain ⟨p, hp⟩ := h m hm
    exact (eternally_shadowed_iff_no_digit_two m).mp hshadow p hp
  · intro h m hm
    apply Classical.byContradiction
    intro hc
    exact h m hm ((eternally_shadowed_iff_no_digit_two m).mpr (fun p hp => hc ⟨p, hp⟩))

/-- The remaining content is the gate `R1D.Gate` (the lane's `R9C.remaining_content_iff_gate`). -/
theorem remaining_content_iff_gate : (∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m) ↔ R1D.Gate := by
  constructor
  · intro h K hK hq
    exact h K hK ((eternally_shadowed_iff_no_digit_two K).mpr hq)
  · intro h m hm hsh
    exact h m hm ((eternally_shadowed_iff_no_digit_two m).mp hsh)

/-- The remaining content is the lane's `R9C.RemainingContent` (the two definitions of an eternally
shadowed exponent are the same expression). -/
theorem remaining_content_iff_r9c :
    (∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m) ↔ R9C.RemainingContent := Iff.rfl

/-- The eternally shadowed exponents of the monolith are the eternal shadows of the lane
(`R4D.Shadow m` is `quiet (4 ^ m)`). -/
theorem eternally_shadowed_iff_shadow (m : Nat) : EternallyShadowed m ↔ R4D.Shadow m := by
  rw [eternally_shadowed_iff_no_digit_two]
  exact Iff.rfl

/-- The eternally shadowed exponents of the monolith are those of `r9c_separation.lean`. -/
theorem eternally_shadowed_iff_r9c (m : Nat) : EternallyShadowed m ↔ R9C.EternallyShadowed m :=
  Iff.rfl

/-! ### Part 1 — the Cantorian core -/

/-- **THE CANTORIAN CORE** (the monolith's `CantorianPower`): an exponent whose power of four carries
no ternary digit two at any row from one upward. -/
def CantorianPower (K : Nat) : Prop :=
  ∀ p : Nat, 1 ≤ p → d p (4 ^ K) ≠ 2

/-- THE BRIDGE.  An exponent is eternally shadowed exactly when it is Cantorian: row zero of every
power of four is one, so the two conditions differ on row zero only. -/
theorem eternally_shadowed_iff_cantorian (m : Nat) : EternallyShadowed m ↔ CantorianPower m := by
  rw [eternally_shadowed_iff_no_digit_two]
  constructor
  · intro h p _
    exact h p
  · intro h p
    rcases Nat.lt_or_ge p 1 with hp | hp
    · rw [show p = 0 from by omega, digit_zero_pow4 m]
      decide
    · exact h p hp

/-- THE IDENTIFICATION WITH THE LANE.  The Cantorian powers are the shadows of `r4d_element.lean`. -/
theorem cantorian_iff_shadow (K : Nat) : CantorianPower K ↔ R4D.Shadow K :=
  (eternally_shadowed_iff_cantorian K).symm.trans (eternally_shadowed_iff_shadow K)

/-- Every power of four is one modulo three (the monolith's `pow4_mod3`). -/
theorem pow4_mod3 (K : Nat) : 4 ^ K % 3 = 1 := pow4_mod_three K

/-- All-digits-clean numbers pass `noTernaryTwo` (the monolith's `noTernaryTwo_of_forall_digit`). -/
theorem noTernaryTwo_of_forall_digit (n : Nat) (h : ∀ p : Nat, n / 3 ^ p % 3 ≠ 2) :
    R1D.noTernaryTwo n = true := (R1D.quiet_iff_no_two n).mp h

/-- Cantorian powers pass `noTernaryTwo`: the core is exactly the set of clean powers (the monolith's
`cantorian_no_two`). -/
theorem cantorian_no_two (K : Nat) (h : CantorianPower K) : R1D.noTernaryTwo (4 ^ K) = true := by
  apply (R1D.quiet_iff_no_two (4 ^ K)).mp
  intro p
  rcases Nat.lt_or_ge p 1 with hp | hp
  · rw [show p = 0 from by omega, digit_zero_pow4 K]
    decide
  · exact h p hp

/-- **THE COLLAPSE** (the monolith's `the_act_iff_no_cantorian`): the even-exponent statement
`R10A.EvenLoud` (the monolith's `the_act`) holds exactly when no exponent from eight on is a
Cantorian power. -/
theorem the_act_iff_no_cantorian : R10A.EvenLoud ↔ ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K := by
  constructor
  · intro hAct hnc
    obtain ⟨K, hK8, hCant⟩ := hnc
    obtain ⟨p, hp⟩ := hAct K hK8
    have hfalse : R1D.noTernaryTwo (4 ^ K) = false := (R1D.noTernaryTwo_false_iff (4 ^ K)).mpr ⟨p, hp⟩
    rw [cantorian_no_two K hCant] at hfalse
    exact Bool.noConfusion hfalse
  · intro hnc K hK8
    by_cases hCant : CantorianPower K
    · exact absurd ⟨K, hK8, hCant⟩ hnc
    · apply R1D.exists_digit_of_not_quiet (4 ^ K)
      intro hq
      exact hCant (fun p _ => hq p)

/-- **THE FINAL SOCKET** (the monolith's `hTailF_of_no_cantorian`): no Cantorian exponent from eight
on implies the monolith's residual input `R8C.TailF`. -/
theorem hTailF_of_no_cantorian (h : ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) : R8C.TailF :=
  R10A.even_iff_tailF.mp ((the_act_iff_no_cantorian.mpr h))

/-- `K = 0` is Cantorian: `4 ^ 0 = 1` has no trits at all above row zero (the monolith's
`cantorian_zero`). -/
theorem cantorian_zero : CantorianPower 0 := by
  intro p hp
  rw [Nat.pow_zero]
  have h1 : 1 < 3 ^ p := by
    have h3 : 3 ^ 1 ≤ 3 ^ p := R1A.three_pow_le (by omega)
    have h31 : (3 : Nat) ^ 1 = 3 := by decide
    omega
  rw [R1A.digit_zero_of_lt h1]
  decide

/-- `K = 1` is Cantorian: `4 = 11₃` (the monolith's `cantorian_one`). -/
theorem cantorian_one : CantorianPower 1 := by
  intro p hp
  have h4 : (4 : Nat) ^ 1 = 4 := by decide
  rw [h4]
  rcases Nat.lt_or_ge p 2 with h2 | h2
  · have hp1 : p = 1 := by omega
    subst hp1
    decide
  · have h9 : 4 < 3 ^ p := by
      have h3 : 3 ^ 2 ≤ 3 ^ p := R1A.three_pow_le (by omega)
      have h32 : (3 : Nat) ^ 2 = 9 := by decide
      omega
    rw [R1A.digit_zero_of_lt h9]
    decide

/-- `K = 4` is Cantorian: `256 = 100111₃` (the monolith's `cantorian_four`).  The five rows 1..5
are evaluated by the kernel on the closed number; from row six on the power is below the modulus. -/
theorem cantorian_four : CantorianPower 4 := by
  intro p hp
  have h256 : (4 : Nat) ^ 4 = 256 := by decide
  rw [h256]
  have hlow : ∀ q : Nat, q < 6 → d q 256 ≠ 2 := by decide
  rcases Nat.lt_or_ge p 6 with h6 | h6
  · exact hlow p h6
  · have h729 : 256 < 3 ^ p := by
      have h3 : 3 ^ 6 ≤ 3 ^ p := R1A.three_pow_le (by omega)
      have h36 : (3 : Nat) ^ 6 = 729 := by decide
      omega
    rw [R1A.digit_zero_of_lt h729]
    decide

/-- `K = 2` is not Cantorian: `16 = 121₃` fires at row one (the monolith's `not_cantorian_two`). -/
theorem not_cantorian_two : ¬ CantorianPower 2 := by
  intro h
  exact h 1 (by omega) (by decide)

/-- `K = 3` is not Cantorian: `64 = 2101₃` fires at row three (the monolith's `not_cantorian_three`). -/
theorem not_cantorian_three : ¬ CantorianPower 3 := by
  intro h
  exact h 3 (by omega) (by decide)

/-- `K = 5` is not Cantorian: `1024 = 1101221₃` fires at row two (the monolith's
`not_cantorian_five`). -/
theorem not_cantorian_five : ¬ CantorianPower 5 := by
  intro h
  exact h 2 (by omega) (by decide)

/-- `K = 6` is not Cantorian: `4096 = 12121201₃` fires at row two (the monolith's
`not_cantorian_six`). -/
theorem not_cantorian_six : ¬ CantorianPower 6 := by
  intro h
  exact h 2 (by omega) (by decide)

/-- `K = 7` is not Cantorian: `16384 = 211110211₃` fires at row eight (the monolith's
`not_cantorian_seven`). -/
theorem not_cantorian_seven : ¬ CantorianPower 7 := by
  intro h
  exact h 8 (by omega) (by decide)

/-- **THE CORE BELOW THE FLOOR** (the monolith's `cantorian_survivors_below_eight`): the Cantorian
powers below eight are exactly the three paid exponents `0, 1, 4`. -/
theorem cantorian_survivors_below_eight :
    CantorianPower 0 ∧ CantorianPower 1 ∧ CantorianPower 4 ∧
      ¬ CantorianPower 2 ∧ ¬ CantorianPower 3 ∧ ¬ CantorianPower 5 ∧
      ¬ CantorianPower 6 ∧ ¬ CantorianPower 7 :=
  ⟨cantorian_zero, cantorian_one, cantorian_four,
    not_cantorian_two, not_cantorian_three, not_cantorian_five,
    not_cantorian_six, not_cantorian_seven⟩

/-- THE CANTORIAN POWERS BELOW 3 ^ 7 (with the lane's `R4D.shadow_below_three_pow`): the Cantorian
exponents below 2187 are exactly 0, 1 and 4. -/
theorem cantorian_below_three_pow : ∀ m, m < 2187 → (CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
  fun m hm => (cantorian_iff_shadow m).trans (R4D.shadow_below_three_pow m hm)

/-- THE SET FORM (with the lane's `R4D.shadow_set_iff_exhibited`): the Erdős ternary-2 statement
for powers of two holds exactly when the Cantorian powers are precisely 0, 1 and 4. -/
theorem cantorian_set_iff_erdos :
    (∀ m, CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) ↔ R1D.ErdosTernary2 := by
  rw [← R4D.shadow_set_iff_exhibited]
  constructor
  · intro h m
    exact (cantorian_iff_shadow m).symm.trans (h m)
  · intro h m
    exact (cantorian_iff_shadow m).trans (h m)

/-! ### Part 2 — the infinite climb family -/

/-- THE FRONT LAW (the monolith's `GSTTheAct.front_law`).  At the cut `v`, row `v + 1` of
`4 ^ (3 ^ v * a)` is `a % 3`: from column `v + 1` upward the power reads the reduced exponent
through the cut word, whose first trit is `a` times the unit `e v ≡ 1 (mod 3)`. -/
theorem front_law (v a : Nat) : d (v + 1) (4 ^ (3 ^ v * a)) = a % 3 := by
  have h := R8C.cut_digits v a 0
  rw [Nat.add_zero] at h
  obtain ⟨t, ht⟩ := R8C.cut_word_linear v a
  have hp : 3 ^ (v + 1) * t = 3 * (3 ^ v * t) := by rw [Nat.pow_succ]; nring
  rw [h, ht, R1D.d_zero, hp, Nat.add_mul_mod_self_left, Nat.mul_mod, e_mod_three, Nat.one_mul,
    Nat.mod_mod]

/-- **THE PAIR LAW** (the monolith's `pair_law`).  At a cut `1 ≤ v` with `K = 3 ^ v * u`, both
consecutive powers `4 ^ K` and `4 ^ (K + 1)` carry the digit `u % 3` at row `v + 1`: the x4-carry
at the cut is zero because `4 ^ K ≡ 1` modulo `3 ^ (v + 1)` and `4 < 3 ^ (v + 1)`. -/
theorem pair_law (K v u : Nat) (hv : 1 ≤ v) (hK : K = 3 ^ v * u) :
    d (v + 1) (4 ^ K) = u % 3 ∧ d (v + 1) (4 ^ (K + 1)) = u % 3 := by
  subst hK
  refine ⟨front_law v u, ?_⟩
  have hnext : 4 ^ (3 ^ v * u + 1) = 4 * 4 ^ (3 ^ v * u) := by
    rw [Nat.pow_add_one, Nat.mul_comm (4 ^ (3 ^ v * u)) 4]
  have hmod : 4 ^ (3 ^ v * u) % 3 ^ (v + 1) = 1 := by
    have h := R1A.roof_mod 0 u v
    rw [Nat.zero_add, Nat.pow_zero, Nat.mod_eq_of_lt (R5B.three_pow_succ_gt_one v)] at h
    exact h
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hle : 3 ^ 2 ≤ 3 ^ (v + 1) := R1A.three_pow_le (by omega)
  have hcarry : R10A.carry4 (4 ^ (3 ^ v * u)) (v + 1) = 0 := by
    unfold R10A.carry4
    rw [hmod, Nat.mul_one]
    exact Nat.div_eq_of_lt (by omega)
  rw [hnext, R10A.digit_mul_four_carry, hcarry, front_law v u, Nat.zero_add, Nat.mod_mod]

/-- Membership in the deep third-wave family (the monolith's `wave3_deep_member`): the exponent's
lowest nonzero ternary trit equals `2` at scale at least two. -/
def wave3_deep_member (K : Nat) : Prop :=
  ∃ v u : Nat, 2 ≤ v ∧ K = 3 ^ v * u ∧ u % 3 = 2

/-- **THE INFINITE CLIMB FAMILY** (the monolith's `climb_member_of_wave3_deep`).  Every deep-scale
member owns its Happy row at `v + 1`: digit two shared by `4 ^ K` and `4 ^ (K + 1)`, hence with
x4-carry zero. -/
theorem climb_member_of_wave3_deep (K : Nat) (h : wave3_deep_member K) :
    ∃ p : Nat, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K)) := by
  obtain ⟨v, u, hv, hK, htrit⟩ := h
  have hpair := pair_law K v u (by omega) hK
  rw [htrit] at hpair
  have hnext : 4 ^ (K + 1) = 4 * 4 ^ K := by
    rw [Nat.pow_add_one, Nat.mul_comm (4 ^ K) 4]
  refine ⟨v + 1, by omega, ?_⟩
  rw [R10A.happy_iff_shared_digit]
  exact ⟨hpair.1, by rw [← hnext]; exact hpair.2⟩

/-- `18 = 3 ^ 2 * 2` is a member: the family's first member beyond the old witnesses `8, 9, 10`
(the monolith's `member_eighteen`). -/
theorem member_eighteen : wave3_deep_member 18 := by
  show ∃ v u : Nat, 2 ≤ v ∧ 18 = 3 ^ v * u ∧ u % 3 = 2
  exact ⟨2, 2, by omega, by decide, by decide⟩

/-- The climb's Happy row at `K = 18`, delivered by the family law (the monolith's
`climb_witness_eighteen`): row `3`, digit two, x4-carry zero. -/
theorem climb_witness_eighteen :
    ∃ p : Nat, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ 18) p) (d p (4 ^ 18)) :=
  climb_member_of_wave3_deep 18 member_eighteen

/-- A scale law: every natural number is at most its own power of three (the monolith's
`pow_ge_self`). -/
theorem pow_ge_self : ∀ k : Nat, k ≤ 3 ^ k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
      have hpos := three_pow_pos k
      have hp : 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k := by rw [Nat.pow_succ]; nring
      omega

/-- **THE FAMILY IS UNBOUNDED** (the monolith's `wave3_deep_unbounded`).  For every `N` there is a
member `K ≥ N`, namely `2 * 3 ^ (N + 2)`. -/
theorem wave3_deep_unbounded : ∀ N : Nat, ∃ K : Nat, N ≤ K ∧ wave3_deep_member K := by
  intro N
  have hge : N + 2 ≤ 3 ^ (N + 2) := pow_ge_self (N + 2)
  refine ⟨2 * 3 ^ (N + 2), by omega, ?_⟩
  show ∃ v u : Nat, 2 ≤ v ∧ 2 * 3 ^ (N + 2) = 3 ^ v * u ∧ u % 3 = 2
  exact ⟨N + 2, 2, by omega, by rw [Nat.mul_comm 2 (3 ^ (N + 2))], by decide⟩

/-! ### Part 3 — the prefaced read: the completion of the diagonal window law -/

/-- **THE PREFACED WINDOW LAW** (the monolith's `prefaced_window_law`).  For every cut `v`, every
core `u` and every remainder `r < 3 ^ v`, the digit of `4 ^ (3 ^ v * u + r)` at row `v + 1 + j`
(any `j ≤ v`) is the digit at that row of the explicit prefaced object
`4 ^ r + 3 ^ (v + 1) * (4 ^ r * e v * u)`: the two numbers differ by a multiple of `3 ^ (2 v + 2)`,
and `v + 1 + j + 1 ≤ 2 v + 2`. -/
theorem prefaced_window_law (v u r j : Nat) (_hr : r < 3 ^ v) (hj : j ≤ v) :
    d (v + 1 + j) (4 ^ (3 ^ v * u + r)) =
      d (v + 1 + j) (4 ^ r + 3 ^ (v + 1) * (4 ^ r * e v * u)) := by
  obtain ⟨c, hc⟩ := four_pow_K_decomp r u v
  rw [show 4 ^ r * u * e v = 4 ^ r * e v * u from by nring] at hc
  have hpow : 4 ^ (3 ^ v * u + r) = 4 ^ (r + 3 ^ v * u) := by rw [Nat.add_comm (3 ^ v * u) r]
  rw [hpow, hc]
  apply digit_eq_of_mod (k := 2 * v + 2) (p := v + 1 + j) (by omega)
  rw [Nat.add_mul_mod_self_left]

/-- **THE PREFACED READ, SLICED AT EVERY REMAINDER** (the monolith's `prefaced_window_full`).  Rows
`v + 1 .. 2 v + 1` of `4 ^ (3 ^ v * u + r)` are the trits `0 .. v` of the sliced object
`4 ^ r / 3 ^ (v + 1) + 4 ^ r * e v * u`: the frozen diagonal plus the preface quotient. -/
theorem prefaced_window_full (v u r j : Nat) (hr : r < 3 ^ v) (hj : j ≤ v) :
    d (v + 1 + j) (4 ^ (3 ^ v * u + r)) = d j (4 ^ r / 3 ^ (v + 1) + 4 ^ r * e v * u) := by
  have hlaw := prefaced_window_law v u r j hr hj
  have hpow : 0 < 3 ^ (v + 1) := three_pow_pos (v + 1)
  have hmod : 4 ^ r % 3 ^ (v + 1) < 3 ^ (v + 1) := Nat.mod_lt _ hpow
  have hdm : 4 ^ r % 3 ^ (v + 1) + 3 ^ (v + 1) * (4 ^ r / 3 ^ (v + 1)) = 4 ^ r :=
    Nat.mod_add_div (4 ^ r) (3 ^ (v + 1))
  have hshape : 4 ^ r % 3 ^ (v + 1) + 3 ^ (v + 1) * (4 ^ r / 3 ^ (v + 1) + 4 ^ r * e v * u)
      = 4 ^ r + 3 ^ (v + 1) * (4 ^ r * e v * u) := by rw [Nat.mul_add, ← Nat.add_assoc, hdm]
  have hdiv : (4 ^ r % 3 ^ (v + 1) + 3 ^ (v + 1) * (4 ^ r / 3 ^ (v + 1) + 4 ^ r * e v * u)) / 3 ^ (v + 1)
      = 4 ^ r / 3 ^ (v + 1) + 4 ^ r * e v * u := by
    rw [Nat.add_mul_div_left _ _ (three_pow_pos (v + 1)), Nat.div_eq_of_lt hmod, Nat.zero_add]
  rw [hlaw, ← hshape, digit_shift, hdiv]

/-- The clean-slice corollary (the monolith's `prefaced_window_sliced`): when the preface itself
stays below the cut, the quotient vanishes and the read is the bare prefaced diagonal. -/
theorem prefaced_window_sliced (v u r j : Nat) (hr : r < 3 ^ v) (hr4 : 4 ^ r < 3 ^ (v + 1))
    (hj : j ≤ v) : d (v + 1 + j) (4 ^ (3 ^ v * u + r)) = d j (4 ^ r * e v * u) := by
  rw [prefaced_window_full v u r j hr hj, Nat.div_eq_of_lt hr4, Nat.zero_add]

/-- **EVERY ROW IS READ** (the monolith's `every_row_is_read`).  Every row `p ≥ 1` of every power
`4 ^ K` is a row of the explicit prefaced object built from the ternary prefix of `K`. -/
theorem every_row_is_read (K p : Nat) (hp : 1 ≤ p) :
    d p (4 ^ K) = d p (4 ^ (K % 3 ^ (p - 1)) + 3 ^ p *
      (4 ^ (K % 3 ^ (p - 1)) * e (p - 1) * (K / 3 ^ (p - 1)))) := by
  obtain ⟨v, rfl⟩ : ∃ v, p = v + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hmod : K % 3 ^ v < 3 ^ v := Nat.mod_lt _ (three_pow_pos v)
  have h := prefaced_window_law v (K / 3 ^ v) (K % 3 ^ v) 0 hmod (by omega)
  rw [Nat.add_zero] at h
  have hKeq : 4 ^ K = 4 ^ (3 ^ v * (K / 3 ^ v) + K % 3 ^ v) := by rw [Nat.div_add_mod K (3 ^ v)]
  rw [hKeq, h]

/-! ### Part 4 — the cascade: the v = 0 dust ladder -/

/-- Row one of `A * u` reads the core's own row one whenever the coefficient is `1 mod 9`: the second
trit is carried faithfully (the monolith's `digit3_one_of_mod9`). -/
theorem digit3_one_of_mod9 (A u : Nat) (hA : A % 9 = 1) : d 1 (A * u) = u / 3 % 3 := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, A = 1 + 9 * k := ⟨A / 9, by omega⟩
  have hprod : A * u = u + 9 * (k * u) := by rw [hk]; nring
  have h := digit_add_multiple u (k * u) 1 1 (by omega)
  rw [show (3 : Nat) ^ (1 + 1) = 9 from by decide] at h
  rw [hprod, h]
  unfold d
  rw [Nat.pow_one]

/-- Row one of `q + A * u` reads the core's own row one when the preface quotient vanishes modulo
nine and the coefficient is `1 mod 9` (the monolith's `digit3_one_of_preface`). -/
theorem digit3_one_of_preface (q A u : Nat) (hq : q % 9 = 0) (hA : A % 9 = 1) :
    d 1 (q + A * u) = u / 3 % 3 := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, A = 1 + 9 * k := ⟨A / 9, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, q = 9 * m := ⟨q / 9, by omega⟩
  have hsum : q + A * u = u + 9 * (k * u + m) := by rw [hk, hm]; nring
  have h := digit_add_multiple u (k * u + m) 1 1 (by omega)
  rw [show (3 : Nat) ^ (1 + 1) = 9 from by decide] at h
  rw [hsum, h]
  unfold d
  rw [Nat.pow_one]

/-- **THE FIRST-CUT READ, ROW TWO** (the monolith's `dust_row_two`).  For every exponent
`K = 3 w + 1`, row two of `4 ^ K` is the reduced core's zeroth trit. -/
theorem dust_row_two (w : Nat) : d 2 (4 ^ (3 * w + 1)) = w % 3 := by
  have h := prefaced_window_full 1 w 1 0 (by decide) (by omega)
  have h31 : (3 : Nat) ^ 1 = 3 := by decide
  rw [h31, Nat.add_zero] at h
  have h2 : d 2 (4 ^ (3 * w + 1)) = d 0 (4 ^ 1 / 3 ^ (1 + 1) + 4 ^ 1 * e 1 * w) := h
  have hq : (4 : Nat) ^ 1 / 3 ^ (1 + 1) = 0 := by decide
  have hA : (4 : Nat) ^ 1 * e 1 = 28 := by decide
  rw [h2, R1D.d_zero, hq, Nat.zero_add, hA]
  omega

/-- **THE FIRST-CUT READ, ROW THREE** (the monolith's `dust_row_three`).  Row three of `4 ^ (3 w + 1)`
is the reduced core's first trit. -/
theorem dust_row_three (w : Nat) : d 3 (4 ^ (3 * w + 1)) = w / 3 % 3 := by
  have h := prefaced_window_full 1 w 1 1 (by decide) (by omega)
  have h31 : (3 : Nat) ^ 1 = 3 := by decide
  rw [h31] at h
  have h2 : d 3 (4 ^ (3 * w + 1)) = d 1 (4 ^ 1 / 3 ^ (1 + 1) + 4 ^ 1 * e 1 * w) := h
  rw [h2]
  exact digit3_one_of_preface (4 ^ 1 / 3 ^ (1 + 1)) (4 ^ 1 * e 1) w (by decide) (by decide)

/-- **THE SECOND-CUT READ, ROW FOUR, LEFT PREFACE** (the monolith's `dust_row_four_one`).  For
`K = 9 u + 1`, row four is the core's first trit. -/
theorem dust_row_four_one (u : Nat) : d 4 (4 ^ (9 * u + 1)) = u / 3 % 3 := by
  have h := prefaced_window_full 2 u 1 1 (by decide) (by omega)
  have h32 : (3 : Nat) ^ 2 = 9 := by decide
  rw [h32] at h
  have h2 : d 4 (4 ^ (9 * u + 1)) = d 1 (4 ^ 1 / 3 ^ (2 + 1) + 4 ^ 1 * e 2 * u) := h
  rw [h2]
  exact digit3_one_of_preface (4 ^ 1 / 3 ^ (2 + 1)) (4 ^ 1 * e 2) u (by decide) (by decide)

/-- **THE SECOND-CUT READ, ROW FOUR, RIGHT PREFACE** (the monolith's `dust_row_four_four`).  For
`K = 9 u + 4`, row four is the core's first trit: the preface quotient drops out. -/
theorem dust_row_four_four (u : Nat) : d 4 (4 ^ (9 * u + 4)) = u / 3 % 3 := by
  have h := prefaced_window_full 2 u 4 1 (by decide) (by omega)
  have h32 : (3 : Nat) ^ 2 = 9 := by decide
  rw [h32] at h
  have h2 : d 4 (4 ^ (9 * u + 4)) = d 1 (4 ^ 4 / 3 ^ (2 + 1) + 4 ^ 4 * e 2 * u) := h
  rw [h2]
  exact digit3_one_of_preface (4 ^ 4 / 3 ^ (2 + 1)) (4 ^ 4 * e 2) u (by decide) (by decide)

/-- **CASCADE LEVEL ZERO** (the monolith's `dust_fire_row_two`).  Every exponent `K ≡ 7 (mod 9)`
fires its digit two at row two. -/
theorem dust_fire_row_two (K : Nat) (hK : K % 9 = 7) : d 2 (4 ^ K) = 2 := by
  have h3 : K % 3 = 1 := by omega
  have hw : K / 3 % 3 = 2 := by omega
  have hKeq : 4 ^ K = 4 ^ (3 * (K / 3) + K % 3) := by rw [Nat.div_add_mod K 3]
  rw [h3] at hKeq
  rw [hKeq, dust_row_two (K / 3), hw]

/-- **CASCADE LEVEL ONE** (the monolith's `dust_fire_row_three`).  Every exponent
`K ≡ 19, 22 or 25 (mod 27)` fires its digit two at row three. -/
theorem dust_fire_row_three (K : Nat) (hK : K % 27 = 19 ∨ K % 27 = 22 ∨ K % 27 = 25) :
    d 3 (4 ^ K) = 2 := by
  have h3 : K % 3 = 1 := by omega
  have hKeq : 4 ^ K = 4 ^ (3 * (K / 3) + K % 3) := by rw [Nat.div_add_mod K 3]
  rw [h3] at hKeq
  rw [hKeq, dust_row_three (K / 3)]
  omega

/-- **CASCADE LEVEL TWO** (the monolith's `dust_fire_row_four`).  Every exponent
`K ≡ 55, 58, 64, 67, 73 or 76 (mod 81)` fires its digit two at row four. -/
theorem dust_fire_row_four (K : Nat) (hK : K % 81 = 55 ∨ K % 81 = 58 ∨ K % 81 = 64 ∨ K % 81 = 67 ∨
    K % 81 = 73 ∨ K % 81 = 76) : d 4 (4 ^ K) = 2 := by
  have h9 : K % 9 = 1 ∨ K % 9 = 4 := by omega
  have hKeq : 4 ^ K = 4 ^ (9 * (K / 9) + K % 9) := by rw [Nat.div_add_mod K 9]
  rcases h9 with h1 | h4
  · rw [h1] at hKeq
    rw [hKeq, dust_row_four_one (K / 9)]
    omega
  · rw [h4] at hKeq
    rw [hKeq, dust_row_four_four (K / 9)]
    omega

/-- A digit-two fire at any row kills through the lane's chain (the monolith's
`no22_of_digit_two`). -/
theorem no22_of_digit_two (K p : Nat) (h : d p (4 ^ K) = 2) : R1D.noTernaryTwo (4 ^ K) = false :=
  (R1D.noTernaryTwo_false_iff (4 ^ K)).mpr ⟨p, h⟩

/-- **THE CASCADE KILL** (the monolith's `no22_of_cascade`).  The cascade's first three levels kill
their ten infinite exponent classes outright. -/
theorem no22_of_cascade (K : Nat) (h : K % 9 = 7 ∨ K % 27 = 19 ∨ K % 27 = 22 ∨ K % 27 = 25 ∨
    K % 81 = 55 ∨ K % 81 = 58 ∨ K % 81 = 64 ∨ K % 81 = 67 ∨ K % 81 = 73 ∨ K % 81 = 76) :
    R1D.noTernaryTwo (4 ^ K) = false := by
  rcases h with h7 | h19 | h22 | h25 | h55 | h58 | h64 | h67 | h73 | h76
  · exact no22_of_digit_two K 2 (dust_fire_row_two K h7)
  · exact no22_of_digit_two K 3 (dust_fire_row_three K (Or.inl h19))
  · exact no22_of_digit_two K 3 (dust_fire_row_three K (Or.inr (Or.inl h22)))
  · exact no22_of_digit_two K 3 (dust_fire_row_three K (Or.inr (Or.inr h25)))
  · exact no22_of_digit_two K 4 (dust_fire_row_four K (Or.inl h55))
  · exact no22_of_digit_two K 4 (dust_fire_row_four K (Or.inr (Or.inl h58)))
  · exact no22_of_digit_two K 4 (dust_fire_row_four K (Or.inr (Or.inr (Or.inl h64))))
  · exact no22_of_digit_two K 4 (dust_fire_row_four K (Or.inr (Or.inr (Or.inr (Or.inl h67)))))
  · exact no22_of_digit_two K 4 (dust_fire_row_four K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h73))))))
  · exact no22_of_digit_two K 4 (dust_fire_row_four K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h76))))))

/-! ### Part 5 — the completed read, assembled -/

/-- **THE COMPLETED READ, ASSEMBLED** (the monolith's `the_completed_read_receipt`).  (1) The
prefaced window law, sliced at every remainder.  (2) Every row of every power is read.  (3) The
cascade's three levels.  (4) The collapse: the act iff no Cantorian exponent from eight on.
(5) The final socket.  (6) The core's below-floor survivors.  (7) The cascade kill.  (8) The climb
family.  (9) The family is unbounded. -/
theorem the_completed_read_receipt :
    ((∀ v u r j : Nat, r < 3 ^ v → j ≤ v →
      d (v + 1 + j) (4 ^ (3 ^ v * u + r)) = d j (4 ^ r / 3 ^ (v + 1) + 4 ^ r * e v * u)) ∧
    (∀ K p : Nat, 1 ≤ p →
      d p (4 ^ K) = d p (4 ^ (K % 3 ^ (p - 1)) + 3 ^ p *
        (4 ^ (K % 3 ^ (p - 1)) * e (p - 1) * (K / 3 ^ (p - 1))))) ∧
    (∀ K : Nat, K % 9 = 7 → d 2 (4 ^ K) = 2) ∧
    (∀ K : Nat, K % 27 = 19 ∨ K % 27 = 22 ∨ K % 27 = 25 → d 3 (4 ^ K) = 2) ∧
    (∀ K : Nat, K % 81 = 55 ∨ K % 81 = 58 ∨ K % 81 = 64 ∨ K % 81 = 67 ∨ K % 81 = 73 ∨ K % 81 = 76 →
      d 4 (4 ^ K) = 2) ∧
    (R10A.EvenLoud ↔ ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ∧
    (∀ _h : ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K, R8C.TailF) ∧
    (CantorianPower 0 ∧ CantorianPower 1 ∧ CantorianPower 4 ∧
      ¬ CantorianPower 2 ∧ ¬ CantorianPower 3 ∧ ¬ CantorianPower 5 ∧ ¬ CantorianPower 6 ∧
      ¬ CantorianPower 7) ∧
    (∀ K : Nat, K % 9 = 7 ∨ K % 27 = 19 ∨ K % 27 = 22 ∨ K % 27 = 25 ∨ K % 81 = 55 ∨ K % 81 = 58 ∨
      K % 81 = 64 ∨ K % 81 = 67 ∨ K % 81 = 73 ∨ K % 81 = 76 → R1D.noTernaryTwo (4 ^ K) = false) ∧
    (∀ K : Nat, wave3_deep_member K →
      ∃ p : Nat, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))) ∧
    (∀ N : Nat, ∃ K : Nat, N ≤ K ∧ wave3_deep_member K)) :=
  ⟨prefaced_window_full, every_row_is_read, dust_fire_row_two, dust_fire_row_three, dust_fire_row_four,
    the_act_iff_no_cantorian, hTailF_of_no_cantorian, cantorian_survivors_below_eight,
    no22_of_cascade, climb_member_of_wave3_deep, wave3_deep_unbounded⟩

/-! ### Part 6 — the never-firing tower: the dust's strongest form -/

/-- The cut word at core one is the frozen diagonal itself (the monolith's `omegaCutWord_one`; the
lane's `R8C.cut_word_one`). -/
theorem omegaCutWord_one (a : Nat) : R8C.omegaCutWord a 1 = e a := R8C.cut_word_one a

/-- THE DIGIT AS A SLICE OF THE NEXT MODULUS (the monolith's `digit3_eq_mod_slice`): the row-`p`
digit of `X` is the quotient of the residue of `X` modulo `3 ^ (p + 1)` by `3 ^ p`. -/
theorem digit3_eq_mod_slice (X p : Nat) : d p X = X % 3 ^ (p + 1) / 3 ^ p := by
  have h := R9C.mod_pow_split X p
  rw [h, Nat.add_mul_div_left _ _ (three_pow_pos p), Nat.div_eq_of_lt (Nat.mod_lt _ (three_pow_pos p)),
    Nat.zero_add]

/-- A top-third residue reads as digit two (the monolith's `digit3_of_top_third`; the lane's
`R8C.window_two`). -/
theorem digit3_of_top_third (X p : Nat) (h : 2 * 3 ^ p ≤ X % 3 ^ (p + 1)) : d p X = 2 :=
  R8C.window_two X p h

/-- A middle-third residue reads as digit one (the monolith's `digit3_of_mid_range`). -/
theorem digit3_of_mid_range (X p : Nat) (h1 : 3 ^ p ≤ X % 3 ^ (p + 1))
    (h2 : X % 3 ^ (p + 1) < 2 * 3 ^ p) : d p X = 1 := by
  rw [digit3_eq_mod_slice]
  have hdiv : X % 3 ^ (p + 1) / 3 ^ p = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hdiv]

/-- **THE NEVER-FIRING TOWER** (the monolith's `NeverFiringTower`): no sheet of the core's whole
multiplicative-three tower ever owns a ternary digit two above its own cut: for every sheet level
`S` and every row `p`, row `S + 1 + p` of `4 ^ (3 ^ S * core)` is not two. -/
def NeverFiringTower (core : Nat) : Prop :=
  ∀ S p : Nat, d (S + 1 + p) (4 ^ (3 ^ S * core)) ≠ 2

/-- The geometric mean is the core modulo three, at every sheet level. -/
theorem omega_geo_mod3 (s : Nat) : ∀ core : Nat, R8C.omegaGeoSum s core % 3 = core % 3 := by
  intro core
  induction core with
  | zero => rfl
  | succ core ih =>
      have hterm : (4 ^ (3 ^ s)) ^ core % 3 = 1 := by
        calc (4 ^ (3 ^ s)) ^ core % 3 = ((4 ^ (3 ^ s)) % 3) ^ core % 3 :=
              Nat.pow_mod (4 ^ (3 ^ s)) core 3
          _ = (1 ^ core) % 3 := by rw [pow4_mod_three]
          _ = 1 % 3 := by rw [Nat.one_pow]
          _ = 1 := by decide
      have hgeo : R8C.omegaGeoSum s (core + 1) = R8C.omegaGeoSum s core + (4 ^ (3 ^ s)) ^ core := rfl
      rw [hgeo, Nat.add_mod, ih, hterm]
      omega

/-- THE CUT WORD'S ZEROTH TRIT IS THE CORE'S RESIDUE (the monolith's `omega_cut_word_mod3`): the
unit is one modulo three and the geometric mean is the core modulo three. -/
theorem omega_cut_word_mod3 (s core : Nat) : R8C.omegaCutWord s core % 3 = core % 3 := by
  rw [R8C.cut_word_e, Nat.mul_mod, e_mod_three, Nat.one_mul, omega_geo_mod3 s core, Nat.mod_mod]

/-- **THE WAVE ENGINE — THE EXACT CUBE LIFT** (the monolith's `omega_cut_word_cube_lift_exact`).  For
every sheet level `s` and every core, the cut word of the next sheet is the cut word of this sheet
plus exactly `3 ^ (s + 1)` times `(W ^ 2 + 3 ^ s * W ^ 3)`, where `W` is this sheet's own cut word. -/
theorem omega_cut_word_cube_lift_exact (s core : Nat) :
    R8C.omegaCutWord (s + 1) core = R8C.omegaCutWord s core + 3 ^ (s + 1) *
      (R8C.omegaCutWord s core * R8C.omegaCutWord s core +
        3 ^ s * (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core)) := by
  have hf0 := R8C.omega_cut_factor s core
  have hf1 := R8C.omega_cut_factor (s + 1) core
  have hp1 : 3 ^ (s + 1) = 3 * 3 ^ s := R9C.three_pow_succ_mul s
  have hp2 : 3 ^ (s + 2) = 3 * 3 ^ (s + 1) := R9C.three_pow_succ_mul (s + 1)
  have hpow : 4 ^ (3 ^ (s + 1) * core) = (4 ^ (3 ^ s * core)) ^ 3 := by
    rw [show 3 ^ (s + 1) * core = 3 ^ s * core * 3 from by rw [hp1]; nring, Nat.pow_mul]
  have hcube : (1 + 3 ^ (s + 1) * R8C.omegaCutWord s core) ^ 3
      = 1 + 3 ^ (s + 2) * (R8C.omegaCutWord s core + 3 ^ (s + 1) *
          (R8C.omegaCutWord s core * R8C.omegaCutWord s core +
            3 ^ s * (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core))) := by
    rw [hp2, hp1, pow_three]
    nring
  have hE : 4 ^ (3 ^ (s + 1) * core)
      = 1 + 3 ^ (s + 2) * (R8C.omegaCutWord s core + 3 ^ (s + 1) *
          (R8C.omegaCutWord s core * R8C.omegaCutWord s core +
            3 ^ s * (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core))) := by
    rw [hpow, hf0, hcube]
  have hAB : 3 ^ (s + 2) * R8C.omegaCutWord (s + 1) core
      = 3 ^ (s + 2) * (R8C.omegaCutWord s core + 3 ^ (s + 1) *
          (R8C.omegaCutWord s core * R8C.omegaCutWord s core +
            3 ^ s * (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core))) :=
    Nat.add_left_cancel (hf1.symm.trans hE)
  exact Nat.eq_of_mul_eq_mul_left (three_pow_pos (s + 2)) hAB

/-- **THE +1 LIFT LAW — THE DIAGONAL'S ADVANCE** (the monolith's `omega_cut_word_lift_one`).  For
every sheet from one onward and every three-free core, the next sheet's cut word is this sheet's
cut word plus exactly one unit of the sheet's own modulus, modulo `3 ^ (s + 2)`: the square of a
three-free word is one modulo three, so the engine's increment is exactly `3 ^ (s + 1)`. -/
theorem omega_cut_word_lift_one (s core : Nat) (hs : 1 ≤ s) (hfree : core % 3 = 1 ∨ core % 3 = 2) :
    R8C.omegaCutWord (s + 1) core % 3 ^ (s + 2)
      = (R8C.omegaCutWord s core + 3 ^ (s + 1)) % 3 ^ (s + 2) := by
  have hmod3 : R8C.omegaCutWord s core % 3 = 1 ∨ R8C.omegaCutWord s core % 3 = 2 := by
    rw [omega_cut_word_mod3]
    exact hfree
  have hsq : (R8C.omegaCutWord s core * R8C.omegaCutWord s core) % 3 = 1 := by
    rcases hmod3 with h | h
    · rw [Nat.mul_mod, h]
    · rw [Nat.mul_mod, h]
  obtain ⟨u, hu⟩ : ∃ u : Nat,
      R8C.omegaCutWord s core * R8C.omegaCutWord s core = 1 + 3 * u :=
    ⟨(R8C.omegaCutWord s core * R8C.omegaCutWord s core - 1) / 3, by omega⟩
  have heng := omega_cut_word_cube_lift_exact s core
  have hp2 : 3 ^ (s + 2) = 3 * 3 ^ (s + 1) := R9C.three_pow_succ_mul (s + 1)
  have hp1 : 3 ^ (s + 1) * 3 ^ s = 3 ^ (s + 2) * 3 ^ (s - 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have he : (s + 1) + s = (s + 2) + (s - 1) := by omega
    rw [he]
  have hA : 3 ^ (s + 1) * (R8C.omegaCutWord s core * R8C.omegaCutWord s core)
      = 3 ^ (s + 1) + 3 ^ (s + 2) * u := by rw [hu, hp2]; nring
  have hB : 3 ^ (s + 1) *
        (3 ^ s * (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core))
      = 3 ^ (s + 2) *
        (3 ^ (s - 1) * (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core)) := by
    rw [← Nat.mul_assoc (3 ^ (s + 1)) (3 ^ s)
        (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core),
      hp1,
      Nat.mul_assoc (3 ^ (s + 2)) (3 ^ (s - 1))
        (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core)]
  have hv : R8C.omegaCutWord (s + 1) core = R8C.omegaCutWord s core + 3 ^ (s + 1)
      + 3 ^ (s + 2) * (u + 3 ^ (s - 1) *
        (R8C.omegaCutWord s core * R8C.omegaCutWord s core * R8C.omegaCutWord s core)) := by
    rw [heng, Nat.mul_add, hA, hB]
    nring
  rw [hv, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- The never-firing tower dodges every sheet window (the monolith's `hwin_of_never_firing`): any
top-third window would fire the sheet's own digit two at row `2 s + 2`. -/
theorem hwin_of_never_firing {core : Nat} (h : NeverFiringTower core) :
    ∀ s : Nat, 1 ≤ s → R8C.omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1) := by
  intro s hs
  rcases Nat.lt_or_ge (R8C.omegaCutWord s core % 3 ^ (s + 2)) (2 * 3 ^ (s + 1)) with hlt | hge
  · exact hlt
  · exfalso
    have hge' : 2 * 3 ^ (s + 1) ≤ R8C.omegaCutWord s core % 3 ^ (s + 1 + 1) := hge
    have hd : d (s + 1) (R8C.omegaCutWord s core) = 2 := R8C.window_two _ (s + 1) hge'
    have ho := R8C.cut_digits s core (s + 1)
    rw [hd] at ho
    exact h s (s + 1) ho

/-- The never-firing tower dodges the diagonal fire band at every level from three upward (the
monolith's `hdust_of_never_firing`): a fired diagonal trit would freeze into the sheet at its own
level. -/
theorem hdust_of_never_firing {core : Nat} (h : NeverFiringTower core) :
    ∀ k : Nat, 3 ≤ k → (e (k - 1) * core) % 3 ^ k < 2 * 3 ^ (k - 1) := by
  intro k hk
  rcases Nat.lt_or_ge ((e (k - 1) * core) % 3 ^ k) (2 * 3 ^ (k - 1)) with hlt | hge
  · exact hlt
  · exfalso
    have hk1 : k - 1 + 1 = k := by omega
    have hge' : 2 * 3 ^ (k - 1) ≤ e (k - 1) * core % 3 ^ (k - 1 + 1) := by rw [hk1]; exact hge
    have hd : d (k - 1) (e (k - 1) * core) = 2 := R8C.window_two _ (k - 1) hge'
    obtain ⟨t, ht⟩ := R8C.cut_word_linear (k - 1) core
    have ho := R8C.cut_digits (k - 1) core (k - 1)
    rw [ht, digit_add_multiple _ _ (k - 1) (k - 1) (by omega), hd] at ho
    exact h (k - 1) (k - 1) ho

/-- **THE ESCALATION LAW** (the monolith's `omega_window_dodge_escalates`): if every sheet `s ≥ 1`
of a three-free core dodges its own window, then at every level `k ≥ 3` the scaled diagonal
`e (k - 1) * core` sits at or above the middle of its window modulo `3 ^ k`. -/
theorem omega_window_dodge_escalates (core : Nat) (hfree : core % 3 = 1 ∨ core % 3 = 2)
    (hwin : ∀ s : Nat, 1 ≤ s → R8C.omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1)) :
    ∀ k : Nat, 3 ≤ k → 3 ^ (k - 1) ≤ (e (k - 1) * core) % 3 ^ k := by
  intro k hk
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : 1 ≤ k - 2 := by omega
  have he1 : k - 2 + 1 = k - 1 := by omega
  have he2 : k - 2 + 2 = k := by omega
  have hwin' := hwin (k - 2) hk2
  rw [he2, he1] at hwin'
  have hlift := omega_cut_word_lift_one (k - 2) core hk2 hfree
  rw [he1, he2] at hlift
  have hp3 : 3 ^ k = 3 * 3 ^ (k - 1) := calc
    3 ^ k = 3 ^ (k - 1 + 1) := by rw [hk1]
    _ = 3 * 3 ^ (k - 1) := R9C.three_pow_succ_mul (k - 1)
  have h3lt : 3 ^ (k - 1) < 3 ^ k := by
    have hpos := three_pow_pos (k - 1)
    omega
  have hmodsum : R8C.omegaCutWord (k - 2) core % 3 ^ k + 3 ^ (k - 1) < 3 ^ k := by omega
  have hmod : (R8C.omegaCutWord (k - 2) core + 3 ^ (k - 1)) % 3 ^ k
      = R8C.omegaCutWord (k - 2) core % 3 ^ k + 3 ^ (k - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt h3lt]
    exact Nat.mod_eq_of_lt hmodsum
  obtain ⟨t, ht⟩ := R8C.cut_word_linear (k - 1) core
  have hlin : R8C.omegaCutWord (k - 1) core % 3 ^ k = (e (k - 1) * core) % 3 ^ k := by
    rw [ht, show 3 ^ (k - 1 + 1) = 3 ^ k from by rw [hk1], Nat.add_mul_mod_self_left]
  rw [← hlin, hlift, hmod]
  omega

/-- **THE DUST'S SHAPE** (the monolith's `omega_dust_shape_middle_third`): a three-free core whose
sheets all dodge their windows and whose diagonal dodges the fire band at every level from three
upward parks its scaled diagonal in the exact middle third of every window. -/
theorem omega_dust_shape_middle_third (core : Nat) (hfree : core % 3 = 1 ∨ core % 3 = 2)
    (hwin : ∀ s : Nat, 1 ≤ s → R8C.omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1))
    (hdust : ∀ k : Nat, 3 ≤ k → (e (k - 1) * core) % 3 ^ k < 2 * 3 ^ (k - 1)) :
    ∀ k : Nat, 3 ≤ k → 3 ^ (k - 1) ≤ (e (k - 1) * core) % 3 ^ k ∧
      (e (k - 1) * core) % 3 ^ k < 2 * 3 ^ (k - 1) :=
  fun k hk => ⟨omega_window_dodge_escalates core hfree hwin k hk, hdust k hk⟩

/-- **THE ALL-ONES DIAGONAL** (the monolith's `never_firing_diagonal_all_ones`).  A never-firing
three-free core's scaled diagonal is pinned to the exact middle third at every level from three
upward: the diagonal trit is one at every position from two on. -/
theorem never_firing_diagonal_all_ones {core : Nat} (hfree : core % 3 = 1 ∨ core % 3 = 2)
    (h : NeverFiringTower core) : ∀ j : Nat, 2 ≤ j → d j (e j * core) = 1 := by
  intro j hj
  have hshape := omega_dust_shape_middle_third core hfree (hwin_of_never_firing h)
    (hdust_of_never_firing h) (j + 1) (by omega)
  rw [Nat.add_sub_cancel] at hshape
  exact digit3_of_mid_range (e j * core) j hshape.1 hshape.2

/-- THE MOD-SLICE LIFT (the monolith's `mod_slice_up`; the lane's `R9C.mod_pow_split`): each digit
extends the residue by one modulus step. -/
theorem mod_slice_up (X j : Nat) : X % 3 ^ (j + 1) = X % 3 ^ j + 3 ^ j * d j X :=
  R9C.mod_pow_split X j

/-- Multiplicative congruence transfer (the monolith's `mul_congr_mod`). -/
theorem mul_congr_mod (a b c m : Nat) (h : a % m = b % m) : (a * c) % m = (b * c) % m := by
  obtain ⟨qa, ha⟩ : ∃ q : Nat, a = m * q + a % m := ⟨a / m, (Nat.div_add_mod a m).symm⟩
  obtain ⟨qb, hb⟩ : ∃ q : Nat, b = m * q + b % m := ⟨b / m, (Nat.div_add_mod b m).symm⟩
  rw [ha, hb, h]
  have e1 : (m * qa + b % m) * c = b % m * c + m * (qa * c) := by nring
  have e2 : (m * qb + b % m) * c = b % m * c + m * (qb * c) := by nring
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-- Additive congruence transfer (the monolith's `add_congr_mod`). -/
theorem add_congr_mod (a b c m : Nat) (h : a % m = b % m) : (a + c) % m = (b + c) % m := by
  obtain ⟨qa, ha⟩ : ∃ q : Nat, a = m * q + a % m := ⟨a / m, (Nat.div_add_mod a m).symm⟩
  obtain ⟨qb, hb⟩ : ∃ q : Nat, b = m * q + b % m := ⟨b / m, (Nat.div_add_mod b m).symm⟩
  rw [ha, hb, h]
  have e1 : m * qa + b % m + c = b % m + c + m * qa := by nring
  have e2 : m * qb + b % m + c = b % m + c + m * qb := by nring
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-! ### Part 7 — the six-point pin and the extermination -/

/-- THE TOWER STABILISATION (the monolith's `lteCoeff_stable`): for `v ≤ w` the units `e w` and
`e v` agree modulo `3 ^ (v + 1)`. -/
theorem e_stable (v : Nat) : ∀ w : Nat, v ≤ w → e w % 3 ^ (v + 1) = e v % 3 ^ (v + 1) := by
  intro w
  induction w with
  | zero =>
      intro hw
      have hv : v = 0 := by omega
      subst hv
      rfl
  | succ w ih =>
      intro hw
      by_cases hv : v = w + 1
      · subst hv
        rfl
      · have hvw : v ≤ w := by omega
        have hstab := R10B.e_stab (w + 1) (by omega)
        rw [Nat.add_sub_cancel] at hstab
        have hdvd : 3 ^ (v + 1) ∣ 3 ^ (w + 1) := Nat.pow_dvd_pow 3 (by omega)
        have h1 := Nat.mod_mod_of_dvd (e (w + 1)) hdvd
        have h2 := Nat.mod_mod_of_dvd (e w) hdvd
        rw [← h1, hstab, h2]
        exact ih hvw

/-- **THE LEVEL-FIVE PIN** (the monolith's `never_firing_level5_pin`).  A never-firing three-free
core satisfies `(2 * e 4 * core + 9) % 243 = 2 * t₀ + 6 * t₁`, where `t₀ = core % 3` is the
diagonal's zeroth trit and `t₁ = d 1 (7 * core)` its first: the all-ones diagonal from position
two, chopped level by level by the mod-slice lift. -/
theorem never_firing_level5_pin {core : Nat} (hfree : core % 3 = 1 ∨ core % 3 = 2)
    (h : NeverFiringTower core) :
    (2 * e 4 * core + 9) % 243 = 2 * (core % 3) + 6 * d 1 (7 * core) := by
  have hall := never_firing_diagonal_all_ones hfree h
  have hx3 : e 4 * core % 3 = core % 3 := by
    rw [Nat.mul_mod, e_mod_three 4, Nat.one_mul, Nat.mod_mod]
  have h9 : (3 : Nat) ^ (1 + 1) = 9 := by decide
  have h9' : (3 : Nat) ^ 2 = 9 := by decide
  have hd1 : d 1 (e 4 * core) = d 1 (7 * core) := by
    apply digit_eq_of_mod (k := 1 + 1) (p := 1) (by omega)
    rw [h9]
    exact mul_congr_mod (e 4) 7 core 9
      ((R5B.e_mod_nine 4 (by omega)).trans (by decide : (7 : Nat) % 9 = 7).symm)
  have hd2 : d 2 (e 4 * core) = 1 := by
    rw [digit_eq_of_mod (k := 2 + 1) (p := 2) (by omega)
      (mul_congr_mod (e 4) (e 2) core (3 ^ (2 + 1)) (e_stable 2 4 (by omega)))]
    exact hall 2 (by omega)
  have hd3 : d 3 (e 4 * core) = 1 := by
    rw [digit_eq_of_mod (k := 3 + 1) (p := 3) (by omega)
      (mul_congr_mod (e 4) (e 3) core (3 ^ (3 + 1)) (e_stable 3 4 (by omega)))]
    exact hall 3 (by omega)
  have hd4 : d 4 (e 4 * core) = 1 := hall 4 (by omega)
  have hs1 := R9C.mod_pow_split (e 4 * core) 1
  have hs2 := R9C.mod_pow_split (e 4 * core) 2
  have hs3 := R9C.mod_pow_split (e 4 * core) 3
  have hs4 := R9C.mod_pow_split (e 4 * core) 4
  have h3 : (3 : Nat) ^ 1 = 3 := by decide
  have h27 : (3 : Nat) ^ (2 + 1) = 27 := by decide
  have h81 : (3 : Nat) ^ (3 + 1) = 81 := by decide
  have h243 : (3 : Nat) ^ (4 + 1) = 243 := by decide
  rw [h3, h9] at hs1
  rw [h9', h27] at hs2
  rw [h27, h81] at hs3
  rw [h81, h243] at hs4
  rw [hd1] at hs1
  rw [hd2] at hs2
  rw [hd3] at hs3
  rw [hd4] at hs4
  have hbound : d 1 (7 * core) < 3 := digit_lt 1 (7 * core)
  have h3b : core % 3 < 3 := Nat.mod_lt core (by decide)
  have hval : e 4 * core % 243 = core % 3 + 3 * d 1 (7 * core) + 117 := by omega
  have hid : 2 * (e 4 * core) + 9
      = (2 * (core % 3) + 6 * d 1 (7 * core)) + 243 * (2 * (e 4 * core / 243) + 1) := by
    have hdm := Nat.div_add_mod (e 4 * core) 243
    omega
  have hlt : 2 * (core % 3) + 6 * d 1 (7 * core) < 243 := by omega
  rw [show 2 * e 4 * core + 9 = 2 * (e 4 * core) + 9 from by nring, hid, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hlt

/-- **THE CANCELLATION PIN FOR THE CLASS 113** (the monolith's `pin_of_113`): `113 * core ≡ -7
(mod 243)` forces `core ≡ 58 (mod 243)`, through the relation `43 * 113 + 1 = 20 * 243`. -/
theorem pin_of_113 {core : Nat} (h : (113 * core + 7) % 243 = 0) : core % 243 = 58 := by
  have hd : 243 ∣ 113 * core + 7 := Nat.dvd_of_mod_eq_zero h
  obtain ⟨m, hm⟩ := hd
  have h43 : 43 * (113 * core + 7) = 243 * (43 * m) := by rw [hm]; nring
  have h2 : 43 * (113 * core + 7) = 4859 * core + 301 := by nring
  rw [h2] at h43
  have h301 : (301 : Nat) = 243 + 58 := by decide
  omega

/-- **THE CANCELLATION PIN FOR THE CLASS 113, SECOND FORM** (the monolith's `pin_of_113'`):
`113 * core ≡ -1 (mod 243)` forces `core ≡ 43 (mod 243)`. -/
theorem pin_of_113' {core : Nat} (h : (113 * core + 1) % 243 = 0) : core % 243 = 43 := by
  have hd : 243 ∣ 113 * core + 1 := Nat.dvd_of_mod_eq_zero h
  obtain ⟨m, hm⟩ := hd
  have h43 : 43 * (113 * core + 1) = 243 * (43 * m) := by rw [hm]; nring
  have h2 : 43 * (113 * core + 1) = 4859 * core + 43 := by nring
  rw [h2] at h43
  omega

/-- The frozen diagonal's second coefficient, kernel-checked (the monolith's `lteCoeff_one`). -/
theorem lteCoeff_one : e 1 = 7 := by decide

/-- The level-four coefficient's residue modulo 243, kernel-checked (the monolith's
`lteCoeff_four_mod`). -/
theorem lteCoeff_four_mod : e 4 % 243 = 178 := by decide

/-- The deep-kill-A power residue, kernel-checked (the monolith's `four_pow_174_mod`):
`4 ^ 174 ≡ 496 (mod 729)`. -/
theorem four_pow_174_mod : (4 : Nat) ^ 174 % 729 = 496 := by decide

/-- The deep-kill-B power residue, kernel-checked (the monolith's `four_pow_129_mod`):
`4 ^ 129 ≡ 1495 (mod 2187)`. -/
theorem four_pow_129_mod : (4 : Nat) ^ 129 % 2187 = 1495 := by decide

/-- **KILL ONE — THE FRONT** (the monolith's `never_firing_fire_front`).  A never-firing core
congruent to `2` modulo `3` dies at its front row: the front law reads the core's own residue as
the digit two, at row two of the sheet `4 ^ (3 * core)`. -/
theorem never_firing_fire_front {core : Nat} (h : NeverFiringTower core) (h2 : core % 3 = 2) :
    False := by
  have hd : d (1 + 1 + 0) (4 ^ (3 ^ 1 * core)) = 2 := (front_law 1 core).trans h2
  exact h 1 0 hd

/-- **KILL TWO — THE FROZEN BAND** (the monolith's `never_firing_fire_frozen`).  A never-firing core
congruent to `1` modulo `9` dies at its frozen row three: the window law reads the diagonal's
second trit `d 1 (7 * core) = 2`, at row three of the sheet `4 ^ (3 * core)`. -/
theorem never_firing_fire_frozen {core : Nat} (h : NeverFiringTower core) (h1 : core % 9 = 1) :
    False := by
  have ho := R8C.cut_digits 1 core 1
  obtain ⟨t, ht⟩ := R8C.cut_word_linear 1 core
  have hw : d 1 (R8C.omegaCutWord 1 core) = d 1 (e 1 * core) := by
    rw [ht, digit_add_multiple _ _ 1 1 (by omega)]
  have he1 : e 1 = 7 := by decide
  have hd : d 1 (7 * core) = 2 := by
    have h7m : (7 * core) % 9 = 7 := by rw [Nat.mul_mod, h1]
    rw [digit3_eq_mod_slice, show (3 : Nat) ^ (1 + 1) = 9 from by decide,
      show (3 : Nat) ^ 1 = 3 from by decide, h7m]
  rw [hw, he1, hd] at ho
  exact h 1 1 ho

/-- **KILL THREE — THE DEEP CUT AT ROW FIVE** (the monolith's `never_firing_fire_deepA`).  A
never-firing core congruent to `4` modulo `9` is pinned by the six-point congruence to
`core ≡ 58 (mod 243)`; the sheet `4 ^ (3 * core)` then fires its digit two at trit three — row five
— by the kernel-checked residue `4 ^ 174 ≡ 496 (mod 729)`. -/
theorem never_firing_fire_deepA {core : Nat} (h : NeverFiringTower core) (h4 : core % 9 = 4) :
    False := by
  have hfree : core % 3 = 1 ∨ core % 3 = 2 := by omega
  have hpin := never_firing_level5_pin hfree h
  have ht0 : core % 3 = 1 := by omega
  have ht1 : d 1 (7 * core) = 0 := by
    have h7m : (7 * core) % 9 = 1 := by rw [Nat.mul_mod, h4]
    rw [digit3_eq_mod_slice, show (3 : Nat) ^ (1 + 1) = 9 from by decide,
      show (3 : Nat) ^ 1 = 3 from by decide, h7m]
  rw [ht0, ht1] at hpin
  have hL4m : e 4 % 243 = 178 := lteCoeff_four_mod
  have h113c : (2 * e 4) % 243 = 113 := by rw [Nat.mul_mod, hL4m]
  have hme : (2 * e 4 * core) % 243 = (113 * core) % 243 := mul_congr_mod _ _ core _ h113c
  rw [add_congr_mod _ _ 9 _ hme] at hpin
  have hA : (113 * core + 7) % 243 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨(113 * core + 9) / 243, ?_⟩
    have hd := Nat.div_add_mod (113 * core + 9) 243
    rw [hpin] at hd
    omega
  have hcore := pin_of_113 hA
  have hexp : 4 ^ (3 * core) % 729 = 496 := by
    have h36 : (3 : Nat) ^ 6 = 729 := by decide
    have h35 : (3 : Nat) ^ 5 = 243 := by decide
    have hmod := Nat.mod_add_mod core 243
    have hsplit : 3 * core = 174 + 3 ^ 5 * (3 * (core / 243)) := by omega
    have hr : 4 ^ (174 + 3 ^ 5 * (3 * (core / 243))) % 3 ^ 6 = 4 ^ 174 % 3 ^ 6 :=
      R1A.roof_mod 174 (3 * (core / 243)) 5
    have hf : 4 ^ 174 % 3 ^ 6 = 496 := four_pow_174_mod
    rw [hsplit, ← h36, hr, hf]
  have hd : d (1 + 1 + 3) (4 ^ (3 ^ 1 * core)) = 2 := by
    have hs := digit3_eq_mod_slice (4 ^ (3 ^ 1 * core)) 5
    have h5 : (1 : Nat) + 1 + 3 = 5 := by decide
    have h31 : (3 : Nat) ^ 1 = 3 := by decide
    rw [h5, hs, show (3 : Nat) ^ (5 + 1) = 729 from by decide,
      show (3 : Nat) ^ 5 = 243 from by decide, h31, hexp]
  exact h 1 3 hd

/-- **KILL FOUR — THE DEEP CUT AT ROW SIX** (the monolith's `never_firing_fire_deepB`).  A
never-firing core congruent to `7` modulo `9` is pinned by the six-point congruence to
`core ≡ 43 (mod 243)`; the sheet `4 ^ (3 * core)` then fires its digit two at trit four — row six
— by the kernel-checked residue `4 ^ 129 ≡ 1495 (mod 2187)`. -/
theorem never_firing_fire_deepB {core : Nat} (h : NeverFiringTower core) (h7 : core % 9 = 7) :
    False := by
  have hfree : core % 3 = 1 ∨ core % 3 = 2 := by omega
  have hpin := never_firing_level5_pin hfree h
  have ht0 : core % 3 = 1 := by omega
  have ht1 : d 1 (7 * core) = 1 := by
    have h7m : (7 * core) % 9 = 4 := by rw [Nat.mul_mod, h7]
    rw [digit3_eq_mod_slice, show (3 : Nat) ^ (1 + 1) = 9 from by decide,
      show (3 : Nat) ^ 1 = 3 from by decide, h7m]
  rw [ht0, ht1] at hpin
  have hL4m : e 4 % 243 = 178 := lteCoeff_four_mod
  have h113c : (2 * e 4) % 243 = 113 := by rw [Nat.mul_mod, hL4m]
  have hme : (2 * e 4 * core) % 243 = (113 * core) % 243 := mul_congr_mod _ _ core _ h113c
  rw [add_congr_mod _ _ 9 _ hme] at hpin
  have hA : (113 * core + 1) % 243 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨(113 * core + 9) / 243, ?_⟩
    have hd := Nat.div_add_mod (113 * core + 9) 243
    rw [hpin] at hd
    omega
  have hcore := pin_of_113' hA
  have hexp : 4 ^ (3 * core) % 2187 = 1495 := by
    have h37 : (3 : Nat) ^ 7 = 2187 := by decide
    have h36 : (3 : Nat) ^ 6 = 729 := by decide
    have hmod := Nat.mod_add_mod core 243
    have hsplit : 3 * core = 129 + 3 ^ 6 * (core / 243) := by omega
    have hr : 4 ^ (129 + 3 ^ 6 * (core / 243)) % 3 ^ 7 = 4 ^ 129 % 3 ^ 7 :=
      R1A.roof_mod 129 (core / 243) 6
    have hf : 4 ^ 129 % 3 ^ 7 = 1495 := four_pow_129_mod
    rw [hsplit, ← h37, hr, hf]
  have hd : d (1 + 1 + 4) (4 ^ (3 ^ 1 * core)) = 2 := by
    have hs := digit3_eq_mod_slice (4 ^ (3 ^ 1 * core)) 6
    have h6 : (1 : Nat) + 1 + 4 = 6 := by decide
    have h31 : (3 : Nat) ^ 1 = 3 := by decide
    rw [h6, hs, show (3 : Nat) ^ (6 + 1) = 2187 from by decide,
      show (3 : Nat) ^ 6 = 729 from by decide, h31, hexp]
  exact h 1 4 hd

/-- **THE TOWER DUST IS EMPTY** (the monolith's `tower_dust_empty`).  No three-free core has a
never-firing tower: every core's multiplicative-three tower meets its ternary digit two.  The six
residue classes of `core % 9` each die — three at the front row, one in the frozen band, two by the
kernel-checked deep cuts. -/
theorem tower_dust_empty (core : Nat) (hfree : ¬ 3 ∣ core) : ¬ NeverFiringTower core := by
  intro h
  rcases Nat.lt_trichotomy (core % 3) 1 with hlt | heq | hgt
  · exact hfree (Nat.dvd_of_mod_eq_zero (by omega))
  · have h9 : core % 9 < 9 := Nat.mod_lt core (by decide)
    rcases Nat.lt_trichotomy (core % 9) 1 with hlt9 | heq9 | hgt9
    · exact hfree (Nat.dvd_trans (by decide : (3 : Nat) ∣ 9) (Nat.dvd_of_mod_eq_zero (by omega)))
    · exact never_firing_fire_frozen h (by omega)
    · rcases Nat.lt_trichotomy (core % 9) 4 with hlt4 | heq4 | hgt4
      · omega
      · exact never_firing_fire_deepA h (by omega)
      · rcases Nat.lt_trichotomy (core % 9) 7 with hlt7 | heq7 | hgt7
        · omega
        · exact never_firing_fire_deepB h (by omega)
        · omega
  · exact never_firing_fire_front h (by omega)

/-! ### Part 8 — the tower dust receipt -/

/-- **THE TOWER DUST EXTERMINATION, ASSEMBLED** (the monolith's `the_tower_dust_is_empty_receipt`).
(1) No three-free core has a never-firing tower.  (2) The same for a core that is `1` or `2` modulo
three.  (3) The act is equivalent to the absence of Cantorian exponents from eight on.  (4) The final
socket stands: no Cantorian exponent from eight on implies the monolith's residual input. -/
theorem the_tower_dust_is_empty_receipt :
    (∀ core : Nat, ¬ 3 ∣ core → ¬ NeverFiringTower core) ∧
    (∀ core : Nat, core % 3 = 1 ∨ core % 3 = 2 → ¬ NeverFiringTower core) ∧
    (R10A.EvenLoud ↔ ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K) ∧
    (∀ _h : ¬ ∃ K : Nat, 8 ≤ K ∧ CantorianPower K, R8C.TailF) :=
  ⟨tower_dust_empty,
    fun core hfree => tower_dust_empty core (by omega),
    the_act_iff_no_cantorian, hTailF_of_no_cantorian⟩

/-! ### Audit: axioms of every theorem in this file -/

#print axioms comparator_of_even_digit_two
#print axioms even_digit_two_of_comparator
#print axioms comparator_iff_even_digit_two
#print axioms climb_route
#print axioms climb_even_route
#print axioms eternally_shadowed_iff_no_digit_two
#print axioms THE_REMAINING_CONTENT
#print axioms remaining_content_iff_gate
#print axioms remaining_content_iff_r9c
#print axioms eternally_shadowed_iff_shadow
#print axioms eternally_shadowed_iff_r9c
#print axioms eternally_shadowed_iff_cantorian
#print axioms cantorian_iff_shadow
#print axioms pow4_mod3
#print axioms noTernaryTwo_of_forall_digit
#print axioms cantorian_no_two
#print axioms the_act_iff_no_cantorian
#print axioms hTailF_of_no_cantorian
#print axioms cantorian_zero
#print axioms cantorian_one
#print axioms cantorian_four
#print axioms not_cantorian_two
#print axioms not_cantorian_three
#print axioms not_cantorian_five
#print axioms not_cantorian_six
#print axioms not_cantorian_seven
#print axioms cantorian_survivors_below_eight
#print axioms cantorian_below_three_pow
#print axioms cantorian_set_iff_erdos
#print axioms front_law
#print axioms pair_law
#print axioms climb_member_of_wave3_deep
#print axioms member_eighteen
#print axioms climb_witness_eighteen
#print axioms pow_ge_self
#print axioms wave3_deep_unbounded
#print axioms prefaced_window_law
#print axioms prefaced_window_full
#print axioms prefaced_window_sliced
#print axioms every_row_is_read
#print axioms digit3_one_of_mod9
#print axioms digit3_one_of_preface
#print axioms dust_row_two
#print axioms dust_row_three
#print axioms dust_row_four_one
#print axioms dust_row_four_four
#print axioms dust_fire_row_two
#print axioms dust_fire_row_three
#print axioms dust_fire_row_four
#print axioms no22_of_digit_two
#print axioms no22_of_cascade
#print axioms the_completed_read_receipt
#print axioms omegaCutWord_one
#print axioms digit3_eq_mod_slice
#print axioms digit3_of_top_third
#print axioms digit3_of_mid_range
#print axioms omega_geo_mod3
#print axioms omega_cut_word_mod3
#print axioms omega_cut_word_cube_lift_exact
#print axioms omega_cut_word_lift_one
#print axioms hwin_of_never_firing
#print axioms hdust_of_never_firing
#print axioms omega_window_dodge_escalates
#print axioms omega_dust_shape_middle_third
#print axioms never_firing_diagonal_all_ones
#print axioms mod_slice_up
#print axioms mul_congr_mod
#print axioms add_congr_mod
#print axioms e_stable
#print axioms never_firing_level5_pin
#print axioms pin_of_113
#print axioms pin_of_113'
#print axioms lteCoeff_one
#print axioms lteCoeff_four_mod
#print axioms four_pow_174_mod
#print axioms four_pow_129_mod
#print axioms never_firing_fire_front
#print axioms never_firing_fire_frozen
#print axioms never_firing_fire_deepA
#print axioms never_firing_fire_deepB
#print axioms tower_dust_empty
#print axioms the_tower_dust_is_empty_receipt

end R14B
