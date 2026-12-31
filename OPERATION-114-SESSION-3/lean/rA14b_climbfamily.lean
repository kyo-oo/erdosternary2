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

Every statement was checked with exact integer arithmetic (`../scripts/r14b_check.py`, `python3 -I`).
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
    R1D.noTernaryTwo n = true := (R1D.quiet_iff_no_two n).mpr h

/-- Cantorian powers pass `noTernaryTwo`: the core is exactly the set of clean powers (the monolith's
`cantorian_no_two`). -/
theorem cantorian_no_two (K : Nat) (h : CantorianPower K) : R1D.noTernaryTwo (4 ^ K) = true := by
  apply (R1D.quiet_iff_no_two (4 ^ K)).mpr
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
    exact (cantorian_iff_shadow m).trans (h m)
  · intro h m
    exact (cantorian_iff_shadow m).symm.trans (h m)

/-! ### Part 2 — the infinite climb family -/

/-- THE FRONT LAW (the monolith's `GSTTheAct.front_law`).  At the cut `v`, row `v + 1` of
`4 ^ (3 ^ v * a)` is `a % 3`: from column `v + 1` upward the power reads the reduced exponent
through the cut word, whose first trit is `a` times the unit `e v ≡ 1 (mod 3)`. -/
theorem front_law (v a : Nat) : d (v + 1) (4 ^ (3 ^ v * a)) = a % 3 := by
  have h := R8C.cut_digits v a 0
  rw [Nat.add_zero] at h
  obtain ⟨t, ht⟩ := R8C.cut_word_linear v a
  have hp : 3 ^ (v + 1) * t = 3 * (3 ^ v * t) := by rw [Nat.pow_succ]; nring
  rw [h, ht, R1D.d_zero, hp, Nat.add_mul_mod_self_left, Nat.mul_mod, e_mod_three, Nat.mul_one,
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
    rw [Nat.pow_zero, Nat.mod_eq_of_lt (R5B.three_pow_succ_gt_one v)] at h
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

end R14B
