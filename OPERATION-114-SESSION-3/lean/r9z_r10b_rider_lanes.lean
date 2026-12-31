/-
r9z_r10b_rider_lanes.lean — SELECTOR ROUND r10b — THE THIN LOCK IS THE RIDER CORE; THE TWO CITATION LANES
IN TERMS OF THE RIDER CORES (Operation 114, session 3).

THE NAME.  The lane builds its files in alphabetical order (`ls *.lean | sort`) and a file may import only
files built before it.  `r10b_rider.lean` sorts before every round file (`r10b` < `r1a`), so it imports
`spine` alone and carries the rider core itself.  This companion file sorts right after
`r9c_separation.lean` (`r9z`), imports `r10b_rider` and `r6a_selector`, and continues the namespace R10B.

Lean 4.33.0-rc2 core only.  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option (the default stays in force); the kernel evaluates closed constants only
(level 4 of the six riders against the numbers 1, 2, 4).

Contents.
  Section 1 — the thin lock is the rider core: `thin_iff_all_levels` (no hypothesis on u), `thin_unique`.
  Section 2 — the two citation lanes in terms of the rider cores: `sixRider_sign`, `pinnedRider_sign`,
  `SixExclusionLane'`, `ParityStaircaseLane'`, `six_exclusion_lane_iff`, `parity_staircase_lane_iff`.
  Section 3 — the lanes on the exponents m ≥ 5: `SixExclusionLane5`, `ParityStaircaseLane5`,
  `small_covered_core` (the covered cores below 5 are 1, 2, 4), `small_cores_not_level_four` (none of them
  is a rider core: each fails the level-4 congruence), `six_exclusion_lane5_iff`,
  `parity_staircase_lane5_iff`.

Exact arithmetic (`../scripts/r10b_check.py`): on all u < 3 ^ 12 the thin lock through level 12 holds
exactly for u = riderCore s m' 12 (3 188 646 instances), and on all m < 3 ^ 12 the hypothesis of each lane
instance (thin covered core) holds exactly when the covered core agrees with the rider core at every level
(4 264 638 instances).

Refuted forms (exact arithmetic, smallest counterexamples):
  * "`Thin s m' u ↔ ∀ n, u % 3 ^ n = riderCore s m' n` without `s = 0 ∨ s = 1`": at (s, m', u) = (2, 1, 2)
    the right side holds (riderCore 2 1 n = riderCore 0 1 n, and 2 is its level-1 value) but `Thin 2 1 2`
    is false (neither branch of the disjunction applies for s = 2).
  * "the small covered cores are thin for no rider below level 4": the core 1 of the exponent m = 1 passes
    the levels 1, 2, 3 for the rider +5 = (0, 5) and dies at level 4; the core 4 of the exponent m = 4
    passes the levels 1, 2, 3 for the pin -7 = (1, 7) and dies at level 4.  Level 4 is the first level that
    refutes 1, 2 and 4 for all six riders (`small_cores_not_level_four`).
-/

import r10b_rider
import r6a_selector

set_option maxHeartbeats 1000000

namespace R10B
/-! ### Section 1 — the thin lock is the rider core -/

/-- THE THIN LOCK IS THE RIDER CORE.  For a sign s ∈ {0, 1}, R6A's thin lock holds for u exactly when u is
congruent to the rider core at every level.  No hypothesis on u is needed: the right side says that the
3-adic rider core is the natural number u. -/
theorem thin_iff_all_levels (s m' u : Nat) (hs : s = 0 ∨ s = 1) :
    R6A.Thin s m' u ↔ ∀ n, u % 3 ^ n = riderCore s m' n := by
  constructor
  · intro hthin n
    by_cases hn : n = 0
    · subst hn
      rw [riderCore_zero, Nat.pow_zero, Nat.mod_one]
    · have hlev : ThinLevel s m' n u := by
        rcases hthin n (by omega) with ⟨h1, hdvd⟩ | ⟨h0, hcongr⟩
        · rw [h1]; exact (level_one_iff m' n u).mpr (Nat.mod_eq_zero_of_dvd hdvd)
        · rw [h0]; exact (level_zero_iff m' n u).mpr hcongr
      exact (level_iff_core s m' n u).mp hlev
  · intro h i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hlev : ThinLevel s m' (n + 1) u := (level_iff_core s m' (n + 1) u).mpr (h (n + 1))
    rcases hs with h0 | h1
    · refine Or.inr ⟨h0, ?_⟩
      rw [h0] at hlev
      exact (level_zero_iff m' (n + 1) u).mp hlev
    · refine Or.inl ⟨h1, ?_⟩
      rw [h1] at hlev
      exact Nat.dvd_of_mod_eq_zero ((level_one_iff m' (n + 1) u).mp hlev)

/-- THE THIN CORE IS UNIQUE.  Two natural numbers satisfying the thin lock for the same rider coincide. -/
theorem thin_unique (s m' u v : Nat) (hu : R6A.Thin s m' u) (hv : R6A.Thin s m' v) : u = v := by
  have hs : s = 0 ∨ s = 1 := by
    rcases Nat.lt_or_ge s 2 with h | h
    · omega
    · rcases hu 1 (by omega) with ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
  have h1 := (thin_iff_all_levels s m' u hs).mp hu (u + v)
  have h2 := (thin_iff_all_levels s m' v hs).mp hv (u + v)
  have hpow : 3 ^ (u + v) = 3 ^ u * 3 ^ v := Nat.pow_add 3 u v
  have hpu : u < 3 ^ (u + v) := by
    have h := lt_three_pow u
    have h1 : 1 ≤ 3 ^ v := three_pow_pos v
    have hle : 3 ^ u * 1 ≤ 3 ^ u * 3 ^ v := Nat.mul_le_mul_left (3 ^ u) h1
    rw [Nat.mul_one] at hle
    omega
  have hpv : v < 3 ^ (u + v) := by
    have h := lt_three_pow v
    have h1 : 1 ≤ 3 ^ u := three_pow_pos u
    have hle : 3 ^ v * 1 ≤ 3 ^ v * 3 ^ u := Nat.mul_le_mul_left (3 ^ v) h1
    rw [Nat.mul_one, Nat.mul_comm (3 ^ v) (3 ^ u)] at hle
    omega
  rw [Nat.mod_eq_of_lt hpu] at h1
  rw [Nat.mod_eq_of_lt hpv] at h2
  exact h1.trans h2.symm

/-! ### Section 2 — the two citation lanes in terms of the rider cores -/

/-- Every non-pinned rider has a sign in {0, 1}. -/
theorem sixRider_sign (s m' : Nat) (h : R6A.SixRider s m') : s = 0 ∨ s = 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

/-- Every pinned rider has a sign in {0, 1}. -/
theorem pinnedRider_sign (s m' : Nat) (h : R6A.PinnedRider s m') : s = 0 ∨ s = 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inr h
  · exact Or.inr h

/-- THE SIX-EXCLUSION LANE IN TERMS OF THE RIDER CORES.  If a covered representation `(c, k, j)` of `m`
has a natural core `j * 4 ^ c` that agrees with the rider core of one of the four non-pinned riders at
every level, then `m` is not a shadow.  Equivalent to `R6A.SixExclusionLane` (`six_exclusion_lane_iff`). -/
def SixExclusionLane' : Prop :=
  ∀ m c k j : Nat, R6A.CoveredAnchor m c k j → ∀ s m' : Nat, R6A.SixRider s m' →
    (∀ n, (j * 4 ^ c) % 3 ^ n = riderCore s m' n) → ¬ R4D.Shadow m

/-- THE PARITY-STAIRCASE LANE IN TERMS OF THE RIDER CORES.  If a covered representation `(c, k, j)` of `m`
has a natural core `j * 4 ^ c` that agrees with the rider core of one of the two pinned riders at every
level, then `m` is not a shadow.  Equivalent to `R6A.ParityStaircaseLane`
(`parity_staircase_lane_iff`). -/
def ParityStaircaseLane' : Prop :=
  ∀ m c k j : Nat, R6A.CoveredAnchor m c k j → ∀ s m' : Nat, R6A.PinnedRider s m' →
    (∀ n, (j * 4 ^ c) % 3 ^ n = riderCore s m' n) → ¬ R4D.Shadow m

/-- THE RESTATEMENT IS FAITHFUL (six exclusion): the rider-core form of the lane is equivalent to the
thin-lock form of r6a_selector.lean. -/
theorem six_exclusion_lane_iff : SixExclusionLane' ↔ R6A.SixExclusionLane := by
  constructor
  · intro H m c k j hcov s m' hr hthin
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (sixRider_sign s m' hr)).mp hthin)
  · intro H m c k j hcov s m' hr hagrees
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (sixRider_sign s m' hr)).mpr hagrees)

/-- THE RESTATEMENT IS FAITHFUL (parity staircase): the rider-core form of the lane is equivalent to the
thin-lock form of r6a_selector.lean. -/
theorem parity_staircase_lane_iff : ParityStaircaseLane' ↔ R6A.ParityStaircaseLane := by
  constructor
  · intro H m c k j hcov s m' hr hthin
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (pinnedRider_sign s m' hr)).mp hthin)
  · intro H m c k j hcov s m' hr hagrees
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (pinnedRider_sign s m' hr)).mpr hagrees)


/-! ### Section 3 — the lanes on the exponents m ≥ 5, and the small covered cores -/

/-- THE SIX-EXCLUSION LANE ON THE EXPONENTS ≥ 5.  The rider-core form of the lane, restricted to the
covered representations of the exponents m ≥ 5.  Equivalent to `R6A.SixExclusionLane`
(`six_exclusion_lane5_iff`): below 5 the covered cores are 1, 2 and 4, and none of them is a rider core. -/
def SixExclusionLane5 : Prop :=
  ∀ m c k j : Nat, R6A.CoveredAnchor m c k j → 5 ≤ m → ∀ s m' : Nat, R6A.SixRider s m' →
    (∀ n, (j * 4 ^ c) % 3 ^ n = riderCore s m' n) → ¬ R4D.Shadow m

/-- THE PARITY-STAIRCASE LANE ON THE EXPONENTS ≥ 5.  The rider-core form of the lane, restricted to the
covered representations of the exponents m ≥ 5.  Equivalent to `R6A.ParityStaircaseLane`
(`parity_staircase_lane5_iff`). -/
def ParityStaircaseLane5 : Prop :=
  ∀ m c k j : Nat, R6A.CoveredAnchor m c k j → 5 ≤ m → ∀ s m' : Nat, R6A.PinnedRider s m' →
    (∀ n, (j * 4 ^ c) % 3 ^ n = riderCore s m' n) → ¬ R4D.Shadow m

/-- THE SMALL COVERED CORES.  The natural core j * 4 ^ c of a covered representation of an exponent
m < 5 is 1, 2 or 4 (m = 1 has the core 1, m = 2 the core 2, m = 3 and m = 4 the core 4). -/
theorem small_covered_core {m c k j u : Nat} (hcov : R6A.CoveredAnchor m c k j) (hm : m < 5)
    (hu : u = j * 4 ^ c) : u = 1 ∨ u = 2 ∨ u = 4 := by
  obtain ⟨heq, hanch, _, hdeg, hj⟩ := hcov
  have hj1 : 1 ≤ j := by
    rcases Nat.lt_or_ge j 1 with h | h
    · exact (hj (by omega)).elim
    · exact h
  have hmul : 3 ^ k * j = m - c := by omega
  have hpos : 0 < 3 ^ k := three_pow_pos k
  have hlej : 3 ^ k ≤ 3 ^ k * j := by
    have h := Nat.mul_le_mul_left (3 ^ k) hj1
    rw [Nat.mul_one] at h
    exact h
  have hj4 : j ≤ 4 := by
    have h1 : j * 1 ≤ j * 3 ^ k := Nat.mul_le_mul_left j (three_pow_pos k)
    rw [Nat.mul_one, Nat.mul_comm j (3 ^ k)] at h1
    omega
  rcases hanch with h0 | h1 | h4
  · -- c = 0: the core is j, and 3 ^ k * j = m ≤ 4 with 3 ∤ j
    rw [h0] at hmul heq hu
    simp only [Nat.sub_zero] at hmul
    simp only [Nat.pow_zero, Nat.mul_one] at hu
    have hj' : j = 1 ∨ j = 2 ∨ j = 4 := by omega
    rcases hj' with h | h | h
    · exact Or.inl (hu.trans h)
    · exact Or.inr (Or.inl (hu.trans h))
    · exact Or.inr (Or.inr (hu.trans h))
  · -- c = 1: deg 1 = 1 ≤ k, so 3 ≤ 3 ^ k, and 3 ^ k * j = m - 1 ≤ 3 forces j = 1; the core is 1 * 4 = 4
    rw [h1] at hmul heq hu hdeg
    have hk : 1 ≤ k := hdeg
    have hk3 : 3 ≤ 3 ^ k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hmod : 3 ^ (k' + 1) % 3 = 0 := pow3_succ_mod k'
      have hpos : 0 < 3 ^ (k' + 1) := three_pow_pos (k' + 1)
      omega
    have hj1' : j = 1 := by
      rcases Nat.lt_or_ge j 2 with h | h
      · omega
      · exfalso
        have hmul2 := Nat.mul_le_mul_left (3 ^ k) h
        omega
    rw [hj1'] at hu
    simp only [Nat.pow_one, Nat.one_mul] at hu
    exact Or.inr (Or.inr hu)
  · -- c = 4: 3 ^ k * j = m - 4 = 0, impossible since 3 ^ k ≤ 3 ^ k * j
    rw [h4] at hmul heq
    omega

/-- NONE OF THE SMALL COVERED CORES IS A RIDER CORE.  For each of the six riders, the numbers 1, 2 and 4
fail the level-4 congruence (kernel-evaluated; level 4 reads e 3 = (4 ^ 27 - 1) / 81). -/
theorem small_cores_not_level_four (s m' u : Nat)
    (hr : R6A.SixRider s m' ∨ R6A.PinnedRider s m') (hu : u = 1 ∨ u = 2 ∨ u = 4) :
    ¬ (2 * u * e (4 - 1)) % 3 ^ 4 = target s m' 4 := by
  rcases hu with rfl | rfl | rfl
  · rcases hr with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hr with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hr with
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- THE LANE ON m ≥ 5 IS THE LANE (six exclusion).  Restricting the covered representations to the
exponents m ≥ 5 does not change the lane: below 5 the hypotheses are contradictory. -/
theorem six_exclusion_lane5_iff : SixExclusionLane5 ↔ R6A.SixExclusionLane := by
  constructor
  · intro H m c k j hcov s m' hr hthin
    have hagrees := (thin_iff_all_levels s m' (j * 4 ^ c) (sixRider_sign s m' hr)).mp hthin
    by_cases hm : 5 ≤ m
    · exact H m c k j hcov hm s m' hr hagrees
    · exfalso
      have hcore := small_covered_core hcov (by omega) rfl
      have hlev : (2 * (j * 4 ^ c) * e (4 - 1)) % 3 ^ 4 = target s m' 4 :=
        (level_iff_core s m' 4 (j * 4 ^ c)).mpr (hagrees 4)
      rcases hcore with h | h | h
      · exact small_cores_not_level_four s m' 1 (Or.inl hr) (Or.inl rfl) (by rw [h] at hlev; exact hlev)
      · exact small_cores_not_level_four s m' 2 (Or.inl hr) (Or.inr (Or.inl rfl))
          (by rw [h] at hlev; exact hlev)
      · exact small_cores_not_level_four s m' 4 (Or.inl hr) (Or.inr (Or.inr rfl))
          (by rw [h] at hlev; exact hlev)
  · intro H m c k j hcov _ s m' hr hagrees
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (sixRider_sign s m' hr)).mpr hagrees)

/-- THE LANE ON m ≥ 5 IS THE LANE (parity staircase). -/
theorem parity_staircase_lane5_iff : ParityStaircaseLane5 ↔ R6A.ParityStaircaseLane := by
  constructor
  · intro H m c k j hcov s m' hr hthin
    have hagrees := (thin_iff_all_levels s m' (j * 4 ^ c) (pinnedRider_sign s m' hr)).mp hthin
    by_cases hm : 5 ≤ m
    · exact H m c k j hcov hm s m' hr hagrees
    · exfalso
      have hcore := small_covered_core hcov (by omega) rfl
      have hlev : (2 * (j * 4 ^ c) * e (4 - 1)) % 3 ^ 4 = target s m' 4 :=
        (level_iff_core s m' 4 (j * 4 ^ c)).mpr (hagrees 4)
      rcases hcore with h | h | h
      · exact small_cores_not_level_four s m' 1 (Or.inr hr) (Or.inl rfl) (by rw [h] at hlev; exact hlev)
      · exact small_cores_not_level_four s m' 2 (Or.inr hr) (Or.inr (Or.inl rfl))
          (by rw [h] at hlev; exact hlev)
      · exact small_cores_not_level_four s m' 4 (Or.inr hr) (Or.inr (Or.inr rfl))
          (by rw [h] at hlev; exact hlev)
  · intro H m c k j hcov _ s m' hr hagrees
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (pinnedRider_sign s m' hr)).mpr hagrees)

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms thin_iff_all_levels
#print axioms thin_unique
#print axioms sixRider_sign
#print axioms pinnedRider_sign
#print axioms six_exclusion_lane_iff
#print axioms parity_staircase_lane_iff
#print axioms small_covered_core
#print axioms small_cores_not_level_four
#print axioms six_exclusion_lane5_iff
#print axioms parity_staircase_lane5_iff

end R10B
