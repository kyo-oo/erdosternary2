
/-! ## 11. How far the amplification reaches — and where it stops -/

theorem op114_pc_rows_zero_aboveS (p : Nat) (hp : 1 ≤ p) : gstDigitS (4^0) p = 0 := by
  unfold gstDigitS
  have hlt : (1:Nat) < 3^p := Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.div_eq_of_lt hlt]

/-- **SHARPNESS: the shared prefix is maximal.**  For every anchor `a` and level `s`, the
member `a + 3^s * b` with the dead trit `b = (5 - digit_{s+1}(4^a)) % 3 < 3` carries a digit
2 exactly at row `s+1`, the first row beyond the shared prefix.  The amplification law
cannot be extended by one row. -/
theorem op114_pc_prefix_is_maximalS (s a : Nat) :
    ∃ b, b < 3 ∧ gstDigitS (4^(a + 3^s * b)) (s+1) = 2 := by
  have hd : gstDigitS (4^a) (s+1) < 3 := op114_pc_digit_ltS _ _
  refine ⟨(5 - gstDigitS (4^a) (s+1)) % 3, Nat.mod_lt _ (by decide), ?_⟩
  rw [op114_pc_anchor_odometerS s a _]
  omega

/-- For a quiet anchor the dead-trit member is quiet in the shared rows `0..s` and loud
at row `s+1`. -/
theorem op114_pc_quiet_prefix_maximalS (s a : Nat) (ha : op114_pc_survivingS s a) :
    ∃ b, b < 3 ∧ op114_pc_quiet_rowsS (s+1) (a + 3^s * b) ∧ gstDigitS (4^(a + 3^s * b)) (s+1) = 2 := by
  obtain ⟨b, hb, htwo⟩ := op114_pc_prefix_is_maximalS s a
  refine ⟨b, hb, fun p hp => ?_, htwo⟩
  rw [op114_pc_rows_below_levelS s a b p (by omega)]
  exact ha p (by omega)

/-- **A CORE `2 (mod 3)` IS LOUD AT EVERY SCALE.**  `4^(3^s * core)` has digit 2 at row `s+1`. -/
theorem op114_pc_core_two_mod_three_loudS (s core : Nat) (hs : 1 ≤ s) (hc : core % 3 = 2) :
    gstDigitS (4^(3^s * core)) (s+1) = 2 := by
  have h := op114_pc_anchor_odometerS s 0 core
  rw [op114_pc_rows_zero_aboveS (s+1) (by omega), Nat.zero_add] at h
  refine Eq.trans h ?_
  rw [Nat.zero_add, hc]

/-- **THE SAME THREE-FREE CORE AT THE NEXT SCALE IS LOUD (core 1).**  `4^1` is quiet, but
`4^(3^s)` carries a digit 2 at row `s+2` for every `s >= 1`: the Navigation Constant
`Nav(s, 1) = c s` (L5102, L371) begins with the digits `7 = 21_3` (L424). -/
theorem op114_pc_core_one_loud_next_scaleS (s : Nat) (hs : 1 ≤ s) :
    gstDigitS (4^(3^s)) (s + 2) = 2 := by
  have hA : 4^(3^s) = 1 + 3^(s+1) * c s := lte_identity s hs
  have hc3 : c s % 3 = 1 := c_mod3 s hs
  have hc9 : c s % 9 = 7 := c_mod9 s hs
  have hsplit : 3^(s+1) * c s = 3^(s+2) * (c s / 3) + (c s % 3) * 3^(s+1) := by
    have h := op114_s4_trit_splitS (s+1) 0 (c s)
    exact h
  have h3 : 3^(s+2) = 3 * 3^(s+1) := by
    rw [show 3^(s+2) = 3^((s+1)+1) from congrArg (3^·) (by omega), Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 3^(s+1) := Nat.pow_pos (by decide : 0 < 3)
  have hlt : 1 + (c s % 3) * 3^(s+1) < 3^(s+2) := by
    rw [hc3, Nat.one_mul, h3]
    omega
  have hdiv : (1 + 3^(s+1) * c s) / 3^(s+2) = c s / 3 := by
    have hre : 1 + 3^(s+1) * c s = (1 + (c s % 3) * 3^(s+1)) + 3^(s+2) * (c s / 3) := by
      rw [hsplit, ← Nat.add_assoc]
      exact Nat.add_right_comm _ _ _
    rw [hre, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3)), Nat.div_eq_of_lt hlt,
      Nat.zero_add]
  unfold gstDigitS
  rw [hA, hdiv]
  have h9 : 9 * (c s / 9) + c s % 9 = c s := Nat.div_add_mod (c s) 9
  omega

/-- **THE QUIET CORE.**  If `K = 3^s * core` is Cantorian, the Navigation Constant
`gstNavigationConstant s core` (L5102) has no digit 2 at any row: a counterexample is a
quiet core (S4OdometerCutLaw.lean L20: `digit_k Nav = digit_{s+k+1}` of the power). -/
theorem op114_pc_cantorian_core_quietS (s core : Nat)
    (hK : GSTClimbInfiniteFamily.CantorianPower (3^s * core)) (j : Nat) :
    gstDigitS (gstNavigationConstant s core) j ≠ 2 := by
  rw [op114_s4_navigation_digit_is_power_digit s core j]
  exact (op114_pc_cantorian_iffS _).mp hK (s + j + 2) (s + j + 1) (by omega)

/-- **The target in the repository's vocabulary.**  "Every `4^K`, `K >= 5`, has a digit 2"
is exactly "no Cantorian exponent from 5 on". -/
theorem op114_pc_target_iff_no_cantorianS :
    (∀ K : Nat, 5 ≤ K → noTernaryTwo (4^K) = false)
      ↔ ¬ ∃ K : Nat, 5 ≤ K ∧ GSTClimbInfiniteFamily.CantorianPower K := by
  constructor
  · intro h hK
    obtain ⟨K, hK5, hKc⟩ := hK
    rw [op114_pc_cantorian_iff_no_twoS K, h K hK5] at hKc
    exact Bool.noConfusion hKc
  · intro h K hK5
    by_cases hKc : GSTClimbInfiniteFamily.CantorianPower K
    · exact absurd ⟨K, hK5, hKc⟩ h
    · have hex : ∃ p : Nat, 1 ≤ p ∧ gstDigitS (4^K) p = 2 := by
        by_cases hex : ∃ p : Nat, 1 ≤ p ∧ gstDigitS (4^K) p = 2
        · exact hex
        · exact absurd (fun p hp1 htwo => hex ⟨p, hp1, htwo⟩) hKc
      obtain ⟨p, _, hp2⟩ := hex
      exact op114_pc_no_two_false_of_digitS K p hp2

#print axioms op114_pc_rows_zero_aboveS
#print axioms op114_pc_prefix_is_maximalS
#print axioms op114_pc_quiet_prefix_maximalS
#print axioms op114_pc_core_two_mod_three_loudS
#print axioms op114_pc_core_one_loud_next_scaleS
#print axioms op114_pc_cantorian_core_quietS
#print axioms op114_pc_target_iff_no_cantorianS
