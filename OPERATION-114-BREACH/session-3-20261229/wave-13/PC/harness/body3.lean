/-! ## 5. The amplification law -/

/-- Quietness of the rows `0..q` of `4^(m + 3^q * t)` is quietness of the rows of `4^m`. -/
theorem op114_pc_quiet_rows_periodicS (q m t : Nat) :
    op114_pc_quiet_rowsS (q+1) (m + 3^q * t) ↔ op114_pc_quiet_rowsS (q+1) m := by
  constructor <;> intro h p hp
  · rw [← op114_pc_digit_periodicS q m t p (by omega)]; exact h p hp
  · rw [op114_pc_digit_periodicS q m t p (by omega)]; exact h p hp

/-- **THE AMPLIFICATION LAW.**  If `4^a` has no digit 2 in its first `R` rows (`R <= s + 1`),
then every member `a + 3^s * b` of the level-`s` family has the SAME first `R` rows, digit for
digit, hence is free of digit 2 there.  Uniformity: `GSTBladeWave.wave_digit_periodic`. -/
theorem op114_pc_amplificationS (R a : Nat) (ha : op114_pc_quiet_rowsS R a) (s : Nat)
    (hs : R ≤ s + 1) (b : Nat) :
    op114_pc_quiet_rowsS R (a + 3^s * b)
      ∧ ∀ p, p < R → gstDigitS (4^(a + 3^s * b)) p = gstDigitS (4^a) p := by
  refine ⟨fun p hp => ?_, fun p hp => op114_pc_rows_below_levelS s a b p (by omega)⟩
  rw [op114_pc_rows_below_levelS s a b p (by omega)]
  exact ha p hp

/-- **CLASS UNIFORMITY.**  Below row `s + n + 1`, quietness of the level-`s` family member
`a + 3^s * b` depends only on the class `b` modulo `3^n`. -/
theorem op114_pc_class_uniformityS (s n a b : Nat) :
    op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * b)
      ↔ op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * (b % 3^n)) := by
  have hexp : a + 3^s * b = (a + 3^s * (b % 3^n)) + 3^(s + n) * (b / 3^n) := by
    have hprod : 3^s * b = 3^s * (b % 3^n) + 3^(s + n) * (b / 3^n) := by
      have hdm : 3^n * (b / 3^n) + b % 3^n = b := Nat.div_add_mod b (3^n)
      have e1 : 3^s * b = 3^s * (3^n * (b / 3^n) + b % 3^n) :=
        congrArg (fun z => 3^s * z) hdm.symm
      have e2 : 3^s * (3^n * (b / 3^n) + b % 3^n)
          = 3^s * (3^n * (b / 3^n)) + 3^s * (b % 3^n) := Nat.mul_add _ _ _
      have e3 : 3^s * (3^n * (b / 3^n)) = 3^(s + n) * (b / 3^n) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
      rw [e1, e2, e3, Nat.add_comm]
    rw [hprod, ← Nat.add_assoc]
  rw [hexp]
  exact op114_pc_quiet_rows_periodicS (s + n) _ _

/-! ## 6. Repository form: `noTernaryTwo` of the truncated power -/

theorem op114_pc_mod_add_multipleS (A Q : Nat) (hQ : Q % 3 = 0) : (A + Q) % 3 = A % 3 := by
  omega

/-- The truncated number `x % 3^R` has the digits of `x` below `R` and zero above. -/
theorem op114_pc_truncated_digitS (x : Nat) (R p : Nat) (hp : p < R) :
    gstDigitS (x % 3^R) p = gstDigitS x p := by
  have hdiv' : (x % 3^R + 3^p * (3^(R-p) * (x / 3^R))) / 3^p
      = (x % 3^R) / 3^p + 3^(R-p) * (x / 3^R) :=
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))
  have hpow : 3^p * 3^(R-p) = 3^R := by rw [← Nat.pow_add]; congr 1; omega
  have hsum : x % 3^R + 3^p * (3^(R-p) * (x / 3^R)) = x := by
    have e : 3^p * (3^(R-p) * (x / 3^R)) = 3^R * (x / 3^R) := by
      rw [← Nat.mul_assoc, hpow]
    rw [e]
    exact Nat.mod_add_div x (3^R)
  have hdiv : x / 3^p = (x % 3^R) / 3^p + 3^(R-p) * (x / 3^R) := by
    rw [← hdiv', hsum]
  have hz : 3^(R-p) * (x / 3^R) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 3 (show 1 ≤ R - p by omega) : 3^1 ∣ 3^(R-p)) _)
  unfold gstDigitS
  refine Eq.trans ((op114_pc_mod_add_multipleS ((x % 3^R) / 3^p) (3^(R-p) * (x / 3^R)) hz).symm) ?_
  congr 1
  exact hdiv.symm

theorem op114_pc_truncated_digit_zeroS (x : Nat) (R p : Nat) (hp : R ≤ p) :
    gstDigitS (x % 3^R) p = 0 := by
  unfold gstDigitS
  have hlt : x % 3^R < 3^p :=
    Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 3)))
      (Nat.pow_le_pow_right (by decide : 0 < 3) hp)
  rw [Nat.div_eq_of_lt hlt]

/-- **REPOSITORY FORM OF SURVIVAL.**  The first `R` rows of `4^K` are free of digit 2 iff the
truncated power `4^K % 3^R` passes the repository's own test `noTernaryTwo`. -/
theorem op114_pc_quiet_rows_iff_noTernaryTwoS (R K : Nat) :
    op114_pc_quiet_rowsS R K ↔ noTernaryTwo (4^K % 3^R) = true := by
  constructor
  · intro h
    refine GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit _ ?_
    intro p
    by_cases hp : p < R
    · show gstDigitS (4^K % 3^R) p ≠ 2
      rw [op114_pc_truncated_digitS (4^K) R p hp]
      exact h p hp
    · show gstDigitS (4^K % 3^R) p ≠ 2
      rw [op114_pc_truncated_digit_zeroS (4^K) R p (by omega)]
      decide
  · intro h p hp htwo
    have hd : (4^K % 3^R) / 3^p % 3 = 2 := by
      show gstDigitS (4^K % 3^R) p = 2
      rw [op114_pc_truncated_digitS (4^K) R p hp]
      exact htwo
    rw [has_two_imp_not_no_two (4^K % 3^R) (hasTernaryTwo_of_digit (4^K % 3^R) p hd)] at h
    exact Bool.noConfusion h

/-! ## 7. A counterexample in the repository's vocabulary: `CantorianPower` -/

/-- **The counterexample, row form.**  A Cantorian power (`GSTClimbInfiniteFamily.CantorianPower`,
L390) is an exponent whose power is quiet at every row count; row zero is always 1. -/
theorem op114_pc_cantorian_iffS (K : Nat) :
    GSTClimbInfiniteFamily.CantorianPower K ↔ ∀ R, op114_pc_quiet_rowsS R K := by
  constructor
  · intro h R p hp
    by_cases h0 : p = 0
    · subst h0; rw [op114_pc_row_zeroS]; decide
    · exact h p (by omega)
  · intro h p hp
    exact h (p+1) p (by omega)

theorem op114_pc_cantorian_iff_no_twoS (K : Nat) :
    GSTClimbInfiniteFamily.CantorianPower K ↔ noTernaryTwo (4^K) = true := by
  rw [op114_pc_cantorian_iffS]
  constructor
  · intro h
    exact GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit _ (fun p => h (p+1) p (by omega))
  · intro h R
    refine (op114_pc_quiet_rows_iff_noTernaryTwoS R K).mpr ?_
    refine GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit _ ?_
    intro p htwo
    by_cases hp : p < R
    · have hd : 4^K / 3^p % 3 = 2 := by
        show gstDigitS (4^K) p = 2
        rw [← op114_pc_truncated_digitS (4^K) R p hp]
        exact htwo
      rw [has_two_imp_not_no_two (4^K) (hasTernaryTwo_of_digit (4^K) p hd)] at h
      exact Bool.noConfusion h
    · have hz : gstDigitS (4^K % 3^R) p = 0 := op114_pc_truncated_digit_zeroS (4^K) R p (by omega)
      have h2 : gstDigitS (4^K % 3^R) p = 2 := htwo
      rw [hz] at h2
      exact absurd h2 (by decide)

/-- **A DIGIT 2 IS `noTernaryTwo = false`.** -/
theorem op114_pc_no_two_false_of_digitS (K p : Nat) (h : gstDigitS (4^K) p = 2) :
    noTernaryTwo (4^K) = false :=
  has_two_imp_not_no_two (4^K) (hasTernaryTwo_of_digit (4^K) p h)

/-- The exponent zero is Cantorian (`4^0 = 1`). -/
theorem op114_pc_quiet_rows_zeroS (R : Nat) : op114_pc_quiet_rowsS R 0 := by
  intro p hp
  by_cases h0 : p = 0
  · subst h0; rw [op114_pc_row_zeroS]; decide
  · unfold gstDigitS
    have hlt : (1:Nat) < 3^p := Nat.one_lt_pow (by omega) (by decide)
    rw [Nat.div_eq_of_lt hlt]
    decide

/-! ## 8. The amplification of one counterexample -/

/-- **ONE COUNTEREXAMPLE FORCES THE INFINITE FAMILY AT EVERY SCALE.**  If `K` is Cantorian,
then for every scale `s` and every `b` the exponent `K + 3^s * b` has the SAME rows `0..s` as
`4^K`, free of digit 2.  This is the strongest family the repository's low-end laws force. -/
theorem op114_pc_cantorian_amplificationS (K : Nat)
    (hK : GSTClimbInfiniteFamily.CantorianPower K) (s b : Nat) :
    op114_pc_quiet_rowsS (s+1) (K + 3^s * b)
      ∧ ∀ p, p ≤ s → gstDigitS (4^(K + 3^s * b)) p = gstDigitS (4^K) p := by
  obtain ⟨h1, h2⟩ := op114_pc_amplificationS (s+1) K ((op114_pc_cantorian_iffS K).mp hK (s+1)) s (Nat.le_refl _) b
  exact ⟨h1, fun p hp => h2 p (by omega)⟩

/-- **THE COUNTEREXAMPLE SITS ON A SURVIVING CLASS AT EVERY LEVEL.** -/
theorem op114_pc_cantorian_branchS (K : Nat) (hK : GSTClimbInfiniteFamily.CantorianPower K)
    (s : Nat) : op114_pc_survivingS s (K % 3^s) := by
  show op114_pc_quiet_rowsS (s+1) (K % 3^s)
  intro p hp
  have hexp : K % 3^s + 3^s * (K / 3^s) = K := by
    rw [Nat.add_comm]; exact Nat.div_add_mod K (3^s)
  have hrow : gstDigitS (4^(K % 3^s)) p = gstDigitS (4^K) p := by
    rw [← op114_pc_digit_periodicS s (K % 3^s) (K / 3^s) p (by omega), hexp]
  rw [hrow]
  exact (op114_pc_cantorian_iffS K).mp hK (p+1) p (by omega)

/-- **THE SAME FAMILY EXISTS UNCONDITIONALLY.**  For every scale `s` and every `b`, the power
`4^(3^s * b)` is quiet in rows `0..s` (they are the rows of `4^0 = 1`).  So "an infinite family
quiet below every row" is a theorem with no counterexample; the counterexample contributes
only the single integer `K` on the branch. -/
theorem op114_pc_unconditional_scale_familyS (s b : Nat) :
    op114_pc_quiet_rowsS (s+1) (3^s * b) := by
  have h := (op114_pc_amplificationS (s+1) 0 (op114_pc_quiet_rows_zeroS (s+1)) s (Nat.le_refl _) b).1
  rw [Nat.zero_add] at h
  exact h

/-- Row zero of every power of four is quiet. -/
theorem op114_pc_quiet_rows_oneS (K : Nat) : op114_pc_quiet_rowsS 1 K := by
  intro p hp
  have : p = 0 := by omega
  subst this
  rw [op114_pc_row_zeroS]
  decide

/-! ## 9. The last step: the happy climb -/

/-- **UNDER THE HAPPY CLIMB the digit 2 of any power `4^K` (`K >= 8`) lies above the quiet
prefix: if rows `0..s` are quiet, the climb's Happy cell is at a row `>= s+1`. -/
theorem op114_pc_climb_digit_above_prefixS
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (K : Nat) (hK : 8 ≤ K) (s : Nat) (hq : op114_pc_quiet_rowsS (s+1) K) :
    ∃ p, s + 1 ≤ p ∧ gstDigitS (4^K) p = 2 := by
  obtain ⟨p, hp, hcell⟩ := hClimb K hK
  refine ⟨p, ?_, hcell.1⟩
  by_cases hps : s + 1 ≤ p
  · exact hps
  · exfalso
    have h2 : gstDigitS (4^K) p = 2 := hcell.1
    exact hq p (by omega) h2

/-- **THE CLIMB FORBIDS EVERY COUNTEREXAMPLE FROM 8 ON.** -/
theorem op114_pc_climb_forbids_cantorianS
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (K : Nat) (hK : 8 ≤ K) : ¬ GSTClimbInfiniteFamily.CantorianPower K := by
  intro hKc
  obtain ⟨p, _, htwo⟩ := op114_pc_climb_digit_above_prefixS hClimb K hK 0
    ((op114_pc_cantorian_iffS K).mp hKc 1)
  exact hKc p (by omega) htwo

theorem op114_pc_climb_no_two_falseS
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (K : Nat) (hK : 8 ≤ K) : noTernaryTwo (4^K) = false := by
  obtain ⟨p, _, htwo⟩ := op114_pc_climb_digit_above_prefixS hClimb K hK 0
    (op114_pc_quiet_rows_oneS K)
  exact op114_pc_no_two_false_of_digitS K p htwo

/-- **UNDER THE HAPPY CLIMB every member (from 8 on) of the forced family of a counterexample
carries its digit 2 strictly above the shared prefix.** -/
theorem op114_pc_climb_kills_family_above_prefixS
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (K : Nat) (hK : GSTClimbInfiniteFamily.CantorianPower K) (s b : Nat)
    (hK8 : 8 ≤ K + 3^s * b) :
    ∃ p, s + 1 ≤ p ∧ gstDigitS (4^(K + 3^s * b)) p = 2
      ∧ noTernaryTwo (4^(K + 3^s * b)) = false := by
  obtain ⟨p, hle, htwo⟩ :=
    op114_pc_climb_digit_above_prefixS hClimb (K + 3^s * b) hK8 s (op114_pc_cantorian_amplificationS K hK s b).1
  exact ⟨p, hle, htwo, op114_pc_no_two_false_of_digitS _ p htwo⟩

#print axioms op114_pc_quiet_rows_periodicS
#print axioms op114_pc_amplificationS
#print axioms op114_pc_class_uniformityS
#print axioms op114_pc_mod_add_multipleS
#print axioms op114_pc_truncated_digitS
#print axioms op114_pc_truncated_digit_zeroS
#print axioms op114_pc_quiet_rows_iff_noTernaryTwoS
#print axioms op114_pc_cantorian_iffS
#print axioms op114_pc_cantorian_iff_no_twoS
#print axioms op114_pc_no_two_false_of_digitS
#print axioms op114_pc_quiet_rows_zeroS
#print axioms op114_pc_quiet_rows_oneS
#print axioms op114_pc_cantorian_amplificationS
#print axioms op114_pc_cantorian_branchS
#print axioms op114_pc_unconditional_scale_familyS
#print axioms op114_pc_climb_digit_above_prefixS
#print axioms op114_pc_climb_forbids_cantorianS
#print axioms op114_pc_climb_no_two_falseS
#print axioms op114_pc_climb_kills_family_above_prefixS
