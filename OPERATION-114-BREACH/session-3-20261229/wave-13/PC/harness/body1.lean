open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. Definitions (repository vocabulary: `gstDigitS`, `digit3`, `noTernaryTwo`) -/

/-- Quiet rows: the first `R` rows (positions `0..R-1`) of `4^K` are free of digit 2. -/
def op114_pc_quiet_rowsS (R K : Nat) : Prop := ∀ p, p < R → gstDigitS (4^K) p ≠ 2

/-- A surviving class at level `s`: the class of `a` modulo `3^s` survives below row `s+1`. -/
def op114_pc_survivingS (s a : Nat) : Prop := op114_pc_quiet_rowsS (s+1) a

/-- Row zero of a power of four is always 1. -/
theorem op114_pc_row_zeroS (K : Nat) : gstDigitS (4^K) 0 = 1 := by
  unfold gstDigitS
  rw [Nat.pow_zero, Nat.div_one]
  exact gst_pow4_mod3_oneS K

theorem op114_pc_digit_ltS (R p : Nat) : gstDigitS R p < 3 := Nat.mod_lt _ (by decide)

/-! ## 1. Uniformity: the rows at or below the scale are unchanged -/

/-- **PERIODICITY at the anchor.**  Adding `3^q * t` to any exponent `m` leaves every row
`p <= q` of `4^m` unchanged.  This is the blade wave's periodicity (GSTBladeWave.lean L252)
with sheet `a = 0`, applied at the row `p` itself: `3^q * t = 3^p * (3^(q-p) * t)`. -/
theorem op114_pc_digit_periodicS (q m t p : Nat) (hp : p ≤ q) :
    gstDigitS (4^(m + 3^q * t)) p = gstDigitS (4^m) p := by
  have hpq : 3^q * t = 3^p * (3^(q-p) * t) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
    exact congrArg (fun z => z * t) (congrArg (3 ^ ·) (by omega : q = p + (q - p)))
  rw [hpq]
  have h := GSTBladeWave.wave_digit_periodic 0 p m (3^(q-p) * t)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
  exact h

/-- **ROWS BELOW THE LEVEL ARE UNCHANGED.**  For the level-`s` family `a + 3^s * b`, every
row `p <= s` of `4^(a + 3^s * b)` is the row of the anchor's power `4^a`. -/
theorem op114_pc_rows_below_levelS (s a b p : Nat) (hp : p ≤ s) :
    gstDigitS (4^(a + 3^s * b)) p = gstDigitS (4^a) p :=
  op114_pc_digit_periodicS s a b p hp

/-! ## 2. The row shift: the odometer at the anchor -/

/-- **THE ODOMETER AT THE ANCHOR.**  Row `s+1` of the level-`s` family member `a + 3^s * b`
is row `s+1` of the anchor's power `4^a` advanced by exactly `b` (mod 3).  Ingredients:
S4OdometerCutLaw.lean L43 (the exponent-trit odometer) and L59 (the lifted trit). -/
theorem op114_pc_anchor_odometerS (s a b : Nat) :
    gstDigitS (4^(a + 3^s * b)) (s + 1) = (gstDigitS (4^a) (s + 1) + b) % 3 := by
  have hsplit : 3^s * b = 3^(s+1) * (b / 3) + (b % 3) * 3^s := op114_s4_trit_splitS s 0 b
  have hexp : a + 3^s * b = (a + 3^(s+1) * (b / 3)) + (b % 3) * 3^s := by
    rw [hsplit]; omega
  have hodo := op114_s4_odometer_law s (a + 3^(s+1) * (b / 3)) (b % 3) (Nat.mod_lt b (by decide))
  rw [← hexp] at hodo
  rw [hodo, op114_pc_digit_periodicS (s+1) a (b / 3) (s+1) (Nat.le_refl _)]
  omega

/-! ## 3. The lift law and its converse -/

/-- **THE LIFT LAW (iff).**  For a trit `t < 3`: the lift `a + 3^s * t` is quiet in rows
`0..s+1`  iff  the anchor `a` is quiet in rows `0..s`  and  `t` is not the dead trit
`digit_{s+1}(4^a) + t = 2`. -/
theorem op114_pc_quiet_lift_iffS (s a t : Nat) (ht : t < 3) :
    op114_pc_quiet_rowsS (s+2) (a + 3^s * t)
      ↔ op114_pc_quiet_rowsS (s+1) a ∧ gstDigitS (4^a) (s+1) + t ≠ 2 := by
  have hd : gstDigitS (4^a) (s+1) < 3 := op114_pc_digit_ltS _ _
  have hrow : gstDigitS (4^(a + 3^s * t)) (s+1) = (gstDigitS (4^a) (s+1) + t) % 3 :=
    op114_pc_anchor_odometerS s a t
  constructor
  · intro h
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [← op114_pc_rows_below_levelS s a t p (by omega)]
      exact h p (by omega)
    · intro hdead
      have h2 := h (s+1) (by omega)
      rw [hrow] at h2
      omega
  · rintro ⟨hq, hne⟩ p hp
    by_cases hps : p ≤ s
    · rw [op114_pc_rows_below_levelS s a t p hps]
      exact hq p (by omega)
    · have hpe : p = s + 1 := by omega
      subst hpe
      rw [hrow]
      intro htwo
      have : (gstDigitS (4^a) (s+1) + t) % 3 = 2 := htwo
      omega

#print axioms op114_pc_row_zeroS
#print axioms op114_pc_digit_ltS
#print axioms op114_pc_digit_periodicS
#print axioms op114_pc_rows_below_levelS
#print axioms op114_pc_anchor_odometerS
#print axioms op114_pc_quiet_lift_iffS
