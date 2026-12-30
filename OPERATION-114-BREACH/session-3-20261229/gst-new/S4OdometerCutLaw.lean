-- Operation 114, seat S4 (GST-only law builder): THE EXPONENT-TRIT ODOMETER AND THE NAVIGATION CUT
-- DIGIT OBEY THE SAME LAW.  Repository mathematics only: ErdosTernary2.lean (the monolith) and the
-- root file GSTBladeWave.lean (the theorem behind Main.lean L86-88).  Ingredient line numbers are
-- listed in operation-114/reports/S4.md and in the doc comments.
-- Tactics used: exact, rw, by_cases/subst, decide (closed numerals only), omega (sums of naturals).
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import GSTBladeWave

/-! ## 0. Definitional bridges -/

/-- `GSTCanonicalSevenAxisBridge.digit3` (GSTCanonicalSevenAxisBridge.lean L22) and the monolith's
`gstDigitS` (ErdosTernary2.lean L8993) are the same function `R / 3^p % 3`. -/
theorem op114_s4_digit3_eq_gstDigitS (R p : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p := rfl

/-- BRIDGE.  Digit `k` of the Navigation Constant `Nav(s,b)` is digit `s+k+1` of the power
`4^(3^s * b)` itself: the Navigation Constant (L5102) is the power with its `s+1` low digits
removed. -/
theorem op114_s4_navigation_digit_is_power_digit (s b k : Nat) :
    gstDigitS (gstNavigationConstant s b) k = gstDigitS (4^(3^s * b)) (s + k + 1) := by
  unfold gstDigitS gstNavigationConstant
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show s + 1 + k = s + k + 1 from by omega]

/-! ## 1. The exponent-trit odometer without hypotheses -/

/-- ODOMETER AT LEVEL ZERO.  L12432 with its two hypotheses discharged by the closed facts
`4^(3^0) = 4 = 1 + 3 * 1` (witness `c = 1`; the repository's `c 0 = 7` is not the level-0 block)
and `1 % 3 = 1`. -/
theorem op114_s4_odometer_law_zero (m a : Nat) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^0)) (0 + 1) = (gstDigitS (4^m) (0 + 1) + a) % 3 :=
  gst_pow4_exponent_trit_lift_digitS 0 m 1 a ha (by decide) (by decide)

/-- ODOMETER AT EVERY POSITIVE LEVEL.  L12432 with `hA := lte_identity p` (L371) and
`hc := c_mod3 p` (L435): the block `4^(3^p) = 1 + 3^(p+1) * c` with `c % 3 = 1` exists at every
level `p >= 1`. -/
theorem op114_s4_odometer_law_posS (p m a : Nat) (hp : 1 ≤ p) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^p)) (p + 1) = (gstDigitS (4^m) (p + 1) + a) % 3 :=
  gst_pow4_exponent_trit_lift_digitS p m (c p) a ha (lte_identity p hp) (c_mod3 p hp)

/-- **THE ODOMETER, UNCONDITIONAL.**  Adding the lifted trit `a * 3^p` to the exponent shifts digit
`p+1` of `4^m` by exactly `a`, at every level `p` and for every trit `a < 3`. -/
theorem op114_s4_odometer_law (p m a : Nat) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^p)) (p + 1) = (gstDigitS (4^m) (p + 1) + a) % 3 := by
  by_cases hp : p = 0
  · subst hp
    exact gst_pow4_exponent_trit_lift_digitS 0 m 1 a ha (by decide) (by decide)
  · exact op114_s4_odometer_law_posS p m a (by omega) ha

/-! ## 2. The lifted exponent and the periodicity, in power-digit form -/

/-- `3^s * (a + 3^k * m) = 3^s * a + 3^(s+k) * m`. -/
theorem op114_s4_lift_exponentS (s a k m : Nat) :
    3^s * (a + 3^k * m) = 3^s * a + 3^(s + k) * m := by
  rw [Nat.mul_add (3^s) a (3^k * m), (Nat.mul_assoc (3^s) (3^k) m).symm,
    (Nat.pow_add 3 s k).symm]

/-- The lifted trit: `3^(s+k) * m = 3^(s+k+1) * (m/3) + (m % 3) * 3^(s+k)`. -/
theorem op114_s4_trit_splitS (s k m : Nat) :
    3^(s + k) * m = 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k) := by
  have h4 : 3^(s + k) * m = 3^(s + k) * (3 * (m / 3) + m % 3) := by
    rw [Nat.div_add_mod]
  rw [h4, Nat.mul_add (3^(s + k)) (3 * (m / 3)) (m % 3),
    (Nat.mul_assoc (3^(s + k)) 3 (m / 3)).symm,
    show 3^(s + k) * 3 = 3^(s + k + 1) from (Nat.pow_succ 3 (s + k)).symm,
    Nat.mul_comm (3^(s + k)) (m % 3)]

/-- THE LIFTED EXPONENT.  `3^s * a + 3^(s+k+1) * (m/3) + (m % 3) * 3^(s+k) = 3^s * (a + 3^k * m)`:
the cut exponent `3^s * (a + 3^k * m)` is the base `M := 3^s * a + 3^(s+k+1) * (m/3)` plus the
lifted trit `(m % 3) * 3^(s+k)`. -/
theorem op114_s4_lifted_exponentS (s a k m : Nat) :
    3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k) = 3^s * (a + 3^k * m) := by
  rw [op114_s4_lift_exponentS s a k m, op114_s4_trit_splitS s k m, ← Nat.add_assoc]

/-- PERIODICITY, power form (Main.lean L86-88 = `GSTBladeWave.wave_digit_periodic`, L252):
lifting the exponent `3^s * a` by `3^(s+k+1) * t` leaves digit `s+k+1` of the power unchanged. -/
theorem op114_s4_wave_periodic_digitS (s k a t : Nat) :
    gstDigitS (4^(3^s * a + 3^(s + k + 1) * t)) (s + k + 1) = gstDigitS (4^(3^s * a)) (s + k + 1) := by
  have hexp : 3^s * a + 3^(s + k + 1) * t = 3^s * (a + 3^(k + 1) * t) := by
    rw [show 3^(s + k + 1) = 3^s * 3^(k + 1) from by rw [← Nat.pow_add, ← Nat.add_assoc],
      Nat.mul_add (3^s) a (3^(k + 1) * t), Nat.mul_assoc (3^s) (3^(k + 1)) t]
  rw [hexp]
  exact GSTBladeWave.wave_digit_periodic s (k + 1) a t

/-! ## 3. THE NEW LAW: the two laws are the same digit of the same power -/

/-- **SAME LAW, part 1 (the digits coincide).**  For every level `s`, cut `k`, origin prefix `a`
and origin tail `m`: the Navigation cut digit `digit_k(Nav(s, a + 3^k * m))` — the digit that the
Navigation cut law (L11037) says is shifted by the lifted trit `m % 3` — IS digit `s+k+1` of the
power `4^(M + (m % 3) * 3^(s+k))` with `M := 3^s * a + 3^(s+k+1) * (m/3)`: the power whose
exponent-trit odometer (L12432, level `p = s+k`) is driven by the lifted trit `(m % 3) * 3^(s+k)`. -/
theorem op114_s4_odometer_cut_same_digitS (s a k m : Nat) :
    gstDigitS (gstNavigationConstant s (a + 3^k * m)) k =
      gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1) := by
  rw [op114_s4_navigation_digit_is_power_digit s (a + 3^k * m) k,
    op114_s4_lifted_exponentS s a k m]

/-- **SAME LAW, part 2 (the odometer side of the shift).**  Digit `s+k+1` of
`4^(M + (m % 3) * 3^(s+k))` equals digit `s+k+1` of `4^M` shifted by exactly `m % 3`: the
exponent-trit odometer at level `p = s+k`. -/
theorem op114_s4_odometer_lift_at_cutS (s a k m : Nat) :
    gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1)
      = (gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3))) (s + k + 1) + m % 3) % 3 := by
  have hmod : m % 3 < 3 := Nat.mod_lt m (by decide)
  exact op114_s4_odometer_law (s + k) (3^s * a + 3^(s + k + 1) * (m / 3)) (m % 3) hmod

/-- **SAME LAW, part 2' (the Navigation side of the shift).**  The base digit
`digit_{s+k+1}(4^M)` is digit `s+k+1` of `4^(3^s * a)` — the blade wave's periodicity
(Main.lean L86-88) moves the base back to the prefix — which is the Navigation cut digit
`digit_k(Nav(s,a))` of the prefix. -/
theorem op114_s4_odometer_cut_same_shiftS (s a k m : Nat) :
    gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1)
      = (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 := by
  rw [op114_s4_odometer_lift_at_cutS s a k m,
    op114_s4_wave_periodic_digitS s k a (m / 3),
    op114_s4_navigation_digit_is_power_digit s a k]

/-- **THE NEW LAW (odometer = Navigation cut).**  For all `s, a, k, m` (no hypothesis): the
Navigation cut digit of `Nav(s, a + 3^k * m)` at cut `k`, digit `s+k+1` of the power whose
exponent is lifted by the trit `(m % 3) * 3^(s+k)`, and the base digit shifted by that same lifted
trit are one and the same digit.  Ingredients: L12432 (+ L371, L435), Main.lean L86-88, L5102. -/
theorem op114_s4_odometer_cut_same_lawS (s a k m : Nat) :
    gstDigitS (gstNavigationConstant s (a + 3^k * m)) k
      = gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1)
    ∧ gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1)
      = (gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3))) (s + k + 1) + m % 3) % 3
    ∧ gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1)
      = (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 :=
  ⟨op114_s4_odometer_cut_same_digitS s a k m,
   op114_s4_odometer_lift_at_cutS s a k m,
   op114_s4_odometer_cut_same_shiftS s a k m⟩

/-! ## 4. Corollaries -/

/-- **THE NAVIGATION CUT LAW IS THE ODOMETER.**  The statement of the Navigation cut law (L11037)
follows from the exponent-trit odometer and the blade wave's periodicity alone (L12432 with
L371/L435, and Main.lean L86-88).  The proof needs no `s >= 1`, so it also covers level `s = 0`. -/
theorem op114_s4_navigation_cut_law_via_odometerS (s a k m : Nat) :
    gstDigitS (gstNavigationConstant s (a + 3^k * m)) k =
      (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 :=
  (op114_s4_odometer_cut_same_digitS s a k m).trans (op114_s4_odometer_cut_same_shiftS s a k m)

/-- Agreement: on `s >= 1` the monolith's cut law (proved there from the prefix recurrence) and
the odometer route above are the same proposition. -/
theorem op114_s4_cut_law_agrees_with_monolithS (s a k m : Nat) (hs : 1 ≤ s) :
    gst_canonical_origin_cut_digitS s a k m hs
      = op114_s4_navigation_cut_law_via_odometerS s a k m := rfl

/-- **ODOMETER WITNESS.**  If at cut `k` the prefix carry is good (0 or 3) and the exponent-trit
odometer exposes a digit 2 — `digit_{s+k+1}(4^(M + (m % 3) * 3^(s+k))) = 2` — then the full
Navigation value `Nav(s, a + 3^k * m)` has a genuine Navigation witness (L11065 through the law). -/
theorem op114_s4_odometer_cut_witnessS (s a k m : Nat) (hs : 1 ≤ s)
    (hcarry : gstCarryS (gstNavigationConstant s a) k = 0 ∨
      gstCarryS (gstNavigationConstant s a) k = 3)
    (hodo : gstDigitS (4^(3^s * a + 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k))) (s + k + 1) = 2) :
    GSTNavigationWitness (gstNavigationConstant s (a + 3^k * m)) :=
  gst_canonical_origin_cut_witnessS s a k m hs hcarry
    ((op114_s4_odometer_cut_same_shiftS s a k m).symm.trans hodo)

/-- **TRIT FORM.**  For a trit `b < 3` the lifted exponent is `3^s * a + b * 3^(s+k)` and the
Navigation cut digit of `Nav(s, a + 3^k * b)` is digit `s+k+1` of `4^(3^s * a + b * 3^(s+k))`. -/
theorem op114_s4_odometer_cut_trit_digitS (s a k b : Nat) (hb : b < 3) :
    gstDigitS (gstNavigationConstant s (a + 3^k * b)) k =
      gstDigitS (4^(3^s * a + b * 3^(s + k))) (s + k + 1) := by
  have h := op114_s4_odometer_cut_same_digitS s a k b
  rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- **DUST-ROOT ROW TWO IS THE ODOMETER AT LEVEL ONE.**  For a trit `b < 3`,
`digit_2(4^(1 + b*3)) = b`: the blade wave's row-two law (Main.lean L82, `m % 3` with `m = b`) is
the exponent-trit odometer at level `p = 1`, read off the digit `digit_2(4^1) = 0`. -/
theorem op114_s4_dust_root_row_two_tritS (b : Nat) (hb : b < 3) :
    gstDigitS (4^(1 + b * 3)) 2 = b := by
  have h := op114_s4_odometer_law 1 1 b hb
  rw [Nat.pow_one 3, Nat.pow_one 4] at h
  have h0 : gstDigitS 4 (1 + 1) = 0 := by decide
  rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hb] at h
  exact h

#print axioms op114_s4_digit3_eq_gstDigitS
#print axioms op114_s4_navigation_digit_is_power_digit
#print axioms op114_s4_odometer_law_zero
#print axioms op114_s4_odometer_law_posS
#print axioms op114_s4_odometer_law
#print axioms op114_s4_lift_exponentS
#print axioms op114_s4_trit_splitS
#print axioms op114_s4_lifted_exponentS
#print axioms op114_s4_wave_periodic_digitS
#print axioms op114_s4_odometer_cut_same_digitS
#print axioms op114_s4_odometer_lift_at_cutS
#print axioms op114_s4_odometer_cut_same_shiftS
#print axioms op114_s4_odometer_cut_same_lawS
#print axioms op114_s4_navigation_cut_law_via_odometerS
#print axioms op114_s4_cut_law_agrees_with_monolithS
#print axioms op114_s4_odometer_cut_witnessS
#print axioms op114_s4_odometer_cut_trit_digitS
#print axioms op114_s4_dust_root_row_two_tritS
