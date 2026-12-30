-- TEST DEVICE ONLY (seat PC harness, Operation 114 wave-13).  Never part of the law file.
-- Verbatim copies of the definitions the law file's proofs use, taken from
-- erdos-clone (line numbers in comments), followed by `axiom` stand-ins carrying the EXACT
-- statements of the ingredient theorems (the law file imports the real modules instead).

-- GSTCanonicalSevenAxisBridge.lean L22, L25
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
end GSTCanonicalSevenAxisBridge

-- GSTU2DEventTransport.lean L11
namespace GSTU2DEventTransport
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)
end GSTU2DEventTransport

-- ErdosTernary2.lean L8993, L5102
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3
def gstNavigationConstant (s b : Nat) : Nat := 4^(3^s * b) / 3^(s+1)

-- ErdosTernary2.lean L148-L155, L195-L199
def noTernaryTwo (n : Nat) : Bool :=
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

def hasTernaryTwo (n : Nat) : Bool :=
  if n = 0 then false
  else if n % 3 = 2 then true
  else hasTernaryTwo (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide : 1 < 3)

-- GSTClimbInfiniteFamily.lean L390-L391
namespace GSTClimbInfiniteFamily
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
def CantorianPower (K : Nat) : Prop :=
  ∀ p : Nat, 1 ≤ p → digit3 (4^K) p ≠ 2
end GSTClimbInfiniteFamily

-- GSTInfiniteFourPowerNavigation.lean L141-L144
namespace GSTInfiniteFourPowerNavigation
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
def four_power_happy_climb : Prop :=
  ∀ K : Nat, 8 ≤ K →
    ∃ p : Nat, 3 ≤ p ∧
      HappyCell (carry4 (4^K) p) (digit3 (4^K) p)
end GSTInfiniteFourPowerNavigation

-- Ingredient theorems as stand-ins (exact statements).
-- ErdosTernary2.lean L12387
axiom gst_pow4_mod3_oneS (m : Nat) : 4^m % 3 = 1
-- ErdosTernary2.lean L3414-L3415
axiom hasTernaryTwo_of_digit (n : Nat) (q : Nat) (h : n / 3^q % 3 = 2) :
    hasTernaryTwo n = true
-- ErdosTernary2.lean L661
axiom has_two_imp_not_no_two (n : Nat) : hasTernaryTwo n = true → noTernaryTwo n = false
-- GSTClimbInfiniteFamily.lean L405-L406
axiom GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit (n : Nat)
    (h : ∀ p : Nat, n / 3^p % 3 ≠ 2) : noTernaryTwo n = true
-- GSTBladeWave.lean L252-L254
axiom GSTBladeWave.wave_digit_periodic (a n core t : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^a * (core + 3^n * t))) (a + n)
      = GSTCanonicalSevenAxisBridge.digit3 (4^(3^a * core)) (a + n)
-- S4OdometerCutLaw.lean L20-L21
axiom op114_s4_navigation_digit_is_power_digit (s b k : Nat) :
    gstDigitS (gstNavigationConstant s b) k = gstDigitS (4^(3^s * b)) (s + k + 1)
-- S4OdometerCutLaw.lean L43-L44
axiom op114_s4_odometer_law (p m a : Nat) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^p)) (p + 1) = (gstDigitS (4^m) (p + 1) + a) % 3
-- S4OdometerCutLaw.lean L59-L60
axiom op114_s4_trit_splitS (s k m : Nat) :
    3^(s + k) * m = 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k)
-- ErdosTernary2.lean L255-L259 (verbatim)
def c : Nat → Nat := fun j =>
  match j with
  | 0 => 7
  | 1 => 7
  | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3
-- ErdosTernary2.lean L371-L372, L424, L435
axiom lte_identity (j : Nat) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j
axiom c_mod9 (j : Nat) (hj : 1 ≤ j) : c j % 9 = 7
axiom c_mod3 (j : Nat) (hj : 1 ≤ j) : c j % 3 = 1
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
/-! ## 4. Exactly two of the three trits — and only then -/

/-- **NO LIFT SURVIVES A LOUD ANCHOR.**  If the anchor has a digit 2 in rows `0..s`, all three
lifts `a + 3^s * t` have it too (rows `<= s` are unchanged). -/
theorem op114_pc_no_lift_of_loud_anchorS (s a : Nat) (h : ¬ op114_pc_survivingS s a)
    (t : Nat) (ht : t < 3) : ¬ op114_pc_survivingS (s+1) (a + 3^s * t) :=
  fun hl => h ((op114_pc_quiet_lift_iffS s a t ht).mp hl).1

/-- **A SURVIVING LIFT CERTIFIES ITS ANCHOR.** -/
theorem op114_pc_surviving_of_liftS (s a t : Nat) (ht : t < 3)
    (h : op114_pc_survivingS (s+1) (a + 3^s * t)) : op114_pc_survivingS s a :=
  ((op114_pc_quiet_lift_iffS s a t ht).mp h).1

/-- **EXACTLY TWO OF THE THREE TRITS.**  The anchor survives at level `s` iff among its three
lifts there are two (named `t0`, `t1`) that survive at level `s+1`, distinct, and every
surviving lift is one of them.  A loud anchor has no surviving lift (previous theorem). -/
theorem op114_pc_exactly_two_liftsS (s a : Nat) :
    op114_pc_survivingS s a ↔
      ∃ t0 t1 : Nat, t0 < 3 ∧ t1 < 3 ∧ t0 ≠ t1
        ∧ op114_pc_survivingS (s+1) (a + 3^s * t0)
        ∧ op114_pc_survivingS (s+1) (a + 3^s * t1)
        ∧ ∀ t, t < 3 → op114_pc_survivingS (s+1) (a + 3^s * t) → t = t0 ∨ t = t1 := by
  have hd : gstDigitS (4^a) (s+1) < 3 := op114_pc_digit_ltS _ _
  constructor
  · intro h
    have key : ∀ t, t < 3 → (op114_pc_survivingS (s+1) (a + 3^s * t) ↔ gstDigitS (4^a) (s+1) + t ≠ 2) :=
      fun t ht => (op114_pc_quiet_lift_iffS s a t ht).trans ⟨fun hh => hh.2, fun hh => And.intro h hh⟩
    rcases (by omega : gstDigitS (4^a) (s+1) = 0 ∨ gstDigitS (4^a) (s+1) = 1 ∨ gstDigitS (4^a) (s+1) = 2)
      with h0 | h1 | h2
    · refine ⟨0, 1, by decide, by decide, by decide, (key 0 (by decide)).mpr ?_, (key 1 (by decide)).mpr ?_,
        fun t ht => ?_⟩
      · rw [h0]; decide
      · rw [h0]; decide
      · intro hs
        have := (key t ht).mp hs
        rw [h0] at this
        omega
    · refine ⟨0, 2, by decide, by decide, by decide, (key 0 (by decide)).mpr ?_, (key 2 (by decide)).mpr ?_,
        fun t ht => ?_⟩
      · rw [h1]; decide
      · rw [h1]; decide
      · intro hs
        have := (key t ht).mp hs
        rw [h1] at this
        omega
    · refine ⟨1, 2, by decide, by decide, by decide, (key 1 (by decide)).mpr ?_, (key 2 (by decide)).mpr ?_,
        fun t ht => ?_⟩
      · rw [h2]; decide
      · rw [h2]; decide
      · intro hs
        have := (key t ht).mp hs
        rw [h2] at this
        omega
  · rintro ⟨t0, t1, h0, h1, hne, hs0, hs1, hall⟩
    exact op114_pc_surviving_of_liftS s a t0 h0 hs0

/-- Boolean form of the quiet-rows predicate. -/
def op114_pc_quietB (R K : Nat) : Bool := (List.range R).all (fun p => gstDigitS (4^K) p != 2)

theorem op114_pc_quietB_iffS (R K : Nat) : op114_pc_quietB R K = true ↔ op114_pc_quiet_rowsS R K := by
  simp [op114_pc_quietB, op114_pc_quiet_rowsS, List.all_eq_true]

/-- For any base digit `c < 3`, exactly two of the three trits `t` keep `(c + t) % 3` off 2. -/
theorem op114_pc_filter_two_of_threeS (c : Nat) (hc : c < 3) :
    ((List.range 3).filter (fun t => (c + t) % 3 != 2)).length = 2 := by
  match c, hc with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- **THE SURVIVOR COUNT AT ONE LEVEL: TWO OR ZERO.**  The number of trits `t < 3` whose
lift `a + 3^s * t` is quiet in rows `0..s+1` is 2 if the anchor is quiet in rows `0..s`,
and 0 otherwise. -/
theorem op114_pc_lift_countS (s a : Nat) :
    ((List.range 3).filter (fun t => op114_pc_quietB (s+2) (a + 3^s * t))).length
      = if op114_pc_quietB (s+1) a then 2 else 0 := by
  by_cases h : op114_pc_survivingS s a
  · have hrow : ∀ t, gstDigitS (4^(a + 3^s * t)) (s+1) = (gstDigitS (4^a) (s+1) + t) % 3 :=
      fun t => op114_pc_anchor_odometerS s a t
    have hfun : (fun t => op114_pc_quietB (s+2) (a + 3^s * t))
        = fun t => (gstDigitS (4^a) (s+1) + t) % 3 != 2 := by
      funext t
      rw [Bool.eq_iff_iff, op114_pc_quietB_iffS, bne_iff_ne]
      constructor
      · intro hq hdead
        have h2 := hq (s+1) (by omega)
        rw [hrow t] at h2
        exact h2 hdead
      · intro hdead p hp
        by_cases hps : p ≤ s
        · rw [op114_pc_rows_below_levelS s a t p hps]
          exact h p (by omega)
        · have hpe : p = s + 1 := by omega
          subst hpe
          rw [hrow t]
          intro htwo
          have h1 : (gstDigitS (4^a) (s+1) + t) % 3 = 2 := htwo
          have h2 : ¬ (gstDigitS (4^a) (s+1) + t) % 3 = 2 := hdead
          omega
    rw [hfun, op114_pc_filter_two_of_threeS _ (op114_pc_digit_ltS _ _), if_pos]
    rw [op114_pc_quietB_iffS]
    exact h
  · have hp : ∃ p, p < s + 1 ∧ gstDigitS (4^a) p = 2 := by
      by_cases hc : ∃ p, p < s + 1 ∧ gstDigitS (4^a) p = 2
      · exact hc
      · exact absurd (fun p hpt htwo => hc ⟨p, hpt, htwo⟩) h
    obtain ⟨p, hplt, htwo⟩ := hp
    have hfun : (fun t => op114_pc_quietB (s+2) (a + 3^s * t)) = fun _ => false := by
      funext t
      rw [Bool.eq_iff_iff, op114_pc_quietB_iffS, Bool.false_eq_true]
      constructor
      · intro hq
        have hq2 := hq p (by omega)
        rw [op114_pc_rows_below_levelS s a t p (by omega)] at hq2
        exact hq2 htwo
      · intro hf
        exact False.elim hf
    rw [hfun]
    have h0 : ((List.range 3).filter (fun _ => false)).length = 0 := by decide
    rw [h0, if_neg]
    intro hb
    exact h ((op114_pc_quietB_iffS (s+1) a).mp hb)

#print axioms op114_pc_no_lift_of_loud_anchorS
#print axioms op114_pc_surviving_of_liftS
#print axioms op114_pc_exactly_two_liftsS
#print axioms op114_pc_quietB_iffS
#print axioms op114_pc_filter_two_of_threeS
#print axioms op114_pc_lift_countS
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
    -- RC repair: on the kernel lane (Mathlib loaded) `rw` does not match `4 ^ 0` against the literal `1`
    -- by defeq; the rewrite chain is made purely syntactic: `4 ^ 0` -> `1` -> `1 / 3 ^ p` -> `0` -> `0 % 3`.
    have hlt : (1:Nat) < 3^p := Nat.one_lt_pow (by omega) (by decide)
    rw [Nat.pow_zero, Nat.div_eq_of_lt hlt, Nat.zero_mod]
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
/-! ## 10. The number of surviving classes at a level: 2^n -/

/-- Generic list lemmas (core Lean; the same statements as the Command's quiet_tree.lean). -/
theorem op114_pc_nodup_filterS {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, List.nodup_cons]
      exact ⟨fun hmem => (List.nodup_cons.mp h).1 (List.mem_filter.mp hmem).1, ih (List.nodup_cons.mp h).2⟩
    · rw [if_neg hp]
      exact ih (List.nodup_cons.mp h).2

theorem op114_pc_nodup_flatMapS {α β : Type} (f : α → List β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, (f a).Nodup) →
    (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) →
    (l.flatMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro hl hf hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ?_, ?_⟩
    · refine ih (List.nodup_cons.mp hl).2 (fun b hb => hf b (by simp [hb])) ?_
      intro b hb c hc hbc x hx y hy
      exact hd b (by simp [hb]) c (by simp [hc]) hbc x hx y hy
    · intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      exact hd a (by simp) b (by simp [hb]) (fun h => (List.nodup_cons.mp hl).1 (h ▸ hb)) x hx y hyb

theorem op114_pc_sum_map_constS {α : Type} (f : α → Nat) (c : Nat) : ∀ (l : List α), (∀ a ∈ l, f a = c) →
    (List.map f l).sum = l.length * c := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.sum_cons, List.length_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb])), Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

/-- Two duplicate-free lists with the same members have the same length. -/
theorem op114_pc_length_eq_of_memS {α : Type} (l₁ : List α) : ∀ l₂ : List α, l₁.Nodup → l₂.Nodup →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
  induction l₁ with
  | nil =>
    intro l₂ _ h₂ h
    cases l₂ with
    | nil => rfl
    | cons a l => exact absurd ((h a).mpr (by simp)) (by simp)
  | cons a l ih =>
    intro l₂ h₁ h₂ h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((h a).mp (by simp))
    obtain ⟨hs, hat, hdisj⟩ := List.nodup_append.mp h₂
    have hst : (s ++ t).Nodup := by
      rw [List.nodup_append]
      exact ⟨hs, (List.nodup_cons.mp hat).2, fun x hx y hy => hdisj x hx y (by simp [hy])⟩
    have hmem : ∀ x, x ∈ l ↔ x ∈ s ++ t := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        constructor
        · intro hxl
          exact absurd hxl (List.nodup_cons.mp h₁).1
        · intro hxs
          rcases List.mem_append.mp hxs with h | h
          · exact ((hdisj x h) x (by simp) rfl).elim
          · exact ((List.nodup_cons.mp hat).1 h).elim
      · have hx := h x
        rw [List.mem_cons, List.mem_append, List.mem_cons] at hx
        rw [List.mem_append]
        simp only [hxa, false_or] at hx
        exact hx
    rw [List.length_cons, List.length_append, List.length_cons]
    have hlen := ih (s ++ t) (List.nodup_cons.mp h₁).2 hst hmem
    rw [List.length_append] at hlen
    omega

theorem op114_pc_nodup_map_of_injS {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hl hinj
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hl).2 (fun b hb c hc => hinj b (by simp [hb]) c (by simp [hc]))⟩
    intro hmem
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
    exact (List.nodup_cons.mp hl).1 (hinj a (by simp) b (by simp [hb]) hba.symm ▸ hb)

/-- The exponent of a lifted class, in odometer form. -/
theorem op114_pc_lift_exponentS (a s n β t : Nat) :
    a + 3^s * (β + t * 3^n) = (a + 3^s * β) + 3^(s + n) * t := by
  have h : 3^s * (t * 3^n) = 3^(s + n) * t := by
    rw [Nat.mul_comm t (3^n), ← Nat.mul_assoc, ← Nat.pow_add]
  rw [Nat.mul_add, h, Nat.add_assoc]

/-- The trits `t` of the class `β` whose lift keeps rows `0..s+n+1` quiet. -/
def op114_pc_liftsS (a s n β : Nat) : List Nat :=
  (List.range 3).filter (fun t => op114_pc_quietB (s + n + 2) (a + 3^s * (β + t * 3^n)))

/-- The lifted classes `β + t * 3^n` that survive. -/
def op114_pc_liftResS (a s n β : Nat) : List Nat :=
  (op114_pc_liftsS a s n β).map (fun t => β + t * 3^n)

theorem op114_pc_liftRes_memS (a s n β x : Nat) :
    x ∈ op114_pc_liftResS a s n β ↔
      ∃ t, t < 3 ∧ x = β + t * 3^n ∧ op114_pc_quiet_rowsS (s + n + 2) (a + 3^s * x) := by
  unfold op114_pc_liftResS op114_pc_liftsS
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨ht3, htest⟩ := List.mem_filter.mp ht
    refine ⟨t, List.mem_range.mp ht3, hx.symm, ?_⟩
    rw [← hx]
    exact (op114_pc_quietB_iffS _ _).mp htest
  · rintro ⟨t, ht3, hx, htest⟩
    refine ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht3, ?_⟩, hx.symm⟩
    refine (op114_pc_quietB_iffS _ _).mpr ?_
    rw [← hx]
    exact htest

/-- **The classes of level `s` below row `s+n+1` for the anchor `a`.** -/
def op114_pc_classesS (a s : Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => (op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n)

/-- **MEMBERSHIP.**  `x` is a class of level `s` below row `s+n+1` iff `x < 3^n` and the
level-`s` family member `a + 3^s * x` is quiet in rows `0..s+n`. -/
theorem op114_pc_classes_memS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) (x : Nat) :
    x ∈ op114_pc_classesS a s n ↔
      x < 3^n ∧ op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * x) := by
  induction n generalizing x with
  | zero =>
    show x ∈ [0] ↔ x < 3^0 ∧ op114_pc_quiet_rowsS (s + 0 + 1) (a + 3^s * x)
    rw [List.mem_singleton]
    constructor
    · intro hx
      subst hx
      refine ⟨by simp, fun p hp => ?_⟩
      rw [Nat.mul_zero, Nat.add_zero]
      exact ha p hp
    · rintro ⟨hx, -⟩
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
  | succ n ih =>
    show x ∈ (op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n) ↔ _
    constructor
    · intro hx
      obtain ⟨β, hβ, hxβ⟩ := List.mem_flatMap.mp hx
      obtain ⟨t, ht3, hxt, hq⟩ := (op114_pc_liftRes_memS a s n β x).mp hxβ
      obtain ⟨hβlt, hβq⟩ := (ih β).mp hβ
      refine ⟨?_, ?_⟩
      · have hpow : 3^(n+1) = 3^n * 3 := Nat.pow_succ 3 n
        rw [hpow, hxt, Nat.mul_comm t (3^n)]
        calc β + 3^n * t ≤ β + 3^n * 2 :=
              Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ ht3))
          _ < 3^n + 3^n * 2 := Nat.add_lt_add_right hβlt _
          _ = 3^n * 3 := by
              rw [show 3^n * 3 = 3^n * 2 + 3^n from Nat.mul_succ (3^n) 2]
              exact Nat.add_comm _ _
      · have hexp : a + 3^s * x = (a + 3^s * β) + 3^(s + n) * t := by
          rw [hxt]
          exact op114_pc_lift_exponentS a s n β t
        rw [hexp] at hq
        rw [hexp]
        refine (op114_pc_quiet_lift_iffS (s + n) (a + 3^s * β) t ht3).mpr ⟨hβq, ?_⟩
        intro hdead
        have h2 := hq (s + n + 1) (by omega)
        rw [op114_pc_anchor_odometerS (s + n) (a + 3^s * β) t] at h2
        have hd : gstDigitS (4^(a + 3^s * β)) (s + n + 1) < 3 := op114_pc_digit_ltS _ _
        omega
    · rintro ⟨hx, hq⟩
      have hrlt : x % 3^n < 3^n := Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 3))
      have hdm : 3^n * (x / 3^n) + x % 3^n = x := Nat.div_add_mod x (3^n)
      have htl : x / 3^n < 3 := by
        rcases Nat.lt_or_ge (x / 3^n) 3 with h | h
        · exact h
        · exfalso
          have hle : 3^n * 3 ≤ 3^n * (x / 3^n) := Nat.mul_le_mul_left _ h
          rw [Nat.pow_succ 3 n] at hx
          omega
      have hxt : x = x % 3^n + x / 3^n * 3^n := by
        have h' : x / 3^n * 3^n + x % 3^n = x := by rw [Nat.mul_comm]; exact hdm
        omega
      have hexp : a + 3^s * x = (a + 3^s * (x % 3^n)) + 3^(s + n) * (x / 3^n) := by
        calc a + 3^s * x = a + 3^s * (x % 3^n + x / 3^n * 3^n) :=
              congrArg (fun z => a + 3^s * z) hxt
          _ = (a + 3^s * (x % 3^n)) + 3^(s + n) * (x / 3^n) :=
              op114_pc_lift_exponentS a s n (x % 3^n) (x / 3^n)
      have hβq : op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * (x % 3^n)) := by
        rw [hexp] at hq
        exact ((op114_pc_quiet_lift_iffS (s + n) (a + 3^s * (x % 3^n)) (x / 3^n) htl).mp hq).1
      refine List.mem_flatMap.mpr ⟨x % 3^n, (ih _).mpr ⟨hrlt, hβq⟩, ?_⟩
      exact (op114_pc_liftRes_memS a s n _ _).mpr ⟨x / 3^n, htl, hxt, hq⟩

theorem op114_pc_liftRes_lengthS (a s n β : Nat)
    (hβ : op114_pc_quiet_rowsS (s + n + 1) (a + 3^s * β)) :
    (op114_pc_liftResS a s n β).length = 2 := by
  unfold op114_pc_liftResS op114_pc_liftsS
  rw [List.length_map]
  have hfun : (fun t => op114_pc_quietB (s + n + 2) (a + 3^s * (β + t * 3^n)))
      = fun t => op114_pc_quietB (s + n + 2) ((a + 3^s * β) + 3^(s + n) * t) := by
    funext t
    rw [op114_pc_lift_exponentS]
  rw [hfun, op114_pc_lift_countS, if_pos]
  exact (op114_pc_quietB_iffS _ _).mpr hβ

/-- **COUNT.**  Exactly `2^n` classes of level `s` survive below row `s+n+1`. -/
theorem op114_pc_classes_lengthS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    (op114_pc_classesS a s n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n)).length = 2^(n+1)
    rw [List.length_flatMap, op114_pc_sum_map_constS _ 2 _ (fun β hβ => op114_pc_liftRes_lengthS a s n β
        ((op114_pc_classes_memS a s ha n β).mp hβ).2), ih, Nat.pow_succ]

theorem op114_pc_classes_nodupS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    (op114_pc_classesS a s n).Nodup := by
  induction n with
  | zero => show ([0] : List Nat).Nodup; decide
  | succ n ih =>
    show ((op114_pc_classesS a s n).flatMap (op114_pc_liftResS a s n)).Nodup
    refine op114_pc_nodup_flatMapS _ _ ih (fun β hβ => ?_) ?_
    · unfold op114_pc_liftResS
      apply op114_pc_nodup_map_of_injS
      · exact op114_pc_nodup_filterS _ _ List.nodup_range
      · intro t _ t' _ h
        have hmul : t * 3^n = t' * 3^n := by omega
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3)) hmul
    · intro β hβ γ hγ hβγ x hx y hy
      obtain ⟨t, ht3, hxt, -⟩ := (op114_pc_liftRes_memS a s n β x).mp hx
      obtain ⟨t', ht3', hyt, -⟩ := (op114_pc_liftRes_memS a s n γ y).mp hy
      obtain ⟨hβlt, -⟩ := (op114_pc_classes_memS a s ha n β).mp hβ
      obtain ⟨hγlt, -⟩ := (op114_pc_classes_memS a s ha n γ).mp hγ
      intro hxy
      have heq : β + t * 3^n = γ + t' * 3^n := by rw [← hxt, ← hyt, hxy]
      have hmod := congrArg (fun z => z % 3^n) heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hβlt,
        Nat.mod_eq_of_lt hγlt] at hmod
      exact hβγ hmod

/-- **THE AMPLIFICATION COUNT.**  For an anchor quiet in rows `0..s`, exactly `2^n` classes
`β` modulo `3^n` of the level-`s` family `a + 3^s * β` keep rows `0..s+n` free of digit 2. -/
theorem op114_pc_amplification_countS (a s : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    ((List.range (3^n)).filter (fun β => op114_pc_quietB (s + n + 1) (a + 3^s * β))).length = 2^n := by
  refine Eq.trans (?_ : _ = (op114_pc_classesS a s n).length) (op114_pc_classes_lengthS a s ha n)
  apply op114_pc_length_eq_of_memS
  · exact op114_pc_nodup_filterS _ _ List.nodup_range
  · exact op114_pc_classes_nodupS a s ha n
  · intro x
    rw [List.mem_filter, List.mem_range, op114_pc_quietB_iffS]
    exact (op114_pc_classes_memS a s ha n x).symm

#print axioms op114_pc_nodup_filterS
#print axioms op114_pc_nodup_flatMapS
#print axioms op114_pc_sum_map_constS
#print axioms op114_pc_length_eq_of_memS
#print axioms op114_pc_nodup_map_of_injS
#print axioms op114_pc_lift_exponentS
#print axioms op114_pc_liftRes_memS
#print axioms op114_pc_classes_memS
#print axioms op114_pc_liftRes_lengthS
#print axioms op114_pc_classes_lengthS
#print axioms op114_pc_classes_nodupS
#print axioms op114_pc_amplification_countS

/-! ## 11. How far the amplification reaches — and where it stops -/

theorem op114_pc_rows_zero_aboveS (p : Nat) (hp : 1 ≤ p) : gstDigitS (4^0) p = 0 := by
  unfold gstDigitS
  -- RC repair: syntactic rewrite chain (see op114_pc_quiet_rows_zeroS); the final goal is `0 = 0`.
  have hlt : (1:Nat) < 3^p := Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.pow_zero, Nat.div_eq_of_lt hlt, Nat.zero_mod]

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
