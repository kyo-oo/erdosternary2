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
