/-
  KF-05 — ROUTES TEST FILE (receipt): every alternative proof route for the nine
  numeral kills, exercised on Lean 4.37.1 (vanilla, no imports):
    * rfl route            (definitional reduction, all 9)
    * native_decide route  (compiled evaluation, all 9)
    * omega route for the compact theorem (one line, via the disjunction form)
  The primary route (by decide) + the tactic cascade are in kills.lean (exit 0).
  norm_num is NOT tested here: it is Mathlib-only (charter: core-only required).
-/

-- ROUTE rfl (all nine kills; definitional: Nat.pow/div/mod reduce on literals)
theorem r5  : ∃ p, (4^5  / 3^p) % 3 = 2 := ⟨1,  rfl⟩
theorem r6  : ∃ p, (4^6  / 3^p) % 3 = 2 := ⟨2,  rfl⟩
theorem r7  : ∃ p, (4^7  / 3^p) % 3 = 2 := ⟨2,  rfl⟩
theorem r8  : ∃ p, (4^8  / 3^p) % 3 = 2 := ⟨1,  rfl⟩
theorem r9  : ∃ p, (4^9  / 3^p) % 3 = 2 := ⟨4,  rfl⟩
theorem r10 : ∃ p, (4^10 / 3^p) % 3 = 2 := ⟨7,  rfl⟩
theorem r11 : ∃ p, (4^11 / 3^p) % 3 = 2 := ⟨1,  rfl⟩
theorem r12 : ∃ p, (4^12 / 3^p) % 3 = 2 := ⟨10, rfl⟩
theorem r13 : ∃ p, (4^13 / 3^p) % 3 = 2 := ⟨10, rfl⟩

-- ROUTE native_decide (all nine; compiled evaluation)
theorem nd5  : ∃ p, (4^5  / 3^p) % 3 = 2 := ⟨1,  by native_decide⟩
theorem nd6  : ∃ p, (4^6  / 3^p) % 3 = 2 := ⟨2,  by native_decide⟩
theorem nd7  : ∃ p, (4^7  / 3^p) % 3 = 2 := ⟨2,  by native_decide⟩
theorem nd8  : ∃ p, (4^8  / 3^p) % 3 = 2 := ⟨1,  by native_decide⟩
theorem nd9  : ∃ p, (4^9  / 3^p) % 3 = 2 := ⟨4,  by native_decide⟩
theorem nd10 : ∃ p, (4^10 / 3^p) % 3 = 2 := ⟨7,  by native_decide⟩
theorem nd11 : ∃ p, (4^11 / 3^p) % 3 = 2 := ⟨1,  by native_decide⟩
theorem nd12 : ∃ p, (4^12 / 3^p) % 3 = 2 := ⟨10, by native_decide⟩
theorem nd13 : ∃ p, (4^13 / 3^p) % 3 = 2 := ⟨10, by native_decide⟩

-- kill_5_to_13_disj (copied from kills.lean, so this file is self-contained):
theorem kill_5_to_13_disj' : ∀ K : Nat,
    (K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13) →
    ∃ p, (4^K / 3^p) % 3 = 2 := by
  intro K h
  cases h with
  | inl e => subst e; exact r5
  | inr h => cases h with
    | inl e => subst e; exact r6
    | inr h => cases h with
      | inl e => subst e; exact r7
      | inr h => cases h with
        | inl e => subst e; exact r8
        | inr h => cases h with
          | inl e => subst e; exact r9
          | inr h => cases h with
            | inl e => subst e; exact r10
            | inr h => cases h with
              | inl e => subst e; exact r11
              | inr h => cases h with
                | inl e => subst e; exact r12
                | inr e => subst e; exact r13

-- ROUTE omega (compact form in one line: omega derives the membership
-- disjunction from the bounds; core tactic since Lean v4.3.0):
theorem kill_5_to_13_omega : ∀ K : Nat, 5 ≤ K → K ≤ 13 → ∃ p, (4^K / 3^p) % 3 = 2 := by
  intro K h5 h13
  exact kill_5_to_13_disj' K (by omega)

-- KG-06 audit appendix
#print axioms r5
#print axioms r12
#print axioms r13
#print axioms kill_5_to_13_disj'
#print axioms kill_5_to_13_omega
