import Init
#check @Classical.em
#check @Nat.dvd_iff_mod_eq_zero
#check @Nat.mod_eq_of_dvd
#check @Nat.mod_lt
#check @Nat.dvd_one
#check @Nat.div_lt
#check @Nat.sub_add_cancel
#check @Nat.pow_le_pow_right
#check @Nat.eq_zero_of_dvd
#check @Nat.eq_zero_of_lt
example (x : Nat) : x % 2 = 0 → x / 2 * 2 = x := by intro h; omega
example (x : Nat) (h : 0 < x) : x / 2 < x := by omega
example (s : Nat) (hs : ¬ 2 ∣ s) : 0 < s := by omega
example (a b : Nat) (h : a ∣ b) : b % a = 0 := Nat.dvd_iff_mod_eq_zero.mp h
example (a b : Nat) (h : a ∣ b) (hb : 0 < b) : 0 < a := Nat.pos_of_dvd_of_pos h hb
example : (2 : Nat)^(2*0+1) % 3 = 2 := by decide
example (w : Nat) (h : w % 2 = 1) : ∃ u, w = 2*u+1 := by
  exact ⟨w / 2, by omega⟩
example (e : Nat) (h : (2:Nat)^e % 8 = 2) : True := by trivial
theorem tst : ∀ (u : Nat), (2:Nat)^(2*u+1) % 3 = 2 := by
  intro u
  induction u with
  | zero => decide
  | succ u ih =>
    have hexp : 2 * (u + 1) + 1 = (2 * u + 1) + 2 := by omega
    rw [hexp, Nat.pow_add, show (2:Nat)^2 = 4 from rfl, Nat.mul_mod,
        show (4:Nat) % 3 = 1 from rfl, Nat.mul_one, ih]
    decide
