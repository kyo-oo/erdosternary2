-- KF-01 probe: core lemma availability in bare Lean 4.37.1 (no imports!)
#check Nat.pow_add
#check Nat.pow_mul
#check Nat.pow_succ
#check Nat.mul_mod
#check Nat.add_mul_mod_self_left
#check Nat.div_add_mod
#check Nat.succ_eq_add_one
#check Nat.mod_eq_of_lt
#check Nat.mul_left_comm
#check Nat.mul_one
#check Nat.add_zero
#check Nat.pow_zero
#check Nat.mul_succ

-- omega bridge probes (plain variables, numeral mod/div only):
theorem p1 (X : Nat) (h : X % 9 = 7) : (X / 3) % 3 = 2 := by omega
theorem p2 (y : Nat) (h : y % 9 = 1) : (y * 16) % 9 = 7 := by omega
theorem p3 (y : Nat) (h : y % 9 = 1) : (64 * y) % 9 = 1 := by omega

-- iota-defeq probes (show after induction):
theorem p4 (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show a * a ^ (m + n) = a ^ m * (a * a ^ n)
      rw [ih, Nat.mul_left_comm]

theorem p5 (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show a ^ (m + m * n) = (a ^ m) * ((a ^ m) ^ n)
      rw [npowadd, ih]
where npowadd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := p4 a m n
