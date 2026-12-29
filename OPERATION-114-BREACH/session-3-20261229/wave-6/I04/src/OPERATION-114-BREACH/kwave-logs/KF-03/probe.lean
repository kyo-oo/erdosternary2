import Init
example : (2 : Nat) ^ 3 = 8 := by decide
#check @Nat.pow_add
#check @Nat.pow_mul
#check @Nat.pow_le_pow_left
#check @Nat.add_mod
#check @Nat.mul_mod
#check @Nat.div_add_mod
#check @Nat.div_eq_of_lt
#check @Nat.lt_irrefl
#check @List.all_eq_true
#check @List.mem_range
#check @Nat.strongRecOn
#check @Nat.pow_right_inj
#check @Nat.mul_right_cancel
#check @Nat.pow_lt_pow_right
example (a b : ℕ) (h : a < b) : a / b = 0 := Nat.div_eq_of_lt h
example : (16 : ℕ) / 3 % 3 = 2 := by decide
example : (4 : ℕ) ^ 16 < 3 ^ 21 := by decide
example (m n : ℕ) (h : m ≤ n) (a : ℕ) : a ^ m ≤ a ^ n := Nat.pow_le_pow_left h a
#check @Nat.mod_eq_of_lt
#check @Nat.sub_add_cancel
#check @Nat.two_mul_div_two_of_even
#check @Nat.lt_of_mul_lt_mul_left
#check @Nat.eq_zero_of_dvd_of_lt
#check @Nat.dvd_add
#check @Nat.dvd_mul_left
#check @Nat.le_of_dvd
#check @Nat.not_lt_zero
#check @Nat.pos_of_ne_zero
#check @Nat.mul_dvd_mul_cancel_left
example : (3 : ℕ) ^ 2 % 8 = 1 := by decide
