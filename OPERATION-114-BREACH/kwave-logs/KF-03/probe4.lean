import Init
#check @Nat.mod_two_eq_zero_or_one
#check @Nat.pow_pos
#check @Nat.pos_pow_of_pos
#check @Nat.two_mul
#check @Nat.mul_two
#check @Nat.lt_of_mul_lt_mul_left
#check @Nat.lt_or_ge
#check @Nat.mul_assoc
#check @Nat.mul_comm
#check @Nat.mul_left_comm
#check @Nat.pow_succ
#check @Nat.pow_one
#check @Nat.pow_zero
#check @Nat.one_mul
#check @Nat.mul_one
#check @Nat.mul_zero
#check @Nat.zero_mod
#check @Nat.mul_le
#check @Nat.le_of_lt_succ
#check @Nat.lt_succ_of_le
example (s : Nat) (h1 : 0 < s) (h2 : s % 2 = 1) : True := by trivial
example (u : Nat) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ 5 ≤ u := by omega
example (x y : Nat) (h : x = 2 * y) (hy : 0 < y) : y < x := by omega
example (a b c : Nat) : a * (b * c) = (a * b) * c := Nat.mul_assoc a b c
example (k x : Nat) (h : 0 < k) (h2 : k * x < k * 2) : x < 2 := Nat.lt_of_mul_lt_mul_left h2
example (j : Nat) : 0 < (3:Nat)^j := Nat.pow_pos (by decide)
theorem tst (n : Nat) (h : n % 2 = 0) : ∃ v, n = 2 * v ∧ 2 ^ n = 4 ^ v := by
  refine ⟨n / 2, by omega, ?_⟩
  have h1 : n = 2 * (n / 2) := by omega
  rw [h1, Nat.pow_mul]
  rfl
