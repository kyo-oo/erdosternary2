import Init
#check (ℕ)
example (a b : Nat) (h : a < b) : a / b = 0 := Nat.div_eq_of_lt h
example : (16 : Nat) / 3 % 3 = 2 := by decide
example : (4 : Nat) ^ 16 < 3 ^ 21 := by decide
example (k : Nat) : 3 ^ k ≤ 3 ^ (k+1) := Nat.pow_le_pow_left (Nat.le_succ k) 3
