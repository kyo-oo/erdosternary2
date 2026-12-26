-- cube identity without sums inside products
lemma cube1 (b : Nat) : (1 + b) * (1 + b) = 1 + 2 * b + b * b := by
  have h : (1 + b) * (1 + b) = 1 * (1 + b) + b * (1 + b) := Nat.add_mul _ _ _
  rw [h, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

lemma cube2 (b : Nat) :
    (1 + 2 * b + b * b) * (1 + b) = 1 + 3 * b + 3 * (b * b) + (b * b) * b := by
  have h : (1 + 2 * b + b * b) * (1 + b)
      = (1 + 2 * b + b * b) * 1 + (1 + 2 * b + b * b) * b := Nat.mul_add _ _ _
  rw [h, Nat.mul_one, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.add_mul]
  omega

lemma cube (b : Nat) :
    (1 + b) ^ 3 = 1 + 3 * b + 3 * (b * b) + (b * b) * b := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, cube1, cube2]
