-- cube expansion via simp + AC normalization
example (a : Nat) : (1 + a) ^ 3 = 1 + 3*a + 3*a*a + a*a*a := by
  simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

-- division lemma: A = B + 3^(p+1)*k -> d p A = d p B
def d (p x : Nat) : Nat := x / 3 ^ p % 3
example (p k A B : Nat) (h : A = B + 3^(p+1) * k) : d p A = d p B := by
  unfold d
  rw [h]
  rw [Nat.add_mul_div_left _ _ (by induction p <;> simp [Nat.pow_succ] <;> omega)]
  omega
