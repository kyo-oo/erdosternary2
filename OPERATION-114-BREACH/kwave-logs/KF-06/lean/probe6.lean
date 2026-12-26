example (a : Nat) : (1 + a) ^ 3 = 1 + 3*a + 3*a*a + a*a*a := by
  simp [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  omega

def d (p x : Nat) : Nat := x / 3 ^ p % 3

lemma pow3_pos (p : Nat) : 0 < 3 ^ p := by
  induction p with
  | zero => decide
  | succ n ih => simp [Nat.pow_succ]; omega

example (p k A B : Nat) (h : A = B + 3^(p+1) * k) : d p A = d p B := by
  unfold d
  rw [h]
  have h3 : 3 ^ (p+1) * k = 3 ^ p * (3 * k) := by
    simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [h3, Nat.add_mul_div_left _ _ _ (pow3_pos p)]
  omega
