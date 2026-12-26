example (e u : Nat) (h : u = 3 * v) :
    3 * (e * u) * (e * u) + (e * u) * (e * u) * (e * u)
      = 3 * (e * e) * (u * u) + 27 * (e * e * e) * (v * v * v) := by
  rw [h]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
             Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  omega
