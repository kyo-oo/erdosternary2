def d (p x : Nat) : Nat := (x / 3^p) % 3
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2
def F0 (n : Nat) : Prop := quiet (n^3)
def F1 (n : Nat) : Prop := quiet (4 * n^3)

-- rcases core test
example (h : 1 = 1 ∨ 2 = 2 ∨ 3 = 3) : True := by
  rcases h with h | h | h
  · trivial
  · trivial
  · trivial

-- base block 9-way
theorem base_5_13 (K : Nat) (h5 : 5 ≤ K) (h13 : K ≤ 13) :
    ∃ p, d p (4^K) = 2 := by
  have hdis : K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11
              ∨ K = 12 ∨ K = 13 := by omega
  rcases hdis with h | h | h | h | h | h | h | h | h
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨2, by rw [h]; decide⟩
  · exact ⟨2, by rw [h]; decide⟩
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨4, by rw [h]; decide⟩
  · exact ⟨7, by rw [h]; decide⟩
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨10, by rw [h]; decide⟩
  · exact ⟨10, by rw [h]; decide⟩

-- face arith
theorem face_arith1 (m : Nat) : 4^(3*m+1) = 4 * (4^m)^3 := by
  rw [Nat.pow_add, Nat.pow_one, ← Nat.pow_mul, Nat.mul_comm 3 m]
  exact Nat.mul_comm _ _

theorem face_arith0 (m : Nat) : 4^(3*m) = (4^m)^3 := by
  rw [Nat.mul_comm 3 m]
  exact Nat.pow_mul 4 m 3

theorem pow4_F1_iff (m : Nat) : F1 (4^m) ↔ quiet (4^(3*m+1)) := by
  constructor
  · intro h
    rw [face_arith1]
    exact h
  · intro h
    show quiet (4 * (4^m)^3)
    rw [← face_arith1]
    exact h

theorem pow4_F0_iff (m : Nat) : F0 (4^m) ↔ quiet (4^(3*m)) := by
  constructor
  · intro h
    rw [face_arith0]
    exact h
  · intro h
    show quiet ((4^m)^3)
    rw [← face_arith0]
    exact h

-- by_cases core test
example (m : Nat) : True := by
  by_cases hm4 : m = 4
  · trivial
  · trivial
