-- PROBE 2b: proof steps, ASCII Nat only
theorem pow64_mod9 (m : Nat) : (64^m) % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    decide

theorem thm1_mod (m : Nat) : (4^(3*m+2)) % 9 = 7 := by
  have h2 : (4:Nat)^2 = 16 := by decide
  have h3 : (4:Nat)^3 = 64 := by decide
  have e : (4:Nat)^(3*m+2) = 16 * 64^m := by
    rw [Nat.pow_add, Nat.pow_mul, h3, h2, Nat.mul_comm]
  rw [e, Nat.mul_mod, pow64_mod9]
  decide

theorem d1_of_mod9 {x : Nat} (h : x % 9 = 7) : (x / 3) % 3 = 2 := by omega

example : ((4:Nat)^12 / 3^10) % 3 = 2 := by decide
example : ((4:Nat)^13 / 3^10) % 3 = 2 := by decide

example (K : Nat) (hK : K % 3 = 2) : ∃ m, K = 3*m+2 ∧ 1 ≤ m := by omega
example (K : Nat) (hK : K % 3 = 1) (hK5 : 5 ≤ K) : ∃ m, K = 3*m+1 ∧ 2 ≤ m := by omega
example (K : Nat) (hK : K % 3 = 0) (hK5 : 5 ≤ K) : ∃ m, K = 3*m ∧ 2 ≤ m := by omega

-- omega proving the digit equation with pow inline
example (m : Nat) : (4^(3*m+2) / 3) % 3 = 2 := by
  have h := thm1_mod m
  omega

-- base-case digits for K = 5..11 (find witness p's): quick sanity via decide
example : (4:Nat)^5 = 1024 := by decide
example : ((1024:Nat) / 3) % 3 = 2 := by decide
