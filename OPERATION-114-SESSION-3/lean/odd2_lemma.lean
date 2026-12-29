/-
OPERATION 114 — V-WAVE — ODD-2 LEMMA (rebuild of wiped KF-02)
Every odd power of 2 has ternary digit 2 in its last two trits:
2^(2u+1) mod 9 ∈ {2,5,8} — in fact always d_0 = 2.
Lean 4.37.1 core only. No sorry/admit/axiom/native_decide.
-/
def d (p : Nat) (x : Nat) : Nat := x / 3 ^ p % 3

theorem pow64_mod9' (m : Nat) : 64 ^ m % 9 = 1 := by
  induction m with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem odd2_mod9 (u : Nat) :
    2 ^ (2 * u + 1) % 9 = 2 ∨ 2 ^ (2 * u + 1) % 9 = 5 ∨ 2 ^ (2 * u + 1) % 9 = 8 := by
  have hex : ∃ q r, u = 3 * q + r ∧ r < 3 := ⟨u / 3, u % 3, by omega, by omega⟩
  match hex with
  | ⟨q, r, hqr, hr3⟩ =>
    have hsplit : 2 ^ (2 * u + 1) = 64 ^ q * 2 ^ (2 * r + 1) := by
      rw [hqr]
      have e : 2 * (3 * q + r) + 1 = 6 * q + (2 * r + 1) := by omega
      rw [e, Nat.pow_add, Nat.pow_mul]
    rw [hsplit, Nat.mul_mod, pow64_mod9']
    match r with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | (n + 3) => omega

/-- ODD-2: every odd power of 2 dies in its LAST trit (d_0 = 2). -/
theorem odd2 (u : Nat) : d 0 (2 ^ (2 * u + 1)) = 2 := by
  have h4 : ∀ n : Nat, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h0 : (2 : Nat) ^ 2 = 4 := by decide
  have h1 : (2 : Nat) ^ 1 = 2 := by decide
  have hsplit : 2 ^ (2 * u + 1) = 2 * 4 ^ u := by
    rw [Nat.pow_add, Nat.pow_mul, h0, h1, Nat.mul_comm (4 ^ u) 2]
  have e0 : (3 : Nat) ^ 0 = 1 := rfl
  unfold d
  rw [e0, Nat.div_one, hsplit, Nat.mul_mod, h4]
