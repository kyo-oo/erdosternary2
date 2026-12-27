/-
OPERATION 114 — V-WAVE — MOD-8 LEMMA (rebuild of wiped KF-02)
3^j + 1 = 2^e ⟺ j ∈ {0,1}. Lean 4.37.1 core only. No sorry/admit/axiom/native_decide.
-/

theorem one_le_pow3 : ∀ n : Nat, 1 ≤ 3 ^ n
  | 0 => by decide
  | (n + 1) => by
    have ih := one_le_pow3 n
    have e : 3 ^ (n + 1) = 3 ^ n * 3 := by rw [Nat.pow_succ]
    omega

theorem pow3_even_mod8 (k : Nat) : 3 ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 2 := by omega
    have h9 : (3 : Nat) ^ 2 = 9 := by decide
    have e2 : 3 ^ (2 * n + 2) = 3 ^ (2 * n) * 9 := by
      rw [Nat.pow_add, h9]
    rw [e, e2, Nat.mul_mod, ih]

theorem pow3_odd_mod8 (k : Nat) : 3 ^ (2 * k + 1) % 8 = 3 := by
  have h3 : (3 : Nat) ^ 1 = 3 := by decide
  have e : 3 ^ (2 * k + 1) = 3 ^ (2 * k) * 3 := by
    rw [Nat.pow_add, h3]
  rw [e, Nat.mul_mod, pow3_even_mod8]

theorem pow2_ge3_mod8 (n : Nat) : 2 ^ (n + 3) % 8 = 0 := by
  have h8 : (2 : Nat) ^ 3 = 8 := by decide
  have e : 2 ^ (n + 3) = 2 ^ n * 8 := by
    rw [Nat.pow_add, h8]
  have h0 : (8 : Nat) % 8 = 0 := by decide
  rw [e, Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]

theorem pow3_ge3 (j : Nat) (hj : 1 ≤ j) : 3 ≤ 3 ^ j := by
  match j with
  | 0 => omega
  | (n + 1) =>
    have ih := one_le_pow3 n
    have e : 3 ^ (n + 1) = 3 ^ n * 3 := by rw [Nat.pow_succ]
    omega

theorem pow3_ge9 (j : Nat) (hj : 2 ≤ j) : 9 ≤ 3 ^ j := by
  match j with
  | 0 => omega
  | 1 => omega
  | (n + 2) =>
    have ih := one_le_pow3 n
    have h9 : (3 : Nat) ^ 2 = 9 := by decide
    have e : 3 ^ (n + 2) = 3 ^ n * 9 := by
      rw [Nat.pow_add, h9]
    omega

theorem mod8 (j e : Nat) (h : 3 ^ j + 1 = 2 ^ e) : j = 0 ∨ j = 1 := by
  have hmod : (3 ^ j + 1) % 8 = 2 ^ e % 8 := by rw [h]
  have hp : j % 2 = 0 ∨ j % 2 = 1 := by omega
  cases hp with
  | inl heven =>
    have hj : j = 2 * (j / 2) := by omega
    have h3 : 3 ^ j % 8 = 1 := by rw [hj]; exact pow3_even_mod8 (j / 2)
    rw [Nat.add_mod, h3] at hmod
    have hn : (1 + 1 % 8) % 8 = 2 := by decide
    rw [hn] at hmod
    have he1 : e = 1 := by
      match e with
      | 0 => exact absurd hmod (by decide)
      | 1 => rfl
      | 2 => exact absurd hmod (by decide)
      | (n + 3) =>
        have h0 := pow2_ge3_mod8 n
        rw [h0] at hmod
        exact absurd hmod (by decide)
    have h21 : (2 : Nat) ^ 1 = 2 := by decide
    rw [he1, h21] at h
    have h3j1 : 3 ^ j = 1 := by omega
    match j with
    | 0 => exact Or.inl rfl
    | (n + 1) =>
      have hg := pow3_ge3 (n + 1) (by omega)
      omega
  | inr hodd =>
    have hj : j = 2 * (j / 2) + 1 := by omega
    have h3 : 3 ^ j % 8 = 3 := by rw [hj]; exact pow3_odd_mod8 (j / 2)
    rw [Nat.add_mod, h3] at hmod
    have hn : (3 + 1 % 8) % 8 = 4 := by decide
    rw [hn] at hmod
    have he2 : e = 2 := by
      match e with
      | 0 => exact absurd hmod (by decide)
      | 1 => exact absurd hmod (by decide)
      | 2 => rfl
      | (n + 3) =>
        have h0 := pow2_ge3_mod8 n
        rw [h0] at hmod
        exact absurd hmod (by decide)
    have h22 : (2 : Nat) ^ 2 = 4 := by decide
    rw [he2, h22] at h
    have h3j3 : 3 ^ j = 3 := by omega
    match j with
    | 0 => exact absurd h3j3 (by decide)
    | 1 => exact Or.inr rfl
    | (n + 2) =>
      have hg := pow3_ge9 (n + 2) (by omega)
      omega
