/-
r1d_statement.lean — OPERATION 114 / selector round r1d.

THE ERDOS TERNARY-2 CONJECTURE, EXACT STATEMENT, FROM THE SINGLE GATE.

The two recursive definitions `noTernaryTwo` and `hasTernaryTwo` are copied verbatim from the
repository monolith `ErdosTernary2.lean` (well-founded recursion, Lean core only).  This file
proves, in Lean core on top of `spine.lean`:

  2. the digit bridge between the recursive definitions and the ternary digits `d p x`;
  3. `quiet x ↔ noTernaryTwo x = true`;
  4. odd exponents: `noTernaryTwo (2 ^ n) = false` for every odd n (unconditional);
  5. even exponents reduce to powers of 4;
  6. the monolith's theorem `∀ n ≥ 9, noTernaryTwo (2 ^ n) = false` from the gate
     `Gate := ∀ K ≥ 5, ¬ quiet (4 ^ K)`;
  7. the gate in the two-face form of `certificate.lean`;
  8. the small exceptions n = 0, 2, 8 (quiet) and the exponents below 9 (loud).

Everything except the two statements that take the gate as a hypothesis is unconditional.

Lean 4.33.0-rc2 core only (plus `spine.lean`).  No new axioms.
-/

import spine

namespace R1D

/-! ### 1. The monolith's definitions (verbatim) -/

def noTernaryTwo (n : Nat) : Bool :=
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

def hasTernaryTwo (n : Nat) : Bool :=
  if n = 0 then false
  else if n % 3 = 2 then true
  else hasTernaryTwo (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide : 1 < 3)

/-! ### 2. The digit bridge -/

/-- Column 0 is the residue modulo 3. -/
theorem d_zero (x : Nat) : d 0 x = x % 3 := by
  unfold d
  simp only [Nat.pow_zero, Nat.div_one]

/-- Column p + 1 of x is column p of x / 3. -/
theorem d_succ (p x : Nat) : d (p + 1) x = d p (x / 3) := by
  have h := digit_shift x 0 p
  rw [Nat.zero_add, Nat.pow_one] at h
  have hp : p + 1 = 1 + p := Nat.add_comm p 1
  rw [hp]
  exact h

/-- A digit 2 in column p makes `hasTernaryTwo` answer `true` (induction on the column). -/
theorem hasTernaryTwo_of_digit (p : Nat) : ∀ n, d p n = 2 → hasTernaryTwo n = true := by
  induction p with
  | zero =>
    intro n h
    rw [d_zero] at h
    have hn : n ≠ 0 := by omega
    rw [hasTernaryTwo.eq_def n, if_neg hn, if_pos h]
  | succ p ih =>
    intro n h
    rw [d_succ] at h
    have hh := ih (n / 3) h
    rw [hasTernaryTwo.eq_def n]
    by_cases hn : n = 0
    · subst hn
      have h0 : d p (0 / 3 : Nat) = 0 := by
        unfold d
        simp
      rw [h0] at h
      exact absurd h (by decide)
    · rw [if_neg hn]
      by_cases hmod : n % 3 = 2
      · rw [if_pos hmod]
      · rw [if_neg hmod]
        exact hh

/-- `hasTernaryTwo n = true` produces a column that carries the digit 2 (strong induction on n). -/
theorem has_two_witness : ∀ n, hasTernaryTwo n = true → ∃ p, d p n = 2 :=
  fun n => Nat.strongRecOn n (fun n ih h => by
    rw [hasTernaryTwo.eq_def n] at h
    by_cases hn : n = 0
    · rw [if_pos hn] at h
      exact absurd h (by decide)
    · rw [if_neg hn] at h
      by_cases hmod : n % 3 = 2
      · refine ⟨0, ?_⟩
        rw [d_zero]
        exact hmod
      · rw [if_neg hmod] at h
        have hlt : n / 3 < n := Nat.div_lt_self (by omega) (by decide : 1 < 3)
        obtain ⟨p, hp⟩ := ih (n / 3) hlt h
        exact ⟨p + 1, by rw [d_succ]; exact hp⟩)

theorem hasTernaryTwo_true_iff (n : Nat) : hasTernaryTwo n = true ↔ ∃ p, d p n = 2 :=
  ⟨has_two_witness n, fun ⟨p, hp⟩ => hasTernaryTwo_of_digit p n hp⟩

/-- The two recursions are each other's negation (strong induction on n). -/
theorem no_two_iff_not_has_two (n : Nat) : noTernaryTwo n = true ↔ hasTernaryTwo n = false :=
  Nat.strongRecOn n (fun n ih => by
    by_cases hn : n = 0
    · subst hn
      rw [noTernaryTwo.eq_def 0, if_pos rfl, hasTernaryTwo.eq_def 0, if_pos rfl]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [noTernaryTwo.eq_def n, if_neg hn, hasTernaryTwo.eq_def n, if_neg hn]
      by_cases hmod : n % 3 = 2
      · rw [if_pos hmod, if_pos hmod]
        exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      · rw [if_neg hmod, if_neg hmod]
        exact ih (n / 3) (Nat.div_lt_self (by omega) (by decide : 1 < 3)))

theorem noTernaryTwo_false_iff (n : Nat) : noTernaryTwo n = false ↔ ∃ p, d p n = 2 := by
  constructor
  · intro h
    apply (hasTernaryTwo_true_iff n).mp
    cases hb : hasTernaryTwo n with
    | true => rfl
    | false =>
      have hn : noTernaryTwo n = true := (no_two_iff_not_has_two n).mpr hb
      rw [h] at hn
      exact Bool.noConfusion hn
  · intro h
    have ht : hasTernaryTwo n = true := (hasTernaryTwo_true_iff n).mpr h
    cases hb : noTernaryTwo n with
    | false => rfl
    | true =>
      have hf : hasTernaryTwo n = false := (no_two_iff_not_has_two n).mp hb
      rw [ht] at hf
      exact Bool.noConfusion hf

/-! ### 3. Quiet numbers -/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

theorem quiet_iff_no_two (x : Nat) : quiet x ↔ noTernaryTwo x = true := by
  constructor
  · intro h
    have hnex : ¬ ∃ p, d p x = 2 := fun ⟨p, hp⟩ => h p hp
    cases hb : noTernaryTwo x with
    | true => rfl
    | false => exact absurd ((noTernaryTwo_false_iff x).mp hb) hnex
  · intro h p hp
    have hf : noTernaryTwo x = false := (noTernaryTwo_false_iff x).mpr ⟨p, hp⟩
    rw [h] at hf
    exact Bool.noConfusion hf

/-! ### 4. Odd exponents -/

/-- 64 ≡ 1 (mod 9). -/
theorem pow64_mod9 (q : Nat) : 64 ^ q % 9 = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    calc 64 ^ (q + 1) % 9 = (64 ^ q * 64) % 9 := by rw [Nat.pow_succ]
      _ = (64 ^ q % 9 * (64 % 9)) % 9 := Nat.mul_mod (64 ^ q) 64 9
      _ = (1 * (64 % 9)) % 9 := by rw [ih]
      _ = 1 := by decide

/-- 2^(6q + r) ≡ 2^r (mod 9): the order of 2 modulo 9 is 6. -/
theorem two_pow_six_mul_add (q r : Nat) : 2 ^ (6 * q + r) % 9 = 2 ^ r % 9 := by
  have h1 : 2 ^ (6 * q + r) = 64 ^ q * 2 ^ r := by
    calc 2 ^ (6 * q + r) = 2 ^ (6 * q) * 2 ^ r := Nat.pow_add 2 (6 * q) r
      _ = (2 ^ 6) ^ q * 2 ^ r := by rw [Nat.pow_mul]
      _ = 64 ^ q * 2 ^ r := rfl
  rw [h1, Nat.mul_mod, pow64_mod9, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.mod_lt (2 ^ r) (by decide : 0 < 9))

/-- For odd n the residue of 2^n modulo 9 is 2, 5 or 8 (n = 6q + r with r ∈ {1, 3, 5}). -/
theorem two_pow_odd_mod_six (n : Nat) (hn : n % 2 = 1) :
    2 ^ n % 9 = 2 ∨ 2 ^ n % 9 = 5 ∨ 2 ^ n % 9 = 8 := by
  have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  have hsplit : n = 6 * (n / 6) + n % 6 := by omega
  have hkey := two_pow_six_mul_add (n / 6) (n % 6)
  rw [← hsplit] at hkey
  rcases hres with h | h | h
  · -- n % 6 = 1: 2 ^ 1 = 2
    rw [h] at hkey
    exact Or.inl hkey
  · -- n % 6 = 3: 2 ^ 3 = 8
    rw [h] at hkey
    exact Or.inr (Or.inr hkey)
  · -- n % 6 = 5: 2 ^ 5 = 32 ≡ 5 (mod 9)
    rw [h] at hkey
    exact Or.inr (Or.inl hkey)

/-- Numbers that agree modulo 9 have the same column 0. -/
theorem digit_zero_of_mod9 {x r : Nat} (h : x % 9 = r % 9) : d 0 x = d 0 r :=
  digit_eq_of_mod (k := 2) (p := 0) (by omega)
    (by rw [show (3 : Nat) ^ 2 = 9 from rfl]; exact h)

/-- Odd exponents: 2 = 2₃, 5 = 12₃ and 8 = 22₃ all carry a digit 2 in column 0. -/
theorem odd_loud (n : Nat) (hn : n % 2 = 1) : noTernaryTwo (2 ^ n) = false := by
  apply (noTernaryTwo_false_iff (2 ^ n)).mpr
  rcases two_pow_odd_mod_six n hn with h | h | h
  · exact ⟨0, by
      calc d 0 (2 ^ n) = d 0 2 := digit_zero_of_mod9 (r := 2) h
        _ = 2 := by decide⟩
  · exact ⟨0, by
      calc d 0 (2 ^ n) = d 0 5 := digit_zero_of_mod9 (r := 5) h
        _ = 2 := by decide⟩
  · exact ⟨0, by
      calc d 0 (2 ^ n) = d 0 8 := digit_zero_of_mod9 (r := 8) h
        _ = 2 := by decide⟩

/-! ### 5. Even exponents -/

theorem two_pow_two_mul (k : Nat) : 2 ^ (2 * k) = 4 ^ k := by
  calc 2 ^ (2 * k) = (2 ^ 2) ^ k := by rw [Nat.pow_mul]
    _ = 4 ^ k := rfl

theorem two_pow_even (n : Nat) (hn : n % 2 = 0) : 2 ^ n = 4 ^ (n / 2) := by
  have hk : n = 2 * (n / 2) := by
    have hdm := Nat.div_add_mod n 2
    omega
  have h := two_pow_two_mul (n / 2)
  rw [← hk] at h
  exact h

/-! ### 6. The monolith's theorem from the gate -/

/-- THE GATE: every exponent K ≥ 5 gives a power of 4 with a digit 2. -/
def Gate : Prop := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)

/-- A number that is not quiet exhibits a digit 2 (classical). -/
theorem exists_digit_of_not_quiet (x : Nat) (h : ¬ quiet x) : ∃ p, d p x = 2 :=
  Classical.byContradiction fun hc => h fun p hdp => hc ⟨p, hdp⟩

/-- A digit 2 in any column makes the number loud. -/
theorem loud_of_digit {x : Nat} {p : Nat} (h : d p x = 2) : ¬ quiet x := fun hq => hq p h

theorem not_quiet_pow4 (hgate : Gate) (K : Nat) (hK : 5 ≤ K) : noTernaryTwo (4 ^ K) = false :=
  (noTernaryTwo_false_iff (4 ^ K)).mpr (exists_digit_of_not_quiet (4 ^ K) (hgate K hK))

/-- The monolith's theorem, from the gate: odd n by part 4, even n ≥ 10 by parts 3 and 5. -/
theorem erdos_ternary_2_of_gate (hgate : Gate) (n : Nat) (hn : 9 ≤ n) :
    noTernaryTwo (2 ^ n) = false := by
  by_cases hodd : n % 2 = 1
  · exact odd_loud n hodd
  · have heven : n % 2 = 0 := by omega
    have hK : 5 ≤ n / 2 := by omega
    have h := not_quiet_pow4 hgate (n / 2) hK
    rw [← two_pow_even n heven] at h
    exact h

/-- The Erdos ternary-2 conjecture for powers of 2, in the monolith's formulation. -/
def ErdosTernary2 : Prop := ∀ n, 9 ≤ n → noTernaryTwo (2 ^ n) = false

theorem erdos_ternary_2_universal (hgate : Gate) : ErdosTernary2 :=
  fun n hn => erdos_ternary_2_of_gate hgate n hn

/-! ### 7. The gate in the certificate's two-face form -/

/-- Theorem 1 (R2 rung): 4^(3m + 2) ≡ 7 (mod 9). -/
theorem four_pow_3m2_mod9 (m : Nat) : 4 ^ (3 * m + 2) % 9 = 7 := by
  have e1 : 4 ^ (3 * m + 2) = 64 ^ m * 16 := by
    calc 4 ^ (3 * m + 2) = 4 ^ (3 * m) * 4 ^ 2 := Nat.pow_add 4 (3 * m) 2
      _ = (4 ^ 3) ^ m * 4 ^ 2 := by rw [Nat.pow_mul]
      _ = 64 ^ m * 16 := rfl
  calc 4 ^ (3 * m + 2) % 9 = (64 ^ m * 16) % 9 := by rw [e1]
    _ = (64 ^ m % 9 * (16 % 9)) % 9 := Nat.mul_mod (64 ^ m) 16 9
    _ = (1 * (16 % 9)) % 9 := by rw [pow64_mod9]
    _ = 7 := by decide

/-- Column 1 of a number ≡ 7 (mod 9) is 2 (7 = 21₃). -/
theorem d1_of_mod9 {x : Nat} (h : x % 9 = 7) : d 1 x = 2 :=
  calc d 1 x = d 1 7 :=
      digit_eq_of_mod (k := 2) (p := 1) (by omega)
        (by rw [show (3 : Nat) ^ 2 = 9 from rfl]; exact h)
    _ = 2 := by decide

theorem loud_of_mod9_seven {x : Nat} (h : x % 9 = 7) : ¬ quiet x := loud_of_digit (d1_of_mod9 h)

/-- The one exponent K ≡ 1 (mod 3) that the face σ = 1 does not cover: K = 13. -/
theorem kill_K13 : d 10 (4 ^ 13) = 2 := by decide

/-- The certificate: every exponent K ≥ 5 is loud, from the two faces. -/
theorem not_quiet_pow4_of_faces
    (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))
    (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v))) : ∀ K, 5 ≤ K → ¬ quiet (4 ^ K) := by
  intro K hK
  match h3 : K % 3 with
  | 2 =>
    have hsplit : K = 3 * (K / 3) + 2 := by omega
    have hm : 4 ^ K % 9 = 7 := by
      rw [hsplit]
      exact four_pow_3m2_mod9 (K / 3)
    exact loud_of_mod9_seven hm
  | 0 =>
    have hsplit : K = 3 * (K / 3) := by omega
    have hm1 : 1 ≤ K / 3 := by omega
    have hnq := h0 (K / 3) hm1
    rw [← hsplit] at hnq
    exact hnq
  | 1 =>
    have hsplit : K = 3 * ((K - 1) / 3) + 1 := by omega
    have hm2 : 2 ≤ (K - 1) / 3 := by omega
    by_cases h4 : (K - 1) / 3 = 4
    · have hK13 : K = 13 := by omega
      rw [hK13]
      exact loud_of_digit kill_K13
    · have hnq := h1 ((K - 1) / 3) hm2 h4
      rw [← hsplit] at hnq
      exact hnq
  | (n + 3) => omega

theorem gate_of_faces
    (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))
    (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v))) : Gate :=
  fun K hK => not_quiet_pow4_of_faces h1 h0 K hK

/-- The conjecture from the two faces of the gate. -/
theorem erdos_ternary_2_of_faces
    (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))
    (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v))) : ErdosTernary2 :=
  erdos_ternary_2_universal (gate_of_faces h1 h0)

/-! ### 8. The small exceptions (unconditional) -/

/-- A number below 3^k is quiet as soon as its columns 0..k-1 avoid the digit 2. -/
theorem quiet_of_lt (x : Nat) (k : Nat) (hx : x < 3 ^ k) (h : ∀ p, p < k → d p x ≠ 2) :
    quiet x := by
  intro p
  by_cases hlt : p < k
  · exact h p hlt
  · have hdvd : 3 ^ k ∣ 3 ^ p := Nat.pow_dvd_pow 3 (by omega : k ≤ p)
    have hxp : x < 3 ^ p := by
      calc x < 3 ^ k := hx
        _ ≤ 3 ^ p := Nat.le_of_dvd (three_pow_pos p) hdvd
    have hd : d p x = 0 := by
      unfold d
      rw [Nat.div_eq_of_lt hxp, Nat.zero_mod] <;> rfl
    rw [hd]
    exact (by decide : (0 : Nat) ≠ 2)

theorem quiet_pow_two_zero : quiet (2 ^ 0) := quiet_of_lt (2 ^ 0) 1 (by decide) (by decide)

theorem quiet_pow_two_two : quiet (2 ^ 2) := quiet_of_lt (2 ^ 2) 2 (by decide) (by decide)

theorem quiet_pow_two_eight : quiet (2 ^ 8) := quiet_of_lt (2 ^ 8) 6 (by decide) (by decide)

/-- Exponents 1, 3, 4, 5, 6, 7 (witness columns 0, 0, 1, 0, 3, 0). -/
theorem loud_below_nine : ∀ n, n < 9 → n ≠ 0 → n ≠ 2 → n ≠ 8 → noTernaryTwo (2 ^ n) = false := by
  intro n hn h0 h2 h8
  have hc : n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  apply (noTernaryTwo_false_iff (2 ^ n)).mpr
  rcases hc with h | h | h | h | h | h
  · subst h; exact ⟨0, by decide⟩
  · subst h; exact ⟨0, by decide⟩
  · subst h; exact ⟨1, by decide⟩
  · subst h; exact ⟨0, by decide⟩
  · subst h; exact ⟨3, by decide⟩
  · subst h; exact ⟨0, by decide⟩

/-! ### Audit: axioms of every theorem in this file -/

#print axioms d_zero
#print axioms d_succ
#print axioms hasTernaryTwo_of_digit
#print axioms has_two_witness
#print axioms hasTernaryTwo_true_iff
#print axioms no_two_iff_not_has_two
#print axioms noTernaryTwo_false_iff
#print axioms quiet_iff_no_two
#print axioms pow64_mod9
#print axioms two_pow_six_mul_add
#print axioms two_pow_odd_mod_six
#print axioms digit_zero_of_mod9
#print axioms odd_loud
#print axioms two_pow_two_mul
#print axioms two_pow_even
#print axioms exists_digit_of_not_quiet
#print axioms loud_of_digit
#print axioms not_quiet_pow4
#print axioms erdos_ternary_2_of_gate
#print axioms erdos_ternary_2_universal
#print axioms four_pow_3m2_mod9
#print axioms d1_of_mod9
#print axioms loud_of_mod9_seven
#print axioms kill_K13
#print axioms not_quiet_pow4_of_faces
#print axioms gate_of_faces
#print axioms erdos_ternary_2_of_faces
#print axioms quiet_of_lt
#print axioms quiet_pow_two_zero
#print axioms quiet_pow_two_two
#print axioms quiet_pow_two_eight
#print axioms loud_below_nine

end R1D
