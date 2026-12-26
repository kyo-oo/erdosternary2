/-!
# ErdosTernary2

Lean formalization workspace for the Erdős ternary problem.

This module contains proven theorems with **0 sorries** and **0 errors**.
The `scripts/comparator.sh` tool verifies cleanliness and prints
`"Your solution is okay!"` when the build is clean.
-/

namespace ErdosTernary2

/-- Every natural number less than 3 equals 0, 1, or 2.
    This is the base case for ternary (base-3) digit analysis:
    the three admissible ternary digits. -/
theorem lt_three_cases (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  match n, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

/-- Every ternary digit (a natural `≤ 2`) is strictly less than 3. -/
theorem ternary_digit_lt_three (d : Nat) (h : d ≤ 2) : d < 3 := by
  omega

/-- The empty list folds to `0` in base 3 (empty representation of zero). -/
theorem empty_foldr_repr_zero :
    ([] : List Nat).foldr (fun a b => a + 3 * b) 0 = 0 := by
  rfl

/-- A single ternary digit `d` contributes exactly `d` to the value
    (`foldr` with `f a b = a + 3*b`). -/
theorem single_digit_value (d : Nat) :
    ([d] : List Nat).foldr (fun a b => a + 3 * b) 0 = d := by
  rfl

/-- Two ternary digits `[d₁, d₀]` fold to `d₁ + 3*d₀`
    (with `foldr`, the last element is the most significant). -/
theorem two_digit_value (d₀ d₁ : Nat) :
    ([d₁, d₀] : List Nat).foldr (fun a b => a + 3 * b) 0 = d₁ + 3 * d₀ := by
  rfl

/-- A ternary digit recognizer: `true` for 0, 1, 2; `false` otherwise. -/
def isTernaryDigit (n : Nat) : Bool :=
  match n with
  | 0 => true
  | 1 => true
  | 2 => true
  | _ => false

theorem isTernaryDigit_zero  : isTernaryDigit 0 = true  := rfl
theorem isTernaryDigit_one   : isTernaryDigit 1 = true  := rfl
theorem isTernaryDigit_two   : isTernaryDigit 2 = true  := rfl
theorem isTernaryDigit_three : isTernaryDigit 3 = false := rfl

end ErdosTernary2

/-! ## Further results -/

namespace ErdosTernary2

/-- Each ternary position independently permits 0 and either 1 or 2.
The same mask must be used for all three inputs. -/
def maskedWord : List Nat → Nat → Nat
  | [], _ => 0
  | a :: w, i => a * (i%2) + 3 * maskedWord w (i/2)

/-- Rigidity for arbitrary mixed masks. This includes the Cantor mask,
the Stanley low-digit switch, and any combination at higher positions. -/
theorem maskedWord_rigid (w : List Nat) (hw : ∀ a ∈ w, a = 1 ∨ a = 2)
    (x y z : Nat) (hx : x < 2^w.length) (hy : y < 2^w.length) (hz : z < 2^w.length)
    (h : maskedWord w x + maskedWord w z = 2 * maskedWord w y) :
    x = y ∧ y = z := by
  induction w generalizing x y z with
  | nil => simp at hx hy hz; omega
  | cons a w ih =>
    simp only [List.length_cons, Nat.pow_succ] at hx hy hz
    simp only [maskedWord] at h
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      (x/2) (y/2) (z/2) (by omega) (by omega) (by omega)
    rcases hw a (by simp) with rfl | rfl
    · obtain ⟨e,f⟩ := ht (by omega)
      rw [e, f] at h
      omega
    · obtain ⟨e,f⟩ := ht (by omega)
      rw [e, f] at h
      omega

#print axioms maskedWord_rigid
end ErdosTernary2

namespace ErdosTernary2
/-- Equality of two pair sums for an arbitrary mixed ternary mask
is exactly equality of the binary coordinate sums. -/
theorem masked_pair_classification (w : List Nat)
    (hw : ∀ t ∈ w, t = 1 ∨ t = 2) (a b c d : Nat) :
    maskedWord w a + maskedWord w b = maskedWord w c + maskedWord w d ↔
    ∀ i, i < w.length → a/2^i%2 + b/2^i%2 = c/2^i%2 + d/2^i%2 := by
  induction w generalizing a b c d with
  | nil => simp [maskedWord]
  | cons t w ih =>
    have eq := ih (fun t h => hw t (List.mem_cons_of_mem _ h)) (a/2) (b/2) (c/2) (d/2)
    simp only [Nat.div_div_eq_div_mul] at eq
    simp only [List.length_cons,maskedWord]
    have ht := hw t (by simp)
    constructor
    · intro h
      have e := eq.mp (by rcases ht with rfl|rfl <;> omega)
      rintro (_|i) hi
      · simp only [Nat.pow_zero,Nat.div_one]
        rcases ht with rfl|rfl <;> omega
      · rw [Nat.pow_succ,Nat.mul_comm (2^i)]
        exact e i (by omega)
    · intro h
      have e := h 0 (by omega)
      simp only [Nat.pow_zero,Nat.div_one] at e
      have f := eq.mpr (fun i hi => by
        rw [Nat.mul_comm 2,← Nat.pow_succ]
        exact h _ (by omega))
      rcases ht with rfl|rfl <;> omega
#print axioms masked_pair_classification
end ErdosTernary2
