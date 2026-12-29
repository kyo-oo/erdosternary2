-- PROBE 4: skeleton machinery
def d (p : Nat) (x : Nat) : Nat := (x / 3^p) % 3
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

-- decide through the def
example : d 10 (4^12) = 2 := by decide
example : d 10 (4^13) = 2 := by decide
example : d 1 (4^5) = 2 := by decide
example : d 2 (4^6) = 2 := by decide
example : d 2 (4^7) = 2 := by decide
example : d 1 (4^8) = 2 := by decide
example : d 4 (4^9) = 2 := by decide
example : d 7 (4^10) = 2 := by decide
example : d 1 (4^11) = 2 := by decide

-- manual strong induction (double-Nat trick), core-only
theorem strongRecManual {P : Nat → Prop} (H : ∀ K, (∀ m, m < K → P m) → P K) : ∀ K, P K := by
  have key : ∀ n K, K ≤ n → P K := by
    intro n
    induction n with
    | zero =>
      intro K hK
      exact H K fun m hm => absurd (Nat.lt_of_lt_of_le hm hK) (Nat.not_lt_zero m)
    | succ n ih =>
      intro K hK
      exact H K fun m hm => ih m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm hK))
  intro K
  exact key K K (Nat.le_refl K)

-- Nat.strongRecOn direct use (confirmed core)
example {P : Nat → Prop} (H : ∀ K, (∀ m, m < K → P m) → P K) (K : Nat) : P K :=
  Nat.strongRecOn K H

-- base-block dispatch: K in [5,13] finite case split, core style
example (K : Nat) (h5 : 5 ≤ K) (h13 : K ≤ 13) :
    K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 := by omega

-- cases h : K % 3 with nested succ
example (K : Nat) : True := by
  cases hK : K % 3 with
  | zero => trivial
  | succ j =>
    cases j with
    | zero => trivial
    | succ j' => trivial
