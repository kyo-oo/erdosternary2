theorem pow64_mod9 (m : Nat) : (64^m) % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem thm1_mod (m : Nat) : (4^(3*m+2)) % 9 = 7 := by
  have h2 : (4:Nat)^2 = 16 := by decide
  have h3 : (4:Nat)^3 = 64 := by decide
  have e : (4:Nat)^(3*m+2) = 16 * 64^m := by
    rw [Nat.pow_add, Nat.pow_mul, h3, h2, Nat.mul_comm]
  rw [e, Nat.mul_mod, pow64_mod9]

-- witnesses explicit; omega closes each arithmetic side-goal
example (K : Nat) (hK : K % 3 = 2) : ∃ m, K = 3*m+2 := ⟨K/3, by omega⟩
example (K : Nat) (hK : K % 3 = 1) (hK5 : 5 ≤ K) : ∃ m, K = 3*m+1 ∧ 2 ≤ m := ⟨(K-1)/3, by omega⟩
example (K : Nat) (hK : K % 3 = 0) (hK5 : 5 ≤ K) : ∃ m, K = 3*m ∧ 2 ≤ m := ⟨K/3, by omega⟩
example (K : Nat) (hK : K % 3 = 1) (hK5 : 5 ≤ K) : 13 ≤ K → 5 ≤ (K-1)/3 := by omega
example (K : Nat) (hK : K % 3 = 0) (hK5 : 5 ≤ K) : 14 ≤ K → 5 ≤ K/3 := by omega
example (K : Nat) (hK : K % 3 = 1) (hK : K % 3 = 1) : True := trivial

-- m < K bookkeeping for the IH invocation
example (K m : Nat) (hK : K = 3*m+1) (hm : 2 ≤ m) : m < K := by omega
example (K m : Nat) (hK : K = 3*m) (hm : 2 ≤ m) : m < K := by omega

-- quiet/unfold conversions
def d (p : Nat) (x : Nat) : Nat := (x / 3^p) % 3
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

theorem exists_of_not_quiet {x : Nat} (h : ¬ quiet x) : ∃ p, d p x = 2 :=
  Classical.byContradiction fun hc => h fun p hp => hc ⟨p, hp⟩

theorem not_quiet_of_exists {x : Nat} (h : ∃ p, d p x = 2) : ¬ quiet x := by
  intro hq
  obtain ⟨p, hp⟩ := h   -- obtain NOT core; test alternative below
  exact hq p hp

theorem not_quiet_of_exists' {x : Nat} (h : ∃ p, d p x = 2) : ¬ quiet x := fun hq =>
  match h with | ⟨p, hp⟩ => hq p hp
