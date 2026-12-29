-- separation.lean — OPERATION 114, session 3, Command.
-- Kernel-verified port of seat B01's Theorem S (separation of admissible scales), report B01.md §3.4.
-- Core Lean 4 only (prelude; no Mathlib, no sorry, no new axioms).

theorem one_le_three_pow (n : Nat) : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)

/-- `3 ^ n` is positive. -/
theorem three_pow_pos (n : Nat) : 0 < 3 ^ n := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_three_pow n)



/-- `s < 3 ^ s`. -/
theorem lt_three_pow_self (s : Nat) : s < 3 ^ s := by
  induction s with
  | zero => exact Nat.lt_of_lt_of_le (by decide) (one_le_three_pow 0)
  | succ s ih =>
    have h1 : 1 ≤ 3 ^ s := one_le_three_pow s
    rw [Nat.pow_succ]
    omega

/-- `2 s + 1 ≤ 3 ^ s` (the only place where the numerical value of the base matters). -/
theorem two_mul_add_one_le_three_pow (s : Nat) : 2 * s + 1 ≤ 3 ^ s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    have h1 : 1 ≤ 3 ^ s := one_le_three_pow s
    rw [Nat.pow_succ]
    omega

/-- Admissible scale (B01 §0): `K = a + 3^s * j` with `s ≥ 1`, `j ≥ 1`, `4^a < 3^(s+1)`,
`a = K mod 3^s` and `3 ∤ j`. -/
structure Adm (K a s j : Nat) : Prop where
  decomp : a + 3 ^ s * j = K
  s_pos : 1 ≤ s
  j_pos : 1 ≤ j
  anchor : 4 ^ a < 3 ^ (s + 1)
  a_mod : a = K % 3 ^ s
  unit : ¬ 3 ∣ j

namespace Adm

/-- The anchor is smaller than `3^s` (in fact `a ≤ s`). -/
theorem a_lt_three_pow {K a s j : Nat} (h : Adm K a s j) : a < 3 ^ s := by
  have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (Nat.le_of_lt (by decide : (3 : Nat) < 4)) _
  have h2 : 3 ^ a < 3 ^ (s + 1) := Nat.lt_of_le_of_lt h1 h.anchor
  have h3 : a < s + 1 := by
    cases Nat.lt_or_ge a (s + 1) with
    | inl hl => exact hl
    | inr hg => exact absurd (Nat.pow_le_pow_right (by decide) hg) (Nat.not_le_of_lt h2)
  have h4 : a ≤ s := Nat.le_of_lt_succ h3
  exact Nat.lt_of_le_of_lt h4 (lt_three_pow_self s)

/-- The anchor is at most the scale. -/
theorem a_le_scale {K a s j : Nat} (h : Adm K a s j) : a ≤ s := by
  have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (Nat.le_of_lt (by decide : (3 : Nat) < 4)) _
  have h2 : 3 ^ a < 3 ^ (s + 1) := Nat.lt_of_le_of_lt h1 h.anchor
  have h3 : a < s + 1 := by
    cases Nat.lt_or_ge a (s + 1) with
    | inl hl => exact hl
    | inr hg => exact absurd (Nat.pow_le_pow_right (by decide) hg) (Nat.not_le_of_lt h2)
  exact Nat.le_of_lt_succ h3

end Adm

/-- Theorem S (i): two admissible decompositions of the same exponent are nested. -/
theorem separation_decomp {K a s j a' s' j' : Nat} (h : Adm K a s j) (h' : Adm K a' s' j')
    (hlt : s < s') :
    a' = a + 3 ^ s * (j % 3 ^ (s' - s)) ∧ j' = j / 3 ^ (s' - s) := by
  have hq : 0 < 3 ^ (s' - s) := three_pow_pos _
  have hjq : 3 ^ (s' - s) * (j / 3 ^ (s' - s)) + j % 3 ^ (s' - s) = j := Nat.div_add_mod j _
  have hpow : 3 ^ s * 3 ^ (s' - s) = 3 ^ s' := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
  have ha' : a' < 3 ^ s' := by
    rw [h'.a_mod]; exact Nat.mod_lt _ (three_pow_pos _)
  have hmod : j % 3 ^ (s' - s) < 3 ^ (s' - s) := Nat.mod_lt _ hq
  have hlt2 : a + 3 ^ s * (j % 3 ^ (s' - s)) < 3 ^ s' := by
    have hprod : 3 ^ s * (j % 3 ^ (s' - s)) + 3 ^ s ≤ 3 ^ s * 3 ^ (s' - s) := by
      have e : 3 ^ s * (j % 3 ^ (s' - s)) + 3 ^ s = 3 ^ s * (j % 3 ^ (s' - s) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [e]
      exact Nat.mul_le_mul_left _ hmod
    have ha : a < 3 ^ s := h.a_lt_three_pow
    omega
  have e1 : 3 ^ s * j = 3 ^ s * (j % 3 ^ (s' - s)) + 3 ^ s' * (j / 3 ^ (s' - s)) := by
    calc 3 ^ s * j = 3 ^ s * (3 ^ (s' - s) * (j / 3 ^ (s' - s)) + j % 3 ^ (s' - s)) := by rw [hjq]
      _ = 3 ^ s * (j % 3 ^ (s' - s)) + 3 ^ s' * (j / 3 ^ (s' - s)) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, hpow, Nat.add_comm]
  have hKeq : K = (a + 3 ^ s * (j % 3 ^ (s' - s))) + 3 ^ s' * (j / 3 ^ (s' - s)) := by
    rw [← h.decomp, e1]
    omega
  have ha'eq : a' = a + 3 ^ s * (j % 3 ^ (s' - s)) := by
    rw [h'.a_mod, hKeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
  have hjd : j' = j / 3 ^ (s' - s) := by
    apply Nat.eq_of_mul_eq_mul_left (three_pow_pos s')
    have e : a' + 3 ^ s' * j' = (a + 3 ^ s * (j % 3 ^ (s' - s))) + 3 ^ s' * (j / 3 ^ (s' - s)) := by
      rw [h'.decomp, hKeq]
    rw [ha'eq] at e
    omega
  exact ⟨ha'eq, hjd⟩

/-- Theorem S (i), continued: the remainder `r` is positive and coprime to 3. -/
theorem separation_r {K a s j a' s' j' : Nat} (h : Adm K a s j) (h' : Adm K a' s' j') (hlt : s < s') :
    1 ≤ j % 3 ^ (s' - s) ∧ ¬ 3 ∣ j % 3 ^ (s' - s) := by
  have hd := (separation_decomp h h' hlt).2
  have hq3 : 3 ∣ 3 ^ (s' - s) := by
    obtain ⟨m, hm⟩ : ∃ m, s' - s = m + 1 := ⟨s' - s - 1, by omega⟩
    rw [hm, Nat.pow_succ]
    exact Nat.dvd_mul_left 3 (3 ^ m)
  have hrCop : ¬ 3 ∣ j % 3 ^ (s' - s) := by
    intro hdiv
    have h3 : 3 ∣ 3 ^ (s' - s) * (j / 3 ^ (s' - s)) := Nat.dvd_mul_right_of_dvd hq3 _
    have h4 : 3 ∣ 3 ^ (s' - s) * (j / 3 ^ (s' - s)) + j % 3 ^ (s' - s) := Nat.dvd_add h3 hdiv
    rw [Nat.div_add_mod j (3 ^ (s' - s))] at h4
    exact h.unit h4
  refine ⟨?_, hrCop⟩
  cases Nat.eq_zero_or_pos (j % 3 ^ (s' - s)) with
  | inl h0 =>
    rw [h0] at hrCop
    exact absurd (Nat.dvd_zero 3) hrCop
  | inr h => exact h

/-- Theorem S (ii): the anchor of the larger scale is at least `3^s`, hence `4^(3^s) < 3^(s'+1)`. -/
theorem separation_anchor {K a s j a' s' j' : Nat} (h : Adm K a s j) (h' : Adm K a' s' j') (hlt : s < s') :
    3 ^ s ≤ a' ∧ 4 ^ 3 ^ s < 3 ^ (s' + 1) := by
  have hd := (separation_decomp h h' hlt).1
  have hr := (separation_r h h' hlt).1
  have hge : 3 ^ s ≤ a' := by
    rw [hd]
    have : 3 ^ s * 1 ≤ 3 ^ s * (j % 3 ^ (s' - s)) := Nat.mul_le_mul_left _ hr
    omega
  refine ⟨hge, ?_⟩
  calc 4 ^ 3 ^ s ≤ 4 ^ a' := Nat.pow_le_pow_right (by decide) hge
    _ < 3 ^ (s' + 1) := h'.anchor

/-- **Theorem S (iii)** — separation of admissible scales: if `s < s'` are both admissible for `K`,
then `s' ≥ 2 s + 1`; so the linear window `[s+1, 2s+1]` of the smaller chart lies inside the anchor
block `[0, s']` of the larger chart. -/
theorem separation {K a s j a' s' j' : Nat} (h : Adm K a s j) (h' : Adm K a' s' j') (hlt : s < s') :
    2 * s + 1 ≤ s' := by
  have h1 : 3 ^ 3 ^ s ≤ 4 ^ 3 ^ s := Nat.pow_le_pow_left (Nat.le_of_lt (by decide : (3 : Nat) < 4)) _
  have h2 : 3 ^ 3 ^ s < 3 ^ (s' + 1) := Nat.lt_of_le_of_lt h1 (separation_anchor h h' hlt).2
  have h3 : 3 ^ s < s' + 1 := by
    cases Nat.lt_or_ge (3 ^ s) (s' + 1) with
    | inl hl => exact hl
    | inr hg => exact absurd (Nat.pow_le_pow_right (by decide) hg) (Nat.not_le_of_lt h2)
  have h4 := two_mul_add_one_le_three_pow s
  omega

/-- Theorem S (iv), first half: a chain of scales with gaps `≥ 2s + 1` grows at least like `2^n - 1`. -/
theorem separation_chain (f : Nat → Nat) (h1 : 1 ≤ f 0) (h : ∀ n, 2 * f n + 1 ≤ f (n + 1)) :
    ∀ n, 2 ^ n ≤ f n + 1 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := h n
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Theorem S (iv), second half: every non-first scale has anchor at least `3` to the previous scale. -/
theorem separation_anchor_le_K {K a s j a' s' j' : Nat} (h : Adm K a s j) (h' : Adm K a' s' j')
    (hlt : s < s') : 3 ^ s ≤ K := by
  have h1 := (separation_anchor h h' hlt).1
  have h2 : a' ≤ K := by
    have := h'.decomp
    omega
  exact Nat.le_trans h1 h2

/-- Theorem S (iv): if `f 0 < f 1 < …` are all admissible scales of `K` (consecutive ones separated as in
Theorem S (iii)), then `3 ^ (2^n − 1) ≤ K`: the number of admissible scales is at most
`1 + log₂(log₃ K + 1)`. -/
theorem separation_count (K : Nat) (f : Nat → Nat) (h : ∀ n, 2 * f n + 1 ≤ f (n + 1))
    (hadm : ∀ n, ∃ a j, Adm K a (f n) j) : ∀ n, 3 ^ (2 ^ n - 1) ≤ K := by
  intro n
  obtain ⟨a, j, ha⟩ := hadm n
  obtain ⟨a', j', ha'⟩ := hadm (n + 1)
  have hlt : f n < f (n + 1) := by have := h n; omega
  have h1 : 3 ^ f n ≤ K := separation_anchor_le_K ha ha' hlt
  obtain ⟨a₀, j₀, h₀⟩ := hadm 0
  have h2 : 2 ^ n ≤ f n + 1 := separation_chain f h₀.s_pos h n
  have h3 : 2 ^ n - 1 ≤ f n := by omega
  calc 3 ^ (2 ^ n - 1) ≤ 3 ^ f n := Nat.pow_le_pow_right (by decide) h3
    _ ≤ K := h1

#print axioms separation
#print axioms separation_decomp
#print axioms separation_count
