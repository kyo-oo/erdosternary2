/-
OPERATION 114 — V-WAVE — CERTIFICATE.lean (REBUILD of the wiped K-wave KF-04 master file)
=========================================================================================
The GATE — ABSORB-TERMINATE (= H-KB = PRIM-EXCL) — in EXCL form plugs in as the two
explicit hypotheses below; this file then derives the Erdos ternary conjecture for
powers of 4 mechanically:

  L1_EXCL (h1): ∀ v ≥ 2, v ≠ 4 : ¬ quiet (4^(3v+1))
  L0_EXCL (h0): ∀ v ≥ 1        : ¬ quiet (4^(3v))
  TARGET     : ∀ K ≥ 5, ∃ p, d p (4^K) = 2        (d p x = x / 3^p % 3, LSB-indexed)

Lean 4.37.1 core ONLY (no imports, no Mathlib). No sorry, no admit, no new axioms,
no native_decide. Rebuilt by GLM (V-wave seat V46/V51) after the sandbox wipe erased
the K-wave Lean bundle (was: 458 lines, CI-green, exit 0, 0.74 s; axioms
[propext, Classical.choice, Quot.sound]).
-/

/-- p-th ternary digit, LSB-indexed (repo convention `digit3`). -/
def d (p : Nat) (x : Nat) : Nat := x / 3 ^ p % 3

/-- All ternary digits of x lie in {0,1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### THEOREM 1 (R2 rung): every exponent ≡ 2 (mod 3) dies at column 1 -/

theorem pow64_mod9 (m : Nat) : 64 ^ m % 9 = 1 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem pow4_3m2_mod9 (m : Nat) : 4 ^ (3 * m + 2) % 9 = 7 := by
  have e1 : 4 ^ (3 * m + 2) = 64 ^ m * 16 := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [e1, Nat.mul_mod, pow64_mod9]

theorem d1_of_mod9 {x : Nat} (h : x % 9 = 7) : d 1 x = 2 := by
  unfold d
  omega

/-- THEOREM 1: K ≡ 2 (mod 3) ⟹ digit 2 at column 1. -/
theorem theorem1 (K : Nat) (hK : K % 3 = 2) : d 1 (4 ^ K) = 2 := by
  have hsplit : 4 ^ K % 9 = 7 := by
    have : K = 3 * (K / 3) + 2 := by omega
    rw [this]
    exact pow4_3m2_mod9 (K / 3)
  exact d1_of_mod9 hsplit

/-! ### Numeral kill: K = 13 (the only stall point of the residue certificate) -/

theorem kill_K13 : d 10 (4 ^ 13) = 2 := by
  decide

/-! ### THE CERTIFICATE (route A — residue form; hypothesis-complete) -/

theorem erdos_ternary_pow4'
    (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))   -- L1_EXCL (THE GATE, σ = 1)
    (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v)))               -- L0_EXCL (THE GATE, σ = 0)
    : ∀ K, 5 ≤ K → ∃ p, d p (4 ^ K) = 2 := by
  intro K hK
  -- ¬ quiet → ∃ digit 2
  have open_nq : ∀ m : Nat, ¬ quiet m → ∃ p, d p m = 2 :=
    fun m hm => Classical.byContradiction fun hc => hm (fun p hdp => hc ⟨p, hdp⟩)
  match h3 : K % 3 with
  | 2 =>
    exact ⟨1, theorem1 K h3⟩
  | 0 =>
    have hsplit : K = 3 * (K / 3) := by omega
    have hm1 : 1 ≤ K / 3 := by omega
    have hnq := h0 (K / 3) hm1
    rw [← hsplit] at hnq
    exact open_nq _ hnq
  | 1 =>
    have hsplit : K = 3 * ((K - 1) / 3) + 1 := by omega
    have hm2 : 2 ≤ (K - 1) / 3 := by omega
    by_cases h4 : (K - 1) / 3 = 4
    · -- K = 13: the one stall point — numeral kill
      have hK13 : K = 13 := by omega
      rw [hK13]
      exact ⟨10, kill_K13⟩
    · have hnq := h1 ((K - 1) / 3) hm2 h4
      rw [← hsplit] at hnq
      exact open_nq _ hnq
  | (n + 3) => omega

/-! ### Wiring instructions (for the day the GATE falls)
Supply `h1`/`h0` (ABSORB-TERMINATE in EXCL form) — for example as one-line lemmas
proving ¬quiet(4^(3v+ε)) from the kill route (L-JOINT / socket exclusion) — and
`erdos_ternary_pow4' h1 h0` IS the full conjecture. No other integration needed.
The K-wave's Certificate B (POWER route via L1_POWER_of_EXCL / L0r_POWER_of_EXCL,
requiring ODD-2 + Mod8 + the Descent Lemma) is rebuilt separately in
bridgeb.lean / descent.lean (WIP). -/

#print axioms erdos_ternary_pow4'
#print axioms theorem1
#print axioms kill_K13
