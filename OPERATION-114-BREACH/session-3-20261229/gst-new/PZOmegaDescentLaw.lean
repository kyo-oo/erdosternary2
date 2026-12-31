-- Operation 114, seat PZ (alien law builder: the Ω-termination descent, GST-only): Ω∞ DESCENT LAWS.
-- Repository mathematics only: ErdosTernary2.lean (Ω∞ orbit L6870, bad set L7013/L7035, seeded affine bridge
-- L7276, handwritten U-potential L9381–L9435, U-telescope L9458/L9506, regeneration L10064/L10083, residual
-- NULL step L10419/L10653) and PADivisionAForcingLaw.lean (FL2).  Every theorem is a composition of repository
-- theorems; ingredient line numbers in operation-114/reports/PZ.md.  Tactics: exact, intro, rw, refine, obtain,
-- rcases, induction, omega, decide on closed numerals.  No sorry / admit / axiom / native_decide / set_option.
-- Composition proofs kernel-checked on core Lean 4.33.0-rc2 with operation-114/wave-15/PZ/HarnessPZ.lean
-- (verbatim definitions + ingredient statements as stand-ins); this file itself needs the Mathlib build (CI lane).
import ErdosTernary2
import PADivisionAForcingLaw

-- REPAIR (wave-18/RX): `CantorianPower` (GSTClimbInfiniteFamily.lean L390) is declared inside the namespace
-- `GSTClimbInfiniteFamily`; the `open` of PADivisionAForcingLaw does not propagate to this module.
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## 0. Definitional bridges (all `rfl` / `Iff.rfl`) -/

/-- `gstAffineMulCarry 4` (ErdosTernary2.lean L6777) and `gstAffineMulCarryS 4` (L8997) are the same function. -/
theorem op114_pz_affine_carry_eq (D X j : Nat) : gstAffineMulCarry 4 D X j = gstAffineMulCarryS 4 D X j := rfl
#print axioms op114_pz_affine_carry_eq

/-- `gstDigit` (L4769) and `gstDigitS` (L8993) are the same function. -/
theorem op114_pz_digit_eq (X j : Nat) : gstDigit X j = gstDigitS X j := rfl
#print axioms op114_pz_digit_eq

/-- `GSTBadPair` (L4996) and `GSTBadPairS` (L9318) are the same predicate. -/
theorem op114_pz_bad_pair_iff (C d : Nat) : GSTBadPair C d ↔ GSTBadPairS C d := Iff.rfl
#print axioms op114_pz_bad_pair_iff

/-- `GSTSeededAffineBadTrace` (L7271) and `GSTSeededBadTraceS` (L9999) are the same language. -/
theorem op114_pz_seeded_iff (D X : Nat) : GSTSeededAffineBadTrace D X ↔ GSTSeededBadTraceS D X := Iff.rfl
#print axioms op114_pz_seeded_iff

/-! ## 1. The Ω∞ orbit is a seeded affine bad trace: the U-potential never drops along it -/

/-- The Ω∞ parent seed `(4 * (c s % 3^k)) / 3^k` is a legal incoming carry. -/
theorem op114_pz_three_pow_pos (K : Nat) : 0 < 3^K := by
  induction K with
  | zero => decide
  | succ K ih => rw [Nat.pow_succ]; omega
#print axioms op114_pz_three_pow_pos

/-- The Ω∞ parent seed `(4 * (c s % 3^k)) / 3^k` is a legal incoming carry. -/
theorem op114_pz_seed_lt_four (s k : Nat) : (4 * (c s % 3^k)) / 3^k < 4 := by
  have hpos : 0 < 3^k := op114_pz_three_pow_pos k
  have hlt : c s % 3^k < 3^k := Nat.mod_lt _ hpos
  rw [Nat.div_lt_iff_lt_mul hpos]
  omega
#print axioms op114_pz_seed_lt_four

/-- Every row of the Ω∞ parent orbit is a bad pair in the scratch coordinates (L7276, both k and seed general). -/
theorem op114_pz_omega_seeded_bad (s k m : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m) :
    ∀ j, GSTBadPairS
      (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j)
      (gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) := by
  intro j
  exact (op114_pz_bad_pair_iff _ _).1
    ((gst_omega_infiniteBadTrace_iff_seededAffine s k m).1 hbad j)
#print axioms op114_pz_omega_seeded_bad

/-- DESCENT LAW 1 (U-potential bound along the Ω∞ orbit, every level `k`, every depth `K`; the monolith's L9579
is the case `k = 1`).  Along a bad Ω∞ orbit the U-potential telescope gives, at every depth K,
`24 * (X mod 3^K) + q(seed) ≤ 3^K * q(carry K)`: the potential never decreases. -/
theorem op114_pz_omega_u_potential_bound (s k m K : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m) :
    24 * ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^K) +
        gstHandwrittenUChargeS ((4 * (c s % 3^k)) / 3^k) ≤
      3^K * gstHandwrittenUChargeS
        (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k)
          (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) K) :=
  gst_bad_prefix_u_potential_boundS _ _ K (op114_pz_seed_lt_four s k)
    (fun j _ => op114_pz_omega_seeded_bad s k m hbad j)
#print axioms op114_pz_omega_u_potential_bound

/-- DESCENT LAW 2 (terminal U-bound along the Ω∞ orbit, every level `k`; the monolith's L9593 is `k = 1`). -/
theorem op114_pz_omega_terminal_bound (s k m K : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m)
    (hempty : (4 * (c s % 3^k)) / 3^k + 4 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) < 3^K) :
    24 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) +
        gstHandwrittenUChargeS ((4 * (c s % 3^k)) / 3^k) ≤ 5 * 3^K :=
  gst_complete_bad_u_potential_terminal_boundS _ _ K (op114_pz_seed_lt_four s k)
    (fun j => op114_pz_omega_seeded_bad s k m hbad j) hempty
#print axioms op114_pz_omega_terminal_bound

/-- Core arithmetic: powers of three are unbounded. -/
theorem op114_pz_exists_pow_three_gt (N : Nat) : ∃ K, N < 3^K := by
  induction N with
  | zero => exact ⟨0, by decide⟩
  | succ N ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases h : N + 1 < 3^K
    · exact ⟨K, h⟩
    · have heq : N + 1 = 3^K := by omega
      have hpos : 0 < 3^K := op114_pz_three_pow_pos K
      exact ⟨K+1, by rw [Nat.pow_succ, heq]; omega⟩
#print axioms op114_pz_exists_pow_three_gt

/-- A bad Ω∞ orbit always meets the terminal hypothesis at some depth: the terminal U-bound is unconditional. -/
theorem op114_pz_omega_terminal_bound_exists (s k m : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m) :
    ∃ K, (4 * (c s % 3^k)) / 3^k + 4 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) < 3^K ∧
      24 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) +
        gstHandwrittenUChargeS ((4 * (c s % 3^k)) / 3^k) ≤ 5 * 3^K := by
  obtain ⟨K, hK⟩ := op114_pz_exists_pow_three_gt
    ((4 * (c s % 3^k)) / 3^k + 4 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m))
  exact ⟨K, hK, op114_pz_omega_terminal_bound s k m K hbad hK⟩
#print axioms op114_pz_omega_terminal_bound_exists

/-- DESCENT LAW 3 (the exact Lyapunov reading).  The Ω∞ orbit is bad at every row iff the handwritten U-jump
`gstHandwrittenUJumpS` is nonnegative at every row (L9435).  Badness is exactly non-decrease of the U-potential. -/
theorem op114_pz_omega_bad_iff_jumps_nonnegative (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔
      ∀ j, 0 ≤ gstHandwrittenUJumpS (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) (gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) := by
  have hjump : ∀ j, gstHandwrittenUJumpS (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) (gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) < 0 ↔
      gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 2 ∧ (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 0 ∨
        gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 3) :=
    fun j => gst_handwritten_u_jump_negative_iff_happyS _ _ (gst_affine_carry_lt_multiplierS _ _ _ j (by decide) (op114_pz_seed_lt_four s k)) (gst_digitS_lt_three_allS _ _)
  constructor
  · intro hbad j
    have h0 : ¬ gstHandwrittenUJumpS (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) (gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) < 0 :=
      fun hlt => op114_pz_omega_seeded_bad s k m hbad j ((hjump j).1 hlt)
    omega
  · intro h
    apply (gst_omega_infiniteBadTrace_iff_seededAffine s k m).2
    apply (op114_pz_seeded_iff _ _).2
    intro j hgate
    have hlt := (hjump j).2 hgate
    have h0 := h j
    omega
#print axioms op114_pz_omega_bad_iff_jumps_nonnegative

/-- CONTRAPOSITIVE DESCENT: a single negative U-jump anywhere on the Ω∞ orbit ends the bad trace. -/
theorem op114_pz_negative_jump_kills_omega_bad (s k m : Nat)
    (hjump : ∃ j, gstHandwrittenUJumpS
        (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j)
        (gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) < 0) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  intro hbad
  obtain ⟨j, hj⟩ := hjump
  have h := (op114_pz_omega_bad_iff_jumps_nonnegative s k m).1 hbad j
  omega
#print axioms op114_pz_negative_jump_kills_omega_bad

/-- At `k = 1` the general terminal bound IS the repository's `gst_prefix_one_omega_bad_u_terminal_boundS` (L9593). -/
theorem op114_pz_terminal_bound_recovers_prefix_one (s n K : Nat) (hs : 1 ≤ s)
    (hBad : GSTOmegaInfiniteBadTrace s 1 n) (hempty : 1 + 4 * gstPrefixOneUPotentialTailS s n < 3^K) :
    24 * gstPrefixOneUPotentialTailS s n + 15 ≤ 5 * 3^K := by
  have hc3 : c s % 3 = 1 := c_mod3 s hs
  have h := op114_pz_omega_terminal_bound s 1 n K hBad
    (by simpa [hc3, gstHandwrittenUChargeS, gstPrefixOneUPotentialTailS] using hempty)
  simpa [hc3, gstHandwrittenUChargeS, gstPrefixOneUPotentialTailS] using h
#print axioms op114_pz_terminal_bound_recovers_prefix_one

/-! ## 2. The residual NULL step is U-neutral: no strict descent comes from the U-potential -/

/-- NO-GO.  For a word `X` with `X % 3 = 0` the terminal U-bound of the seed-one trace on `X` at depth `K`
is *the same inequality* as the terminal U-bound of the seed-zero trace on `X / 3` at depth `K - 1`. -/
theorem op114_pz_null_step_terminal_bound_equivalent (X K : Nat) (hX : X % 3 = 0) (hK : 1 ≤ K) :
    (24 * X + 15 ≤ 5 * 3^K) ↔ (24 * (X / 3) + 5 ≤ 5 * 3^(K-1)) := by
  have hp : 3^K = 3 * 3^(K-1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [hp]
  omega
#print axioms op114_pz_null_step_terminal_bound_equivalent

/-- WORD DESCENT (repository regeneration L10064/L10083 in descent form): a seed-one bad trace on a word
`X ≡ 0 (mod 3)` descends to a seed-zero bad trace on the strictly smaller word `X / 3`, and the U-jump of the
consumed row is exactly zero. -/
theorem op114_pz_seed_one_word_descent (X : Nat) (hX : X % 3 = 0) (hpos : 0 < X)
    (hbad : GSTSeededBadTraceS 1 X) :
    X / 3 < X ∧ GSTSeededBadTraceS 0 (X / 3) ∧ gstHandwrittenUJumpS 1 (X % 3) = 0 := by
  refine ⟨by omega, ?_, by rw [hX]; decide⟩
  have h := gst_seeded_bad_trace_regenerates_tailS 1 X hbad
  rwa [gst_parent_seed_after_regenerationS, hX, show gstStepCarryS 1 0 = 0 from by decide] at h
#print axioms op114_pz_seed_one_word_descent

/-! ## 3. Origin descent: what one precise hypothesis turns the repository's NULL step into termination -/

/-- The all-ones ternary origins `1, 1+3, 1+3+9, …` (LSB-first strings of trits 1). -/
def op114_pz_ones : Nat → Nat
  | 0 => 0
  | (t+1) => 1 + 3 * op114_pz_ones t

theorem op114_pz_ones_mod3 (t : Nat) : op114_pz_ones (t+1) % 3 = 1 := by
  simp only [op114_pz_ones]; omega
#print axioms op114_pz_ones_mod3

theorem op114_pz_ones_div3 (t : Nat) : op114_pz_ones (t+1) / 3 = op114_pz_ones t := by
  simp only [op114_pz_ones]; omega
#print axioms op114_pz_ones_div3

theorem op114_pz_ones_pos (t : Nat) : 0 < op114_pz_ones (t+1) := by
  simp only [op114_pz_ones]; omega
#print axioms op114_pz_ones_pos

/-- DESCENT LAW 4 (descent gives termination under one hypothesis).  The repository's NULL step (L10419) turns
a bad Ω∞ trace at origin `n ≡ 1 (mod 3)` into a seed-zero bad trace on the regenerated word
`(z s + A s) / 3 + A s * H (s+1) (n/3)` with the origin strictly decreased (L10419) — but NOT into an Ω∞ trace
at the deeper origin.  The missing hypothesis is exactly that regeneration (REGEN).  Under it, no all-ones
origin carries a bad Ω∞ trace at any level (L10653 is the length-one case; L10897 kills `1,1` at `2 ≤ s`). -/
theorem op114_pz_ones_origin_impossible_of_regeneration
    (hregen : ∀ s u, 1 ≤ s → 1 ≤ u →
      GSTSeededBadTraceS 0
        ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
          GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s+1) u) →
      GSTOmegaInfiniteBadTrace (s+1) 1 u) :
    ∀ t s, 1 ≤ s → ¬ GSTOmegaInfiniteBadTrace s 1 (op114_pz_ones (t+1)) := by
  intro t
  induction t with
  | zero =>
    intro s hs hbad
    exact gst_residual_null_origin_one_bad_impossible_allS s hs (by simpa [op114_pz_ones] using hbad)
  | succ t ih =>
    intro s hs hbad
    have hn1 : op114_pz_ones (t+1+1) % 3 = 1 := op114_pz_ones_mod3 (t+1)
    have hred := gst_residual_null_branch_reductionS s (op114_pz_ones (t+1+1)) hs
      (op114_pz_ones_pos (t+1)) hn1 hbad
    dsimp only at hred
    rw [op114_pz_ones_div3 (t+1)] at hred
    exact ih (s+1) (by omega)
      (hregen s (op114_pz_ones (t+1)) (by omega) (op114_pz_ones_pos t) hred.2.1)
#print axioms op114_pz_ones_origin_impossible_of_regeneration

/-- Contrapositive form with PA FL2: under the same hypothesis no Cantorian power sits at an all-ones origin. -/
theorem op114_pz_no_cantorian_ones_origin_of_regeneration
    (hregen : ∀ s u, 1 ≤ s → 1 ≤ u →
      GSTSeededBadTraceS 0
        ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
          GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s+1) u) →
      GSTOmegaInfiniteBadTrace (s+1) 1 u) :
    ∀ t s, 1 ≤ s → ¬ CantorianPower (3^s * (1 + 3 * op114_pz_ones (t+1))) := by
  intro t s hs h
  exact op114_pz_ones_origin_impossible_of_regeneration hregen t s hs
    (op114_pa_cantorian_omega_bad s 1 (op114_pz_ones (t+1)) hs h)
#print axioms op114_pz_no_cantorian_ones_origin_of_regeneration
