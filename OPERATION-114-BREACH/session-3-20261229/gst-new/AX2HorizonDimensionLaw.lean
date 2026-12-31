-- Operation 114, seat AX2 (Division B -- horizon-dependent dimension emergence): THE HORIZON DIMENSION LAW.
-- Repository mathematics only: the kernel-checked law modules S4OdometerCutLaw (exponent-trit odometer =
-- Navigation cut law), PDDivisionDDecimationLaw (decimation, survivor classes), QW1InverseChartLaw (the
-- inverse chart b <-> rows), S7OmegaObservedDigitLaw / GSTGraphV2OmegaWaveLaw (the LTE cut row),
-- S3ResidueNavigationLaw (forced digit-two rows by residue class) and PYResidualFaceLaw (forced parent two).
-- Tactics: core Lean only (exact, rw, refine, obtain, by_cases, omega, decide on closed numerals).
-- No sorry / admit / axiom / native_decide / set_option.
import S4OdometerCutLaw
import PDDivisionDDecimationLaw
import QW1InverseChartLaw
import S7OmegaObservedDigitLaw
import S3ResidueNavigationLaw
import PYResidualFaceLaw

-- REPAIR (wave-18/RX): `omega_cut_digit` (GSTGraphV2OmegaWaveLaw.lean L187) is declared inside the namespace
-- `GSTGraphV2OmegaWaveLaw`; the `open` of the importing module S7 does not propagate, so the name is opened here.
open GSTGraphV2OmegaWaveLaw (omega_cut_digit)

/-! ## 0. Horizon, source, physical projection (repository names: `gstNavigationConstant`, `gstDigitS`,
`op114_pd_free` = PD's "free of digit 2 up to row s", `op114_pd_surv` = PD's survivor classes) -/

/-- THE PHYSICAL WORD at horizon `H` of the source `b`: row `j` of the Navigation state
`gstNavigationConstant H b = 4^(3^H * b) / 3^(H+1)` (L5102, L8993) for `j ≤ H`. -/
def ax2Word (H b : Nat) : Nat → Nat := fun j => gstDigitS (gstNavigationConstant H b) j

/-- QUIET BELOW THE HORIZON: no row `≤ H` of the physical word is a digit 2. -/
def ax2Quiet (H b : Nat) : Prop := ∀ j, j ≤ H → ax2Word H b j ≠ 2

/-- The physical word is quiet iff the state is free (PD): same predicate. -/
theorem ax2Quiet_iff_free (H b : Nat) : ax2Quiet H b ↔ op114_pd_free H b :=
  ⟨fun h j hj => h j hj, fun h j hj => h j hj⟩

/-! ## 1. The projection: constant on each source class, injective on sources (QW1) -/

/-- **(1a) CONSTANCY.**  The projection at horizon `H` depends on the exponent class mod `3^(H+1)` only
(PD rows_stable: lifting the exponent by `3^(H+1) * t` leaves every row `< H+1` unchanged). -/
theorem ax2_projection_constant (H b t j : Nat) (hj : j ≤ H) :
    ax2Word H (b + 3 ^ (H + 1) * t) j = ax2Word H b j := by
  unfold ax2Word
  exact op114_pd_rows_stable H b (H + 1) t j (by omega)

/-- **(1b) INJECTIVITY ON CLASSES** (QW1: the rows `0..H` of the state determine the class mod `3^(H+1)`). -/
theorem ax2_projection_injective (H b b' : Nat) (h : ∀ j, j ≤ H → ax2Word H b j = ax2Word H b' j) :
    b % 3 ^ (H + 1) = b' % 3 ^ (H + 1) :=
  op114_qw1_injective H b b' h

/-- **(1b') INJECTIVITY ON SOURCES**: two sources (classes `< 3^(H+1)`) with the same physical word coincide. -/
theorem ax2_sources_injective (H c c' : Nat) (hc : c < 3 ^ (H + 1)) (hc' : c' < 3 ^ (H + 1))
    (h : ∀ j, j ≤ H → ax2Word H c j = ax2Word H c' j) : c = c' := by
  have hm := ax2_projection_injective H c c' h
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at hm
  exact hm

/-- **(1c) THE FIBRE.**  The source family at horizon `H` — PD's survivor classes — is exactly the fibre of
the quiet words: `x` is a source iff it is a class `< 3^(H+1)` whose physical word is quiet below `H`. -/
theorem ax2_fibre (H x : Nat) : x ∈ op114_pd_surv H ↔ x < 3 ^ (H + 1) ∧ ax2Quiet H x :=
  op114_pd_surv_mem H x

/-! ## 2. The gate rows (S7 LTE cut row through S4's bridge; S3 residue classes) -/

/-- **S7 GATE ROW IN THE CHART.**  Row 0 of the state at horizon `H` is the LTE cut row `H+1` of the power
`4^(3^H * b)` (`op114_s4_navigation_digit_is_power_digit`), and S7's `omega_cut_digit` says it is the
trit `b % 3` itself. -/
theorem ax2_gate_row_zero (H b : Nat) : ax2Word H b 0 = b % 3 := by
  unfold ax2Word
  have h := omega_cut_digit H b
  rw [op114_s4_digit3_eq_gstDigitS] at h
  rw [op114_s4_navigation_digit_is_power_digit H b 0]
  exact h

/-- **THE S7 GATE**: the cut row is a forced digit 2 for the classes `≡ 2 (mod 3)`: they are dead at EVERY horizon. -/
theorem ax2_gate_s7 (H b : Nat) (h : b % 3 = 2) : ¬ op114_pd_free H b := by
  intro hf
  have h0 := hf 0 (Nat.zero_le _)
  have hg := ax2_gate_row_zero H b
  unfold ax2Word at hg
  rw [hg, h] at h0
  exact h0 rfl

/-- **S3 FORCED ROWS.**  At every horizon `H ≥ 2` the classes `≡ 3, 25, 8, 13, 18 (mod 27)` carry a digit 2
at row 2 of the physical word (S3 residue navigation law). -/
theorem ax2_forced_row_two (H b : Nat) (hH : 2 ≤ H)
    (hr : b % 27 = 3 ∨ b % 27 = 8 ∨ b % 27 = 13 ∨ b % 27 = 18 ∨ b % 27 = 25) :
    gstDigitS (gstNavigationConstant H b) 2 = 2 := by
  have L := op114_s3_residue_navigation_law H hH
  rcases hr with h | h | h | h | h
  · exact (L.2.1 b h).2.1
  · exact (L.2.2.2.1 b h).2.1
  · exact (L.2.2.2.2.1 b h).2.1
  · exact (L.2.2.2.2.2.1 b h).2.1
  · exact (L.2.2.1 b h).2.1

/-- **S3 GATES**: the classes `≡ 3, 8, 13, 18, 25 (mod 27)` (digit 2 forced at row 2), `≡ 15` (row 1) and
`≡ 20` (row 0) are dead at every horizon `≥ 2`. -/
theorem ax2_gate_s3 (H b : Nat) (hH : 2 ≤ H)
    (hr : b % 27 = 3 ∨ b % 27 = 8 ∨ b % 27 = 13 ∨ b % 27 = 18 ∨ b % 27 = 25 ∨ b % 27 = 15 ∨ b % 27 = 20) :
    ¬ op114_pd_free H b := by
  have L := op114_s3_residue_navigation_law H hH
  rcases hr with h | h | h | h | h | h | h
  · intro hf; have := hf 2 (by omega); rw [ax2_forced_row_two H b hH (Or.inl h)] at this; exact this rfl
  · intro hf; have := hf 2 (by omega); rw [ax2_forced_row_two H b hH (Or.inr (Or.inl h))] at this; exact this rfl
  · intro hf; have := hf 2 (by omega); rw [ax2_forced_row_two H b hH (Or.inr (Or.inr (Or.inl h)))] at this; exact this rfl
  · intro hf; have := hf 2 (by omega); rw [ax2_forced_row_two H b hH (Or.inr (Or.inr (Or.inr (Or.inl h))))] at this; exact this rfl
  · intro hf; have := hf 2 (by omega); rw [ax2_forced_row_two H b hH (Or.inr (Or.inr (Or.inr (Or.inr h))))] at this; exact this rfl
  · intro hf; exact hf 1 (by omega) (L.2.2.2.2.2.2.1 b h).2.1
  · intro hf; exact hf 0 (by omega) (L.2.2.2.2.2.2.2 b h).2.1

/-! ## 3. The dimension law and the emergence jump -/

/-- **THE DIMENSION LAW.**  The number of sources at horizon `H` — exponent classes mod `3^(H+1)` whose physical
word is quiet below `H` — is `2^(H+1)`.  Every level is a gate level (one of three trits is a forced digit 2 at
every cut), so there is no exception: the count is `2^(H+1)` at every horizon without a dropped level. -/
theorem ax2_dimension (H : Nat) : (op114_pd_surv H).length = 2 ^ (H + 1) :=
  op114_pd_surv_length H

/-- **THE EMERGENCE JUMP (lift form).**  Each source `c` at horizon `H` has three lifts `c + 3^(H+1) τ`; exactly
two of them are sources at horizon `H+1`: the forbidden trit is `f = (2 + 2 D) % 3` with `D` the memory row
`H+1` of the state of `c`.  Dimension doubles at every level. -/
theorem ax2_jump_lift (H c : Nat) (hc : op114_pd_free H c) :
    ∃ f, f < 3 ∧ ∀ τ, τ < 3 → (op114_pd_free (H + 1) (c + 3 ^ (H + 1) * τ) ↔ τ ≠ f) := by
  have hbase : ∀ j, j < H + 1 → gstDigitS (gstNavigationConstant (H + 1) c) j ≠ 2 := by
    intro j hj
    rw [op114_pd_rows_stabilise_digit H (H + 1) c j (by omega) (by omega)]
    exact hc j (by omega)
  exact ⟨(2 + 2 * gstDigitS (gstNavigationConstant (H + 1) c) (H + 1)) % 3, Nat.mod_lt _ (by decide),
    fun τ hτ => op114_pd_decimation (H + 1) c τ hτ hbase⟩

/-- **A LOUD ANCHOR DIES**: a class with a digit 2 at a row `≤ H` has NO source lift at horizon `H+1`
(the family `c + 3^(H+1) τ` has dimension 0 from its gate row on). -/
theorem ax2_loud_anchor_dies (H c : Nat) (h : ∃ j, j ≤ H ∧ gstDigitS (gstNavigationConstant H c) j = 2)
    (τ : Nat) (hτ : τ < 3) : ¬ op114_pd_free (H + 1) (c + 3 ^ (H + 1) * τ) := by
  obtain ⟨j, hj, hj2⟩ := h
  apply op114_pd_lifts_die (H + 1) c τ
  refine ⟨j, by omega, ?_⟩
  rw [op114_pd_rows_stabilise_digit H (H + 1) c j (by omega) (by omega)]
  exact hj2

/-- **THE EMERGENCE JUMP (count form).**  Passing a horizon, the classes triple (`3^(H+1) → 3^(H+2)`) while the
sources double: among the `3 · |F(H)|` lifts of the sources exactly `2/3` survive, at EVERY horizon. -/
theorem ax2_emergence (H : Nat) : (op114_pd_surv (H + 1)).length = 2 * (op114_pd_surv H).length := by
  rw [op114_pd_surv_length, op114_pd_surv_length, Nat.pow_succ, Nat.mul_comm]

/-! ## 4. Infinite sources: trit words recognised at every level -/

/-- **INFINITE SOURCE**: a trit word recognised by PD's lift rule (QW1 `op114_qw1_recognised`) at every level. -/
def ax2InfiniteSource (w : Nat → Nat) : Prop := ∀ k, op114_qw1_recognised w k

/-- **PHYSICAL PROJECTION OF AN INFINITE WORD** at horizon `H`: the rows `0..H` of the state of its class
`op114_qw1_word_val w (H+1) < 3^(H+1)` are quiet. -/
def ax2Projection (w : Nat → Nat) (H : Nat) : Prop :=
  ∀ j, j ≤ H → gstDigitS (gstNavigationConstant H (op114_qw1_word_val w (H + 1))) j ≠ 2

/-- **THE INFINITE-SOURCE EQUIVALENCE.**  For a trit word `w`: `w` is recognised at every level  iff  its
physical projection is quiet at every horizon  iff  its class is a PD survivor class at every level. -/
theorem ax2_infinite_source_iff (w : Nat → Nat) (hw3 : ∀ j, w j < 3) :
    ax2InfiniteSource w ↔ ∀ H, ax2Projection w H := by
  constructor
  · intro hw H j hj
    exact (op114_qw1_recognised_val w H (hw (H + 1))).1 j hj
  · intro hw k
    match k with
    | 0 => trivial
    | H + 1 =>
      have hr := (op114_qw1_free_iff_recognised H _).mp (fun j hj => hw H j hj)
      have htrits : ∀ j, j < H + 1 → op114_qw1_trits (op114_qw1_word_val w (H + 1)) j = w j := by
        intro j hj
        show (op114_qw1_word_val w (H + 1) / 3 ^ j) % 3 = w j
        rw [op114_qw1_val_trits w (H + 1) j hj, Nat.mod_eq_of_lt (hw3 j)]
      exact (op114_qw1_recognised_agree _ w (H + 1) htrits).mp hr

/-- **EQUIVALENCE WITH PD'S SURVIVOR CLASSES** (QW1 bijection): the infinite source is, at every horizon, exactly
one survivor class whose trit word is the word. -/
theorem ax2_infinite_source_iff_classes (w : Nat → Nat) :
    ax2InfiniteSource w ↔
      ∀ H, ∃ c, op114_qw1_survivor_of H c w ∧ ∀ c', op114_qw1_survivor_of H c' w → c' = c := by
  constructor
  · intro hw H
    exact (op114_qw1_survivor_bijection H w).mp (hw (H + 1))
  · intro hw k
    cases k with
    | zero => trivial
    | succ H => exact (op114_qw1_survivor_bijection H w).mpr (hw H)

/-- The least trit whose lift of `a` at level `s` survives (`2` if none does — then no lift survives). -/
def ax2Trit (s a : Nat) : Nat :=
  if op114_pd_freeB s (a + 3 ^ s * 0) then 0 else if op114_pd_freeB s (a + 3 ^ s * 1) then 1 else 2

theorem ax2Trit_lt (s a : Nat) : ax2Trit s a < 3 := by
  unfold ax2Trit
  by_cases h0 : op114_pd_freeB s (a + 3 ^ s * 0) = true
  · rw [if_pos h0]; decide
  · rw [if_neg h0]
    by_cases h1 : op114_pd_freeB s (a + 3 ^ s * 1) = true
    · rw [if_pos h1]; decide
    · rw [if_neg h1]; decide

/-- **THE QUIET BRANCH** from the root class 1: at each level take the least surviving trit. -/
def ax2Branch : Nat → Nat
  | 0 => 1
  | s + 1 => ax2Branch s + 3 ^ (s + 1) * ax2Trit (s + 1) (ax2Branch s)

/-- Every class of the branch is a source at its level. -/
theorem ax2Branch_free : ∀ s, op114_pd_free s (ax2Branch s) := by
  intro s
  induction s with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this
    show gstDigitS (gstNavigationConstant 0 1) 0 ≠ 2
    unfold gstDigitS gstNavigationConstant
    decide
  | succ s ih =>
    show op114_pd_free (s + 1) (ax2Branch s + 3 ^ (s + 1) * ax2Trit (s + 1) (ax2Branch s))
    have hbase : ∀ j, j < s + 1 → gstDigitS (gstNavigationConstant (s + 1) (ax2Branch s)) j ≠ 2 := by
      intro j hj
      rw [op114_pd_rows_stabilise_digit s (s + 1) (ax2Branch s) j (by omega) (by omega)]
      exact ih j (by omega)
    obtain ⟨τ₁, τ₂, h₁, h₂, hf₁, hf₂, hall⟩ := op114_pd_exactly_two_lifts (s + 1) (ax2Branch s) hbase
    unfold ax2Trit
    by_cases h0 : op114_pd_freeB (s + 1) (ax2Branch s + 3 ^ (s + 1) * 0) = true
    · rw [if_pos h0]
      exact (op114_pd_freeB_iff _ _).mp h0
    · rw [if_neg h0]
      by_cases h1 : op114_pd_freeB (s + 1) (ax2Branch s + 3 ^ (s + 1) * 1) = true
      · rw [if_pos h1]
        exact (op114_pd_freeB_iff _ _).mp h1
      · rw [if_neg h1]
        exfalso
        have e1 : τ₁ ≠ 0 := by
          intro e; subst e
          exact h0 ((op114_pd_freeB_iff _ _).mpr hf₁)
        have e1' : τ₁ ≠ 1 := by
          intro e; subst e
          exact h1 ((op114_pd_freeB_iff _ _).mpr hf₁)
        have e2 : τ₂ ≠ 0 := by
          intro e; subst e
          exact h0 ((op114_pd_freeB_iff _ _).mpr hf₂)
        have e2' : τ₂ ≠ 1 := by
          intro e; subst e
          exact h1 ((op114_pd_freeB_iff _ _).mpr hf₂)
        omega

/-- The trit word of the branch: trit 0 is 1, trit `k+1` is the trit chosen at cut `k+1`. -/
def ax2WordInf : Nat → Nat
  | 0 => 1
  | k + 1 => ax2Trit (k + 1) (ax2Branch k)

theorem ax2WordInf_lt : ∀ k, ax2WordInf k < 3
  | 0 => by decide
  | k + 1 => ax2Trit_lt _ _

theorem ax2WordInf_zero : ax2WordInf 0 = 1 := rfl

theorem ax2Branch_eq : ∀ s, ax2Branch s = op114_qw1_word_val ax2WordInf (s + 1) := by
  intro s
  induction s with
  | zero => decide
  | succ s ih =>
    show ax2Branch s + 3 ^ (s + 1) * ax2Trit (s + 1) (ax2Branch s) = op114_qw1_word_val ax2WordInf (s + 1 + 1)
    rw [op114_qw1_word_val, ax2WordInf, Nat.mod_eq_of_lt (ax2Trit_lt _ _), ih]

/-- **EXISTENCE OF A NON-ZERO INFINITE SOURCE**: the branch word is recognised at every level. -/
theorem ax2_infinite_source_exists : ax2InfiniteSource ax2WordInf := by
  intro k
  match k with
  | 0 => trivial
  | H + 1 =>
    have hfree := ax2Branch_free H
    rw [ax2Branch_eq H] at hfree
    have hr := (op114_qw1_free_iff_recognised H _).mp hfree
    have htrits : ∀ j, j < H + 1 → op114_qw1_trits (op114_qw1_word_val ax2WordInf (H + 1)) j = ax2WordInf j := by
      intro j hj
      show (op114_qw1_word_val ax2WordInf (H + 1) / 3 ^ j) % 3 = ax2WordInf j
      rw [op114_qw1_val_trits ax2WordInf (H + 1) j hj, Nat.mod_eq_of_lt (ax2WordInf_lt j)]
    exact (op114_qw1_recognised_agree _ ax2WordInf (H + 1) htrits).mp hr

/-! ## 5. Integer sources: what they must dodge -/

/-- **THE DIAGONAL LAW.**  `b` is a source at every level iff its limit word — row `i` of the level-`i` state of
`b` — is free of digit 2 (PD rows_stabilise). -/
theorem ax2_diagonal (b : Nat) :
    (∀ s, op114_pd_free s b) ↔ (∀ i, gstDigitS (gstNavigationConstant i b) i ≠ 2) := by
  constructor
  · intro h i; exact h i i (Nat.le_refl _)
  · intro h s j hj
    rw [op114_pd_rows_stabilise_digit j s b j (by omega) (Nat.le_refl _)]
    exact h j

/-- **INTEGER SOURCE = RECOGNISED EVENTUALLY-ZERO WORD** (QW1): the integer `b` is a source at every level iff
its trit word is an infinite source. -/
theorem ax2_integer_source_iff (b : Nat) :
    (∀ s, op114_pd_free s b) ↔ ax2InfiniteSource (op114_qw1_trits b) := by
  constructor
  · intro h k
    cases k with
    | zero => trivial
    | succ s => exact (op114_qw1_free_iff_recognised s b).mp (h s)
  · intro h s
    exact (op114_qw1_free_iff_recognised s b).mpr (h (s + 1))

/-- **THE FROZEN GATE.**  At a cut `k` whose memory row is 2 the trit `0` is the forbidden trit: an (eventually
zero) integer word has no surviving lift there — beyond its support an integer source has no choice left. -/
theorem ax2_zero_trit_forbidden (k a : Nat) (hD : gstDigitS (gstNavigationConstant k a) k = 2)
    (hbase : ∀ j, j < k → gstDigitS (gstNavigationConstant k a) j ≠ 2) :
    ¬ op114_pd_free k (a + 3 ^ k * 0) := by
  rw [Nat.mul_zero, Nat.add_zero]
  intro hf
  have h := (op114_pd_decimation k a 0 (by decide) hbase).mp hf
  rw [hD] at h
  exact h (by omega)

/-- **THE GATES AN INTEGER SOURCE MUST DODGE**: S7's cut row (class `≡ 2 mod 3`), S3's residue classes at
`mod 27`, and the forced parent-two row of PY when it lies inside the horizon. -/
theorem ax2_integer_dodges (b : Nat) (h : ∀ s, op114_pd_free s b) :
    b % 3 ≠ 2 ∧ ∀ r, r = 3 ∨ r = 8 ∨ r = 13 ∨ r = 18 ∨ r = 25 ∨ r = 15 ∨ r = 20 → b % 27 ≠ r := by
  refine ⟨fun e => ax2_gate_s7 0 b e (h 0), ?_⟩
  intro r hr
  have hg := ax2_gate_s3 2 b (by decide)
  rcases hr with e | e | e | e | e | e | e
  · exact fun hb => hg (Or.inl (hb.trans e)) (h 2)
  · exact fun hb => hg (Or.inr (Or.inl (hb.trans e))) (h 2)
  · exact fun hb => hg (Or.inr (Or.inr (Or.inl (hb.trans e)))) (h 2)
  · exact fun hb => hg (Or.inr (Or.inr (Or.inr (Or.inl (hb.trans e))))) (h 2)
  · exact fun hb => hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hb.trans e)))))) (h 2)
  · exact fun hb => hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hb.trans e))))))) (h 2)
  · exact fun hb => hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hb.trans e))))))) (h 2)

/-- A digit 2 at a row `i ≤ s` of the level-`s` state of `b` kills `b` as an infinite source (diagonal law). -/
theorem ax2_row_two_kills (b s i : Nat) (hi : i ≤ s) (h : gstDigitS (gstNavigationConstant s b) i = 2) :
    ¬ (∀ t, op114_pd_free t b) := by
  intro hb
  have hk := (ax2_diagonal b).mp hb i
  rw [op114_pd_rows_stabilise_digit i s b i hi (Nat.le_refl _)] at h
  exact hk h

/-- **PY'S FORCED PARENT TWO**: under residual Ω termination the residual parent word `Nav(s, 1 + 3^k m)` carries
a digit 2; hence if `1 + 3^k m` were an integer source that forced row would have to lie beyond the horizon `s`. -/
theorem ax2_parent_two_beyond_horizon (h : GSTResidualOmegaTermination) (s k m : Nat)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hnc : ¬ GSTOriginClosed s k (m % 3))
    (hw : GSTNavigationWitness (gstNavigationConstant (s + k) m))
    (hb : ∀ t, op114_pd_free t (1 + 3 ^ k * m)) :
    ∃ i, gstDigitS (gstNavigationConstant s (1 + 3 ^ k * m)) i = 2 ∧ s < i := by
  obtain ⟨i, hi⟩ := op114_py_termination_forces_parent_two h s k m hs hk hm hm3 hnc hw
  refine ⟨i, hi, ?_⟩
  refine Classical.byContradiction (fun hle => ?_)
  exact ax2_row_two_kills (1 + 3 ^ k * m) s i (by omega) hi hb

#print axioms ax2Quiet_iff_free
#print axioms ax2_projection_constant
#print axioms ax2_projection_injective
#print axioms ax2_sources_injective
#print axioms ax2_fibre
#print axioms ax2_gate_row_zero
#print axioms ax2_gate_s7
#print axioms ax2_forced_row_two
#print axioms ax2_gate_s3
#print axioms ax2_dimension
#print axioms ax2_jump_lift
#print axioms ax2_loud_anchor_dies
#print axioms ax2_emergence
#print axioms ax2_infinite_source_iff
#print axioms ax2_infinite_source_iff_classes
#print axioms ax2Trit_lt
#print axioms ax2Branch_free
#print axioms ax2WordInf_lt
#print axioms ax2Branch_eq
#print axioms ax2_infinite_source_exists
#print axioms ax2_diagonal
#print axioms ax2_integer_source_iff
#print axioms ax2_zero_trit_forbidden
#print axioms ax2_integer_dodges
#print axioms ax2_row_two_kills
#print axioms ax2_parent_two_beyond_horizon
