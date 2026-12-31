-- Operation 114, seat QW4 (alien attack: the regeneration step and the three boundary worlds, GST-only):
-- REGENERATION LAWS.  Repository mathematics only: ErdosTernary2.lean (Ω∞ orbit L6870, bad set L7013/L7035,
-- seeded affine bridge L7276, seeded regeneration L10064/L10083, semigroup/digit shift L9028/L9042, hard prefix-one
-- tail L10113, unit prefix L10363, residual NULL step L10419/L10653, boundary L5964–L5980, quarantined block
-- L7347–L7459).  Every theorem composes repository theorems; ingredient line numbers in operation-114/reports/QW4.md.
-- Tactics: exact, intro, refine, obtain, rcases, rw, omega, decide on closed numerals.
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2

/-! ## §0 Definitional bridges (seed-zero trace, Navigation witness, complete bad trace) -/

/-- The repository's complete bad trace (L8484) is the seed-zero seeded trace. -/
theorem op114_qw4_complete_bad_iff_seeded_zero (R : Nat) :
    (∀ j, GSTBadPair (gstCarry R j) (gstDigit R j)) ↔ GSTSeededBadTraceS 0 R := by
  have hc : ∀ j, gstAffineMulCarryS 4 0 R j = gstCarry R j := by
    intro j; unfold gstAffineMulCarryS gstCarry; rw [Nat.zero_add]
  constructor
  · intro h j; rw [hc]; exact h j
  · intro h j; rw [← hc]; exact h j

/-- A Navigation witness for `R` is exactly the failure of the seed-zero trace on `R` (L5127). -/
theorem op114_qw4_witness_iff_not_seeded_zero (R : Nat) :
    GSTNavigationWitness R ↔ ¬ GSTSeededBadTraceS 0 R := by
  rw [gstNavigationWitness_iff_not_badTrace]
  constructor
  · intro h hq; exact h ((op114_qw4_complete_bad_iff_seeded_zero R).2 hq)
  · intro h hq; exact h ((op114_qw4_complete_bad_iff_seeded_zero R).1 hq)

/-- A child Happy-Gate row is a Navigation witness of the child word. -/
theorem op114_qw4_witness_of_child_zero (s k m j : Nat) (hjc : GSTOmegaChildZeroSet s k m j) :
    GSTNavigationWitness (gstNavigationConstant (s + k) m) := by
  refine ⟨j, hjc.1, ?_⟩
  rcases hjc.2 with h | h
  · have h0 : gstCarry (gstNavigationConstant (s + k) m) j = 0 := h
    exact Or.inr (show gstSpaceAt (gstNavigationConstant (s + k) m) j = GSTSpace.null by
      unfold gstSpaceAt; rw [h0]; rfl)
  · have h3 : gstCarry (gstNavigationConstant (s + k) m) j = 3 := h
    exact Or.inl (show gstSpaceAt (gstNavigationConstant (s + k) m) j = GSTSpace.gstPlus by
      unfold gstSpaceAt; rw [if_neg (by omega), h3]; rfl)

/-- Row one of a seed-one trace on a multiple of three is a seed-zero trace on the quotient. -/
theorem op114_qw4_carry_one_of_three (W : Nat) : gstAffineMulCarryS 4 1 (3 * W) 1 = 0 := by
  unfold gstAffineMulCarryS
  omega

/-- Row one of a seed-zero trace on `1 + 3H` is a seed-one trace on `H`. -/
theorem op114_qw4_carry_zero_of_one_add_three (H : Nat) : gstAffineMulCarryS 4 0 (1 + 3 * H) 1 = 1 := by
  unfold gstAffineMulCarryS
  rw [Nat.pow_one, Nat.add_mul_mod_self_left, Nat.zero_add]

theorem op114_qw4_div_one_add_three (H : Nat) : (1 + 3 * H) / 3 = H := by
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]; omega

/-- WORD SCALING.  The seed-one bad trace on `3W` is exactly the seed-zero bad trace on `W`
(the repository's regeneration edge L10064, in both directions). -/
theorem op114_qw4_seeded_one_three_iff_seeded_zero (W : Nat) :
    GSTSeededBadTraceS 1 (3 * W) ↔ GSTSeededBadTraceS 0 W := by
  constructor
  · intro h
    have h' := gst_seeded_bad_trace_regenerates_tailS 1 (3 * W) h
    rw [op114_qw4_carry_one_of_three, Nat.mul_div_cancel_left W (by decide : 0 < 3)] at h'
    exact h'
  · intro h j
    cases j with
    | zero =>
      have h0 : gstAffineMulCarryS 4 1 (3 * W) 0 = 1 := by
        unfold gstAffineMulCarryS; omega
      have hd : gstDigitS (3 * W) 0 = 0 := by
        unfold gstDigitS; omega
      unfold GSTBadPairS at h0 hd ⊢
      rw [h0, hd]; intro hc; exact absurd hc.1 (by decide)
    | succ j =>
      rw [Nat.add_comm j 1, gst_seeded_affine_carry_semigroupS 1 (3 * W) 1 j, op114_qw4_carry_one_of_three,
        Nat.pow_one, Nat.mul_div_cancel_left W (by decide : 0 < 3),
        gst_seeded_affine_digit_shiftS (3 * W) 1 j, Nat.pow_one,
        Nat.mul_div_cancel_left W (by decide : 0 < 3)]
      exact h j

/-- PREFIX SHIFT.  The seed-one bad trace on `H` is exactly the seed-zero bad trace on `1 + 3H`. -/
theorem op114_qw4_seeded_one_iff_seeded_zero_one_add_three (H : Nat) :
    GSTSeededBadTraceS 1 H ↔ GSTSeededBadTraceS 0 (1 + 3 * H) := by
  constructor
  · intro h j
    cases j with
    | zero =>
      have h0 : gstAffineMulCarryS 4 0 (1 + 3 * H) 0 = 0 := by
        unfold gstAffineMulCarryS; omega
      have hd : gstDigitS (1 + 3 * H) 0 = 1 := by
        unfold gstDigitS; omega
      unfold GSTBadPairS at h0 hd ⊢
      rw [h0, hd]; intro hc; exact absurd hc.1 (by decide)
    | succ j =>
      rw [Nat.add_comm j 1, gst_seeded_affine_carry_semigroupS 0 (1 + 3 * H) 1 j,
        op114_qw4_carry_zero_of_one_add_three, Nat.pow_one, op114_qw4_div_one_add_three,
        gst_seeded_affine_digit_shiftS (1 + 3 * H) 1 j, Nat.pow_one, op114_qw4_div_one_add_three]
      exact h j
  · intro h
    have h' := gst_seeded_bad_trace_regenerates_tailS 0 (1 + 3 * H) h
    rw [op114_qw4_carry_zero_of_one_add_three, op114_qw4_div_one_add_three] at h'
    exact h'

/-! ## §1 The consumed word: the premise of REGEN is a bad Ω∞ orbit one trit deeper in the origin -/

/-- The Ω∞ bad trace at level `k = 1` is the seed-one bad trace on the prefix-one tail (L7276, seed `4 * 1 / 3`). -/
theorem op114_qw4_omega_prefix_one_iff_seeded_one (s n : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace s 1 n ↔ GSTSeededBadTraceS 1 (gstPrefixOneUPotentialTailS s n) := by
  rw [gst_omega_infiniteBadTrace_iff_seededAffine s 1 n, Nat.pow_one, c_mod3 s hs]
  exact Iff.rfl

/-- The Navigation constant of a trit-one origin is `1 + 3 * H` (L10113 for the canonical map). -/
theorem op114_qw4_nav_trit_one (s u : Nat) :
    gstNavigationConstant (s + 1) (3 * u + 1) = 1 + 3 * gstPrefixOneUPotentialTailS (s + 1) u := by
  have h := gst_hard_tail_parent_navigationS gstNavigationConstant gst_navigation_constant_origin_energyS
    gstCanonicalPrefixOffsetS gst_navigation_constant_unit_prefixS (s + 1) u (by omega)
  rw [show 3 * u + 1 = 1 + 3 * u from by omega]
  exact h

/-- THE CONSUMED WORD.  `H s (3u+1) = 3 * W s u`: the trit-one prefix-one tail is exactly three times the
regeneration word `W s u = (z s + A s)/3 + A s * H (s+1) u`. -/
theorem op114_qw4_hard_tail_trit_one_eq_three_regen (s u : Nat) (hs : 1 ≤ s) :
    gstPrefixOneUPotentialTailS s (3 * u + 1) =
      3 * ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
        GSTCanonicalBlockS s * gstPrefixOneUPotentialTailS (s + 1) u) := by
  have hstep : gstPrefixOneUPotentialTailS s (3 * u + 1) =
      gstCanonicalPrefixOffsetS s +
        GSTCanonicalBlockS s * (1 + 3 * gstPrefixOneUPotentialTailS (s + 1) u) := by
    rw [show gstPrefixOneUPotentialTailS s (3 * u + 1) =
      gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s * gstNavigationConstant (s + 1) (3 * u + 1) from rfl]
    rw [op114_qw4_nav_trit_one s u]
  have hmul : GSTCanonicalBlockS s * (1 + 3 * gstPrefixOneUPotentialTailS (s + 1) u)
      = GSTCanonicalBlockS s + 3 * (GSTCanonicalBlockS s * gstPrefixOneUPotentialTailS (s + 1) u) := by
    unfold GSTCanonicalBlockS
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  rw [hstep, hmul]
  have hd := Nat.div_add_mod (gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) 3
  have hmod : (gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) % 3 = 0 := by
    have h1 := gst_canonical_prefix_offset_mod3S s hs
    have h2 := gst_canonical_block_unit_mod3S gstNavigationConstant gst_navigation_constant_origin_energyS s hs
    unfold GSTCanonicalBlockS
    omega
  rw [hmod, Nat.add_zero] at hd
  omega

/-- REGEN'S PREMISE IS A BAD ORBIT.  `SeedBad 0 (W s u)` holds iff the Ω∞ orbit at `(s, 1, 3u+1)` is bad:
the NULL step (L10419) is one direction, the word scaling the other. -/
theorem op114_qw4_omega_trit_one_iff_regen_premise (s u : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace s 1 (3 * u + 1) ↔
      GSTSeededBadTraceS 0 ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
        GSTCanonicalBlockS s * gstPrefixOneUPotentialTailS (s + 1) u) := by
  rw [op114_qw4_omega_prefix_one_iff_seeded_one s (3 * u + 1) hs, op114_qw4_hard_tail_trit_one_eq_three_regen s u hs]
  exact op114_qw4_seeded_one_three_iff_seeded_zero _

/-- REGEN'S CONCLUSION IS THE CHILD WITNESS.  The Ω∞ orbit at `(s+1, 1, u)` is bad iff the Navigation constant
`Nav (s+1) (3u+1)` — the CHILD of the orbit at `(s, 1, 3u+1)` — has no Navigation witness. -/
theorem op114_qw4_omega_next_iff_no_child_witness (s u : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace (s + 1) 1 u ↔ ¬ GSTNavigationWitness (gstNavigationConstant (s + 1) (3 * u + 1)) := by
  rw [op114_qw4_omega_prefix_one_iff_seeded_one (s + 1) u (by omega), op114_qw4_seeded_one_iff_seeded_zero_one_add_three,
    op114_qw4_nav_trit_one]
  constructor
  · intro h hw; exact (op114_qw4_witness_iff_not_seeded_zero _).1 hw h
  · intro h; exact Classical.byContradiction (fun hn => h ((op114_qw4_witness_iff_not_seeded_zero _).2 hn))

/-- The k = 1 origins are never closed (`GSTLargePrefixClosed s 1` is false and every other clause needs `k ≥ 2`). -/
theorem op114_qw4_origin_not_closed_k_one (s n : Nat) : ¬ GSTOriginClosed s 1 (n % 3) := by
  intro hc
  unfold GSTOriginClosed GSTLargePrefixClosed at hc
  omega

/-- MAIN THEOREM (REGEN IS TERMINATION).  The regeneration proposition is *exactly* the trit-one branch of the
level-one residual Ω termination law: for all `s ≥ 1`, `u ≥ 1`,
`SeedBad 0 (W s u) → ΩBad (s+1) 1 u` iff `witness (Nav (s+1) (3u+1)) → ¬ ΩBad (s, 1, 3u+1)`.
Its negation is a counterexample to termination; it is not a regeneration law. -/
theorem op114_qw4_regen_iff_trit_one_branch :
    (∀ s u, 1 ≤ s → 1 ≤ u →
      GSTSeededBadTraceS 0 ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
        GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s + 1) u) →
      GSTOmegaInfiniteBadTrace (s + 1) 1 u) ↔
    (∀ s u, 1 ≤ s → 1 ≤ u →
      GSTNavigationWitness (gstNavigationConstant (s + 1) (3 * u + 1)) →
      ¬ GSTOmegaInfiniteBadTrace s 1 (3 * u + 1)) := by
  constructor
  · intro hregen s u hs hu hw hbad
    have hprem : GSTSeededBadTraceS 0 ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
        GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s + 1) u) :=
      (op114_qw4_omega_trit_one_iff_regen_premise s u hs).1 hbad
    exact (op114_qw4_omega_next_iff_no_child_witness s u hs).1 (hregen s u hs hu hprem) hw
  · intro hbranch s u hs hu hprem
    have hbad : GSTOmegaInfiniteBadTrace s 1 (3 * u + 1) :=
      (op114_qw4_omega_trit_one_iff_regen_premise s u hs).2 hprem
    exact (op114_qw4_omega_next_iff_no_child_witness s u hs).2 (fun hw => hbranch s u hs hu hw hbad)

/-- Residual Ω termination implies REGEN (its `k = 1`, trit-one instances, which are never closed). -/
theorem op114_qw4_regen_of_termination (hterm : GSTResidualOmegaTermination) :
    ∀ s u, 1 ≤ s → 1 ≤ u →
      GSTSeededBadTraceS 0 ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
        GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s + 1) u) →
      GSTOmegaInfiniteBadTrace (s + 1) 1 u :=
  op114_qw4_regen_iff_trit_one_branch.mpr (fun s u _ _ hw hbad =>
    hterm s 1 (3 * u + 1) (by omega) (by omega) (by omega) (by
      rw [show 3 * u + 1 = 1 + 3 * u from by omega, Nat.add_mul_mod_self_left]; decide)
      (op114_qw4_origin_not_closed_k_one s (3 * u + 1)) hw hbad)

/-! ## §2 The three boundary worlds: exact residual statements -/

/-- WORLD s1: residual Ω termination on `s = 1` (all `k`, `r = 1`, or `r = 2` with `k ∈ {1, 3}`). -/
def op114_qw4_world_s1 : Prop :=
  ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary 1 k (m % 3) →
    GSTNavigationWitness (gstNavigationConstant (1 + k) m) → ¬ GSTOmegaInfiniteBadTrace 1 k m

/-- WORLD s3: residual Ω termination on `s = 3`, `k ≤ 7`, minus the three closed cuts. -/
def op114_qw4_world_s3 : Prop :=
  ∀ k m : Nat, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary 3 k (m % 3) →
    GSTNavigationWitness (gstNavigationConstant (3 + k) m) → ¬ GSTOmegaInfiniteBadTrace 3 k m

/-- WORLD stable: residual Ω termination on `2 ≤ s`, `s ≠ 3`, `k ≤ 4`, minus the closed cut. -/
def op114_qw4_world_stable : Prop :=
  ∀ s k m : Nat, 2 ≤ s → s ≠ 3 → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary s k (m % 3) →
    GSTNavigationWitness (gstNavigationConstant (s + k) m) → ¬ GSTOmegaInfiniteBadTrace s k m

/-- The boundary shape implies non-closure (converse of L5980). -/
theorem op114_qw4_not_closed_of_boundary (s k r : Nat) (hb : GSTResidualBoundary s k r) :
    ¬ GSTOriginClosed s k r := by
  rcases hb with ⟨hs1, hr⟩ | ⟨hs3, hk7, hn2, hn4, hn6⟩ | ⟨hs2, hs3, hk4, hn2⟩
  · subst hs1; intro hc; unfold GSTOriginClosed GSTLargePrefixClosed at hc; omega
  · subst hs3; intro hc; unfold GSTOriginClosed GSTLargePrefixClosed at hc; omega
  · intro hc; unfold GSTOriginClosed GSTLargePrefixClosed at hc; omega

/-- Residual Ω termination is exactly the conjunction of its three boundary worlds. -/
theorem op114_qw4_termination_iff_three_worlds :
    GSTResidualOmegaTermination ↔ (op114_qw4_world_s1 ∧ op114_qw4_world_s3 ∧ op114_qw4_world_stable) := by
  constructor
  · intro h
    refine ⟨fun k m hk hm hm3 hb hw => h 1 k m (by omega) hk hm hm3 ?_ hw, ?_,
      fun s k m hs2 hs3 hk hm hm3 hb hw => h s k m (by omega) hk hm hm3 ?_ hw⟩
    · exact op114_qw4_not_closed_of_boundary 1 k _ hb
    · intro k m hk hm hm3 hb hw
      exact h 3 k m (by omega) hk hm hm3 (op114_qw4_not_closed_of_boundary 3 k _ hb) hw
    · exact op114_qw4_not_closed_of_boundary s k _ hb
  · rintro ⟨h1, h3, hst⟩ s k m hs hk hm hm3 hnc hw hbad
    have hr : m % 3 = 1 ∨ m % 3 = 2 := by
      have hlt : m % 3 < 3 := Nat.mod_lt _ (by decide); omega
    rcases gst_origin_not_closed_boundary s k (m % 3) hs hk hr hnc with ⟨rfl, hcase⟩ | ⟨rfl, hcase⟩ | hstable
    · exact h1 k m hk hm hm3 (Or.inl ⟨rfl, hcase⟩) hw hbad
    · exact h3 k m hk hm hm3 (Or.inr (Or.inl ⟨rfl, hcase⟩)) hw hbad
    · exact hst s k m hstable.1 hstable.2.1 hk hm hm3 (Or.inr (Or.inr hstable)) hw hbad

/-! ## §3 Residue facts for the seed and the offset (the `s = 1` world in closed form) -/

theorem op114_qw4_c_one : c 1 = 7 := by decide

theorem op114_qw4_seed_k_one (s : Nat) (hs : 1 ≤ s) : (4 * (c s % 3^1)) / 3^1 = 1 := by
  rw [Nat.pow_one]
  exact (congrArg (fun x => 4 * x / 3) (c_mod3 s hs)).trans (show (4:Nat) * 1 / 3 = 1 from by decide)

theorem op114_qw4_seed_k_two (s : Nat) (hs : 1 ≤ s) : (4 * (c s % 3^2)) / 3^2 = 3 := by
  rw [show (3^2 : Nat) = 9 from by decide]
  exact (congrArg (fun x => 4 * x / 9) (c_mod9 s hs)).trans (show (4:Nat) * 7 / 9 = 3 from by decide)

/-- For `s = 1` and `k ≥ 4` the offset vanishes and the incoming seed is zero. -/
theorem op114_qw4_s1_offset_seed_k_ge_four (k : Nat) (hk : 4 ≤ k) :
    c 1 / 3^k = 0 ∧ (4 * (c 1 % 3^k)) / 3^k = 0 := by
  have h81 : (81 : Nat) ≤ 3^k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h : (81 : Nat) ≤ 81 * 3^j :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one 81).symm) (Nat.mul_le_mul_left 81 (Nat.one_le_pow j 3 (by decide)))
    have hp : 3^(4 + j) = (81 : Nat) * 3^j :=
      (Nat.pow_add 3 4 j).trans (congrArg (fun x => x * 3^j) (show (3^4 : Nat) = 81 from by decide))
    rw [hp]
    exact h
  have h7 : (7 : Nat) < 3^k := by omega
  have h28 : 4 * (7 : Nat) < 3^k := by omega
  rw [op114_qw4_c_one, Nat.mod_eq_of_lt h7]
  exact ⟨Nat.div_eq_of_lt h7, Nat.div_eq_of_lt h28⟩

/-- `s = 1`, `k ≥ 4` (world s1, residue one): the Ω∞ orbit is the seed-zero trace on `64 * Nav (1+k) m`. -/
theorem op114_qw4_s1_k_ge_four_orbit (k m : Nat) (hk : 4 ≤ k) :
    GSTOmegaInfiniteBadTrace 1 k m ↔ GSTSeededBadTraceS 0 (64 * gstNavigationConstant (1 + k) m) := by
  obtain ⟨h1, h2⟩ := op114_qw4_s1_offset_seed_k_ge_four k hk
  have e1 : GSTSeededBadTraceS 0 (c 1 / 3^k + (4 : Nat)^(3^1) * gstNavigationConstant (1 + k) m) ↔
      GSTSeededBadTraceS 0 ((0 : Nat) + (4 : Nat)^(3^1) * gstNavigationConstant (1 + k) m) := by rw [h1]
  have e0 : GSTSeededBadTraceS ((4 * (c 1 % 3^k)) / 3^k)
      (c 1 / 3^k + (4 : Nat)^(3^1) * gstNavigationConstant (1 + k) m) ↔
      GSTSeededBadTraceS 0 (c 1 / 3^k + (4 : Nat)^(3^1) * gstNavigationConstant (1 + k) m) := by rw [h2]
  have hp64 : (4 : Nat)^(3^1) = 64 := by decide
  have e2 : GSTSeededBadTraceS 0 ((0 : Nat) + (4 : Nat)^(3^1) * gstNavigationConstant (1 + k) m) ↔
      GSTSeededBadTraceS 0 (64 * gstNavigationConstant (1 + k) m) :=
by
    have heq : (0 : Nat) + (4 : Nat)^(3^1) * gstNavigationConstant (1 + k) m =
        64 * gstNavigationConstant (1 + k) m := by rw [Nat.zero_add, hp64]
    rw [heq]
  exact ((gst_omega_infiniteBadTrace_iff_seededAffine 1 k m).trans Iff.rfl).trans (e0.trans (e1.trans e2))

/-- `s = 1`, `k = 1` (both residues): seed one, offset two (closed numerals: `c 1 = 7`). -/
theorem op114_qw4_s1_k_one_orbit (m : Nat) :
    GSTOmegaInfiniteBadTrace 1 1 m ↔ GSTSeededBadTraceS 1 (2 + 64 * gstNavigationConstant 2 m) :=
  (gst_omega_infiniteBadTrace_iff_seededAffine 1 1 m).trans Iff.rfl

/-- `s = 1`, `k = 2` (residue one only in the world): seed three, offset zero. -/
theorem op114_qw4_s1_k_two_orbit (m : Nat) :
    GSTOmegaInfiniteBadTrace 1 2 m ↔ GSTSeededBadTraceS 3 (64 * gstNavigationConstant 3 m) := by
  have e : GSTSeededAffineBadTrace 3 ((0 : Nat) + 64 * gstNavigationConstant 3 m) ↔
      GSTSeededBadTraceS 3 (64 * gstNavigationConstant 3 m) := by rw [Nat.zero_add]; exact Iff.rfl
  exact ((gst_omega_infiniteBadTrace_iff_seededAffine 1 2 m).trans Iff.rfl).trans e

/-- `s = 1`, `k = 3` (both residues): seed one, offset zero. -/
theorem op114_qw4_s1_k_three_orbit (m : Nat) :
    GSTOmegaInfiniteBadTrace 1 3 m ↔ GSTSeededBadTraceS 1 (64 * gstNavigationConstant 4 m) := by
  have e : GSTSeededAffineBadTrace 1 ((0 : Nat) + 64 * gstNavigationConstant 4 m) ↔
      GSTSeededBadTraceS 1 (64 * gstNavigationConstant 4 m) := by rw [Nat.zero_add]; exact Iff.rfl
  exact ((gst_omega_infiniteBadTrace_iff_seededAffine 1 3 m).trans Iff.rfl).trans e

/-! ## §4 The quarantined block L7347–L7459, step by step -/

/-- The exact data the quarantined proofs assemble (steps 1–8). -/
def op114_qw4_block_data (s k m : Nat) : Prop :=
  ∃ j : Nat, GSTOmegaBadSet s k m j ∧ GSTOmegaChildZeroSet s k m j ∧
    (gstOmega s k m j).paradoxEnergy = 4^(3^(s + k) * m) ∧
    gstOmega s k m (j + 1) = gstOmegaStep (4^(3^s)) (gstOmega s k m j) ∧
    (gstNavigationConstant s (1 + 3^k * m) = c s + 3^k * 4^(3^s) * gstNavigationConstant (s + k) m ∧
      m < 1 + 3^k * m) ∧
    GSTSeededAffineBadTrace ((4 * (c s % 3^k)) / 3^k)
      (c s / 3^k + 4^(3^s) * gstNavigationConstant (s + k) m) ∧
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s + k) m =
      c s / 3^k + gstNavigationConstant (s + k) m +
        3^(s + 1) * c s * gstNavigationConstant (s + k) m) ∧
    (∀ q, GSTOmegaBadBlock s k m q)

/-- STEPS 1–8 OF THE BLOCK ARE LIVE.  From a bad Ω∞ orbit with a child witness, every `have` of
`gst_omega_termination_s1/s3/stable` is derivable: the child's Happy-Gate index `j` (step 1), the parent's bad
row `j` (step 2), the exact origin (step 3), the universal step equation (step 4), the origin descent certificate
(step 5), the seeded trace (step 6), the block echo (step 7) and the bad blocks (step 8). -/
theorem op114_qw4_block_steps_live (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hchild : GSTNavigationWitness (gstNavigationConstant (s + k) m))
    (hbad : GSTOmegaInfiniteBadTrace s k m) : op114_qw4_block_data s k m := by
  obtain ⟨j, hj⟩ := gst_omega_childZeroSet_nonempty_of_navigation_witness s k m hchild
  exact ⟨j, hbad j, hj, gst_omega_origin_exact s k m j hs, gst_omega_universal_equation s k m j,
    gst_residual_origin_descent_certificate s k m hs hk hm,
    (gst_omega_infiniteBadTrace_iff_seededAffine s k m).1 hbad, gst_omega_affine_tail_block_echo s k m hs,
    gst_omega_infiniteBadTrace_blocks s k m hbad⟩

/-- STEP 9 (THE CLOSER) IS THE WORLD ITSELF.  The block's data is contradictory exactly on the residual
origins of a world; nothing in the data is weaker than the world statement. -/
theorem op114_qw4_world_s1_iff_block : op114_qw4_world_s1 ↔
    ∀ k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary 1 k (m % 3) → op114_qw4_block_data 1 k m → False := by
  constructor
  · intro hw k m hk hm hm3 hb hdata
    obtain ⟨j, hjbad, hjc, -, -, -, hseeded, -, -⟩ := hdata
    exact hw k m hk hm hm3 hb (op114_qw4_witness_of_child_zero 1 k m j hjc)
      ((gst_omega_infiniteBadTrace_iff_seededAffine 1 k m).2 hseeded)
  · intro hblock k m hk hm hm3 hb hw hbad
    exact hblock k m hk hm hm3 hb (op114_qw4_block_steps_live 1 k m (by omega) hk hm hw hbad)

theorem op114_qw4_world_s3_iff_block : op114_qw4_world_s3 ↔
    ∀ k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary 3 k (m % 3) → op114_qw4_block_data 3 k m → False := by
  constructor
  · intro hw k m hk hm hm3 hb hdata
    obtain ⟨j, hjbad, hjc, -, -, -, hseeded, -, -⟩ := hdata
    exact hw k m hk hm hm3 hb (op114_qw4_witness_of_child_zero 3 k m j hjc)
      ((gst_omega_infiniteBadTrace_iff_seededAffine 3 k m).2 hseeded)
  · intro hblock k m hk hm hm3 hb hw hbad
    exact hblock k m hk hm hm3 hb (op114_qw4_block_steps_live 3 k m (by omega) hk hm hw hbad)

theorem op114_qw4_world_stable_iff_block : op114_qw4_world_stable ↔
    ∀ s k m, 2 ≤ s → s ≠ 3 → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → GSTResidualBoundary s k (m % 3) →
      op114_qw4_block_data s k m → False := by
  constructor
  · intro hw s k m hs2 hs3 hk hm hm3 hb hdata
    obtain ⟨j, hjbad, hjc, -, -, -, hseeded, -, -⟩ := hdata
    exact hw s k m hs2 hs3 hk hm hm3 hb (op114_qw4_witness_of_child_zero s k m j hjc)
      ((gst_omega_infiniteBadTrace_iff_seededAffine s k m).2 hseeded)
  · intro hblock s k m hs2 hs3 hk hm hm3 hb hw hbad
    exact hblock s k m hs2 hs3 hk hm hm3 hb (op114_qw4_block_steps_live s k m (by omega) hk hm hw hbad)

#print axioms op114_qw4_complete_bad_iff_seeded_zero
#print axioms op114_qw4_witness_iff_not_seeded_zero
#print axioms op114_qw4_witness_of_child_zero
#print axioms op114_qw4_seeded_one_three_iff_seeded_zero
#print axioms op114_qw4_seeded_one_iff_seeded_zero_one_add_three
#print axioms op114_qw4_omega_prefix_one_iff_seeded_one
#print axioms op114_qw4_nav_trit_one
#print axioms op114_qw4_hard_tail_trit_one_eq_three_regen
#print axioms op114_qw4_omega_trit_one_iff_regen_premise
#print axioms op114_qw4_omega_next_iff_no_child_witness
#print axioms op114_qw4_origin_not_closed_k_one
#print axioms op114_qw4_regen_iff_trit_one_branch
#print axioms op114_qw4_regen_of_termination
#print axioms op114_qw4_not_closed_of_boundary
#print axioms op114_qw4_termination_iff_three_worlds
#print axioms op114_qw4_c_one
#print axioms op114_qw4_seed_k_one
#print axioms op114_qw4_seed_k_two
#print axioms op114_qw4_s1_offset_seed_k_ge_four
#print axioms op114_qw4_s1_k_ge_four_orbit
#print axioms op114_qw4_s1_k_one_orbit
#print axioms op114_qw4_s1_k_two_orbit
#print axioms op114_qw4_s1_k_three_orbit
#print axioms op114_qw4_block_steps_live
#print axioms op114_qw4_world_s1_iff_block
#print axioms op114_qw4_world_s3_iff_block
#print axioms op114_qw4_world_stable_iff_block
