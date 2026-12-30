-- Operation 114, seat S6 (GST-only law builder): THE GHOST-RAY TOWER LOCK ON THE LTE COEFFICIENT,
-- ITS PREFIX-OFFSET FORM, AND RESIDUE CLASSES AS U-JUMP OBSERVABLES.
-- Repository mathematics only: the root files imported below and the monolith ErdosTernary2.lean.
-- Every tactic used is core Lean 4 (exact, rw, simp only, omega, decide, obtain, rcases, refine, apply);
-- no Mathlib tactic is needed.  Ingredient line numbers are listed in operation-114/reports/S6.md and in
-- the doc comments.  No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import GSTGhostRayExclusion
import GSTCanonicalTailLTE
import GSTFourPowerDirectResidue
import GSTFourPowerDirectResidue27
import GSTFourPowerDirectResidue81
import GSTPrefixOneSeedCore
import GSTFourPowerHappyProvider
import GSTFourPowerDirectHappyBridge
import GSTGraphV2FourPowerRelocation
import GSTGraphV2CoupledUFlux
import GSTGraphV2InfiniteControl
import GSTGraphV2CanonicalTerminalExtinctionProbe

/-! ## 0. Definitional bridges (all `rfl`; the repository's copies of `digit3`, `carry4` and
`HappyCell` are the same arithmetic functions and predicate) -/

/-- `GSTFourPowerDirectResidue.digit3` (GSTFourPowerDirectResidue.lean L9) is the seven-axis
`digit3` (GSTCanonicalSevenAxisBridge.lean L22): both are `R / 3^p % 3`. -/
theorem op114_s6_direct_digit3_eq (R p : Nat) :
    GSTFourPowerDirectResidue.digit3 R p = GSTCanonicalSevenAxisBridge.digit3 R p := rfl

/-- `GSTCanonicalTailStateIso.digit3` (GSTCanonicalTailStateIso.lean L9) is the seven-axis `digit3`. -/
theorem op114_s6_iso_digit3_eq (R p : Nat) :
    GSTCanonicalTailStateIso.digit3 R p = GSTCanonicalSevenAxisBridge.digit3 R p := rfl

/-- `GSTCanonicalTailStateIso.carry4` (GSTCanonicalTailStateIso.lean L12) is the seven-axis `carry4`. -/
theorem op114_s6_iso_carry4_eq (R p : Nat) :
    GSTCanonicalTailStateIso.carry4 R p = GSTCanonicalSevenAxisBridge.carry4 R p := rfl

/-- The two copies of `HappyCell` (GSTU2DEventTransport.lean L11, GSTCanonicalTailStateIso.lean L15)
are the same predicate `d = 2 ∧ (C = 0 ∨ C = 3)`. -/
theorem op114_s6_iso_happy_iff (C d : Nat) :
    GSTCanonicalTailStateIso.HappyCell C d ↔ GSTU2DEventTransport.HappyCell C d := Iff.rfl

/-- The cell of the graph at column `t` of sheet `E` carries the x4 carry and the ternary digit of
the energy `4^t * E` (the content of `GSTGraphV2OmegaWaveLaw.graph_column_carry_exact` and
`graph_column_digit_exact`, GSTGraphV2OmegaWaveLaw.lean L2520 and L2526, both `rfl`). -/
theorem op114_s6_graph_carry_digit (E t p : Nat) :
    (GSTGraphV2InfiniteControl.graph E t p).seven.carry
        = GSTCanonicalSevenAxisBridge.carry4 (4^t * E) p
      ∧ (GSTGraphV2InfiniteControl.graph E t p).seven.digit
        = GSTCanonicalSevenAxisBridge.digit3 (4^t * E) p :=
  ⟨rfl, rfl⟩

/-- The unit sheet `graph 1 K` reads the x4 carry and the ternary digit of the power `4^K` itself
(the content of `GSTGraphV2OmegaWaveLaw.omega_unit_sheet`, L410). -/
theorem op114_s6_unit_graph_carry_digit (K p : Nat) :
    (GSTGraphV2InfiniteControl.graph 1 K p).seven.carry = GSTCanonicalSevenAxisBridge.carry4 (4^K) p
      ∧ (GSTGraphV2InfiniteControl.graph 1 K p).seven.digit
        = GSTCanonicalSevenAxisBridge.digit3 (4^K) p := by
  constructor
  · have h := (op114_s6_graph_carry_digit 1 K p).1
    rw [Nat.mul_one] at h
    exact h
  · have h := (op114_s6_graph_carry_digit 1 K p).2
    rw [Nat.mul_one] at h
    exact h

/-- BRIDGE.  A direct-row Happy cell in the `GSTCanonicalTailStateIso` vocabulary (the output of
`GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy` and of
`GSTFourPowerDirectHappyBridge.commonTwo_to_physical_happy_row`) is a physical Happy cell of the
unit sheet `graph 1 K`. -/
theorem op114_s6_unit_happy_of_iso (K q : Nat)
    (h : GSTCanonicalTailStateIso.HappyCell
      (GSTCanonicalTailStateIso.carry4 (4^K) q) (GSTCanonicalTailStateIso.digit3 (4^K) q)) :
    GSTU2DEventTransport.HappyCell
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit := by
  rw [(op114_s6_unit_graph_carry_digit K q).1, (op114_s6_unit_graph_carry_digit K q).2,
    ← op114_s6_iso_carry4_eq, ← op114_s6_iso_digit3_eq]
  exact (op114_s6_iso_happy_iff _ _).mpr h

/-- BRIDGE.  A physical Happy cell of the unit sheet is a direct-row Happy cell (converse). -/
theorem op114_s6_iso_happy_of_unit (K q : Nat)
    (h : GSTU2DEventTransport.HappyCell
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit) :
    GSTCanonicalTailStateIso.HappyCell
      (GSTCanonicalTailStateIso.carry4 (4^K) q) (GSTCanonicalTailStateIso.digit3 (4^K) q) := by
  rw [(op114_s6_unit_graph_carry_digit K q).1, (op114_s6_unit_graph_carry_digit K q).2,
    ← op114_s6_iso_carry4_eq, ← op114_s6_iso_digit3_eq] at h
  exact (op114_s6_iso_happy_iff _ _).mp h

/-! ## 1. The LTE coefficient: the monolith's (`GSTFourPowerDirectResidue.lteCoeff`, the one
ErdosTernary2.lean uses from L17154 on), the canonical one (`GSTCanonicalTailLTE.lteCoeff`), the
tower coefficient `GSTTowerFire.c` and the monolith's `c` (ErdosTernary2.lean L255) are one function -/

/-- The direct-residue coefficient and the canonical one satisfy the same exact LTE identity, so
they are equal (the argument of `GSTGhostRay.c_eq_lteCoeff`, L56). -/
theorem op114_s6_direct_lteCoeff_eq_canonical (s : Nat) :
    GSTFourPowerDirectResidue.lteCoeff s = GSTCanonicalTailLTE.lteCoeff s := by
  have h1 := GSTFourPowerDirectResidue.pow4_three_power_lte_exact s
  have h2 := GSTCanonicalTailLTE.pow4_three_power_lte_exact s
  have h3 : 3^(s+1) * GSTFourPowerDirectResidue.lteCoeff s
      = 3^(s+1) * GSTCanonicalTailLTE.lteCoeff s := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h3

/-- Hence the monolith's LTE coefficient is the tower coefficient of `GSTTowerFire`
(through `GSTGhostRay.c_eq_lteCoeff`, GSTGhostRayExclusion.lean L56). -/
theorem op114_s6_direct_lteCoeff_eq_tower (s : Nat) :
    GSTFourPowerDirectResidue.lteCoeff s = GSTTowerFire.c s :=
  (op114_s6_direct_lteCoeff_eq_canonical s).trans (GSTGhostRay.c_eq_lteCoeff s).symm

/-- The monolith's `c` (ErdosTernary2.lean L255; `c 0 = c 1 = 7`) is the canonical LTE coefficient
at every level `j ≥ 1` (it is not at level 0, where `lteCoeff 0 = 1`). -/
theorem op114_s6_monolith_c_eq_canonical (j : Nat) (hj : 1 ≤ j) :
    c j = GSTCanonicalTailLTE.lteCoeff j := by
  have h1 := lte_identity j hj
  have h2 := GSTCanonicalTailLTE.pow4_three_power_lte_exact j
  have h3 : 3^(j+1) * c j = 3^(j+1) * GSTCanonicalTailLTE.lteCoeff j := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h3

/-- The ghost head `(c 1 * u) % 9` is `(7 * u) % 9`: `c 1 = (4^3 - 1) / 9 = 7`. -/
theorem op114_s6_ghost_head_seven (u : Nat) :
    (GSTTowerFire.c 1 * u) % 9 = (7 * u) % 9 := by
  have h1 : GSTTowerFire.c 1 = 7 := by decide
  rw [h1]

/-! ## 2. Law (a): the tower lock rewritten on the LTE coefficient (conditional on the ghost ray) -/

/-- **LAW (a), natural form.**  Hypothesis: `GhostRay u`.  For every `s ≥ 2` the tower lock reads
`2u·lteCoeff s + 9 = 2a + 3^(s+1)·m` with a natural witness `m`, where `a = (c 1 * u) % 9`: the
lock `GSTGhostRay.ghost_congruence` (GSTGhostRayExclusion.lean L143) at depth `k = s + 1`, read on
the canonical LTE coefficient through `c_eq_lteCoeff` (L56).  In particular
`3^(s+1) ∣ 2u·lteCoeff s - (2a - 9)`. -/
theorem op114_s6_ghost_lock_nat (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Nat, 2 * (u * GSTCanonicalTailLTE.lteCoeff s) + 9
      = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+1) * m := by
  obtain ⟨m, hm⟩ := GSTGhostRay.ghost_congruence u hg (s+1) (by omega)
  rw [Nat.add_sub_cancel, GSTGhostRay.c_eq_lteCoeff s,
    Nat.mul_comm (GSTCanonicalTailLTE.lteCoeff s) u] at hm
  exact ⟨m, hm⟩

theorem op114_s6_cast_two : ((2 : Nat) : ℤ) = 2 := rfl
theorem op114_s6_cast_three : ((3 : Nat) : ℤ) = 3 := rfl
theorem op114_s6_cast_nine : ((9 : Nat) : ℤ) = 9 := rfl
theorem op114_s6_cast_seven : ((7 : Nat) : ℤ) = 7 := rfl

/-- **LAW (a), the tower lock on the monolith's LTE coefficient** (M6 law 1).  Hypothesis:
`GhostRay u`.  For every `s ≥ 2`, `3^(s+1) ∣ 2u·lteCoeff s - (2a - 9)` over the integers, with
`lteCoeff` the direct-residue coefficient (GSTFourPowerDirectResidue.lean L14) and
`a = (c 1 * u) % 9`. -/
theorem op114_s6_ghost_tower_lock_direct (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : ℤ, 2 * (u:ℤ) * (GSTFourPowerDirectResidue.lteCoeff s : ℤ)
        - (2 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9)
      = (3:ℤ)^(s+1) * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_nat u hg s hs
  have hZ : ((2 * (u * GSTCanonicalTailLTE.lteCoeff s) + 9 : Nat) : ℤ)
      = ((2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+1) * m : Nat) : ℤ) := by rw [hm]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    op114_s6_cast_two, op114_s6_cast_three, op114_s6_cast_nine] at hZ
  rw [op114_s6_direct_lteCoeff_eq_canonical s]
  refine ⟨m, ?_⟩
  rw [Int.mul_assoc]
  omega

/-- **LAW (a), witness form** (M6 law 5).  Hypothesis: `GhostRay u`.  For every `s ≥ 2`,
`6u·lteCoeff s + 27 = 6a + 3^(s+2)·m`: the Mahler witness integer of the ghost ray is
`3^s · (6u·lteCoeff s - 6a + 27)` and the bracket is divisible by `3^(s+2)`. -/
theorem op114_s6_ghost_witness_nat (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Nat, 6 * (u * GSTCanonicalTailLTE.lteCoeff s) + 27
      = 6 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+2) * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_nat u hg s hs
  have hpow : 3^(s+2) * m = 3 * (3^(s+1) * m) := by
    rw [show s + 2 = (s + 1) + 1 from by omega, Nat.pow_succ,
      Nat.mul_comm (3^(s+1)) 3, Nat.mul_assoc]
  refine ⟨m, ?_⟩
  rw [hpow]
  omega

/-! ## 3. Law (b): the lock on the prefix offset -/

/-- **LAW (b), natural form.**  Hypothesis: `GhostRay u`.  For every `s ≥ 2`,
`3·(2u·prefixOffset s) + 2u + 9 = 2a + 3^(s+1)·m`: the lock of law (a) with the exact prefix split
`lteCoeff s = unitTail s = 1 + 3·prefixOffset s` (`GSTPrefixOneSeedCore.unitTail_eq_lteCoeff` L24
and `unitTail_prefix_one` L39). -/
theorem op114_s6_ghost_lock_prefix_nat (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Nat, 3 * (2 * (u * GSTPrefixOneSeedCore.prefixOffset s)) + 2 * u + 9
      = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+1) * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_nat u hg s hs
  have hL : GSTCanonicalTailLTE.lteCoeff s
      = 1 + 3 * GSTPrefixOneSeedCore.prefixOffset s :=
    (GSTPrefixOneSeedCore.unitTail_eq_lteCoeff s).symm.trans
      (GSTPrefixOneSeedCore.unitTail_prefix_one s)
  obtain ⟨a, ha⟩ : ∃ a : Nat, (GSTTowerFire.c 1 * u) % 9 = a := ⟨_, rfl⟩
  rw [ha] at hm ⊢
  clear ha
  rw [hL] at hm
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm u 3, Nat.mul_assoc,
    Nat.mul_add, ← Nat.mul_assoc] at hm
  exact ⟨m, by omega⟩

/-- **Exactness of the division in law (b), arithmetic core.**  If `a ≡ u (mod 3)` then
`3 ∣ 2a - 9 - 2u`. -/
theorem op114_s6_head_divisible_of_mod3 (a u : Nat) (h : a % 3 = u % 3) :
    ∃ w : ℤ, 3 * w = 2 * (a:ℤ) - 9 - 2 * (u:ℤ) := by
  refine ⟨-((2 * (u:ℤ) + 9 - 2 * (a:ℤ)) / 3), ?_⟩
  omega

/-- **Exactness of the division in law (b).**  No hypothesis: `3 ∣ 2a - 9 - 2u` for every `u`,
because the ghost head is `7u (mod 9)` and so `a ≡ u (mod 3)`, `2a - 2u ≡ 0 (mod 3)`. -/
theorem op114_s6_ghost_head_minus_core_divisible (u : Nat) :
    ∃ w : ℤ, 3 * w = 2 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9 - 2 * (u:ℤ) := by
  have hmod : ((GSTTowerFire.c 1 * u) % 9) % 3 = u % 3 := by
    rw [op114_s6_ghost_head_seven u, Nat.mod_mod_of_dvd (7 * u) (by decide : (3:Nat) ∣ 9),
      Nat.mul_mod, show 7 % 3 = 1 from by decide, Nat.one_mul, Nat.mod_mod]
  exact op114_s6_head_divisible_of_mod3 _ u hmod

/-- **LAW (b)** (M6 law 2).  Hypothesis: `GhostRay u`.  For every `s ≥ 2`,
`2u·prefixOffset s ≡ (2a - 9 - 2u) / 3 (mod 3^s)`, with `a = (c 1 * u) % 9` and the division exact
(previous theorem).  `prefixOffset s = unitTail s / 3` (GSTPrefixOneSeedCore.lean L21). -/
theorem op114_s6_ghost_lock_prefix_offset (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : ℤ, 2 * (u:ℤ) * (GSTPrefixOneSeedCore.prefixOffset s : ℤ)
        - (2 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9 - 2 * (u:ℤ)) / 3
      = (3:ℤ)^s * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_prefix_nat u hg s hs
  obtain ⟨a, ha⟩ : ∃ a : Nat, (GSTTowerFire.c 1 * u) % 9 = a := ⟨_, rfl⟩
  rw [ha] at hm ⊢
  clear ha
  have hZ : ((3 * (2 * (u * GSTPrefixOneSeedCore.prefixOffset s)) + 2 * u + 9 : Nat) : ℤ)
      = ((2 * a + 3^(s+1) * m : Nat) : ℤ) := by rw [hm]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    op114_s6_cast_two, op114_s6_cast_three, op114_s6_cast_nine] at hZ
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (3:ℤ)^s * (m:ℤ) = B := ⟨_, rfl⟩
  have hp : (3:ℤ)^(s+1) * (m:ℤ) = 3 * ((3:ℤ)^s * (m:ℤ)) := by
    have hp1 : (3:ℤ)^(s+1) = (3:ℤ)^s * 3 := by rw [Int.pow_add, Int.pow_one]
    rw [hp1, Int.mul_comm ((3:ℤ)^s) 3, Int.mul_assoc]
  rw [hB] at hp
  rw [hp] at hZ
  refine ⟨m, ?_⟩
  rw [hB]
  rw [Int.mul_assoc]
  obtain ⟨A, hA⟩ : ∃ A : ℤ,
      (u:ℤ) * (GSTPrefixOneSeedCore.prefixOffset s : ℤ) = A := ⟨_, rfl⟩
  rw [hA]
  rw [hA] at hZ
  clear hA hB hp hm hs
  obtain ⟨U, hU⟩ : ∃ U : ℤ, (u:ℤ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℤ, (a:ℤ) = V := ⟨_, rfl⟩
  rw [hU, hV] at hZ ⊢
  clear hU hV
  have hexact : 2 * V - 9 - 2 * U = 3 * (2 * A - B) := by omega
  rw [hexact, Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0)]
  omega

/-! ## 4. Law (c): residue classes as U-jump observables (unconditional) -/

/-- **LAW (c), row four** (M6 law 7).  No hypothesis beyond the residue class: if `K mod 81` lies in
one of the fourteen classes of `GSTFourPowerDirectResidue81.RowFourClass`, the U-jump of the unit
sheet at row 4 is strictly negative. -/
theorem op114_s6_mod81_negative_jump_row4 (K : Nat)
    (hres : GSTFourPowerDirectResidue81.RowFourClass (K % 81)) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit < 0 := by
  have hd := GSTFourPowerDirectResidue81.row_four_overlap_of_mod81_classes K hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy K 4 (by omega) hd.1 hd.2
  exact GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump 1 K 4
    (op114_s6_unit_happy_of_iso K 4 hh)

/-- **LAW (c), row three** (M6 law 7).  If `K mod 27` is one of `14, 18, 19, 25`, the U-jump of the
unit sheet at row 3 is strictly negative. -/
theorem op114_s6_mod27_negative_jump_row3 (K : Nat)
    (hres : K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 3).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 3).seven.digit < 0 := by
  have hd := GSTFourPowerDirectResidue27.row_three_overlap_of_mod27_classes K hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy K 3 (by omega) hd.1 hd.2
  exact GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump 1 K 3
    (op114_s6_unit_happy_of_iso K 3 hh)

/-- **LAW (c), row two** (M6 law 7).  If `K mod 9` is `5` or `6`, the U-jump of the unit sheet at
row 2 is strictly negative.  (Row two is below the `p ≥ 3` range of the Happy provider, so the
Happy cell comes from `GSTGraphV2FourPowerRelocation.four_power_happy_iff_consecutive_digit_two`,
L77, which has no row restriction.) -/
theorem op114_s6_mod9_negative_jump_row2 (K : Nat) (hres : K % 9 = 5 ∨ K % 9 = 6) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 2).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 2).seven.digit < 0 := by
  have hd := GSTFourPowerDirectResidue.row_two_overlap_of_mod9_five_or_six K hres
  have hh : GSTCanonicalTailStateIso.HappyCell
      (GSTCanonicalTailStateIso.carry4 (4^K) 2) (GSTCanonicalTailStateIso.digit3 (4^K) 2) := by
    apply (GSTGraphV2FourPowerRelocation.four_power_happy_iff_consecutive_digit_two K 2).mpr
    rw [op114_s6_iso_digit3_eq]
    exact ⟨hd.1, hd.2⟩
  exact GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump 1 K 2
    (op114_s6_unit_happy_of_iso K 2 hh)

/-- **The jump value on a Happy cell.**  A physical Happy cell (digit 2, carry 0 or 3) has U-jump
exactly `-8` or `-6` (`GSTGraphV2CoupledUFlux.gst_u_jump_exact_table`, L136). -/
theorem op114_s6_happy_jump_value (C d : Nat) (h : GSTU2DEventTransport.HappyCell C d) :
    GSTGraphV2CoupledUFlux.gstUJumpExact C d = -8
      ∨ GSTGraphV2CoupledUFlux.gstUJumpExact C d = -6 := by
  obtain ⟨hd, hc⟩ := h
  rcases hc with h0 | h3
  · rw [h0, hd]
    exact Or.inl GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.1
  · rw [h3, hd]
    exact Or.inr GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.2.2.2.2.2.2.2.2.2

/-- Hence the fourteen classes modulo 81 force a jump of value `-8` or `-6` at row 4. -/
theorem op114_s6_mod81_jump_value_row4 (K : Nat)
    (hres : GSTFourPowerDirectResidue81.RowFourClass (K % 81)) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit = -8
      ∨ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit = -6 := by
  have hd := GSTFourPowerDirectResidue81.row_four_overlap_of_mod81_classes K hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy K 4 (by omega) hd.1 hd.2
  exact op114_s6_happy_jump_value _ _ (op114_s6_unit_happy_of_iso K 4 hh)

/-- **Flux reading (contrapositive).**  A nonnegative U-jump at row 4 excludes all fourteen residue
classes modulo 81; likewise rows 3 and 2. -/
theorem op114_s6_nonnegative_jump_row4_excludes_mod81 (K : Nat)
    (h : 0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit) :
    ¬ GSTFourPowerDirectResidue81.RowFourClass (K % 81) := by
  intro hres
  have := op114_s6_mod81_negative_jump_row4 K hres
  omega

theorem op114_s6_nonnegative_jump_row3_excludes_mod27 (K : Nat)
    (h : 0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 3).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 3).seven.digit) :
    ¬ (K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) := by
  intro hres
  have := op114_s6_mod27_negative_jump_row3 K hres
  omega

/-! ## 5. Law (d): direct existence forces a negative U-jump (M6 law 6) -/

/-- **LAW (d)** (M6 law 6).  Hypothesis: `FourPowerDirectExistence` (`∀ K, 5 ≤ K → K ≠ 7 →
CommonTwo K`, GSTFourPowerDirectExistence.lean L26).  Then every `K ≥ 5`, `K ≠ 7`, carries a row
`q ≥ 1` whose U-jump is strictly negative, in fact of value `-8` or `-6`. -/
theorem op114_s6_direct_existence_negative_jump
    (hD : GSTFourPowerDirectExistence.FourPowerDirectExistence) (K : Nat) (hK : 5 ≤ K) (hK7 : K ≠ 7) :
    ∃ q : Nat, 1 ≤ q ∧
      (GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
          (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit = -8
        ∨ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
          (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit = -6) := by
  obtain ⟨q, hq, hh⟩ :=
    GSTFourPowerDirectHappyBridge.commonTwo_to_physical_happy_row K (hD K hK hK7)
  exact ⟨q, hq, op114_s6_happy_jump_value _ _ (op114_s6_unit_happy_of_iso K q hh)⟩

/-- The strict negativity alone, the form stated by M6. -/
theorem op114_s6_direct_existence_negative_jump' (hD : GSTFourPowerDirectExistence.FourPowerDirectExistence)
    (K : Nat) (hK : 5 ≤ K) (hK7 : K ≠ 7) :
    ∃ q : Nat, 1 ≤ q ∧
      GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit < 0 := by
  obtain ⟨q, hq, hv⟩ := op114_s6_direct_existence_negative_jump hD K hK hK7
  rcases hv with h8 | h6
  · exact ⟨q, hq, by rw [h8]; decide⟩
  · exact ⟨q, hq, by rw [h6]; decide⟩
#print axioms op114_s6_direct_digit3_eq
#print axioms op114_s6_graph_carry_digit
#print axioms op114_s6_unit_graph_carry_digit
#print axioms op114_s6_unit_happy_of_iso
#print axioms op114_s6_iso_happy_of_unit
#print axioms op114_s6_direct_lteCoeff_eq_canonical
#print axioms op114_s6_direct_lteCoeff_eq_tower
#print axioms op114_s6_monolith_c_eq_canonical
#print axioms op114_s6_ghost_head_seven
#print axioms op114_s6_ghost_lock_nat
#print axioms op114_s6_ghost_tower_lock_direct
#print axioms op114_s6_ghost_witness_nat
#print axioms op114_s6_ghost_lock_prefix_nat
#print axioms op114_s6_head_divisible_of_mod3
#print axioms op114_s6_ghost_head_minus_core_divisible
#print axioms op114_s6_ghost_lock_prefix_offset
#print axioms op114_s6_mod81_negative_jump_row4
#print axioms op114_s6_mod27_negative_jump_row3
#print axioms op114_s6_mod9_negative_jump_row2
#print axioms op114_s6_happy_jump_value
#print axioms op114_s6_mod81_jump_value_row4
#print axioms op114_s6_nonnegative_jump_row4_excludes_mod81
#print axioms op114_s6_nonnegative_jump_row3_excludes_mod27
#print axioms op114_s6_direct_existence_negative_jump
#print axioms op114_s6_direct_existence_negative_jump'
