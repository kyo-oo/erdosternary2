-- Operation 114, seat MY13 (wave 19): THE MOD-35 PHASE QUOTIENT, THE ORIENTATION TRAP AND THE MASS-35 INTERSECTION.
-- Boss's unexecuted moves 13, 14, 18 (BOSS-PALETTE §5, moves 13, 14, 18): the mod-35 phase quotient
-- (DC:50-55: A_s ≡ -6, c_s mod 35 in the 4-cycle 7 -> 14 -> 28 -> 21, parent residue H ≡ 23), the
-- orientation/exclusion step (DI:219-220: the half-cycle m -> -6m mod 35) and the mass-35 intersection
-- (DI:221-222), read on the repository's own event and cell types.
-- Repository mathematics only; every ingredient is a repository declaration:
--   ErdosTernary2.lean: c (L255), lte_identity (L371), cubic_expansion (L281), c_mod3 (L435), c_mod9 (L424),
--     cascade_universal_mod9 (L500), gstNavigationConstant (L5102), gst_navigation_decomposition (L5220), the
--     recurrence (L5378), gstNavigationConstant_one (L5845), the Ω state / event classifier / mirror (L6844-L8087),
--     gstCarryS/gstDigitS (L8991/L8993), the 12-cell mass laws (L13020/L13031/L13042);
--   gst-new (kernel-checked): S2MirrorLaw (the raw event laws, mirror x SURVIVE x cell mass),
--     PBDivisionBTransformationLaw (the physical cell, the signed mirror cell, the signed sheets),
--     PFDivisionFCarryGeometryLaw (the unified cell equation), PGDivisionGNavigationLaw (the recurrence at every cut),
--     S3ResidueNavigationLaw (the residue classes mod 27).
-- Sections: 1 the half-cycle on Z/35; 2 the 36-state two-row cell; 3 the mod-35 phase quotient (typed object
-- `my13Phase35`); 4 the cell with the repository's events; 5 the sectors, the ORIENTATION TRAP, the half-cycle
-- exchanging the CREATE/DESTROY sheets, the MASS-35 INTERSECTION (both directions), the contract; 6 the SURVIVE
-- injection (the BIG2 child of a SURVIVE row is never proper ALT-); 7 PB's signed sheets never meet the factor-7
-- sector; 8 the canonical parent word on the cell (the coupling is modulo 9, not 35); 9 the sectors on the tower
-- (typed object `my13TowerSectors`, the ledger of steps 3-6); 10 realizations in powers of four.
-- LABELS: every theorem's doc-comment starts with NEW, RESTATEMENT (of a repository theorem or definition) or
-- AUX (an arithmetic helper).  Tactics: rw, exact, calc, refine, intro, rcases/obtain, omega on linear atoms,
-- `decide` on closed numerals only (largest evaluated power 4^8), rfl.  No sorry / admit / axiom / native_decide /
-- set_option.  The file ends with `#print axioms` for every theorem.
import ErdosTernary2
import S2MirrorLaw
import S3ResidueNavigationLaw
import PBDivisionBTransformationLaw
import PFDivisionFCarryGeometryLaw
import PGDivisionGNavigationLaw


/-! ## 1. The three-phase half-cycle on the residues mod 35 -/

/-- NEW (first Lean form of DI:100 / 6²-note §6). The half-cycle `m ↦ −6m (mod 35)` of DI:220 as a step map on the residues mod 35 (`29 ≡ −6`). -/
def my13Half (m : Nat) : Nat := 29 * m % 35

/-- The step map of the coefficient `c_s` modulo 35 (`c_(s+1) ≡ 22 · c_s`, DC:51). -/
def my13CStep (m : Nat) : Nat := 22 * m % 35

/-- NEW. `29 ≡ −6 (mod 35)`: the half-cycle is the map `m ↦ −6m`. -/
theorem my13_half_is_minus_six (m : Nat) : (29 * m + 6 * m) % 35 = 0 := by omega

/-- NEW. The half-cycle is three aligned re-coordinates (`4^3 = 64 ≡ 29`, DI:101 `m' ≡ 4m`). -/
theorem my13_half_is_three_rotations (m : Nat) : my13Half m = (4 * (4 * (4 * m))) % 35 := by
  unfold my13Half
  omega

/-- NEW. The half-cycle is an involution on Z/35 (its multiplier is `−6`, of order two). -/
theorem my13_half_involution (m : Nat) : my13Half (my13Half m) = m % 35 := by
  unfold my13Half
  omega

/-- NEW. The fixed points of the half-cycle are exactly the multiples of five: the phase-alignment
(factor-5) condition of DI:221 is "the three-phase half-cycle returns the mass". -/
theorem my13_half_fixed_iff_five (m : Nat) : my13Half m = m % 35 ↔ m % 5 = 0 := by
  unfold my13Half
  omega

/-- NEW. The half-cycle fixes no proper multiple of seven: on the proper 7-multiple orbit it is a
fixed-point-free involution. -/
theorem my13_half_moves_seven (m : Nat) (_h7 : m % 7 = 0) (h5 : m % 5 ≠ 0) : my13Half m ≠ m % 35 := by
  intro h
  exact h5 ((my13_half_fixed_iff_five m).mp h)

/-- NEW. The mass-35 intersection on the residues: a nonzero mass `≤ 35` that is in the factor-7 sector
AND in the factor-5 sector is 35 (DI:222 "nonzero intersection forces mass 35"). -/
theorem my13_intersection_is_35 (m : Nat) (hle : m ≤ 35) (h7 : m % 7 = 0) (h5 : m % 5 = 0)
    (hn : m ≠ 0) : m = 35 := by omega

/-- NEW. The orientation trap in the 7-multiple world (computed exactly): the half-cycle exchanges the
CREATE sheet `{7, 14}` and the DESTROY sheet `{28, 21}` of the proper 7-multiple orbit, and fixes
none of them. -/
theorem my13_half_exchanges_sheets :
    my13Half 7 = 28 ∧ my13Half 28 = 7 ∧ my13Half 14 = 21 ∧ my13Half 21 = 14 ∧
      my13Half 7 ≠ 7 ∧ my13Half 28 ≠ 28 ∧ my13Half 14 ≠ 14 ∧ my13Half 21 ≠ 21 := by decide

/-! ## 2. The 36-state aligned cell on exact energies -/

/-- The two-trit block of the exact energy `R` at rows `p, p+1` (the input of Boss's 6² cell,
DI:100: one ×4 step over two ternary rows, radix 9): `w = d_p + 3 d_(p+1)`, `0 ≤ w < 9`. -/
def my13Block (R p : Nat) : Nat := gstDigitS R p + 3 * gstDigitS R (p + 1)

/-- The block mass `m = C + 4w` (DI:100), `0 ≤ m ≤ 35`; `35 = 6² − 1`. -/
def my13Mass (R p : Nat) : Nat := gstCarryS R p + 4 * my13Block R p

/-- AUX. The two-trit block is a base-nine digit. -/
theorem my13Block_lt_nine (R p : Nat) : my13Block R p < 9 := by
  have h0 := gst_digitS_lt_three_allS R p
  have h1 := gst_digitS_lt_three_allS R (p + 1)
  unfold my13Block
  omega

/-- NEW. The block mass is a mass of the 36-state cell: `0 ≤ m ≤ 35`. -/
theorem my13Mass_le_35 (R p : Nat) : my13Mass R p ≤ 35 := by
  have hC := gst_carryS_lt_four_allS R p
  have hw := my13Block_lt_nine R p
  unfold my13Mass
  omega

/-- AUX. The output block: digits `p, p+1` of the energy step `4R`. -/
theorem my13_output_block (R p : Nat) :
    (4 * R) / 3 ^ p % 9 = gstDigitS (4 * R) p + 3 * gstDigitS (4 * R) (p + 1) := by
  unfold gstDigitS
  have h : (4 * R) / 3 ^ p / 3 = (4 * R) / 3 ^ (p + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  omega

/-- NEW (first Lean form of DI:100 / 6²-note §6). **THE TWO-ROW CELL EQUATION.** Over two ternary
rows the ×4 step is `C + 4w = e + 9C'`: the incoming carry plus four times the block equals the output
block plus nine times the carry after the second row. -/
theorem my13_two_row (R p : Nat) :
    gstCarryS R p + 4 * my13Block R p = ((4 * R) / 3 ^ p % 9) + 9 * gstCarryS R (p + 2) := by
  have hv1 : gstCarryS R (p + 1) = (gstCarryS R p + 4 * gstDigitS R p) / 3 := op114_pf_cell_vertical R p
  have hv2 : gstCarryS R (p + 2) = (gstCarryS R (p + 1) + 4 * gstDigitS R (p + 1)) / 3 :=
    op114_pf_cell_vertical R (p + 1)
  have hh1 : gstDigitS (4 * R) p = (gstCarryS R p + 4 * gstDigitS R p) % 3 := op114_pf_cell_horizontal R p
  have hh2 : gstDigitS (4 * R) (p + 1) = (gstCarryS R (p + 1) + 4 * gstDigitS R (p + 1)) % 3 :=
    op114_pf_cell_horizontal R (p + 1)
  have hC0 := gst_carryS_lt_four_allS R p
  have hC1 := gst_carryS_lt_four_allS R (p + 1)
  have hd0 := gst_digitS_lt_three_allS R p
  have hd1 := gst_digitS_lt_three_allS R (p + 1)
  have he0 := gst_digitS_lt_three_allS (4 * R) p
  have he1 := gst_digitS_lt_three_allS (4 * R) (p + 1)
  have hb := my13_output_block R p
  unfold my13Block
  omega

/-- NEW (first Lean form of 6²-note §6). **The carry evolves exactly by the 36-state transducer:**
`C_(p+2) = (C_p + 4 w_p) / 9`. -/
theorem my13_carry_transducer (R p : Nat) :
    gstCarryS R (p + 2) = (gstCarryS R p + 4 * my13Block R p) / 9 := by
  have h := my13_two_row R p
  have hC := gst_carryS_lt_four_allS R (p + 2)
  omega

/-- NEW (first Lean form of DI:101). **The aligned re-coordinate mass law** `m' ≡ 4m (mod 35)`: the same
block read on the output side, `(C', e)`, has mass `C' + 4e ≡ 4m (mod 35)`. -/
theorem my13_recoordinate_mass (R p : Nat) :
    (gstCarryS R (p + 2) + 4 * ((4 * R) / 3 ^ p % 9)) % 35 = (4 * my13Mass R p) % 35 := by
  have h := my13_two_row R p
  unfold my13Mass
  omega

/-- NEW. Three aligned re-coordinates of a physical block mass are the half-cycle (DI:220). -/
theorem my13_three_recoordinates_are_half_cycle (R p : Nat) :
    my13Half (my13Mass R p) = (4 * (4 * (4 * my13Mass R p))) % 35 :=
  my13_half_is_three_rotations _

/-! ## 3. The mod-35 phase quotient of the canonical tower -/

/-- NEW. The physical phase multiplier `A_s = 4^(3^s)` has residue `29 ≡ −6 (mod 35)` for `s ≥ 1`
(DC:50): `4^3 = 64 ≡ 29` and `29^3 ≡ 29`, so the residue is fixed under `x ↦ x^3`. -/
theorem my13_A_mod35_succ (s : Nat) : 4 ^ (3 ^ (s + 1)) % 35 = 29 := by
  induction s with
  | zero => decide
  | succ n ih =>
    calc 4 ^ (3 ^ (n + 1 + 1)) % 35 = ((4 ^ (3 ^ (n + 1))) ^ 3) % 35 := by rw [Nat.pow_succ, Nat.pow_mul]
      _ = ((4 ^ (3 ^ (n + 1))) % 35) ^ 3 % 35 := Nat.pow_mod _ _ _
      _ = 29 ^ 3 % 35 := by rw [ih]
      _ = 29 := by decide

/-- NEW. `A_s ≡ −6 (mod 35)` for every level `s ≥ 1`. -/
theorem my13_A_mod35 (s : Nat) (hs : 1 ≤ s) : 4 ^ (3 ^ s) % 35 = 29 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm]
  exact my13_A_mod35_succ n

/-- AUX. The square identity `(1 + B)^2 = 1 + 2B + B^2`. -/
theorem my13_square (B : Nat) : (1 + B) ^ 2 = 1 + 2 * B + B * B := by
  rw [Nat.pow_succ, Nat.pow_one, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.two_mul]
  omega

/-- AUX (from ET `cubic_expansion`). The cube, factored: `(1 + B)^3 = 1 + B · (3 + 3B + B²)` (from the repository's `cubic_expansion`, L282). -/
theorem my13_cube_factor (B : Nat) : (1 + B) ^ 3 = 1 + B * (3 + 3 * B + B * B) := by
  rw [cubic_expansion B, Nat.mul_assoc 3 B B, Nat.mul_add, Nat.mul_add, Nat.mul_comm B 3,
    ← Nat.mul_assoc B 3 B, Nat.mul_comm B 3, Nat.mul_assoc 3 B B, ← Nat.mul_assoc B B B]
  omega

/-- AUX. The cancellation core of the level recurrence: if `1 + K·3·N = (1 + K·x)^3` then
`3N = x · (3 + 3Kx + (Kx)^2)`. -/
theorem my13_c_cancel (K x N : Nat) (hK : 0 < K)
    (h : 1 + K * 3 * N = (1 + K * x) ^ 3) :
    3 * N = x * (3 + 3 * (K * x) + (K * x) * (K * x)) := by
  rw [my13_cube_factor] at h
  have h1 : K * 3 * N = K * x * (3 + 3 * (K * x) + (K * x) * (K * x)) := by omega
  rw [Nat.mul_assoc K 3 N, Nat.mul_assoc K x _] at h1
  exact Nat.eq_of_mul_eq_mul_left hK h1

/-- NEW. **The exact level recurrence of `c`, factored**: `3 c_(s+1) = c_s (1 + A_s + A_s^2)` (the
difference of cubes `A_(s+1) − 1 = (A_s − 1)(A_s^2 + A_s + 1)` read through `lte_identity` at the two
levels). -/
theorem my13_c_step_exact (s : Nat) (hs : 1 ≤ s) :
    3 * c (s + 1) = c s * (1 + 4 ^ (3 ^ s) + (4 ^ (3 ^ s)) ^ 2) := by
  have hA : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * c s := lte_identity s hs
  have hA' : 4 ^ (3 ^ (s + 1)) = 1 + 3 ^ (s + 1 + 1) * c (s + 1) := lte_identity (s + 1) (by omega)
  have hcube : 4 ^ (3 ^ (s + 1)) = (4 ^ (3 ^ s)) ^ 3 := by rw [Nat.pow_succ, Nat.pow_mul]
  have hsplit : 3 ^ (s + 1 + 1) = 3 ^ (s + 1) * 3 := Nat.pow_succ 3 (s + 1)
  have hpos : 0 < 3 ^ (s + 1) := Nat.pow_pos (by decide : 0 < 3)
  have h : 1 + 3 ^ (s + 1) * 3 * c (s + 1) = (1 + 3 ^ (s + 1) * c s) ^ 3 := by
    rw [← hA, ← hcube, hA', hsplit]
  have hc := my13_c_cancel (3 ^ (s + 1)) (c s) (c (s + 1)) hpos h
  rw [hc, hA, my13_square (3 ^ (s + 1) * c s)]
  congr 1
  omega

/-- NEW. **The coefficient step on Z/35**: `c_(s+1) ≡ 22 · c_s (mod 35)` (DC:57-61). -/
theorem my13_c_step (s : Nat) (hs : 1 ≤ s) : c (s + 1) % 35 = my13CStep (c s % 35) := by
  unfold my13CStep
  have h := my13_c_step_exact s hs
  have hA : 4 ^ (3 ^ s) % 35 = 29 := my13_A_mod35 s hs
  have hA2 : (4 ^ (3 ^ s)) ^ 2 % 35 = 1 := by
    calc (4 ^ (3 ^ s)) ^ 2 % 35 = ((4 ^ (3 ^ s)) % 35) ^ 2 % 35 := Nat.pow_mod _ _ _
      _ = 29 ^ 2 % 35 := by rw [hA]
      _ = 1 := by decide
  have hS : (1 + 4 ^ (3 ^ s) + (4 ^ (3 ^ s)) ^ 2) % 35 = 31 := by
    calc (1 + 4 ^ (3 ^ s) + (4 ^ (3 ^ s)) ^ 2) % 35
        = ((1 + 4 ^ (3 ^ s)) % 35 + (4 ^ (3 ^ s)) ^ 2 % 35) % 35 := Nat.add_mod _ _ _
      _ = ((1 % 35 + 4 ^ (3 ^ s) % 35) % 35 + (4 ^ (3 ^ s)) ^ 2 % 35) % 35 := by
          rw [Nat.add_mod 1 (4 ^ (3 ^ s)) 35]
      _ = ((1 % 35 + 29) % 35 + 1) % 35 := by rw [hA, hA2]
      _ = 31 := by decide
  have h1 : (3 * c (s + 1)) % 35 = (c s * 31) % 35 := by
    calc (3 * c (s + 1)) % 35 = (c s * (1 + 4 ^ (3 ^ s) + (4 ^ (3 ^ s)) ^ 2)) % 35 := by rw [← h]
      _ = (c s % 35 * ((1 + 4 ^ (3 ^ s) + (4 ^ (3 ^ s)) ^ 2) % 35)) % 35 := Nat.mul_mod _ _ _
      _ = (c s % 35 * (31 % 35)) % 35 := by rw [hS]
      _ = (c s * 31) % 35 := by rw [Nat.mul_mod (c s) 31 35, Nat.mod_eq_of_lt (by decide : 31 < 35)]
  omega

/-- NEW. `c_1 = 7`: the base of the cycle (the repository's definition of `c`, L255). -/
theorem my13_c_one : c 1 % 35 = 7 := by decide

/-- NEW. The step map on the four proper 7-multiples is the 4-cycle `7 → 14 → 28 → 21 → 7` (DC:51). -/
theorem my13_cycle_chain :
    my13CStep 7 = 14 ∧ my13CStep 14 = 28 ∧ my13CStep 28 = 21 ∧ my13CStep 21 = 7 := by decide

/-- NEW. The step map has order four on Z/35 (`22^4 ≡ 1`). -/
theorem my13_step_order_four (m : Nat) : my13CStep (my13CStep (my13CStep (my13CStep m))) = m % 35 := by
  unfold my13CStep
  omega

/-- NEW. **The coefficient occupies exactly the proper 7-multiple orbit** (6²-note §4, DC:52): for
`s ≥ 1`, `c_s mod 35 ∈ {7, 14, 28, 21}`. -/
theorem my13_c_residues (s : Nat) (hs : 1 ≤ s) :
    c s % 35 = 7 ∨ c s % 35 = 14 ∨ c s % 35 = 28 ∨ c s % 35 = 21 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm]
  clear hs
  induction n with
  | zero => exact Or.inl my13_c_one
  | succ k ih =>
    have hstep : c (k + 1 + 1) % 35 = my13CStep (c (k + 1) % 35) := my13_c_step (k + 1) (by omega)
    rw [hstep]
    unfold my13CStep
    omega

/-- NEW. The cycle has period four: `c_(s+4) ≡ c_s (mod 35)`. -/
theorem my13_c_period (s : Nat) (hs : 1 ≤ s) : c (s + 4) % 35 = c s % 35 := by
  have h1 : c (s + 1) % 35 = my13CStep (c s % 35) := my13_c_step s hs
  have h2 : c (s + 1 + 1) % 35 = my13CStep (c (s + 1) % 35) := my13_c_step (s + 1) (by omega)
  have h3 : c (s + 1 + 1 + 1) % 35 = my13CStep (c (s + 1 + 1) % 35) := my13_c_step (s + 1 + 1) (by omega)
  have h4 : c (s + 1 + 1 + 1 + 1) % 35 = my13CStep (c (s + 1 + 1 + 1) % 35) :=
    my13_c_step (s + 1 + 1 + 1) (by omega)
  have hs4 : s + 4 = s + 1 + 1 + 1 + 1 := by omega
  rw [hs4]
  calc c (s + 1 + 1 + 1 + 1) % 35 = my13CStep (my13CStep (my13CStep (my13CStep (c s % 35)))) := by
        rw [h4, h3, h2, h1]
    _ = c s % 35 := by rw [my13_step_order_four]; exact Nat.mod_mod (c s) 35

/-- AUX. The period, iterated: `c_(s + 4q) ≡ c_s (mod 35)` for `s ≥ 1`. -/
theorem my13_c_period_add (s q : Nat) (hs : 1 ≤ s) : c (s + 4 * q) % 35 = c s % 35 := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    have hsplit : s + 4 * (k + 1) = (s + 4 * k) + 4 := by rw [Nat.mul_succ]; omega
    rw [hsplit, my13_c_period (s + 4 * k) (by omega), ih]

/-- The residue table of the 4-cycle, indexed by `s mod 4` (`s ≡ 1 → 7`, `2 → 14`, `3 → 28`, `0 → 21`). -/
def my13CRes (r : Nat) : Nat :=
  match r with
  | 0 => 21
  | 1 => 7
  | 2 => 14
  | _ => 28

/-- NEW. **The cycle as an exact statement about the step map on Z/35**: `c_s mod 35` is the residue
table at `s mod 4` (`s ≡ 1 → 7`, `2 → 14`, `3 → 28`, `0 → 21`). -/
theorem my13_c_closed (s : Nat) (hs : 1 ≤ s) : c s % 35 = my13CRes (s % 4) := by
  have h1 : c 1 % 35 = 7 := my13_c_one
  have h2 : c (1 + 1) % 35 = 14 := by
    have h := my13_c_step 1 (by omega)
    unfold my13CStep at h
    omega
  have h3 : c (1 + 1 + 1) % 35 = 28 := by
    have h := my13_c_step (1 + 1) (by omega)
    unfold my13CStep at h
    omega
  have h4 : c (1 + 1 + 1 + 1) % 35 = 21 := by
    have h := my13_c_step (1 + 1 + 1) (by omega)
    unfold my13CStep at h
    omega
  have hr : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · rw [h]
    have heq : s = 1 + 1 + 1 + 1 + 4 * (s / 4 - 1) := by omega
    rw [heq, my13_c_period_add (1 + 1 + 1 + 1) (s / 4 - 1) (by omega), h4]
    decide
  · rw [h]
    have heq : s = 1 + 4 * (s / 4) := by omega
    rw [heq, my13_c_period_add 1 (s / 4) (by omega), h1]
    decide
  · rw [h]
    have heq : s = 1 + 1 + 4 * (s / 4) := by omega
    rw [heq, my13_c_period_add (1 + 1) (s / 4) (by omega), h2]
    decide
  · rw [h]
    have heq : s = 1 + 1 + 1 + 4 * (s / 4) := by omega
    rw [heq, my13_c_period_add (1 + 1 + 1) (s / 4) (by omega), h3]
    decide

/-- NEW (6²-note §4). **The canonical factor 7**: `7 | c_s` for every level `s ≥ 1`. -/
theorem my13_seven_dvd_c (s : Nat) (hs : 1 ≤ s) : c s % 7 = 0 := by
  have h := my13_c_residues s hs
  omega

/-- AUX (ET L5378 at cut zero). The one-step recurrence of the Navigation constants at cut zero (the repository's L5378 with `k = 0`):
`Nav s (1 + m) = c s + A_s · Nav s m`. -/
theorem my13_nav_step_exact (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + m) = c s + 4 ^ (3 ^ s) * gstNavigationConstant s m := by
  have h := gst_navigation_constant_general_recurrence s 0 m hs
  rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul, Nat.add_zero] at h
  exact h

/-- AUX. Multiplication respects the residue: `X ≡ Y (mod 35)` gives `kX ≡ kY (mod 35)`. -/
theorem my13_mul_congr (X Y k : Nat) (h : X % 35 = Y % 35) : (k * X) % 35 = (k * Y) % 35 := by
  rw [Nat.mul_mod k X 35, Nat.mul_mod k Y 35, h]

/-- AUX. Addition respects the residue: `X ≡ Y (mod 35)` gives `a + X ≡ a + Y (mod 35)`. -/
theorem my13_add_congr (a X Y : Nat) (h : X % 35 = Y % 35) : (a + X) % 35 = (a + Y) % 35 := by
  rw [Nat.add_mod a X 35, Nat.add_mod a Y 35, h]

/-- AUX. The physical multiplier acts as `29` on residues: `A_s · N ≡ 29 N (mod 35)`. -/
theorem my13_mul_mod29 (P N : Nat) (hP : P % 35 = 29) : (P * N) % 35 = (29 * N) % 35 := by
  rw [Nat.mul_mod P N 35, hP, Nat.mul_mod 29 N 35, Nat.mod_eq_of_lt (by decide : 29 < 35)]

/-- NEW. The recurrence on Z/35: `Nav s (1 + m) ≡ c_s + 29 · Nav s m (mod 35)`. -/
theorem my13_nav_step (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + m) % 35 = (c s + 29 * gstNavigationConstant s m) % 35 := by
  rw [my13_nav_step_exact s m hs]
  exact my13_add_congr (c s) _ _ (my13_mul_mod29 _ _ (my13_A_mod35 s hs))

/-- NEW (DC:85-97). **The binary phase of the canonical tower**: two consecutive terms of the repunit
return the same residue, `Nav s (m + 2) ≡ Nav s m (mod 35)`, because the pair contributes
`c_s (1 + A_s) ≡ 30 c_s ≡ 0 (mod 35)` (`7 | c_s`, `1 + A_s ≡ 30`). -/
theorem my13_nav_pair (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (m + 2) % 35 = gstNavigationConstant s m % 35 := by
  have h1 := my13_nav_step s m hs
  have h2 := my13_nav_step s (m + 1) hs
  have h7 := my13_seven_dvd_c s hs
  rw [show 1 + m = m + 1 from by omega] at h1
  rw [show m + 2 = 1 + (m + 1) from by omega, h2]
  omega

/-- NEW (DC:79-105). **The complete mod-35 classification of the canonical Navigation constants**:
`Nav s b ≡ 0 (mod 35)` for even `b`, `Nav s b ≡ c_s (mod 35)` for odd `b`. -/
theorem my13_nav_classification (s : Nat) (hs : 1 ≤ s) :
    ∀ b, gstNavigationConstant s (2 * b) % 35 = 0 ∧
      gstNavigationConstant s (2 * b + 1) % 35 = c s % 35 := by
  intro b
  induction b with
  | zero =>
    constructor
    · show (4 ^ (3 ^ s * 0) / 3 ^ (s + 1)) % 35 = 0
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_eq_of_lt]
      exact Nat.one_lt_pow (by omega : s + 1 ≠ 0) (by decide : 1 < 3)
    · rw [Nat.mul_zero, Nat.zero_add, gstNavigationConstant_one s hs]
  | succ k ih =>
    have hp1 := my13_nav_pair s (2 * k) hs
    have hp2 := my13_nav_pair s (2 * k + 1) hs
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 from by omega, hp1]
      exact ih.1
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega, hp2]
      exact ih.2

/-- NEW (6²-note §5). **The canonical factor 7 for the Navigation constants**: `7 | Nav s b` for every
`b ≥ 1`: every canonical child constant lies in the factor-7 sector. -/
theorem my13_seven_dvd_nav (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) : gstNavigationConstant s b % 7 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, b = 2 * k ∨ b = 2 * k + 1 := ⟨b / 2, by omega⟩
  rcases hk with h | h
  · subst h
    have h0 := (my13_nav_classification s hs k).1
    omega
  · subst h
    have h1 := (my13_nav_classification s hs k).2
    have h7 := my13_seven_dvd_c s hs
    omega

/-- NEW. **The canonical factor 5**: `5 | Nav s b` exactly for even `b`. Together with the factor-7 law:
the intersection of the two sectors among canonical constants is the even-origin class, of residue 0. -/
theorem my13_five_dvd_nav_iff_even (s b : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s b % 5 = 0 ↔ b % 2 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, b = 2 * k ∨ b = 2 * k + 1 := ⟨b / 2, by omega⟩
  rcases hk with h | h
  · subst h
    have h0 := (my13_nav_classification s hs k).1
    constructor <;> intro _ <;> omega
  · subst h
    constructor
    · intro h5
      have h1 := (my13_nav_classification s hs k).2
      have hres := my13_c_residues s hs
      omega
    · intro h
      omega

/-- AUX (PG `pg_navigation_recurrence_all_cuts` with `Nav s 1 = c s`). The prefix-one parent in terms of its child (PG's recurrence at every cut, `Nav s 1 = c s`). -/
theorem my13_parent_exact (s n : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3 * n) = c s + 3 * (4 ^ (3 ^ s) * gstNavigationConstant (s + 1) n) := by
  rw [pg_navigation_recurrence_all_cuts s n, gstNavigationConstant_one s hs, Nat.mul_assoc]

/-- NEW. The parent residue on Z/35 in terms of the child residue: `Nav s (1+3n) ≡ c_s + 87 T`. -/
theorem my13_parent_mod35 (s n : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3 * n) % 35 = (c s + 87 * gstNavigationConstant (s + 1) n) % 35 := by
  rw [my13_parent_exact s n hs]
  have hkey : (3 * (4 ^ (3 ^ s) * gstNavigationConstant (s + 1) n)) % 35
      = (87 * gstNavigationConstant (s + 1) n) % 35 := by
    rw [my13_mul_congr _ _ 3 (my13_mul_mod29 _ _ (my13_A_mod35 s hs))]
    omega
  exact my13_add_congr _ _ _ hkey

/-- NEW (DC:156-180). **Odd origin: the universal parent residue.** For an odd child `n = 2r + 1` the
parent Navigation constant is `≡ 0 (mod 35)`, independently of the level. -/
theorem my13_parent_odd (s r : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3 * (2 * r + 1)) % 35 = 0 := by
  rw [my13_parent_mod35 s (2 * r + 1) hs]
  have hT := (my13_nav_classification (s + 1) (by omega) r).2
  have hstep := my13_c_step s hs
  unfold my13CStep at hstep
  have h7 := my13_seven_dvd_c s hs
  omega

/-- NEW (DC:140-154). **Even origin**: the parent residue is the coefficient `c_s` (a proper 7-multiple). -/
theorem my13_parent_even (s r : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3 * (2 * r)) % 35 = c s % 35 := by
  rw [my13_parent_mod35 s (2 * r) hs]
  have hT := (my13_nav_classification (s + 1) (by omega) r).1
  omega

/-- The parent coefficient `H` of DC:128-134: the prefix-one parent is `1 + 3H`. -/
def my13H (s n : Nat) : Nat := (gstNavigationConstant s (1 + 3 * n) - 1) / 3

/-- AUX. The parent coefficient recovers the parent constant: `Nav s (1+3n) = 1 + 3H`. -/
theorem my13_parent_is_one_three_H (s n : Nat) (hs : 1 ≤ s) :
    1 + 3 * my13H s n = gstNavigationConstant s (1 + 3 * n) := by
  have h := my13_parent_exact s n hs
  have hc := c_mod3 s hs
  unfold my13H
  omega

/-- NEW (DC:128-134). `H = z_s + A_s · T` with `c_s = 1 + 3 z_s`: the parent coefficient is the
coefficient of the level plus the physical multiplier times the child constant. -/
theorem my13_H_eq (s n z : Nat) (hs : 1 ≤ s) (hz : 1 + 3 * z = c s) :
    my13H s n = z + 4 ^ (3 ^ s) * gstNavigationConstant (s + 1) n := by
  have h1 := my13_parent_is_one_three_H s n hs
  have h2 := my13_parent_exact s n hs
  omega

/-- NEW (DC:156-180). **The hard prefix-one odd-child branch has the universal parent residue
`H ≡ 23 (mod 35)`**, independently of the level. -/
theorem my13_H_odd (s r : Nat) (hs : 1 ≤ s) : my13H s (2 * r + 1) % 35 = 23 := by
  have h1 := my13_parent_is_one_three_H s (2 * r + 1) hs
  have h0 := my13_parent_odd s r hs
  omega

/-- NEW (DC:140-154). Even origin: `H ≡ 12 (c_s − 1) (mod 35)`, i.e. `H mod 35 ∈ {2, 16, 9, 30}` as
`c_s mod 35` runs through `7, 14, 28, 21`. -/
theorem my13_H_even (s r : Nat) (hs : 1 ≤ s) : my13H s (2 * r) % 35 = 12 * (c s - 1) % 35 := by
  have h1 := my13_parent_is_one_three_H s (2 * r) hs
  have h0 := my13_parent_even s r hs
  have hc := c_mod3 s hs
  omega

/-- AUX. The even-origin parent residues: `H mod 35 ∈ {2, 16, 9, 30}`. -/
theorem my13_H_even_residues (s r : Nat) (hs : 1 ≤ s) :
    my13H s (2 * r) % 35 = 2 ∨ my13H s (2 * r) % 35 = 16 ∨
      my13H s (2 * r) % 35 = 9 ∨ my13H s (2 * r) % 35 = 30 := by
  have h := my13_H_even s r hs
  have hres := my13_c_residues s hs
  omega

/-- NEW. **THE MOD-35 PHASE QUOTIENT AT LEVEL s AS ONE TYPED OBJECT** (DC:44-55): the residue of the
physical phase multiplier, the coefficient on its 4-cycle, the canonical factor 7, the binary phase of
the Navigation constants (the two child sectors) and the two parent residues. -/
structure my13Phase35 (s : Nat) : Prop where
  A : 4 ^ (3 ^ s) % 35 = 29
  cres : c s % 35 = my13CRes (s % 4)
  sevenC : c s % 7 = 0
  childEven : ∀ r, gstNavigationConstant (s + 1) (2 * r) % 35 = 0
  childOdd : ∀ r, gstNavigationConstant (s + 1) (2 * r + 1) % 35 = c (s + 1) % 35
  parentOdd : ∀ r, gstNavigationConstant s (1 + 3 * (2 * r + 1)) % 35 = 0
  parentEven : ∀ r, gstNavigationConstant s (1 + 3 * (2 * r)) % 35 = c s % 35
  Hodd : ∀ r, my13H s (2 * r + 1) % 35 = 23
  Heven : ∀ r, my13H s (2 * r) % 35 = 12 * (c s - 1) % 35

/-- NEW. The phase quotient exists at every level `s ≥ 1`. -/
theorem my13_phase35 (s : Nat) (hs : 1 ≤ s) : my13Phase35 s where
  A := my13_A_mod35 s hs
  cres := my13_c_closed s hs
  sevenC := my13_seven_dvd_c s hs
  childEven := fun _ => (my13_nav_classification (s + 1) (by omega) _).1
  childOdd := fun _ => (my13_nav_classification (s + 1) (by omega) _).2
  parentOdd := fun _ => my13_parent_odd s _ hs
  parentEven := fun _ => my13_parent_even s _ hs
  Hodd := fun _ => my13_H_odd s _ hs
  Heven := fun _ => my13_H_even s _ hs

/-- NEW (with S3's residue law). The quotient composed with S3's mod-27 law (`Nav s 2 ≡ 5 (mod 27)` for
`s ≥ 2`): the Chinese remainder `Nav s 2 ≡ 140 (mod 945)`, `945 = 27 · 35`. -/
theorem my13_crt_nav_two (s : Nat) (hs : 2 ≤ s) : gstNavigationConstant s 2 % 945 = 140 := by
  have h35 := (my13_nav_classification s (by omega) 1).1
  have h27 := op114_s3_navigation_constant_two_mod27 s hs
  have h2 : 2 * 1 = 2 := by decide
  rw [h2] at h35
  omega

/-! ## 4. The 36-state cell with the repository's events; the physical realization of a cell -/

/-- The Ω state whose parent cell is the ×4 cell `(C, d)` (the classifier reads only these two coordinates). -/
def my13CellState (C d : Nat) : GSTOmegaState := ⟨0, 0, 0, 0, 0, C, d, 0, 0⟩

/-- The event of the ×4 cell `(C, d)`: the repository's classifier `gstOmegaEventOfState` (L8034) on the
Ω state with parent cell `(C, d)`. -/
def my13CellEvent (C d : Nat) : GSTOmegaEvent := gstOmegaEventOfState (my13CellState C d)

/-- RESTATEMENT (definitional) of S2 `gst_omega_parent_output_digit_eq_cell_outputV2S` on the cell state. The output digit of a cell is the repository's cell output `gstCellOutputV2S` (L13007), by `rfl`. -/
theorem my13_cell_output (C d : Nat) : gstOmegaParentOutputDigit (my13CellState C d) = gstCellOutputV2S C d := rfl

/-- RESTATEMENT of PB `pb_event_congr` / S2 `gst_omega_event_of_state_eq_if` (cell form). The classifier of ANY Ω state is the classifier of its parent cell (PB `pb_event_congr` at the cell level). -/
theorem my13_event_of_state (w : GSTOmegaState) :
    gstOmegaEventOfState w = my13CellEvent w.parentCarry w.parentDigit := by
  rw [my13CellEvent, my13CellState, gst_omega_event_of_state_eq_if, gst_omega_event_of_state_eq_if]
  rfl

/-- RESTATEMENT of PB `pbRowEvent_eq` / `pbCell_parentCarry` / `pbCell_parentDigit`. The two ternary rows of the exact energy `R` at rows `p, p+1` carry exactly the cell events of the
block `(gstCarryS R p, my13Block R p)` (PB's physical row event = the cell event). -/
theorem my13_row_event (R p : Nat) : pbRowEvent R p = my13CellEvent (gstCarryS R p) (gstDigitS R p) := by
  rw [pbRowEvent_eq, my13_event_of_state, pbCell_parentCarry, pbCell_parentDigit]

/-- RESTATEMENT of PB `pb_event_congr` (cell form). The event of a physical row does not depend on the energy carrying it (PB `pb_event_congr`, cell form). -/
theorem my13_row_event_congr (E R p : Nat) :
    gstOmegaEventOfState (pbCell E R p) = my13CellEvent (gstCarryS R p) (gstDigitS R p) := by
  rw [pb_event_congr E R R p, my13_event_of_state, pbCell_parentCarry, pbCell_parentDigit]

/-- RESTATEMENT of ET L13020 (`gst_cell_survive_iff_massV2S`) on the cell event: SURVIVE occupies masses 8 and 11. -/
theorem my13_cell_survive_iff (C d : Nat) (hC : C < 4) (hd : d < 3) :
    my13CellEvent C d = GSTOmegaEvent.survive ↔
      (gstCellMassV2S C d = 8 ∨ gstCellMassV2S C d = 11) := by
  rw [my13CellEvent, gst_omega_event_survive_iff_raw, my13_cell_output]
  exact gst_cell_survive_iff_massV2S C d hC hd

/-- RESTATEMENT of ET L13031 (`gst_cell_create_iff_massV2S`) on the cell event: CREATE occupies masses 2 and 5. -/
theorem my13_cell_create_iff (C d : Nat) (hC : C < 4) (hd : d < 3) :
    my13CellEvent C d = GSTOmegaEvent.create ↔
      (gstCellMassV2S C d = 2 ∨ gstCellMassV2S C d = 5) := by
  rw [my13CellEvent, gst_omega_event_create_iff_raw, my13_cell_output]
  exact gst_cell_create_iff_massV2S C d hC hd

/-- RESTATEMENT of ET L13042 (`gst_cell_destroy_iff_massV2S`) on the cell event: DESTROY occupies masses 9 and 10. -/
theorem my13_cell_destroy_iff (C d : Nat) (hC : C < 4) (hd : d < 3) :
    my13CellEvent C d = GSTOmegaEvent.destroy ↔
      (gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10) := by
  rw [my13CellEvent, gst_omega_event_destroy_iff_raw, my13_cell_output]
  exact gst_cell_destroy_iff_massV2S C d hC hd

/-- The row events of a two-row cell `(C, w)`: row one reads `w % 3` with the incoming carry, row two reads
`w / 3` with the carry handed on by row one (the repository's `gstCellNextCarryV2S`). -/
def my13Rows (C w : Nat) : GSTOmegaEvent × GSTOmegaEvent :=
  (my13CellEvent C (w % 3), my13CellEvent (gstCellNextCarryV2S C (w % 3)) (w / 3))

/-- NEW (PB × PF). **THE PHYSICAL BLOCK IS THE CELL.** The row events of the exact energy `R` at rows `p, p+1`
are the row events of its block `(gstCarryS R p, my13Block R p)`, and the carry handed to row `p+1` is the
repository's `gstCellNextCarryV2S` of row `p`. -/
theorem my13_block_rows (R p : Nat) :
    pbRowEvent R p = (my13Rows (gstCarryS R p) (my13Block R p)).1 ∧
      pbRowEvent R (p + 1) = (my13Rows (gstCarryS R p) (my13Block R p)).2 ∧
      gstCarryS R (p + 1) = gstCellNextCarryV2S (gstCarryS R p) (gstDigitS R p) := by
  have hd0 := gst_digitS_lt_three_allS R p
  have hd1 := gst_digitS_lt_three_allS R (p + 1)
  have hv : gstCarryS R (p + 1) = (gstCarryS R p + 4 * gstDigitS R p) / 3 := op114_pf_cell_vertical R p
  have hb0 : my13Block R p % 3 = gstDigitS R p := by unfold my13Block; omega
  have hb1 : my13Block R p / 3 = gstDigitS R (p + 1) := by unfold my13Block; omega
  unfold my13Rows gstCellNextCarryV2S
  rw [hb0, hb1, my13_row_event R p, my13_row_event R (p + 1), hv]
  exact ⟨rfl, rfl, rfl⟩

/-- The state of a mass `m < 36` of the 36-state cell: the digits `(m / 4, m % 4)` of `m` in base four. -/
def my13CellOfMass (m : Nat) : Nat × Nat := (m % 4, m / 4)

/-- AUX. The cell of a mass has that mass. -/
theorem my13_cell_of_mass (m : Nat) : (my13CellOfMass m).1 + 4 * (my13CellOfMass m).2 = m := by
  unfold my13CellOfMass
  omega

/-- The row events of a mass `m < 36`: the row events of its (unique) cell. -/
def my13RowsOfMass (m : Nat) : GSTOmegaEvent × GSTOmegaEvent :=
  my13Rows (my13CellOfMass m).1 (my13CellOfMass m).2

/-- The rotation of a cell: the re-coordinate `(C, w) ↦ (C', e)` of DI:100 (one aligned reading). -/
def my13Rot (C w : Nat) : Nat × Nat := ((C + 4 * w) / 9, (C + 4 * w) % 9)

/-- AUX. The re-coordinate mass law `m' = 4m − 35C'` (DI:101) on a cell. -/
theorem my13_rot_mass (C w : Nat) :
    (my13Rot C w).1 + 4 * (my13Rot C w).2 = 4 * (C + 4 * w) - 35 * ((C + 4 * w) / 9) := by
  unfold my13Rot
  omega

/-- NEW. The rotation is a permutation of the 36 legal cells (its image is legal and it preserves the mass
mod 35: `m' ≡ 4m (mod 35)`). -/
theorem my13_rot_legal (C w : Nat) (hC : C < 4) (hw : w < 9) :
    (my13Rot C w).1 < 4 ∧ (my13Rot C w).2 < 9 ∧
      ((my13Rot C w).1 + 4 * (my13Rot C w).2) % 35 = (4 * (C + 4 * w)) % 35 := by
  have h := my13_rot_mass C w
  unfold my13Rot
  omega

/-! ## 5. The factor-7 and factor-5 sectors on the repository's cell; the orientation trap; the mass-35 intersection -/

/-- The factor-7 sector (DI:222 "CREATE/DESTROY-only ALT− selects factor 7"): the block mass `C + 4w` is a
multiple of seven. -/
def my13AltMinus (C w : Nat) : Prop := (C + 4 * w) % 7 = 0

/-- Proper ALT−: a nonzero member of the factor-7 sector inside the 36-state cell (mass `7, 14, 21` or `28`). -/
def my13ProperAltMinus (C w : Nat) : Prop := (C + 4 * w) % 7 = 0 ∧ (C + 4 * w) % 35 ≠ 0

/-- The factor-5 sector (phase alignment: the three-phase half-cycle returns the mass, `my13_half_fixed_iff_five`). -/
def my13PhaseAligned (C w : Nat) : Prop := (C + 4 * w) % 5 = 0

/-- BIG2: the two-trit block carries a digit two (DI:201 "a nonzero BIG2 packet"). -/
def my13BIG2 (w : Nat) : Prop := w % 3 = 2 ∨ w / 3 = 2

/-- AUX. A multiple of seven below `35` that is neither `0` nor `35` is one of the four proper 7-multiples
(the four nonzero 7-multiple masses of the 36-state cell). -/
theorem my13_proper_seven_values (m : Nat) (hle : m ≤ 35) (h7 : m % 7 = 0) (h35 : m % 35 ≠ 0) :
    m = 7 ∨ m = 14 ∨ m = 21 ∨ m = 28 := by
  have hd : m / 7 * 7 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h7)
  have h0 : m ≠ 0 := by intro h; rw [h] at h35; exact h35 (by decide)
  have h35' : m ≠ 35 := by intro h; rw [h] at h35; exact h35 (by decide)
  have hq : m / 7 = 1 ∨ m / 7 = 2 ∨ m / 7 = 3 ∨ m / 7 = 4 := by omega
  rcases hq with h | h | h | h <;> rw [h] at hd <;> omega

/-- NEW. A proper ALT− cell is one of the four proper 7-multiple states. -/
theorem my13_trap_states (C w : Nat) (hC : C < 4) (hw : w < 9) (h : my13ProperAltMinus C w) :
    (C = 3 ∧ w = 1) ∨ (C = 2 ∧ w = 3) ∨ (C = 1 ∧ w = 5) ∨ (C = 0 ∧ w = 7) := by
  unfold my13ProperAltMinus at h
  have hle : C + 4 * w ≤ 35 := by omega
  rcases my13_proper_seven_values (C + 4 * w) hle h.1 h.2 with h | h | h | h <;> omega

/-- NEW (first Lean form of DI:115-122, in the repository's event type). **THE ORIENTATION TRAP ON THE CELL.** On the
proper 7-multiple orbit a block carries a digit two exactly in the DESTROY orientation: its digit-two row is a
DESTROY event and its other row is NEITHER (`(1,5)`: rows `D, N`; `(0,7)`: rows `N, D`). A block without a
digit two carries exactly one CREATE event (`(2,3)`: `C, N`; `(3,1)`: `N, C`). No proper 7-multiple cell has a
SURVIVE row. -/
theorem my13_trap_cell (C w : Nat) (hC : C < 4) (hw : w < 9) (h : my13ProperAltMinus C w) :
    (my13BIG2 w ↔ (C = 1 ∧ w = 5) ∨ (C = 0 ∧ w = 7)) ∧
      (my13BIG2 w → my13Rows C w = (GSTOmegaEvent.neither, GSTOmegaEvent.destroy) ∨
        my13Rows C w = (GSTOmegaEvent.destroy, GSTOmegaEvent.neither)) ∧
      (¬ my13BIG2 w → my13Rows C w = (GSTOmegaEvent.create, GSTOmegaEvent.neither) ∨
        my13Rows C w = (GSTOmegaEvent.neither, GSTOmegaEvent.create)) ∧
      (my13Rows C w).1 ≠ GSTOmegaEvent.survive ∧ (my13Rows C w).2 ≠ GSTOmegaEvent.survive := by
  unfold my13BIG2
  rcases my13_trap_states C w hC hw h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- NEW (PB × PF × the trap). **THE ORIENTATION TRAP ON THE PHYSICAL GRAPH.** If the two-row block of the exact
energy `R` at rows `p, p+1` is proper ALT−, then: it carries a digit two iff its digit-two row is DESTROY and
the other row NEITHER; otherwise exactly one row is CREATE; no row is SURVIVE. -/
theorem my13_trap_physical (R p : Nat) (hC : gstCarryS R p < 4) (hw : my13Block R p < 9)
    (h : my13ProperAltMinus (gstCarryS R p) (my13Block R p)) :
    (my13BIG2 (my13Block R p) ↔
        (gstCarryS R p = 1 ∧ my13Block R p = 5) ∨ (gstCarryS R p = 0 ∧ my13Block R p = 7)) ∧
      (my13BIG2 (my13Block R p) →
        (pbRowEvent R p = GSTOmegaEvent.neither ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.destroy) ∨
        (pbRowEvent R p = GSTOmegaEvent.destroy ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.neither)) ∧
      (¬ my13BIG2 (my13Block R p) →
        (pbRowEvent R p = GSTOmegaEvent.create ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.neither) ∨
        (pbRowEvent R p = GSTOmegaEvent.neither ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.create)) ∧
      pbRowEvent R p ≠ GSTOmegaEvent.survive ∧ pbRowEvent R (p + 1) ≠ GSTOmegaEvent.survive := by
  have hrows := my13_block_rows R p
  have htrap := my13_trap_cell (gstCarryS R p) (my13Block R p) hC hw h
  obtain ⟨e1, e2, _⟩ := hrows
  obtain ⟨t1, t2, t3, t4⟩ := htrap
  refine ⟨t1, fun hb => ?_, fun hb => ?_, ⟨?_, ?_⟩⟩
  · rcases t2 hb with r | r
    · exact Or.inl ⟨by rw [e1, r], by rw [e2, r]⟩
    · exact Or.inr ⟨by rw [e1, r], by rw [e2, r]⟩
  · rcases t3 hb with r | r
    · exact Or.inl ⟨by rw [e1, r], by rw [e2, r]⟩
    · exact Or.inr ⟨by rw [e1, r], by rw [e2, r]⟩
  · rw [e1]; exact t4.1
  · rw [e2]; exact t4.2

/-- NEW. The CREATE sheet and the DESTROY sheet of the proper 7-multiple orbit (DI:113-126) and the half-cycle
pairing `7 ↔ 28`, `14 ↔ 21` of the masses. -/
theorem my13_sheets_and_rows :
    my13Half 7 = 28 ∧ my13Half 28 = 7 ∧ my13Half 14 = 21 ∧ my13Half 21 = 14 ∧
      my13RowsOfMass 7 = (GSTOmegaEvent.neither, GSTOmegaEvent.create) ∧
      my13RowsOfMass 14 = (GSTOmegaEvent.create, GSTOmegaEvent.neither) ∧
      my13RowsOfMass 21 = (GSTOmegaEvent.destroy, GSTOmegaEvent.neither) ∧
      my13RowsOfMass 28 = (GSTOmegaEvent.neither, GSTOmegaEvent.destroy) := by decide

/-- NEW. **THE HALF-CYCLE EXCHANGES THE SHEETS.** On the proper 7-multiple orbit the half-cycle
`m ↦ −6m (mod 35)` is an involution whose image rows are the cardinal mirrors of the rows, row by row:
CREATE-carrying masses `7, 14` go to DESTROY-carrying masses `28, 21` and back. -/
theorem my13_half_mirrors_rows (m : Nat) (hm : m < 36)
    (h : my13ProperAltMinus (my13CellOfMass m).1 (my13CellOfMass m).2) :
    my13RowsOfMass (my13Half m) = ((my13RowsOfMass m).1.mirror, (my13RowsOfMass m).2.mirror) ∧
      my13Half (my13Half m) = m ∧
      (my13BIG2 (my13CellOfMass m).2 ↔ my13Half m = 7 ∨ my13Half m = 14) := by
  have hmass : (my13CellOfMass m).1 + 4 * (my13CellOfMass m).2 = m := my13_cell_of_mass m
  unfold my13ProperAltMinus at h
  rw [hmass] at h
  rcases my13_proper_seven_values m (by omega) h.1 h.2 with h | h | h | h <;> subst h <;>
    unfold my13BIG2 <;> decide

/-- NEW (PB's signed mirror × the half-cycle). The rows of the half-cycle image of a proper 7-multiple cell are
PB's signed mirror cells `pbMirrorCell` of the rows of the cell: on this orbit the mass half-cycle IS the
cardinal mirror of PB (`pbMirrorCell_event`) at both rows. -/
theorem my13_half_is_signed_mirror (m : Nat) (hm : m < 36)
    (h : my13ProperAltMinus (my13CellOfMass m).1 (my13CellOfMass m).2) :
    my13RowsOfMass (my13Half m) =
      (gstOmegaEventOfState (pbMirrorCell (my13CellState (my13CellOfMass m).1 ((my13CellOfMass m).2 % 3))),
       gstOmegaEventOfState (pbMirrorCell (my13CellState
         (gstCellNextCarryV2S (my13CellOfMass m).1 ((my13CellOfMass m).2 % 3)) ((my13CellOfMass m).2 / 3)))) := by
  have hrows := (my13_half_mirrors_rows m hm h).1
  have hd : (my13CellOfMass m).2 < 9 := by unfold my13CellOfMass at *; omega
  have hd0 : (my13CellState (my13CellOfMass m).1 ((my13CellOfMass m).2 % 3)).parentDigit < 3 := by
    show (my13CellOfMass m).2 % 3 < 3
    omega
  have hd1 : (my13CellState (gstCellNextCarryV2S (my13CellOfMass m).1 ((my13CellOfMass m).2 % 3))
      ((my13CellOfMass m).2 / 3)).parentDigit < 3 := by
    show (my13CellOfMass m).2 / 3 < 3
    omega
  rw [hrows]
  unfold my13RowsOfMass my13Rows my13CellEvent
  rw [pbMirrorCell_event _ hd0, pbMirrorCell_event _ hd1]

/-- NEW. **THE MASS-35 INTERSECTION ON THE CELL** (DI:222). A nonzero cell that is in the factor-7 sector AND in
the factor-5 sector has mass `35 = 6² − 1`, i.e. is the state `(C, w) = (3, 8)` (carry `3`, rows `22`). -/
theorem my13_intersection_cell (C w : Nat) (hC : C < 4) (hw : w < 9)
    (h7 : my13AltMinus C w) (h5 : my13PhaseAligned C w) (hn : C + 4 * w ≠ 0) :
    C + 4 * w = 35 ∧ C = 3 ∧ w = 8 := by
  unfold my13AltMinus at h7
  unfold my13PhaseAligned at h5
  omega

/-- NEW. Mass `35` is the two-row SURVIVE state: `(3, 8)` has rows `(3, 2)`, `(3, 2)`, both of cell mass `11`
(ET L13020). -/
theorem my13_mass35_rows : my13Rows 3 8 = (GSTOmegaEvent.survive, GSTOmegaEvent.survive) := by
  have h1 : my13CellEvent 3 (8 % 3) = GSTOmegaEvent.survive :=
    (my13_cell_survive_iff 3 (8 % 3) (by decide) (by decide)).2 (by decide)
  have h2 : gstCellNextCarryV2S 3 (8 % 3) = 3 := by decide
  unfold my13Rows
  rw [h2]
  rw [Prod.mk.injEq]
  exact ⟨h1, h1⟩

/-- NEW (S2 law 1 × ET L13020). Mass `35` is mirror-fixed SURVIVE at both rows: each row is ACTIVE and fixed
by the cardinal mirror. -/
theorem my13_mass35_mirror_fixed :
    (my13CellEvent 3 2).Active ∧ (my13CellEvent 3 2).mirror = my13CellEvent 3 2 := by
  have h := (gst_mirror_fixed_event_is_survive_mass_cellV2S (my13CellState 3 2) (by decide) (by decide)
    (my13_cell_output 3 2)).2 (Or.inr (by decide))
  exact h

/-- NEW. Converse: a two-row SURVIVE state has mass `35` (ET L13020 at both rows). -/
theorem my13_survive_rows_mass (C w : Nat) (hC : C < 4) (hw : w < 9)
    (h : my13Rows C w = (GSTOmegaEvent.survive, GSTOmegaEvent.survive)) :
    C + 4 * w = 35 := by
  have h1 : my13CellEvent C (w % 3) = GSTOmegaEvent.survive := congrArg Prod.fst h
  have h2 : my13CellEvent (gstCellNextCarryV2S C (w % 3)) (w / 3) = GSTOmegaEvent.survive :=
    congrArg Prod.snd h
  have hd1 : w % 3 < 3 := by omega
  have hd2 : w / 3 < 3 := by omega
  have hC1 : gstCellNextCarryV2S C (w % 3) < 4 := by unfold gstCellNextCarryV2S; omega
  have e1 : w % 3 = 2 := ((gst_omega_event_survive_iff_raw (my13CellState C (w % 3))).mp h1).1
  have e2 : w / 3 = 2 := ((gst_omega_event_survive_iff_raw (my13CellState _ (w / 3))).mp h2).1
  have m1 := (my13_cell_survive_iff C (w % 3) hC hd1).1 h1
  have m2 := (my13_cell_survive_iff _ (w / 3) hC1 hd2).1 h2
  unfold gstCellMassV2S at m1 m2
  unfold gstCellNextCarryV2S at m2
  omega

/-- NEW. **THE MASS-35 INTERSECTION ON THE PHYSICAL GRAPH**, both directions. For the two-row block of the
exact energy `R` at rows `p, p+1`: the block is a nonzero member of both sectors (factor 7 AND factor 5) iff
it is the fixed SURVIVE block: mass `35`, carry `3`, both digits `2`, both rows SURVIVE (and mirror-fixed). -/
theorem my13_intersection_physical (R p : Nat) :
    (my13Mass R p % 7 = 0 ∧ my13Mass R p % 5 = 0 ∧ my13Mass R p ≠ 0) ↔
      (my13Mass R p = 35 ∧ gstCarryS R p = 3 ∧ gstDigitS R p = 2 ∧ gstDigitS R (p + 1) = 2 ∧
        pbRowEvent R p = GSTOmegaEvent.survive ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.survive) := by
  have hC := gst_carryS_lt_four_allS R p
  have hw : my13Block R p < 9 := my13Block_lt_nine R p
  have hd0 := gst_digitS_lt_three_allS R p
  have hd1 := gst_digitS_lt_three_allS R (p + 1)
  have hrows := my13_block_rows R p
  obtain ⟨e1, e2, _⟩ := hrows
  unfold my13Mass
  constructor
  · intro ⟨h7, h5, hn⟩
    obtain ⟨hm, h3, h8⟩ := my13_intersection_cell (gstCarryS R p) (my13Block R p) hC hw h7 h5 hn
    have hr : my13Rows (gstCarryS R p) (my13Block R p) = (GSTOmegaEvent.survive, GSTOmegaEvent.survive) := by
      rw [h3, h8]; exact my13_mass35_rows
    refine ⟨hm, h3, ?_, ?_, ?_, ?_⟩
    · unfold my13Block at h8; omega
    · unfold my13Block at h8; omega
    · rw [e1, hr]
    · rw [e2, hr]
  · intro ⟨hm, h3, d0, d1, s1, s2⟩
    have f1 : (my13Rows (gstCarryS R p) (my13Block R p)).1 = GSTOmegaEvent.survive := e1.symm.trans s1
    have f2 : (my13Rows (gstCarryS R p) (my13Block R p)).2 = GSTOmegaEvent.survive := e2.symm.trans s2
    have hr : my13Rows (gstCarryS R p) (my13Block R p) = (GSTOmegaEvent.survive, GSTOmegaEvent.survive) :=
      by rw [Prod.mk.injEq]; exact ⟨f1, f2⟩
    have hmass : gstCarryS R p + 4 * my13Block R p = 35 :=
      my13_survive_rows_mass (gstCarryS R p) (my13Block R p) hC hw hr
    omega

/-- The operational contract of Boss's steps 3-4 (DI:219-220): the block carrying the packet is in the
factor-7 sector (step 3) AND phase-aligned (step 4) and nonzero. -/
def my13Contract (R p : Nat) : Prop := my13Mass R p % 7 = 0 ∧ my13Mass R p % 5 = 0 ∧ my13Mass R p ≠ 0

/-- The fixed SURVIVE block: both physical rows are SURVIVE. -/
def my13FixedSurvive (R p : Nat) : Prop :=
  pbRowEvent R p = GSTOmegaEvent.survive ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.survive

/-- NEW. **The contract is equivalent to the conclusion.** Boss's steps 3 and 4, taken together for one
physical block, hold exactly when that block is the fixed SURVIVE block (step 6). -/
theorem my13_contract_iff (R p : Nat) : my13Contract R p ↔ my13FixedSurvive R p := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, s1, s2⟩ := (my13_intersection_physical R p).1 h
    exact ⟨s1, s2⟩
  · intro ⟨s1, s2⟩
    have hrows := my13_block_rows R p
    have f1 : (my13Rows (gstCarryS R p) (my13Block R p)).1 = GSTOmegaEvent.survive :=
      hrows.1.symm.trans s1
    have f2 : (my13Rows (gstCarryS R p) (my13Block R p)).2 = GSTOmegaEvent.survive :=
      hrows.2.1.symm.trans s2
    have hr : my13Rows (gstCarryS R p) (my13Block R p) = (GSTOmegaEvent.survive, GSTOmegaEvent.survive) :=
      by rw [Prod.mk.injEq]; exact ⟨f1, f2⟩
    have hm : gstCarryS R p + 4 * my13Block R p = 35 :=
      my13_survive_rows_mass (gstCarryS R p) (my13Block R p) (gst_carryS_lt_four_allS R p) (my13Block_lt_nine R p) hr
    show my13Mass R p % 7 = 0 ∧ my13Mass R p % 5 = 0 ∧ my13Mass R p ≠ 0
    unfold my13Mass
    omega

/-- NEW. **Proper ALT− and phase alignment exclude each other** (the trap): a proper 7-multiple block is never
phase-aligned, because the half-cycle moves every proper 7-multiple (`my13_half_moves_seven`). -/
theorem my13_proper_not_aligned (R p : Nat) (h7 : my13Mass R p % 7 = 0) (hp : my13Mass R p % 35 ≠ 0) :
    my13Mass R p % 5 ≠ 0 := by
  intro h5
  apply hp
  have h := (my13_intersection_physical R p).1 ⟨h7, h5, by omega⟩
  omega

/-! ## 6. The SURVIVE injection: the immediate BIG2 child of a SURVIVE row -/

/-- NEW (PF `op114_pf_cell_vertical` × ET L13020). **A SURVIVE row hands on carry 2 or 3** (its cell is
`(0, 2)` or `(3, 2)`, of mass `8` or `11`). -/
theorem my13_survive_injects (R p : Nat) (h : pbRowEvent R p = GSTOmegaEvent.survive) :
    gstCarryS R (p + 1) = 2 ∨ gstCarryS R (p + 1) = 3 := by
  have hC := gst_carryS_lt_four_allS R p
  have hd := gst_digitS_lt_three_allS R p
  have hs : my13CellEvent (gstCarryS R p) (gstDigitS R p) = GSTOmegaEvent.survive := by
    rw [← my13_row_event]; exact h
  have hm := (my13_cell_survive_iff _ _ hC hd).1 hs
  have hd2 : gstDigitS R p = 2 := ((gst_omega_event_survive_iff_raw (my13CellState _ _)).mp hs).1
  unfold gstCellMassV2S at hm
  have hv : gstCarryS R (p + 1) = (gstCarryS R p + 4 * gstDigitS R p) / 3 := op114_pf_cell_vertical R p
  omega

/-- NEW. The two physical rows `p, p+1` of `R` are both SURVIVE: their block has mass `35` and lies in both sectors. -/
theorem my13_survive_pair_rows (R p : Nat)
    (hs : pbRowEvent R p = GSTOmegaEvent.survive ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.survive) :
    my13Mass R p = 35 ∧ my13Mass R p % 7 = 0 ∧ my13Mass R p % 5 = 0 := by
  have hrows := my13_block_rows R p
  have f1 : (my13Rows (gstCarryS R p) (my13Block R p)).1 = GSTOmegaEvent.survive := hrows.1.symm.trans hs.1
  have f2 : (my13Rows (gstCarryS R p) (my13Block R p)).2 = GSTOmegaEvent.survive := hrows.2.1.symm.trans hs.2
  have hr : my13Rows (gstCarryS R p) (my13Block R p) = (GSTOmegaEvent.survive, GSTOmegaEvent.survive) := by
    rw [Prod.mk.injEq]; exact ⟨f1, f2⟩
  have hm : gstCarryS R p + 4 * my13Block R p = 35 :=
    my13_survive_rows_mass _ _ (gst_carryS_lt_four_allS R p) (my13Block_lt_nine R p) hr
  unfold my13Mass my13Block at hm ⊢
  omega

/-- NEW. The factor-7 membership of a two-row SURVIVE block. -/
theorem my13_survive_pair_seven (R p : Nat)
    (hs : pbRowEvent R p = GSTOmegaEvent.survive ∧ pbRowEvent R (p + 1) = GSTOmegaEvent.survive) :
    my13Mass R p % 7 = 0 := (my13_survive_pair_rows R p hs).2.1

/-- NEW. **THE BIG2 CHILD OF A SURVIVE ROW IS NEVER PROPER ALT−** (Boss's step 3 refuted for the immediate
child packet). If row `p` of `R` is SURVIVE and the next block (rows `p+1, p+2`) carries a digit two, then
that block lies in the factor-7 sector iff it has mass `35`, i.e. iff both its rows are SURVIVE; its mass is
none of `7, 14, 21, 28`. -/
theorem my13_injected_big2 (R p : Nat) (h : pbRowEvent R p = GSTOmegaEvent.survive)
    (hbig : my13BIG2 (my13Block R (p + 1))) :
    (my13Mass R (p + 1) % 7 = 0 ↔ my13Mass R (p + 1) = 35) ∧
      my13Mass R (p + 1) ≠ 7 ∧ my13Mass R (p + 1) ≠ 14 ∧ my13Mass R (p + 1) ≠ 21 ∧ my13Mass R (p + 1) ≠ 28 ∧
      (my13Mass R (p + 1) % 7 = 0 ↔
        pbRowEvent R (p + 1) = GSTOmegaEvent.survive ∧ pbRowEvent R (p + 2) = GSTOmegaEvent.survive) := by
  have hc := my13_survive_injects R p h
  have hw : my13Block R (p + 1) < 9 := my13Block_lt_nine R (p + 1)
  have hcore : my13Mass R (p + 1) % 7 = 0 ↔ my13Mass R (p + 1) = 35 := by
    unfold my13BIG2 at hbig
    unfold my13Mass
    rcases hbig with hb | hb <;> omega
  refine ⟨hcore, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcon
    have h7 : my13Mass R (p + 1) % 7 = 0 := by omega
    have h35 := hcore.1 h7
    omega
  · intro hcon
    have h7 : my13Mass R (p + 1) % 7 = 0 := by omega
    have h35 := hcore.1 h7
    omega
  · intro hcon
    have h7 : my13Mass R (p + 1) % 7 = 0 := by omega
    have h35 := hcore.1 h7
    omega
  · intro hcon
    have h7 : my13Mass R (p + 1) % 7 = 0 := by omega
    have h35 := hcore.1 h7
    omega
  · constructor
    · intro h7
      exact ((my13_intersection_physical R (p + 1)).1 ⟨h7, by omega, by omega⟩).2.2.2.2
    · intro hs
      exact my13_survive_pair_seven R (p + 1) hs

/-! ## 7. PB's signed sheets never meet the factor-7 sector -/

/-- RESTATEMENT of PB `pb_orbit_signed_sheets`. The sheets re-read: in a signed sheet the three worlds carry exactly one CREATE and one DESTROY and no
SURVIVE (PB `pb_orbit_signed_sheets`). -/
theorem my13_signed_sheets_restate (s a k : Nat)
    (hc : gstCarryS (4^(3^s * a)) (s + k + 1) % 3 ≠ 0) :
    (∃ t : Nat, t < 3 ∧ pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) ∧
      (∃ t : Nat, t < 3 ∧ pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) ∧
      (∀ t : Nat, t < 3 → pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) ≠ GSTOmegaEvent.survive) :=
  pb_orbit_signed_sheets s a k hc

/-- NEW (S2 law 3 `gst_mirror_moving_event_iff_create_or_destroy_massV2S`). An ACTIVE cell (CREATE or
DESTROY) has mass `2, 5, 9` or `10`: never a multiple of seven. The factor-7 sector is invisible at the
single-row scale; it first appears on the two-row cell. -/
theorem my13_active_cell_not_seven (X q : Nat)
    (hact : pbRowEvent X q = GSTOmegaEvent.create ∨ pbRowEvent X q = GSTOmegaEvent.destroy) :
    gstCellMassV2S (gstCarryS X q) (gstDigitS X q) % 7 ≠ 0 := by
  have hC : gstCarryS X q < 4 := gst_carryS_lt_four_allS _ _
  have hd : gstDigitS X q < 3 := gst_digitS_lt_three_allS _ _
  have he : gstOmegaEventOfState (pbCell X X q) = GSTOmegaEvent.create ∨
      gstOmegaEventOfState (pbCell X X q) = GSTOmegaEvent.destroy := hact
  have hact' : (gstOmegaEventOfState (pbCell X X q)).Active ∧
      (gstOmegaEventOfState (pbCell X X q)).mirror ≠ gstOmegaEventOfState (pbCell X X q) :=
    (gst_omega_active_nonfixed_iff_create_or_destroy _).2 he
  have hm := (gst_mirror_moving_event_iff_create_or_destroy_massV2S _ hC hd
    (gst_omega_parent_output_digit_eq_cell_outputV2S _)).1 hact'
  rw [pbCell_parentCarry, pbCell_parentDigit] at hm
  unfold gstCellMassV2S at hm ⊢
  rcases hm with h | h <;> rcases h with h | h <;> omega

/-- NEW (PB `pb_orbit_signed_sheets` × the active-cell law). In a signed sheet there is a CREATE world and a
DESTROY world, and every ACTIVE world has a cell mass outside the factor-7 sector. -/
theorem my13_signed_sheets_active_not_seven (s a k : Nat)
    (hc : gstCarryS (4^(3^s * a)) (s + k + 1) % 3 ≠ 0) :
    (∃ t : Nat, t < 3 ∧ pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create ∧
        gstCellMassV2S (gstCarryS (4^(3^s * (a + 3^k * t))) (s + k + 1))
            (gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1)) % 7 ≠ 0) ∧
      (∃ t : Nat, t < 3 ∧ pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy ∧
        gstCellMassV2S (gstCarryS (4^(3^s * (a + 3^k * t))) (s + k + 1))
            (gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1)) % 7 ≠ 0) := by
  obtain ⟨⟨tc, htc, hcreate⟩, ⟨td, htd, hdestroy⟩, _⟩ := pb_orbit_signed_sheets s a k hc
  exact ⟨⟨tc, htc, hcreate, my13_active_cell_not_seven _ _ (Or.inl hcreate)⟩,
    ⟨td, htd, hdestroy, my13_active_cell_not_seven _ _ (Or.inr hdestroy)⟩⟩

/-! ## 8. The canonical parent word on the cell: the exact coupling is modulo 9, not modulo 35 -/

/-- AUX. `4 < 3^(s+1)` for every `s ≥ 1`. -/
theorem my13_three_pow_gt_four (s : Nat) (hs : 1 ≤ s) : 4 < 3 ^ (s + 1) := by
  have hle : 2 ≤ s + 1 := by omega
  have h : 3 ^ 2 ≤ 3 ^ (s + 1) := Nat.pow_le_pow_right (show 0 < 3 by decide) hle
  rw [show (3 : Nat) ^ 2 = 9 by decide] at h
  omega

/-- AUX (from ET L5220). The power of a Navigation state is `1` modulo its cut (the decomposition L5220). -/
theorem my13_power_residue (s b : Nat) (hs : 1 ≤ s) : 4^(3^s * b) % 3^(s + 1) = 1 := by
  have h := gst_navigation_decomposition s b hs
  have h1 : 1 < 3 ^ (s + 1) := by
    have h := my13_three_pow_gt_four s hs
    omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

/-- NEW. **The first block of a Navigation word is entered from carry 0.** -/
theorem my13_power_carry_zero (s b : Nat) (hs : 1 ≤ s) : gstCarryS (4^(3^s * b)) (s + 1) = 0 := by
  unfold gstCarryS
  rw [my13_power_residue s b hs]
  exact Nat.div_eq_of_lt (my13_three_pow_gt_four s hs)

/-- AUX (from ET L5220). The two-trit block of the power at rows `s+1, s+2` is the low base-nine block of the Navigation constant. -/
theorem my13_first_block (s b : Nat) (hs : 1 ≤ s) :
    my13Mass (4^(3^s * b)) (s + 1) = 4 * (gstNavigationConstant s b % 9) := by
  have hdiv : 4^(3^s * b) / 3^(s + 1) = gstNavigationConstant s b := rfl
  have hd1 : gstDigitS (4^(3^s * b)) (s + 1) = gstNavigationConstant s b % 3 := by
    unfold gstDigitS; rw [hdiv]
  have hd2 : gstDigitS (4^(3^s * b)) (s + 1 + 1) = gstNavigationConstant s b / 3 % 3 := by
    unfold gstDigitS
    rw [← hdiv, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hc := my13_power_carry_zero s b hs
  have hn1 : gstNavigationConstant s b % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  have hn2 : gstNavigationConstant s b / 3 % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  unfold my13Mass my13Block
  rw [hc, hd1, hd2]
  omega

/-- NEW (ET L500 `cascade_universal_mod9` × L424 `c_mod9`). The low base-nine block of a Navigation constant
with `3 ∤ b` is `7b (mod 9)`: the bridge signature `c_s ≡ 7 (mod 9)` multiplies through the repunit. -/
theorem my13_nav_mod9 (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) :
    gstNavigationConstant s b % 9 = (7 * b) % 9 := by
  have h := cascade_universal_mod9 s b hs hb hb3
  have hpos : 0 < 3^(s + 1) := Nat.pow_pos (by decide : 0 < 3)
  have hsub : (4^(3^s * b) - 1) / 3^(s + 1) = gstNavigationConstant s b := by
    have hdec := gst_navigation_decomposition s b hs
    have h2 : 4^(3^s * b) - 1 = 3^(s + 1) * gstNavigationConstant s b := by omega
    rw [h2, Nat.mul_div_cancel_left _ hpos]
  rw [hsub] at h
  rw [h, Nat.mul_mod b (c s) 9, c_mod9 s hs, Nat.mul_mod 7 b 9, Nat.mod_eq_of_lt (by decide : 7 < 9),
    Nat.mul_comm 7 (b % 9)]

/-- NEW. **The first block of the parent word** `4^(3^s b)` (rows `s+1, s+2`), `3 ∤ b`: entered from carry
zero, with block `7b (mod 9)`. -/
theorem my13_first_block_mass (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) :
    my13Mass (4^(3^s * b)) (s + 1) = 4 * ((7 * b) % 9) := by
  rw [my13_first_block s b hs, my13_nav_mod9 s b hs hb hb3]

/-- NEW. The first block of the parent word is proper ALT− exactly for `b ≡ 1 (mod 9)`. -/
theorem my13_first_block_seven (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) :
    my13Mass (4^(3^s * b)) (s + 1) % 7 = 0 ↔ b % 9 = 1 := by
  have h := my13_first_block_mass s b hs hb hb3
  have hmul : (7 * b) % 9 = (7 * (b % 9)) % 9 := by
    rw [Nat.mul_mod 7 b 9, Nat.mod_eq_of_lt (by decide : 7 < 9)]
  rw [h, hmul]
  have hlt : b % 9 < 9 := Nat.mod_lt b (by decide : 0 < 9)
  omega

/-- NEW. For `b ≡ 1 (mod 9)` the first block of the parent word is the DESTROY-side state `(0, 7)` of ALT−
cycle A (mass `28`, rows NEITHER, DESTROY): the power has a digit two at row `s + 2` that the ×4 step
removes. The half-cycle carries the block to the CREATE-side state `(3, 1)`, mass `7`. -/
theorem my13_first_block_destroy (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) (h9 : b % 9 = 1) :
    my13Mass (4^(3^s * b)) (s + 1) = 28 ∧ gstCarryS (4^(3^s * b)) (s + 1) = 0 ∧
      my13Block (4^(3^s * b)) (s + 1) = 7 ∧
      pbRowEvent (4^(3^s * b)) (s + 1) = GSTOmegaEvent.neither ∧
      pbRowEvent (4^(3^s * b)) (s + 1 + 1) = GSTOmegaEvent.destroy ∧ my13Half 28 = 7 := by
  have h := my13_first_block_mass s b hs hb hb3
  have h7 : (7 * b) % 9 = 7 := by
    rw [Nat.mul_mod 7 b 9, Nat.mod_eq_of_lt (by decide : 7 < 9), ← Nat.mod_mod b 9, h9]
  have hm : my13Mass (4^(3^s * b)) (s + 1) = 28 := by rw [h, h7]
  have hc := my13_power_carry_zero s b hs
  have hC := gst_carryS_lt_four_allS (4^(3^s * b)) (s + 1)
  have hw : my13Block (4^(3^s * b)) (s + 1) < 9 := my13Block_lt_nine _ _
  have hb7 : my13Block (4^(3^s * b)) (s + 1) = 7 := by
    unfold my13Mass at hm; rw [hc] at hm; omega
  have hprop : my13ProperAltMinus (gstCarryS (4^(3^s * b)) (s + 1)) (my13Block (4^(3^s * b)) (s + 1)) := by
    unfold my13ProperAltMinus
    have hm' : gstCarryS (4^(3^s * b)) (s + 1) + 4 * my13Block (4^(3^s * b)) (s + 1) = 28 := by
      unfold my13Mass at hm; exact hm
    omega
  have htrap := (my13_trap_physical (4^(3^s * b)) (s + 1) hC hw hprop).2.1 (by
    unfold my13BIG2; rw [hb7]; decide)
  have e1 := (my13_block_rows (4^(3^s * b)) (s + 1)).1
  rw [hc, hb7] at e1
  have e1' : pbRowEvent (4^(3^s * b)) (s + 1) = GSTOmegaEvent.neither := by
    rw [e1]; decide
  rcases htrap with ⟨n, d⟩ | ⟨n, d⟩
  · rw [hb7, hc]; exact ⟨hm, rfl, rfl, n, d, my13_sheets_and_rows.2.1⟩
  · rw [e1'] at n; exact GSTOmegaEvent.noConfusion n

/-- NEW. **THE COUPLING COUNTEREXAMPLE.** The mod-35 phase quotient does NOT read the physical block: for
`b = 7` the Navigation constant is a proper 7-multiple residue (`Nav(s,7) ≡ c_s (mod 35)`, `7 ∣ c_s`,
`35 ∤ Nav`), while the first physical block of `4^(3^s · 7)` has mass `16`, not a multiple of seven. -/
theorem my13_coupling_counterexample (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 7 % 35 = c s % 35 ∧ c s % 7 = 0 ∧ (c s) % 35 ≠ 0 ∧
      my13Mass (4^(3^s * 7)) (s + 1) = 16 := by
  have h7 : 7 = 2 * 3 + 1 := by decide
  have hn : gstNavigationConstant s 7 % 35 = c s % 35 := by
    have h := (my13_nav_classification s hs 3).2
    rw [h7]
    exact h
  have hd := my13_seven_dvd_c s hs
  have hres := my13_c_residues s hs
  have hb := my13_first_block_mass s 7 hs (by decide) (by decide)
  have hx : (7 * 7) % 9 = 4 := by decide
  rw [hx] at hb
  exact ⟨hn, hd, by omega, hb⟩

/-! ## 9. The sectors on the canonical tower: the corrected intersection -/

/-- NEW. The Navigation constants are nondecreasing in their origin (the recurrence L5378 at cut zero). -/
theorem my13_nav_mono (s b n : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s b ≤ gstNavigationConstant s (b + n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hstep : gstNavigationConstant s (b + (k + 1)) = c s + 4 ^ (3 ^ s) * gstNavigationConstant s (b + k) := by
      rw [show b + (k + 1) = 1 + (b + k) from by omega]
      exact my13_nav_step_exact s (b + k) hs
    rw [hstep]
    have hA : 0 < 4 ^ (3 ^ s) := Nat.pow_pos (by decide : 0 < 4)
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_left _ hA) (Nat.le_add_left _ _))

/-- NEW. `Nav(s,2) ≥ 4^(3^s)`: the even-origin constants with origin `≥ 2` exceed every mass of the cell. -/
theorem my13_nav_two_ge (s : Nat) (hs : 1 ≤ s) : 4 ^ (3 ^ s) ≤ gstNavigationConstant s 2 := by
  have h : gstNavigationConstant s (1 + 1) = c s + 4 ^ (3 ^ s) * gstNavigationConstant s 1 := my13_nav_step_exact s 1 hs
  rw [gstNavigationConstant_one s hs] at h
  have h2 : 1 + 1 = 2 := by decide
  rw [h2] at h
  have hc1 : 1 ≤ c s := by
    have h3 := c_mod3 s hs
    omega
  have hprod : 4 ^ (3 ^ s) ≤ 4 ^ (3 ^ s) * c s := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- NEW. **The corrected intersection on the tower.** The odd-origin constants are proper ALT− (factor 7, no
factor 5); the even-origin constants with origin `≥ 2` are in BOTH sectors (`35 | Nav(s, 2r)`) and are
larger than `35`: on the tower the intersection of the two sectors is an infinite class, not "mass 35". -/
theorem my13_tower_sectors (s r : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (2 * r + 1) % 7 = 0 ∧ gstNavigationConstant s (2 * r + 1) % 5 ≠ 0 ∧
      gstNavigationConstant s (2 * r) % 7 = 0 ∧ gstNavigationConstant s (2 * r) % 5 = 0 := by
  have hodd := (my13_nav_classification s hs r).2
  have heven := (my13_nav_classification s hs r).1
  have hres := my13_c_residues s hs
  omega

/-- NEW. **On the tower the intersection is not mass 35**: `35 | Nav(s, 2r)` and `Nav(s, 2r) > 35` for `r ≥ 1`. -/
theorem my13_tower_intersection_not_35 (s r : Nat) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    gstNavigationConstant s (2 * r) % 7 = 0 ∧ gstNavigationConstant s (2 * r) % 5 = 0 ∧
      gstNavigationConstant s (2 * r) > 35 := by
  obtain ⟨h7, h5, _, _⟩ := my13_tower_sectors s r hs
  have h2 : 2 * r = 2 + (2 * r - 2) := by omega
  have hle : gstNavigationConstant s 2 ≤ gstNavigationConstant s (2 * r) := by
    rw [h2]; exact my13_nav_mono s 2 (2 * r - 2) hs
  have hge := my13_nav_two_ge s hs
  have hA : 35 < 4 ^ (3 ^ s) := by
    have h1 : 3 ^ 1 ≤ 3 ^ s := @Nat.pow_le_pow_right 3 (show 0 < 3 by decide) 1 s (show 1 ≤ s by omega)
    rw [Nat.pow_one] at h1
    have h : 4 ^ 3 ≤ 4 ^ (3 ^ s) := @Nat.pow_le_pow_right 4 (show 0 < 4 by decide) 3 (3 ^ s) h1
    rw [show (4 : Nat) ^ 3 = 64 by decide] at h
    omega
  omega

/-- NEW. **The parent residue never lies in the factor-7 sector**: `H ≡ 23 (mod 35)` for an odd child and
`H ≡ 12 (c_s − 1) (mod 35) ∈ {2, 16, 9, 30}` for an even child; none of these is a multiple of seven. -/
theorem my13_H_never_seven (s n : Nat) (hs : 1 ≤ s) : my13H s n % 7 ≠ 0 := by
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * r ∨ n = 2 * r + 1 := ⟨n / 2, by omega⟩
  rcases hr with h | h
  · subst h
    have hres := my13_c_residues s hs
    have he := my13_H_even s r hs
    omega
  · subst h
    have ho := my13_H_odd s r hs
    omega

/-- The sectors of the canonical tower as one typed object (the correction of DI:221-222 at the tower level). -/
structure my13TowerSectors (s : Nat) : Prop where
  oddSeven : ∀ r, gstNavigationConstant s (2 * r + 1) % 7 = 0
  oddNotFive : ∀ r, gstNavigationConstant s (2 * r + 1) % 5 ≠ 0
  evenSeven : ∀ r, gstNavigationConstant s (2 * r) % 7 = 0
  evenFive : ∀ r, gstNavigationConstant s (2 * r) % 5 = 0
  evenNot35 : ∀ r, 1 ≤ r → gstNavigationConstant s (2 * r) > 35
  HnotSeven : ∀ n, my13H s n % 7 ≠ 0
  firstBlock : ∀ b, 1 ≤ b → b % 3 ≠ 0 → my13Mass (4^(3^s * b)) (s + 1) = 4 * ((7 * b) % 9)
  firstSeven : ∀ b, 1 ≤ b → b % 3 ≠ 0 → (my13Mass (4^(3^s * b)) (s + 1) % 7 = 0 ↔ b % 9 = 1)

/-- NEW. The tower sectors exist at every level `s ≥ 1`. -/
theorem my13_tower_sectors_obj (s : Nat) (hs : 1 ≤ s) : my13TowerSectors s where
  oddSeven := fun r => ((my13_tower_sectors s r hs).1)
  oddNotFive := fun r => ((my13_tower_sectors s r hs).2.1)
  evenSeven := fun r => ((my13_tower_sectors s r hs).2.2.1)
  evenFive := fun r => ((my13_tower_sectors s r hs).2.2.2)
  evenNot35 := fun r hr => (my13_tower_intersection_not_35 s r hs hr).2.2
  HnotSeven := fun n => my13_H_never_seven s n hs
  firstBlock := fun b hb hb3 => my13_first_block_mass s b hs hb hb3
  firstSeven := fun b hb hb3 => my13_first_block_seven s b hs hb hb3

/-- NEW. **THE LEDGER OF BOSS'S STEPS 3-6 ON ONE PHYSICAL BLOCK** (DI:219-222), as an equivalence. For the
two-row block of the exact energy `R` at rows `p, p+1` the following are equivalent:
(i) the block is in the factor-7 sector and nonzero (step 3);
(ii) the block is in the factor-7 sector AND phase-aligned and nonzero (steps 3 and 4);
(iii) the block is the fixed SURVIVE block (step 6);
and each of them is incompatible with proper ALT− (the CREATE/DESTROY-only orbit) unless the block is the
mass-35 state. -/
theorem my13_ledger (R p : Nat) (hbig : my13BIG2 (my13Block R p))
    (hinj : gstCarryS R p = 2 ∨ gstCarryS R p = 3) :
    (my13Mass R p % 7 = 0 ∧ my13Mass R p ≠ 0) ↔ my13Contract R p ∧ ¬ my13ProperAltMinus (gstCarryS R p) (my13Block R p) ∧
      my13FixedSurvive R p := by
  have hw : my13Block R p < 9 := my13Block_lt_nine R p
  have hcore : my13Mass R p % 7 = 0 ↔ my13Mass R p = 35 := by
    unfold my13BIG2 at hbig
    unfold my13Mass
    rcases hbig with hb | hb <;> rcases hinj with hc | hc <;> omega
  constructor
  · intro ⟨h7, hn⟩
    have h35 := hcore.1 h7
    have hc : my13Contract R p := ⟨h7, by omega, hn⟩
    have hnp : ¬ my13ProperAltMinus (gstCarryS R p) (my13Block R p) := by
      intro hprop
      unfold my13ProperAltMinus at hprop
      unfold my13Mass at h35
      omega
    exact ⟨hc, hnp, (my13_contract_iff R p).1 hc⟩
  · intro ⟨hc, _, hs⟩
    exact ⟨hc.1, hc.2.2⟩

/-! ## 10. Realizations: the trap states occur in powers of four (closed numerals) -/

/-- NEW (kernel `decide` on closed numerals, largest power `4^8`). The five states of the trap are realized by
physical rows of powers of four: the DESTROY-side states `(0,7)` (`4^2`, row 0) and `(1,5)` (`4^2`, row 1),
the CREATE-side states `(3,1)` (`4^2`, row 2) and `(2,3)` (`4^5`, row 4), and the fixed SURVIVE state
`(3,8)` (`4^8 = 65536`, row 6). -/
theorem my13_realizations :
    (gstCarryS (4^2) 0 = 0 ∧ my13Block (4^2) 0 = 7 ∧ pbRowEvent (4^2) 0 = GSTOmegaEvent.neither ∧
      pbRowEvent (4^2) 1 = GSTOmegaEvent.destroy) ∧
    (gstCarryS (4^2) 1 = 1 ∧ my13Block (4^2) 1 = 5 ∧ pbRowEvent (4^2) 1 = GSTOmegaEvent.destroy ∧
      pbRowEvent (4^2) (1 + 1) = GSTOmegaEvent.neither) ∧
    (gstCarryS (4^2) 2 = 3 ∧ my13Block (4^2) 2 = 1 ∧ pbRowEvent (4^2) 2 = GSTOmegaEvent.neither ∧
      pbRowEvent (4^2) (2 + 1) = GSTOmegaEvent.create) ∧
    (gstCarryS (4^5) 4 = 2 ∧ my13Block (4^5) 4 = 3 ∧ pbRowEvent (4^5) 4 = GSTOmegaEvent.create ∧
      pbRowEvent (4^5) (4 + 1) = GSTOmegaEvent.neither) ∧
    (gstCarryS (4^8) 6 = 3 ∧ my13Block (4^8) 6 = 8 ∧ my13Mass (4^8) 6 = 35 ∧
      pbRowEvent (4^8) 6 = GSTOmegaEvent.survive ∧ pbRowEvent (4^8) (6 + 1) = GSTOmegaEvent.survive) := by
  decide

/-- NEW. The fixed SURVIVE block occurs in a power of four: `4^8 = 65536` has rows `6, 7` equal to `2, 2`
with carry `3`; its block lies in both sectors and is mirror-fixed SURVIVE at both rows. -/
theorem my13_realize_35_power : my13Contract (4^8) 6 ∧ my13FixedSurvive (4^8) 6 := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, hm, s6, s7⟩⟩ := my13_realizations
  exact ⟨⟨by rw [hm], by rw [hm], by rw [hm]; decide⟩, ⟨s6, s7⟩⟩

#print axioms my13_half_is_minus_six
#print axioms my13_half_is_three_rotations
#print axioms my13_half_involution
#print axioms my13_half_fixed_iff_five
#print axioms my13_half_moves_seven
#print axioms my13_intersection_is_35
#print axioms my13_half_exchanges_sheets
#print axioms my13Block_lt_nine
#print axioms my13Mass_le_35
#print axioms my13_output_block
#print axioms my13_two_row
#print axioms my13_carry_transducer
#print axioms my13_recoordinate_mass
#print axioms my13_three_recoordinates_are_half_cycle
#print axioms my13_A_mod35_succ
#print axioms my13_A_mod35
#print axioms my13_square
#print axioms my13_cube_factor
#print axioms my13_c_cancel
#print axioms my13_c_step_exact
#print axioms my13_c_step
#print axioms my13_c_one
#print axioms my13_cycle_chain
#print axioms my13_step_order_four
#print axioms my13_c_residues
#print axioms my13_c_period
#print axioms my13_c_period_add
#print axioms my13_c_closed
#print axioms my13_seven_dvd_c
#print axioms my13_nav_step_exact
#print axioms my13_mul_congr
#print axioms my13_add_congr
#print axioms my13_mul_mod29
#print axioms my13_nav_step
#print axioms my13_nav_pair
#print axioms my13_nav_classification
#print axioms my13_seven_dvd_nav
#print axioms my13_five_dvd_nav_iff_even
#print axioms my13_parent_exact
#print axioms my13_parent_mod35
#print axioms my13_parent_odd
#print axioms my13_parent_even
#print axioms my13_parent_is_one_three_H
#print axioms my13_H_eq
#print axioms my13_H_odd
#print axioms my13_H_even
#print axioms my13_H_even_residues
#print axioms my13_phase35
#print axioms my13_crt_nav_two
#print axioms my13_cell_output
#print axioms my13_event_of_state
#print axioms my13_row_event
#print axioms my13_row_event_congr
#print axioms my13_cell_survive_iff
#print axioms my13_cell_create_iff
#print axioms my13_cell_destroy_iff
#print axioms my13_block_rows
#print axioms my13_cell_of_mass
#print axioms my13_rot_mass
#print axioms my13_rot_legal
#print axioms my13_proper_seven_values
#print axioms my13_trap_states
#print axioms my13_trap_cell
#print axioms my13_trap_physical
#print axioms my13_sheets_and_rows
#print axioms my13_half_mirrors_rows
#print axioms my13_half_is_signed_mirror
#print axioms my13_intersection_cell
#print axioms my13_mass35_rows
#print axioms my13_mass35_mirror_fixed
#print axioms my13_survive_rows_mass
#print axioms my13_intersection_physical
#print axioms my13_contract_iff
#print axioms my13_proper_not_aligned
#print axioms my13_survive_injects
#print axioms my13_survive_pair_rows
#print axioms my13_survive_pair_seven
#print axioms my13_injected_big2
#print axioms my13_signed_sheets_restate
#print axioms my13_active_cell_not_seven
#print axioms my13_signed_sheets_active_not_seven
#print axioms my13_three_pow_gt_four
#print axioms my13_power_residue
#print axioms my13_power_carry_zero
#print axioms my13_first_block
#print axioms my13_nav_mod9
#print axioms my13_first_block_mass
#print axioms my13_first_block_seven
#print axioms my13_first_block_destroy
#print axioms my13_coupling_counterexample
#print axioms my13_nav_mono
#print axioms my13_nav_two_ge
#print axioms my13_tower_sectors
#print axioms my13_tower_intersection_not_35
#print axioms my13_H_never_seven
#print axioms my13_tower_sectors_obj
#print axioms my13_ledger
#print axioms my13_realizations
#print axioms my13_realize_35_power
