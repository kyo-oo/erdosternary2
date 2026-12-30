# PH — Division H: determinant laws on the cell and event lattices (Operation 114, wave 14)

Seat dir: operation-114/wave-14/PH/ (scripts/ p1..p4 exact-integer checks; harness/ gen_prelude.py + build.sh).
Deliverables (gst-new/): PHDivisionHDeterminantLaw.lean (23 theorems, 0 sorry/axiom/set_option), PROBESPH.lean.
Labels: VERIFIED (exact integers, range given), PROVED (Lean, kernel-checked composition), DEAD (refuted).

## 1. EXACT THEOREMS (repository names; new objects: `op114_ph_cellDet`, `op114_ph_rowDet`, `op114_ph_detSum`, `op114_ph_mirrorCarry/Digit/Det`)

Cell of R at row p := (carry4 R p, digit3 R p). Determinant of two cells as integer vectors (carry, digit):
`op114_ph_cellDet C d C' d' = C * d' - d * C'`. Row determinant `op114_ph_rowDet R p` = det of rows p, p+1.
Surplus `op114_ph_detSum R P` = sum of row determinants over rows 0..P-1. Quiet prefix 0..P: ∀ q ≤ P, digit3 R q ≠ 2.

- H-LAW 0 (integrality, all rows): `op114_ph_rowDet R p = C_p·d_{p+1} − d_p · gstCellNextCarryV2S C_p d_p` — the
  denominator 3 of the next carry cancels exactly (the quotient is the repository's Nat-valued next carry). PROVED.
- H-LAW 1 (quiet band): `op114_ph_rowDet R p = C_p·d_{p+1} − d_p ∈ {−1, 0, 1}` for p+1 ≤ P. PROVED.
- H-LAW 2 (move table decides it): det = 0 ↔ C_p·d_{p+1} = d_p;  det = 1 ↔ word (C_p,d_p,d_{p+1}) = 101;
  det = −1 ↔ d_p = 1 ∧ word ≠ 111. PROVED.
- H-LAW 3 (kernel): on the four-cell band, det(u,w) = 0 ↔ u = w ∨ u = (0,0) ∨ w = (0,0) (distinct band cells
  off the origin are unimodular pairs); on a quiet history det = 0 ↔ word ∈ {000, 100, 111}. PROVED.
- H-LAW 4 (surplus): quiet prefix with P ≥ 1: `detSum R P + d_0 + d_1 ≤ d_P ≤ 1`; hence −P ≤ detSum R P ≤ P.
  Power form (digit3 (4^K) 0 = 1): `detSum (4^K) P + d_1 ≤ d_P`, so detSum (4^K) P ≤ 0 (no surplus). PROVED.
- H-LAW 5 (exit row, first forbidden determinant): first digit two at row p+2: `rowDet R (p+1) = 2·d_p − d_{p+1}
  ∈ {−1,0,1,2}`;  = 2 ↔ exit cell (1,0) at row p+1; HappyCell at row p+2 ↔ det even (0 or 2);
  carry 1 at row p+2 (DESTROY species) ↔ det odd. PROVED.
- H-LAW 6 (mirror obstruction): for every x, `op114_ph_cellDet 2 0 x 2 = 4`. PROVED.
- H-LAW 7 (signed mirror on the band): for bits, mirror cell = (2C, C+d) — linear of determinant 2, doubling every
  band determinant; det(cell, mirror image) = C(C−d): 0 at (0,0), (0,1), (1,1) and 1 at (1,0). PROVED.

## 2. INGREDIENTS (lines)
PF: carry4_zero L49, cell_vertical L63, digit3_eq_direct L34, quiet_band L223, quiet_carry_is_previous_digit L245,
first_two_carry L290. Monolith: gstCellNextCarryV2S L13009, gstCellOutputV2S L13007, gstCellMassV2S L13005,
GSTOmegaState L6844, GSTOmegaEvent L8023, gstOmegaEventOfState L8033, mirror L8066, survive_iff_raw L8044.
Root: pow4_binary_initial_state (GSTFourPowerDirectAdditionCarry.lean L169). S2: create_iff_raw L26,
parent_output_digit_eq_cell_outputV2S L83. PB: pbMirrorCell L90, parentCarry L101, parentDigit L103, event L116.

## 3. DERIVATIONS
L1/L2: on the band C_{p+1} = d_p (PF L245) and d_p ≤ 1, so det = C_p d_{p+1} − d_p² = C_p d_{p+1} − d_p; 8 bit cases.
L3: 16 bit cases (4 cells); history kernel from L2 plus bit table.
L4: p = 0 term is −d_0 (C_0 = 0, C_1 = d_0); for p ≥ 1 the term is d_{p−1}d_{p+1} − d_p ≤ d_{p+1} − d_p; telescope.
L5: C_{p+2} = d_{p+1} (PF L290), C_{p+1} = d_p (PF L245), d_{p+2} = 2: det = 2d_p − d_{p+1}; parity = d_{p+1} = C_{p+2}.
L6: det((2,0),(x,2)) = 2·2 − 0·x.  L7: (C,d) ↦ ((3−C)%3, (C+4d)%3) = (2C, C+d) for bits.

## 4. MACHINE VERIFICATION
- Lean: harness PHDivisionHDeterminantLaw.harness.lean (core Lean 4.33.0-rc2, prelude HarnessPH with byte-exact
  definitions and 32 ingredient statements as stand-ins): 0 errors, 23 `#print axioms` lines; dependencies are only
  the ingredient theorems (stand-ins here; real in the lane) and propext/Classical.choice/Quot.sound.
  PROBESPH.lean: all ingredient `#check`s and rfl coincidences pass in the harness; the PH-law `#check`s need the lane.
- Exact integers (python3 -I, scripts/): p1: K ∈ [1,400], 801 quiet consecutive pairs of 4^K, det ∈ {−1,0,1}
  (448/261/92), sum ≤ P and sum ≤ 0 in all 400 cases (max sum 0, min −5). p3: all R ∈ [0, 19683]: 27280 quiet pairs
  (L1–L3), 8749 surplus cases (L4), 8236 exit cases (L5), 0 failures; K ≤ 300: 198 power-surplus cases, 0 failures.
  p4: target (2) checked for the repository mirror and for ALL 4 lifts of the cardinal mirror to the six active cells.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN CLAIMS
- Target (2) as posed ("det of a cell and its mirror image is 0 exactly for SURVIVE, ±1 for CREATE/DESTROY") is DEAD:
  with the repository's signed mirror cell (PB pbMirrorCell) the determinants are 4 at CREATE (2,0) [mass 2],
  −4 at DESTROY (1,2), 0 at CREATE (1,1) and DESTROY (2,2), 0 at SURVIVE (0,2), 6 at SURVIVE (3,2), and 0 at the
  inactive cells (0,0), (0,1), (3,0). Of the 4 lifts (2 CREATE↔DESTROY bijections × SURVIVE id/swap), 0 satisfy it.
  H-LAW 6 is the obstruction (PROVED). The kernel claims proved instead: H-LAW 3 and H-LAW 7.
- Target (4) "det-0 pairs are exactly the mirror-fixed pairs" fails on the band: the CREATE cell (1,1) is not
  mirror-fixed (image (2,2)) yet has det 0 against its image; the fixed band cells are the carry-zero cells.

## 6. WEAKEST REMAINING ASSUMPTION / OBSTRUCTION
The lane compile of the two gst-new files (Mathlib build) is not available in this sandbox; the harness checks the
composition proofs against byte-exact ingredient statements. The determinant laws are local to the cell lattice and
do not by themselves exclude quiet powers; they give exact bookkeeping (units, kernel, nonpositive surplus for
powers, exit parity) for any future determinant-based argument.

## 7. VERDICT: PARTIAL — targets (1), (3) proved with sharper bounds (sum ≤ 0 for powers), target (2) refuted
exactly, target (4) proved in its true form (kernel = equal cells and pairs through the origin).
