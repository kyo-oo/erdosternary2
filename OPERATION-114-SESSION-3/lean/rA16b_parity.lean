/-
rA16b_parity.lean — SELECTOR ROUND r16b — THE PARITY STAIRCASE OF THE MONOLITH IN CORE LEAN
(Operation 114, session 3; port of the repository's GSTParityStaircase.lean).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r4b_phi`, `r5b_order`,
`r6a_selector`, `r6c_cube`, `r7b_modpow`, `r8c_omegatail`, `r10b_rider`, `r9z_r10b_rider_lanes`,
`rA11a_ustar`, `rA13a_stream`, `rA14b_climbfamily`; every imported module sorts before this file).
No placeholders, no new axioms, no kernel-bypass tactics, no `exponentiation.threshold` option (the
kernel evaluations below form `4 ^ K` for K ≤ 174 and `e 4 = (4 ^ 81 − 1) / 3 ^ 5` only; the
digits of the higher members are read through the binary modular exponentiation `R7B.digitMod`,
and the residues `Lam L` through `R8C.e_mod_modPow`).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The monolith's `lteCoeff s` is the cascade unit `e s` of spine.lean (`R8C.lteCoeff_eq`), so the
monolith's `Lam L = lteCoeff (L − 1) % 3 ^ L` is `e (L − 1) % 3 ^ L`, the lane's `R11A.ustar L`
(`Lam_eq_ustar`, by `rfl`).  Integers are avoided: the monolith's `2 · e (s) · core ≡ −m'` is the
natural congruence `(2 * Lam L * core + m') % 3 ^ L = 0` of the monolith itself, which is level L of
R6A's thin lock `Thin 1 m'` (`pin_iff_core`, `pin_thin_solution`); the integer divisibility of the
monolith's `pin_thin_solution` is its `Thin` form.

Every definition of the monolith is ported verbatim (`Lam`, `trit3`, `wssSurvivor`,
`GenerationClean`, `allGenSurvivor`, `FirstFireAt`, `stairRow`, `c4Row`, `c7Row`).

Contents.
  Part 1 — the Λ-read: `Lam_eq_ustar`, `Lam_mod_three`, `Lam_stable` (the monolith's `Lam_stable`),
      `trit3_eq`, `trit_ustar`, `mul_pow_reduce_mod_three`, `lteCoeff_assembly` (the monolith's
      `lteCoeff_assembly`, with the floor `1 ≤ s`; REFUTED at s = 0).
  Part 2 — the trit dichotomy: `roof_zero`, `member_low`, `member_row_zero`, `member_row_succ`,
      `window_read`, `sheet_read`, `omega_trit_dichotomy` (the monolith's), `generationClean_iff`,
      `wssSurvivor_iff`, `allGenSurvivor_iff`, `doomed_lifts_die` (the monolith's).
  Part 3 — the two-class collapse: `digits_low_block`, `low_block_mod`, `residue_congr`,
      `two_class_collapse` (the monolith's), `add_cancel_mod`, `pins_survive_of_low_block`,
      `pins_survive_every_generation` (the monolith's).
  Part 4 — the Bézout pins and the rider cores: `pin_iff_core`, `pin_descend`, `pin_representative`,
      `two_mul_Lam_five`, `Lam_five`, `collapse_level5_slice` (the monolith's),
      `riderCore_five`, `pinned_class_iff`, `pinned_class_iff'`.
  Part 5 — the parity staircase: `StaircaseLaw` (the monolith's `parity_staircase_death_row`, a
      named hypothesis), `Lam_eq_cutModB`, `digits_class`, `firstFire_of_digitMod`, `fire_receipt`,
      the kernel receipts `pin_receipts` and `digit_receipts_*`, `staircase_receipts` (the law for
      s = 3..6), `parity_staircase_death_row`, `c4Row_of_three`, `pinned_classes_die'` (the
      monolith's, under the law), `pinned_classes_die_level` (the corrected `pinned_classes_die`:
      the pin at level 2 s + 4; the monolith's level 2 s + 3 is REFUTED at (s, core) = (2, 1273)),
      `pinned_classes_die` (the monolith's form for s ≠ 2), `pinned_die_row5`, `pinned_die_row6`
      (the monolith's), `pin_thin_solution`, `thin_pin`, `thin_member_dies`, `thin_member_dies'`,
      `staircase_unbounded` (under the law).
  Part 6 — the dispatch: `dispatch_trichotomy`, `omega_lane_dispatch_exact` (the monolith's, under
      the law).
  Part 7 — the 2-of-3 branching: `lift_top_position`, `lift_low_position`,
      `omega_survivor_two_children` (the CORRECTED form: the lifts `c + 3 ^ (L + 1) * t` at
      positions `1 .. L + 1`; the monolith's lifts `c + 3 ^ L * t` are REFUTED at (L, c) = (1, 7)).
  Part 8 — the module's final statement: the named hypotheses `PositionThird`, `SurvivorCount`,
      `NoThirdClass`, `NoNaturalPin`; `final_statement`, `lane_of_no_natural_pin`.
  Part 9 — the census of the all-generation survivors: `survivorY`, `survivorC`, `pow_succ_two`,
      `survivorY_lt`, `digits_survivorY`, `survivorC_mul`, `survivorC_lt`, `survivorC_digit`,
      `survivorC_unit`, `survivorC_survives`, `ustar_mul_cancel`, `survivorC_inj`,
      `survivor_eq_core`, `no_third_class` (the monolith's `no_third_class`, PROVED).

THE NAMED HYPOTHESES OF THIS FILE (each `def … : Prop`; none is proved here).
  * `StaircaseLaw`: for every s ≥ 3 and every core in one of the two pinned classes modulo
    3 ^ (2 s + 3), the member 4 ^ (3 ^ s * core) carries its first digit 2 at row
    `stairRow s = 3 s + 2 + s % 2` (the monolith's `parity_staircase_death_row`).  It is PROVED
    for s = 3, 4, 5, 6 (`staircase_receipts`, kernel receipts) and for the rows of s = 1, 2
    (`pinned_die_row5`, `pinned_die_row6`, `pinned_classes_die'`, `pinned_classes_die_level`);
    the lane's spine window reads the member's rows 0 .. 2 s + 2 only (`window_read`,
    `sheet_read`), so the rows 2 s + 3 .. 3 s + 3 of a general generation need the zone gate
    that the monolith names as its sole non-bookkeeping input.
  * `PositionThird`, `SurvivorCount`: two of the three counting statements of the monolith
    (`omega_position_third`, `omega_survivor_count`), verified by exact arithmetic
    (`../scripts/r16b_check.py`); their proofs are the digit-box count under the bijection
    `c ↦ c · u*` and are not carried out in this file.  The third one, `no_third_class`, is
    PROVED (`no_third_class`, Part 9: the four survivor patterns and their classes).
  * `NoNaturalPin`: no natural number is thin for a pinned rider (the socket `Λ ∉ ℚ` of the
    monolith); from it the lane `R6A.ParityStaircaseLane` follows (`lane_of_no_natural_pin`).

Refuted forms (exact arithmetic, `../scripts/r16b_check.py`, `python3 -I`; smallest counterexamples).
  * `lteCoeff_assembly` without `1 ≤ s`: s = 0 (`(e 0 + 3) % 9 = 4`, `Lam 2 = 7`).
  * `pinned_classes_die` with the pin at level 2 s + 3: (s, core) = (2, 1273).  The class of
    1273 = riderCore 1 7 7 satisfies the hypothesis; the digits of 4 ^ (9 · 1273) in rows 0 .. 12
    are 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1: row 10 carries 1, not 2.  Row 10 needs the core
    modulo 3 ^ 8 (row p needs the core modulo 3 ^ (p − s)); the corrected hypothesis is the pin
    at level 2 s + 4 (`pinned_classes_die_level`), and the monolith's level suffices for s ≠ 2.
  * `omega_survivor_two_children` as stated (lifts `c + 3 ^ L * t`, positions `1 .. L + 1`):
    (L, c) = (1, 7).  Of the lifts 7, 10, 13 only 7 keeps the positions 1, 2, 3 free of the digit 2
    (position 1 of 10 · u* is 2, position 2 of 13 · u* is 2).  The top position L + 1 of a lift
    `c + 3 ^ L * t` is not linear in t (carries from position L); the corrected form lifts the
    class one level higher, `c + 3 ^ (L + 1) * t`, where position L + 1 is `(u + t) % 3`.
  * `wssSurvivor s c = true ↔ GenerationClean s c` without `1 ≤ s`: s = 0, c = 4
    (`wssSurvivor 0 4 = false`, `GenerationClean 0 4` holds; the sheet law `sheet_read` needs
    the floor, as the lane's `R13A.refuted_break_without_floor` records).
-/

import spine
import quiet_tree
import r1a_roof
import r4b_phi
import r5b_order
import r6a_selector
import r6c_cube
import r7b_modpow
import r8c_omegatail
import r10b_rider
import r9z_r10b_rider_lanes
import rA11a_ustar
import rA13a_stream
import rA14b_climbfamily

set_option maxHeartbeats 4000000

namespace R16B

/-! ### The definitions of the monolith, verbatim -/

/-- The stabilised mean rotation at level `L` (the monolith's `Lam`): the residue of the cascade
unit one level down, `e (L − 1) % 3 ^ L`; it is the lane's `R11A.ustar L`. -/
def Lam (L : Nat) : Nat := e (L - 1) % 3 ^ L

/-- The `j`-th ternary trit of a natural number (the monolith's `trit3`); it is the lane's `d j x`. -/
def trit3 (x j : Nat) : Nat := (x % 3 ^ (j + 1)) / 3 ^ j

/-- Bool: does class `c` survive generation `s`'s window (positions `0..s`) and sheet (position
`s + 1`)?  The trit read of the dichotomy (the monolith's `wssSurvivor`). -/
def wssSurvivor (s c : Nat) : Bool :=
  (List.range (s+1)).all (fun j => trit3 (Lam (j+1) * c) j != 2) &&
    trit3 (Lam (s+2) * c) (s+1) != 0

/-- Generation-`g` cleanliness: the member `4 ^ (3 ^ g * core)` has no ternary digit 2 in the
window rows `g + 1 .. 2 g + 1` nor at sheet row `2 g + 2` (the monolith's `GenerationClean`). -/
def GenerationClean (g core : Nat) : Prop :=
  (∀ k : Nat, 1 ≤ k → k ≤ g+1 → d (g+k) (4^(3^g * core)) ≠ 2) ∧
    d (2*g+2) (4^(3^g * core)) ≠ 2

/-- Bool: does class `c` survive every generation `1..s`? (the monolith's `allGenSurvivor`) -/
def allGenSurvivor (s c : Nat) : Bool :=
  (List.range s).all (fun g => wssSurvivor (g+1) c)

/-- First fire: rows `0..p−1` carry no ternary digit 2, row `p` carries it (the monolith's
`FirstFireAt`). -/
def FirstFireAt (N p : Nat) : Prop :=
  (∀ q : Nat, q < p → d q N ≠ 2) ∧ d p N = 2

/-- The parity staircase row `f (s) = 3 s + 2 + (s % 2)` (the monolith's `stairRow`). -/
def stairRow (s : Nat) : Nat := 3*s + 2 + s % 2

/-- The c4*-row: the receipts 4, 5, 10 for s = 0, 1, 2, the staircase from s = 3 (the monolith's
`c4Row`). -/
def c4Row (s : Nat) : Nat :=
  if s = 0 then 4 else if s = 1 then 5 else if s = 2 then 10 else stairRow s

/-- The c7*-row: the staircase at every `s` (the monolith's `c7Row`). -/
def c7Row (s : Nat) : Nat := stairRow s

/-! ### Part 1 — the Λ-read -/

/-- DICTIONARY.  The monolith's `Lam L` is the lane's `ustar L`. -/
theorem Lam_eq_ustar (L : Nat) : Lam L = R11A.ustar L := rfl

/-- Λ is a unit: `Lam L ≡ 1 [MOD 3]` for `L ≥ 1`. -/
theorem Lam_mod_three (L : Nat) (hL : 1 ≤ L) : Lam L % 3 = 1 := R11A.ustar_mod_three L hL

/-- LEVEL-INDEPENDENCE OF THE Λ-READ (the monolith's `Lam_stable`): for `L − 1 ≤ a` the cascade
unit `e a` carries the level-`L` value of Λ: `e a % 3 ^ L = Lam L`. -/
theorem Lam_stable (a L : Nat) (h : L - 1 ≤ a) : e a % 3 ^ L = Lam L := by
  cases L with
  | zero =>
      show e a % 3 ^ 0 = e (0 - 1) % 3 ^ 0
      simp only [Nat.pow_zero, Nat.mod_one]
  | succ L =>
      show e a % 3 ^ (L + 1) = e (L + 1 - 1) % 3 ^ (L + 1)
      exact R11A.ustar_coherent (L + 1) a (by omega) (by omega)

/-- The trit is the digit: `trit3 x j = d j x`. -/
theorem trit3_eq (x j : Nat) : trit3 x j = d j x := (R14B.digit3_eq_mod_slice x j).symm

/-- THE TRIT OF Λ TIMES A CORE IS THE u*-MULTIPLE DIGIT: for `j < L` (with `L ≥ 1`),
`trit3 (Lam L * core) j` is digit `j` of `core · u*`. -/
theorem trit_ustar (L core j : Nat) (hL : 1 ≤ L) (hj : j < L) :
    trit3 (Lam L * core) j = R11A.uStarMulDigit core j := by
  rw [trit3_eq, Lam_eq_ustar, R11A.digit_mul_ustar L j core hL hj]

/-- A multiple of `3 ^ (v + 1)` depends on its unit factor modulo 3 only: for every `x`,
`3 ^ (v + 1) * x ≡ 3 ^ (v + 1) * (x % 3) [MOD 3 ^ (v + 2)]`. -/
theorem mul_pow_reduce_mod_three (v x : Nat) :
    (3 ^ (v + 1) * x) % 3 ^ (v + 2) = (3 ^ (v + 1) * (x % 3)) % 3 ^ (v + 2) := by
  have hdm : 3 * (x / 3) + x % 3 = x := Nat.div_add_mod x 3
  have hpow : 3 ^ (v + 2) = 3 ^ (v + 1) * 3 := Nat.pow_succ 3 (v + 1)
  have hsplit : 3 ^ (v + 1) * x = 3 ^ (v + 1) * (x % 3) + 3 ^ (v + 2) * (x / 3) := by
    rw [hpow]
    calc 3 ^ (v + 1) * x = 3 ^ (v + 1) * (3 * (x / 3) + x % 3) := by rw [hdm]
      _ = 3 ^ (v + 1) * (x % 3) + 3 ^ (v + 1) * 3 * (x / 3) := by nring
  rw [hsplit, Nat.add_mul_mod_self_left]

/-- THE SHEET-ASSEMBLY IDENTITY (the monolith's `lteCoeff_assembly`, with its floor): for `s ≥ 1`
the generation-`s` sheet coefficient is the stable Λ plus one unit at position `s + 1`.  REFUTED
FORM: without `1 ≤ s` the identity fails at s = 0 (`(e 0 + 3) % 9 = 4` while `Lam 2 = 7`). -/
theorem lteCoeff_assembly (s : Nat) (hs : 1 ≤ s) :
    (e s + 3 ^ (s+1)) % 3 ^ (s+2) = Lam (s+2) := by
  have hpow : 3 ^ (s + 2) ∣ 3 ^ (2 * s + 1) := Nat.pow_dvd_pow 3 (by omega)
  have h1 : e (s + 1) % 3 ^ (s + 2)
      = (e s + 3 ^ (s + 1) * (e s * e s) + 3 ^ (2 * s + 1) * (e s * e s * e s)) % 3 ^ (s + 2) := by
    rw [e_succ]
    congr 1
    nring
  have hC : (3 ^ (2 * s + 1) * (e s * e s * e s)) % 3 ^ (s + 2) = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hpow _)
  have hs2 : (e s * e s) % 3 = 1 := by
    rw [R14B.mul_congr_mod (e s) 1 (e s) 3 (e_mod_three s), Nat.one_mul, e_mod_three]
  have hB : (3 ^ (s + 1) * (e s * e s)) % 3 ^ (s + 2) = 3 ^ (s + 1) % 3 ^ (s + 2) := by
    rw [mul_pow_reduce_mod_three s (e s * e s), hs2, Nat.mul_one]
  have step1 : (e s + 3 ^ (s + 1) * (e s * e s) + 3 ^ (2 * s + 1) * (e s * e s * e s)) % 3 ^ (s + 2)
      = (e s + 3 ^ (s + 1) * (e s * e s)) % 3 ^ (s + 2) := by
    calc (e s + 3 ^ (s + 1) * (e s * e s) + 3 ^ (2 * s + 1) * (e s * e s * e s)) % 3 ^ (s + 2)
        = (3 ^ (2 * s + 1) * (e s * e s * e s) + (e s + 3 ^ (s + 1) * (e s * e s))) % 3 ^ (s + 2) :=
          congrArg (fun z => z % 3 ^ (s + 2)) (Nat.add_comm _ _)
      _ = (0 + (e s + 3 ^ (s + 1) * (e s * e s))) % 3 ^ (s + 2) :=
          R14B.add_congr_mod _ _ _ _ hC
      _ = (e s + 3 ^ (s + 1) * (e s * e s)) % 3 ^ (s + 2) :=
          congrArg (fun z => z % 3 ^ (s + 2)) (Nat.zero_add _)
  have step2 : (e s + 3 ^ (s + 1) * (e s * e s)) % 3 ^ (s + 2) = (e s + 3 ^ (s + 1)) % 3 ^ (s + 2) := by
    calc (e s + 3 ^ (s + 1) * (e s * e s)) % 3 ^ (s + 2)
        = (3 ^ (s + 1) * (e s * e s) + e s) % 3 ^ (s + 2) :=
          congrArg (fun z => z % 3 ^ (s + 2)) (Nat.add_comm _ _)
      _ = (3 ^ (s + 1) + e s) % 3 ^ (s + 2) := R14B.add_congr_mod _ _ _ _ hB
      _ = (e s + 3 ^ (s + 1)) % 3 ^ (s + 2) :=
          congrArg (fun z => z % 3 ^ (s + 2)) (Nat.add_comm _ _)
  exact ((h1.trans (step1.trans step2)).symm).trans
    (show e (s + 1) % 3 ^ (s + 2) = Lam (s + 2) from rfl)

/-! ### Part 2 — the trit dichotomy -/

/-- The anchor 0 is paid at every scale: `4 ^ 0 < 3 ^ (s + 1)`. -/
theorem roof_zero (s : Nat) : 4 ^ 0 < 3 ^ (s + 1) := by
  rw [Nat.pow_zero]
  exact R5B.three_pow_succ_gt_one s

/-- The low block of a member: rows `0 .. s` of `4 ^ (3 ^ s * core)` are the rows of `4 ^ 0 = 1`
(Theorem I of spine.lean at the anchor 0). -/
theorem member_low (s core i : Nat) (hi : i ≤ s) : d i (4 ^ (3 ^ s * core)) = d i 1 := by
  have h := theorem_I_low 0 core s i hi
  rw [Nat.zero_add, Nat.pow_zero] at h
  exact h

/-- Row 0 of a member is 1. -/
theorem member_row_zero (s core : Nat) : d 0 (4 ^ (3 ^ s * core)) = 1 := by
  rw [member_low s core 0 (by omega)]
  decide

/-- Rows `1 .. s` of a member are 0. -/
theorem member_row_succ (s core i : Nat) (hi : i + 1 ≤ s) : d (i + 1) (4 ^ (3 ^ s * core)) = 0 := by
  rw [member_low s core (i + 1) (by omega)]
  exact R1A.digit_zero_of_lt (R5B.three_pow_succ_gt_one i)

/-- THE WINDOW LAW (the window half of the dichotomy, as an equation): for `1 ≤ k ≤ s + 1` row
`s + k` of the member `4 ^ (3 ^ s * core)` is trit `k − 1` of `Λ_k · core`, i.e. digit `k − 1`
of `core · u*` (the lane's `R13A.spine_window_read_all` at the anchor 0). -/
theorem window_read (s core k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ s + 1) :
    d (s + k) (4 ^ (3 ^ s * core)) = trit3 (Lam k * core) (k - 1) := by
  have h := R13A.spine_window_read_all 0 s core (roof_zero s) (k - 1) (by omega)
  rw [show s + 1 + (k - 1) = s + k from by omega, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at h
  rw [h, trit_ustar k core (k - 1) hk1 (by omega)]

/-- THE WINDOW LAW IN u*-MULTIPLE FORM: for `i ≤ s`, row `s + (i + 1)` of the member
`4 ^ (3 ^ s * core)` is digit `i` of `core · u*`. -/
theorem window_read' (s core i : Nat) (hi : i ≤ s) :
    d (s + (i + 1)) (4 ^ (3 ^ s * core)) = R11A.uStarMulDigit core i := by
  rw [window_read s core (i + 1) (by omega) (by omega)]
  exact trit_ustar (i + 1) core i (by omega) (by omega)

/-- THE SHEET LAW (the sheet half of the dichotomy): for `s ≥ 1` and a unit core (`core ≡ 1
[MOD 3]`, so `v3 core = 0`) row `2 s + 2` of the member carries the digit 2 exactly when trit
`s + 1` of `Λ_{s + 2} · core` is 0 (the lane's `R13A.spine_break_trap` at the anchor 0). -/
theorem sheet_read (s core : Nat) (hs : 1 ≤ s) (hc : core % 3 = 1) :
    d (2 * s + 2) (4 ^ (3 ^ s * core)) = 2 ↔ trit3 (Lam (s + 2) * core) (s + 1) = 0 := by
  have hpos : 0 < core := by
    have hlt : core % 3 < 3 := Nat.mod_lt core (by decide)
    omega
  have hv : v3 core = 0 :=
    v3_eq_zero_of_not_dvd (n := core) hpos (fun hdvd => by
      have h0 := Nat.mod_eq_zero_of_dvd hdvd
      omega)
  have h := R13A.spine_break_trap 0 s core (roof_zero s) hpos (by rw [hv]; omega)
  simp only [hv, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at h
  rw [h, trit_ustar (s + 2) core (s + 1) (by omega) (by omega)]

/-- **THE TRIT DICHOTOMY** (the monolith's `omega_trit_dichotomy`).  For `s ≥ 1`: row `s + k`
(`k = 1 .. s + 1`) of the member `4 ^ (3 ^ s * core)` fires exactly when trit `k − 1` of
`Λ_k · core` is 2; and for a unit core (`core ≡ 1 [MOD 3]`) row `2 s + 2` fires exactly when
trit `s + 1` of `Λ_{s + 2} · core` is 0. -/
theorem omega_trit_dichotomy (s core : Nat) (hs : 1 ≤ s) :
    (∀ k : Nat, 1 ≤ k → k ≤ s+1 →
      (d (s+k) (4 ^ (3 ^ s * core)) = 2 ↔ trit3 (Lam k * core) (k-1) = 2)) ∧
    (core % 3 = 1 →
      (d (2*s+2) (4 ^ (3 ^ s * core)) = 2 ↔
        trit3 (Lam (s+2) * core) (s+1) = 0)) :=
  ⟨fun k hk1 hk2 => by
      rw [show s + k = s + ((k - 1) + 1) from by omega, window_read' s core (k - 1) (by omega),
        trit_ustar k core (k - 1) hk1 (by omega)],
   fun hc => sheet_read s core hs hc⟩

/-- CLEANLINESS IN TERMS OF THE u*-MULTIPLE: for `g ≥ 1` and a unit core, generation `g` is
clean exactly when the digits `0 .. g` of `core · u*` are not 2 and digit `g + 1` is not 0. -/
theorem generationClean_iff (g core : Nat) (hg : 1 ≤ g) (hc : core % 3 = 1) :
    GenerationClean g core ↔
      ((∀ i : Nat, i ≤ g → R11A.uStarMulDigit core i ≠ 2) ∧
        R11A.uStarMulDigit core (g + 1) ≠ 0) := by
  constructor
  · intro hgc
    obtain ⟨hwin, hsheet⟩ := hgc
    have hshe : R11A.uStarMulDigit core (g + 1) ≠ 0 := fun h0 =>
      hsheet ((sheet_read g core hg hc).mpr
        ((trit_ustar (g + 2) core (g + 1) (by omega) (by omega)).trans h0))
    refine ⟨fun i _hi => ?_, hshe⟩
    have h := hwin (i + 1) (by omega) (by omega)
    rw [window_read' g core i (by omega)] at h
    exact h
  · intro hall
    obtain ⟨hwin, hsheet⟩ := hall
    have hshe : trit3 (Lam (g + 2) * core) (g + 1) ≠ 0 :=
      fun h0 => hsheet ((trit_ustar (g + 2) core (g + 1) (by omega) (by omega)).symm.trans h0)
    refine ⟨fun k hk1 hk2 => ?_, fun h2 => hshe ((sheet_read g core hg hc).mp h2)⟩
    rw [show g + k = g + ((k - 1) + 1) from by omega, window_read' g core (k - 1) (by omega)]
    exact hwin (k - 1) (by omega)

/-- THE WINDOW-AND-SHEET SURVIVOR IS THE CLEAN GENERATION: for `s ≥ 1` and a unit class,
`wssSurvivor s c` holds exactly when generation `s` of `c` is clean.  (The floor is needed: at
`s = 0`, `c = 4` the survivor is false and the generation clean.) -/
theorem wssSurvivor_iff (s c : Nat) (hs : 1 ≤ s) (hc : c % 3 = 1) :
    wssSurvivor s c = true ↔ GenerationClean s c := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp
      (show (((List.range (s+1)).all (fun j => trit3 (Lam (j+1) * c) j != 2)) &&
        trit3 (Lam (s+2) * c) (s+1) != 0) = true from h)
    have h1' := List.all_eq_true.mp h1
    have htop : R11A.uStarMulDigit c (s + 1) ≠ 0 := by
      have hne : trit3 (Lam (s + 2) * c) (s + 1) ≠ 0 := bne_iff_ne.mp h2
      rw [trit_ustar (s + 2) c (s + 1) (by omega) (by omega)] at hne
      exact hne
    refine (generationClean_iff s c hs hc).mpr ⟨fun i _hi => ?_, htop⟩
    have hne : trit3 (Lam (i + 1) * c) i ≠ 2 :=
      bne_iff_ne.mp (h1' i (List.mem_range.mpr (by omega)))
    rw [trit_ustar (i + 1) c i (by omega) (by omega)] at hne
    exact hne
  · intro hgc
    obtain ⟨hwin, htop⟩ := (generationClean_iff s c hs hc).mp hgc
    show (((List.range (s+1)).all (fun j => trit3 (Lam (j+1) * c) j != 2)) &&
        trit3 (Lam (s+2) * c) (s+1) != 0) = true
    rw [Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro j hj
      have hne : R11A.uStarMulDigit c j ≠ 2 := hwin j (by
        have hmem := List.mem_range.mp hj
        omega)
      have hne' : trit3 (Lam (j + 1) * c) j ≠ 2 := by
        rw [trit_ustar (j + 1) c j (by omega) (by omega)]
        exact hne
      exact bne_iff_ne.mpr hne'
    · have hne' : trit3 (Lam (s + 2) * c) (s + 1) ≠ 0 := by
        rw [trit_ustar (s + 2) c (s + 1) (by omega) (by omega)]
        exact htop
      exact bne_iff_ne.mpr hne'

/-- ALL-GENERATION SURVIVAL IS CLEANLINESS AT EVERY GENERATION: for a unit class,
`allGenSurvivor s c` holds exactly when generations `1 .. s` are clean. -/
theorem allGenSurvivor_iff (s c : Nat) (hc : c % 3 = 1) :
    allGenSurvivor s c = true ↔ ∀ g : Nat, 1 ≤ g → g ≤ s → GenerationClean g c := by
  constructor
  · intro h
    have h' := List.all_eq_true.mp
      (show ((List.range s).all (fun g => wssSurvivor (g + 1) c)) = true from h)
    intro g hg1 hgs
    have hmem := h' (g - 1) (List.mem_range.mpr (by omega))
    rw [show g - 1 + 1 = g from by omega] at hmem
    exact (wssSurvivor_iff g c hg1 hc).mp hmem
  · intro h
    show ((List.range s).all (fun g => wssSurvivor (g + 1) c)) = true
    rw [List.all_eq_true]
    intro g hg
    have hgs : g + 1 ≤ s := by
      have := List.mem_range.mp hg
      omega
    exact (wssSurvivor_iff (g + 1) c (by omega) hc).mpr (h (g + 1) (by omega) hgs)

/-- THE DOOMED LIFTS DIE (the monolith's `doomed_lifts_die`): if trit `s + 1` of `Λ_{s + 2} · core`
is 2, then row `2 s + 3` of the generation-`s + 1` member fires (the window law of generation
`s + 1` at position `s + 2`). -/
theorem doomed_lifts_die (s core : Nat) (_hs : 1 ≤ s) (_hcore : core % 3 = 1)
    (_hclean : ∀ g : Nat, 1 ≤ g → g ≤ s → GenerationClean g core)
    (hdoom : trit3 (Lam (s + 2) * core) (s + 1) = 2) :
    d (2*s+3) (4 ^ (3^(s+1) * core)) = 2 := by
  rw [show 2 * s + 3 = (s + 1) + (s + 1 + 1) from by omega,
    window_read' (s + 1) core (s + 1) (by omega)]
  exact (trit_ustar (s + 2) core (s + 1) (by omega) (by omega)).symm.trans hdoom

/-! ### Part 3 — the two-class collapse -/

/-- THE DIGITS OF THE LOW BLOCK `a + 9 · rep (n − 2)` for `a ∈ {1, 4}` (`a ≡ 1 [MOD 3]`, `a < 7`):
digit 0 is 1, digit 1 is `a / 3` (`0` for `a = 1`, `1` for `a = 4`), and digit `2 + i` is digit
`i` of the repunit `rep (n − 2)`: 1 for `i < n − 2`, 0 above. -/
theorem digits_low_block (n a : Nat) (ha : a % 3 = 1) (hlt : a < 7) :
    d 0 (a + 9 * R6C.rep (n - 2)) = 1 ∧ d 1 (a + 9 * R6C.rep (n - 2)) = a / 3 ∧
      ∀ i : Nat, d (2 + i) (a + 9 * R6C.rep (n - 2)) = d i (R6C.rep (n - 2)) := by
  have hd : 3 ∣ 9 * R6C.rep (n - 2) := Nat.dvd_mul_right_of_dvd (by decide : 3 ∣ 9) _
  have hdiv1 : (a + 9 * R6C.rep (n - 2)) / 3 = a / 3 + 3 * R6C.rep (n - 2) := by omega
  have hdiv2 : (a + 9 * R6C.rep (n - 2)) / 3 / 3 = R6C.rep (n - 2) := by omega
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [R6C.digit_zero, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, ha]
  · have h := R4B.digit_shift_down (a + 9 * R6C.rep (n - 2)) 0
    rw [Nat.zero_add] at h
    calc d 1 (a + 9 * R6C.rep (n - 2)) = d 0 ((a + 9 * R6C.rep (n - 2)) / 3) := h.symm
      _ = d 0 (a / 3 + 3 * R6C.rep (n - 2)) := by rw [hdiv1]
      _ = d 0 (a / 3) := digit_add_multiple (a / 3) (R6C.rep (n - 2)) 0 0 (by omega)
      _ = a / 3 := by rw [R6C.digit_zero, Nat.mod_eq_of_lt (by omega)]
  · have h1 := R4B.digit_shift_down (a + 9 * R6C.rep (n - 2)) (i + 1)
    have h2 := R4B.digit_shift_down ((a + 9 * R6C.rep (n - 2)) / 3) i
    rw [show 2 + i = i + 1 + 1 from by omega, ← h1, ← h2, hdiv2]

/-- THE LOW BLOCK CARRIES THE PIN CONGRUENCE: for `a ∈ {1, 4}` with `2 a + c = 9` (so `c = 7`
resp. `c = 1`) and every `n ≥ 1`, `2 · (a + 9 · rep (n − 2)) + c` is 0 modulo `3 ^ n`. -/
theorem low_block_mod (n a c : Nat) (hn : 1 ≤ n) (h : 2 * a + c = 9) :
    (2 * (a + 9 * R6C.rep (n - 2)) + c) % 3 ^ n = 0 := by
  have hval : 2 * (a + 9 * R6C.rep (n - 2)) + c = 9 * (2 * R6C.rep (n - 2) + 1) := by omega
  rw [hval, R6C.two_mul_rep]
  by_cases h2 : 2 ≤ n
  · rw [show 9 * 3 ^ (n - 2) = 3 ^ n from by
      rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_add]
      congr 1
      omega]
    exact Nat.mod_self _
  · have h1 : n = 1 := by omega
    subst h1
    decide

/-- A NUMBER WHOSE DIGITS BELOW `n` ARE `1, a / 3, 1, 1, …` IS THE LOW BLOCK MODULO `3 ^ n`:
for `n ≥ 1` and `a ∈ {1, 4}`, if digit 0 of `x` is 1, digit 1 (for `n ≥ 2`) is `a / 3` and the
digits `2 .. n − 1` are 1, then `x ≡ a + 9 · rep (n − 2) [MOD 3 ^ n]`. -/
theorem residue_congr (n x a : Nat) (hn : 1 ≤ n) (ha : a % 3 = 1) (hlt : a < 7)
    (h0 : d 0 x = 1) (h1 : ∀ _ : 1 < n, d 1 x = a / 3)
    (h2 : ∀ j : Nat, 2 ≤ j → j < n → d j x = 1) :
    x % 3 ^ n = (a + 9 * R6C.rep (n - 2)) % 3 ^ n := by
  have hlb := digits_low_block n a ha hlt
  have h := R5B.mod_eq_of_digits (n - 1) x (a + 9 * R6C.rep (n - 2)) (fun p _hp => by
    rcases p with _ | _ | p
    · exact h0.trans hlb.1.symm
    · exact (h1 (by omega)).trans hlb.2.1.symm
    · have hX := hlb.2.2 p
      rw [show 2 + p = p + 1 + 1 from by omega] at hX
      rw [hX, R6C.rep_digit, if_pos (show p < n - 2 by omega)]
      exact h2 (p + 1 + 1) (by omega) (by omega))
  rw [Nat.sub_add_cancel hn] at h
  exact h

/-- **THE TWO-CLASS COLLAPSE** (the monolith's `two_class_collapse`): a unit core whose every
generation is clean lies, at every level `L ≥ 1`, in one of the two classes `2 Λ_L · core ≡ −7`
or `2 Λ_L · core ≡ −1 [MOD 3 ^ L]`.  (Cleanliness forces the digits of `Λ · core` to be
`1, t₁, 1, 1, …` with `t₁ ∈ {0, 1}`, and `2 · (a + 9 · rep (L − 2)) + c` with `a = 1, c = 7`
resp. `a = 4, c = 1` is `9 · 3 ^ (L − 2)`, a multiple of `3 ^ L`.) -/
theorem two_class_collapse (core : Nat) (hcore : core % 3 = 1)
    (h : ∀ g : Nat, 1 ≤ g → GenerationClean g core) :
    ∀ L : Nat, 1 ≤ L →
      (2 * Lam L * core + 7) % 3^L = 0 ∨ (2 * Lam L * core + 1) % 3^L = 0 := by
  intro L hL
  have hu0 : R11A.uStarMulDigit core 0 = 1 := by rw [R11A.uStarMulDigit_head]; exact hcore
  have hu2 : ∀ j : Nat, 1 ≤ j → R11A.uStarMulDigit core j ≠ 2 := fun j hj =>
    ((generationClean_iff j core hj hcore).mp (h j hj)).1 j (Nat.le_refl j)
  have hu0' : ∀ j : Nat, 2 ≤ j → R11A.uStarMulDigit core j ≠ 0 := by
    intro j hj
    have hj1 := ((generationClean_iff (j - 1) core (by omega) hcore).mp (h (j - 1) (by omega))).2
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hj1
    exact hj1
  have hu1 : ∀ j : Nat, 2 ≤ j → R11A.uStarMulDigit core j = 1 := by
    intro j hj
    have hlt := R11A.uStarMulDigit_lt core j
    have h0 := hu0' j hj
    have h2 := hu2 j (by omega)
    omega
  have hd : ∀ j : Nat, j < L → d j (Lam L * core) = R11A.uStarMulDigit core j :=
    fun j hj => (trit3_eq (Lam L * core) j).symm.trans (trit_ustar L core j hL hj)
  have key : ∀ a c : Nat, a % 3 = 1 → a < 7 → 2 * a + c = 9 → (∀ _ : 1 < L, d 1 (Lam L * core) = a / 3) →
      (2 * Lam L * core + c) % 3 ^ L = 0 := by
    intro a c ha hlt hac hd1
    have hres := residue_congr L (Lam L * core) a hL ha hlt (by rw [hd 0 (by omega), hu0])
      hd1
      (fun j hj1 hjL => by rw [hd j hjL, hu1 j hj1])
    have hmod : (2 * (Lam L * core) + c) % 3 ^ L = (2 * (a + 9 * R6C.rep (L - 2)) + c) % 3 ^ L := by
      rw [Nat.add_mod (2 * (Lam L * core)) c (3 ^ L),
        Nat.add_mod (2 * (a + 9 * R6C.rep (L - 2))) c (3 ^ L),
        Nat.mul_mod 2 (Lam L * core) (3 ^ L), Nat.mul_mod 2 (a + 9 * R6C.rep (L - 2)) (3 ^ L), hres]
    have hfinal : (2 * Lam L * core + c) % 3 ^ L = (2 * (a + 9 * R6C.rep (L - 2)) + c) % 3 ^ L := by
      rw [show 2 * Lam L * core = 2 * (Lam L * core) from Nat.mul_assoc 2 (Lam L) core]
      exact hmod
    rw [hfinal]
    exact low_block_mod L a c hL hac
  rcases Nat.lt_or_ge (R11A.uStarMulDigit core 1) 1 with hzero | hone
  · left
    exact key 1 7 (by decide) (by decide) (by decide)
      (fun _ => by rw [hd 1 (by omega)]; omega)
  · right
    have hlt : R11A.uStarMulDigit core 1 < 3 := R11A.uStarMulDigit_lt core 1
    have h1 : R11A.uStarMulDigit core 1 = 1 := by
      have h2 := hu2 1 (by omega)
      omega
    exact key 4 1 (by decide) (by decide) (by decide)
      (fun _ => by rw [hd 1 (by omega), h1])

/-- CANCELLING AN ADDEND MODULO `m`: if `A + c ≡ 0 [MOD m]` with `0 < c < m`, then
`A ≡ m − c [MOD m]`. -/
theorem add_cancel_mod (A c m : Nat) (hc1 : 1 ≤ c) (hlt : c < m) (h : (A + c) % m = 0) :
    A % m = (m - c) % m := by
  have hdm : m * ((A + c) / m) + (A + c) % m = A + c := Nat.div_add_mod (A + c) m
  rw [h] at hdm
  have hq : m * ((A + c) / m) = A + c := by omega
  have hpos : 0 < A + c := by omega
  have hmle : m ≤ A + c := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h)
  have hq1 : 1 ≤ (A + c) / m := Nat.div_pos hmle (by omega)
  have hq1' : (A + c) / m - 1 + 1 = (A + c) / m := Nat.sub_add_cancel hq1
  have hsplit : m * ((A + c) / m) = m * ((A + c) / m - 1) + m := by
    calc m * ((A + c) / m) = m * ((A + c) / m - 1 + 1) := by rw [hq1']
      _ = m * ((A + c) / m - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
  have hA : A = (m - c) + m * ((A + c) / m - 1) := by omega
  rw [hA, Nat.add_mul_mod_self_left]

/-- A CLASS WITH THE LOW-BLOCK DIGITS SURVIVES THE GENERATION: if the pin congruence with `c`
holds at level `g + 2` for a low block `a` (`2 a + c = 9`, `a ∈ {1, 4}`), then generation `g`
is clean. -/
theorem pins_survive_of_low_block (g core a c : Nat) (hg : 1 ≤ g) (ha : a % 3 = 1) (hlt : a < 7)
    (hac : 2 * a + c = 9) (h : (2 * Lam (g + 2) * core + c) % 3 ^ (g + 2) = 0) :
    GenerationClean g core := by
  have hn : 1 ≤ g + 2 := by omega
  have hcpos : 1 ≤ c := by omega
  have hunit : (2 : Nat) % 3 ≠ 0 := by decide
  have h9 : 3 ^ 2 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hclt : c < 3 ^ (g + 2) := by omega
  have hpow : 3 ^ (g + 2) = 9 * 3 ^ (g + 2 - 2) := by
    rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_add]
    congr 1
    omega
  have hrep := R6C.rep_lt (g + 2 - 2)
  have hYlt : a + 9 * R6C.rep (g + 2 - 2) < 3 ^ (g + 2) := by
    have hmul : 9 * R6C.rep (g + 2 - 2) < 9 * 3 ^ (g + 2 - 2) :=
      Nat.mul_lt_mul_of_pos_left hrep (by decide)
    omega
  have hmodY : (2 * (a + 9 * R6C.rep (g + 2 - 2)) + c) % 3 ^ (g + 2) = 0 := low_block_mod _ a c hn hac
  have hXres : (2 * (Lam (g + 2) * core)) % 3 ^ (g + 2) = (3 ^ (g + 2) - c) % 3 ^ (g + 2) :=
    add_cancel_mod (2 * (Lam (g + 2) * core)) c (3 ^ (g + 2)) hcpos hclt
      (by rw [show 2 * (Lam (g + 2) * core) + c = 2 * Lam (g + 2) * core + c from by nring]; exact h)
  have hYres : (2 * (a + 9 * R6C.rep (g + 2 - 2))) % 3 ^ (g + 2) = (3 ^ (g + 2) - c) % 3 ^ (g + 2) :=
    add_cancel_mod (2 * (a + 9 * R6C.rep (g + 2 - 2))) c (3 ^ (g + 2)) hcpos hclt hmodY
  have hXY : (Lam (g + 2) * core) % 3 ^ (g + 2) = (a + 9 * R6C.rep (g + 2 - 2)) % 3 ^ (g + 2) :=
    R10B.unit_congr (g + 2) 2 (Lam (g + 2) * core) (a + 9 * R6C.rep (g + 2 - 2)) hunit
      (hXres.trans hYres.symm)
  have hXY' : (Lam (g + 2) * core) % 3 ^ (g + 2) = a + 9 * R6C.rep (g + 2 - 2) :=
    hXY.trans (Nat.mod_eq_of_lt hYlt)
  have hdig : ∀ j : Nat, j < g + 2 → R11A.uStarMulDigit core j = d j (a + 9 * R6C.rep (g + 2 - 2)) := by
    intro j hj
    rw [← trit_ustar (g + 2) core j hn hj, trit3_eq]
    apply digit_eq_of_mod (k := g + 2) (p := j) (by omega)
    rw [Nat.mod_eq_of_lt hYlt]
    exact hXY'
  have hlb := digits_low_block (g + 2) a ha hlt
  have hc1 : core % 3 = 1 := by
    rw [← R11A.uStarMulDigit_head, hdig 0 (by omega), hlb.1]
  refine (generationClean_iff g core hg hc1).mpr ⟨fun i _hi => ?_, ?_⟩
  · rw [hdig i (by omega)]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · have hi1 : i = 0 ∨ i = 1 := by omega
      rcases hi1 with rfl | rfl
      · rw [hlb.1]; decide
      · rw [hlb.2.1]; omega
    · have hX := hlb.2.2 (i - 2)
      rw [show 2 + (i - 2) = i from by omega] at hX
      rw [hX, R6C.rep_digit, if_pos (show i - 2 < g + 2 - 2 by omega)]
      decide
  · rw [hdig (g + 1) (by omega)]
    have hX := hlb.2.2 (g + 1 - 2)
    rw [show 2 + (g + 1 - 2) = g + 1 from by omega] at hX
    rw [hX, R6C.rep_digit, if_pos (show g + 1 - 2 < g + 2 - 2 by omega)]
    decide

/-- **THE COLLAPSE IS EXACT** (the monolith's `pins_survive_every_generation`): a core in one of
the two pinned classes at level `g + 2` (`g ≥ 1`) has a clean generation `g`. -/
theorem pins_survive_every_generation (g core : Nat) (hg : 1 ≤ g)
    (h : (2 * Lam (g+2) * core + 7) % 3^(g+2) = 0 ∨
         (2 * Lam (g+2) * core + 1) % 3^(g+2) = 0) :
    GenerationClean g core := by
  rcases h with h7 | h1
  · exact pins_survive_of_low_block g core 1 7 hg (by decide) (by decide) (by decide) h7
  · exact pins_survive_of_low_block g core 4 1 hg (by decide) (by decide) (by decide) h1

/-! ### Part 4 — the Bézout pins and the rider cores -/

/-- THE PIN CONGRUENCE IS THE RIDER CORE.  For `L ≥ 1`, `2 Λ_L · core ≡ −m' [MOD 3 ^ L]` holds
exactly when `core` is the level-`L` rider core of the added rider `m'` (R10B): the pinned classes
of the monolith are the rider cores of the two pins. -/
theorem pin_iff_core (L core m' : Nat) (hL : 1 ≤ L) :
    (2 * Lam L * core + m') % 3 ^ L = 0 ↔ core % 3 ^ L = R10B.riderCore 1 m' L := by
  rw [← R10B.level_iff_core, R10B.level_one_iff]
  have hlam : (2 * Lam L * core) % 3 ^ L = (2 * core * e (L - 1)) % 3 ^ L := by
    rw [R10B.mul_mod_right (2 * core) (e (L - 1)) L]
    congr 1
    show 2 * (e (L - 1) % 3 ^ L) * core = 2 * core * (e (L - 1) % 3 ^ L)
    nring
  rw [R14B.add_congr_mod _ _ _ _ hlam]

/-- THE PIN DESCENDS THE LEVELS: a pin congruence at level `L` gives the pin congruence at every
lower level `L' ≥ 1` (the rider cores are coherent). -/
theorem pin_descend (L L' core m' : Nat) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hle : L' ≤ L)
    (h : (2 * Lam L * core + m') % 3 ^ L = 0) : (2 * Lam L' * core + m') % 3 ^ L' = 0 := by
  apply (pin_iff_core L' core m' hL').mpr
  rw [← Nat.mod_mod_of_dvd core (Nat.pow_dvd_pow 3 hle), (pin_iff_core L core m' hL).mp h]
  have hco := R10B.riderCore_mod 1 m' L' (L - L')
  rw [show L' + (L - L') = L from by omega] at hco
  exact hco

/-- TWO NUMBERS WITH THE SAME PIN CONGRUENCE AT LEVEL `L` LIE IN ONE CLASS MODULO `3 ^ L`. -/
theorem pin_representative (L core r m' : Nat) (hL : 1 ≤ L)
    (h : (2 * Lam L * core + m') % 3 ^ L = 0) (hr : (2 * Lam L * r + m') % 3 ^ L = 0) :
    core % 3 ^ L = r % 3 ^ L := by
  rw [(pin_iff_core L core m' hL).mp h, (pin_iff_core L r m' hL).mp hr]

/-- The Bézout identity of the level-5 slice: `2 Λ_5 ≡ 113 [MOD 243]` (`Λ_5 = e 4 % 243 = 178`). -/
theorem two_mul_Lam_five : 2 * Lam 5 % 243 = 113 := by decide

/-- `Λ_5 = 178`. -/
theorem Lam_five : Lam 5 = 178 := by decide

/-- **THE LEVEL-5 SLICE OF THE COLLAPSE** (the monolith's `collapse_level5_slice`): `2 Λ_5 ≡ 113
[MOD 243]`, and the two classes ARE the Bézout pins `{58, 43} mod 243` (`R14B.pin_of_113`,
`R14B.pin_of_113'`). -/
theorem collapse_level5_slice :
    2 * Lam 5 % 243 = 113 ∧
    (∀ core : Nat, (2 * Lam 5 * core + 7) % 243 = 0 → core % 243 = 58) ∧
    (∀ core : Nat, (2 * Lam 5 * core + 1) % 243 = 0 → core % 243 = 43) := by
  refine ⟨two_mul_Lam_five, fun core h => ?_, fun core h => ?_⟩
  · apply R14B.pin_of_113
    rw [← R14B.add_congr_mod (2 * Lam 5 * core) (113 * core) 7 243
      (R14B.mul_congr_mod (2 * Lam 5) 113 core 243 two_mul_Lam_five)]
    exact h
  · apply R14B.pin_of_113'
    rw [← R14B.add_congr_mod (2 * Lam 5 * core) (113 * core) 1 243
      (R14B.mul_congr_mod (2 * Lam 5) 113 core 243 two_mul_Lam_five)]
    exact h

/-- THE PINS' RIDER CORES AT LEVEL 5 (kernel-evaluated): `riderCore 1 7 5 = 58` and
`riderCore 1 1 5 = 43`; modulo 243 the two pinned classes are exactly these two cores. -/
theorem riderCore_five : R10B.riderCore 1 7 5 = 58 ∧ R10B.riderCore 1 1 5 = 43 := by decide

/-- The c4 class modulo 243 is the level-5 rider core of the pin −7. -/
theorem pinned_class_iff (core : Nat) :
    (2 * Lam 5 * core + 7) % 3 ^ 5 = 0 ↔ core % 3 ^ 5 = 58 := by
  rw [pin_iff_core 5 core 7 (by decide), riderCore_five.1]

/-- The c7 class modulo 243 is the level-5 rider core of the pin −1. -/
theorem pinned_class_iff' (core : Nat) :
    (2 * Lam 5 * core + 1) % 3 ^ 5 = 0 ↔ core % 3 ^ 5 = 43 := by
  rw [pin_iff_core 5 core 1 (by decide), riderCore_five.2]

/-! ### Part 5 — the parity staircase -/

/-- **THE PARITY STAIRCASE LAW** (the monolith's `parity_staircase_death_row`): for every
`s ≥ 3` and every core lying in one of the two pinned classes modulo `3 ^ (2 s + 3)`, the member
`4 ^ (3 ^ s * core)` carries its first digit 2 at the staircase row `stairRow s = 3 s + 2 + s % 2`.
A NAMED HYPOTHESIS of this file; proved for `s = 3..6` (`staircase_receipts`). -/
def StaircaseLaw : Prop :=
  ∀ s core : Nat, 3 ≤ s →
    ((2 * Lam (2 * s + 3) * core + 7) % 3 ^ (2 * s + 3) = 0 ∨
     (2 * Lam (2 * s + 3) * core + 1) % 3 ^ (2 * s + 3) = 0) →
    FirstFireAt (4 ^ (3 ^ s * core)) (stairRow s)

/-- The residue `Lam L` through the modular arithmetic of the lane (`L ≥ 2`), so that the kernel
never forms `4 ^ (3 ^ (L − 1))`. -/
theorem Lam_eq_cutModB (L : Nat) (hL : 2 ≤ L) : Lam L = R8C.cutModB (3 ^ (L - 1)) (L - 1) L :=
  R8C.e_mod_modPow (L - 1) L (by omega)

/-- THE MEMBER'S ROWS DEPEND ON THE CLASS ONLY: if `core ≡ r [MOD 3 ^ L]` with `L + s = p`, then
rows `0 .. p` of `4 ^ (3 ^ s * core)` and of `4 ^ (3 ^ s * r)` coincide (row `q` of a power of
4 depends on the exponent modulo `3 ^ q`). -/
theorem digits_class (s L core r p : Nat) (hps : s ≤ p) (hLp : L + s = p)
    (hclass : core % 3 ^ L = r % 3 ^ L) (q : Nat) (hq : q ≤ p) :
    d q (4 ^ (3 ^ s * core)) = d q (4 ^ (3 ^ s * r)) := by
  apply digit_eq_of_mod (k := p + 1) (p := q) (by omega)
  have h1 := R5B.four_pow_mod_residue p (3 ^ s * core)
  have h2 := R5B.four_pow_mod_residue p (3 ^ s * r)
  rw [h1, h2]
  have hpow : 3 ^ p = 3 ^ s * 3 ^ L := by rw [← Nat.pow_add]; congr 1; omega
  have hmul : ∀ x : Nat, 3 ^ s * x % 3 ^ p = 3 ^ s * (x % 3 ^ L) := by
    intro x
    rw [hpow]
    exact R8C.mul_mod_mul_left (3 ^ s) x (3 ^ L) (three_pow_pos _) (three_pow_pos _)
  rw [hmul core, hmul r, hclass]

/-- A MODULAR DIGIT RECEIPT IS A FIRST FIRE: if the modular digits of `4 ^ K` in rows `0 .. p − 1`
are not 2 and the modular digit in row `p` is 2, then `4 ^ K` fires first at row `p`. -/
theorem firstFire_of_digitMod (K p : Nat) (hlow : ∀ q, q < p → R7B.digitMod K q ≠ 2)
    (hp : R7B.digitMod K p = 2) : FirstFireAt (4 ^ K) p := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [← R7B.digitMod_eq K q]; exact hlow q hq
  · rw [← R7B.digitMod_eq K p]; exact hp

/-- A FIRST-FIRE RECEIPT FOR A WHOLE CLASS: if the representative `r` carries the pin congruence
with `m'` at level `L` (`L + s = p`) and its member `4 ^ (3 ^ s * r)` fires first at row `p`
(modular digits), then every core with the same pin congruence has a member firing first at `p`. -/
theorem fire_receipt (s L r m' p : Nat) (hps : s ≤ p) (hL : 1 ≤ L) (hLp : L + s = p)
    (hr : (2 * Lam L * r + m') % 3 ^ L = 0)
    (hd : ∀ q, q < p → R7B.digitMod (3 ^ s * r) q ≠ 2) (hf : R7B.digitMod (3 ^ s * r) p = 2)
    {core : Nat} (h : (2 * Lam L * core + m') % 3 ^ L = 0) :
    FirstFireAt (4 ^ (3 ^ s * core)) p := by
  have hclass : core % 3 ^ L = r % 3 ^ L := pin_representative L core r m' hL h hr
  obtain ⟨hlow, hhit⟩ := firstFire_of_digitMod (3 ^ s * r) p hd hf
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [digits_class s L core r p hps hLp hclass q (by omega)]
    exact hlow q hq
  · rw [digits_class s L core r p hps hLp hclass p (Nat.le_refl p)]
    exact hhit

/-- THE PIN RECEIPTS (kernel-evaluated through `R8C.e_mod_modPow`): the twelve representatives
of the pinned classes carry their pin congruences at their levels.  The representatives are the
rider cores `riderCore 1 m' L` of the pins at the levels `L` named in Part 5 (`../scripts/r16b_check.py`). -/
theorem pin_receipts :
    (2 * Lam 4 * 58 + 7) % 3 ^ 4 = 0 ∧ (2 * Lam 5 * 43 + 1) % 3 ^ 5 = 0 ∧
    (2 * Lam 8 * 3460 + 7) % 3 ^ 8 = 0 ∧ (2 * Lam 6 * 286 + 1) % 3 ^ 6 = 0 ∧
    (2 * Lam 9 * 10021 + 7) % 3 ^ 9 = 0 ∧ (2 * Lam 9 * 12679 + 1) % 3 ^ 9 = 0 ∧
    (2 * Lam 10 * 10021 + 7) % 3 ^ 10 = 0 ∧ (2 * Lam 10 * 52045 + 1) % 3 ^ 10 = 0 ∧
    (2 * Lam 13 * 187168 + 7) % 3 ^ 13 = 0 ∧ (2 * Lam 13 * 937780 + 1) % 3 ^ 13 = 0 ∧
    (2 * Lam 14 * 187168 + 7) % 3 ^ 14 = 0 ∧ (2 * Lam 14 * 4126426 + 1) % 3 ^ 14 = 0 := by
  rw [Lam_eq_cutModB 4 (by decide), Lam_eq_cutModB 5 (by decide), Lam_eq_cutModB 8 (by decide),
    Lam_eq_cutModB 6 (by decide), Lam_eq_cutModB 9 (by decide),
    Lam_eq_cutModB 10 (by decide), Lam_eq_cutModB 13 (by decide), Lam_eq_cutModB 14 (by decide)]
  decide

/-- Receipt: the member of 58 at generation 1 fires first at row 5 (`4 ^ 174 ≡ 496 [MOD 729]`). -/
theorem digit_receipt_1_58 : (∀ q, q < 5 → R7B.digitMod (3 ^ 1 * 58) q ≠ 2) ∧
    R7B.digitMod (3 ^ 1 * 58) 5 = 2 := by decide

/-- Receipt: the member of 43 at generation 1 fires first at row 6 (`4 ^ 129 ≡ 1495 [MOD 2187]`). -/
theorem digit_receipt_1_43 : (∀ q, q < 6 → R7B.digitMod (3 ^ 1 * 43) q ≠ 2) ∧
    R7B.digitMod (3 ^ 1 * 43) 6 = 2 := by decide

/-- Receipt: the member of 3460 at generation 2 fires first at row 10. -/
theorem digit_receipt_2_3460 : (∀ q, q < 10 → R7B.digitMod (3 ^ 2 * 3460) q ≠ 2) ∧
    R7B.digitMod (3 ^ 2 * 3460) 10 = 2 := by decide

/-- Receipt: the member of 286 at generation 2 fires first at row 8. -/
theorem digit_receipt_2_286 : (∀ q, q < 8 → R7B.digitMod (3 ^ 2 * 286) q ≠ 2) ∧
    R7B.digitMod (3 ^ 2 * 286) 8 = 2 := by decide

/-- Receipt: the member of 10021 at generation 3 fires first at row 12. -/
theorem digit_receipt_3_10021 : (∀ q, q < 12 → R7B.digitMod (3 ^ 3 * 10021) q ≠ 2) ∧
    R7B.digitMod (3 ^ 3 * 10021) 12 = 2 := by decide

/-- Receipt: the member of 12679 at generation 3 fires first at row 12. -/
theorem digit_receipt_3_12679 : (∀ q, q < 12 → R7B.digitMod (3 ^ 3 * 12679) q ≠ 2) ∧
    R7B.digitMod (3 ^ 3 * 12679) 12 = 2 := by decide

/-- Receipt: the member of 10021 at generation 4 fires first at row 14. -/
theorem digit_receipt_4_10021 : (∀ q, q < 14 → R7B.digitMod (3 ^ 4 * 10021) q ≠ 2) ∧
    R7B.digitMod (3 ^ 4 * 10021) 14 = 2 := by decide

/-- Receipt: the member of 52045 at generation 4 fires first at row 14. -/
theorem digit_receipt_4_52045 : (∀ q, q < 14 → R7B.digitMod (3 ^ 4 * 52045) q ≠ 2) ∧
    R7B.digitMod (3 ^ 4 * 52045) 14 = 2 := by decide

/-- Receipt: the member of 187168 at generation 5 fires first at row 18. -/
theorem digit_receipt_5_187168 : (∀ q, q < 18 → R7B.digitMod (3 ^ 5 * 187168) q ≠ 2) ∧
    R7B.digitMod (3 ^ 5 * 187168) 18 = 2 := by decide

/-- Receipt: the member of 937780 at generation 5 fires first at row 18. -/
theorem digit_receipt_5_937780 : (∀ q, q < 18 → R7B.digitMod (3 ^ 5 * 937780) q ≠ 2) ∧
    R7B.digitMod (3 ^ 5 * 937780) 18 = 2 := by decide

/-- Receipt: the member of 187168 at generation 6 fires first at row 20. -/
theorem digit_receipt_6_187168 : (∀ q, q < 20 → R7B.digitMod (3 ^ 6 * 187168) q ≠ 2) ∧
    R7B.digitMod (3 ^ 6 * 187168) 20 = 2 := by decide

/-- Receipt: the member of 4126426 at generation 6 fires first at row 20. -/
theorem digit_receipt_6_4126426 : (∀ q, q < 20 → R7B.digitMod (3 ^ 6 * 4126426) q ≠ 2) ∧
    R7B.digitMod (3 ^ 6 * 4126426) 20 = 2 := by decide

/-- **THE STAIRCASE LAW FOR s = 3, 4, 5, 6** (kernel receipts): a core in one of the two pinned
classes modulo `3 ^ (2 s + 3)` has a member firing first at `stairRow s`. -/
theorem staircase_receipts (s core : Nat) (hs3 : 3 ≤ s) (hs6 : s ≤ 6)
    (h : (2 * Lam (2 * s + 3) * core + 7) % 3 ^ (2 * s + 3) = 0 ∨
         (2 * Lam (2 * s + 3) * core + 1) % 3 ^ (2 * s + 3) = 0) :
    FirstFireAt (4 ^ (3 ^ s * core)) (stairRow s) := by
  have hs : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  obtain ⟨r4, r5, r8, r6, r9a, r9b, r10a, r10b, r13a, r13b, r14a, r14b⟩ := pin_receipts
  rcases hs with rfl | rfl | rfl | rfl
  · rw [show 2 * 3 + 3 = 9 from by decide] at h
    rcases h with h | h
    · exact fire_receipt 3 9 10021 7 12 (by decide) (by decide) (by decide) r9a
        digit_receipt_3_10021.1 digit_receipt_3_10021.2
        (pin_descend 9 9 core 7 (by decide) (by decide) (by decide) h)
    · exact fire_receipt 3 9 12679 1 12 (by decide) (by decide) (by decide) r9b
        digit_receipt_3_12679.1 digit_receipt_3_12679.2
        (pin_descend 9 9 core 1 (by decide) (by decide) (by decide) h)
  · rw [show 2 * 4 + 3 = 11 from by decide] at h
    rcases h with h | h
    · exact fire_receipt 4 10 10021 7 14 (by decide) (by decide) (by decide) r10a
        digit_receipt_4_10021.1 digit_receipt_4_10021.2
        (pin_descend 11 10 core 7 (by decide) (by decide) (by decide) h)
    · exact fire_receipt 4 10 52045 1 14 (by decide) (by decide) (by decide) r10b
        digit_receipt_4_52045.1 digit_receipt_4_52045.2
        (pin_descend 11 10 core 1 (by decide) (by decide) (by decide) h)
  · rw [show 2 * 5 + 3 = 13 from by decide] at h
    rcases h with h | h
    · exact fire_receipt 5 13 187168 7 18 (by decide) (by decide) (by decide) r13a
        digit_receipt_5_187168.1 digit_receipt_5_187168.2
        (pin_descend 13 13 core 7 (by decide) (by decide) (by decide) h)
    · exact fire_receipt 5 13 937780 1 18 (by decide) (by decide) (by decide) r13b
        digit_receipt_5_937780.1 digit_receipt_5_937780.2
        (pin_descend 13 13 core 1 (by decide) (by decide) (by decide) h)
  · rw [show 2 * 6 + 3 = 15 from by decide] at h
    rcases h with h | h
    · exact fire_receipt 6 14 187168 7 20 (by decide) (by decide) (by decide) r14a
        digit_receipt_6_187168.1 digit_receipt_6_187168.2
        (pin_descend 15 14 core 7 (by decide) (by decide) (by decide) h)
    · exact fire_receipt 6 14 4126426 1 20 (by decide) (by decide) (by decide) r14b
        digit_receipt_6_4126426.1 digit_receipt_6_4126426.2
        (pin_descend 15 14 core 1 (by decide) (by decide) (by decide) h)

/-- **THE CORRECTED DEATH-ROW LAW** (the monolith's `parity_staircase_death_row`), under the
staircase law. -/
theorem parity_staircase_death_row (H : StaircaseLaw) (s core : Nat) (hs : 3 ≤ s)
    (h : (2 * Lam (2*s+3) * core + 7) % 3^(2*s+3) = 0 ∨
         (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0) :
    FirstFireAt (4^(3^s * core)) (stairRow s) := H s core hs h

/-- From `s = 3` on, the c4-row is the staircase row. -/
theorem c4Row_of_three (s : Nat) (hs : 3 ≤ s) : c4Row s = stairRow s := by
  unfold c4Row
  rw [if_neg (show s ≠ 0 from by omega), if_neg (show s ≠ 1 from by omega),
    if_neg (show s ≠ 2 from by omega)]

/-- **c7\* DIES AT `c7Row s`, EVERY GENERATION `s ≥ 1`** (the monolith's `pinned_classes_die'`),
under the staircase law: rows 6 and 8 at `s = 1, 2` by kernel receipts, the staircase from
`s = 3`. -/
theorem pinned_classes_die' (H : StaircaseLaw) (s core : Nat) (hs : 1 ≤ s)
    (h : (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0) :
    FirstFireAt (4 ^ (3 ^ s * core)) (c7Row s) := by
  have hs' : s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
  rcases hs' with rfl | rfl | hs3
  · rw [show 2 * 1 + 3 = 5 from by decide] at h
    exact fire_receipt 1 5 43 1 6 (by decide) (by decide) (by decide) pin_receipts.2.1
      digit_receipt_1_43.1 digit_receipt_1_43.2 h
  · rw [show 2 * 2 + 3 = 7 from by decide] at h
    exact fire_receipt 2 6 286 1 8 (by decide) (by decide) (by decide) pin_receipts.2.2.2.1
      digit_receipt_2_286.1 digit_receipt_2_286.2
      (pin_descend 7 6 core 1 (by decide) (by decide) (by decide) h)
  · rw [show c7Row s = stairRow s from rfl]
    exact H s core hs3 (Or.inr h)

/-- **c4\* DIES AT `c4Row s`, EVERY GENERATION `s ≥ 1` — THE CORRECTED FORM**: the pin
congruence at level `2 s + 4` (the monolith's `pinned_classes_die` asks it at level `2 s + 3`,
which does not determine row 10 at `s = 2`; see the header), under the staircase law. -/
theorem pinned_classes_die_level (H : StaircaseLaw) (s core : Nat) (hs : 1 ≤ s)
    (h : (2 * Lam (2*s+4) * core + 7) % 3^(2*s+4) = 0) :
    FirstFireAt (4 ^ (3 ^ s * core)) (c4Row s) := by
  have hs' : s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
  rcases hs' with rfl | rfl | hs3
  · rw [show 2 * 1 + 4 = 6 from by decide] at h
    exact fire_receipt 1 4 58 7 5 (by decide) (by decide) (by decide) pin_receipts.1
      digit_receipt_1_58.1 digit_receipt_1_58.2
      (pin_descend 6 4 core 7 (by decide) (by decide) (by decide) h)
  · rw [show 2 * 2 + 4 = 8 from by decide] at h
    exact fire_receipt 2 8 3460 7 10 (by decide) (by decide) (by decide) pin_receipts.2.2.1
      digit_receipt_2_3460.1 digit_receipt_2_3460.2 h
  · rw [c4Row_of_three s hs3]
    exact H s core hs3 (Or.inl (pin_descend (2 * s + 4) (2 * s + 3) core 7 (by omega) (by omega)
      (by omega) h))

/-- **c4\* DIES AT `c4Row s`** (the monolith's `pinned_classes_die`), in the monolith's form (the
pin at level `2 s + 3`), for every generation `s ≥ 1` with `s ≠ 2`, under the staircase law. -/
theorem pinned_classes_die (H : StaircaseLaw) (s core : Nat) (hs : 1 ≤ s) (hs2 : s ≠ 2)
    (h : (2 * Lam (2*s+3) * core + 7) % 3^(2*s+3) = 0) :
    FirstFireAt (4 ^ (3 ^ s * core)) (c4Row s) := by
  rcases (show s = 1 ∨ 3 ≤ s by omega) with rfl | hs3
  · rw [show 2 * 1 + 3 = 5 from by decide] at h
    exact fire_receipt 1 4 58 7 5 (by decide) (by decide) (by decide) pin_receipts.1
      digit_receipt_1_58.1 digit_receipt_1_58.2
      (pin_descend 5 4 core 7 (by decide) (by decide) (by decide) h)
  · rw [c4Row_of_three s hs3]
    exact H s core hs3 (Or.inl h)

/-- **THE `s = 1` RECEIPT FOR c4\*, EXACT** (the monolith's `pinned_die_row5`): every member of
the c4 class modulo 243 fires first at row 5 (`4 ^ 174 ≡ 496 [MOD 729]`, `174 = 3 · 58`). -/
theorem pinned_die_row5 {core : Nat} (h : (2 * Lam 5 * core + 7) % 243 = 0) :
    FirstFireAt (4 ^ (3 * core)) 5 :=
  fire_receipt 1 4 58 7 5 (by decide) (by decide) (by decide) pin_receipts.1
    digit_receipt_1_58.1 digit_receipt_1_58.2
    (pin_descend 5 4 core 7 (by decide) (by decide) (by decide) h)

/-- **THE `s = 1` RECEIPT FOR c7\*, EXACT** (the monolith's `pinned_die_row6`): every member of
the c7 class modulo 243 fires first at row 6 (`4 ^ 129 ≡ 1495 [MOD 2187]`, `129 = 3 · 43`). -/
theorem pinned_die_row6 {core : Nat} (h : (2 * Lam 5 * core + 1) % 243 = 0) :
    FirstFireAt (4 ^ (3 * core)) 6 :=
  fire_receipt 1 5 43 1 6 (by decide) (by decide) (by decide) pin_receipts.2.1
    digit_receipt_1_43.1 digit_receipt_1_43.2 h

/-- **THE PINS ARE THE THIN SOLUTIONS** (the monolith's `pin_thin_solution`, in the `Thin` form of
R6A): a core with the c4 pin congruence at every level satisfies the thin lock `Thin 1 7`. -/
theorem pin_thin_solution (core : Nat) (h : ∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 7) % 3^L = 0) :
    R6A.Thin 1 7 core := by
  intro i hi
  exact Or.inl ⟨rfl, Nat.dvd_of_mod_eq_zero
    ((R10B.level_one_iff 7 i core).mp ((R10B.level_iff_core 1 7 i core).mpr
      ((pin_iff_core i core 7 hi).mp (h i hi))))⟩

/-- Conversely, the thin lock for an added rider gives the pin congruence at every level. -/
theorem thin_pin {core m' : Nat} (hthin : R6A.Thin 1 m' core) {L : Nat} (hL : 1 ≤ L) :
    (2 * Lam L * core + m') % 3 ^ L = 0 := by
  rcases hthin L hL with ⟨-, hdvd⟩ | ⟨h0, -⟩
  · exact (pin_iff_core L core m' hL).mpr ((R10B.level_iff_core 1 m' L core).mp
      ((R10B.level_one_iff m' L core).mpr (Nat.mod_eq_zero_of_dvd hdvd)))
  · exact absurd h0 (by decide)

/-- A THIN PINNED CORE DIES AT ITS ROW (under the staircase law): the monolith's dispatch pin
branches. -/
theorem thin_member_dies (H : StaircaseLaw) {core : Nat} (hthin : R6A.Thin 1 7 core) (s : Nat)
    (hs : 1 ≤ s) : FirstFireAt (4 ^ (3 ^ s * core)) (c4Row s) :=
  pinned_classes_die_level H s core hs (thin_pin hthin (by omega))

/-- A THIN PINNED CORE DIES AT ITS ROW, c7 (under the staircase law). -/
theorem thin_member_dies' (H : StaircaseLaw) {core : Nat} (hthin : R6A.Thin 1 1 core) (s : Nat)
    (hs : 1 ≤ s) : FirstFireAt (4 ^ (3 ^ s * core)) (c7Row s) :=
  pinned_classes_die' H s core hs (thin_pin hthin (by omega))

/-- **DEATH DEPTH = APPROXIMATION DEPTH, UNBOUNDED** (the monolith's `staircase_unbounded`), under
the staircase law: for every bound `B` there is a generation `s` and a c7 class whose member fires
first at a staircase row above `B`. -/
theorem staircase_unbounded (H : StaircaseLaw) (B : Nat) :
    ∃ s core : Nat, 1 ≤ s ∧ B < c7Row s ∧
      (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0 ∧
      FirstFireAt (4^(3^s * core)) (c7Row s) := by
  refine ⟨B + 3, R10B.riderCore 1 1 (2 * (B + 3) + 3), by omega, ?_, ?_, ?_⟩
  · have h1 : (B + 3) % 2 < 2 := Nat.mod_lt _ (by decide)
    unfold c7Row stairRow
    omega
  · exact (pin_iff_core _ _ _ (by omega)).mpr (Nat.mod_eq_of_lt (R10B.riderCore_lt 1 1 _))
  · exact pinned_classes_die' H _ _ (by omega)
      ((pin_iff_core _ _ _ (by omega)).mpr (Nat.mod_eq_of_lt (R10B.riderCore_lt 1 1 _)))

/-! ### Part 6 — the dispatch -/

/-- **THE DISPATCH, TRICHOTOMY** (the unconditional core of the monolith's
`omega_lane_dispatch_exact`): every three-free core either has a generation `s ≥ 1` whose member
fires first at a row `p` of the dichotomy band `s + 1 ≤ p ≤ 2 s + 2`, or carries the c4 pin
congruence at every level, or the c7 pin congruence at every level. -/
theorem dispatch_trichotomy (core : Nat) (hfree : ¬ 3 ∣ core) :
    (∃ s p : Nat, 1 ≤ s ∧ s + 1 ≤ p ∧ p ≤ 2 * s + 2 ∧ FirstFireAt (4 ^ (3 ^ s * core)) p) ∨
    (∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 7) % 3 ^ L = 0) ∨
    (∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 1) % 3 ^ L = 0) := by
  have hcases : core % 3 = 1 ∨ core % 3 = 2 := by
    have hc := R10B.mod_three_cases core
    have hnz : core % 3 ≠ 0 := fun h0 => hfree ((Nat.dvd_iff_mod_eq_zero).mpr h0)
    omega
  by_cases hclean : ∀ g : Nat, 1 ≤ g → GenerationClean g core
  · have hc1 : core % 3 = 1 := by
      rcases hcases with h1 | h2
      · exact h1
      · exfalso
        obtain ⟨hwin, -⟩ := hclean 1 (by omega)
        have hrow := hwin 1 (by omega) (by omega)
        have hrow' : R11A.uStarMulDigit core 0 ≠ 2 := by
          rw [← window_read' 1 core 0 (by decide)]
          exact hrow
        rw [R11A.uStarMulDigit_head] at hrow'
        exact hrow' h2
    have hcol := two_class_collapse core hc1 hclean
    have hA1 : (2 * Lam 1 * core + 7) % 3 ^ 1 = 0 := by
      rw [pin_iff_core 1 core 7 (by decide), show R10B.riderCore 1 7 1 = 1 from by decide]
      exact hc1
    have hB1 : (2 * Lam 1 * core + 1) % 3 ^ 1 = 0 := by
      rw [pin_iff_core 1 core 1 (by decide), show R10B.riderCore 1 1 1 = 1 from by decide]
      exact hc1
    have hdisj : ¬ ((2 * Lam 2 * core + 7) % 3 ^ 2 = 0 ∧ (2 * Lam 2 * core + 1) % 3 ^ 2 = 0) := by
      rintro ⟨hA, hB⟩
      have h1 := (pin_iff_core 2 core 7 (by decide)).mp hA
      have h2 := (pin_iff_core 2 core 1 (by decide)).mp hB
      rw [show R10B.riderCore 1 7 2 = 4 from by decide] at h1
      rw [show R10B.riderCore 1 1 2 = 7 from by decide] at h2
      omega
    rcases hcol 2 (by omega) with h7 | h1
    · refine Or.inr (Or.inl (fun L hL => ?_))
      by_cases hL2 : 2 ≤ L
      · rcases hcol L hL with hA | hB
        · exact hA
        · exact absurd ⟨h7, pin_descend L 2 core 1 hL (by omega) (by omega) hB⟩ hdisj
      · have hL1 : L = 1 := by omega
        rw [hL1]
        exact hA1
    · refine Or.inr (Or.inr (fun L hL => ?_))
      by_cases hL2 : 2 ≤ L
      · rcases hcol L hL with hA | hB
        · exact absurd ⟨pin_descend L 2 core 7 hL (by omega) (by omega) hA, h1⟩ hdisj
        · exact hB
      · have hL1 : L = 1 := by omega
        rw [hL1]
        exact hB1
  · have hex : ∃ g : Nat, 1 ≤ g ∧ ¬ GenerationClean g core := by
      by_cases hex : ∃ g : Nat, 1 ≤ g ∧ ¬ GenerationClean g core
      · exact hex
      · exact absurd (fun g hg => Classical.byContradiction (fun hcon => hex ⟨g, hg, hcon⟩)) hclean
    obtain ⟨g, hg, hdirty⟩ := hex
    refine Or.inl ?_
    by_cases hwc : ∀ k : Nat, 1 ≤ k → k ≤ g + 1 → d (g + k) (4 ^ (3 ^ g * core)) ≠ 2
    · have hsheet : d (2 * g + 2) (4 ^ (3 ^ g * core)) = 2 := by
        by_cases hs : d (2 * g + 2) (4 ^ (3 ^ g * core)) = 2
        · exact hs
        · exact absurd (And.intro hwc (fun h => hs h) : GenerationClean g core) hdirty
      refine ⟨g, 2 * g + 2, hg, by omega, by omega, ?_, hsheet⟩
      intro q hq
      by_cases hqg : q ≤ g
      · by_cases hq0 : q = 0
        · rw [hq0, member_row_zero g core]; decide
        · rw [show q = (q - 1) + 1 from by omega, member_row_succ g core (q - 1) (by omega)]
          decide
      · obtain ⟨k, hk⟩ : ∃ k, q = g + k := ⟨q - g, by omega⟩
        rw [hk]
        exact hwc k (by omega) (by omega)
    · have hkex : ∃ k : Nat, 1 ≤ k ∧ k ≤ g + 1 ∧ d (g + k) (4 ^ (3 ^ g * core)) = 2 := by
        by_cases hkex : ∃ k : Nat, 1 ≤ k ∧ k ≤ g + 1 ∧ d (g + k) (4 ^ (3 ^ g * core)) = 2
        · exact hkex
        · exact absurd (fun k hk1 hk2 hfire => absurd ⟨k, hk1, hk2, hfire⟩ hkex) hwc
      obtain ⟨k, hk1, hk2, hkfire⟩ := hkex
      have hk' : (k - 1) + 1 = k := by omega
      rw [← hk'] at hkfire
      have hw := window_read' g core (k - 1) (by omega)
      have hbad : k - 1 ≤ g ∧ R11A.uStarMulDigit core (k - 1) = 2 :=
        ⟨by omega, hw.symm.trans hkfire⟩
      obtain ⟨j, ⟨hjg, hju⟩, hmin⟩ :=
        R1A.nat_least_witness (p := fun j => j ≤ g ∧ R11A.uStarMulDigit core j = 2) ⟨k - 1, hbad⟩
      refine ⟨g, g + 1 + j, hg, by omega, by omega, ?_, ?_⟩
      · intro q hq
        by_cases hqg : q ≤ g
        · by_cases hq0 : q = 0
          · rw [hq0, member_row_zero g core]; decide
          · rw [show q = (q - 1) + 1 from by omega, member_row_succ g core (q - 1) (by omega)]
            decide
        · obtain ⟨i, hi⟩ : ∃ i, q = g + 1 + i := ⟨q - g - 1, by omega⟩
          rw [hi, show g + 1 + i = g + (i + 1) from by omega, window_read' g core i (by omega)]
          intro hcon
          have hi2 : i ≤ g ∧ R11A.uStarMulDigit core i = 2 := ⟨by omega, hcon⟩
          have := hmin i hi2
          omega
      · rw [show g + 1 + j = g + (j + 1) from by omega, window_read' g core j (by omega)]
        exact hju

/-- **THE UPGRADED DISPATCH** (the monolith's `omega_lane_dispatch_exact`), under the staircase
law: every three-free core either has a member firing first in the dichotomy band, or is the c4
pin at every level (and all its members fire first at `c4Row s`), or the c7 pin at every level
(and all its members fire first at `c7Row s`). -/
theorem omega_lane_dispatch_exact (H : StaircaseLaw) (core : Nat) (hfree : ¬ 3 ∣ core) :
    (∃ s p : Nat, 1 ≤ s ∧ s + 1 ≤ p ∧ p ≤ 2*s + 2 ∧
       FirstFireAt (4^(3^s * core)) p)
    ∨ ((∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 7) % 3^L = 0) ∧
        ∀ s : Nat, 1 ≤ s → FirstFireAt (4^(3^s * core)) (c4Row s))
    ∨ ((∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 1) % 3^L = 0) ∧
        ∀ s : Nat, 1 ≤ s → FirstFireAt (4^(3^s * core)) (c7Row s)) := by
  rcases dispatch_trichotomy core hfree with hband | h7 | h1
  · exact Or.inl hband
  · exact Or.inr (Or.inl ⟨h7, fun s hs => pinned_classes_die_level H s core hs (h7 (2 * s + 4) (by omega))⟩)
  · exact Or.inr (Or.inr ⟨h1, fun s hs => pinned_classes_die' H s core hs (h1 (2 * s + 3) (by omega))⟩)

/-! ### Part 7 — the 2-of-3 branching -/

/-- THE TOP POSITION OF A LIFT IS LINEAR IN THE LIFT DIGIT: position `L + 1` of
`(c + 3 ^ (L + 1) · t) · Λ_{L + 2}` is `(u + t) % 3`, where `u` is position `L + 1` of `c · u*`
(`t < 3`). -/
theorem lift_top_position (L c t : Nat) (ht : t < 3) :
    trit3 (Lam (L + 2) * (c + 3 ^ (L + 1) * t)) (L + 1) = (R11A.uStarMulDigit c (L + 1) + t) % 3 := by
  rw [trit3_eq, Lam_eq_ustar,
    R11A.digit_mul_ustar (L + 2) (L + 1) (c + 3 ^ (L + 1) * t) (by omega) (by omega)]
  show d (L + 1) ((c + 3 ^ (L + 1) * t) * e (L + 1)) = (d (L + 1) (c * e (L + 1)) + t) % 3
  have hprod : (c + 3 ^ (L + 1) * t) * e (L + 1) = c * e (L + 1) + 3 ^ (L + 1) * (t * e (L + 1)) := by
    nring
  rw [hprod, digit_add_shift (L + 1) (c * e (L + 1)) (t * e (L + 1))]
  have hte : (t * e (L + 1)) % 3 = t := by
    rw [Nat.mul_comm t (e (L + 1)), R14B.mul_congr_mod (e (L + 1)) 1 t 3 (e_mod_three (L + 1)),
      Nat.one_mul, Nat.mod_eq_of_lt ht]
  calc (d (L + 1) (c * e (L + 1)) + t * e (L + 1)) % 3
      = (t * e (L + 1) + d (L + 1) (c * e (L + 1))) % 3 := by rw [Nat.add_comm]
    _ = (t + d (L + 1) (c * e (L + 1))) % 3 :=
      R14B.add_congr_mod (t * e (L + 1)) t (d (L + 1) (c * e (L + 1))) 3
        (by rw [Nat.mod_eq_of_lt ht]; exact hte)
    _ = (d (L + 1) (c * e (L + 1)) + t) % 3 := by rw [Nat.add_comm]

/-- THE LOWER POSITIONS OF A LIFT ARE THOSE OF THE CLASS: for `j < L`, position `j + 1` of
`(c + 3 ^ (L + 1) · t) · Λ_{j + 2}` is position `j + 1` of `c · Λ_{j + 2}` (position `L + 1`
is the one that moves; `lift_top_position`). -/
theorem lift_low_position (L c t j : Nat) (hj : j < L) :
    trit3 (Lam (j + 2) * (c + 3 ^ (L + 1) * t)) (j + 1) = trit3 (Lam (j + 2) * c) (j + 1) := by
  rw [trit3_eq, trit3_eq, Lam_eq_ustar,
    R11A.digit_mul_ustar (j + 2) (j + 1) (c + 3 ^ (L + 1) * t) (by omega) (by omega),
    R11A.digit_mul_ustar (j + 2) (j + 1) c (by omega) (by omega)]
  show d (j + 1) ((c + 3 ^ (L + 1) * t) * e (j + 1)) = d (j + 1) (c * e (j + 1))
  have hprod : (c + 3 ^ (L + 1) * t) * e (j + 1) = c * e (j + 1) + 3 ^ (L + 1) * (t * e (j + 1)) := by
    nring
  rw [hprod]
  exact digit_add_multiple (c * e (j + 1)) (t * e (j + 1)) L (j + 1) (by omega)

/-- **2-OF-3 BRANCHING, THE CORRECTED FORM** (the monolith's `omega_survivor_two_children` with
the lifts `c + 3 ^ (L + 1) · t` in place of `c + 3 ^ L · t`): if `c ≡ 1 [MOD 3]` and positions
`1 .. L` of `c · Λ` are free of the digit 2, then exactly two of the three lifts
`c + 3 ^ (L + 1) · t` (`t = 0, 1, 2`) keep positions `1 .. L + 1` free of the digit 2.  REFUTED
FORM: the monolith's lifts `c + 3 ^ L · t` at (L, c) = (1, 7) leave one survivor, not two. -/
theorem omega_survivor_two_children (L c : Nat) (_hc : c % 3 = 1)
    (h : ∀ j : Nat, 1 ≤ j → j ≤ L → trit3 (Lam (j+1) * c) j ≠ 2) :
    ((List.range 3).filter (fun t =>
        (List.range (L+1)).all (fun k =>
          trit3 (Lam (k+2) * (c + 3 ^ (L + 1) * t)) (k+1) != 2))).length = 2 := by
  have hu : R11A.uStarMulDigit c (L + 1) < 3 := R11A.uStarMulDigit_lt c (L + 1)
  refine Eq.trans (length_eq_of_mem _ ((List.range 3).filter (fun t =>
      (R11A.uStarMulDigit c (L + 1) + t) % 3 != 2)) (nodup_filter _ _ List.nodup_range)
    (nodup_filter _ _ List.nodup_range) ?_) (filter_two_of_three _ hu)
  intro t
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨ht, hall⟩
    refine ⟨ht, ?_⟩
    have hL := List.all_eq_true.mp hall L (List.mem_range.mpr (by omega))
    have hne : trit3 (Lam (L + 2) * (c + 3 ^ (L + 1) * t)) (L + 1) ≠ 2 := bne_iff_ne.mp hL
    rw [lift_top_position L c t ht] at hne
    exact bne_iff_ne.mpr hne
  · rintro ⟨ht, hb⟩
    have hne : (R11A.uStarMulDigit c (L + 1) + t) % 3 ≠ 2 := bne_iff_ne.mp hb
    refine ⟨ht, ?_⟩
    rw [List.all_eq_true]
    intro k hk
    have hk1 : k < L + 1 := List.mem_range.mp hk
    rcases Nat.lt_or_ge k L with hkL | hkL
    · rw [lift_low_position L c t k (by omega)]
      exact bne_iff_ne.mpr (h (k + 1) (by omega) (by omega))
    · have hkE : k = L := by omega
      rw [hkE, lift_top_position L c t ht]
      exact bne_iff_ne.mpr hne

/-! ### Part 8 — the module's final statement -/

/-- NAMED HYPOTHESIS (the monolith's `omega_position_third`): for `k ≥ 2`, exactly `3 ^ (k − 2)`
unit classes below `3 ^ k` fire at window position `k − 1`.  Verified by exact arithmetic; not
proved here. -/
def PositionThird : Prop := ∀ k : Nat, 2 ≤ k →
    ((List.range (3^k)).filter
        (fun c => c % 3 == 1 && trit3 (Lam k * c) (k-1) == 2)).length
      = 3^(k-2)

/-- NAMED HYPOTHESIS (the monolith's `omega_survivor_count`): for `s ≥ 1`, exactly `2 ^ (s + 1)`
unit classes below `3 ^ (s + 2)` survive generation `s`.  Verified by exact arithmetic; not proved
here. -/
def SurvivorCount : Prop := ∀ s : Nat, 1 ≤ s →
    ((List.range (3^(s+2))).filter
        (fun c => c % 3 == 1 && wssSurvivor s c)).length = 2^(s+1)

/-- THE CENSUS OF THE SURVIVORS (the monolith's `no_third_class`): for `s ≥ 1`, exactly four
unit classes below `3 ^ (s + 2)` survive all generations `1 .. s`.  PROVED in Part 9
(`no_third_class`). -/
def NoThirdClass : Prop := ∀ s : Nat, 1 ≤ s →
    ((List.range (3^(s+2))).filter
        (fun c => c % 3 == 1 && allGenSurvivor s c)).length = 4

/-! ### Part 9 — the census of the all-generation survivors (the proof of `NoThirdClass`) -/

/-- A survivor pattern at generation `s`: digit 0 is 1, digit 1 is `t1`, digits `2 .. s` are 1
and digit `s + 1` is `t2` (`digits_survivorY`). -/
def survivorY (s t1 t2 : Nat) : Nat := (1 + 3 * t1) + 9 * R6C.rep (s + 1 - 2) + 3 ^ (s + 1) * t2

/-- The class of a survivor pattern: the inverse image of `survivorY s t1 t2` under the unit
`u*` modulo `3 ^ (s + 2)`. -/
def survivorC (s t1 t2 : Nat) : Nat := (R11A.ustarInv (s + 2) * survivorY s t1 t2) % 3 ^ (s + 2)

/-- `9 · 3 ^ (s − 1) = 3 ^ (s + 1)` for `s ≥ 1`. -/
theorem pow_succ_two (s : Nat) (hs : 1 ≤ s) : 3 ^ (s + 1) = 9 * 3 ^ (s + 1 - 2) := by
  rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_add]
  congr 1
  omega

/-- The survivor patterns lie below `3 ^ (s + 2)`. -/
theorem survivorY_lt (s t1 t2 : Nat) (hs : 1 ≤ s) (ht1 : t1 < 2) (ht2 : t2 < 3) :
    survivorY s t1 t2 < 3 ^ (s + 2) := by
  have hrep := R6C.rep_lt (s + 1 - 2)
  have h9 := pow_succ_two s hs
  have hpow : 3 ^ (s + 2) = 3 ^ (s + 1) * 3 := Nat.pow_succ 3 (s + 1)
  have hZ : (1 + 3 * t1) + 9 * R6C.rep (s + 1 - 2) < 3 ^ (s + 1) := by omega
  rcases (show t2 = 0 ∨ t2 = 1 ∨ t2 = 2 by omega) with rfl | rfl | rfl
  · unfold survivorY
    rw [Nat.mul_zero, Nat.add_zero]
    omega
  · unfold survivorY
    rw [Nat.mul_one]
    omega
  · unfold survivorY
    omega

/-- THE DIGITS OF A SURVIVOR PATTERN. -/
theorem digits_survivorY (s t1 t2 : Nat) (hs : 1 ≤ s) (ht1 : t1 < 2) (ht2 : t2 < 3) :
    d 0 (survivorY s t1 t2) = 1 ∧ d 1 (survivorY s t1 t2) = t1 ∧
      (∀ i : Nat, 2 ≤ i → i ≤ s → d i (survivorY s t1 t2) = 1) ∧
      d (s + 1) (survivorY s t1 t2) = t2 := by
  have ha : (1 + 3 * t1) % 3 = 1 := by omega
  have halt : 1 + 3 * t1 < 7 := by omega
  have hlb := digits_low_block (s + 1) (1 + 3 * t1) ha halt
  have hdigit : ∀ i : Nat, i ≤ s →
      d i (survivorY s t1 t2) = d i ((1 + 3 * t1) + 9 * R6C.rep (s + 1 - 2)) := by
    intro i hi
    exact digit_add_multiple (1 + 3 * t1 + 9 * R6C.rep (s + 1 - 2)) t2 s i (by omega)
  have htop : d (s + 1) (survivorY s t1 t2) = t2 := by
    unfold survivorY
    rw [digit_add_shift (s + 1) ((1 + 3 * t1) + 9 * R6C.rep (s + 1 - 2)) t2]
    have h0 : d (s + 1) ((1 + 3 * t1) + 9 * R6C.rep (s + 1 - 2)) = 0 := by
      have hX := hlb.2.2 (s + 1 - 2)
      rw [show 2 + (s + 1 - 2) = s + 1 from by omega] at hX
      rw [hX, R6C.rep_digit, if_neg (show ¬ s + 1 - 2 < s + 1 - 2 from by omega)]
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt ht2]
  refine ⟨(hdigit 0 (by omega)).trans hlb.1, ?_, ?_, htop⟩
  · rw [hdigit 1 (by omega), hlb.2.1]
    omega
  · intro i hi2 his
    have hX := hlb.2.2 (i - 2)
    rw [show 2 + (i - 2) = i from by omega] at hX
    rw [hdigit i his, hX, R6C.rep_digit, if_pos (show i - 2 < s + 1 - 2 by omega)]

/-- THE CLASS OF A PATTERN READS THE PATTERN: `u* · survivorC ≡ survivorY [MOD 3 ^ (s + 2)]`. -/
theorem survivorC_mul (s t1 t2 : Nat) :
    R11A.ustar (s + 2) * survivorC s t1 t2 % 3 ^ (s + 2) = survivorY s t1 t2 % 3 ^ (s + 2) := by
  have hinv := (R11A.ustarInv_spec (s + 2) (by omega)).2
  unfold survivorC
  rw [R11A.mul_mod_right_cancel, R11A.mul_inv_cancel _ _ _ _ hinv]

/-- The classes lie below `3 ^ (s + 2)`. -/
theorem survivorC_lt (s t1 t2 : Nat) : survivorC s t1 t2 < 3 ^ (s + 2) :=
  Nat.mod_lt _ (three_pow_pos _)

/-- DIGITS OF THE CLASS ARE DIGITS OF THE PATTERN. -/
theorem survivorC_digit (s t1 t2 : Nat) (hs : 1 ≤ s) (ht1 : t1 < 2) (ht2 : t2 < 3) (i : Nat)
    (hi : i < s + 2) : R11A.uStarMulDigit (survivorC s t1 t2) i = d i (survivorY s t1 t2) := by
  rw [← R11A.digit_mul_ustar (s + 2) i (survivorC s t1 t2) (by omega) hi]
  exact digit_eq_of_mod (k := s + 2) (p := i) (by omega) (survivorC_mul s t1 t2)

/-- The class of a survivor pattern is a unit class. -/
theorem survivorC_unit (s t1 t2 : Nat) (hs : 1 ≤ s) (ht1 : t1 < 2) (ht2 : t2 < 3) :
    survivorC s t1 t2 % 3 = 1 := by
  rw [← R11A.uStarMulDigit_head, survivorC_digit s t1 t2 hs ht1 ht2 0 (by omega),
    (digits_survivorY s t1 t2 hs ht1 ht2).1]

/-- THE FOUR CLASSES SURVIVE EVERY GENERATION `1 .. s`. -/
theorem survivorC_survives (s t1 t2 : Nat) (hs : 1 ≤ s) (ht1 : t1 < 2) (ht2 : 1 ≤ t2) (ht2' : t2 < 3) :
    allGenSurvivor s (survivorC s t1 t2) = true := by
  have hd := digits_survivorY s t1 t2 hs ht1 ht2'
  have hu := survivorC_digit s t1 t2 hs ht1 ht2'
  have hc := survivorC_unit s t1 t2 hs ht1 ht2'
  refine (allGenSurvivor_iff s (survivorC s t1 t2) hc).mpr (fun g hg1 hgs => ?_)
  refine (generationClean_iff g (survivorC s t1 t2) hg1 hc).mpr ⟨fun i _hi => ?_, ?_⟩
  · rw [hu i (by omega)]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [hd.1]; decide
      · rw [hd.2.1]; omega
    · rw [hd.2.2.1 i hi2 (by omega)]; decide
  · rw [hu (g + 1) (by omega)]
    rcases Nat.lt_or_ge (g + 1) (s + 1) with hlt | hge
    · rw [hd.2.2.1 (g + 1) (by omega) (by omega)]; decide
    · rw [show g + 1 = s + 1 from by omega, hd.2.2.2]
      omega

/-- MULTIPLICATION BY THE UNIT `u*` CANCELS MODULO `3 ^ n`. -/
theorem ustar_mul_cancel (n : Nat) (hn : 1 ≤ n) (x z : Nat)
    (h : R11A.ustar n * x % 3 ^ n = R11A.ustar n * z % 3 ^ n) : x % 3 ^ n = z % 3 ^ n := by
  have hinv := (R11A.ustarInv_spec n hn).2
  have key : ∀ w : Nat, R11A.ustar n * (R11A.ustarInv n * w) % 3 ^ n = w % 3 ^ n :=
    fun w => R11A.mul_inv_cancel _ _ _ _ hinv
  have hstep : R11A.ustar n * (R11A.ustarInv n * x) % 3 ^ n
      = R11A.ustar n * (R11A.ustarInv n * z) % 3 ^ n := by
    rw [show R11A.ustar n * (R11A.ustarInv n * x) = R11A.ustar n * x * R11A.ustarInv n from by nring,
      show R11A.ustar n * (R11A.ustarInv n * z) = R11A.ustar n * z * R11A.ustarInv n from by nring,
      R14B.mul_congr_mod (R11A.ustar n * x) (R11A.ustar n * z) (R11A.ustarInv n) (3 ^ n) h]
  exact (key x).symm.trans (hstep.trans (key z))

/-- THE FOUR CLASSES ARE DISTINCT: a class determines its pattern digits. -/
theorem survivorC_inj (s t1 t2 t1' t2' : Nat) (hs : 1 ≤ s) (ht1 : t1 < 2) (ht2 : t2 < 3)
    (ht1' : t1' < 2) (ht2' : t2' < 3) (h : survivorC s t1 t2 = survivorC s t1' t2') :
    t1 = t1' ∧ t2 = t2' := by
  have hy : survivorY s t1 t2 = survivorY s t1' t2' := by
    have h1 := survivorC_mul s t1 t2
    have h2 := survivorC_mul s t1' t2'
    rw [h] at h1
    have hmod : survivorY s t1 t2 % 3 ^ (s + 2) = survivorY s t1' t2' % 3 ^ (s + 2) :=
      h1.symm.trans h2
    exact (Nat.mod_eq_of_lt (survivorY_lt s t1 t2 hs ht1 ht2)).symm.trans
      (hmod.trans (Nat.mod_eq_of_lt (survivorY_lt s t1' t2' hs ht1' ht2')))
  have hd := digits_survivorY s t1 t2 hs ht1 ht2
  have hd' := digits_survivorY s t1' t2' hs ht1' ht2'
  have e1 : d 1 (survivorY s t1 t2) = d 1 (survivorY s t1' t2') := by rw [hy]
  have e2 : d (s + 1) (survivorY s t1 t2) = d (s + 1) (survivorY s t1' t2') := by rw [hy]
  rw [hd.2.1, hd'.2.1] at e1
  rw [hd.2.2.2, hd'.2.2.2] at e2
  exact ⟨e1, e2⟩

/-- EVERY ALL-GENERATION SURVIVOR BELOW `3 ^ (s + 2)` IS ONE OF THE FOUR CLASSES. -/
theorem survivor_eq_core (s c : Nat) (hs : 1 ≤ s) (hlt : c < 3 ^ (s + 2)) (hc : c % 3 = 1)
    (hall : allGenSurvivor s c = true) :
    ∃ t1 t2 : Nat, t1 < 2 ∧ 1 ≤ t2 ∧ t2 < 3 ∧ c = survivorC s t1 t2 := by
  have hn : 1 ≤ s + 2 := by omega
  have hcl : ∀ g : Nat, 1 ≤ g → g ≤ s → GenerationClean g c := (allGenSurvivor_iff s c hc).mp hall
  have hu : ∀ i : Nat, i < s + 2 →
      d i (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) = R11A.uStarMulDigit c i := by
    intro i hi
    rw [← R11A.digit_mul_ustar (s + 2) i c hn hi]
    exact digit_eq_of_mod (k := s + 2) (p := i) (by omega) (Nat.mod_mod _ _)
  have hu0 : R11A.uStarMulDigit c 0 = 1 := by rw [R11A.uStarMulDigit_head]; exact hc
  have hu1 : R11A.uStarMulDigit c 1 < 2 := by
    have hne := ((generationClean_iff 1 c (by omega) hc).mp (hcl 1 (by omega) (by omega))).1 1
      (Nat.le_refl 1)
    have hlt := R11A.uStarMulDigit_lt c 1
    omega
  have humid : ∀ i : Nat, 2 ≤ i → i ≤ s → R11A.uStarMulDigit c i = 1 := by
    intro i hi2 his
    have hne2 := ((generationClean_iff i c (by omega) hc).mp (hcl i (by omega) (by omega))).1 i
      (Nat.le_refl i)
    have hne0 := ((generationClean_iff (i - 1) c (by omega) hc).mp (hcl (i - 1) (by omega) (by omega))).2
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hne0
    have hlt := R11A.uStarMulDigit_lt c i
    omega
  have hutop : R11A.uStarMulDigit c (s + 1) ≠ 0 :=
    ((generationClean_iff s c hs hc).mp (hcl s hs (Nat.le_refl s))).2
  obtain ⟨t1, ht1def⟩ : ∃ t1, R11A.uStarMulDigit c 1 = t1 := ⟨_, rfl⟩
  obtain ⟨t2, ht2def⟩ : ∃ t2, R11A.uStarMulDigit c (s + 1) = t2 := ⟨_, rfl⟩
  have ht1 : t1 < 2 := by omega
  have ht2 : t2 < 3 := by
    have hlt := R11A.uStarMulDigit_lt c (s + 1)
    omega
  have hd := digits_survivorY s t1 t2 hs ht1 ht2
  have hyd : ∀ p : Nat, p ≤ s + 1 →
      d p (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) = d p (survivorY s t1 t2) := by
    intro p hp
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · rcases Nat.lt_or_ge p 1 with hp1 | hp1
      · have hp0 : p = 0 := by omega
        rw [hp0, hu 0 (by omega), hu0, hd.1]
      · have hp1' : p = 1 := by omega
        rw [hp1', hu 1 (by omega), ht1def, hd.2.1]
    · rcases Nat.lt_or_ge p (s + 1) with hps | hps
      · rw [hu p (by omega), humid p hp2 (by omega), hd.2.2.1 p hp2 (by omega)]
      · have hpE : p = s + 1 := by omega
        rw [hpE, hu (s + 1) (by omega), ht2def, hd.2.2.2]
  have hmod : R11A.ustar (s + 2) * c % 3 ^ (s + 2) % 3 ^ (s + 2)
      = survivorY s t1 t2 % 3 ^ (s + 2) := R5B.mod_eq_of_digits (s + 1) _ _ hyd
  have hyy : R11A.ustar (s + 2) * c % 3 ^ (s + 2) = survivorY s t1 t2 :=
    (Nat.mod_eq_of_lt (Nat.mod_lt _ (three_pow_pos _))).symm.trans
      (hmod.trans (Nat.mod_eq_of_lt (survivorY_lt s t1 t2 hs ht1 ht2)))
  have hcore : R11A.ustar (s + 2) * c % 3 ^ (s + 2)
      = R11A.ustar (s + 2) * survivorC s t1 t2 % 3 ^ (s + 2) := by
    rw [survivorC_mul, Nat.mod_eq_of_lt (survivorY_lt s t1 t2 hs ht1 ht2)]
    exact hyy
  have hcmod : c % 3 ^ (s + 2) = survivorC s t1 t2 % 3 ^ (s + 2) :=
    ustar_mul_cancel (s + 2) (by omega) c (survivorC s t1 t2) hcore
  refine ⟨t1, t2, ht1, ?_, ht2, ?_⟩
  · omega
  · exact (Nat.mod_eq_of_lt hlt).symm.trans (hcmod.trans (Nat.mod_eq_of_lt (survivorC_lt s t1 t2)))

/-- **NO THIRD CLASS** (the monolith's `no_third_class`): for `s ≥ 1` exactly four unit classes
below `3 ^ (s + 2)` survive all generations `1 .. s`: the classes of the four survivor patterns
`(t1, t2) ∈ {0, 1} × {1, 2}`. -/
theorem no_third_class : NoThirdClass := by
  intro s hs
  have hmem : ∀ c : Nat,
      (c ∈ (List.range (3^(s+2))).filter (fun c => c % 3 == 1 && allGenSurvivor s c)) ↔
        c ∈ (List.range 4).map (fun i => survivorC s (i / 2) (i % 2 + 1)) := by
    intro c
    rw [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨hlt, hpred⟩
      obtain ⟨hbe, hall⟩ := Bool.and_eq_true _ _ |>.mp hpred
      have hc : c % 3 = 1 := beq_iff_eq.mp hbe
      obtain ⟨t1, t2, ht1, ht2a, ht2b, hce⟩ := survivor_eq_core s c hs hlt hc hall
      refine ⟨2 * t1 + (t2 - 1), List.mem_range.mpr (by omega), ?_⟩
      show survivorC s ((2 * t1 + (t2 - 1)) / 2) ((2 * t1 + (t2 - 1)) % 2 + 1) = c
      rw [show (2 * t1 + (t2 - 1)) / 2 = t1 from by omega,
        show (2 * t1 + (t2 - 1)) % 2 + 1 = t2 from by omega]
      exact hce.symm
    · rintro ⟨i, hi, hce⟩
      have hi4 : i < 4 := List.mem_range.mp hi
      have hu := survivorC_unit s (i / 2) (i % 2 + 1) hs (by omega) (by omega)
      have hs' := survivorC_survives s (i / 2) (i % 2 + 1) hs (by omega) (by omega) (by omega)
      have hpred : (fun c => c % 3 == 1 && allGenSurvivor s c) (survivorC s (i / 2) (i % 2 + 1)) = true := by
        show (survivorC s (i / 2) (i % 2 + 1) % 3 == 1 && allGenSurvivor s (survivorC s (i / 2) (i % 2 + 1))) = true
        exact (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hu, hs'⟩
      have hilt := survivorC_lt s (i / 2) (i % 2 + 1)
      rw [hce] at hilt hpred
      exact ⟨hilt, hpred⟩
  have hnodup : ((List.range 4).map (fun i => survivorC s (i / 2) (i % 2 + 1))).Nodup :=
    nodup_map_of_inj _ (List.range 4) List.nodup_range (fun a ha b hb hab => by
      have ha4 : a < 4 := List.mem_range.mp ha
      have hb4 : b < 4 := List.mem_range.mp hb
      obtain ⟨e1, e2⟩ := survivorC_inj s (a / 2) (a % 2 + 1) (b / 2) (b % 2 + 1) hs (by omega)
        (by omega) (by omega) (by omega) hab
      omega)
  exact (length_eq_of_mem _ ((List.range 4).map (fun i => survivorC s (i / 2) (i % 2 + 1)))
    (nodup_filter _ _ List.nodup_range) hnodup hmem).trans (by rw [List.length_map, List.length_range])

/-- NAMED HYPOTHESIS (the socket `Λ ∉ ℚ` of the monolith): no natural number is thin for a pinned
rider.  Not proved here; it makes the lane `R6A.ParityStaircaseLane` hold. -/
def NoNaturalPin : Prop := ¬ ∃ u m' : Nat, (m' = 7 ∨ m' = 1) ∧ R6A.Thin 1 m' u

/-- THE LANE FROM THE SOCKET.  If no natural number is thin for a pinned rider, the lane
`R6A.ParityStaircaseLane` holds (its hypothesis is contradictory). -/
theorem lane_of_no_natural_pin (H : NoNaturalPin) : R6A.ParityStaircaseLane := by
  intro m c k j hcov s m' hr hthin
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ⟨j * 4 ^ c, 7, Or.inl rfl, hthin⟩ H
  · exact absurd ⟨j * 4 ^ c, 1, Or.inr rfl, hthin⟩ H

/-- **THE MODULE'S FINAL STATEMENT.**  Under the staircase law: (1) every member of a pinned
class at a generation `s ≥ 3` is loud, its first digit 2 at the staircase row; (2) every three-free
core dies in the dichotomy band or is a pin at every level, and then all its members die at their
rows (`c4Row`, `c7Row`); (3) the pinned classes at level 5 are the two rider cores 58 and 43;
(4) what does not follow: the lane `R6A.ParityStaircaseLane` speaks about natural cores thin at
EVERY level, which exist exactly when `¬ NoNaturalPin`; the lane follows from `NoNaturalPin`
(`lane_of_no_natural_pin`) and from nothing proved here. -/
theorem final_statement (H : StaircaseLaw) :
    (∀ s core : Nat, 3 ≤ s →
        ((2 * Lam (2*s+3) * core + 7) % 3^(2*s+3) = 0 ∨
         (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0) →
      ¬ R4D.Shadow (3 ^ s * core)) ∧
    (∀ core : Nat, ¬ 3 ∣ core →
      (∃ s p : Nat, 1 ≤ s ∧ s + 1 ≤ p ∧ p ≤ 2*s + 2 ∧ ¬ R4D.Shadow (3 ^ s * core)) ∨
      ((∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 7) % 3^L = 0) ∧
        ∀ s : Nat, 1 ≤ s → ¬ R4D.Shadow (3 ^ s * core)) ∨
      ((∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 1) % 3^L = 0) ∧
        ∀ s : Nat, 1 ≤ s → ¬ R4D.Shadow (3 ^ s * core))) ∧
    (∀ core : Nat, (2 * Lam 5 * core + 7) % 3 ^ 5 = 0 → core % 3 ^ 5 = R10B.riderCore 1 7 5) ∧
    (∀ core : Nat, (2 * Lam 5 * core + 1) % 3 ^ 5 = 0 → core % 3 ^ 5 = R10B.riderCore 1 1 5) ∧
    (NoNaturalPin → R6A.ParityStaircaseLane) := by
  refine ⟨?_, ?_, fun core h => (pin_iff_core 5 core 7 (by decide)).mp h,
    fun core h => (pin_iff_core 5 core 1 (by decide)).mp h, lane_of_no_natural_pin⟩
  · intro s core hs3 h
    obtain ⟨-, hhit⟩ := parity_staircase_death_row H s core hs3 h
    intro hsh
    exact hsh _ hhit
  · intro core hfree
    rcases omega_lane_dispatch_exact H core hfree with ⟨s, p, hs1, hsp, hpb, hfire⟩ | ⟨h7, hdie⟩ | ⟨h1, hdie⟩
    · obtain ⟨-, hhit⟩ := hfire
      exact Or.inl ⟨s, p, hs1, hsp, hpb, fun hsh => hsh p hhit⟩
    · refine Or.inr (Or.inl ⟨h7, fun s hs hsh => ?_⟩)
      obtain ⟨-, hhit⟩ := hdie s hs
      exact hsh _ hhit
    · refine Or.inr (Or.inr ⟨h1, fun s hs hsh => ?_⟩)
      obtain ⟨-, hhit⟩ := hdie s hs
      exact hsh _ hhit

end R16B

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms R16B.Lam_eq_ustar
#print axioms R16B.Lam_mod_three
#print axioms R16B.Lam_stable
#print axioms R16B.trit3_eq
#print axioms R16B.trit_ustar
#print axioms R16B.mul_pow_reduce_mod_three
#print axioms R16B.lteCoeff_assembly
#print axioms R16B.roof_zero
#print axioms R16B.member_low
#print axioms R16B.member_row_zero
#print axioms R16B.member_row_succ
#print axioms R16B.window_read
#print axioms R16B.sheet_read
#print axioms R16B.omega_trit_dichotomy
#print axioms R16B.generationClean_iff
#print axioms R16B.wssSurvivor_iff
#print axioms R16B.allGenSurvivor_iff
#print axioms R16B.doomed_lifts_die
#print axioms R16B.digits_low_block
#print axioms R16B.low_block_mod
#print axioms R16B.residue_congr
#print axioms R16B.two_class_collapse
#print axioms R16B.add_cancel_mod
#print axioms R16B.pins_survive_of_low_block
#print axioms R16B.pins_survive_every_generation
#print axioms R16B.pin_iff_core
#print axioms R16B.pin_descend
#print axioms R16B.pin_representative
#print axioms R16B.two_mul_Lam_five
#print axioms R16B.Lam_five
#print axioms R16B.collapse_level5_slice
#print axioms R16B.riderCore_five
#print axioms R16B.pinned_class_iff
#print axioms R16B.pinned_class_iff'
#print axioms R16B.Lam_eq_cutModB
#print axioms R16B.digits_class
#print axioms R16B.firstFire_of_digitMod
#print axioms R16B.fire_receipt
#print axioms R16B.pin_receipts
#print axioms R16B.digit_receipt_1_58
#print axioms R16B.digit_receipt_1_43
#print axioms R16B.digit_receipt_2_3460
#print axioms R16B.digit_receipt_2_286
#print axioms R16B.digit_receipt_3_10021
#print axioms R16B.digit_receipt_3_12679
#print axioms R16B.digit_receipt_4_10021
#print axioms R16B.digit_receipt_4_52045
#print axioms R16B.digit_receipt_5_187168
#print axioms R16B.digit_receipt_5_937780
#print axioms R16B.digit_receipt_6_187168
#print axioms R16B.digit_receipt_6_4126426
#print axioms R16B.staircase_receipts
#print axioms R16B.parity_staircase_death_row
#print axioms R16B.c4Row_of_three
#print axioms R16B.pinned_classes_die'
#print axioms R16B.pinned_classes_die_level
#print axioms R16B.pinned_classes_die
#print axioms R16B.pinned_die_row5
#print axioms R16B.pinned_die_row6
#print axioms R16B.pin_thin_solution
#print axioms R16B.thin_pin
#print axioms R16B.thin_member_dies
#print axioms R16B.thin_member_dies'
#print axioms R16B.staircase_unbounded
#print axioms R16B.dispatch_trichotomy
#print axioms R16B.omega_lane_dispatch_exact
#print axioms R16B.lift_top_position
#print axioms R16B.lift_low_position
#print axioms R16B.omega_survivor_two_children
#print axioms R16B.final_statement
#print axioms R16B.lane_of_no_natural_pin
#print axioms R16B.survivorY_lt
#print axioms R16B.digits_survivorY
#print axioms R16B.survivorC_mul
#print axioms R16B.survivorC_lt
#print axioms R16B.survivorC_digit
#print axioms R16B.survivorC_unit
#print axioms R16B.survivorC_survives
#print axioms R16B.ustar_mul_cancel
#print axioms R16B.survivorC_inj
#print axioms R16B.survivor_eq_core
#print axioms R16B.no_third_class
