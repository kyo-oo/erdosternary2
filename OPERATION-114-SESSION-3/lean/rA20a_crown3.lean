/-
rA20a_crown3.lean — SELECTOR ROUND r20a — THE THIRD CROWN: THE OPEN PROPOSITION IN EVERY FORM THE
LANE HAS PROVED, THE LEDGERS OF ROUND 20, THE PORTRAIT OF A SHADOW AND THE REMAINING PROPOSITION
(Operation 114, session 3).

Lean 4.33.0-rc2 core only.  This file imports the two earlier crowns (`r9a_crown`, `rA14c_crown2`),
the three audits (`rA12b_audit`, `rA17c_audit2`), the deep receipts (`rA15b_deep24`) and the
modules of rounds 15 to 20 (`rA15a_tower`, `rA15d_adjacent`, `rA16a_sixexclusions`,
`rA16b_parity`, `rA16c_socket`, `rA17a_neglane`, `rA17b_rowlattice`, `rA17d_dust`,
`rA18c_ghostray`, `rA18d_mahler`, `rA19a_quietarith`, `rA19b_towerhalf`, `rA20b_census`).
Branch cut from the lane head 0ba6d402; the lane head merged before the last compile run is
f41456ea (it brought the modules `rA18b_kernel12` (R18B), `rA19c_audit3` (R19C) and
`rA20c_towerdata` (R20C), used in Part 6).  No new mathematics: every proof is an assembly of theorems of the lane
and elementary arithmetic on closed numerals.  No placeholders, no new axioms, no kernel-bypass
tactics, no kernel evaluation beyond closed constants (the quiet numbers 10, 31, 37, 253, 271 and
1000 through `R1D.quiet_of_lt`, bounds such as `7 < 3 ^ 9`), no `exponentiation.threshold`.

Vocabulary of the lane.  `d p x = x / 3 ^ p % 3` (LSB-indexed ternary digit).  The modules R1A, R1B,
R1D, R4D, R8A, R19A each define `quiet x := ∀ p, d p x ≠ 2` in their own namespace; the definitions
are the same expression and a proof of one is passed to a theorem expecting another (`R14C.quiet_vocab`,
`R19A.quiet_iff_r1d`).  A SHADOW is `R4D.Shadow m := R4D.quiet (4 ^ m)`.  The gate is
`R1D.Gate := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)`.  `quietN n r` (quiet_tree) says that the columns
0 .. n − 1 of `4 ^ r` carry no digit 2.

Contents.
  Part 1 — THE EQUIVALENCES (`ledger_equivalent_3`): twenty-six statements, each proved equivalent
    to the gate: the monolith's statement, the tree gate, the omega tail, the two sockets (the
    selector socket `R6A.ustar_socket` and the u* socket `R16C.ustar_socket`), the clean-word
    equation, the three selectors, the two faces (with and without the exclusion v ≠ 4), the three
    selector lanes, the staircase and u* lanes (the six-exclusion lane is a theorem), the
    even-exponent statement, the remaining content, the floor identity, the one-lane form, the
    family decomposition (`RowExact 5 ∧ TowerHalf`), the two-family forms, the statement in quiet
    numbers, the set forms and the existential digit form, and the monolith's crown object
    `R18D.MahlerCrown` (proved equivalent here).
  Part 2 — THE HYPOTHESES STRONGER THAN THE GATE (`ledger_stronger_3`): every implication to the
    gate without a proved converse: the kill bound, the windows, the ratio law, the climb, the
    verbatim tower primitive with the row half, the staircase law with the residual ghost
    compression, the residual ghost compression with no natural pin, the six-exclusion assembly,
    the Mahler input with the scaled compression, the two ghost-ray hypotheses, the u* socket with
    the bridge, and the thin-core hypotheses with the u* lane; with the proved relations between
    them.
  Part 3 — THE REFUTED STATEMENTS (`ledger_refuted_3`): every refuted statement of the lane with
    its counterexample theorem, rounds 12 to 20.
  Part 4 — THE OPEN CONSEQUENCES OF THE GATE (`ledger_open_consequences_3`): what the gate
    implies, with no proved converse; the open converse of the climb as the lane proves it.
  Part 5 — THE PORTRAIT OF A SHADOW (`shadow_portrait_3`): the full portrait of round 14 and the
    conditions of rounds 15 to 20.
  Part 6 — THE MODULES OF THE MERGED LANE HEAD: the kernel base 3 ^ 13 (`kernel_base_thirteen`,
    `shadow_ge_three_pow_thirteen`, the kill receipts and the pair receipts below the base,
    `refuted_and_pairs_kernel`), the tower half below 3 ^ 12, the positive face of the gate and
    the relations and refutations of the third audit.
  Part 7 — THE REMAINING PROPOSITION (`the_remaining_proposition`) and THE FINAL LEDGER (round 20).

Status words used below (each one is backed by a theorem of this file or of the lane):
  EQUIVALENT — both directions are proved;
  STRONGER — the implication to the gate is proved, the converse is not;
  CONSEQUENCE — the gate implies the statement, the converse is not proved;
  REFUTED — a counterexample theorem negates the statement;
  THEOREM — the statement is proved without hypothesis;
  OPEN — neither the statement nor its negation is proved.

Exact arithmetic (`../scripts/r20a_check.py`, `python3 -I`; every listed statement on all K < 3 ^ 12):
the shadows below 3 ^ 12 are exactly 0, 1, 4, so the gate and every EQUIVALENT statement hold on
that range, the STRONGER hypotheses hold on it, the CONSEQUENCES hold on it and the REFUTED
statements fail exactly at the counterexamples recorded in Part 3.
-/

import r9a_crown
import rA12b_audit
import rA14c_crown2
import rA15a_tower
import rA15b_deep24
import rA15d_adjacent
import rA16a_sixexclusions
import rA16b_parity
import rA16c_socket
import rA17a_neglane
import rA17b_rowlattice
import rA17c_audit2
import rA17d_dust
import rA18c_ghostray
import rA18d_mahler
import rA19a_quietarith
import rA19b_towerhalf
import rA20b_census
import rA18b_kernel12
import rA19c_audit3
import rA20c_towerdata

namespace R20A

/-! ### Part 1 — the equivalences of the gate, rounds 1 to 20 -/

/-- THE GATE IN THE VOCABULARY OF THE QUIET NUMBERS OF ROUND 19.  No exponent K ≥ 5 is quiet
exactly when no power 2 ^ n with n ≥ 9 is a quiet number (`R9A.gate_iff_erdos_ternary_2`,
`R19A.erdos_iff_not_quiet`). -/
theorem gate_iff_no_quiet_two_pow : R1D.Gate ↔ ∀ n : Nat, 9 ≤ n → ¬ R19A.quiet (2 ^ n) :=
  R9A.gate_iff_erdos_ternary_2.trans R19A.erdos_iff_not_quiet

/-- THE GATE IN THE CANTORIAN SET FORM OF THE MONOLITH.  No exponent K ≥ 5 is quiet exactly when
the Cantorian powers of the monolith are precisely the exponents 0, 1 and 4 (`R14B.cantorian_set_iff_erdos`). -/
theorem gate_iff_cantorian_set :
    R1D.Gate ↔ (∀ m : Nat, R14B.CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) :=
  R9A.gate_iff_erdos_ternary_2.trans R14B.cantorian_set_iff_erdos.symm

/-- THE GATE IS THE MONOLITH'S CROWN OBJECT.  `R18D.MahlerCrown` (no Cantorian exponent from 8 on,
every exponent from 8 on owns a digit 2, the act, the tail, the full statement) holds exactly when
no exponent K ≥ 5 is quiet: its field `theAct` is `R10A.EvenLoud`, which is the gate; conversely
the gate gives each of its five fields. -/
theorem mahler_crown_iff_gate : R18D.MahlerCrown ↔ R1D.Gate := by
  constructor
  · intro c
    exact R10A.even_iff_gate.mp c.theAct
  · intro hG
    refine ⟨?_, ?_, R10A.even_iff_gate.mpr hG, (R9A.gate_iff_tailF).mp hG,
      (R9A.gate_iff_erdos_ternary_2).mp hG⟩
    · rintro ⟨K, hK, hC⟩
      exact (R9A.gate_iff_no_shadow.mp hG) K (by omega) ((R14B.cantorian_iff_shadow K).mp hC)
    · intro K hK
      exact R1D.exists_digit_of_not_quiet (4 ^ K) (hG K (by omega))

/-- THE LEDGER OF THE EQUIVALENCES, ROUND 20.  Twenty-six statements, each proved equivalent to the
gate `R1D.Gate`; in order:
  1. the monolith's statement `R1D.ErdosTernary2`;
  2. the tree gate `R2B.TreeGate`;
  3. the omega-shadow wave tail `R8C.TailF`;
  4. the selector socket `R6A.ustar_socket`;
  5. the u* socket of round 16c `R16C.ustar_socket`;
  6. the clean-word equation;
  7. the cut selector;
  8. the state selector;
  9. the general selector;
 10. the two faces (with the exclusion v ≠ 4);
 11. the two faces without the exclusion;
 12. the conjunction of the three selector lanes;
 13. the conjunction of the parity-staircase lane and the u* lane (the six-exclusion lane is a
     theorem, `R16A.six_exclusion_lane`);
 14. the even-exponent statement `R10A.EvenLoud`;
 15. the remaining content of the monolith `R9A.RemainingContent`;
 16. the floor identity (every `4 ^ K` with `8 ≤ K` has a ternary digit 2);
 17. the one-lane form (no exponent from 5 on carries a dust certificate);
 18. the family decomposition `R17B.RowExact 5 ∧ R19B.TowerHalf`;
 19. the two-family form (hard classes from 5 on, positive multiples of 3);
 20. the two-family form with the bound `2 ≤ u`;
 21. the statement in quiet numbers (no power `2 ^ n`, `9 ≤ n`, is quiet);
 22. the set form of the shadows;
 23. the Cantorian set form;
 24. the universal non-shadow statement;
 25. the existential digit form;
 26. the crown object `R18D.MahlerCrown`. -/
theorem ledger_equivalent_3 :
    (R1D.ErdosTernary2 ↔ R1D.Gate) ∧
    (R2B.TreeGate ↔ R1D.Gate) ∧
    (R8C.TailF ↔ R1D.Gate) ∧
    (R6A.ustar_socket ↔ R1D.Gate) ∧
    (R16C.ustar_socket ↔ R1D.Gate) ∧
    ((∀ m : Nat, 5 ≤ m → ∃ q, d q (R9A.cleanQuot m) = 2) ↔ R1D.Gate) ∧
    ((∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∃ L, R1A.ProperCut m L) ↔ R1D.Gate) ∧
    ((∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) ↔ R1D.Gate) ∧
    ((∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False) ↔
      R1D.Gate) ∧
    (((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate) ∧
    (((∀ v, 2 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate) ∧
    ((R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate) ∧
    ((R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate) ∧
    (R10A.EvenLoud ↔ R1D.Gate) ∧
    (R9A.RemainingContent ↔ R1D.Gate) ∧
    ((∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false) ↔ R1D.Gate) ∧
    ((¬ ∃ K : Nat, 5 ≤ K ∧ R17D.DustCertificate K) ↔ R1D.Gate) ∧
    ((R17B.RowExact 5 ∧ R19B.TowerHalf) ↔ R1D.Gate) ∧
    (((∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧
      (∀ u, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2)) ↔ R1D.Gate) ∧
    (((∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧
      (∀ u, 2 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2)) ↔ R1D.Gate) ∧
    ((∀ n : Nat, 9 ≤ n → ¬ R19A.quiet (2 ^ n)) ↔ R1D.Gate) ∧
    ((∀ m, R4D.Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) ↔ R1D.Gate) ∧
    ((∀ m : Nat, R14B.CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) ↔ R1D.Gate) ∧
    ((∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m) ↔ R1D.Gate) ∧
    ((∀ K : Nat, 5 ≤ K → ∃ p : Nat, d p (4 ^ K) = 2) ↔ R1D.Gate) ∧
    (R18D.MahlerCrown ↔ R1D.Gate) :=
  ⟨R9A.gate_iff_erdos_ternary_2.symm, R9A.gate_iff_tree_gate.symm, R9A.gate_iff_tailF.symm,
    R9A.gate_iff_socket.symm, R16C.ustar_socket_iff_gate, R9A.gate_iff_clean_word_equation.symm,
    R12B.cut_selector_iff_gate, R12B.state_selector_iff_gate, R12B.selector_iff_gate,
    R12B.faces_iff_gate, R12B.faces_full_iff_gate, R12B.lanes_iff_gate,
    R16A.gate_iff_stair_ustar.symm, R10A.even_iff_gate, R9A.remaining_content_iff_gate,
    R17D.floor_identity.symm, R17D.gate_of_one_lane.symm, R19B.gate_iff_row_and_tower_half.symm,
    R20B.gate_two_families.symm, R20B.gate_two_families_two.symm, gate_iff_no_quiet_two_pow.symm,
    R9A.gate_iff_shadow_set.symm, gate_iff_cantorian_set.symm, R9A.gate_iff_no_shadow.symm,
    R17D.gate_iff_exists_digit.symm, mahler_crown_iff_gate⟩

/-! ### Part 2 — the hypotheses stronger than the gate -/

/-- THE LEDGER OF THE HYPOTHESES STRONGER THAN THE GATE, ROUND 20.  Each conjunct is an implication
whose conclusion is the gate and whose converse is not proved; in order:
  1. the candidate kill bound `R7C.KillBound5`;
  2. the window f = id `R12B.WindowId`;
  3. some sub-linear window;
  4. the candidate ratio law `R8A.TwoadicRatio`;
  5. the climb `R10A.Climb`;
  6. the verbatim tower primitive with the row half `R17B.RowExact 5`;
  7. the staircase law with the residual ghost compression;
  8. the residual ghost compression with `NoNaturalPin`;
  9. the six-exclusion assembly: the two firing hypotheses and the residual ghost compression
     (`R16A.full_erdos_of_six_exclusions`);
 10. the Mahler input with the scaled compression;
 11. the residual ghost compression with "no natural ghost ray dodges the window";
 12. the residual ghost compression with "no three-free core is a ghost ray";
 13. the u* socket with the bridge `ShadowCoreRides`;
 14. `NoThinCore` with the u* lane;
 15. `NoNaturalPin` with the u* lane;
 16. the residual ghost compression with `NoThinCore`.
Then the proved relations between these hypotheses: the kill bound gives the window f = id, the
verbatim tower primitive gives the corrected one, the residual ghost compression gives the scaled
compression, the staircase law gives the four firing hypotheses of R16A, and `NoNaturalPin` gives
the parity-staircase lane. -/
theorem ledger_stronger_3 :
    (R7C.KillBound5 → R1D.Gate) ∧
    (R12B.WindowId → R1D.Gate) ∧
    ((∃ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)) →
      R1D.Gate) ∧
    (R8A.TwoadicRatio → R1D.Gate) ∧
    (R10A.Climb → R1D.Gate) ∧
    (R15A.tailF_tower_primitive → R17B.RowExact 5 → R1D.Gate) ∧
    (R16B.StaircaseLaw → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16A.ResidualGhostCompression → R16B.NoNaturalPin → R1D.Gate) ∧
    (R16A.Head4Fire → R16A.Head1Fire → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R18D.MahlerSharp → R18D.ScaledCompression → R1D.Gate) ∧
    (R16A.ResidualGhostCompression →
      (∀ u : Nat, ¬ 3 ∣ u → 5 ≤ u → R16A.GhostRay u → ¬ R18C.WindowDodge u) → R1D.Gate) ∧
    (R16A.ResidualGhostCompression → (∀ u : Nat, ¬ 3 ∣ u → ¬ R16A.GhostRay u) → R1D.Gate) ∧
    (R16C.UstarSocket → R16C.ShadowCoreRides → R1D.Gate) ∧
    (R12B.NoThinCore → R6A.UstarLane → R1D.Gate) ∧
    (R16B.NoNaturalPin → R6A.UstarLane → R1D.Gate) ∧
    (R16A.ResidualGhostCompression → R12B.NoThinCore → R1D.Gate) ∧
    (R7C.KillBound5 → R12B.WindowId) ∧
    (R15A.tailF_tower_primitive → R19B.TowerPrimitiveExact) ∧
    (R16A.ResidualGhostCompression → R18D.ScaledCompression) ∧
    (R16B.StaircaseLaw →
      R16A.Head4Fire ∧ R16A.Head4FirstTwo ∧ R16A.Head1Fire ∧ R16A.Head1FirstTwo) ∧
    (R16B.NoNaturalPin → R6A.ParityStaircaseLane) :=
  ⟨R7C.gate_of_kill_bound5, R12B.gate_of_window_id,
    fun h => R4A.gate_of_sublinear_window h.choose h.choose_spec.1 h.choose_spec.2,
    R8A.gate_of_twoadic_ratio, R10A.gate_of_climb, R19B.gate_of_verbatim_and_row,
    R17C.gate_of_staircase_and_rgc, R17C.gate_of_rgc_and_no_natural_pin,
    fun h4 h7 hc => R9A.gate_iff_erdos_ternary_2.mpr (R16A.full_erdos_of_six_exclusions h4 h7 hc),
    R18D.gate_of_mahler_and_compression, R18C.gate_of_no_natural_ghost, R18C.gate_of_no_free_ghost,
    fun hs hr => R16C.gate_of_socket_of_bridge hr hs, R12B.gate_of_ustar_lane_of_no_thin_core,
    R17C.gate_of_ustar_lane_and_no_natural_pin, R17C.gate_of_rgc_and_no_thin_core,
    R12B.window_id_of_kill_bound5, R19B.tower_primitive_exact_of_verbatim,
    R18D.scaled_compression_of_residual_ghost, R17C.staircase_law_gives_head_hypotheses,
    R16B.lane_of_no_natural_pin⟩

/-! ### Part 3 — the refuted statements -/

/-- The quiet numbers 10, 1000, 31, 37, 253 and 271 (closed constants, read from their digits). -/
theorem quiet_ten : R19A.quiet 10 := (R19A.quiet_iff_r1d 10).mpr (R1D.quiet_of_lt 10 3 (by decide) (by decide))

/-- The cube of 10 is quiet: 1000 = 1101001₃. -/
theorem quiet_thousand : R19A.quiet (10 * 10 * 10) :=
  (R19A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt (10 * 10 * 10) 7 (by decide) (by decide))

/-- REFUTED CUBE LAW.  For quiet x the cube is quiet exactly when x is 0 or a power of 3 — FALSE:
x = 10 = 101₃ is quiet, its cube 1000 = 1101001₃ is quiet, and 10 is neither 0 nor a power of 3
(`R19A.refuted_cube_law`). -/
theorem refuted_cube_form :
    ¬ (∀ x : Nat, R19A.quiet x → (R19A.quiet (x * x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a))) := by
  intro h
  have hrhs : (10 : Nat) = 0 ∨ ∃ a, (10 : Nat) = 3 ^ a := (h 10 quiet_ten).mp quiet_thousand
  rcases hrhs with h0 | ⟨a, ha⟩
  · exact absurd h0 (by decide)
  · exact absurd ha (R19A.refuted_cube_law.2.2 a)

/-- REFUTED: "a family core in the dust has a quiet sheet power".  FALSE: the core 7 is in the
dust through level 14 and its sheet-1 power `4 ^ (3 ^ 1 * 7)` is quiet in its digits 0 .. 3 and
has the digit 2 in position 4 (`R19B.refuted_dust_gives_quiet_sheet`). -/
theorem refuted_dust_quiet_sheet :
    ¬ (∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
        R17D.DustAt (s + 1) core → ∀ p : Nat, d p (4 ^ (3 ^ s * core)) ≠ 2) := by
  intro h
  have hd : R17D.DustAt (1 + 1) 7 :=
    R17D.dust_at_mono (1 + 1) 14 7 (by decide) R19B.refuted_dust_gives_quiet_sheet.1
  exact absurd R19B.refuted_dust_gives_quiet_sheet.2.2.1
    (h 1 7 (by decide) (by decide) (Or.inr R19B.refuted_dust_gives_quiet_sheet.2.1) hd 4)

/-- REFUTED: "the family dust is empty below 3 ^ 9".  FALSE at the levels 12 (the core 7, in the
dust through level 14) and 3 (the core 4) (`R19B.refuted_no_dust_twelve`,
`R19B.refuted_family_dust_empty_three`). -/
theorem refuted_family_dust_empty :
    ¬ (∀ core : Nat, (core % 9 = 4 ∨ core % 9 = 7) → core < 3 ^ 9 → ¬ R17D.DustAt 12 core) ∧
      ¬ (∀ core : Nat, (core % 9 = 4 ∨ core % 9 = 7) → core < 3 ^ 9 → ¬ R17D.DustAt 3 core) :=
  ⟨fun h => h 7 (Or.inr R19B.refuted_no_dust_twelve.2.2.1) R19B.refuted_no_dust_twelve.2.2.2
      R19B.refuted_no_dust_twelve.1,
    fun h => h 4 (Or.inl R19B.refuted_family_dust_empty_three.2.1)
      R19B.refuted_family_dust_empty_three.2.2 R19B.refuted_family_dust_empty_three.1⟩

/-- REFUTED SCALED LEVEL.  "The sheet-one half of level n is three times the survivor set of level
n − 1", i.e. `quietN n u → quietN (n + 1) (3 * u)`: FALSE at (n, u) = (4, 1) — the class 1
survives level 3 and column 3 of `4 ^ 3` is the digit 2 (`R20B.refuted_scaled_level`). -/
theorem refuted_scaled_level_form : ¬ (∀ n u : Nat, quietN n u → quietN (n + 1) (3 * u)) := by
  intro h
  have h5 : quietN (4 + 1) (3 * 1) := h 4 1 R20B.refuted_scaled_level.1
  exact absurd R20B.refuted_scaled_level.2 (h5 3 (by decide))

/-- REFUTED TOWER IDENTIFICATION.  "For u ≡ 1 (mod 3), `3 * u` survives level n exactly when u is a
tower survivor at level n − 1" beyond the window n ≤ 3: FALSE at (n, u) = (4, 7) — `TowerSurv 3 7`
holds and column 4 of `4 ^ 21` is the digit 2 (`R20B.refuted_tower_sheet_one`); the other direction
fails at (n, u) = (4, 13) (`R20B.refuted_tower_sheet_one'`). -/
theorem refuted_tower_sheet_one_form :
    ¬ (∀ n u : Nat, u % 3 = 1 → (R17D.TowerSurv (n - 1) u ↔ quietN (n + 1) (3 * u))) := by
  intro h
  have h4 : R17D.TowerSurv (4 - 1) 7 ↔ quietN (4 + 1) (3 * 7) := h 4 7 (by decide)
  rw [show (4 - 1 : Nat) = 3 from by decide] at h4
  exact absurd R20B.refuted_tower_sheet_one.2 ((h4.mp R20B.refuted_tower_sheet_one.1) 4 (by decide))

/-- REFUTED: the one-lane dichotomy without the positivity hypothesis — FALSE at K = 0
(`R17D.refuted_one_lane_zero`). -/
theorem refuted_one_lane_form :
    ¬ (∀ K : Nat, (∃ p : Nat, d p (4 ^ K) = 2) ∨ R17D.DustCertificate K) :=
  fun h => R17D.refuted_one_lane_zero (h 0)

/-- REFUTED: "the one-lane certificate implies the survivor dust" — FALSE at K = 4: the core 4
carries the certificate and is outside the dust (`R17D.refuted_certificate_imp_dust`). -/
theorem refuted_certificate_imp_dust_form :
    ¬ (∀ s core : Nat, ¬ 3 ∣ core →
        (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) →
        (∀ i : Nat, R8C.omegaCutWord s core % 3 ^ (i + 1) < 2 * 3 ^ i) →
        R15A.omega_diagonal_survivor_dust core) := by
  intro h
  obtain ⟨s, core, hK, -, -, hnever⟩ := R17D.refuted_certificate_imp_dust.1
  have hs : s = 0 := by
    apply Classical.byContradiction
    intro hs0
    have hs1 : 1 ≤ s := by omega
    have hd : 3 ∣ 3 ^ s * core :=
      Nat.dvd_trans (R17C.three_dvd_three_pow s hs1) (Nat.dvd_mul_right (3 ^ s) core)
    have h4 : 3 ∣ 4 := by rw [hK]; exact hd
    exact absurd (Nat.dvd_iff_mod_eq_zero.mp h4) (by decide)
  subst hs
  have hc : core = 4 := by
    rw [Nat.pow_zero, Nat.one_mul] at hK
    exact hK.symm
  subst hc
  exact R17D.refuted_certificate_imp_dust.2 (h 0 4 (by decide) (Or.inl (by decide)) hnever)

/-- REFUTED: "the survivor dust implies the one-lane certificate" — FALSE at the core 7: it is in
the dust through level 13 and `4 ^ 7` has the digit 2 in column 2 (`R17D.refuted_dust_imp_certificate`). -/
theorem refuted_dust_imp_certificate_form :
    ¬ (∀ m core : Nat, R17D.DustAt m core → R17D.DustCertificate core) :=
  fun h => R17D.refuted_dust_imp_certificate.2 (h 13 7 R17D.refuted_dust_imp_certificate.1)

/-- REFUTED: the dictionary with the offsets `3 ≤ j ≤ m` instead of `2 ≤ j`, `j + 1 ≤ m` — FALSE
at (s, m, core) = (2, 3, 1): `DustAt 3 1` holds and digit 6 of `4 ^ 9` is the digit 2
(`R17D.refuted_dictionary_index`). -/
theorem refuted_dictionary_index_form :
    ¬ (∀ s m core : Nat, R17D.DustAt m core → ∀ j : Nat, 3 ≤ j → j ≤ m →
        d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2) := by
  intro h
  exact h 2 3 1 R17D.refuted_dictionary_index.1 3 (by decide) (by decide)
    R17D.refuted_dictionary_index.2

/-- REFUTED: the dictionary without the window bound `m ≤ s + 1` — FALSE at (s, m, core) =
(1, 3, 2): `DustAt 3 2` holds and digit 4 of `4 ^ (3 ^ 1 * 2)` is the digit 2
(`R17D.refuted_dictionary_window`). -/
theorem refuted_dictionary_window_form :
    ¬ (∀ s m core : Nat, R17D.DustAt m core → ∀ j : Nat, 2 ≤ j → j + 1 ≤ m →
        d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2) := by
  intro h
  exact h 1 3 2 R17D.refuted_dictionary_window.1 2 (by decide) (by decide)
    R17D.refuted_dictionary_window.2

/-- REFUTED: the literal tower survivor count "the classes below 3 ^ n whose sheet-s power is quiet
in its digits 0 .. n number `2 ^ (n − 1)`" — FALSE at (s, n) = (1, 2): the classes 1, 4, 7 pass
and `2 ^ (2 − 1) = 2` (`R17D.refuted_literal_tower_count`). -/
theorem refuted_literal_tower_count_form :
    ¬ (∀ s n : Nat, 1 ≤ s →
        ((List.range (3 ^ n)).filter (fun c => decide (c % 3 = 1) && R17D.sheetQuietB s c n)).length =
          2 ^ (n - 1)) := by
  intro h
  have h3 : (3 : Nat) = 2 ^ (2 - 1) := R17D.refuted_literal_tower_count.1.symm.trans (h 1 2 (by decide))
  rw [R17D.refuted_literal_tower_count.2] at h3
  exact absurd h3 (by decide)

/-- REFUTED: the literal two-children law on the digits of the sheet power at (s, n) = (1, 2)
("exactly one of the three children of a core ≡ 1 (mod 3) dies at digit 3 of its sheet-one
power") — FALSE at the core 4 (no child 4, 13, 22 dies there) and at the core 1 (all three
children 1, 10, 19 die there) (`R17D.refuted_literal_two_children`). -/
theorem refuted_literal_two_children_form :
    ¬ (∀ core : Nat, core % 3 = 1 → ∃ j : Nat, j < 3 ∧ R7B.digitMod (3 * (core + j * 9)) 3 = 2) ∧
      ¬ (∀ j j' : Nat, j < 3 → j' < 3 → j ≠ j' →
          R7B.digitMod (3 * (1 + j * 9)) 3 = 2 → R7B.digitMod (3 * (1 + j' * 9)) 3 ≠ 2) :=
  ⟨fun h => match h 4 (by decide) with
            | ⟨j, hj, hd⟩ => R17D.refuted_literal_two_children.1 j hj hd,
    fun h => h 0 1 (by decide) (by decide) (by decide)
      (R17D.refuted_literal_two_children.2 0 (by decide)) (R17D.refuted_literal_two_children.2 1 (by decide))⟩

/-- REFUTED: the product law read as an equivalence — "for quiet x, y the product is quiet exactly
when no column receives two pairs" — FALSE at (x, y) = (253, 271): the product is quiet and column
5 receives three pairs (`R19A.refuted_product_iff`). -/
theorem refuted_product_iff_form :
    ¬ (∀ x y : Nat, R19A.quiet x → R19A.quiet y →
        (R19A.quiet (x * y) ↔ ∀ p : Nat, R19A.pairs x y p ≤ 1)) := by
  intro h
  have h1 : R19A.quiet 253 := (R19A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt 253 6 (by decide) (by decide))
  have h2 : R19A.quiet 271 := (R19A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt 271 6 (by decide) (by decide))
  have hq : R19A.quiet (253 * 271) :=
    (R19A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt (253 * 271) 11 (by decide) (by decide))
  have hle := (h 253 271 h1 h2).mp hq 5
  rw [R19A.refuted_product_iff.2.1] at hle
  exact absurd hle (by decide)

/-- REFUTED: "a column of a product of two quiet numbers that receives at least two pairs carries
the digit 2" — FALSE at (x, y, p) = (31, 37, 3): column 3 receives three pairs and carries the
digit 0; the digit 2 sits in column 4 (`R19A.refuted_two_pairs_digit`; the exact law is
`R19A.least_double_digit`). -/
theorem refuted_two_pairs_digit_form :
    ¬ (∀ x y : Nat, R19A.quiet x → R19A.quiet y → ∀ p : Nat,
        2 ≤ R19A.pairs x y p → d p (x * y) = 2) := by
  intro h
  have h1 : R19A.quiet 31 := (R19A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt 31 4 (by decide) (by decide))
  have h2 : R19A.quiet 37 := (R19A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt 37 4 (by decide) (by decide))
  have hd := h 31 37 h1 h2 3 (by rw [R19A.refuted_two_pairs_digit.1]; decide)
  exact absurd hd (fun he => absurd (he.symm.trans R19A.refuted_two_pairs_digit.2.1) (by decide))

/-- REFUTED: `quiet (2 * x) ↔ x = 0` without the hypothesis `quiet x` — FALSE at x = 2
(`R19A.refuted_two_mul_without_quiet`). -/
theorem refuted_two_mul_form : ¬ (∀ x : Nat, R19A.quiet (2 * x) ↔ x = 0) :=
  fun h => R19A.refuted_two_mul_without_quiet.2 ((h 2).mp R19A.refuted_two_mul_without_quiet.1)

/-- REFUTED: the square law without the hypothesis `quiet x` — FALSE at x = 2
(`R19A.refuted_square_without_quiet`). -/
theorem refuted_square_form :
    ¬ (∀ x : Nat, R19A.quiet (x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a)) := by
  intro h
  rcases (h 2).mp R19A.refuted_square_without_quiet.1 with h0 | ⟨a, ha⟩
  · exact absurd h0 R19A.refuted_square_without_quiet.2.1
  · exact absurd ha (R19A.refuted_square_without_quiet.2.2 a)

/-- REFUTED: the sum law without the hypothesis `quiet y` — FALSE at (x, y) = (0, 2)
(`R19A.refuted_add_without_quiet`). -/
theorem refuted_add_form :
    ¬ (∀ x y : Nat, R19A.quiet (x + y) ↔ ∀ p, ¬ (d p x = 1 ∧ d p y = 1)) :=
  fun h => R19A.refuted_add_without_quiet (h 0 2)

/-- REFUTED: `quiet (4 ^ K) → ¬ quiet (2 ^ K)` without the alternative `K = 0` — FALSE at K = 0
(`R19A.refuted_square_root_without_zero`). -/
theorem refuted_square_root_form : ¬ (∀ K : Nat, R19A.quiet (4 ^ K) → ¬ R19A.quiet (2 ^ K)) :=
  fun h => h 0 R19A.refuted_square_root_without_zero.1 R19A.refuted_square_root_without_zero.2

/-- THE LEDGER OF THE REFUTED STATEMENTS, ROUND 20.  Every statement refuted by the lane with the
theorem that refutes it; in order:
  1. the linear 2-adic law `R8A.TwoadicLaw` (x = 711830699769856);
  2. the linear 2-adic law with the constant 8 (x = 667799382246031360);
  3. the kill bound from K = 1, `R4A.KillBound` (K = 1 and K = 4);
  4. the climb from K = 5 (K = 7);
  5. the face `∀ v, ¬ quiet (4 ^ (3 v))` (v = 0);
  6. the face `∀ v ≥ 1, ¬ quiet (4 ^ (3 v + 1))` (v = 1);
  7. `RowExact 5` with the bound `1 ≤ c` (c = 1);
  8. the one-lane dichotomy without positivity (K = 0);
  9. "the certificate implies the dust" (core 4);
 10. "the dust implies the certificate" (core 7);
 11. the dictionary with the offsets `3 ≤ j ≤ m` ((s, m, core) = (2, 3, 1));
 12. the dictionary without the window bound ((s, m, core) = (1, 3, 2));
 13. the literal tower survivor count ((s, n) = (1, 2));
 14. the literal two-children law (cores 4 and 1);
 15. the window law of the descent engine at H = 0 ((K, H) = (2, 0));
 16. the window congruence at the row `r = 2 H + 2` ((K, H) = (6, 1));
 17. the pair-read formula without its roof ((T, u, j) = (3, 1, 1));
 18. the fire family read as the class `u ≡ 1 [3]` ((u, j) = (10, 4));
 19. the cube law (x = 10);
 20. the product law as an equivalence ((x, y) = (253, 271));
 21. the digit 2 at a column with two pairs ((x, y, p) = (31, 37, 3));
 22. `quiet (2 x) ↔ x = 0` without `quiet x` (x = 2);
 23. the square law without `quiet x` (x = 2);
 24. the sum law without `quiet y` ((x, y) = (0, 2));
 25. the square root without `K = 0` (K = 0);
 26. "a family core in the dust has a quiet sheet power" ((s, core) = (1, 7));
 27. "the family dust is empty below 3 ^ 9" (the cores 7 and 4);
 28. the scaled level ((n, u) = (4, 1));
 29. the tower identification outside the window ((n, u) = (4, 7) and (4, 13));
 30. the sheet-one family without the bound `1 ≤ u` (u = 0);
 31. the hard family without the bound `5 ≤ c` (c = 1). -/
theorem ledger_refuted_3 :
    ¬ R8A.TwoadicLaw ∧
    ¬ (∀ x, R8A.quiet x → 1 ≤ x → R8A.v2 x ≤ R4A.D x + 8) ∧
    ¬ R4A.KillBound ∧
    ¬ (∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))) ∧
    ¬ (∀ v, ¬ R1D.quiet (4 ^ (3 * v))) ∧
    ¬ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
    ¬ (∀ c : Nat, 1 ≤ c → R17B.hard c → c % 3 ^ 5 ∈ R17B.rowSurv 5 → ∃ j, 5 + 1 ≤ j ∧ d j (4 ^ c) = 2) ∧
    ¬ (∀ K : Nat, (∃ p : Nat, d p (4 ^ K) = 2) ∨ R17D.DustCertificate K) ∧
    ¬ (∀ s core : Nat, ¬ 3 ∣ core →
        (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) →
        (∀ i : Nat, R8C.omegaCutWord s core % 3 ^ (i + 1) < 2 * 3 ^ i) →
        R15A.omega_diagonal_survivor_dust core) ∧
    ¬ (∀ m core : Nat, R17D.DustAt m core → R17D.DustCertificate core) ∧
    ¬ (∀ s m core : Nat, R17D.DustAt m core → ∀ j : Nat, 3 ≤ j → j ≤ m →
        d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2) ∧
    ¬ (∀ s m core : Nat, R17D.DustAt m core → ∀ j : Nat, 2 ≤ j → j + 1 ≤ m →
        d (s + 1 + j) (4 ^ (3 ^ s * core)) ≠ 2) ∧
    ¬ (∀ s n : Nat, 1 ≤ s →
        ((List.range (3 ^ n)).filter (fun c => decide (c % 3 = 1) && R17D.sheetQuietB s c n)).length =
          2 ^ (n - 1)) ∧
    (¬ (∀ core : Nat, core % 3 = 1 → ∃ j : Nat, j < 3 ∧ R7B.digitMod (3 * (core + j * 9)) 3 = 2) ∧
      ¬ (∀ j j' : Nat, j < 3 → j' < 3 → j ≠ j' →
          R7B.digitMod (3 * (1 + j * 9)) 3 = 2 → R7B.digitMod (3 * (1 + j' * 9)) 3 ≠ 2)) ∧
    ¬ (∀ K H : Nat, d (H + 2) (4 ^ K)
      = (d (H + 2) (4 ^ (K % 3 ^ H)) + ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)) / 3 % 3
          + (d (H + 1) (4 ^ (K % 3 ^ H)) + K / 3 ^ H) / 3) % 3) ∧
    ¬ (∀ K H r : Nat,
      d r (4 ^ K) = d r (4 ^ (K % 3 ^ H) + 3 ^ (H + 1) * ((K / 3 ^ H) * e H * 4 ^ (K % 3 ^ H)))) ∧
    ¬ (∀ T u j : Nat, 1 ≤ j →
      d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = d 2 (4 ^ T * u * e (j + 1))) ∧
    ¬ (∀ u j : Nat, 4 ≤ j → u % 3 = 1 → d (j + 4) (4 ^ (4 + 3 ^ (j + 1) * u)) = 2) ∧
    ¬ (∀ x : Nat, R19A.quiet x → (R19A.quiet (x * x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a))) ∧
    ¬ (∀ x y : Nat, R19A.quiet x → R19A.quiet y →
        (R19A.quiet (x * y) ↔ ∀ p : Nat, R19A.pairs x y p ≤ 1)) ∧
    ¬ (∀ x y : Nat, R19A.quiet x → R19A.quiet y → ∀ p : Nat,
        2 ≤ R19A.pairs x y p → d p (x * y) = 2) ∧
    ¬ (∀ x : Nat, R19A.quiet (2 * x) ↔ x = 0) ∧
    ¬ (∀ x : Nat, R19A.quiet (x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a)) ∧
    ¬ (∀ x y : Nat, R19A.quiet (x + y) ↔ ∀ p, ¬ (d p x = 1 ∧ d p y = 1)) ∧
    ¬ (∀ K : Nat, R19A.quiet (4 ^ K) → ¬ R19A.quiet (2 ^ K)) ∧
    ¬ (∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
        R17D.DustAt (s + 1) core → ∀ p : Nat, d p (4 ^ (3 ^ s * core)) ≠ 2) ∧
    ¬ (∀ core : Nat, (core % 9 = 4 ∨ core % 9 = 7) → core < 3 ^ 9 → ¬ R17D.DustAt 12 core) ∧
    ¬ (∀ core : Nat, (core % 9 = 4 ∨ core % 9 = 7) → core < 3 ^ 9 → ¬ R17D.DustAt 3 core) ∧
    ¬ (∀ n u : Nat, quietN n u → quietN (n + 1) (3 * u)) ∧
    ¬ (∀ n u : Nat, u % 3 = 1 → (R17D.TowerSurv (n - 1) u ↔ quietN (n + 1) (3 * u))) ∧
    ¬ (∀ u, ∃ p, d p (4 ^ (3 * u)) = 2) ∧
    ¬ (∀ c, R17B.hard c → ∃ p, d p (4 ^ c) = 2) :=
  ⟨R12B.twoadic_law_refuted, R12B.twoadic_linear_eight_refuted, R7C.kill_bound_refuted,
    R12B.climb_from_five_refuted, R12B.face_zero_from_zero_refuted, R12B.face_one_from_one_refuted,
    R17B.refuted_row_exact_one, refuted_one_lane_form, refuted_certificate_imp_dust_form,
    refuted_dust_imp_certificate_form, refuted_dictionary_index_form, refuted_dictionary_window_form,
    refuted_literal_tower_count_form, refuted_literal_two_children_form,
    R18D.refuted_window_row_two_zero, R18D.refuted_window_extension,
    R18D.refuted_pair_read_without_roof, R18D.refuted_fire_mod_three_class, refuted_cube_form,
    refuted_product_iff_form, refuted_two_pairs_digit_form, refuted_two_mul_form, refuted_square_form,
    refuted_add_form, refuted_square_root_form, refuted_dust_quiet_sheet,
    refuted_family_dust_empty.1, refuted_family_dust_empty.2, refuted_scaled_level_form,
    refuted_tower_sheet_one_form, R20B.refuted_sheet_family_zero, R20B.refuted_row_family_one⟩

/-! ### Part 4 — the open consequences of the gate -/

/-- `BankedWalls` IS A CONSEQUENCE OF THE GATE (vacuous): under the gate no exponent above 500 is
a shadow, hence none is Cantorian (`R14B.cantorian_iff_shadow`). -/
theorem banked_walls_of_gate (hG : R1D.Gate) : R16C.BankedWalls := by
  intro K hK hC
  exact absurd ((R14B.cantorian_iff_shadow K).mp hC) ((R9A.gate_iff_no_shadow.mp hG) K (by omega))

/-- `ShadowCoreRides` IS A CONSEQUENCE OF THE GATE (vacuous): under the gate no exponent from 5 on
is a shadow. -/
theorem shadow_core_rides_of_gate (hG : R1D.Gate) : R16C.ShadowCoreRides := by
  intro m hm hsh
  exact absurd hsh ((R9A.gate_iff_no_shadow.mp hG) m hm)

/-- THE LEDGER OF THE OPEN CONSEQUENCES OF THE GATE, ROUND 20.  Each conjunct says that the gate
implies a statement whose converse is not proved:
  1. no two adjacent shadows `R15D.NoAdjacentShadows`;
  2. the exact row primitive `R17B.RowExact n` at every level `5 ≤ n`;
  3. the residual ghost compression `R16A.ResidualGhostCompression` (vacuous under the gate);
  4. the row primitive `R15A.tailF_row_primitive` and its shrunk form `…_mod243`;
  5. the monolith's shrunk row inputs `R17B.monoRowPrim729` and `R17B.monoRowPrim2187`;
  6. the tower half `R19B.TowerHalf`;
  7. the two halves of the two-family form (hard classes from 5 on; positive multiples of 3);
  8. `R16C.BankedWalls` and `R16C.ShadowCoreRides` (vacuous under the gate);
  9. `R18D.ScaledCompression` (vacuous under the gate).
The open converse of the climb is NOT a consequence of the gate: the last two conjuncts state what
the lane proves about it — `R10A.ClimbOfEven` is the implication from the gate to the climb, and
either it or the gate holds (`R14C.climb_of_even_or_gate`). -/
theorem ledger_open_consequences_3 :
    (R1D.Gate → R15D.NoAdjacentShadows) ∧
    (R1D.Gate → ∀ n : Nat, 5 ≤ n → R17B.RowExact n) ∧
    (R1D.Gate → R16A.ResidualGhostCompression) ∧
    (R1D.Gate → R15A.tailF_row_primitive) ∧ (R1D.Gate → R15A.tailF_row_primitive_mod243) ∧
    (R1D.Gate → R17B.monoRowPrim729) ∧ (R1D.Gate → R17B.monoRowPrim2187) ∧
    (R1D.Gate → R19B.TowerHalf) ∧
    (R1D.Gate → ∀ c : Nat, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧
    (R1D.Gate → ∀ u : Nat, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2) ∧
    (R1D.Gate → R16C.BankedWalls) ∧ (R1D.Gate → R16C.ShadowCoreRides) ∧
    (R1D.Gate → R18D.ScaledCompression) ∧
    (R10A.ClimbOfEven ↔ (R1D.Gate → R10A.Climb)) ∧
    (R10A.ClimbOfEven ∨ R1D.Gate) :=
  ⟨R15D.no_adjacent_of_gate, fun hG n hn => R17B.rowExact_of_gate hG n hn, R17C.rgc_of_gate,
    R17C.row_primitive_of_gate, R17C.row_mod243_of_gate,
    fun hG => R17B.mono729_of_exact6 (R17B.rowExact_of_gate hG 6 (by decide)),
    fun hG => R17B.mono2187_of_exact7 (R17B.rowExact_of_gate hG 7 (by decide)),
    R19B.tower_half_of_gate, R20B.row_half_of_gate, R20B.sheet_one_half_of_gate,
    banked_walls_of_gate, shadow_core_rides_of_gate,
    fun hG => R18D.scaled_compression_of_residual_ghost (R17C.rgc_of_gate hG),
    R14C.climb_of_even_iff_gate_imp_climb, R14C.climb_of_even_or_gate⟩

/-- THE HYPOTHESES OF THE MONOLITH THAT ARE THEOREMS.  The six-exclusion lane (`R16A.six_exclusion_lane`),
the position of the third digit (`R16B.PositionThird`, `R17C.position_third_holds`), the survivor
count (`R16B.SurvivorCount`, `R17C.survivor_count_holds`) and the census of the all-generation
survivors (`R16B.NoThirdClass`, `R16B.no_third_class`) hold without hypothesis. -/
theorem proved_hypotheses :
    R6A.SixExclusionLane ∧ R16B.PositionThird ∧ R16B.SurvivorCount ∧ R16B.NoThirdClass :=
  ⟨R16A.six_exclusion_lane, R17C.position_third_holds, R17C.survivor_count_holds, R16B.no_third_class⟩

/-! ### Part 5 — the portrait of a shadow, rounds 15 to 20 -/

/-- THE HARD FAMILY IS STABLE UNDER REDUCTION.  The class of a hard exponent modulo `3 ^ n`
(n ≥ 2) is hard (`R17B.hard_mod`). -/
theorem hard_mod_pow (n m : Nat) (hn : 2 ≤ n) (h : R17B.hard m) : R17B.hard (m % 3 ^ n) := by
  rcases h with h1 | h4
  · exact Or.inl ((R17B.hard_mod n m hn).trans h1)
  · exact Or.inr ((R17B.hard_mod n m hn).trans h4)

/-- THE DIGITS OF A CLASS ARE THOSE OF ITS EXPONENTS.  For a shadow m and a level n, the columns
0 .. n of `4 ^ (m % 3 ^ n)` are those of `4 ^ m`, so they carry no digit 2 (`R4A.digits_below_mod'`). -/
theorem quietN_mod_pow (n m : Nat) (h : R4D.Shadow m) : quietN (n + 1) (m % 3 ^ n) := by
  intro q hq
  rw [← R4A.digits_below_mod' n m q (by omega)]
  exact h q

/-- A SHADOW LIES IN THE EXACT ROW LATTICE OF ITS LEVEL.  If m is a hard shadow, then for every
level n ≥ 5 the class `m % 3 ^ n` is one of the `2 ^ (n − 1)` exact survivors of level n
(`R17B.mem_rowSurv`). -/
theorem shadow_mem_rowSurv (n m : Nat) (hn : 5 ≤ n) (h : R4D.Shadow m) (hhard : R17B.hard m) :
    m % 3 ^ n ∈ R17B.rowSurv n :=
  (R17B.mem_rowSurv n hn (m % 3 ^ n) (Nat.mod_lt m (three_pow_pos n))).mpr
    ⟨hard_mod_pow n m (by omega) hhard, quietN_mod_pow n m h⟩

/-- A SHADOW THAT IS A MULTIPLE OF 3 IS DESCRIBED BY ITS SHEET-ONE WORD.  If `3 * u` is a shadow,
then the sheet-one cut word `omegaCutWord 1 u` carries no digit 2 in any column (`R20B.sheet_one_iff`
at every level). -/
theorem sheet_one_of_shadow (u : Nat) (h : R4D.Shadow (3 * u)) :
    ∀ i : Nat, d i (R8C.omegaCutWord 1 u) ≠ 2 :=
  fun i => (R20B.sheet_one_iff (i + 2) u).mp (fun q _ => h q) i (by omega)

/-- THE SUCCESSOR OF A SHADOW.  `m + 1` is a shadow exactly when `4 ^ m` has no two adjacent digits
1 (`R19A.quiet_four_mul_iff` with `4 ^ (m + 1) = 4 * 4 ^ m`). -/
theorem shadow_succ_iff_no_adjacent_ones (m : Nat) (h : R4D.Shadow m) :
    R4D.Shadow (m + 1) ↔ ∀ p, ¬ (d p (4 ^ m) = 1 ∧ d (p + 1) (4 ^ m) = 1) := by
  constructor
  · intro hs p hpair
    have hq : R19A.quiet (4 * 4 ^ m) := by
      rw [R15D.four_mul_pow m]
      exact hs
    exact ((R19A.quiet_four_mul_iff (4 ^ m) h).mp hq) p hpair
  · intro hno
    have hq : R19A.quiet (4 * 4 ^ m) := (R19A.quiet_four_mul_iff (4 ^ m) h).mpr hno
    show R4D.quiet (4 ^ (m + 1))
    rw [← R15D.four_mul_pow m]
    exact hq

/-- A SHADOW IS HARD OR A MULTIPLE OF 3 (`R20B.hard_or_three_of_digits`: the digits 1 and 2 of
`4 ^ m` are not 2 for a shadow). -/
theorem shadow_hard_or_three (m : Nat) (h : R4D.Shadow m) : R17B.hard m ∨ 3 ∣ m :=
  R20B.hard_or_three_of_digits m (h 1) (h 2)

/-! ### The kernel base 3 ^ 13 (round 18b): the lowest bound of a shadow -/

/-- THE KERNEL BASE 3 ^ 13.  Every exponent 5 ≤ K < 3 ^ 13 = 1594323 owns a digit 2
(`R18B.gate_below_three_pow_thirteen`); the shadows below 3 ^ 13 are exactly 0, 1 and 4
(`R18B.shadow_below_three_pow_thirteen`). -/
theorem kernel_base_thirteen : ∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p : Nat, d p (4 ^ K) = 2 :=
  R18B.gate_below_three_pow_thirteen

/-- THE LOWEST BOUND OF A SHADOW AT THE KERNEL BASE.  A shadow from 5 on is at least
3 ^ 13 = 1594323. -/
theorem shadow_ge_three_pow_thirteen (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 3 ^ 13 ≤ m := by
  by_cases hlt : m < 3 ^ 13
  · rcases (R18B.shadow_below_three_pow_thirteen m hlt).mp h with h0 | h1 | h4 <;> omega
  · omega

/-- THE PORTRAIT OF A SHADOW, ROUND 20.  If m ≥ 5 is a shadow, then:
  * every condition of the full portrait of round 14 (`R14C.shadow_portrait_full`: the bounds 6,
    501 and 2187; the residue modulo 3; the survivor levels and the level-8 table; the dead
    distances; the cube laws; the lowest digit; the kill column `none`; the cut descent; the 2-adic
    facts; the bottom-half law; the quiet quotient word; the omega tail; the level-14 table; the
    clean u*-stream; the covered core in the socket set of its scale; the carry law; the successor
    digits; no Happy cell);
  * [round 20] m is hard (≡ 1 or 4 modulo 9) or a multiple of 3 (`shadow_hard_or_three`); in the
    hard case the class `m % 3 ^ n` is an exact survivor of the row lattice at every level n ≥ 5
    (`shadow_mem_rowSurv`); in the other case, with m = 3 u, the sheet-one cut word of u has no
    digit 2 (`sheet_one_of_shadow`);
  * [round 17] m carries the one-lane dust certificate (`R17D.dust_certificate_iff`); the three-free
    core of m is 1 modulo 3 (`R17A.lane_gates_antisymmetric`); m is not negatively shadowed
    (`R17A.shadow_not_negShadowed`); the kill-column tree law holds at the class of m at every
    pair of levels (`R15B.kill_descendants`);
  * [round 18] m is window-clean dust (`R18C.every_exponent_fires`);
  * [rounds 15 and 19] `m + 1` is a shadow exactly when `4 ^ m` has no two adjacent digits 1 — so
    when `m + 1` is not a shadow, `4 ^ m` has two adjacent digits 1, and when it is, the pair
    portrait of round 15 holds for (m, m + 1) (`R15D.pair_portrait`); `2 ^ m` is loud
    (`R19A.quiet_square_root`);
  * the lowest bounds `2187 ≤ m` (`R9A.shadow_ge_2187`) and `3 ^ 13 ≤ m` (the kernel base of
    round 18b, `shadow_ge_three_pow_thirteen`). -/
theorem shadow_portrait_3 (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) :
    ((6 ≤ m ∧ 501 ≤ m ∧ 2187 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ (∀ L, m % 3 ^ L ∈ surv (L + 1)) ∧
      m % 2187 ∈ R4D.level8 ∧
      (∀ dd ∈ [2, 6, 10, 13, 17, 21], ¬ R4D.Shadow (m + dd) ∧ (dd ≤ m → ¬ R4D.Shadow (m - dd))) ∧
      (m % 3 = 0 → ¬ R4D.Shadow (m + 3)) ∧ (m % 9 = 1 → ¬ R4D.Shadow (3 * m)) ∧
      (∃ j, m % 3 ^ (j + 1) = 3 ^ j) ∧
      (∀ j, 1 ≤ j → m % 3 ^ (j + 1) = 3 ^ j →
        (m / 3 ^ (j + 1)) % 3 = 1 ∨ (m / 3 ^ (j + 1)) % 3 = 2) ∧
      (∀ j, ¬ m % 3 ^ (j + 1) = 2 * 3 ^ j) ∧ R4A.killColumn m = none ∧
      (∀ L, R1A.ProperCut m L → R4D.Shadow (m % 3 ^ L) ∧ 5 ≤ m % 3 ^ L ∧ m % 3 ^ L < m) ∧
      (R8A.v2 (4 ^ m) = 2 * m ∧ 4 ^ m < 3 ^ (2 * m)) ∧
      (5 * m / 4 < R4A.D (4 ^ m) ∧ R4A.D (4 ^ m) ≤ 2 * m - 3) ∧
      R8A.countEq 0 (R8A.runsOf (4 ^ m)) % 2 = 0 ∧
      (∀ L, R8A.runsOf (4 ^ m) ≠ [L]) ∧
      (∃ m0, R8A.AllGE m0 (R8A.runsOf (4 ^ m)) ∧ 2 ≤ R8A.countEq m0 (R8A.runsOf (4 ^ m))) ∧
      (m % 3 = 0 → ∃ k, m = 3 * k ∧ k % 3 ≠ 2 ∧ k % 9 ≠ 1 ∧ R6C.F0 (4 ^ k) ∧ d 0 (4 ^ k) = 1 ∧
        (4 ^ k % 9 = 1 ∨ 4 ^ k % 9 = 4) ∧
        d 2 (4 ^ m) = d 1 (4 ^ k) ∧ d 3 (4 ^ m) = (2 * d 1 (4 ^ k) + d 2 (4 ^ k)) % 3 ∧
        (R4D.Shadow k → d 1 (4 ^ k) = 1 → d 2 (4 ^ k) = 1 ∧ (d 3 (4 ^ k) = 1 → d 4 (4 ^ k) = 1))) ∧
      (∀ k, 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2) ∧ (∀ q, d q (R9A.cleanQuot m) ≠ 2) ∧
      R8C.OmegaTail m) ∧
    m % 3 ^ 14 ∈ R11B.levelUp 14 ∧
    R13A.uStarStream m ∧
    (∀ c k j, R11A.CoveredAnchor m c k j → j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1)) ∧
    (∃ c k j, R11A.CoveredAnchor m c k j) ∧
    (∀ p, R10A.carry4 (4 ^ m) p ≤ 1) ∧
    (∀ i, R10A.carry4 (4 ^ m) (i + 1) = d i (4 ^ m)) ∧
    (∀ i, d (i + 1) (4 ^ (m + 1)) = d (i + 1) (4 ^ m) + d i (4 ^ m)) ∧
    ∀ p, ¬ R10A.HappyCell (R10A.carry4 (4 ^ m) p) (d p (4 ^ m))) ∧
    ((R17B.hard m ∨ 3 ∣ m) ∧
      (∀ n : Nat, 5 ≤ n → R17B.hard m → m % 3 ^ n ∈ R17B.rowSurv n) ∧
      (3 ∣ m → ∃ u : Nat, m = 3 * u ∧ ∀ i : Nat, d i (R8C.omegaCutWord 1 u) ≠ 2) ∧
      R17D.DustCertificate m ∧
      (R4D.Shadow (m + 1) ↔ ∀ p : Nat, ¬ (d p (4 ^ m) = 1 ∧ d (p + 1) (4 ^ m) = 1)) ∧
      (R4D.Shadow (m + 1) →
        m % 3 = 0 ∧
        d 1 (4 ^ m) = 0 ∧
        (∀ p, ¬ (d p (4 ^ m) = 1 ∧ d (p + 1) (4 ^ m) = 1)) ∧
        (∀ p, d (p + 1) (4 ^ (m + 1)) = d (p + 1) (4 ^ m) + d p (4 ^ m)) ∧
        ((∀ n, m % 3 ^ n ∈ surv (n + 1)) ∧ (∀ n, 1 ≤ n → m % 3 ^ n + 1 ∈ surv (n + 1))) ∧
        ¬ R1D.quiet (4 ^ (m - 1)) ∧ ¬ R1D.quiet (4 ^ (m + 2)) ∧ ¬ R1D.quiet (4 ^ (m + 3)) ∧
        (∀ dd, dd = 6 ∨ dd = 10 ∨ dd = 13 ∨ dd = 17 ∨ dd = 21 →
          ¬ R1D.quiet (4 ^ (m + dd)) ∧ ¬ R1D.quiet (4 ^ (m + 1 + dd))) ∧
        (m % 9 ≠ 5 ∧ m % 9 ≠ 6 ∧ m % 9 ≠ 7) ∧ (m % 9 = 0 ∨ m % 9 = 3) ∧
        R9B.Tiled01 (4 ^ (m + 1)) ∧
        (∀ p, ¬ R10A.HappyCell (R10A.carry4 (4 ^ m) p) (d p (4 ^ m))) ∧
        (∀ p, ¬ (d p (4 ^ m) = 2 ∧ d p (4 ^ (m + 1)) = 2))) ∧
      ¬ R19A.quiet (2 ^ m) ∧
      R18C.WindowCleanDust m ∧
      (∃ a t : Nat, m = 3 ^ a * t ∧ t % 3 = 1) ∧
      ¬ R17A.NegShadowed m ∧
      (∀ D E : Nat, D ≤ E →
        ∃ r' : Nat, r' ∈ surv (E + 1) ∧ r' % 3 ^ D = m % 3 ^ D ∧
          ∀ c' : Nat, R4A.killColumn r' = some c' →
            ∃ c : Nat, R4A.killColumn (m % 3 ^ D) = some c ∧ c ≤ c') ∧
      2187 ≤ m ∧ 3 ^ 13 ≤ m) := by
  have hlev : ∀ L, m % 3 ^ L ∈ surv (L + 1) := (R4D.shadow_iff_levels m).mp h
  have c2 : ∀ n : Nat, 5 ≤ n → R17B.hard m → m % 3 ^ n ∈ R17B.rowSurv n :=
    fun n hn hhard => shadow_mem_rowSurv n m hn h hhard
  have c3 : 3 ∣ m → ∃ u : Nat, m = 3 * u ∧ ∀ i : Nat, d i (R8C.omegaCutWord 1 u) ≠ 2 := by
    intro hdvd
    obtain ⟨u, rfl⟩ : ∃ u, m = 3 * u := ⟨m / 3, by omega⟩
    exact ⟨u, rfl, sheet_one_of_shadow u h⟩
  have c5 : R4D.Shadow (m + 1) →
      m % 3 = 0 ∧
      d 1 (4 ^ m) = 0 ∧
      (∀ p, ¬ (d p (4 ^ m) = 1 ∧ d (p + 1) (4 ^ m) = 1)) ∧
      (∀ p, d (p + 1) (4 ^ (m + 1)) = d (p + 1) (4 ^ m) + d p (4 ^ m)) ∧
      ((∀ n, m % 3 ^ n ∈ surv (n + 1)) ∧ (∀ n, 1 ≤ n → m % 3 ^ n + 1 ∈ surv (n + 1))) ∧
      ¬ R1D.quiet (4 ^ (m - 1)) ∧ ¬ R1D.quiet (4 ^ (m + 2)) ∧ ¬ R1D.quiet (4 ^ (m + 3)) ∧
      (∀ dd, dd = 6 ∨ dd = 10 ∨ dd = 13 ∨ dd = 17 ∨ dd = 21 →
        ¬ R1D.quiet (4 ^ (m + dd)) ∧ ¬ R1D.quiet (4 ^ (m + 1 + dd))) ∧
      (m % 9 ≠ 5 ∧ m % 9 ≠ 6 ∧ m % 9 ≠ 7) ∧ (m % 9 = 0 ∨ m % 9 = 3) ∧
      R9B.Tiled01 (4 ^ (m + 1)) ∧
      (∀ p, ¬ R10A.HappyCell (R10A.carry4 (4 ^ m) p) (d p (4 ^ m))) ∧
      (∀ p, ¬ (d p (4 ^ m) = 2 ∧ d p (4 ^ (m + 1)) = 2)) :=
    fun h1 => R15D.pair_portrait m (by omega) h h1
  have c7 : ¬ R19A.quiet (2 ^ m) :=
    (R19A.quiet_square_root m h).resolve_left (fun h0 => absurd h0 (by omega))
  have c8 : R18C.WindowCleanDust m :=
    (R18C.every_exponent_fires m (by omega)).resolve_left (fun hex => Exists.elim hex (fun p hp => h p hp))
  obtain ⟨hcore, -⟩ := R17A.lane_gates_antisymmetric m (by omega)
  have c9 : ∃ a t : Nat, m = 3 ^ a * t ∧ t % 3 = 1 := hcore (fun p => h p)
  have c10 : ¬ R17A.NegShadowed m := R17A.shadow_not_negShadowed m (by omega) h
  have c11 : ∀ D E : Nat, D ≤ E →
      ∃ r' : Nat, r' ∈ surv (E + 1) ∧ r' % 3 ^ D = m % 3 ^ D ∧
        ∀ c' : Nat, R4A.killColumn r' = some c' →
          ∃ c : Nat, R4A.killColumn (m % 3 ^ D) = some c ∧ c ≤ c' := by
    intro D E hDE
    obtain ⟨r', hmem, hres, hkill⟩ := R15B.kill_descendants D E hDE (m % 3 ^ D) (hlev D)
    refine ⟨r', hmem, ?_, hkill⟩
    rw [Nat.mod_mod_of_dvd m (Nat.dvd_refl (3 ^ D))] at hres
    exact hres
  have c12 : 2187 ≤ m := R9A.shadow_ge_2187 m hm h
  exact ⟨R14C.shadow_portrait_full m hm h,
    ⟨shadow_hard_or_three m h, c2, c3, (R17D.dust_certificate_iff m).mpr ⟨by omega, h⟩,
      shadow_succ_iff_no_adjacent_ones m h, c5, c7, c8, c9, c10, c11, c12,
      shadow_ge_three_pow_thirteen m hm h⟩⟩

/-! ### Part 6 — the modules of the lane head merged before the last compile run -/

/- The kernel base `kernel_base_thirteen` and the lowest bound `shadow_ge_three_pow_thirteen` stand at
the end of Part 5, before the portrait that uses them. -/

/-- THE KILL RECEIPTS BELOW THE BASE (round 18b).  Every exponent 5 ≤ K < 3 ^ 13 has its digit 2
in a column at most 3 · D K + 3 (the candidate kill bound below the base); no kill column below
3 ^ 13 exceeds 36; the only exponent below 3 ^ 13 with the kill column 36 is 124984. -/
theorem kill_receipts_thirteen :
    (∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2) ∧
      (∀ K c, 5 ≤ K → K < 3 ^ 13 → R4A.killColumn K = some c → c ≤ 36) ∧
      (∀ K, K < 3 ^ 13 → R4A.killColumn K = some 36 → K = 124984) :=
  ⟨R18B.kill_bound5_below_three_pow_thirteen, R18B.kill_column_max_thirteen,
    R18B.maximiser_thirteen_unique⟩

/-- NO ADJACENT QUIET POWERS BELOW THE BASE (`R18B.no_adjacent_below_three_pow_thirteen`). -/
theorem no_adjacent_shadows_below_base :
    ∀ K : Nat, 1 ≤ K → K < 3 ^ 13 → ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) :=
  R18B.no_adjacent_below_three_pow_thirteen

/-- THE REFUTED SHARPENED KILL BOUND AND THE PAIR RECEIPTS BELOW THE BASE (round 18b).  The kill
bound cannot be sharpened to 3 · D K + 2 below 3 ^ 13: the counterexample is K = 567 (kill column
21, while 3 · D 567 + 2 = 20).  The adjacent pairs of the classes below 3 ^ 13 number 377 = fib 14,
and in every pair other than the paid pair (0, 1) one member has its first digit 2 at a column at
most 23 (`R18B.pairDiesFrom r 14 10 23`: the search from column 14 over the columns 14 .. 23 finds
the digit 2 of one member). -/
theorem refuted_and_pairs_kernel :
    ¬ (∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 2 ∧ d p (4 ^ K) = 2) ∧
    R18B.pairsBelowThirteen.length = R5A.fib 14 ∧
    ((R18B.pairsBelowThirteen.filter (fun r => decide (0 < r))).all
      (fun r => decide (R18B.pairDiesFrom r 14 10 23))) = true :=
  ⟨R18B.kill_bound_3D2_below_three_pow_thirteen_refuted, R18B.pairs_below_thirteen_count,
    R18B.pairs_below_thirteen_die⟩

/-- THE TOWER HALF BELOW 3 ^ 12 (`R20C.tower_half_below_three_pow_twelve`): every tower exponent
`3 ^ s · u < 3 ^ 12` of a sheet s ≥ 1 with a three-free core congruent to 4 or 7 modulo 9 owns a
digit 2 — `R19B.TowerHalf` on the range below 3 ^ 12. -/
theorem tower_half_kernel_base :
    ∀ s u : Nat, 1 ≤ s → 3 ^ s * u < 3 ^ 12 → ¬ 3 ∣ u → (u % 9 = 4 ∨ u % 9 = 7) →
      ∃ p : Nat, d p (4 ^ (3 ^ s * u)) = 2 :=
  R20C.tower_half_below_three_pow_twelve

/-- THE GATE IS ITS POSITIVE FACE (`R19C.gate_iff_positive_face`): no exponent K ≥ 5 is quiet
exactly when every exponent `3 ^ a · t` with `t ≡ 1 (mod 3)` other than 1 and 4 owns a digit 2 —
the open part of the gate is the class `t ≡ 1 (mod 3)`, since the class `t ≡ 2 (mod 3)` dies at
row a + 1 (`R17A.gate_kill_neg`). -/
theorem gate_iff_positive_face : R1D.Gate ↔ R19C.PositiveFace := R19C.gate_iff_positive_face

/-- THE LEDGER OF THE THIRD AUDIT (round 19c), gathered.  The positive face is the gate; the
scaled compression and the residual ghost compression are the same statement; a relative lock at
a core is a ghost ray; the exp-window law is the stabilized decimation; `UstarIrrational` implies
the Mahler input, which implies `NoThinCore`, which implies `NoNaturalPin`; and the pairs that
give the gate: the u* socket with either compression, `UstarIrrational` with either compression or
with the u* lane, the Mahler input with the residual ghost compression. -/
theorem ledger_audit3 :
    (R19C.PositiveFace ↔ R1D.Gate) ∧
    (R18D.ScaledCompression ↔ R16A.ResidualGhostCompression) ∧
    (∀ u : Nat, R18D.RelativeLock u ↔ R16A.GhostRay u) ∧
    (R16C.ExpWindowLaw ↔ R16C.StabilizedDecimation) ∧
    (R16C.UstarIrrational → R18D.MahlerSharp) ∧
    (R18D.MahlerSharp → R12B.NoThinCore) ∧
    (R12B.NoThinCore → R16B.NoNaturalPin) ∧
    (R16C.UstarSocket → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16C.UstarSocket → R18D.ScaledCompression → R1D.Gate) ∧
    (R16C.UstarIrrational → R16A.ResidualGhostCompression → R1D.Gate) ∧
    (R16C.UstarIrrational → R18D.ScaledCompression → R1D.Gate) ∧
    (R16C.UstarIrrational → R6A.UstarLane → R1D.Gate) ∧
    (R18D.MahlerSharp → R16A.ResidualGhostCompression → R1D.Gate) :=
  ⟨R19C.gate_iff_positive_face.symm, R19C.scaled_compression_iff_residual_ghost,
    R19C.relative_lock_iff_ghost_ray, R19C.exp_window_law_iff_stabilized,
    R19C.ustar_irrational_implies_mahler_sharp, R19C.mahler_sharp_implies_no_thin_core,
    R17C.no_natural_pin_of_no_thin_core, R19C.gate_of_ustar_socket_and_residual_ghost,
    R19C.gate_of_ustar_socket_and_scaled_compression,
    R19C.gate_of_ustar_irrational_and_residual_ghost,
    R19C.gate_of_ustar_irrational_and_scaled_compression,
    R19C.gate_of_ustar_irrational_and_ustar_lane, R19C.gate_of_mahler_and_residual_ghost⟩

/-- THE REFUTED FORMS OF THE THIRD AUDIT (round 19c), gathered: the banked walls without the
bound 500 < K (K = 0), from 1 (K = 1) and from 4 (K = 4); the u* socket without the bound 1 ≤ j
(j = 0), with the death level 17 (j = 567, death level 18) and with the death level 60
(j = 68728276381, death level 61); the exp-window law without the depth bound w ≤ s
((w, s, m) = (2, 0, 1)); the empty negative lane without the bound 0 < m (m = 0). -/
theorem ledger_refuted_audit3 :
    ¬ (∀ K : Nat, R14B.CantorianPower K → 3 ^ 997 < K) ∧
    ¬ (∀ K : Nat, 1 ≤ K → R14B.CantorianPower K → 3 ^ 997 < K) ∧
    ¬ (∀ K : Nat, 4 ≤ K → R14B.CantorianPower K → 3 ^ 997 < K) ∧
    ¬ (∀ j : Nat, ∃ w : Nat, R16C.udigit j w = 2) ∧
    ¬ (∀ j : Nat, 1 ≤ j → ∃ w : Nat, w ≤ 17 ∧ R16C.udigit j w = 2) ∧
    ¬ (∀ j : Nat, 1 ≤ j → ∃ w : Nat, w ≤ 60 ∧ R16C.udigit j w = 2) ∧
    ¬ (∀ w s : Nat, 1 ≤ w → ∀ m : Nat,
      d w (4 ^ m) = R16C.PhiExp w ((R16C.ustarL s * m) % 3 ^ (w + 1))) ∧
    ¬ (∀ m : Nat, ∃ p : Nat, R17A.digit3Inv m p = 2) :=
  ⟨R19C.refuted_banked_walls, R19C.refuted_banked_walls_from_one, R19C.refuted_banked_walls_from_four,
    R19C.refuted_ustar_socket_zero, R19C.refuted_socket_seventeen, R19C.refuted_socket_sixty,
    R19C.refuted_exp_window_without_depth, R19C.refuted_negative_lane_zero⟩

/-! ### Part 7 — the remaining proposition -/

/-- THE REMAINING PROPOSITION.  The gate holds exactly when both halves hold: the exact row
primitive at level 5 (every hard class from 5 on whose class modulo 243 survives level 5 has its
digit 2 beyond column 5) and the tower half (every tower-family exponent owns a digit 2).  Each
half follows from the gate (`R17B.rowExact_of_gate`, `R19B.tower_half_of_gate`); the converse of
either half alone is not proved. -/
theorem the_remaining_proposition : R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf :=
  R19B.gate_iff_row_and_tower_half

/-!
### THE FINAL LEDGER (round 20)

Every statement of the lane that stands in a proved relation to the gate
`R1D.Gate := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)`, with its exact Lean statement and its status.  The
status words are those of the header; each is a theorem of this file or of the lane (named next to
the status).  `quiet x` is `∀ p, d p x ≠ 2` in the namespace of each module.

THE TARGET (proved equivalent to the gate, open):
  `R1D.ErdosTernary2 := ∀ n, 9 ≤ n → noTernaryTwo (2 ^ n) = false`   — EQUIVALENT (`ledger_equivalent_3`).

THE OPEN PROPOSITION (the gate and its proved forms; all open, all equivalent):
  `R1D.Gate := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)`
  `R2B.TreeGate := ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K)`
  `R8C.TailF := ∀ K, 500 < K → OmegaTail K → ∃ p, d p (4 ^ K) = 2`
  `R6A.ustar_socket := ∀ c k j, (c = 0 ∨ c = 1 ∨ c = 4) → deg c ≤ k → j % 3 ≠ 0 → 5 ≤ c + 3 ^ k * j → ¬ UstarClean c k j`
  `R16C.ustar_socket := ∀ j, 1 ≤ j → ∃ w, udigit j w = 2`
  `∀ m : Nat, 5 ≤ m → ∃ q, d q (R9A.cleanQuot m) = 2`                           (the clean-word equation)
  the cut selector, the state selector, the general selector (`R12B.cut_selector_iff_gate`,
    `R12B.state_selector_iff_gate`, `R12B.selector_iff_gate`; no instance unless the gate fails)
  the two faces, with and without the exclusion v ≠ 4 (`R12B.faces_iff_gate`, `R12B.faces_full_iff_gate`)
  `R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane`              (`R12B.lanes_iff_gate`)
  `R6A.ParityStaircaseLane ∧ R6A.UstarLane`                                       (`R16A.gate_iff_stair_ustar`)
  `R10A.EvenLoud := ∀ K, 8 ≤ K → ∃ p, d p (4 ^ K) = 2`
  `R9A.RemainingContent := ∀ m, 5 ≤ m → ¬ EternallyShadowed m`
  `∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false`                          (`R17D.floor_identity`)
  `¬ ∃ K : Nat, 5 ≤ K ∧ R17D.DustCertificate K`                                   (`R17D.gate_of_one_lane`)
  `R17B.RowExact 5 ∧ R19B.TowerHalf`                                              (`the_remaining_proposition`; see below)
  `(∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧ (∀ u, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2)`  (`R20B.gate_two_families`)
  `∀ n : Nat, 9 ≤ n → ¬ R19A.quiet (2 ^ n)`                                       (`gate_iff_no_quiet_two_pow`)
  `R18D.MahlerCrown`                                                              (`mahler_crown_iff_gate`)
  — all EQUIVALENT to the gate (`ledger_equivalent_3`); none is proved, none is refuted.

THE REMAINING PROPOSITION, in two halves:
  `R17B.RowExact 5 := ∀ c, 5 ≤ c → hard c → c % 3 ^ 5 ∈ rowSurv 5 → ∃ j, 5 + 1 ≤ j ∧ d j (4 ^ c) = 2`
    — CONSEQUENCE of the gate (`R17B.rowExact_of_gate`); `RowExact 5 → R1D.Gate` is OPEN.
  `R19B.TowerHalf := ∀ s core, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) → ∃ p, d p (4 ^ (3 ^ s * core)) = 2`
    — CONSEQUENCE of the gate (`R19B.tower_half_of_gate`); `TowerHalf → R1D.Gate` is OPEN.
  Their conjunction is the gate (`the_remaining_proposition`).  `R19B.TowerPrimitiveExact` is
  equivalent to `TowerHalf` (`R19B.tower_primitive_exact_iff`).

EVERY STATEMENT STRONGER THAN THE GATE (implies the gate; no converse proved; `ledger_stronger_3`):
  `R7C.KillBound5 := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2`
  `R12B.WindowId := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2`   (implied by `KillBound5`)
  `∃ f, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)`   (equivalent to `WindowId`)
  `R8A.TwoadicRatio := ∀ x, quiet x → 1 ≤ x → 3 * v2 x ≤ 4 * R4A.D x`
  `R10A.Climb := ∀ K, 8 ≤ K → ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))`
  `R15A.tailF_tower_primitive` together with `R17B.RowExact 5`   (`R19B.gate_of_verbatim_and_row`)
  `R16B.StaircaseLaw` together with `R16A.ResidualGhostCompression`   (`R17C.gate_of_staircase_and_rgc`)
  `R16A.ResidualGhostCompression` together with `R16B.NoNaturalPin`   (`R17C.gate_of_rgc_and_no_natural_pin`)
  `R16A.Head4Fire`, `R16A.Head1Fire` together with `R16A.ResidualGhostCompression`
    (`R16A.full_erdos_of_six_exclusions`)
  `R18D.MahlerSharp` together with `R18D.ScaledCompression`   (`R18D.gate_of_mahler_and_compression`)
  `R16A.ResidualGhostCompression` together with `∀ u, ¬ 3 ∣ u → 5 ≤ u → R16A.GhostRay u → ¬ R18C.WindowDodge u`
    (`R18C.gate_of_no_natural_ghost`)
  `R16A.ResidualGhostCompression` together with `∀ u, ¬ 3 ∣ u → ¬ R16A.GhostRay u`   (`R18C.gate_of_no_free_ghost`)
  `R16C.UstarSocket` together with `R16C.ShadowCoreRides`   (`R16C.gate_of_socket_of_bridge`)
  `R12B.NoThinCore` together with `R6A.UstarLane`   (`R12B.gate_of_ustar_lane_of_no_thin_core`)
  `R16B.NoNaturalPin` together with `R6A.UstarLane`   (`R17C.gate_of_ustar_lane_and_no_natural_pin`)
  `R16A.ResidualGhostCompression` together with `R12B.NoThinCore`   (`R17C.gate_of_rgc_and_no_thin_core`)
  Whether any single one of `StaircaseLaw`, `NoNaturalPin`, `MahlerSharp`, `UstarSocket`,
  `ResidualGhostCompression`, `ScaledCompression` or the verbatim tower primitive alone implies the
  gate is OPEN.

EVERY OPEN CONSEQUENCE OF THE GATE (the gate implies it; no converse proved; `ledger_open_consequences_3`):
  `R15D.NoAdjacentShadows := ∀ K, 1 ≤ K → ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 1)))`
  `R17B.RowExact n` for every `5 ≤ n`
  `R16A.ResidualGhostCompression := ∀ K σ u, 500 < K → K = 3 ^ σ * u → ¬ 3 ∣ u → R4D.Shadow K → GhostRay u`   (vacuous under the gate)
  `R15A.tailF_row_primitive`, `R15A.tailF_row_primitive_mod243`, `R17B.monoRowPrim729`, `R17B.monoRowPrim2187`
  `R19B.TowerHalf`
  `R16C.BankedWalls := ∀ K, 500 < K → R14B.CantorianPower K → 3 ^ 997 < K`   (vacuous under the gate)
  `R16C.ShadowCoreRides := ∀ m, 5 ≤ m → R4D.Shadow m → ∃ c k j, R11A.CoveredAnchor m c k j ∧ InStrata (j * 4 ^ c)`   (vacuous under the gate)
  `R18D.ScaledCompression := ∀ K σ u, 500 < K → K = 3 ^ σ * u → ¬ 3 ∣ u → R4D.Shadow K → RelativeLock u`   (vacuous under the gate)

THE OPEN CONVERSE OF THE CLIMB (not a consequence of the gate):
  `R10A.ClimbOfEven := R10A.EvenLoud → R10A.Climb` is the implication `R1D.Gate → R10A.Climb`
  (`R14C.climb_of_even_iff_gate_imp_climb`); `R10A.ClimbOfEven ∨ R1D.Gate` is a theorem
  (`R14C.climb_of_even_or_gate`).  Whether the climb follows from the gate is OPEN.

HYPOTHESES WITH NO PROVED RELATION TO THE GATE (the audits `R17C`, `R19C`-class (e)):
  `R16A.RiderWindow`, `R16A.Head4Fire`, `R16A.Head4FirstTwo`, `R16A.Head1Fire`, `R16A.Head1FirstTwo`
    (all implied by `StaircaseLaw`, `R17C.staircase_law_gives_head_hypotheses`, and by `NoNaturalPin`,
    `R17C.no_natural_pin_vacates`; neither direction with the gate is proved);
  `R16C.UstarIrrational`   (implies `R18D.MahlerSharp` and `R12B.NoThinCore`, `ledger_audit3`; with
    either compression or the u* lane it gives the gate; neither direction with the gate itself is proved);
  `R16C.ExpWindowLaw`, `R16C.StabilizedDecimation`   (equivalent to each other; no relation to the gate proved);
  `R17A.NegativeLaneEmpty := ∀ m, 0 < m → ∃ p, digit3Inv m p = 2`   (the integer classification is
    `Gate ∧ NegativeLaneEmpty`, `R17A.integer_classification_iff`; neither direction with the gate is proved);
  `R19B.NoTowerDust`   (`Gate → NoTowerDust` and `NoTowerDust → TowerHalf` are OPEN, rA19b_towerhalf).

HYPOTHESES THAT ARE THEOREMS (`proved_hypotheses`):
  `R6A.SixExclusionLane`, `R16B.PositionThird`, `R16B.SurvivorCount`, `R16B.NoThirdClass`.

EVERY REFUTED STATEMENT (counterexample; `ledger_refuted_3`):
  `R8A.TwoadicLaw := ∀ x, quiet x → 1 ≤ x → v2 x ≤ R4A.D x + 2`   — x = 711830699769856 (`R12B.twoadic_law_refuted`)
  `∀ x, quiet x → 1 ≤ x → v2 x ≤ R4A.D x + 8`   — x = 667799382246031360 (`R12B.twoadic_linear_eight_refuted`)
  `R4A.KillBound := ∀ K, 1 ≤ K → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2`   — K = 1, 4 (`R7C.kill_bound_refuted`)
  the climb from K = 5   — K = 7 (`R12B.climb_from_five_refuted`)
  `∀ v, ¬ quiet (4 ^ (3 * v))`   — v = 0 (`R12B.face_zero_from_zero_refuted`)
  `∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v + 1))`   — v = 1 (`R12B.face_one_from_one_refuted`)
  `RowExact 5` with the bound `1 ≤ c`   — c = 1 (`R17B.refuted_row_exact_one`)
  the one-lane dichotomy without `1 ≤ K`   — K = 0 (`R17D.refuted_one_lane_zero`)
  "the one-lane certificate implies the survivor dust"   — core 4 (`R17D.refuted_certificate_imp_dust`)
  "the survivor dust implies the one-lane certificate"   — core 7 (`R17D.refuted_dust_imp_certificate`)
  the dictionary with the offsets `3 ≤ j ≤ m`   — (s, m, core) = (2, 3, 1) (`R17D.refuted_dictionary_index`)
  the dictionary without the window bound   — (s, m, core) = (1, 3, 2) (`R17D.refuted_dictionary_window`)
  the literal tower survivor count   — (s, n) = (1, 2) (`R17D.refuted_literal_tower_count`)
  the literal two-children law   — cores 4 and 1 (`R17D.refuted_literal_two_children`)
  the window law of the descent engine at H = 0   — (K, H) = (2, 0) (`R18D.refuted_window_row_two_zero`)
  the window congruence at the row `r = 2 H + 2`   — (K, H) = (6, 1) (`R18D.refuted_window_extension`)
  the pair-read formula without its roof   — (T, u, j) = (3, 1, 1) (`R18D.refuted_pair_read_without_roof`)
  the fire family as the class `u ≡ 1 [3]`   — (u, j) = (10, 4) (`R18D.refuted_fire_mod_three_class`)
  the cube law `quiet x → (quiet (x * x * x) ↔ x = 0 ∨ ∃ a, x = 3 ^ a)`   — x = 10 (`refuted_cube_form`)
  the product law as an equivalence   — (x, y) = (253, 271) (`refuted_product_iff_form`)
  the digit 2 at a column with two pairs   — (x, y, p) = (31, 37, 3) (`refuted_two_pairs_digit_form`)
  `quiet (2 * x) ↔ x = 0` without `quiet x`   — x = 2 (`refuted_two_mul_form`)
  the square law without `quiet x`   — x = 2 (`refuted_square_form`)
  the sum law without `quiet y`   — (x, y) = (0, 2) (`refuted_add_form`)
  the square root without `K = 0`   — K = 0 (`refuted_square_root_form`)
  "a family core in the dust has a quiet sheet power"   — (s, core) = (1, 7) (`refuted_dust_quiet_sheet`)
  "the family dust is empty below 3 ^ 9"   — cores 7 and 4 (`refuted_family_dust_empty`)
  the scaled level `quietN n u → quietN (n + 1) (3 * u)`   — (n, u) = (4, 1) (`refuted_scaled_level_form`)
  the tower identification outside the window   — (n, u) = (4, 7), (4, 13) (`refuted_tower_sheet_one_form`)
  the sheet-one family without `1 ≤ u`   — u = 0 (`R20B.refuted_sheet_family_zero`)
  the hard family without `5 ≤ c`   — c = 1 (`R20B.refuted_row_family_one`)

THE MODULES OF THE MERGED LANE HEAD (`f41456ea`; Part 6):
  the positive face `R19C.PositiveFace := ∀ a t, t % 3 = 1 → 3 ^ a * t ≠ 1 → 3 ^ a * t ≠ 4 → ∃ p, d p (4 ^ (3 ^ a * t)) = 2`
    — EQUIVALENT to the gate (`gate_iff_positive_face`);
  `R18D.ScaledCompression ↔ R16A.ResidualGhostCompression` and `RelativeLock u ↔ GhostRay u` (`ledger_audit3`);
  `R16C.UstarIrrational → R18D.MahlerSharp → R12B.NoThinCore → R16B.NoNaturalPin` (`ledger_audit3`); so
  `UstarIrrational` together with either compression or with `R6A.UstarLane` gives the gate, and the
  u* socket together with either compression gives the gate (`ledger_audit3`); alone, `UstarIrrational`
  and `UstarSocket` have no proved relation to the gate;
  REFUTED (`ledger_refuted_audit3`): the banked walls without the bound (K = 0, 1, 4), the u* socket
  without the bound (j = 0) and with the death levels 17 (j = 567) and 60 (j = 68728276381), the
  exp-window law without the depth bound ((w, s, m) = (2, 0, 1)), the empty negative lane without the
  bound (m = 0); in Lean (`ledger_refuted_audit3`):
    `¬ (∀ K : Nat, R14B.CantorianPower K → 3 ^ 997 < K)`
    `¬ (∀ K : Nat, 1 ≤ K → R14B.CantorianPower K → 3 ^ 997 < K)`
    `¬ (∀ K : Nat, 4 ≤ K → R14B.CantorianPower K → 3 ^ 997 < K)`
    `¬ (∀ j : Nat, ∃ w : Nat, R16C.udigit j w = 2)`
    `¬ (∀ j : Nat, 1 ≤ j → ∃ w : Nat, w ≤ 17 ∧ R16C.udigit j w = 2)`
    `¬ (∀ j : Nat, 1 ≤ j → ∃ w : Nat, w ≤ 60 ∧ R16C.udigit j w = 2)`
    `¬ (∀ w s : Nat, 1 ≤ w → ∀ m : Nat, d w (4 ^ m) = R16C.PhiExp w ((R16C.ustarL s * m) % 3 ^ (w + 1)))`
    `¬ (∀ m : Nat, ∃ p : Nat, R17A.digit3Inv m p = 2)`.

THE KERNEL BASE.  `3 ^ 13 = 1594323`: the shadows below 3 ^ 13 are exactly 0, 1 and 4
(`R18B.shadow_below_three_pow_thirteen`; `kernel_base_thirteen`), so a shadow from 5 on is at least
3 ^ 13 (`shadow_ge_three_pow_thirteen`); the kill bound and the kill column 36 hold below the base
(`kill_receipts_thirteen`); the tower half holds below 3 ^ 12 (`tower_half_kernel_base`);
REFUTED below the base: the kill bound sharpened to 3 · D K + 2 (K = 567); the adjacent pairs of
the classes below the base number 377 = fib 14 and every pair other than (0, 1) has a member whose
first digit 2 is at a column at most 23 (`refuted_and_pairs_kernel`).  The exact statements:
  `kernel_base_thirteen : ∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p : Nat, d p (4 ^ K) = 2`
  `shadow_ge_three_pow_thirteen (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 3 ^ 13 ≤ m`
  `kill_receipts_thirteen :
     (∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2) ∧
     (∀ K c, 5 ≤ K → K < 3 ^ 13 → R4A.killColumn K = some c → c ≤ 36) ∧
     (∀ K, K < 3 ^ 13 → R4A.killColumn K = some 36 → K = 124984)`
  `no_adjacent_shadows_below_base :
     ∀ K : Nat, 1 ≤ K → K < 3 ^ 13 → ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1)))`
  `tower_half_kernel_base :
     ∀ s u : Nat, 1 ≤ s → 3 ^ s * u < 3 ^ 12 → ¬ 3 ∣ u → (u % 9 = 4 ∨ u % 9 = 7) →
       ∃ p : Nat, d p (4 ^ (3 ^ s * u)) = 2`
  `refuted_and_pairs_kernel :
     ¬ (∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p, p ≤ 3 * R4A.D K + 2 ∧ d p (4 ^ K) = 2) ∧
     R18B.pairsBelowThirteen.length = R5A.fib 14 ∧
     ((R18B.pairsBelowThirteen.filter (fun r => decide (0 < r))).all
       (fun r => decide (R18B.pairDiesFrom r 14 10 23))) = true`.
The exact-arithmetic check `../scripts/r20a_check.py` evaluates every statement of this ledger on all
`K < 3 ^ 12` and the kernel base on all `K < 3 ^ 13`.
-/

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms gate_iff_no_quiet_two_pow
#print axioms gate_iff_cantorian_set
#print axioms mahler_crown_iff_gate
#print axioms ledger_equivalent_3
#print axioms ledger_stronger_3
#print axioms quiet_ten
#print axioms quiet_thousand
#print axioms refuted_cube_form
#print axioms refuted_dust_quiet_sheet
#print axioms refuted_family_dust_empty
#print axioms refuted_scaled_level_form
#print axioms refuted_tower_sheet_one_form
#print axioms refuted_one_lane_form
#print axioms refuted_certificate_imp_dust_form
#print axioms refuted_dust_imp_certificate_form
#print axioms refuted_dictionary_index_form
#print axioms refuted_dictionary_window_form
#print axioms refuted_literal_tower_count_form
#print axioms refuted_literal_two_children_form
#print axioms refuted_product_iff_form
#print axioms refuted_two_pairs_digit_form
#print axioms refuted_two_mul_form
#print axioms refuted_square_form
#print axioms refuted_add_form
#print axioms refuted_square_root_form
#print axioms ledger_refuted_3
#print axioms banked_walls_of_gate
#print axioms shadow_core_rides_of_gate
#print axioms ledger_open_consequences_3
#print axioms proved_hypotheses
#print axioms hard_mod_pow
#print axioms quietN_mod_pow
#print axioms shadow_mem_rowSurv
#print axioms sheet_one_of_shadow
#print axioms shadow_succ_iff_no_adjacent_ones
#print axioms shadow_hard_or_three
#print axioms shadow_portrait_3
#print axioms kernel_base_thirteen
#print axioms shadow_ge_three_pow_thirteen
#print axioms kill_receipts_thirteen
#print axioms no_adjacent_shadows_below_base
#print axioms refuted_and_pairs_kernel
#print axioms tower_half_kernel_base
#print axioms gate_iff_positive_face
#print axioms ledger_audit3
#print axioms ledger_refuted_audit3
#print axioms the_remaining_proposition

end R20A
