-- Operation 114, seat N05B (round 5): THE CHART MASTER LAW — the whole reduction chain of the repunit chart in one
-- file: which unproved inputs, exactly, suffice for the target and for residual termination, with every step proved
-- from the swarm's law files of this branch.
--
-- WHAT THIS FILE IS.  It restates NO theorem.  It names the unproved inputs of the chart as definitions of `Prop`
-- (each carries a LABEL line saying UNPROVED INPUT) and proves the master implications between them:
--   §1 THE TARGET SIDE.  Under the two sockets of the chart (N01C `op114_n01c_socket`, `op114_n01c_socket_B`) the
--      target follows from the death of the REMAINING CHARTS (N01C `op114_n01c_A_reduction`, `op114_n01c_B_reduction`
--      in the spine form `op114_n05b_aux_chart_iff`): `op114_n05b_target_of_sockets`.  Then the remaining-charts
--      input is WEAKENED by what is proved: N01A (the units `u < 27` other than `7, 12, 16, 21, 22` at the charts
--      `j ≥ 2`), N04D (every unit `u < 27` at every chart `j ≥ 2` in the second tree), and the kernel-decided
--      instances of the charts `j ≤ 1` of this file (§1): `op114_n05b_target_of_remaining`, whose remaining-charts
--      input ranges over the units `27 ≤ u` and the five units `7, 12, 16, 21, 22` (first tree) and over the units
--      `27 ≤ u` (second tree) only.
--   §2 THE RESIDUAL SIDE.  Residual termination (`GSTResidualOmegaTermination`, ErdosTernary2.lean L7058) follows
--      from the GATE SOCKET (N03D `op114_n03d_gate_socket`, the bridge from N03A's `op114_n03a_gate_socket`), the
--      NON-UNIFORM CHARTS INPUT and the BEYOND-FIRST-BLOCK INPUT: `op114_n05b_residual_of_inputs`.  The uniform
--      charts are settled by N03D whenever the twisted class `m · 4^(3^s)` has left the odometer tree by the scale
--      `s + k` (N03D `op114_n03d_socket_all`, `op114_n03d_exit_closes`; the least leaving scale, `Nat.find`); the
--      class is gate-free at that scale otherwise, and that is the hypothesis of the beyond-first-block input.  The
--      two inputs are stated with the parent gate of N2 (`∃ i, k ≤ i ∧ surviveCell …`, N2's closing statement
--      `op114_n2_residual_termination_iff_closing_cell`) as conclusion; `op114_n05b_gate_of_not_bad` is the bridge
--      from the bad-trace form through N2 `op114_n2_bad_trace_iff_parent_no_survive_from_k`, and
--      `op114_n05b_beyond_of_exit_cells` reads the beyond input through the block law of N03C
--      (`op114_n03c_exit_of_cell`: an exit cell of a chart number at an index `≥ s + k + 1`).
--   §3 THE CHAIN.  `op114_n05b_target_of_all_inputs`: the target follows from the two sockets of the survivor sets
--      of `ℤ_[3]` (N04A `op114_n04a_gate_socket_z`, `op114_n04a_digit_socket_z`: no natural but 0), the remaining
--      charts, the non-uniform charts and the indices beyond the first block — through residual termination and
--      R4 `op114_r4_sz1`; `op114_n05b_target_of_all_inputs_chart_route` is the same conclusion through the chart
--      side alone.
--
-- THE CAMPAIGN'S CHART STATEMENT, in the two Mathlib statements of N04APadicTowerLaw (quoted verbatim):
--   theorem op114_n04a_gate_socket_z_iff : op114_n04a_gate_socket_z ↔ op114_n03a_gate_socket
--   theorem op114_n04a_digit_socket_z_iff : op114_n04a_digit_socket_z ↔ op114_n01c_socket
--   with  def op114_n04a_gate_socket_z : Prop := ∀ n : Nat, ((n : ℕ) : ℤ_[3]) ∈ op114_n04a_S → n = 0
--        def op114_n04a_digit_socket_z : Prop := ∀ n : Nat, ((n : ℕ) : ℤ_[3]) ∈ op114_n04a_Sd → n = 0
-- (`op114_n04a_S`, `op114_n04a_Sd : Set ℤ_[3]` the closed compact survivor sets of the chart, `op114_n04a_isClosed_S`,
-- `op114_n04a_isCompact_S`, `op114_n04a_zero_mem_S` and the `Sd` analogues).  THE TARGET FOLLOWS FROM: the two
-- sockets of the survivor sets of `ℤ_[3]` (no natural but 0), the remaining charts, the non-uniform charts, and the
-- indices beyond the first block (`op114_n05b_target_of_all_inputs`; the chart side also carries the B socket
-- `op114_n01c_socket_B`, the socket of the second tree, which has no `ℤ_[3]` form on the branch).
--
-- Repository mathematics only: `ErdosTernary2.lean` (`sz1Target`, `GSTResidualOmegaTermination`, `GSTOriginClosed`,
-- `GSTNavigationWitness`, `GSTOmegaInfiniteBadTrace`, `gstNavigationConstant`, `c`, `gstDigit`, `gstCarry`,
-- `gstAffineMulCarry`), BX1 (`op114_bx1_Z`, `op114_bx1_master`, `op114_bx1_has_two_zero_iff`,
-- `op114_bx1_has_two_of_digit`, `op114_bx1_Z_pow`), B2 (`op114_b2_E`, `op114_b2_E_zero`, `op114_b2_E_one`), N01A
-- (`op114_n01a_E_two`, `op114_n01a_target_units`), N01C (`op114_n01c_socket`, `op114_n01c_socket_B`, `op114_n01c_Q`,
-- `op114_n01c_QB`, `op114_n01c_Q_spec`, `op114_n01c_QB_spec`, `op114_n01c_Q_le`, `op114_n01c_A_reduction`,
-- `op114_n01c_B_reduction`), N04D (`op114_n04d_all_units`), N03A (`op114_n03a_gate_socket`,
-- `op114_n03a_gateFree_mod`), N03D (`op114_n03d_gate_socket`, `op114_n03d_odometer_free`, `op114_n03d_socket_all`,
-- `op114_n03d_exit_closes`), N03C (`op114_n03c_chartNumber`, `op114_n03c_exit_of_cell`), N2 (`op114_n2_surviveCell`,
-- `op114_n2_bad_trace_iff_parent_no_survive_from_k`), N04A (`op114_n04a_gate_socket_z_iff`,
-- `op114_n04a_digit_socket_z_iff`), R4 (`op114_r4_sz1`).  Mathlib inside proofs only (`omega`, `by_cases`,
-- `by_contra`, `rcases`, `obtain`, `subst`, `decide` on closed numerals).
-- No sorry / admit / axiom / native_decide / set_option.  Every theorem is preceded by a `-- LABEL: NEW (...)` line.
--
-- DUPLICATE CHECK (bash $S/dupcheck.sh "<regex>" over every declaration of the branch at b69302fb, and the digests):
--   "n05b"                                   no hit: the prefix `op114_n05b_` is free.
--   "target_of_sockets|target_of_remaining|residual_of_inputs|target_of_all_inputs|remaining_charts|
--    input_nonuniform|input_beyond|master_law|of_all_inputs"
--                                            no hit (the nearest name match is PX `op114_px_alien_master_law`,
--                                            another object).
--   "\(.*\) : sz1Target|→ sz1Target|: sz1Target :="  the conditional target theorems of the branch:
--                                            D4 `d4_target_of_termination (hT) : sz1Target`, R4 `op114_r4_sz1 (hT)`,
--                                            R5 `op114_r5_target_of_termination (hT)`, T0 `op114_t0_of_termination`,
--                                            SZ1 `sz1_target_of_urt_sheet_zero`, `sz1_target_of_sheet_zero_termination`,
--                                            O2 `op114_o2_climb_pays_target`.  All take residual termination (or
--                                            another repository input) as THE hypothesis; none names the sockets and
--                                            the chart families as inputs.  Nearest chart statement: BX1
--                                            `op114_bx1_master : sz1Target ↔ op114_bx1_A ∧ op114_bx1_B` (an
--                                            equivalence; its sides are the unproved `op114_bx1_A`, `op114_bx1_B`).
--   "GSTResidualOmegaTermination$"           R2 `op114_r2_residual_termination_of_worlds / _of_lift /
--                                            _of_bad_reflection`, N1 `op114_n1_residual_of_natural_exit`, SZ1
--                                            `sz1_urt_to_termination` (inputs: the residual Navigation lift, the
--                                            prefix-one bad reflection, the natural exit, `my9URT`); N6
--                                            `op114_n6_residual_termination_iff_space_closing` and N2
--                                            `op114_n2_residual_termination_iff_closing_cell` (equivalences with
--                                            closing statements).  None takes the gate socket and the two chart
--                                            families as inputs.
--   "socket"                                 N01C `op114_n01c_socket*`, N03A `op114_n03a_gate_socket`,
--                                            N03D `op114_n03d_gate_socket`, N04A `op114_n04a_*_socket_z*` (the
--                                            inputs themselves and their equivalences; used, not restated).
--   "3 \^ k ≤ 4 \* c s|4 \* c s < 3 \^ k"     N02A, N02C, N03A, N03B, N03D, N8 (the uniform and the weak charts as
--                                            HYPOTHESES of exit theorems); no file states the non-uniform charts
--                                            as an input under the non-closed-chart hypothesis of L7058.
--   "op114_n03d_odometer_free"               N03D only (the tree, the twist, the exit below the leaving scale, the row
--                                            shift); the bridge `op114_n05b_aux_gate_socket_imp` from N03A's
--                                            `op114_n03a_gate_socket` (N03D does not import N03A) is new.
--   Why every theorem below is new: the file composes theorems of DIFFERENT law files (BX1 × N01C × N01A × N04D;
--                                            N03D × N03A × N2 × N03C × N04A × R4) into implications whose
--                                            hypotheses are the named unproved inputs; the kernel tables of §1
--                                            (`op114_n05b_table_*`: the units `u < 27` whose first two or three
--                                            socket trits are not 2) and the thirteen small instances
--                                            (`op114_n05b_small_*`: the charts `j ≤ 1` of the units `4, 13, 25` in
--                                            the first tree and of `1, 4, 10, 13, 19, 22` in the second) are on no
--                                            table of the branch (N01A and N04D decide the charts `j ≥ 2`; N04D
--                                            decides `4 · Z_(u · 3^2)`; the power form `Z m = (64 ^ m − 1) / 9`
--                                            of `op114_bx1_Z_pow` decides the indices `m ≤ 66` without the recursion
--                                            of `Z`).
--
-- CALCULATION (scripts/swarm/calc/N05BChartMasterLaw.py, python3 -I, 0 FAILS): the two master statements are
-- re-verified where the inputs are known to hold.
--   TARGET SIDE, `1 ≤ m < 3^8` (6560 indices; `u = m / 3^v`, `v = v3 m`; socket trits through the limit value
--   `u*` modulo `3^60`):  (A) 4685 indices die at the socket row `v + Q(u)` (`Q(u) < v + 2`), 1875 lie on the
--   remaining charts (`v + 2 ≤ Q(u)`) and all 1875 have a digit 2; 0 failures.  Of the 1875: 1871 have `u ≥ 27`
--   or `u ∈ {7, 12, 16, 21, 22}` (the restricted input), 4 are the charts `j ≤ 1` of the units below 27 outside the
--   five: `(u, j) = (4, 0), (4, 1), (13, 0), (25, 0)` with the first digit 2 at rows 8, 9, 3, 4; none needs N01A on
--   this range (the units below 27 outside the five with a remaining chart `j ≥ 2` would need `Q(u) ≥ 4`: only
--   `7, 16, 22` qualify, all in the five).  (B) 4687 die at the B-socket row, 1872 lie on the remaining charts and
--   all have a digit 2; 0 failures; the exception `(u, j) = (1, 0)` (`4 · Z_1 = 28`) is excluded; of the 1872,
--   1858 have `u ≥ 27` (the restricted input), 5 are settled by N04D (`j ≥ 2`), 9 are the charts `j ≤ 1` of the
--   units `1, 4, 10, 13, 19, 22`: `(u, j, m, first digit 2) = (1, 1, 3, 5), (4, 0, 4, 8), (4, 1, 12, 4), (10, 0, 10, 4),
--   (13, 0, 13, 7), (19, 0, 19, 2), (19, 1, 57, 4), (22, 0, 22, 2), (22, 1, 66, 5)`.
--   First socket trits `Q(u)` of the units `u < 27`: 1→1, 2→0, 4→3, 5→0, 7→14, 8→0, 10→1, 11→0, 13→2, 14→0, 16→4,
--   17→0, 19→1, 20→0, 22→6, 23→0, 25→2, 26→0;  first B-socket trits `QB(u)`: 1→3, 2→0, 4→4, 5→0, 7→1, 8→0, 10→2,
--   11→0, 13→2, 14→0, 16→1, 17→0, 19→4, 22→6, 23→0, 25→1, 26→0.
--   The chart test against the socket: `j + 2 ≤ Q(u) ↔ ∀ q < j + 2, digit3 (u · E_q) q ≠ 2` on `u < 200`, `j < 8`
--   (both trees).  The kernel tables of §1: the units `u < 27` with trits 0, 1 of `u · u*` not 2 are
--   `{4, 7, 13, 16, 22, 25}`, with trits 0, 1, 2 not 2 `{4, 7, 16, 22}`; with trits 0, 1 of `4 · u · u*` not 2
--   `{1, 4, 10, 13, 19, 22}`, with trits 0, 1, 2 not 2 `{1, 4, 19, 22}`; the same through `E 0 = 7`, `E 1 = 9709`,
--   `E 2 = 222399981598543` (trit `q` of the multiple by `E q`), the form the kernel decides.  The thirteen small
--   instances in the power form `digit3 (Z m) r` / `digit3 (4 · Z m) r` with `Z m = (64 ^ m − 1) / 9`.
--   RESIDUAL SIDE, the charts `s ≤ 3`, `k ≤ 12`, `m < 81`, `m % 3 ≠ 0`, `¬ GSTOriginClosed s k (m % 3)`: 864 charts
--   (1080 closed); every one has a child witness; every one has a parent gate below index 40 (0 complete-bad
--   orbits); the three parts exhaust them: 192 uniform charts whose twisted class `m · 4^(3^s)` leaves the odometer
--   tree by the scale `s + k` (N03D), 621 non-uniform charts, 51 uniform charts whose twisted class is gate-free at
--   the scale `s + k` (the beyond input; their twisted classes leave at scales 6 .. 17, all by 20: the gate socket
--   holds on this range); the orbit-tree law of N03D re-verified on (1,4), (1,6), (2,10), (3,32) for `J ≤ s + k + 1`.
--   RESIDUAL SIDE, smallest instances: the non-uniform chart (1, 1, 1) (`4 · c 1 = 28 ≥ 3`), first gate at index 7;
--   the beyond chart (1, 4, 7), twisted class `7 · 64 = 448` leaving at scale 7 > 5 = s + k, first gate at index 6.
--
-- THE TARGET IS NOT PROVED HERE.  The unproved inputs named in this file (every one is a definition of `Prop`
-- with a LABEL line saying UNPROVED INPUT; none is proved here or anywhere on the branch):
--   target side:  `op114_n01c_socket` (the digit socket; `= op114_n04a_digit_socket_z` by N04A),
--                 `op114_n01c_socket_B` (the B socket, the second tree),
--                 `op114_n05b_remaining_charts_restricted` (the remaining charts of the first tree on the units
--                 `27 ≤ u` and `u ∈ {7, 12, 16, 21, 22}`),
--                 `op114_n05b_remaining_charts_B_restricted` (the remaining charts of the second tree on `27 ≤ u`);
--                 `op114_n05b_remaining_charts`, `op114_n05b_remaining_charts_B` are the unreduced forms.
--   residual side: `op114_n03d_gate_socket` (the gate socket; `= op114_n03a_gate_socket` through
--                 `op114_n05b_aux_gate_socket_imp`, hence `= op114_n04a_gate_socket_z` by N04A),
--                 `op114_n05b_input_nonuniform` (the non-uniform charts),
--                 `op114_n05b_input_beyond` (the indices beyond the first block; `op114_n05b_input_beyond_exit_cells`
--                 is its form through the block law of N03C).
--
-- THE CLOSING TABLE (which files settle which part of each input, and the smallest instance still remaining):
--   input                                   | settled part (files)                                   | smallest remaining instance
--   ----------------------------------------|--------------------------------------------------------|-------------------------------------------
--   digit socket `op114_n01c_socket`        | trit 0 (`u ≡ 2 mod 3`), trit 1 (`u ≡ 1 mod 9`): N01C   | the unit 7 (first socket trit 14) and
--   (`op114_n04a_digit_socket_z`)           | `op114_n01c_death_row_mod_two/_nine`; the chart unit's  | the units with a long first trit
--                                           | residue tables: N01A §1, N04D §1; `E 0..4`: B2, N01A; the | (calculation: all 486 units `u < 3^6`
--                                           | tree form, `ℤ_[3]` form, equivalences: N04A §2, §5       | have one, maximal 19 at `u = 679`)
--   B socket `op114_n01c_socket_B`          | the units `u < 27` at the charts `j ≥ 2`: N04D §4         | the unit 1 at the charts 0, 1 (`QB = 3`,
--                                                                                                    | `4 · Z_3`, first digit 2 at row 5: §1)
--   remaining charts, first tree            | units `u < 27` outside `7, 12, 16, 21, 22`, `j ≥ 2`:    | the unit 7 at its charts `j ≤ 12`
--   `op114_n05b_remaining_charts_restricted`| N01A `op114_n01a_target_units`; families 4, 12, 13, 16:  | (`Q(7) = 14`); `j = 2, 4`: N01A; the
--                                           | N01A §4; the charts `(4, 0), (4, 1), (13, 0), (25, 0)`:   | others are finite instances (`Z_21`:
--                                           | §1 of this file                                         | first digit 2 at row 8)
--   remaining charts, second tree           | units `u < 27`, `j ≥ 2`: N04D `op114_n04d_all_units`;    | the unit 28 at its charts `j ≤ 5`
--   `op114_n05b_remaining_charts_B_restricted`| the nine charts `j ≤ 1` of `1, 4, 10, 13, 19, 22`: §1   | (`QB(28) = 7`; `4 · Z_28`: row 3)
--   gate socket `op114_n03a_gate_socket` =  | lift law, prefix law, counts, class lists at scales 1, 2: | the unit 7 (no first-block gate
--   `op114_n03d_gate_socket`                | N03A; depth-3 tables, orbit tree, row shift: N03D; the    | through scale 20 by calculation; the
--   (`op114_n04a_gate_socket_z`)            | survivor set `S ⊆ ℤ_[3]` closed, compact, `0 ∈ S`: N04A §4| 61 units `u < 3^6` with none ≤ 8)
--   non-uniform charts `op114_n05b_input_   | weak charts (`c s < 3^k`) of the classes 5, 10 (mod 27) at | the chart (1, 1, 1)
--   nonuniform`                             | index 2 and 5, 10, 15, 20, 25, 30 (mod 81) at index 3:    |
--                                           | N02C §5–§6; the exit tables of (2, 5..8), (3, 8..30):      |
--                                           | N03B §3; the first block of every chart: N03B §1, R6      |
--   beyond the first block `op114_n05b_     | uniform charts whose twisted class leaves by `s + k`:     | the chart (1, 4, 7) (twisted class
--   input_beyond`                           | N03D `op114_n03d_socket_reduction`; the chart (1, 4)       | 448 leaves at scale 7; first gate
--                                           | through index 23: N03C §5; the block law, orbit law:      | at index 6)
--                                           | N03C §2–§3; the echo block `s+1 ≤ j ≤ 2s+1`: N02A         |
import ErdosTernary2
import BX1RepunitReductionLaw
import B2SpineLaw
import N01AZoneFamiliesLaw
import N01CSocketLaw
import N04DSecondTreeUnitsLaw
import N2SurviveCellLaw
import N03AGateTreeLaw
import N03CBlockLaw
import N03DOrbitTreeLaw
import N04APadicTowerLaw
import R4EvenUniversalLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The target side: the sockets and the remaining charts -/

/-- **THE REMAINING CHARTS OF THE FIRST TREE** (UNPROVED INPUT).  Under the digit socket, (A) is equivalent to the
death of the charts `j` with `j + 2 ≤ Q(u)` (N01C `op114_n01c_A_reduction`); by `op114_n05b_aux_chart_iff` these
are exactly the charts whose spine rows carry no socket trit: `∀ q < j + 2, digit3 (u · E_q) q ≠ 2`. -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_remaining_charts : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → ∀ j : Nat,
    (∀ q : Nat, q < j + 2 → digit3 (u * op114_b2_E q) q ≠ 2) →
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true

/-- **THE REMAINING CHARTS OF THE SECOND TREE** (UNPROVED INPUT): the same for the sheet `4 · Z`, with the paid
exception `(u, j) = (1, 0)` (`4 · Z_1 = 28 = 1001_3`, N01C `op114_n01c_B_reduction`). -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_remaining_charts_B : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → ∀ j : Nat, ¬ (u = 1 ∧ j = 0) →
    (∀ q : Nat, q < j + 2 → digit3 (4 * u * op114_b2_E q) q ≠ 2) →
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true

/-- **THE REMAINING CHARTS OF THE FIRST TREE, RESTRICTED** (UNPROVED INPUT): the units `27 ≤ u` and the five units
`7, 12, 16, 21, 22` — the units and charts that N01A (`u < 27` outside the five, `j ≥ 2`) and §1 of this file (the
charts `j ≤ 1`) do not settle.  `op114_n05b_target_of_remaining` proves the target from this restricted input. -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_remaining_charts_restricted : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → (27 ≤ u ∨ u = 7 ∨ u = 12 ∨ u = 16 ∨ u = 21 ∨ u = 22) → ∀ j : Nat,
    (∀ q : Nat, q < j + 2 → digit3 (u * op114_b2_E q) q ≠ 2) →
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true

/-- **THE REMAINING CHARTS OF THE SECOND TREE, RESTRICTED** (UNPROVED INPUT): the units `27 ≤ u` (N04D settles
every unit `u < 27` at every chart `j ≥ 2`; §1 of this file the charts `j ≤ 1`). -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_remaining_charts_B_restricted : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → 27 ≤ u → ∀ j : Nat, ¬ (u = 1 ∧ j = 0) →
    (∀ q : Nat, q < j + 2 → digit3 (4 * u * op114_b2_E q) q ≠ 2) →
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true

/-- **THE CHART TEST.**  For a unit with a socket trit, the chart `j` is a remaining chart (`j + 2 ≤ Q(u)`, the
first socket trit of N01C) exactly when no socket trit lies below `j + 2`. -/
-- LABEL: NEW (N01C op114_n01c_Q_le + op114_n01c_Q_spec)
theorem op114_n05b_aux_chart_iff (u : Nat) (h : ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2) (j : Nat) :
    j + 2 ≤ op114_n01c_Q u h ↔ ∀ q : Nat, q < j + 2 → digit3 (u * op114_b2_E q) q ≠ 2 := by
  constructor
  · intro hle q hq h2
    have hQ := op114_n01c_Q_le u h q h2
    omega
  · intro hfree
    rcases Nat.lt_or_ge (j + 2) (op114_n01c_Q u h) with hlt | hge
    · exact Nat.le_of_lt hlt
    · by_contra hcon
      have hlt' : op114_n01c_Q u h < j + 2 := by omega
      exact absurd (op114_n01c_Q_spec u h) (hfree (op114_n01c_Q u h) hlt')

/-- The chart test of the second tree (the first B-socket trit of N01C). -/
-- LABEL: NEW (N01C op114_n01c_QB_spec)
theorem op114_n05b_aux_chart_B_iff (u : Nat) (h : ∃ q : Nat, digit3 (4 * u * op114_b2_E q) q = 2) (j : Nat) :
    j + 2 ≤ op114_n01c_QB u h ↔ ∀ q : Nat, q < j + 2 → digit3 (4 * u * op114_b2_E q) q ≠ 2 := by
  constructor
  · intro hle q hq h2
    have hQ := (op114_n01c_QB_spec u h).2 q h2
    omega
  · intro hfree
    rcases Nat.lt_or_ge (j + 2) (op114_n01c_QB u h) with hlt | hge
    · exact Nat.le_of_lt hlt
    · by_contra hcon
      have hlt' : op114_n01c_QB u h < j + 2 := by omega
      exact absurd (op114_n01c_QB_spec u h).1 (hfree (op114_n01c_QB u h) hlt')

/-- **THE MASTER LAW OF THE TARGET SIDE.**  The target follows from the digit socket, the B socket and the death of
the remaining charts of both trees.  Every step is a theorem of BX1 and N01C. -/
-- LABEL: NEW (BX1 op114_bx1_master × N01C op114_n01c_A_reduction / op114_n01c_B_reduction × the chart test)
theorem op114_n05b_target_of_sockets (hsock : op114_n01c_socket) (hsockB : op114_n01c_socket_B)
    (hremA : op114_n05b_remaining_charts) (hremB : op114_n05b_remaining_charts_B) : sz1Target :=
  (op114_bx1_master).2
    ⟨(op114_n01c_A_reduction hsock).2 (fun u hu hu3 j hj =>
        hremA u hu hu3 j ((op114_n05b_aux_chart_iff u (hsock u hu hu3) j).1 hj)),
      (op114_n01c_B_reduction hsockB).2 (fun u hu hu3 j hex hj =>
        hremB u hu hu3 j hex ((op114_n05b_aux_chart_B_iff u (hsockB u hu hu3) j).1 hj))⟩

/-! ### The kernel tables of the charts `j ≤ 1` for the units below 27 -/

/-- The units `u < 27` whose socket trits 0 and 1 are not 2 (the charts `j = 0` that remain): exactly
`4, 7, 13, 16, 22, 25` (trit 0 of `u · E 0 = u · 7`, trit 1 of `u · E 1 = u · 9709`).  Kernel form: a unit
`v < 27` with both trits not 2 is in the list (a disjunction, no implication, so that `decide` applies). -/
-- LABEL: NEW (kernel numerals: the 18 units below 27, two trits)
theorem op114_n05b_table_A_two :
    ∀ v < 27, ¬ (v % 3 ≠ 0 ∧ digit3 (v * 7) 0 ≠ 2 ∧ digit3 (v * 9709) 1 ≠ 2) ∨
      v = 4 ∨ v = 7 ∨ v = 13 ∨ v = 16 ∨ v = 22 ∨ v = 25 := by
  decide

/-- The units `u < 27` whose socket trits 0, 1, 2 are not 2 (the charts `j = 1` that remain): exactly
`4, 7, 16, 22` (trit 2 of `u · E 2 = u · 222399981598543`).  Kernel form as above. -/
-- LABEL: NEW (kernel numerals: the 18 units below 27, three trits)
theorem op114_n05b_table_A_three :
    ∀ v < 27, ¬ (v % 3 ≠ 0 ∧ digit3 (v * 7) 0 ≠ 2 ∧ digit3 (v * 9709) 1 ≠ 2 ∧
      digit3 (v * 222399981598543) 2 ≠ 2) ∨ v = 4 ∨ v = 7 ∨ v = 16 ∨ v = 22 := by
  decide

/-- The second tree: the units `u < 27` whose B-socket trits 0 and 1 are not 2 (the charts `j = 0` that remain):
exactly `1, 4, 10, 13, 19, 22`.  Kernel form as above. -/
-- LABEL: NEW (kernel numerals: the 18 units below 27, two trits)
theorem op114_n05b_table_B_two :
    ∀ v < 27, ¬ (v % 3 ≠ 0 ∧ digit3 (4 * v * 7) 0 ≠ 2 ∧ digit3 (4 * v * 9709) 1 ≠ 2) ∨
      v = 1 ∨ v = 4 ∨ v = 10 ∨ v = 13 ∨ v = 19 ∨ v = 22 := by
  decide

/-- The second tree: the units `u < 27` whose B-socket trits 0, 1, 2 are not 2 (the charts `j = 1` that remain):
exactly `1, 4, 19, 22`.  Kernel form as above. -/
-- LABEL: NEW (kernel numerals: the 18 units below 27, three trits)
theorem op114_n05b_table_B_three :
    ∀ v < 27, ¬ (v % 3 ≠ 0 ∧ digit3 (4 * v * 7) 0 ≠ 2 ∧ digit3 (4 * v * 9709) 1 ≠ 2 ∧
      digit3 (4 * v * 222399981598543) 2 ≠ 2) ∨ v = 1 ∨ v = 4 ∨ v = 19 ∨ v = 22 := by
  decide

/-- The repunit in power form: `Z m = (64 ^ m − 1) / 9` (BX1 `9 · Z m + 1 = 64 ^ m`).  The kernel decides the
trits of `Z m` through this form without unfolding the recursion of `Z`. -/
-- LABEL: NEW (BX1 op114_bx1_Z_pow)
theorem op114_n05b_aux_Z_pow (m : Nat) : op114_bx1_Z m = (64 ^ m - 1) / 9 := by
  have h : 9 * op114_bx1_Z m + 1 = 64 ^ m := op114_bx1_Z_pow m
  exact (Nat.div_eq_of_eq_mul_left (show 0 < 9 by decide) (by omega)).symm

/-- SMALL INSTANCE `(u, j) = (4, 0)`: `Z_4` has a digit 2 at row 8. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_four : hasTernaryTwo (op114_bx1_Z 4) = true :=
  op114_bx1_has_two_of_digit _ 8 (by rw [op114_n05b_aux_Z_pow 4]; decide)

/-- SMALL INSTANCE `(u, j) = (4, 1)`: `Z_12` has a digit 2 at row 9. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_twelve : hasTernaryTwo (op114_bx1_Z 12) = true :=
  op114_bx1_has_two_of_digit _ 9 (by rw [op114_n05b_aux_Z_pow 12]; decide)

/-- SMALL INSTANCE `(u, j) = (13, 0)`: `Z_13` has a digit 2 at row 3. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_thirteen : hasTernaryTwo (op114_bx1_Z 13) = true :=
  op114_bx1_has_two_of_digit _ 3 (by rw [op114_n05b_aux_Z_pow 13]; decide)

/-- SMALL INSTANCE `(u, j) = (25, 0)`: `Z_25` has a digit 2 at row 4. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_twentyfive : hasTernaryTwo (op114_bx1_Z 25) = true :=
  op114_bx1_has_two_of_digit _ 4 (by rw [op114_n05b_aux_Z_pow 25]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (1, 1)`: `4 · Z_3` has a digit 2 at row 5. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_one_three_B : hasTernaryTwo (4 * op114_bx1_Z 3) = true :=
  op114_bx1_has_two_of_digit _ 5 (by rw [op114_n05b_aux_Z_pow 3]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (4, 0)`: `4 · Z_4` has a digit 2 at row 8. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_four_B : hasTernaryTwo (4 * op114_bx1_Z 4) = true :=
  op114_bx1_has_two_of_digit _ 8 (by rw [op114_n05b_aux_Z_pow 4]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (4, 1)`: `4 · Z_12` has a digit 2 at row 4. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_twelve_B : hasTernaryTwo (4 * op114_bx1_Z 12) = true :=
  op114_bx1_has_two_of_digit _ 4 (by rw [op114_n05b_aux_Z_pow 12]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (10, 0)`: `4 · Z_10` has a digit 2 at row 4. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_ten_B : hasTernaryTwo (4 * op114_bx1_Z 10) = true :=
  op114_bx1_has_two_of_digit _ 4 (by rw [op114_n05b_aux_Z_pow 10]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (13, 0)`: `4 · Z_13` has a digit 2 at row 7. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_thirteen_B : hasTernaryTwo (4 * op114_bx1_Z 13) = true :=
  op114_bx1_has_two_of_digit _ 7 (by rw [op114_n05b_aux_Z_pow 13]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (19, 0)`: `4 · Z_19` has a digit 2 at row 2. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_nineteen_B : hasTernaryTwo (4 * op114_bx1_Z 19) = true :=
  op114_bx1_has_two_of_digit _ 2 (by rw [op114_n05b_aux_Z_pow 19]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (19, 1)`: `4 · Z_57` has a digit 2 at row 4. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_fiftyseven_B : hasTernaryTwo (4 * op114_bx1_Z 57) = true :=
  op114_bx1_has_two_of_digit _ 4 (by rw [op114_n05b_aux_Z_pow 57]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (22, 0)`: `4 · Z_22` has a digit 2 at row 2. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_twentytwo_B : hasTernaryTwo (4 * op114_bx1_Z 22) = true :=
  op114_bx1_has_two_of_digit _ 2 (by rw [op114_n05b_aux_Z_pow 22]; decide)

/-- SECOND TREE, SMALL INSTANCE `(u, j) = (22, 1)`: `4 · Z_66` has a digit 2 at row 5. -/
-- LABEL: NEW (kernel numeral in the power form)
theorem op114_n05b_small_sixtysix_B : hasTernaryTwo (4 * op114_bx1_Z 66) = true :=
  op114_bx1_has_two_of_digit _ 5 (by rw [op114_n05b_aux_Z_pow 66]; decide)

/-- **THE MASTER LAW OF THE TARGET SIDE WITH THE RESTRICTED INPUT.**  The remaining-charts input ranges over the
units `27 ≤ u` and the five units `7, 12, 16, 21, 22` (first tree) and over the units `27 ≤ u` (second tree) only:
N01A settles the units `u < 27` outside the five at the charts `j ≥ 2`, N04D every unit `u < 27` at the charts
`j ≥ 2` of the second tree, and the kernel tables and small instances above the charts `j ≤ 1`. -/
-- LABEL: NEW (N01A op114_n01a_target_units + N04D op114_n04d_all_units + the kernel tables and small instances
-- + op114_n05b_target_of_sockets)
theorem op114_n05b_target_of_remaining (hsock : op114_n01c_socket) (hsockB : op114_n01c_socket_B)
    (hremA : op114_n05b_remaining_charts_restricted)
    (hremB : op114_n05b_remaining_charts_B_restricted) : sz1Target := by
  refine op114_n05b_target_of_sockets hsock hsockB ?_ ?_
  · intro u hu hu3 j hsp
    by_cases h27 : 27 ≤ u
    · exact hremA u hu hu3 (Or.inl h27) j hsp
    · by_cases hfive : u = 7 ∨ u = 12 ∨ u = 16 ∨ u = 21 ∨ u = 22
      · exact hremA u hu hu3 (Or.inr hfive) j hsp
      · rcases Nat.lt_or_ge j 2 with hj | hj
        · have t0 := hsp 0 (by omega)
          have t1 := hsp 1 (by omega)
          rw [op114_b2_E_zero] at t0
          rw [op114_b2_E_one] at t1
          rcases Nat.lt_or_ge j 1 with hj0 | hj1
          · have hj0' : j = 0 := by omega
            subst hj0'
            rcases op114_n05b_table_A_two u (by omega) with h | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (h ⟨hu3, t0, t1⟩).elim
            · exact op114_n05b_small_four
            · exact (hfive (Or.inl rfl)).elim
            · exact op114_n05b_small_thirteen
            · exact (hfive (Or.inr (Or.inr (Or.inl rfl)))).elim
            · exact (hfive (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
            · exact op114_n05b_small_twentyfive
          · have hj1' : j = 1 := by omega
            subst hj1'
            have t2 := hsp 2 (by omega)
            rw [op114_n01a_E_two] at t2
            rcases op114_n05b_table_A_three u (by omega) with h | rfl | rfl | rfl | rfl
            · exact (h ⟨hu3, t0, t1, t2⟩).elim
            · exact op114_n05b_small_twelve
            · exact (hfive (Or.inl rfl)).elim
            · exact (hfive (Or.inr (Or.inr (Or.inl rfl)))).elim
            · exact (hfive (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
        · exact (op114_bx1_has_two_zero_iff (u * 3 ^ j)).1
            (op114_n01a_target_units j hj u hu (by omega) (fun h => hfive (Or.inl h))
              (fun h => hfive (Or.inr (Or.inl h))) (fun h => hfive (Or.inr (Or.inr (Or.inl h))))
              (fun h => hfive (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              (fun h => hfive (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · intro u hu hu3 j hex hsp
    by_cases h27 : 27 ≤ u
    · exact hremB u hu hu3 h27 j hex hsp
    · rcases Nat.lt_or_ge j 2 with hj | hj
      · have t0 := hsp 0 (by omega)
        have t1 := hsp 1 (by omega)
        rw [op114_b2_E_zero] at t0
        rw [op114_b2_E_one] at t1
        rcases Nat.lt_or_ge j 1 with hj0 | hj1
        · have hj0' : j = 0 := by omega
          subst hj0'
          rcases op114_n05b_table_B_two u (by omega) with h | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (h ⟨hu3, t0, t1⟩).elim
          · exact (hex ⟨rfl, rfl⟩).elim
          · exact op114_n05b_small_four_B
          · exact op114_n05b_small_ten_B
          · exact op114_n05b_small_thirteen_B
          · exact op114_n05b_small_nineteen_B
          · exact op114_n05b_small_twentytwo_B
        · have hj1' : j = 1 := by omega
          subst hj1'
          have t2 := hsp 2 (by omega)
          rw [op114_n01a_E_two] at t2
          rcases op114_n05b_table_B_three u (by omega) with h | rfl | rfl | rfl | rfl
          · exact (h ⟨hu3, t0, t1, t2⟩).elim
          · exact op114_n05b_small_one_three_B
          · exact op114_n05b_small_twelve_B
          · exact op114_n05b_small_fiftyseven_B
          · exact op114_n05b_small_sixtysix_B
      · exact op114_n04d_all_units j hj u hu (by omega)

/-! ## 2. The residual side: the gate socket, the non-uniform charts, the indices beyond the first block -/

/-- **THE NON-UNIFORM CHARTS INPUT** (UNPROVED INPUT).  On every chart `(s, k, m)` with `¬ GSTOriginClosed s k (m % 3)`
whose child world has a Navigation witness — the hypotheses of `GSTResidualOmegaTermination` — that is NOT uniform
(`3 ^ k ≤ 4 · c s`, i.e. the seed `(4 · (c s % 3^k)) / 3^k` or the tail `c s / 3^k` of the parent do not vanish),
the parent orbit has a gate at an index `≥ k`: a SURVIVE cell of the parent world at a row `k + i` (N2's closing
statement `op114_n2_residual_termination_iff_closing_cell`). -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_input_nonuniform : Prop :=
  ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    3 ^ k ≤ 4 * c s → GSTNavigationWitness (gstNavigationConstant (s + k) m) →
    ∃ i : Nat, k ≤ i ∧ op114_n2_surviveCell (gstNavigationConstant s (1 + 3 ^ k * m)) i

/-- **THE BEYOND-FIRST-BLOCK INPUT** (UNPROVED INPUT).  On every uniform chart (`4 · c s < 3 ^ k`) with
`¬ GSTOriginClosed s k (m % 3)` and a child witness whose twisted class `m · 4^(3^s)` is still gate-free at the
scale `s + k` — the first block of the child reaches the indices `< s + k + 1`, and N03D settles the orbit only when
the class has left the odometer tree by that scale — the parent orbit has a gate at an index `≥ k`. -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_input_beyond : Prop :=
  ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    4 * c s < 3 ^ k → op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) (s + k) →
    GSTNavigationWitness (gstNavigationConstant (s + k) m) →
    ∃ i : Nat, k ≤ i ∧ op114_n2_surviveCell (gstNavigationConstant s (1 + 3 ^ k * m)) i

/-- THE GATE FORM OF THE CONCLUSION.  No complete-bad orbit is the existence of a parent gate at an index `≥ k`
(the constructive direction of N2's reading of the bad trace). -/
-- LABEL: NEW (N2 op114_n2_bad_trace_iff_parent_no_survive_from_k)
theorem op114_n05b_gate_of_not_bad (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : ¬ GSTOmegaInfiniteBadTrace s k m) :
    ∃ i : Nat, k ≤ i ∧ op114_n2_surviveCell (gstNavigationConstant s (1 + 3 ^ k * m)) i := by
  by_contra hex
  apply h
  refine (op114_n2_bad_trace_iff_parent_no_survive_from_k s k m hs hk).2 ?_
  intro i hi hS
  exact hex ⟨i, hi, hS⟩

/-- **THE MASTER LAW OF THE RESIDUAL SIDE.**  Residual termination follows from the gate socket, the non-uniform
charts input and the beyond-first-block input.  Uniform chart: the gate socket gives the leaving scale of the
twisted class (N03D `op114_n03d_socket_all`); the LEAST one (`Nat.find` on the classical decidability predicate
of the tree) either reaches the first block of the child
(`t ≤ s + k`: N03D `op114_n03d_exit_closes` settles the orbit without any input) or lies beyond it, and then the
class is gate-free at the scale `s + k` (`Nat.find_min`), which is the hypothesis of the beyond input. -/
-- LABEL: NEW (N03D op114_n03d_socket_all / op114_n03d_exit_closes × N2 op114_n2_bad_trace_iff_parent_no_survive_from_k)
theorem op114_n05b_residual_of_inputs (hgate : op114_n03d_gate_socket)
    (hnon : op114_n05b_input_nonuniform) (hbeyond : op114_n05b_input_beyond) :
    GSTResidualOmegaTermination := by
  intro s k m hs hk hm hm3 hnot hchild
  by_cases hu : 4 * c s < 3 ^ k
  · have hex : ∃ t : Nat, ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) t :=
      op114_n03d_socket_all hgate (m * 4 ^ (3 ^ s))
        (Nat.succ_le_of_lt (Nat.mul_pos (show 0 < m by omega) (Nat.pow_pos (show 0 < 4 by decide))))
    letI := Classical.decPred (fun t : Nat => ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) t)
    rcases Nat.lt_or_ge (s + k) (Nat.find hex) with hlt | hle
    · obtain ⟨i, hi, hS⟩ := hbeyond s k m hs hk hm hm3 hnot hu (by
          apply Classical.byContradiction
          intro hnf
          exact Nat.find_min hex (s + k) hlt hnf) hchild
      intro hbad
      exact (op114_n2_bad_trace_iff_parent_no_survive_from_k s k m hs hk).1 hbad i hi hS
    · exact (op114_n03d_exit_closes s k m (Nat.find hex) hs hu hle (Nat.find_spec hex)).1
  · obtain ⟨i, hi, hS⟩ := hnon s k m hs hk hm hm3 hnot (Nat.le_of_not_lt hu) hchild
    intro hbad
    exact (op114_n2_bad_trace_iff_parent_no_survive_from_k s k m hs hk).1 hbad i hi hS

/-- THE TWO INPUTS IN THE BAD-TRACE FORM give the two inputs: the conclusion `¬ GSTOmegaInfiniteBadTrace s k m`,
exactly as `GSTResidualOmegaTermination` needs it, is the gate form through `op114_n05b_gate_of_not_bad`. -/
-- LABEL: NEW (op114_n05b_gate_of_not_bad)
theorem op114_n05b_inputs_of_not_bad_trace
    (hnon : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
      3 ^ k ≤ 4 * c s → GSTNavigationWitness (gstNavigationConstant (s + k) m) →
      ¬ GSTOmegaInfiniteBadTrace s k m)
    (hbeyond : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
      4 * c s < 3 ^ k → op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) (s + k) →
      GSTNavigationWitness (gstNavigationConstant (s + k) m) → ¬ GSTOmegaInfiniteBadTrace s k m) :
    op114_n05b_input_nonuniform ∧ op114_n05b_input_beyond := by
  refine ⟨?_, ?_⟩
  · intro s k m hs hk hm hm3 hnot hnu hchild
    exact op114_n05b_gate_of_not_bad s k m hs hk (hnon s k m hs hk hm hm3 hnot hnu hchild)
  · intro s k m hs hk hm hm3 hnot hu hfree hchild
    exact op114_n05b_gate_of_not_bad s k m hs hk (hbeyond s k m hs hk hm hm3 hnot hu hfree hchild)

/-- **THE BEYOND-FIRST-BLOCK INPUT IN THE VOCABULARY OF THE BLOCK LAW** (UNPROVED INPUT; an alternative form of
`op114_n05b_input_beyond`): the orbit has an exit cell BEYOND the first block of the child — an index `j ≥ s + k + 1`
at which the chart number of some order `n` of N03C carries a gate cell (digit two, seeded carry zero or three). -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n05b_input_beyond_exit_cells : Prop :=
  ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    4 * c s < 3 ^ k → op114_n03d_odometer_free (m * 4 ^ (3 ^ s)) (s + k) →
    ∃ n j : Nat, s + k + 1 ≤ j ∧ j < n * (s + k + 1) ∧
      (gstDigit (op114_n03c_chartNumber s k m n) j = 2 ∧
        (gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 0 ∨
          gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 3))

/-- An exit cell of a chart number beyond the first block closes the orbit (N03C `op114_n03c_exit_of_cell`): the
block-law form of the beyond input implies the beyond input. -/
-- LABEL: NEW (N03C op114_n03c_exit_of_cell + op114_n05b_gate_of_not_bad)
theorem op114_n05b_beyond_of_exit_cells (h : op114_n05b_input_beyond_exit_cells) :
    op114_n05b_input_beyond := by
  intro s k m hs hk hm hm3 hnot hu hfree hchild
  obtain ⟨n, j, hj1, hj2, hcell⟩ := h s k m hs hk hm hm3 hnot hu hfree
  exact op114_n05b_gate_of_not_bad s k m hs hk (op114_n03c_exit_of_cell s k m n j hs hj2 hcell).1

/-! ## 3. The chain -/

/-- THE GATE SOCKET OF THE TREE IS THE GATE SOCKET OF THE ODOMETER.  N03A's socket (every unit has a scale at which
its class `u % 3^(s+1)` is not gate-free) gives N03D's socket (every unit has a leaving scale), through the
residue law `op114_n03a_gateFree_mod` of N03A. -/
-- LABEL: NEW (N03A op114_n03a_gateFree_mod)
theorem op114_n05b_aux_gate_socket_imp (hsock : op114_n03a_gate_socket) : op114_n03d_gate_socket := by
  intro m hm hm3
  obtain ⟨s, hs, hnot⟩ := hsock m hm hm3
  refine ⟨s, ?_⟩
  intro hfree
  apply hnot
  rw [op114_n03a_gateFree_mod m s]
  intro p hp
  unfold op114_n03d_odometer_free op114_n03d_gf at hfree
  exact hfree p (by omega)

/-- **THE CHAIN.**  THE TARGET FOLLOWS FROM: the two sockets of the survivor sets of `ℤ_[3]` (no natural but 0:
N04A `op114_n04a_gate_socket_z`, `op114_n04a_digit_socket_z`), the remaining charts (both trees, restricted), the
non-uniform charts, and the indices beyond the first block.  The residual side pays the target through R4
`op114_r4_sz1`; the chart side alone pays it in `op114_n05b_target_of_all_inputs_chart_route`. -/
-- LABEL: NEW (N04A op114_n04a_gate_socket_z_iff × op114_n05b_aux_gate_socket_imp × op114_n05b_residual_of_inputs
-- × R4 op114_r4_sz1)
theorem op114_n05b_target_of_all_inputs
    (hgate : op114_n04a_gate_socket_z) (hdigit : op114_n04a_digit_socket_z) (hB : op114_n01c_socket_B)
    (hremA : op114_n05b_remaining_charts_restricted)
    (hremB : op114_n05b_remaining_charts_B_restricted)
    (hnon : op114_n05b_input_nonuniform) (hbeyond : op114_n05b_input_beyond) :
    sz1Target :=
  op114_r4_sz1 (op114_n05b_residual_of_inputs
    (op114_n05b_aux_gate_socket_imp ((op114_n04a_gate_socket_z_iff).1 hgate)) hnon hbeyond)

/-- The chart route of the chain: the digit socket of `ℤ_[3]` (N04A `op114_n04a_digit_socket_z_iff`), the B socket
and the restricted remaining charts pay the target without the residual side. -/
-- LABEL: NEW (N04A op114_n04a_digit_socket_z_iff × op114_n05b_target_of_remaining)
theorem op114_n05b_target_of_all_inputs_chart_route
    (hgate : op114_n04a_gate_socket_z) (hdigit : op114_n04a_digit_socket_z) (hB : op114_n01c_socket_B)
    (hremA : op114_n05b_remaining_charts_restricted)
    (hremB : op114_n05b_remaining_charts_B_restricted)
    (hnon : op114_n05b_input_nonuniform) (hbeyond : op114_n05b_input_beyond) :
    sz1Target :=
  op114_n05b_target_of_remaining ((op114_n04a_digit_socket_z_iff).1 hdigit) hB hremA hremB

#print axioms op114_n05b_aux_chart_iff
#print axioms op114_n05b_aux_chart_B_iff
#print axioms op114_n05b_target_of_sockets
#print axioms op114_n05b_table_A_two
#print axioms op114_n05b_table_A_three
#print axioms op114_n05b_table_B_two
#print axioms op114_n05b_table_B_three
#print axioms op114_n05b_aux_Z_pow
#print axioms op114_n05b_small_four
#print axioms op114_n05b_small_twelve
#print axioms op114_n05b_small_thirteen
#print axioms op114_n05b_small_twentyfive
#print axioms op114_n05b_small_one_three_B
#print axioms op114_n05b_small_four_B
#print axioms op114_n05b_small_twelve_B
#print axioms op114_n05b_small_ten_B
#print axioms op114_n05b_small_thirteen_B
#print axioms op114_n05b_small_nineteen_B
#print axioms op114_n05b_small_fiftyseven_B
#print axioms op114_n05b_small_twentytwo_B
#print axioms op114_n05b_small_sixtysix_B
#print axioms op114_n05b_target_of_remaining
#print axioms op114_n05b_gate_of_not_bad
#print axioms op114_n05b_residual_of_inputs
#print axioms op114_n05b_inputs_of_not_bad_trace
#print axioms op114_n05b_beyond_of_exit_cells
#print axioms op114_n05b_aux_gate_socket_imp
#print axioms op114_n05b_target_of_all_inputs
#print axioms op114_n05b_target_of_all_inputs_chart_route
