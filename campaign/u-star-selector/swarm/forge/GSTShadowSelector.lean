import GSTShadowGap
import GSTShadowGapReceipt
import GSTShadowSeparationAttack
import GSTShadowPerfectTree
import GSTGraphV2OmegaWaveLaw
import GSTTowerFire
import GSTShadowExhibited

/-!
# THE MAIN SELECTOR — the four-case dispatch over `m ≥ 5` (V01, Wave V reforge)

The failed seat F02, reforged.  F02 died at F16's Gate-1 probe: I29-T5's
`anchor_exists_unique` AS WRITTEN IS FALSE at the seam `m ≡ 4 [MOD 9]` with
`v₃ (m − 4) ∈ {1..4}` (21,398 counterexamples in `[5, 2·10⁵)`, first
`{13, 22, 31, 40, 49, 58, …}`) — the anchor-maximizer `c = 4` has
`k* = v₃ (m − 4) < deg 4 = 5`, NOT covered, and no maximizer representation
satisfies the stated conjunction: landing-fatal as-is.  This module re-forges
the selector WITH the mandatory seam repair (F16 §5.1: the
covered-representation fallback — `c = 4` requires `k ≥ 5`, else fall back to
`c = 1` / `c = 0`, both covered; coverage itself was never breached: 0
uncovered `m`, and the T8 stream identity holds on EVERY covered
representation, 18/18).  The A10 selector identities (`selector_transition`,
`zero_run_freeze`, `sheet_march_j`) and the I23 engine are re-scoped to their
consumers (GSTAnchorDescent C3/C4, which import `anchorOf` from here) — this
file is THE DISPATCH.

**THE SELECTOR'S ONE JOB — route every `m ≥ 5` into EXACTLY ONE case**, three
dead by cited lanes and one honestly open:

* **(a) CLASS-KERNEL DEAD** — `survivor7 (m % 2187) = false`: one of the
  **2059 killed classes**, dead by the class kernel at its class's exact fire
  row `p ∈ 1..7` (CITED: GSTClassKernelDispatch — the histogram law
  `2^(p−1)·3^(7−p)` = `729/486/324/216/144/96/64`; the death itself is
  already BANKED: `shadow_survivor_seven`, GSTShadowExhibited:276).
* **(b) SIX-EXCLUSION DEAD** — the thin four `{+1, +7, −5, +5}` (A06's
  non-riders + head-7): firing rows `σ+1` / `head7Row`, 201/201 σ = 0..200,
  dual independent engines, zero mismatches (CITED: GSTSixExclusions
  B2/B3/B4, A06-corrected window `(m²−4)/8`).
* **(c) PARITY-STAIRCASE DEAD** — the TWO PINNED classes `ρ_∞(−7)`,
  `ρ_∞(−1)` = `{58, 43} mod 243` (the banked Bézout pins): the staircase
  `f(s) = 3s+2+(s%2)`, exact s = 3..17, 265,716 unit cores swept
  (CITED: GSTParityStaircase; lane-convergent with the m = −7/−1 rider rows
  of GSTSixExclusions — the selector routes the pinned pair through the
  staircase arm).
* **(d) THE u\*-STRATUM** — the residual, with its covered anchor data
  (GSTUSTARSpine's anchor decomposition, seam-repaired): THE SOCKET'S
  TERRITORY, dead exactly conditional on `ustar_socket` (Section 4).

**THE ASSEMBLY (Section 5):** `no_shadow_of_dispatch` (socket ⟹
`∀ m ≥ 5, ¬ EternallyShadowed m`) → `THE_REMAINING_CONTENT.mpr`
(GSTShadowGapReceipt:122) → **the comparator** `∀ n ≥ 9, noTernaryTwo (2^n)
= false`.

**THE SOCKET (Section 4): `ustar_socket` — THE REMAINING BREAKTHROUGH**,
explicitly labeled, LOAD-BEARING ON BOTH STAMP ROADS (main line
`B6′ → B7 → C11b → D1 → D2`; SLOT-1 `B1 → {B2, B3, B4} → B5 → D2`;
two-socket independence RETRACTED, A01 Q4) — disclosed at every surface,
never smuggled.  The (b) citation is the ROW LANE (B2–B4 + `slot1_assembly`),
not the RGC-conditional crown entry (`full_erdos_of_six_exclusions` carries
`ResidualGhostCompression`, F16 Finding A — off this road; the socket count
here is ONE, honestly).

**THE CITATION DISCIPLINE:** GSTClassKernelDispatch, GSTSixExclusions and
GSTParityStaircase sit ABOVE this module in the landing DAG (GSTSixExclusions
and GSTAnchorDescent IMPORT the selector — LANDING-PLAN §2), so their
statements enter as explicit hypothesis-shaped defs (`ClassKernelLane`,
`SixExclusionLane`, `ParityStaircaseLane`), the repo's
theorem-as-hypothesis idiom; the anchor decomposition is selector-owned
machinery (LANDING-PLAN §2: "anchorOf + anchor_exists_unique (I29 T5)"),
restated here seam-repaired and shared downward.  Robust imports per
LANDING-PLAN §5.5: `GSTShadowPerfectTree` transitively pulls the
ErdosTernary2 monolith (the `v3` / `noTernaryTwo` vocabulary),
GSTUnconditionalCoverage, GSTShadowSeparationAttack, GSTGraphV2OmegaWaveLaw
and GSTShadowGapReceipt; `GSTShadowExhibited` adds the crown lineage
(`shadow_survivor_seven`); `GSTTowerFire` supplies `c` (the Λ tower
coefficient).

STATEMENTS ONLY (Operation 128, Wave V output contract): every proof body
is a `sorry` placeholder under a TODO receipt note; no statement contains
`sorry`.  Proofs are minor calculations on the banked pieces named in each
docstring; the one object that is NOT minor is named in Section 4
(`ustar_socket`) and never smuggled.  HFTAIL: absent — nothing here assumes
or renames `omegaShadowTailF`.  Budget: `maxHeartbeats 200000000` (A31 §5
skeleton, LANDING-PLAN §5.2).
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

namespace GSTShadowSelector

open GSTFourPowerDirectResidue (digit3)
open GSTShadowGapReceipt (EternallyShadowed THE_REMAINING_CONTENT)
open GSTShadowPerfectTree (survivor7)
open GSTShadowExhibited (shadow_survivor_seven)

/-! ## Section 1 — the covered anchor: I29 T5 with F16's seam repair -/

/-- **THE PAID SCALE of the anchor `c`** (I14/I29 conventions; the u*-lane
twin is `GSTUSTARSpine.deg`): the least scale `d` with `4^c < 3^(d+1)` —
`deg 0 = 0` (`1 < 3`), `deg 1 = 1` (`4 < 9`), `deg 4 = 5` (`3^5 = 243 <
256 = 4^4 < 729 = 3^6`).  The catch-all arm is never read: `deg` is only
evaluated on `c ∈ {0, 1, 4}`. -/
def deg : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 5

/-- The three scale receipts (decide-class). -/
theorem deg_receipts : deg 0 = 0 ∧ deg 1 = 1 ∧ deg 4 = 5 := by
  sorry -- TODO(Wave-V): three `rfl`s.

/-- **THE COVERED ANCHOR RELATION** (I29 T5, seam-repaired): `m = c + 3^k·j`
with the anchor `c ∈ {0, 1, 4}`, `k = v₃ (m − c) ≥ deg c` (the paid scale:
`4^c < 3^(k+1)`, so the head rows `≤ k` are the free zero-padded `4^c`),
and `3 ∤ j`.  COVERED is the operative word — F16's Gate-1 repair: the
anchor MAXIMIZER need not be covered (the seam, `seam_fallback` below), and
the stream identity holds for EVERY covered representation. -/
def CoveredAnchor (m c k j : Nat) : Prop :=
  m = c + 3^k * j ∧ c ∈ ({0, 1, 4} : Set Nat) ∧
    k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0

/-- **THE c=0 STRATUM IS UNIVERSAL** (F16's sweep: **0 uncovered `m`** in
`[5, 2·10⁵)`): every `m ≥ 5` is `m = 3^(v₃ m)·(m / 3^(v₃ m))` with the
3-free quotient — `c = 0`, `k = v₃ m ≥ deg 0 = 0`.  This is the coverage
guarantee behind the socket's safety: the socket's `(c, k, j)` quantifier
always has input. -/
theorem anchor_c0_universal (m : Nat) (hm : 5 ≤ m) :
    CoveredAnchor m 0 (v3 m) (m / 3 ^ v3 m) := by
  sorry -- TODO(Wave-V): `Nat.div_add_mod` at `3^(v₃ m)` (the residue is 0 by
        -- the definition of `v3`); `j % 3 ≠ 0` is the 3-free-quotient law;
        -- `v3 (m - 0) = v3 m` is `Nat.sub_zero`.

/-- **THE COVERED ANCHOR DECOMPOSITION EXISTS (I29 T5, seam-repaired).**
Every `m ≥ 5` owns a covered representation.  The original
`anchor_exists_unique` (the anchor-maximizer among `{0,1,4}` clears its
`deg`) is DEAD — FALSE at the seam (see `seam_fallback`); covered EXISTENCE
is the repaired routing statement, and it is all the socket needs. -/
theorem anchor_covered_exists (m : Nat) (hm : 5 ≤ m) :
    ∃ c k j : Nat, CoveredAnchor m c k j := by
  sorry -- TODO(Wave-V): route `anchorOf`: `c = 4` only when `v₃ (m − 4) ≥ 5`
        -- (covered), else `c = 1` when `m ≡ 1 [MOD 3]` (`k ≥ 1 = deg 1`,
        -- covered), else `c = 0` (`anchor_c0_universal`).  F16: 0 uncovered
        -- `m` in `[5, 2·10⁵)`.

/-- **THE COMPUTABLE COVERED ANCHOR** (the routing read; the u*-lane twin is
`GSTUSTARSpine.anchorOf`, identical): longest COVERED paid-prefix match —
`c = 4` only when `v₃ (m − 4) ≥ deg 4 = 5` (THE SEAM REPAIR: the maximizer's
`k* < 5` is NOT covered), else `c = 1` when `v₃ (m − 1) ≥ deg 1 = 1`, else
`c = 0` (always covered). -/
def anchorOf (m : Nat) : Nat :=
  if deg 4 ≤ v3 (m - 4) then 4
  else if deg 1 ≤ v3 (m - 1) then 1
  else 0

/-- **THE SELECTOR SPEC:** `anchorOf` lands in the anchor set and its own
representation is covered (the fallback arms never break the paid-scale
floor). -/
theorem anchorOf_spec (m : Nat) (hm : 5 ≤ m) :
    anchorOf m ∈ ({0, 1, 4} : Set Nat) ∧
      CoveredAnchor m (anchorOf m) (v3 (m - anchorOf m))
        ((m - anchorOf m) / 3 ^ v3 (m - anchorOf m)) := by
  sorry -- TODO(Wave-V): unfold the if-chain; the three blocks of
        -- `anchor_c0_universal` + the division facts (`Nat.div_add_mod`).

/-- **THE SEAM, REPAIRED (F16's Gate-1 finding — the F02 failure, on
record).**  I29-T5's `anchor_exists_unique` AS WRITTEN IS FALSE at
`m ≡ 4 [MOD 9]` with `v₃ (m − 4) < deg 4` (the sweep's zone `v₃ ∈ {1..4}`;
21,398 counterexamples in `[5, 2·10⁵)`, first `{13, 22, 31, 40, 49, 58, …}`):
the anchor-maximizer `c = 4` has `k* < 5` — NOT covered — and no maximizer
representation satisfies the stated conjunction.  THE REPAIR (mandatory,
before landing — this file): `anchorOf` returns a COVERED representation —
at the seam, fall back: every `m ≡ 4 [MOD 9]` is `≡ 1 [MOD 3]`, so `c = 1`
covers (`k = v₃ (m − 1) ≥ 1 = deg 1`); `c = 0` covers unconditionally.  The
T8 stream identity holds on EVERY covered representation (F16: **18/18**
mod `3^40`, incl. the seam `m = 13..58`, `m = 247` via `c = 4`/`k = 5`,
`m = 21`, `m = 822643·3^4`) — coverage was never breached; only the
skeleton's routing statement was wrong.  DEAD LEDGER: the maximizer form
is not revived. -/
theorem seam_fallback (m : Nat) (hm : 5 ≤ m)
    (h4 : m % 9 = 4) (hvk : v3 (m - 4) < deg 4) :
    anchorOf m = 1 ∧
      CoveredAnchor m 1 (v3 (m - 1)) ((m - 1) / 3 ^ v3 (m - 1)) := by
  sorry -- TODO(Wave-V): `hvk` closes the c=4 arm; `h4` gives `m ≡ 1 [MOD 3]`,
        -- so `v₃ (m − 1) ≥ 1 = deg 1` opens the c=1 arm; the division facts
        -- are `Nat.div_add_mod` + the definition of `v3`.

/-! ## Section 2 — the four cases -/

/-- **THE THIN LOCK** (GSTSixExclusions' `ThinSolution`, restated — that
module sits ABOVE the selector in the landing DAG, so the selector carries
its own copy): `u` solves the ghost-lock congruences `2u·Λ = m'` — `Λ =
log₃(4)/3 = lim c_s` the stabilized LTE tower coefficient (`GSTTowerFire.c`;
= the spine's `u*`, ≡ 664 [MOD 2187], digits `121022010212…`).  The six
riders `m' ∈ {±1, ±5, ±7}`; the depth-1000 pins recompute six/six (A06 §4:
`π_a = ρ_1000 (2a − 9)`).  No `u : ℕ` satisfies this unless
`log 4 / log 3 ∈ ℚ` — hypothesis-driven contrapositive engines, not vacuous. -/
def ThinSolution (m' : ℤ) (u : Nat) : Prop :=
  ∀ i : Nat, 1 ≤ i → (3:ℤ)^i ∣ 2 * (u:ℤ) * (GSTTowerFire.c (i-1)) - m'

/-- **CASE (a) — CLASS-KERNEL DEAD**: the level-seven class `m % 2187` is off
the banked 128-class table (`survivor7`, GSTShadowPerfectTree:349) — one of
the **2059 killed classes**, dead by the CLASS KERNEL at its class's exact
fire row `p ∈ 1..7` (CITED: `ClassKernelLane` ← GSTClassKernelDispatch: the
histogram law `2^(p−1)·3^(7−p)` = `729/486/324/216/144/96/64`, the sweep
2187-for-2187, 0 mismatches vs `survivorTable7`).  The death itself is
already BANKED unconditionally (`kernel_case_dead`); the citation adds the
exact row. -/
def ClassKernelCase (m : Nat) : Prop := survivor7 (m % 2187) = false

/-- **CASE (b) — SIX-EXCLUSION DEAD**: on-table (¬ case (a)), and some
covered representation `m = c + 3^k·j` has a THIN core `u = j·4^c` — one of
the four NON-PINNED rider solutions `ThinSolution m' u` with
`m' ∈ {+1, +7, −5, +5}` (the stream `u·Λ = j·V_c`, the generator of m's
spine-window read).  Dead by the A06-corrected firing rows (CITED:
`SixExclusionLane` ← GSTSixExclusions B2/B3/B4: `σ+1` for `+1/+7/−5`,
`head7Row` = 7 (σ = 0) else σ+2 for `+5`; 201/201 σ = 0..200, dual
engines, zero mismatches; the transport into `4^m`'s rows is the spine
window — rows `k+1..2k+1` of `4^m` are the carry-free digits of `u·Λ`).
A06-corrected window `(m²−4)/8`, σ-independent (σ ≤ 60, 0 failures). -/
def SixExclusionCase (m : Nat) : Prop :=
  ¬ ClassKernelCase m ∧
    ∃ c k j : Nat, CoveredAnchor m c k j ∧
      ∃ m' : ℤ, m' ∈ ({1, 7, -5, 5} : Set ℤ) ∧ ThinSolution m' (j * 4^c)

/-- **CASE (c) — PARITY-STAIRCASE DEAD**: on-table, not thin-nonpinned, and
some covered representation has core `u = j·4^c` equal to one of the TWO
ALL-LEVEL PINS `ρ_∞(−7)`, `ρ_∞(−1)` (`ThinSolution (−7) u ∨ ThinSolution
(−1) u`) — the two pinned classes `{58, 43} mod 243` (2Λ ≡ 113 [MOD 243];
the banked Bézout pins `pin_of_113`/`pin_of_113'`,
GSTClimbInfiniteFamily:882/894).  Dead at the parity staircase
`f(s) = 3s+2+(s%2)` (CITED: `ParityStaircaseLane` ← GSTParityStaircase
`pinned_classes_die`/`pinned_classes_die'`, exact s = 3..17, 265,716 unit
cores swept, 0 mismatches).  LANE CONVERGENCE (A07/I26, disclosed): the two
pins ARE the Mahler-six riders m = −7, −1 — the same kills as
GSTSixExclusions' `fires_mm7_head1`/`fires_mm1_head4`; the selector routes
the pinned pair through the staircase arm and cites both roads. -/
def ParityStaircaseCase (m : Nat) : Prop :=
  ¬ ClassKernelCase m ∧ ¬ SixExclusionCase m ∧
    ∃ c k j : Nat, CoveredAnchor m c k j ∧
      (ThinSolution (-7) (j * 4^c) ∨ ThinSolution (-1) (j * 4^c))

/-- **CASE (d) — THE u\*-STRATUM** (the residual, THE SOCKET'S TERRITORY):
on-table, no thin covered core, no pinned covered core.  Every such `m`
still owns its covered anchor data (Section 1 — GSTUSTARSpine's anchor
decomposition with F16's seam repair: anchor `c = 4` requires `k ≥ 5`, else
the covered fallback `c = 1`/`c = 0`) and dies EXACTLY conditional on the
socket (Section 4): the stratum's internal dispatch (B7: thin → the (b)
arm; anchor cores `{4, 7} mod 9` → C1/C5 base-table; deep → C11b
catch-all) is the socket module's job — the selector hands it the covered
data.  The war's entire open content lives here. -/
def UstarStratumCase (m : Nat) : Prop :=
  ¬ ClassKernelCase m ∧ ¬ SixExclusionCase m ∧ ¬ ParityStaircaseCase m

/-- **THE CASE PARTITION — EXACTLY ONE.**  Exhaustive over `m ≥ 5` (classical
trichotomy on the covered core's thinness: thin-nonpinned → (b), pinned →
(c), neither → (d), the residual definition) and pairwise disjoint BY THE
LAYERING (each case is stated as the residual of the ones above it).  This
is the bare partition — no lane hypotheses; the kills ride
`selector_dispatch`. -/
theorem selector_exactly_one (m : Nat) (hm : 5 ≤ m) :
    (ClassKernelCase m ∨ SixExclusionCase m ∨
        ParityStaircaseCase m ∨ UstarStratumCase m) ∧
      ¬ (ClassKernelCase m ∧ SixExclusionCase m) ∧
      ¬ (ClassKernelCase m ∧ ParityStaircaseCase m) ∧
      ¬ (ClassKernelCase m ∧ UstarStratumCase m) ∧
      ¬ (SixExclusionCase m ∧ ParityStaircaseCase m) ∧
      ¬ (SixExclusionCase m ∧ UstarStratumCase m) ∧
      ¬ (ParityStaircaseCase m ∧ UstarStratumCase m) := by
  sorry -- TODO(Wave-V): `by_cases` on `ClassKernelCase m` (else `by_cases`
        -- on the thin-four data, then on the pinned data); every disjoint
        -- pair contradicts through the residual conjuncts.

/-- **CASE (a) IS SEALED UNCONDITIONALLY** (banked): off the 128-table ⟹
dead — the contrapositive of the banked level-seven constraint
`shadow_survivor_seven` (GSTShadowExhibited:276): every eternal shadow from
five on sits ON the table.  The `ClassKernelLane` citation of
`selector_dispatch` adds the exact fire row; the death itself needs NO
hypothesis. -/
theorem kernel_case_dead (m : Nat) (hm : 5 ≤ m) (hcase : ClassKernelCase m) :
    ¬ EternallyShadowed m := by
  sorry -- TODO(Wave-V): `intro hE; rw [shadow_survivor_seven m hm hE] at
        -- hcase; exact Bool.noConfusion hcase` — the banked constraint says
        -- `survivor7 (m % 2187) = true`, `hcase` says `= false`.

/-! ## Section 3 — THE DISPATCH — `selector_dispatch` -/

/-- **THE CLASS-KERNEL LANE** (citation of GSTClassKernelDispatch,
selector-facing): every `m ≥ 5` off the 128-table dies at its own class's
exact fire row `1..7` — the home statement
`kernel_dead_classes_kill_members` (the 2059-class sweep, histogram
`2^(p−1)·3^(7−p)` = `729/486/324/216/144/96/64`, transported to every
member by `pow4_mod_window_class 7` + `digit3_mod_window`, sealed by
`separated_of_dirty_digit`).  Receipts: swarm/a23_kj_class.py — 0
mismatches; the computed kernel-clean set reproduces `survivorTable7` entry
for entry.  Redundant with the banked `kernel_case_dead` for the DEATH;
carried for the exact row. -/
def ClassKernelLane : Prop :=
  ∀ m : Nat, 5 ≤ m → ClassKernelCase m →
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧
      (∀ q : Nat, q < p → digit3 (4^m) q ≠ 2) ∧
      digit3 (4^m) p = 2 ∧ ¬ EternallyShadowed m

/-- **THE SIX-EXCLUSION LANE** (citation of GSTSixExclusions,
selector-facing): the four NON-PINNED riders die — if `m`'s covered data has
a thin core `u = j·4^c` (`ThinSolution m' u`, `m' ∈ {+1, +7, −5, +5}`),
`m` is not an eternal shadow.  Home statements: `fires_m1_head5`/
`fires_m7_head8`/`fires_mm5_head2` (row σ+1) and `fires_m5_head7`
(`head7Row`), with first-2 minimality §4 and the SLOT-1 assembly B5; the
transport into `4^m`'s rows is the spine window (rows `k+1..2k+1` of `4^m`
are the carry-free digits of `u·Λ` — the in-window rider rows `σ+1`,
`σ+2`).  Receipts: swarm/a06_six.py + a06_window_pins.py — 201/201 σ =
0..200, dual independent engines, zero mismatches. -/
def SixExclusionLane : Prop :=
  ∀ m c k j : Nat, CoveredAnchor m c k j →
    (∃ m' : ℤ, m' ∈ ({1, 7, -5, 5} : Set ℤ) ∧ ThinSolution m' (j * 4^c)) →
    ¬ EternallyShadowed m

/-- **THE PARITY-STAIRCASE LANE** (citation of GSTParityStaircase,
selector-facing): the TWO PINNED classes die — if `m`'s covered data has
core `u = j·4^c` equal to one of the two all-level pins `ρ_∞(−7)`,
`ρ_∞(−1)`, `m` is not an eternal shadow.  Home statements:
`pinned_classes_die`/`pinned_classes_die'` — the parity staircase
`f(s) = 3s+2+(s%2)` (even `s` on the LAST zone-2 row, odd `s` on the FIRST
zone-3 row), exact s = 3..17, receipts 5/6 at s = 1 and 10/8 at s = 2; the
two classes ARE `{58, 43} mod 243` (`collapse_level5_slice`).  Receipts:
swarm/a07_audit{,2,3}.py — 265,716 unit cores, 0 mismatches. -/
def ParityStaircaseLane : Prop :=
  ∀ m c k j : Nat, CoveredAnchor m c k j →
    (ThinSolution (-7) (j * 4^c) ∨ ThinSolution (-1) (j * 4^c)) →
    ¬ EternallyShadowed m

/-- **THE DISPATCH — every `m ≥ 5` falls in EXACTLY ONE case.**  The
four-case routing of the whole war (A23/A06/A07/F16-Gate-1's layered
dispatch):

* **(a) CLASS-KERNEL DEAD** — off the 128-table, one of the **2059 killed
  classes**, dead at the class's exact fire row `p ∈ 1..7` (CITED:
  `Hker` ← GSTClassKernelDispatch; the death is banked — `kernel_case_dead`);
* **(b) SIX-EXCLUSION DEAD** — thin core in the four non-pinned rider
  classes `{+1, +7, −5, +5}` (CITED: `Hsix` ← GSTSixExclusions);
* **(c) PARITY-STAIRCASE DEAD** — core in the TWO PINNED classes
  `ρ_∞(−7)`, `ρ_∞(−1)` = `{58, 43} mod 243` (CITED: `Hstair` ←
  GSTParityStaircase);
* **(d) THE u\*-STRATUM** — the residual with its covered anchor data
  (Section 1, seam-repaired): THE SOCKET'S TERRITORY — dead exactly
  conditional on `ustar_socket` (Section 4), by `no_shadow_of_dispatch`.

Cases (a)–(c) carry their kills; case (d) carries the routing only — the
one honestly-open arm.  `selector_exactly_one` is the bare partition (no
hypotheses); this theorem is the kill map. -/
theorem selector_dispatch
    (Hker : ClassKernelLane) (Hsix : SixExclusionLane)
    (Hstair : ParityStaircaseLane) :
    ∀ m : Nat, 5 ≤ m →
      (ClassKernelCase m ∧
        ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧
          (∀ q : Nat, q < p → digit3 (4^m) q ≠ 2) ∧
          digit3 (4^m) p = 2 ∧ ¬ EternallyShadowed m)
      ∨ (SixExclusionCase m ∧ ¬ EternallyShadowed m)
      ∨ (ParityStaircaseCase m ∧ ¬ EternallyShadowed m)
      ∨ UstarStratumCase m := by
  sorry -- TODO(Wave-V): `rcases selector_exactly_one m hm` — (a):
        -- `Hker m hm` + `kernel_case_dead`; (b): unpack the case data and
        -- apply `Hsix`; (c): unpack and apply `Hstair`; (d): the residual.

/-! ## Section 4 — THE SOCKET — `ustar_socket` (THE REMAINING BREAKTHROUGH) -/

/-- **THE u\*-STREAM CLEAN PREDICATE** (I29 T9's stream read, selector
form): the stratum data `(c, k, j)` is clean when every row of `4^m`
(`m = c + 3^k·j`) is a Cantor digit (`≤ 1`).  BY the spine's all-order
identity (I29 T8 `power_is_exp_ustar`: `4^m = 4^c·exp₃ (3^(k+1)·j·u*)`
EXACTLY — **2996/2996 at N = 26 AND N = 34**, 325/325 deep `k ≤ 12`) the
rows of `4^m` ARE the rows of the corrected u*-stream
`4^c·exp₃ (3^(k+1)·j·u*)`: `UstarClean` is that stream's `cantorClean` in
selector vocabulary (the GSTUSTARSocket `InStrata`/`udigit` lane).  The
banked digit dichotomy (`eternally_shadowed_iff_no_digit_two`,
GSTShadowGapReceipt:108; `digit3 < 3`, so `≤ 1 ↔ ≠ 2`) makes
`UstarClean c k j ↔ EternallyShadowed (c + 3^k·j)` with NO spine import. -/
def UstarClean (c k j : Nat) : Prop :=
  ∀ p : Nat, digit3 (4^(c + 3^k * j)) p ≤ 1

/-- **THE u\*-SOCKET — THE REMAINING BREAKTHROUGH** (A24's C11b,
THE-BREAKTHROUGH §6; the campaign's ONE open theorem): NO valid stratum
datum has a clean u*-stream —

  `∀ c ∈ {0,1,4}, k ≥ deg c, 3 ∤ j, 5 ≤ c + 3^k·j :
    ¬ cantorClean (4^c·exp₃ (3^(k+1)·j·u*))`

— with the stream read through `4^m`'s own rows (`UstarClean`, the T8
identity above).  **LOAD-BEARING ON BOTH STAMP ROADS** (main line
`B6′ → B7 → C11b → D1 → D2`; SLOT-1 `B1 → {B2,B3,B4} → B5 → D2`;
two-socket independence RETRACTED, A01 Q4): `no_shadow_of_dispatch` and
`comparator_of_dispatch` below are gated on it, and GSTUSTARSocket's
`no_clean_u_star_multiple` / `erdos_ternary_stamp` carry the same gate —
one socket, two entrances, disclosed at every surface.

HONEST LIMITS (A19, machine-checked; never smuggled): `u* ∉ ℚ` is banked
(MahlerSharp); the champion table runs to `w = 61` (`m_61 = 68728276381`;
`M_∞ ∩ ℤ ∩ [0, 10^11] = {0}`); the decimation law is 9999/9999; `γ` has
UNBOUNDED memory (w = 6..18) — the socket is NOT finitely tableable, its
shape is MahlerSharp's (integer linear forms in `log 4`), not a table's.
F16 Finding B, disclosed: through the T8 identity this socket is the war
in new coordinates (equivalent-strength) — everything finite ends at its
door, by design and by declaration. -/
def ustar_socket : Prop :=
  ∀ c k j : Nat, c ∈ ({0, 1, 4} : Set Nat) → deg c ≤ k → j % 3 ≠ 0 →
    5 ≤ c + 3^k * j → ¬ UstarClean c k j

/-! ## Section 5 — THE ASSEMBLY — `no_shadow_of_dispatch` → the comparator -/

/-- **THE (d)-KILL, ISOLATED** (the socket's exact job): every stratum
member with covered data dies AT THE SOCKET — the arm
`no_shadow_of_dispatch` walks. -/
theorem stratum_dead_of_socket (Hsocket : ustar_socket)
    (m c k j : Nat) (hm : 5 ≤ m) (hcov : CoveredAnchor m c k j) :
    ¬ EternallyShadowed m := by
  sorry -- TODO(Wave-V): `hcov`'s `m = c + 3^k·j` + the banked digit
        -- dichotomy (`GSTShadowGapReceipt.eternally_shadowed_iff_no_digit_two`;
        -- `digit3 < 3`, so `≤ 1 ↔ ≠ 2`) turn `EternallyShadowed m` into
        -- `UstarClean c k j`; `Hsocket`'s validity conjuncts are exactly
        -- `hcov`'s (anchor set, `deg c ≤ k`, `3 ∤ j`) plus `hm`'s `5 ≤ m`.

/-- **THE ASSEMBLY, m-LEVEL** (socket-conditional, honestly gated): the
socket + the two cited lanes seal EVERY `m ≥ 5`.  Case (a) is banked
(`kernel_case_dead`, no hypothesis); cases (b)/(c) are the citations
`Hsix`/`Hstair`; case (d) — the u*-stratum — dies at the socket
(`stratum_dead_of_socket` on the covered anchor from
`anchor_covered_exists`). -/
theorem no_shadow_of_dispatch
    (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : ustar_socket) :
    ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m := by
  sorry -- TODO(Wave-V): `rcases (selector_exactly_one m hm).1` — (a)
        -- `kernel_case_dead`; (b) `Hsix` on the case data; (c) `Hstair`;
        -- (d) `anchor_covered_exists m hm` + `stratum_dead_of_socket`.

/-- **THE ASSEMBLY, COMPARATOR-LEVEL — the stamp (socket-conditional).**
The universal non-shadow of `no_shadow_of_dispatch` through the banked
`THE_REMAINING_CONTENT` (GSTShadowGapReceipt:122) lands the campaign's
terminal observable: every `2^n` from `n = 9` on owns a ternary two.  This
is the selector-side stamp form — the landing's canonical
`erdos_ternary_stamp` (D2) lives in GSTUSTARSocket and carries the SAME
socket gate. -/
theorem comparator_of_dispatch
    (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : ustar_socket) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false := by
  sorry -- TODO(Wave-V): `exact THE_REMAINING_CONTENT.mpr
        -- (no_shadow_of_dispatch Hsix Hstair Hsocket)`.

/-! ## Section 6 — receipts (the landing surface)

STATEMENTS ONLY (Wave V, Operation 128): every proof is a `sorry`, so the
per-theorem `#print axioms` receipts land WITH the proofs (campaign law: 0
sorries at push, sorry count only decreases, every math-changing push
decodes its CI run).  The planned receipt surface, one line per public
theorem, INSIDE the namespace (LANDING-PLAN §6.1 idiom):

```
-- #print axioms deg_receipts           -- expected [propext]
-- #print axioms anchor_c0_universal    -- [propext, Classical.choice, Quot.sound]
-- #print axioms anchor_covered_exists  -- [propext, Classical.choice, Quot.sound]
-- #print axioms anchorOf_spec          -- [propext, Classical.choice, Quot.sound]
-- #print axioms seam_fallback           -- [propext, Classical.choice, Quot.sound]
-- #print axioms selector_exactly_one   -- [propext, Classical.choice, Quot.sound]
-- #print axioms kernel_case_dead       -- [propext, Classical.choice, Quot.sound]
-- #print axioms selector_dispatch      -- [propext, Classical.choice, Quot.sound] (hypothesis-carried)
-- #print axioms stratum_dead_of_socket -- [propext, Classical.choice, Quot.sound] (socket-carried)
-- #print axioms no_shadow_of_dispatch  -- [propext, Classical.choice, Quot.sound] (hypothesis-carried)
-- #print axioms comparator_of_dispatch -- [propext, Classical.choice, Quot.sound] (THE_REMAINING_CONTENT.mpr)
```

Numerical receipts already banked in swarm/ (each statement above restates
its source):

* **The seam (F16, swarm/forge/f16_final_walk.py)**: 0 uncovered `m` in
  `[5, 2·10⁵)`; 21,398 seam counterexamples (first `{13, 22, 31, 40, 49,
  58, …}` — exactly the predicted zone); the T8 identity on covered
  representations **18/18** mod `3^40` (incl. the seam `m = 13..58`,
  `m = 247` via `c = 4`/`k = 5`, `m = 21`, `m = 822643·3^4`).
* **Case (a)** (A23, swarm/a23_kj_class.py): the 2187-class sweep — 2059
  killed, histogram `729/486/324/216/144/96/64` exact; the kernel-clean set
  reproduces `survivorTable7` entry for entry; the K_J family dies at row
  6, J-independent (J = 7..40 modular, 7..14 exact big-int).
* **Case (b)** (A06, swarm/a06_six.py + a06_window_pins.py): 201/201
  σ = 0..200 six/six, dual independent engines, zero engine mismatches;
  window `(m²−4)/8` σ-independent, σ ≤ 60, 0 failures; depth-1000 pins
  six/six.
* **Case (c)** (A07, swarm/a07_audit{,2,3}.py): 265,716 unit cores swept
  s = 1..10, 0 mismatches; staircase exact s = 3..17 (extended s ≤ 20,
  a29_omega_dispatch.py); the two pins `{58, 43} mod 243` = the banked
  Bézout pins.
* **The anchor/strata** (I14/A25/I29, swarm/i14_compute.py,
  a25_audit.py, i29_verify.py): `u*` ≡ 664 [MOD 2187], digits
  `121022010212…` (two-method match); spine window 6042/6042; drop
  2437/2437; all-order identity 2996/2996 at N = 26 AND N = 34, 325/325
  deep k ≤ 12.
* **The socket's VALIDATION receipts** (A19, swarm/a19_compute.py —
  validation only, NEVER a proof): champions to `w = 61`
  (`m_61 = 68728276381`); `M_∞ ∩ ℤ ∩ [0, 10^11] = {0}`; decimation
  9999/9999; IFS `d ≤ 20`; `γ` unbounded memory w = 6..18.

Socket honesty (LANDING-PLAN §6.3): `no_shadow_of_dispatch` and
`comparator_of_dispatch` are SOCKET-CONDITIONAL and say so at every
surface; `ustar_socket` is disclosed, never smuggled; HFTAIL absent from
every chain (entry via `THE_REMAINING_CONTENT` only; nothing here assumes
or renames `omegaShadowTailF`).
-/

end GSTShadowSelector
