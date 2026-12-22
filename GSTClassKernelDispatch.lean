import ErdosTernary2
import GSTShadowGap
import GSTShadowGapReceipt
import GSTShadowSeparationAttack
import GSTShadowPerfectTree
import GSTClimbInfiniteFamily

/-!
# F03 — THE CLASS-KERNEL DISPATCH (one definition, one table, one histogram)

A23's class kernel, cast as the selector's dispatch.  The level-seven class
`m % 2187` ALONE determines rows `0..7` of `4^m` (`v₃(4^2187 − 1) = 8`, so
`pow4_mod_window_class 7` transports the class representative's window to
every member) — hence the first digit-two row inside that window,
`class_kernel_fire_row`, is a CLASS FUNCTION, and the sweep of all `2187`
classes is a finite eight-row table read in one step:

* **THE TABLE** (`class_kernel_dispatch_table`): `2059` classes die at exact
  rows `p = 1..7` with histogram `2^(p−1)·3^(7−p)` — `729 / 486 / 324 / 216 /
  144 / 96 / 64` (row one kills every class `≡ 2 mod 3`); the `128` remaining
  classes are kernel-clean (`none` = fire row `∞`) and are EXACTLY the banked
  `survivorTable7` (GSTShadowPerfectTree:335) — the perfect binary tree's
  level-seven front, where no class kernel fires at ANY level.
* **THE FAMILY** (`kj_class_kernel_fires`, `refutation_family_dead`): every
  `K_J = 858 + Σ_{j=7..J} 3^j` sits in the single class `858 mod 2187`, whose
  kernel `4^858 ≡ 4^129 ≡ 1495 (mod 2187)` (`four_pow_129_mod`,
  GSTClimbInfiniteFamily:915) forces rows `0..5` clean and row six = 2 — the
  historically hardest family (refutation-table #1, the one that killed every
  fixed window) dies in ONE step, J-independent; approximation depth never
  entered.
* **COMPLETENESS** (`kernel_dead_classes_complete`): every class off the
  128-table dies by row seven — member-level, every `m ≥ 5` off the table is
  unconditionally separated at its own class's exact fire row.
* **THE CALIBRATION LANE** (`survivor_128_member_fire_rows`): the least
  member `≥ 5` of each of the 128 residual classes fires at MEMBER-SPECIFIC
  rows `8..21` (histogram `8:30, 9:33, 10:26, 11:14, 12:12, 13:6, 14:2,
  15:3, 16:1, 21:1`) — the deeper machinery's input, NOT a kill of the
  residual (grave #5: classification ≠ per-exponent exits).

Receipts: swarm/a23_kj_class.py (exact big-int + modular, 0 mismatches
everywhere) — **J = 7..40 modular** (rows `0..12`, mod `3^13`): first fire
= 6 and `4^K_J ≡ 1495 (mod 2187)` for ALL J; **J = 7..14 exact big-int**
`4^K_J` (ground truth): first fire = 6 for ALL J; the computed kernel-clean
set reproduces the banked `survivorTable7` entry for entry.

STATEMENTS ONLY (Operation 128 output contract, Wave F forge).  Proofs =
minor calculations on the banked pieces: `pow4_mod_window_class`
(GSTShadowGap:105), `digit3_mod_window` (GSTShadowGap:80), `four_pow_129_mod`
(GSTClimbInfiniteFamily:915), `separated_of_dirty_digit`
(GSTShadowSeparationAttack:262), `survivor_table7_receipt` /
`survivor7_count_receipt` / `killed7_count_receipt` / `level_seven_reach`
(GSTShadowPerfectTree:353/359/365/421), `shadow_two_children` /
`shadow_perfect_binary_tree` (GSTShadowPerfectTree:115/208),
`EternallyShadowed` (GSTShadowGapReceipt:105).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTClassKernelDispatch

open GSTFourPowerDirectResidue
open GSTShadowGap
open GSTShadowGapReceipt
open GSTShadowSeparationAttack
open GSTShadowPerfectTree

/-! ## Section 1 — the definition: the class-kernel fire row -/

/-- **THE CLASS-KERNEL FIRE ROW** — the first digit-two row of `4^r`, read
inside the class-kernel window rows `0..7` (`v₃(4^2187 − 1) = 8`: the
level-seven class `r % 2187` alone fixes rows `0..7` of `4^r` for every
member — see `class_kernel_fire_row_class_determined`).  `none` =
kernel-clean = the class is residual (fire row `∞`).  Row zero never fires
(`4^r ≡ 1 (mod 3)`), so every `some p` has `1 ≤ p ≤ 7`. -/
def class_kernel_fire_row (r : Nat) : Option Nat :=
  (List.range 8).find? (fun p => digit3 (4^r) p == 2)

/-- The fire row is a CLASS FUNCTION: classes equal mod `2187` have the same
kernel fire row — `pow4_mod_window_class 7` pins rows `0..7` of `4^r` to the
class representative's own rows (`digit3_mod_window`, window `3^8`).  This
is what makes the dispatch a function on classes. -/
theorem class_kernel_fire_row_class_determined (r r' : Nat)
    (hcls : r % 2187 = r' % 2187) :
    class_kernel_fire_row r = class_kernel_fire_row r' := by
  sorry

/-- **THE RESIDUAL IDENTIFICATION** (A23 §5, engine P5): the kernel-clean
classes are EXACTLY the banked 128 — the computed sweep reproduces
`survivorTable7` entry for entry (0 mismatches).  Fire row `none` = the
class is residual = on the table; and no survivor class dies by class kernel
at ANY level (`shadow_perfect_binary_tree`: exactly two surviving lifts per
class per level, forever). -/
theorem class_kernel_fire_row_none_iff_survivor7 (r : Nat) (hr : r < 2187) :
    class_kernel_fire_row r = none ↔ survivor7 r = true := by
  sorry

/-- **ROW ONE IS THE MOD-3 SPLIT** (A23 §5: "row 1: 729, all ≡ 2 mod 3"):
the row-one classes are exactly `r ≡ 2 (mod 3)`, since
`4^r ≡ 4^2 ≡ 7 = 21₃ (mod 9)` there (and row zero never fires).  Count:
`2187 / 3 = 729`. -/
theorem dispatch_row_one_iff (r : Nat) :
    class_kernel_fire_row r = some 1 ↔ r % 3 = 2 := by
  sorry

/-! ## Section 2 — the K_J family: one class, one kernel, row six exact -/

/-- Refutation-table #1's family in closed form:
`K_J = 858 + Σ_{j=7..J} 3^j = 858 + (3^(J+1) − 3^7)/2` (geometric tail,
exact for every `J ≥ 7` — each tail term `3^j` with `j ≥ 7` vanishes mod
`2187 = 3^7`, so the family is ONE level-seven class). -/
def kjRefutation (J : Nat) : Nat := 858 + (3^(J+1) - 3^7) / 2

/-- **EVERY `K_J` FIRES AT ROW SIX, EXACT** (A23 §1–§2): the whole family is
the single level-seven class `858 mod 2187`, whose class kernel
`4^858 ≡ 4^129 ≡ 1495 (mod 2187)` (banked `four_pow_129_mod`, transported by
`pow4_mod_window_class 7`) forces rows `0..5` clean and row six = 2
(`1495 = 2001101₃`).  J-independent — approximation depth never entered;
the task's bound `≤ 8` sharpens to exactly six.
Receipts (swarm/a23_kj_class.py P3, 0 mismatches): **J = 7..40 modular**
(rows `0..12`, mod `3^13`): first fire = 6 and `4^K_J ≡ 1495 (mod 2187)`
for ALL J; **J = 7..14 exact big-int** `4^K_J` (ground truth): first
fire = 6 for ALL J. -/
theorem kj_class_kernel_fires (J : Nat) (hJ : 7 ≤ J) :
    kjRefutation J % 2187 = 858 ∧
      (∀ p : Nat, p < 6 → digit3 (4^(kjRefutation J)) p ≠ 2) ∧
      digit3 (4^(kjRefutation J)) 6 = 2 := by
  sorry

/-- **THE HISTORICAL FALSIFICATION FAMILY IS DEAD** (the assembly): every
`K_J` — the family that survived every fixed guard window (refutation-table
#1, the one that killed every fixed-window strategy) — is unconditionally
NOT a shadow: it owns a ternary two at digit row six
(`separated_of_dirty_digit` at row six).  The death row is J-independent.
Receipts: J = 7..40 modular + J = 7..14 exact big-int (see
`kj_class_kernel_fires`), 0 mismatches. -/
theorem refutation_family_dead (J : Nat) (hJ : 7 ≤ J) :
    ¬ EternallyShadowed (kjRefutation J) := by
  sorry

/-- The family's own seat in the dispatch table: class `858` is one of the
96 row-six classes — rows `0..5` clean, row six = 2 (kernel rows of
`4^858`: `1495 = 2001101₃`, via `four_pow_129_mod` + `pow4_mod_window_class`;
A23 §2, engine P2). -/
theorem class_858_dispatch :
    survivor7 858 = false ∧ class_kernel_fire_row 858 = some 6 ∧
      (∀ q : Nat, q < 6 → digit3 (4^858) q ≠ 2) ∧ digit3 (4^858) 6 = 2 := by
  sorry

/-! ## Section 3 — the dispatch table: the 2059-class sweep -/

/-- **THE DISPATCH TABLE** — the exact 2187-entry sweep: entry `r` (the
level-seven class `r`) is its class-kernel fire row (`some p`, `p = 1..7`)
or `none` (kernel-clean: the class is residual, fire row `∞`).  Engine P5
computed this table and cross-checked the `none` rows against the banked
`survivorTable7` — entry for entry, 0 mismatches. -/
def class_kernel_dispatch_table : List (Option Nat) :=
  (List.range 2187).map class_kernel_fire_row

/-- **THE HISTOGRAM LAW** (A23 §5, engine P4/P5): exactly `2^(p−1)·3^(7−p)`
classes first fire at row `p`, for every `p = 1..7` — the sweep's histogram
`729 / 486 / 324 / 216 / 144 / 96 / 64`, total `2059 = 2187 − 128`.  Row six
(96 classes) contains class `858` = the `K_J` family's class. -/
theorem class_kernel_dispatch_table_histogram (p : Nat) (h1 : 1 ≤ p) (hp : p ≤ 7) :
    class_kernel_dispatch_table.countP (fun w => w == some p)
      = 2^(p-1) * 3^(7-p) := by
  sorry

/-- **THE SWEEP TOTALS.**  All `2187` classes are dispatched: `2059` carry a
kernel fire row `p ≤ 7`, the other `128` are `none` — exactly the length of
the banked `survivorTable7` (the kernel-clean set IS the residual). -/
theorem class_kernel_dispatch_table_totals :
    class_kernel_dispatch_table.length = 2187 ∧
      class_kernel_dispatch_table.countP (fun w => w.isSome) = 2059 ∧
      class_kernel_dispatch_table.countP (fun w => w.isNone) = 128 ∧
      survivorTable7.length = 128 := by
  sorry

/-! ## Section 4 — completeness: every off-table class dies by row seven -/

/-- **THE OFF-TABLE HALF IS DONE** (A23 §6): every level-seven class NOT on
the 128-table dies by class kernel — there is an exact fire row `1 ≤ p ≤ 7`
(rows `0..p−1` clean, row `p` = 2), i.e. the table entry
`class_kernel_fire_row r = some p` is the class's own death row. -/
theorem kernel_dead_classes_complete (r : Nat) (hr : r < 2187)
    (hoff : survivor7 r = false) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧ class_kernel_fire_row r = some p ∧
      (∀ q : Nat, q < p → digit3 (4^r) q ≠ 2) ∧ digit3 (4^r) p = 2 := by
  sorry

/-- **THE DISPATCH'S KILL HALF, MEMBER-LEVEL** (the sharpened
`level_seven_reach`): every exponent `m ≥ 5` whose class is off the
128-table is unconditionally separated — at the exact row its own class
first fires (transported by `pow4_mod_window_class 7` + `digit3_mod_window`;
sealed by `separated_of_dirty_digit`).  `2059/2187` of the integers are done
by the class kernel alone; the war lives entirely in the 128. -/
theorem kernel_dead_classes_kill_members (m : Nat) (hm : 5 ≤ m)
    (hoff : survivor7 (m % 2187) = false) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧
      (∀ q : Nat, q < p → digit3 (4^m) q ≠ 2) ∧ digit3 (4^m) p = 2 ∧
      class_kernel_fire_row (m % 2187) = some p ∧ ¬ EternallyShadowed m := by
  sorry

/-! ## Section 5 — the residual's member rows: the deeper lane's calibration -/

/-- The least member `m ≥ 5` of a level-seven class — the class's canonical
member (`r` itself once `5 ≤ r`; for the three paid-shadow classes `0, 1, 4`
the first lift `r + 2187`: least members `2187, 2188, 2191` fire at
member-specific rows `9, 11, 10`). -/
def class_least_member (r : Nat) : Nat := if 5 ≤ r then r else r + 2187

/-- **THE MEMBER FIRE ROW** — the first digit-two row of the least member's
OWN power (searched through row 21, the sweep's bound; the observed maximum
over the 128 is row 21).  MEMBER-SPECIFIC, not class-determined: rows
`0..7` are class-clean for every residual class, so these rows live
entirely at `p ≥ 8` — the class kernel cannot see them. -/
def member_fire_row (r : Nat) : Option Nat :=
  (List.range 22).find? (fun p => digit3 (4^(class_least_member r)) p == 2)

/-- **A23's MEMBER-ROW HISTOGRAM** — the number of the 128 residual classes
whose least member first fires at row `p`:
`8:30, 9:33, 10:26, 11:14, 12:12, 13:6, 14:2, 15:3, 16:1, 21:1`
(rows `17..20` empty; extremes: class `567` → row 21, class `1668` → row 16;
every other row zero). -/
def survivor128_fire_row_count (p : Nat) : Nat :=
  match p with
  | 8 => 30
  | 9 => 33
  | 10 => 26
  | 11 => 14
  | 12 => 12
  | 13 => 6
  | 14 => 2
  | 15 => 3
  | 16 => 1
  | 21 => 1
  | _ => 0

/-- **THE 128's MEMBER FIRE ROWS** (A23 §6, engine P7): the least member of
every residual class first fires at a MEMBER-SPECIFIC row `8..21`, and the
row counts over the 128 are exactly the exhibited histogram.  This is the
deeper lane's calibration data — the residual is data, not a kill (grave #5:
classification ≠ per-exponent exits); the selector routes all 128 deeper. -/
theorem survivor_128_member_fire_rows :
    (∀ r : Nat, r ∈ survivorTable7 →
      ∃ p : Nat, 8 ≤ p ∧ p ≤ 21 ∧ member_fire_row r = some p) ∧
    (∀ p : Nat,
      survivorTable7.countP (fun r => member_fire_row r == some p)
        = survivor128_fire_row_count p) := by
  sorry

end GSTClassKernelDispatch
