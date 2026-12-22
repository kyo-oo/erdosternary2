import ErdosTernary2
import GSTShadowGapReceipt
import GSTShadowSeparationAttack
import GSTShadowPerfectTree
import GSTClimbInfiniteFamily

/-!
# A23 — THE REFUTATION FAMILY'S DEATH, FORMALIZED (the class-kernel kill)

Refutation-table #1's family — `K_J = 858 + Σ_{j=7..J} 3^j`, the one that
survived every fixed guard window — is a subfamily of the SINGLE level-seven
class `858 mod 2187` (each tail term `3^j`, `j ≥ 7`, vanishes mod 2187), and
that class dies by the CLASS KERNEL: `m ≡ 858 ≡ 3·286 (mod 2187)` forces
`m ≡ 129 (mod 729)`, so `4^m ≡ 4^129 ≡ 1495 (mod 2187)` and digit row six of
`4^m` is a ternary two.  The family's death is one step, J-independent,
unconditional — approximation depth was never the obstacle.

Dispatch (A23's lesson): the class kernel kills 2059 of the 2187 level-seven
classes at exact rows `p ≤ 7` (histogram `2^(p−1)·3^(7−p)`); the 128 survivor
classes (`survivorTable7`) are exactly the kernel-clean ones — NONE dies by a
class kernel at ANY level (perfect binary tree), so the selector must route
all 128 to deeper machinery.  Verified by swarm/a23_kj_class.py (0 mismatches;
survivor set reproduces the banked `survivorTable7` exactly).

STATEMENTS ONLY (Operation 128 output contract).  Proofs = minor calculations
on the banked pieces named in each docstring.
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace A23RefutationFamilyDead

open GSTShadowGapReceipt
open GSTShadowSeparationAttack
open GSTShadowPerfectTree

/-! ## Section 1 — the family is one class -/

/-- Refutation-table #1's family in closed form:
`K_J = 858 + Σ_{j=7..J} 3^j = 858 + (3^(J+1) − 3^7)/2` (geometric tail). -/
def kjRefutation (J : Nat) : Nat := 858 + (3^(J+1) - 3^7) / 2

/-- The telescoping identity behind the closed form. -/
theorem kjRefutation_telescope (J : Nat) (hJ : 7 ≤ J) :
    2 * (kjRefutation J - 858) + 3^7 = 3^(J+1) := by sorry

/-- **THE FAMILY IS ONE CLASS.**  Every member sits in the single level-seven
class `858 mod 2187`: every tail term `3^j` with `j ≥ 7` vanishes mod `3^7`. -/
theorem kj_class_fixed (J : Nat) (hJ : 7 ≤ J) :
    kjRefutation J % 2187 = 858 := by sorry

/-- The omega lane NAMES the class: `K_J = 3·core` with `core ≡ 286 (mod 729)`
and `core ≡ 43 (mod 243)` — the Bézout pin `113·43 + 1 ≡ 0 (mod 243)`
(`pin_of_113'`, the c7* class of A07/I30). -/
theorem kj_core_pin (J : Nat) (hJ : 7 ≤ J) :
    3 ∣ kjRefutation J ∧ (kjRefutation J / 3) % 243 = 43 ∧ (113 * 43 + 1) % 243 = 0 := by
  sorry

/-! ## Section 2 — the class kernel: the one-step kill at row six -/

/-- **THE CLASS-LEVEL KILL** (the task's `kj_class_kernel_fires`): every member
of the class `858 mod 2187` fires at digit row six — `4^129 ≡ 1495 (mod 2187)`
(the banked kernel) transports to the whole class via
`pow4_mod_window_class 6`. -/
theorem kj_class_kernel_fires (m : Nat) (hm : m % 2187 = 858) :
    digit3 (4^m) 6 = 2 := by sorry

/-- **THE EXACT FIRE ROW.**  Row six is the FIRST fire — rows zero through five
of every class member are clean (`1495 = 2001101₃`).  The task's bound
"fires at row ≤ 8" sharpens to exactly six. -/
theorem class_858_fire_row_exact (m : Nat) (hm : m % 2187 = 858) :
    (∀ p : Nat, p < 6 → digit3 (4^m) p ≠ 2) ∧ digit3 (4^m) 6 = 2 := by sorry

/-- **THE GENERAL LAW.**  Every integer `m ≥ 5` in the class is dead — the whole
infinite arithmetic progression (all three level-8 lifts share `m mod 729
= 129`).  Via `separated_of_dirty_digit` at row six. -/
theorem class_858_total_kill (m : Nat) (hm5 : 5 ≤ m) (hm : m % 2187 = 858) :
    ¬ EternallyShadowed m := by sorry

/-- The kernel is J-uniform: `4^(K_J) ≡ 1495 (mod 2187)` for every `J ≥ 7` —
no approximation depth was ever involved. -/
theorem kj_kernel_uniform (J : Nat) (hJ : 7 ≤ J) :
    (4:Nat)^(kjRefutation J) % 2187 = 1495 := by sorry

/-- **THE REFUTATION FAMILY IS DEAD** (the task's `refutation_family_dead`):
the family that killed every fixed window is unconditionally not a shadow
family — every member owns a ternary two at digit row six. -/
theorem refutation_family_dead (J : Nat) (hJ : 7 ≤ J) :
    ¬ EternallyShadowed (kjRefutation J) := by sorry

/-! ## Section 3 — the dispatch table (the selector's lesson) -/

/-- **THE CLASS-DETERMINATION LAW.**  If the class representative fires at row
`p < 8`, then EVERY member of the class fires at row `p`, with all lower rows
clean: the fire row is a function of the level-seven class alone
(`pow4_mod_window_class 7` + `digit3_mod_window`). -/
theorem class_kernel_row_determined (r m p : Nat)
    (hp : p < 8) (hrep : digit3 (4^r) p = 2)
    (hmin : ∀ q : Nat, q < p → digit3 (4^r) q ≠ 2)
    (hcls : m % 2187 = r % 2187) :
    digit3 (4^m) p = 2 ∧ ∀ q : Nat, q < p → digit3 (4^m) q ≠ 2 := by sorry

/-- Bool: does the level-seven class `r`'s kernel fire FIRST at row `p`? -/
def firesFirstAt (r p : Nat) : Bool :=
  (List.range p).all (fun q => digit3 (powMod 4 r (3^8)) q != 2) &&
  (digit3 (powMod 4 r (3^8)) p == 2)

/-- The exhibited table of level-seven classes first firing at row `p`. -/
def firstFireClasses (p : Nat) : List Nat := (List.range 2187).filter (fun r => firesFirstAt r p)

/-- **THE KERNEL DEPTH PROFILE.**  Exactly `2^(p−1)·3^(7−p)` classes first fire
at row `p` (`p = 1..7`; row 1 kills all 729 classes `≡ 2 mod 3`, row 7 kills
the last 64; total 2059), class `858` is on the row-six table, and no class
first fires beyond row 7 — the class kernel is an EIGHT-ROW object. -/
theorem class_kernel_depth_profile (p : Nat) (h1 : 1 ≤ p) (hp : p ≤ 7) :
    (firstFireClasses p).length = 2^(p-1) * 3^(7-p) ∧
      (firstFireClasses 6).contains 858 ∧
      (∀ q : Nat, 8 ≤ q → firstFireClasses q = []) := by sorry

/-- The first kernel fire row of a level-seven class (`none` = kernel-clean:
the class is residual). -/
def firstFireRowOf (r : Nat) : Option Nat :=
  (List.range 8).find? (fun p => digit3 (powMod 4 r (3^8)) p == 2)

/-- **THE SELECTOR'S DISPATCH.**  Every `m ≥ 5` either sits in one of the 128
residual classes, or dies by class kernel at the exact row `p` first-fired by
its own level-seven class (`p = (firstFireRowOf (m % 2187)).get!`, determined
by the class alone via `class_kernel_row_determined`). -/
theorem class_kernel_dispatch (m : Nat) (hm : 5 ≤ m) :
    survivor7 (m % 2187) = true ∨
      ∃ p : Nat, p < 8 ∧ digit3 (4^m) p = 2 ∧
        ∀ q : Nat, q < p → digit3 (4^m) q ≠ 2 ∧
        ∀ r : Nat, r % 2187 = m % 2187 →
          firstFireRowOf r = some p := by sorry

/-- **THE RESIDUAL IS PERMANENT.**  NONE of the 128 survivor classes dies by a
class kernel at ANY level: for every residual class and every depth `B` there
is a member whose rows `0..B` are all clean (iterate
`shadow_perfect_binary_tree`).  Equivalently: no uniform bound per residual
class — class kernels can never finish the war. -/
theorem residual_no_class_kernel_kill (r B : Nat) (hr : r ∈ survivorTable7) :
    ∃ m : Nat, m % 2187 = r ∧ ∀ p : Nat, p < B → digit3 (4^m) p ≠ 2 := by sorry

/-- **THE LEVEL-8 DOOMED LIFT.**  Exactly one of the three level-8 lifts of a
residual class fires at row eight (`shadow_child_top`: lift row = `(d+t) % 3`)
— the selector's next dispatch datum. -/
theorem residual_doomed_lift (r : Nat) (hr : r ∈ survivorTable7) :
    ∃! t : Nat, t < 3 ∧ digit3 (4^(r + t * 2187)) 8 = 2 := by sorry

/-- **THE OTHER HISTORICAL FAMILY DISPATCHES DEEPER.**  Refutation #4's
deep-lift family `{858, 1101, 3288, 7662, 33906}` splits over the dispatch:
`858` dies by class kernel (row six), while `1101, 3288, 7662, 33906` ALL sit
in the RESIDUAL class `1101` and die at member-specific rows (9..10) — the
deeper machinery's job, exactly as refutation #4 demands. -/
theorem deep_lift_family_dispatch :
    858 % 2187 = 858 ∧ ¬ (858 ∈ survivorTable7) ∧
      1101 ∈ survivorTable7 ∧ 3288 % 2187 = 1101 ∧
      7662 % 2187 = 1101 ∧ 33906 % 2187 = 1101 ∧
      (∀ q : Nat, q < 9 → digit3 (4^7662) q ≠ 2) ∧ digit3 (4^7662) 9 = 2 ∧
      (∀ q : Nat, q < 10 → digit3 (4^1101) q ≠ 2) ∧ digit3 (4^1101) 10 = 2 := by
  sorry

end A23RefutationFamilyDead
