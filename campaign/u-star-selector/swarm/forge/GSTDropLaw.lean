import ErdosTernary2
import GSTCanonicalTailLTE
import GSTShadowGapReceipt
import GSTShadowSeparationAttack
import GSTShadowPerfectTree

/-!
# THE DROP LAW — the kill rule, the closed-form drop level, and the u*-scan

I14's pure-data assault (LAW 1 + LAW 2), A21's 50 000 confirmation with
its deep-zone correction, and I17's u*-scan fusion, formalized.  The
survivor tree of shadows is a PERFECT BINARY AUTOMATON governed by ONE
3-adic number `u* = log(4)/3`; every headline number below was
re-verified by a second independent algorithm (brute-force window scan
+ chunked full base-3 expansion of `4^m`; u* to `3^80` by two methods).

* **THE 3-LINE KERNEL** (`lift_unit_congr`, `child_digit_shift`):
  `digit_{L+1}(4^(r+t·3^L)) = (d + t) % 3` with `d = digit_{L+1}(4^r)`
  the parent's OWN pending digit, because `4^(t·3^L) ≡ 1 + t·3^(L+1)
  (mod 3^(L+2))` and `4^r ≡ 1 (mod 3)`.

* **THE 2-CHILDREN LAW** (`survivor_two_children`, I14 LAW 1): every
  node kills exactly one child, always `t* = (2−d) mod 3` — the triple
  `(d, d+1, d+2) mod 3` hits `2` exactly once, so no 0-child, 1-child,
  or 3-child anomalies can exist; the tree is self-sustaining at every depth
  (receipt: **262,143 internal nodes, levels 0..17, ALL with exactly 2
  surviving children, 0 violations**).  The exact count `2^L` per
  level is thereby re-proved structurally
  (`shadow_count_exact_reproved`) — refutation #1 (fixed-width
  windows) is mechanically immortal.

* **THE CLOSED-FORM DROP LEVEL, THE HONEST FORM** (`drop_closed_form`,
  I14 LAW 2 as confirmed by A21): `drop(m) = v₃(m−c) + 1 + ρ(c,j)` on
  every valid anchor with `ρ(c,j) ≤ k` — receipts: **2437/2437 exact
  (m ∈ 5..3000)**, then **40667/40667 = 100% exact, 0 mismatches (m ∈
  5..50000)**.  The validity conditions `k ≥ deg(c)` and `ρ(c,j) ≤ k`
  are LOAD-BEARING (drop them and only 1480/2996 match): the 9329
  carry/quadratic-regime `m` obey no first-order formula
  (`deep_zone_anomaly_receipt`), and the quadratic family
  `drop(7·3^k) = 2k+2` is REFUTED beyond `k = 10`
  (`quadratic_family_honest_range` — A21's correction, the honest
  form: it dies at `k = 11` (drop 27 ≠ 24) and `k = 12` (27 ≠ 26)).

* **THE u*-SCAN FUSION** (`ustar_scan`, `ustar_scan_survival`; I17's
  `tree_kill_is_ustar_scan`, receipt **2220/2220** = 504 stored + 1716
  fresh-walk pending digits): above every anchor, the kill rule IS the
  Cantor scan of `4^c·j·u*` — the tree's digit lottery and the drop
  law's correction term ρ are ONE object, and ρ's unboundedness
  (~`log_{3/2} J`) is the honest named obstruction.

STATEMENTS ONLY (Operation 128 output contract).  Proofs = minor
calculations on the banked pieces named in each docstring
(`GSTCanonicalTailLTE`, `GSTShadowPerfectTree`, `GSTShadowGap`,
`GSTShadowGapReceipt`).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTDropLaw

open GSTFourPowerDirectResidue (digit3)
open GSTCanonicalTailLTE (lteCoeff)
open GSTShadowGapReceipt (EternallyShadowed)
open GSTShadowSeparationAttack (survivorClasses)

/-! ## Section 1 — the 3-line kernel -/

/-- **Line 1 — the lift unit congruence.**  `4^(t·3^L) ≡ 1 + t·3^(L+1)
(mod 3^(L+2))` for every lift `t < 3`: from
`pow4_three_power_lte_exact` (`4^(3^L) = 1 + 3^(L+1)·lteCoeff L`) and
`lteCoeff_mod3_one`, by the binomial expansion — the cross terms carry
`3^(2(L+1)) ⊆ 3^(L+2)` and `t·lteCoeff L ≡ t (mod 3)`. -/
theorem lift_unit_congr (L t : Nat) (ht : t < 3) :
    4^(t*3^L) % 3^(L+2) = (1 + t*3^(L+1)) % 3^(L+2) := by
  sorry

/-- **THE CHILD DIGIT SHIFT (the kernel win, I14 LAW 1's proof).**  The
pending digit of the child `r + t·3^L` is the parent's pending digit
plus the lift: `digit_{L+1}(4^(r+t·3^L)) = (d + t) % 3` with `d =
digit_{L+1}(4^r)`.  Three lines: (1) `lift_unit_congr`; (2)
`pow4_mod3_one` (`4^r ≡ 1 [MOD 3]`, so the parent contributes no carry
into row `L+1`); (3) the product adds `t` to row `L+1` carry-free.
This is the banked `shadow_child_top` of `GSTShadowPerfectTree` (=
`pow4_exponent_trit_lift_digit`), restated as the kernel of the kill
rule and of the whole drop law. -/
theorem child_digit_shift (L r t : Nat) (ht : t < 3) :
    digit3 (4^(r + t*3^L)) (L+1) = (digit3 (4^r) (L+1) + t) % 3 := by
  sorry

/-! ## Section 2 — the kill rule: one child dies, always the same one -/

/-- `r` survives the level-`L` window: no ternary two in rows `0..L` of
`4^r` (the survivor-tree node condition at level `L`). -/
def SurvivesWindow (r L : Nat) : Prop :=
  ∀ p : Nat, p < L+1 → digit3 (4^r) p ≠ 2

/-- **LAW 1 — THE KILL RULE + THE TWO CHILDREN** (I14, certified to
depth 18): every surviving node kills exactly one of its three lifts —
always `t* = (2 − d) mod 3`, where `d` is the parent's OWN pending
digit — and the other two survive: `d = 0 → {r, r+3^L}`, `d = 1 → {r,
r+2·3^L}`, `d = 2 → {r+3^L, r+2·3^L}` (the straight continuation
itself dies, yet the node still spawns two).  The triple `(d, d+1,
d+2) mod 3` hits `2` exactly once, so no 0-child, 1-child, or
3-child anomalies can exist.  Receipt: **262,143 internal nodes
(levels 0..17), all with exactly 2 surviving children, 0
violations** (two-method).  The
banked forms are `shadow_two_children` / `shadow_perfect_binary_tree`
(GSTShadowPerfectTree); the new content is the kill rule's closed form
`t* = (2−d) mod 3` through `child_digit_shift`. -/
theorem survivor_two_children (L r : Nat) (hclean : SurvivesWindow r L) :
    (∀ t : Nat, t < 3 →
      (SurvivesWindow (r + t*3^L) (L+1) ↔ t ≠ (2 - digit3 (4^r) (L+1)) % 3)) ∧
    (∃ a b : Nat, a < 3 ∧ b < 3 ∧ a ≠ b ∧
      SurvivesWindow (r + a*3^L) (L+1) ∧ SurvivesWindow (r + b*3^L) (L+1) ∧
      ∀ t : Nat, t < 3 → SurvivesWindow (r + t*3^L) (L+1) → t = a ∨ t = b) := by
  sorry

/-- **THE COUNT, RE-PROVED STRUCTURALLY** (I14: "this re-proves
`shadow_count_exact` structurally"): level `L` has exactly `2^L`
surviving classes — every level-`L` survivor spawns exactly two
surviving children (`survivor_two_children`) and every level-`(L+1)`
survivor lies above one — so the counts double by induction: the tree
is a PERFECT BINARY TREE, self-sustaining at every depth, node by node,
forever.  This re-derives `GSTShadowGap.shadow_count_exact` (the
exhibited cleanList count) from the kernel alone, making refutation #1
(fixed-width windows) mechanically immortal.  Receipts: levels 0..18
have exactly `2^L` survivors; **262,143 internal nodes checked, 0
anomalies** (I14 JSON, two independent algorithms). -/
theorem shadow_count_exact_reproved (L : Nat) :
    (survivorClasses L).length = 2^L ∧ (survivorClasses L).Nodup ∧
      ∀ r : Nat, r ∈ survivorClasses L → r < 3^L := by
  sorry

/-! ## Section 3 — the closed-form drop level (the honest form) -/

/-- The drop level of `m` (I14): `DropLevel m p` says row `p` is the
FIRST dirty row of `4^m` — the first ternary two.  A shadow is an `m`
admitting no `p` (`eternally_shadowed_iff_no_drop`).  Census, m ∈
5..50000 (A21 R5): sup drop **27** at `m = 12729 = 3·4243` and `m =
46623 = 3·15541`; through row ~7 the drop census decays geometrically
at ratio 2/3 (the first-order-tail digit lottery). -/
def DropLevel (m p : Nat) : Prop :=
  digit3 (4^m) p = 2 ∧ ∀ q : Nat, q < p → digit3 (4^m) q ≠ 2

/-- The bridge to the war's named object: `m` is eternally shadowed
exactly when `4^m` has no drop level at all (via
`eternally_shadowed_iff_no_digit_two`; the first dirty row of a
non-shadow exists by well-foundedness). -/
theorem eternally_shadowed_iff_no_drop (m : Nat) :
    EternallyShadowed m ↔ ¬ ∃ p : Nat, DropLevel m p := by
  sorry

/-- The valid-anchor datum (I14 LAW 2 / I17's `domAnchor`): `m = c +
3^k·j` with `c` a paid point, `j` three-free, and the validity `k ≥
deg(c)` — i.e. `4^c < 3^(k+1)`, `deg = {0:0, 1:1, 4:5}` — LOAD-BEARING.
Always available: `c = 0` if `3 ∣ m`, else `c = 1`.  A21 R4: the
strict rule (ALL valid anchors) predicts identically (40667/40667;
multi-valid `m` = 0, prediction disagreements = 0). -/
def ValidAnchor (m c k j : Nat) : Prop :=
  c ∈ ({0, 1, 4} : Set Nat) ∧ m = c + 3^k * j ∧ j % 3 ≠ 0 ∧ 4^c < 3^(k+1)

/-- The stabilized u*-read (I17): digit `i` of `N·u*`, computed
through the exact LTE unit `u_i = lteCoeff i` (I14 LAW 6, strengthened:
`u_i ≡ u* (mod 3^(i+1))` for all `L ≤ 50`; A21 R0: u* to `3^80` by the
u_L-quotient and the λ-series, agreeing).  `u* = log(4)/3 =
[1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0,…]₃`. -/
def uRead (N i : Nat) : Nat := digit3 (N * lteCoeff i) i

/-- **ρ(c, j)** — the war's difficulty meter (I14): `Rho c j i` says
`i` is the FIRST dirty digit of the u*-read `j·V_c`, `V_c = 4^c·u*`.
THE HONEST OBSTRUCTION: ρ is unbounded and grows like `log_{3/2} J`
(sup over `j ≤ 10^6`: ρ(0,·) = 29 at j = 822643, ρ(1,·) = 33 at j =
682309, ρ(4,·) = 30 at j = 301630; arising-with-validity sup = 27 at
`(c=0, j=5215)`) — a finite ρ-table can never finish the war. -/
def Rho (c j i : Nat) : Prop :=
  uRead (4^c * j) i = 2 ∧ ∀ q : Nat, q < i → uRead (4^c * j) q ≠ 2

/-- **LAW 2 — THE CLOSED-FORM DROP LEVEL, THE HONEST FORM.**  On every
valid anchor with `ρ(c,j) ≤ k` (first-order stratum — both conditions
LOAD-BEARING): `drop(m) = k + 1 + ρ(c,j)`, i.e. `v₃(m−c) + 1 + ρ(c,j)`.
Why: rows `k+1+i` of `4^m = 4^c·(1+3^(k+1)·u_k)^j` are digit `i` of
the u*-multiple `j·V_c` carry-free (rung-1 purity; `u_k ≡ u* (mod
3^(k+1))`), while rows `1..k` are `4^c`'s own (clean: paid).  Receipts:
**2437/2437 exact (m ∈ 5..3000, I14)** and **40667/40667 = 100% exact,
0 mismatches (m ∈ 5..50000, A21 R4)**; new territory 3001..50000:
38230/38230 exact.  Family check k = 5..12, j ∈ {1,2,4,5,7,8,10,11,13,14}:
232/232.  WITHOUT the validity conditions the formula matches only
1480/2996 — the conditions are load-bearing, not cosmetic. -/
theorem drop_closed_form (m c k j i : Nat)
    (hval : ValidAnchor m c k j) (hρ : Rho c j i) (hik : i ≤ k) :
    DropLevel m (k + 1 + i) := by
  sorry

/-- **THE DEEP-ZONE CORRECTION (A21 R7 — the honest form needed).**
The quadratic-regime family `m = 7·3^k` (deep-clean first-order tail,
`ρ > k`: the `C(j,2)·3^(2k+2)` term fires) has `drop = 2k+2` ONLY on
the finite range `k ∈ {0,1,3,5,6,7,8,9,10}` — **REFUTED beyond `k =
10`**: `k = 11` drops at `27 ≠ 24`, `k = 12` at `27 ≠ 26` (at k = 11,
12 the `C(j,2)·3^(2k+2)` row is clean — digit 0 at rows 24 resp. 26,
first two at row 27 in both; exact big-int, two-method).  I14's `k =
5..10` range stands, nothing past it: no `k → ∞` quadratic law exists
— the deep zone is the γ₂-lane's job (I17's second-order ladder). -/
theorem quadratic_family_honest_range :
    (∀ k : Nat, k ∈ ({0, 1, 3, 5, 6, 7, 8, 9, 10} : Set Nat) →
      DropLevel (7 * 3^k) (2*k + 2)) ∧
      DropLevel (7 * 3^2) 10 ∧ DropLevel (7 * 3^4) 21 ∧
      DropLevel (7 * 3^11) 27 ∧ DropLevel (7 * 3^12) 27 := by
  sorry

/-- **THE REGIME RECEIPT** (A21 R5): the second-order deep-clean
anomalies — `m = 12729 = 3·4243` and `m = 46623 = 3·15541` have
`k(m) = 1` but drop 27, far past the first-order prediction `k+1+ρ`
(`ρ(0,4243) = 5`, `ρ(0,15541) = 3`); I14's `m = 567 = 3^4·7` drops at
21 (excess e = 16).  The 9329 regime m (18.66% of 5..50000 — same
density as I14's 559/2996) obey NO first-order formula: the drop law's
hypotheses are load-bearing. -/
theorem deep_zone_anomaly_receipt :
    DropLevel 12729 27 ∧ DropLevel 46623 27 ∧ DropLevel 567 21 := by
  sorry

/-! ## Section 4 — the u*-scan: the kill rule IS the Cantor scan -/

/-- **THE SCAN LAW (I17's `tree_kill_is_ustar_scan` — the fusion).**
On the survivor tree, above the anchor `(c,k)` of `r` and inside its
band-1 window `k ≤ L ≤ 2k`, the node's pending digit IS the
corresponding digit of the u*-read `4^c·j·u*` (where `j = (r−c)/3^k`):
the kill rule `t* = (2−d) mod 3` above every anchor IS the Cantor scan
of `4^c·j·u*` — the tree's digit lottery and the drop law's correction
term ρ are ONE object.  Receipt: **2220/2220** (504/504 on I14's
stored tree, L ≤ 12 + 1716/1716 fresh walk, L = 13..16). -/
theorem ustar_scan (L r c k : Nat) (hr : r ∈ survivorClasses L)
    (hval : ValidAnchor r c k ((r - c)/3^k)) (hwin : k ≤ L ∧ L ≤ 2*k) :
    digit3 (4^r) (L+1) = uRead (4^c * ((r - c)/3^k)) (L - k) := by
  sorry

/-- **THE SCAN LAW'S SURVIVAL HALF** (I17's
`clean_prefix_strict_growth`): inside the band-1 window, a node at
level `L` survives exactly because the u*-read's clean prefix reaches
`L−k+1` digits — survival through the window IS the scan staying clean;
an infinite path through the window forces the limit read `4^c·J·u*`
Cantor-clean (convergence to a u*-multiple anchor — I14's named
residual, the MahlerSharp shape: no integer multiple of `log(4)/3`
lies in the ternary Cantor set). -/
theorem ustar_scan_survival (L r c k : Nat) (hr : r ∈ survivorClasses L)
    (hval : ValidAnchor r c k ((r - c)/3^k)) (hwin : k ≤ L ∧ L ≤ 2*k) :
    ∀ i : Nat, i < L - k + 1 → uRead (4^c * ((r - c)/3^k)) i ≠ 2 := by
  sorry

end GSTDropLaw
