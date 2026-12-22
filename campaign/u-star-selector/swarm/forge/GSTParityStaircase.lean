import ErdosTernary2
import GSTFourPowerDirectResidue
import GSTGraphV2OmegaWaveLaw
import GSTClimbInfiniteFamily

/-!
# F05 — THE PARITY STAIRCASE: the omega lane's two-class collapse and the
corrected death-row law (A07, forged)

A07's adversarial audit of I30's two-class collapse CONFIRMED the collapse
(machine-verified) and CORRECTED the death-row table.  The omega lane
(`K = 3^s·core`, `core` three-free) reads: window row `s+k` (`k = 1..s+1`)
fires IFF `trit_{k-1}(Λ·core) = 2`; sheet row `2s+2` fires IFF
`trit_{s+1}(Λ·core) = 0`; where `Λ = log₃(4)/3 = lim lteCoeff` — the read is
position-indexed and s-INDEPENDENT.  Receipts: exhaustive sweep `s = 1..10`,
ALL 265,716 unit cores, 0 mismatches (a07_audit.py, a07_audit3.py); the
shallow lanes re-verified `s ≤ 20` (a29_omega_dispatch.py).

THE CORRECTED LAW (A07-2; I30's `s ≥ 3` receipts were truncation artifacts —
core precision `L = s+5` class-determines only rows `≤ 2s+5`: s = 7 safe
≤ 19, reported 20/23, TRUE 24/24; s = 3 safe ≤ 11, reported 14/15, TRUE
12/12): BOTH pinned classes die at the parity staircase

  `f(s) = 3s+2 (s even — the LAST zone-2 row) / 3s+3 (s odd — the FIRST
  zone-3 row) = 3s+2+(s%2)`, `s ≥ 3`,

with receipts 5/6 at `s = 1` (kernels `4^174 ≡ 496 [MOD 729]`,
`4^129 ≡ 1495 [MOD 2187]`; 174 = 3·58, 129 = 3·43) and 10/8 at `s = 2`.
Verified `s = 3..17` (a07_audit2.py: precision L = 4s+12 ⇒ rows ≤ 5s+12
class-exact, robustness L = 4s+20 identical) and extended `s ≤ 20`
(a29_omega_dispatch.py, same protocol, robustness at s = 10, 15, 20).
Ratio `f(s)/s ↓ 3`: unbounded in the generation index, never deeper — death
depth = approximation depth (A07-3: the class's generation index `s`, never
the `K_J` index `J`, which dies uniformly at row 6 by the class kernel —
GSTClassKernelDispatch.lean).

LANE CONVERGENCE (the quiet shock): the two pinned classes `−7/(2Λ)`,
`−1/(2Λ)` ARE the Mahler-six riders `ρ_∞(−7)`, `ρ_∞(−1)` of
GSTSixExclusions.lean — its rider rows `head1Row` (= 4, 5, 10,
then the staircase) and `head4Row` (= the staircase verbatim) are IDENTICAL
to `c4Row`/`c7Row` below (rider lane verified σ ≤ 100 there; class level
verified `s ≤ 20` here — two independent derivations, one staircase).

Dispatch upgrade (A07's NEXT ACTIONS): I30's skeleton statement `∃ p ≤ 2s+3`
cannot stand — the pinned classes never fire that shallow (c7* at NO
generation: 6, 8, 12, 14, … all > 2s+3; c4* only via its `s = 1` receipt,
row 5 = 2s+3).  The corrected `omega_lane_dispatch_exact` (§6) is a
trichotomy: every three-free tower dies — in the dichotomy band at the bad
trit's own generation, or at the parity staircase.

STATEMENTS ONLY (Operation 128 output contract).  Proofs = minor calculations
on the banked pieces named in each docstring: `omega_observed_digit`,
`omega_lteCoeff_stable`, `omega_sheet_digit`, `omega_tower_level_digit_two`,
`omega_tripling_digit_transfer`, `omega_cut_certificate`,
`omega_level2_digit_two`, `omega_cut_word_full`, `omega_expcycle_period729`
(GSTGraphV2OmegaWaveLaw.lean:2827/395/931/2861/2401/508/335/800/1706);
`pin_of_113`/`pin_of_113'`, `four_pow_174_mod`, `four_pow_129_mod`,
`tower_dust_empty`, `never_firing_fire_deepA`/`_deepB`
(GSTClimbInfiniteFamily.lean:882/894/911/915/1090/947/1019); `lteCoeff`
(GSTFourPowerDirectResidue.lean:14).  The sole non-bookkeeping input is the
general-`s` zone-2/zone-3 gate lemma (A07's SHARP target: kill rows sit on
the zone boundary — a one-line binomial-coefficient carry argument).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTParityStaircase

open GSTCanonicalSevenAxisBridge (digit3)
open GSTFourPowerDirectResidue (lteCoeff)

/-! ## §1 The Λ-read -/

/-- The stabilized mean rotation at level `L`: `Λ mod 3^L = lteCoeff (L−1) % 3^L`
(constant in the depth index by `omega_lteCoeff_stable`).  Λ = log₃(4)/3 =
2·log(−2)/3 (A07-F0: both derivations, L = 15); level values 7, 16, 16, 178,
664, 664, 2851, 2851, 42217, 101266 — Λ ≡ 1 [MOD 3], a unit. -/
def Lam (L : Nat) : Nat := lteCoeff (L-1) % 3^L

/-- The `j`-th ternary trit of a natural number. -/
def trit3 (x j : Nat) : Nat := (x % 3^(j+1)) / 3^j

/-- Level-independence of the Λ-read (banked `omega_lteCoeff_stable`). -/
theorem Lam_stable (a L : Nat) (h : L - 1 ≤ a) :
    lteCoeff a % 3^L = Lam L := by sorry

/-- THE SHEET-ASSEMBLY IDENTITY (A07-F0, verified s = 1..12): the
generation-`s` sheet coefficient is the stable Λ minus one unit at position
`s+1` — the exact bridge making the sheet row read
`digit(2s+2) = (trit_{s+1}(Λ·core) − 1) mod 3`. -/
theorem lteCoeff_assembly (s : Nat) :
    (lteCoeff s + 3^(s+1)) % 3^(s+2) = Lam (s+2) := by sorry

/-! ## §2 The trit dichotomy — the window/sheet firing laws -/

/-- **THE TRIT DICHOTOMY** (A07-1; exhaustive s = 1..10, 265,716 unit cores,
0 mismatches; position-indexed, s-INDEPENDENT).  Window: row `s+k`
(`k = 1..s+1`) of the member `4^(3^s·core)` fires IFF `trit_{k-1}(Λ·core)`
is TWO (`k = 1` is the `omega_cut_certificate` lane: row `s+1` ⟺ core ≡ 2
[MOD 3], since `Lam 1 = 1`; position 0 never fires for unit cores, Λ ≡ 1
[MOD 3]).  Sheet: row `2s+2` fires IFF `trit_{s+1}(Λ·core)` is ZERO (the
minus-one shift of `lteCoeff_assembly` on `omega_sheet_digit`).  Banked:
`omega_observed_digit` + `omegaCutWord s 1 ≡ Λ [MOD 3^k]` (I30's
`omega_lane_stable_read` shape); ⟸ at `k ≥ 3` is `omega_tower_level_digit_two`,
at `k = 2` `omega_level2_digit_two` (head-1 → row s+2, A29-verified s ≤ 20). -/
theorem omega_trit_dichotomy (s core : Nat) (hs : 1 ≤ s) :
    (∀ k : Nat, 1 ≤ k → k ≤ s+1 →
      (digit3 (4^(3^s * core)) (s+k) = 2 ↔ trit3 (Lam k * core) (k-1) = 2)) ∧
    (core % 3 = 1 →
      (digit3 (4^(3^s * core)) (2*s+2) = 2 ↔
        trit3 (Lam (s+2) * core) (s+1) = 0)) := by sorry

/-- Each position `k ≥ 2` kills EXACTLY one third of the unit classes
(2-of-3; the sheet likewise, via `omega_survivor_two_children`). -/
theorem omega_position_third (k : Nat) (hk : 2 ≤ k) :
    ((List.range (3^k)).filter
        (fun c => c % 3 == 1 && trit3 (Lam k * c) (k-1) == 2)).length
      = 3^(k-2) := by sorry

/-- Bool: does class `c` survive generation `s`'s window (positions `0..s`)
and sheet (position `s+1`)? — the trit read of `omega_trit_dichotomy`. -/
def wssSurvivor (s c : Nat) : Bool :=
  (List.range (s+1)).all (fun j => trit3 (Lam (j+1) * c) j != 2) &&
    trit3 (Lam (s+2) * c) (s+1) != 0

/-- The generation-`s` window+sheet survivor count is EXACTLY `2^(s+1)`
classes mod `3^(s+2)` — 4, 8, …, 2048 at `s = 1..10` (A07-1). -/
theorem omega_survivor_count (s : Nat) (hs : 1 ≤ s) :
    ((List.range (3^(s+2))).filter
        (fun c => c % 3 == 1 && wssSurvivor s c)).length = 2^(s+1) := by sorry

/-- 2-of-3 branching: every window-survivor class has exactly TWO surviving
lifts (A07-5: histogram {2 : all}, L ≤ 8; I30's `omega_survivor_two_children`). -/
theorem omega_survivor_two_children (L c : Nat) (hc : c % 3 = 1)
    (h : ∀ j : Nat, 1 ≤ j → j ≤ L → trit3 (Lam (j+1) * c) j ≠ 2) :
    ((List.range 3).filter (fun t =>
        (List.range (L+1)).all (fun k =>
          trit3 (Lam (k+2) * (c + 3^L * t)) (k+1) != 2))).length = 2 := by sorry

/-! ## §3 The two-class collapse -/

/-- Generation-`g` cleanliness: the member `4^(3^g·core)` has no ternary two
in window rows `g+1..2g+1` nor at sheet row `2g+2`. -/
def GenerationClean (g core : Nat) : Prop :=
  (∀ k : Nat, 1 ≤ k → k ≤ g+1 → digit3 (4^(3^g * core)) (g+k) ≠ 2) ∧
    digit3 (4^(3^g * core)) (2*g+2) ≠ 2

/-- **THE TWO-CLASS COLLAPSE** (A07 verdict: REAL): every all-generation
window+sheet-clean unit core lies in one of the two classes `2Λ·core ∈
{−7, −1}`.  Chain: `omega_trit_dichotomy` turns cleanliness into the trit
conditions (`trit_1 ∈ {0,1}`, `trit_j = 1 ∀ j ≥ 2` — each generation's sheet
kills the 0-trits from position 2 up), whose all-ones tail forces
`2Λ·core ≡ −7` or `−1 [MOD 3^L]` at EVERY level
(`2·Σ_{j=2}^{L−1} 3^j ≡ −9 [MOD 3^L]`, I30's bookkeeping). -/
theorem two_class_collapse (core : Nat) (hcore : core % 3 = 1)
    (h : ∀ g : Nat, 1 ≤ g → GenerationClean g core) :
    ∀ L : Nat, 1 ≤ L →
      (2 * Lam L * core + 7) % 3^L = 0 ∨ (2 * Lam L * core + 1) % 3^L = 0 := by
  sorry

/-- Converse — the collapse is EXACT (the residual IS the two classes, not a
subclass): both pinned classes survive every generation (A07-5: both ∈
WSS[s] at every s; trit receipts `Λ·c4* = [1,0,1,1,1,…]`,
`Λ·c7* = [1,1,1,1,…]`; class membership mod `3^(g+2)` determines all of
generation `g`'s rows). -/
theorem pins_survive_every_generation (g core : Nat) (hg : 1 ≤ g)
    (h : (2 * Lam (g+2) * core + 7) % 3^(g+2) = 0 ∨
         (2 * Lam (g+2) * core + 1) % 3^(g+2) = 0) :
    GenerationClean g core := by sorry

/-- The level-5 slice of the collapse: `2Λ ≡ 113 [MOD 243]`, so the two
classes ARE the Bézout pins `{58, 43} mod 243` — `pin_of_113`,
`pin_of_113'` (GSTClimbInfiniteFamily.lean:882/894), the `tower_dust_empty`
dust pins (:1090). -/
theorem collapse_level5_slice :
    2 * Lam 5 % 243 = 113 ∧
    (∀ core : Nat, (2 * Lam 5 * core + 7) % 243 = 0 → core % 243 = 58) ∧
    (∀ core : Nat, (2 * Lam 5 * core + 1) % 243 = 0 → core % 243 = 43) := by
  sorry

/-- Bool: does class `c` survive every generation `1..s`? -/
def allGenSurvivor (s c : Nat) : Bool :=
  (List.range s).all (fun g => wssSurvivor (g+1) c)

/-- **NO THIRD CLASS** (A07-5; s ≤ 10 exhaustive, verified count AND direct
digit-cleanliness): the classes mod `3^(s+2)` surviving ALL generations
`1..s` number EXACTLY FOUR — the two pinned lifts plus two doomed lifts
(`trit_{s+1} = 2`).  Equivalently: `trit_1 ∈ {0,1}`, `trit_j = 1` for
`2 ≤ j ≤ s`, `trit_{s+1} ∈ {1,2}` — and structurally impossible in general
(the trit read is s-independent).  I30's deeper survivor counts reproduced:
s = 1: 4 mod 81 = [4, 31, 40, 79]; s = 2: 5 mod 243 (both pins in). -/
theorem no_third_class (s : Nat) (hs : 1 ≤ s) :
    ((List.range (3^(s+2))).filter
        (fun c => c % 3 == 1 && allGenSurvivor s c)).length = 4 := by sorry

/-- The two doomed lifts (the residual's non-pin half: `trit_{s+1} = 2`) die
at the NEXT generation's top window row `2s+3` (A07-5: direct digit check;
instance of `omega_trit_dichotomy` at generation `s+1`, position `s+2`). -/
theorem doomed_lifts_die (s core : Nat) (hs : 1 ≤ s) (hcore : core % 3 = 1)
    (hclean : ∀ g : Nat, 1 ≤ g → g ≤ s → GenerationClean g core)
    (hdoom : trit3 (Lam (s+2) * core) (s+1) = 2) :
    digit3 (4^(3^(s+1) * core)) (2*s+3) = 2 := by sorry

/-! ## §4 The parity staircase — the corrected death-row law -/

/-- First fire: rows `0..p−1` clean of the ternary two, row `p` fires. -/
def FirstFireAt (N p : Nat) : Prop :=
  (∀ q : Nat, q < p → digit3 N q ≠ 2) ∧ digit3 N p = 2

/-- **THE PARITY STAIRCASE** (A07's corrected law): even `s` dies on the LAST
zone-2 row `3s+2`, odd `s` on the FIRST zone-3 row `3s+3` — an alternating
+4/+2 binomial-zone staircase; ratio `f(s)/s ↓ 3` (5.0 → ≈3.13, never above
3.7 after s = 3, no class survives deeper). -/
def stairRow (s : Nat) : Nat := 3*s + 2 + s % 2

/-- The c4*-row (`2Λ·core = −7`, head 58 mod 243, head 4 mod 27): the
staircase from `s = 3`; receipts row 5 (s = 1) and row 10 (s = 2); the `s = 0`
rider receipt is row 4 (`4^u ≡ 418 [MOD 3^6]`, u ≡ 544 ≡ c4* [MOD 729]).
IDENTICAL to the Mahler-six rider row `head1Row` (GSTSixExclusions.lean,
m = −7 lane). -/
def c4Row (s : Nat) : Nat :=
  if s = 0 then 4 else if s = 1 then 5 else if s = 2 then 10 else stairRow s

/-- The c7*-row (`2Λ·core = −1`, head 43 mod 243, head 16 mod 27): the
staircase VERBATIM at every `s ≥ 1` — 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, …
IDENTICAL to the Mahler-six rider row `head4Row` (m = −1 lane). -/
def c7Row (s : Nat) : Nat := stairRow s

/-- **THE CORRECTED DEATH-ROW LAW** (A07-2, the F05 target): for BOTH pinned
classes and every generation `s ≥ 3`, the member's FIRST fire is EXACTLY the
parity staircase row.  Class-determined: row `p` of the generation-`s` member
needs core mod `3^(p−s)`, so membership mod `3^(2s+3)` covers `p = 3s+3`.
Receipts: s = 3..17 (a07_audit2.py, precision L = 4s+12 ⇒ rows ≤ 5s+12
class-exact, robustness L = 4s+20 identical); s = 18..20 (a29_omega_dispatch.py,
same protocol).  I30's s ≥ 3 receipts were under-precision artifacts
(L = s+5 class-determines only rows ≤ 2s+5; its qualitative "≈3s ± 2"
survives — sharpened to exact parity). -/
theorem parity_staircase_death_row (s core : Nat) (hs : 3 ≤ s)
    (h : (2 * Lam (2*s+3) * core + 7) % 3^(2*s+3) = 0 ∨
         (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0) :
    FirstFireAt (4^(3^s * core)) (stairRow s) := by sorry

/-- Death depth = approximation depth, UNBOUNDED in the generation index
(A07-3): the pinned classes' first-fire rows grow without bound (ratio → 3),
while the `K_J` lane's `J`-index is irrelevant — every `K_J` dies uniformly
at row 6 by the class kernel (`kj_class_kernel_fires`,
GSTClassKernelDispatch.lean). -/
theorem staircase_unbounded (B : Nat) :
    ∃ s core : Nat, 1 ≤ s ∧ B < c7Row s ∧
      (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0 ∧
      FirstFireAt (4^(3^s * core)) (c7Row s) := by sorry

/-! ## §5 Both pinned classes die, all generations -/

/-- **c4\* dies at `c4Row s`, every generation `s ≥ 1`** (rows 5, 10, then
the staircase).  Assembly: `pinned_die_row5` at s = 1; s = 2 receipt (row 10);
`s ≥ 3` by `parity_staircase_death_row`; cleanliness of the rows below
`f(s)`: the LTE prefix (rows `0..s` of `4^(3^s·core)` are 1, 0, …, 0), the
window+sheet band by `pins_survive_every_generation`, and the binomial-zone
rows `2s+3..f(s)−1` by the zone-2/zone-3 gate (A07's SHARP target: the kill
row sits on the zone boundary). -/
theorem pinned_classes_die (s core : Nat) (hs : 1 ≤ s)
    (h : (2 * Lam (2*s+3) * core + 7) % 3^(2*s+3) = 0) :
    FirstFireAt (4^(3^s * core)) (c4Row s) := by sorry

/-- **c7\* dies at `c7Row s`, every generation `s ≥ 1`** — the staircase
VERBATIM from s = 1: 6, 8, 12, 14, … (A07-2's table: law exact for c7* at
every s; only c4* carries the s = 1, 2 exceptions). -/
theorem pinned_classes_die' (s core : Nat) (hs : 1 ≤ s)
    (h : (2 * Lam (2*s+3) * core + 1) % 3^(2*s+3) = 0) :
    FirstFireAt (4^(3^s * core)) (c7Row s) := by sorry

/-- The `s = 1` receipt for c4*, EXACT: every class member fires FIRST at
row 5 — kernel `4^174 ≡ 496 [MOD 729]` (496 = 200101₃: rows 1, 0, 1, 0, 0
clean), 174 = 3·58, transported to the class mod 243 by
`omega_expcycle_period729` (this is `never_firing_fire_deepA` +
`pin_of_113`). -/
theorem pinned_die_row5 (core : Nat) (h : (2 * Lam 5 * core + 7) % 243 = 0) :
    FirstFireAt (4^(3*core)) 5 := by sorry

/-- The `s = 1` receipt for c7*, EXACT: every class member fires FIRST at
row 6 — kernel `4^129 ≡ 1495 [MOD 2187]` (1495: rows 1, 0, 1, 1, 0, 0 clean),
129 = 3·43 (`never_firing_fire_deepB` + `pin_of_113'`). -/
theorem pinned_die_row6 (core : Nat) (h : (2 * Lam 5 * core + 1) % 243 = 0) :
    FirstFireAt (4^(3*core)) 6 := by sorry

/-! ## §6 The dispatch, upgraded (A07's correction of I30) -/

/-- LANE CONVERGENCE (I26 ↔ A07): the pinned classes ARE the Mahler-six thin
solutions — `2·core·Λ = m`, so `∀ k ≥ 1, 3^k ∣ 2·core·c(k−1) − m` with
`c = lteCoeff` (the `ThinSolution` pinning system of
GSTSixExclusions.lean, `ρ_∞(m)` for the riders m = −7, −1; twin
statement for the −1 class).  Two lanes, one staircase: the rider exclusion
`fires_mm7_head1`/`fires_mm1_head4` and §5's `pinned_classes_die(_')` are
the same kill. -/
theorem pin_thin_solution (core : Nat)
    (h : ∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 7) % 3^L = 0) :
    ∀ k : Nat, 1 ≤ k → (3:ℤ)^k ∣ 2*(core:ℤ)*(lteCoeff (k-1)) + 7 := by sorry

/-- **THE UPGRADED DISPATCH** (A07's correction of I30's
`omega_tower_member_fires`, whose `∃ p ≤ 2s+3` is FALSE for the pinned
classes — c7* fires at NO row ≤ 2s+3, at any generation).  Trichotomy on the
trit sequence of `Λ·core`:
* a window-bad trit (`trit_j = 2`, first at j — j = 0 is the cut lane,
  `omega_cut_certificate`): the generation-j member's first fire is row
  `2j+1` (gen 1 handles j = 0 at row 2), in-band;
* a sheet-bad trit (`trit_j = 0`, first at j ≥ 2, window-clean below): the
  generation-(j−1) member's first fire is its sheet row `2j = 2s+2`, in-band;
* no bad trit: `core` IS one of the two pinned classes (`two_class_collapse`)
  — and then EVERY member dies at the staircase row (`pinned_classes_die`).
Assembled: EVERY three-free tower dies — in the dichotomy band `≤ 2s+2` at
the bad trit's own generation, or at the parity staircase.  (The pin
disjuncts are vacuous for natural cores once MahlerSharp lands: Λ ∉ Q — the
socket I30 names; until then the disjunction is the honest shape.) -/
theorem omega_lane_dispatch_exact (core : Nat) (hfree : ¬ 3 ∣ core) :
    (∃ s p : Nat, 1 ≤ s ∧ s + 1 ≤ p ∧ p ≤ 2*s + 2 ∧
       FirstFireAt (4^(3^s * core)) p)
    ∨ ((∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 7) % 3^L = 0) ∧
        ∀ s : Nat, 1 ≤ s → FirstFireAt (4^(3^s * core)) (c4Row s))
    ∨ ((∀ L : Nat, 1 ≤ L → (2 * Lam L * core + 1) % 3^L = 0) ∧
        ∀ s : Nat, 1 ≤ s → FirstFireAt (4^(3^s * core)) (c7Row s)) := by
  sorry

end GSTParityStaircase
