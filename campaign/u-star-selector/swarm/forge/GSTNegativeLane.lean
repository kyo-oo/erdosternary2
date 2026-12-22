import ErdosTernary2
import GSTShadowGap
import GSTShadowGapReceipt
import GSTShadowExhibited

/-!
# THE NEGATIVE LANE — anti-symmetry, the shared-death mirror, and the λ_L rider
(Operation 128, Wave F, file F07; sources: swarm/A11.md, swarm/A28.md,
swarm/I15-negative-lane.md)

`4` generates `1+3Z₃` at every scale, so the shadow predicate extends
from `ℕ` to all of `Z` for free: `4^(−m)` is the *inverse receipt* of
`4^m`, and every digit of `4^(−m)` is a plain Nat digit of a POSITIVE
power — `digit3Inv m p := digit3 (4^(negExp m p)) p` with
`negExp m p = 3^p − m % 3^p`.  The integer points of the 3-adic Cantor
set `E` have two tail types: eventually-0 (positives = THE WAR) and
eventually-2 (negatives = this lane).  Six laws:

* **ANTI-SYMMETRY, GENERAL** (`inverse_receipt_triviality`):
  `E ∩ E⁻¹ = {1}` — a GENERAL CANTOR FACT with a three-line proof, no
  induction: `u = 1 + 3^j·y`, `y ≡ 1 (mod 3)` ⟹ `u⁻¹ ≡ 1 − 3^j·y
  (mod 3^{j+1})` ⟹ `digit_j(u⁻¹) = 2` — the kill at row `v₃(u−1)`
  (`clean_unit_kill_row`).  A11 §2 census over ALL clean units at
  K = 12/13/14 (2048/4096/8192): clean units with clean inverse =
  EXACTLY `{1}` — `4` and `256` are clean, but `4⁻¹` and `256⁻¹` die
  at ROW 1.
* **THE GATE LAW** (`gate_law`): every nonzero integer point of `E` has
  lowest nonzero ternary digit ONE — `z/3^{v₃(z)} ≡ 1 (mod 3)` (A11 §3:
  both directions, all `m ≤ 10^7`, on both chains at once — ZERO
  failures; the gate kills exactly one of each ±m pair, at row
  `v₃(m)+1`).
* **THE OFFSET-1 LAW** (`offset_one_law`): the exact identity
  `4^(m−3^L) ≡ 4^m − 3^(L+1) (mod 3^(L+2))` — `4^m`'s row `L+1` drops
  by one, rows `0..L` untouched (A11 §4: 10,108 cases, three methods).
* **SHARED-DEATH** (`shared_death_law`): the mirror `3^L − m` dies WITH
  `m`, AT `m`'s OWN ROW `r` — mirrors carry `m`'s full digit prefix,
  clean OR dirty (A11 §5: 4520/4520 on `m ≤ 60`; A28 §2: fresh
  14,961/14,961 on random `m ≤ 10^6`; full trichotomy 16,215/16,215).
* **THE λ_L RIDER** (`lambda_L_rider`): the mirror certificate is
  TWO-SOURCED and TOTAL over all `m`: rows `0..L` are `4^m`'s own rows
  (SOURCE 1 alone), rows `L+1..2L+1` are `4^m`'s rows `L+1..2L+1` MINUS
  `λ_L · (4^m`'s rows `0..L)`, with `λ_L = (4^(3^L)−1)/3^(L+1) ≡ 1
  (mod 3)` FIXED BY `L` ALONE (SOURCE 2 is m-independent); rows
  `≥ 2L+2` add `λ_L², λ_L³, …` (A28: four equivalent forms 15,000/15,000,
  second-order 1,900/1,900, total 16,215/16,215; rider NECESSITY: 67.9%
  of 353,097 row-slots in `(L, 2L+1]` are NOT `4^m`'s own rows, 100% of
  pairs carry ≥ 1 mismatch — I15 §4's certificate "reading `4^m`'s digits
  in `(L, D_L]`" is NOT literal).
* **THE NEGATIVE LANE IS EMPTY** (`negative_lane_empty`):
  `E ∩ Z_{<0} = ∅` — the warm-up theorem (T*'s eventually-2 pumping duty
  on the SAME stabilized operator).  Receipts: the 10^7 census, both
  signs, windows 40 AND 72 — NO eternal survivor (the window-40
  transients m = 2555352 dies row 44, m = 9168435 dies row 50, both
  `t ≡ 2 mod 3` — any FIXED window admits survivors); the negative half
  is the DEEPER war (δ-climb 19→49 over `10³→10⁷` vs 20→41 positive):
  ν-mirroring is qualitative, not quantitative.

QUOTA TRICHOTOMY (A11 §5 corrected; A28 §2 executed): for `0 < m < 3^L`
the mirror is (i) SHARED-DEAD (m fires by row L — mirror at m's own
row), (ii) OFFSET-DEAD (m clean through L, row `L+1` zero ⟹ mirror
fires EXACTLY at `L+1`), or (iii) DEEP (row `L+1` nonzero ⟹ mirror
SURVIVES `L+1`) — `mirror_quota_trichotomy`, total over all m.  Budget
`C(m) = #deep mirrors = #nonzero rows of 4^m at valid scales`:
`C(0) = C(1) = 0`, `C(4) = 1` (spent on n = 77, `ρ₋(77) = 14`), and
min over `m ∈ [5,3000]` is 3 (at m = 5) — the budget (=1) is exceeded
exactly when `m ≥ 5`.

STATEMENTS ONLY (Operation 128 output contract).  Proofs = minor
calculations on the banked pieces named in each docstring:
`digit3`/`lteCoeff`/`pow4_three_power_lte_exact`/`lteCoeff_mod3_one`
(GSTFourPowerDirectResidue), `digit3_shift`/`digit3_mod_window`/
`pow4_mod_window_class`/`pow4_generator_surj` (GSTShadowGap),
`EternallyShadowed`/`eternally_shadowed_iff_no_digit_two`/
`THE_REMAINING_CONTENT` (GSTShadowGapReceipt), the below-8 kernel
(`shadow_zero`, `shadow_one`, `shadow_four`, `not_shadow_two`,
`not_shadow_three`: GSTShadowExhibited).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTNegativeLane

open GSTFourPowerDirectResidue (digit3)
open GSTShadowGap (digit3_mod_window pow4_mod_window_class pow4_generator_surj)
open GSTShadowGapReceipt

/-! ## §0 The Nat bridge — negative exponents as positive powers -/

/-- I15's `negExp`: the positive exponent representing `−m` at scale
`p` (the class of `−m mod 3^L` is `3^L − m % 3^L`). -/
def negExp (m p : Nat) : Nat := if m % 3 ^ p = 0 then 0 else 3 ^ p - m % 3 ^ p

/-- The negative-lane digit: row `p` of `4^(−m)` — a plain Nat digit of
a POSITIVE power of four. -/
def digit3Inv (m p : Nat) : Nat := digit3 (4 ^ negExp m p) p

/-- `−m` is a point of `E`: every digit of `4^(−m)` is zero or one. -/
def NegShadowed (m : Nat) : Prop := ∀ p : Nat, digit3Inv m p ≠ 2

/-- The shadow predicate on all of `Z`: eventually-0 tails (positives,
the war) and eventually-2 tails (negatives, this lane). -/
def intShadowed : Int → Prop
  | Int.ofNat m => EternallyShadowed m
  | Int.negSucc m => NegShadowed (m + 1)

/-- The mirror value: the canonical Nat representative of `4^(−n)` in
the `W+1`-row window (the `negExp` bridge) — the m-side of the
two-source certificate. -/
def mirrorVal (n W : Nat) : Nat := 4 ^ negExp n W % 3 ^ (W + 1)

/-- **THE SECOND SOURCE** (A28: the λ_L table is built ONCE per scale
`L ≤ 42` and reused for every m at that scale — m-independent).  This is
the banked `lteCoeff L`: `pow4_three_power_lte_exact` gives
`4^(3^L) = 1 + 3^(L+1) · lteCoeff L` exactly, and `lteCoeff_mod3_one`
gives `λ_L ≡ 1 (mod 3)` for every L. -/
def lambdaL (L : Nat) : Nat := (4 ^ (3 ^ L) - 1) / 3 ^ (L + 1)

/-- **THE INVERSE RECEIPT** (I15 thm 1; A11 §4: 10^4 random + all
`m < 3000`, `p < 8`: ALL = 1): `4^(negExp m p) · 4^m ≡ 1 (mod 3^(p+1))`
— the negative lane is Nat-definable, no `Z₃` needed (route:
`negExp m p + m = 3^p + 3^p·k`, then the LTE receipt
`4^(3^p) = 1 + 3^(p+1)·λ_p`). -/
theorem negExp_inverse_receipt (m p : Nat) (hm : 0 < m % 3 ^ p) :
    (4 ^ negExp m p * 4 ^ m) % 3 ^ (p + 1) = 1 := by sorry

/-! ## §1 Anti-symmetry — `E ∩ E⁻¹ = {1}` (the general Cantor fact) -/

/-- **THE KILL-ROW LAW** (A11 §2: verified on ALL nontrivial clean
units — 2047/4095/8191 at K = 12/13/14).  The three-line kill, no
induction: `u = 1 + 3^j·y` with `y ≡ 1 (mod 3)` ⟹
`(1+3^j·y)(1−3^j·y) = 1 − 3^{2j}·y² ≡ 1 (mod 3^{j+1})` ⟹
`u⁻¹ ≡ 1 − 3^j·y (mod 3^{j+1})` ⟹ `digit_j(u⁻¹) = −y ≡ 2`.
(`j = v₃(u−1)`; the hypothesis `y ≡ 1 (mod 3)` IS the clean-digit-at-
row-`j` condition — A11 next-action 3 replaces I15's induction with
this kill at row `v₃(4^m − 1)`.) -/
theorem clean_unit_kill_row (K u w j y : Nat)
    (hjy : u = 1 + 3 ^ j * y) (hy : y % 3 = 1) (hjK : j < K)
    (hinv : u * w % 3 ^ K = 1) :
    digit3 w j = 2 := by sorry

/-- **E ∩ E⁻¹ = {1}** (A11 §2: exhaustive census over ALL clean units,
K = 12/13/14 — 2048/4096/8192 units, both directions).  A clean unit
(all ternary digits in `{0,1}`, digit zero = one) whose window-inverse
is also clean is EXACTLY `1`, nothing else (`4` and `256` are clean,
but `4⁻¹`, `256⁻¹` die at ROW 1).  Proof: `u ≠ 1` forces
`u − 1 = 3^j·y` with `y ≡ 1 (mod 3)` and `j < K` (the bound `u < 3^K`
is what caps the valuation), then `clean_unit_kill_row` contradicts
`hclean'`. -/
theorem inverse_receipt_triviality (K u w : Nat)
    (hu : u < 3 ^ K) (hunit : u % 3 = 1)
    (hclean : ∀ p : Nat, p < K → digit3 u p ≠ 2)
    (hinv : u * w % 3 ^ K = 1)
    (hclean' : ∀ p : Nat, p < K → digit3 w p ≠ 2) :
    u = 1 := by sorry

/-- I15's `inverse_receipt_triviality`, the `4^m`-specialization
(`E ∩ Z` is asymmetric: no `m ≥ 1` has both halves clean).  Route:
`inverse_receipt_triviality` at every scale `K` on
`u = 4^m % 3^K` with `w = 4^(negExp m (K−1))`, then `4^m ≡ 1
(mod 3^K)` for all `K` forces `m = 0`. -/
theorem inverse_receipt_triviality_four_power (m : Nat)
    (hpos : ∀ p : Nat, digit3 (4 ^ m) p ≠ 2) (hneg : NegShadowed m) :
    m = 0 := by sorry

/-! ## §2 The gate — lowest nonzero ternary digit ONE -/

/-- GATE KILL, positive lane (LTE): `m = 3^a·t`, `t ≡ 2 (mod 3)` ⟹
`4^m` fires at row `a+1` — binomial on
`4^m = (1 + 3^(a+1)·λ_a)^t`, row `a+1` reads `t·λ_a ≡ t ≡ 2`. -/
theorem gate_kill_pos (a t : Nat) (ht : t % 3 = 2) :
    digit3 (4 ^ (3 ^ a * t)) (a + 1) = 2 := by sorry

/-- GATE KILL, negative lane (LTE): `m = 3^a·t`, `t ≡ 1 (mod 3)` ⟹
`4^(−m)` fires at row `a+1` — the mirrored binomial reads
`−t·λ_a ≡ 2` (the mirror exponent at window `a+1` is `2·3^a`). -/
theorem gate_kill_neg (a t : Nat) (ht : t % 3 = 1) :
    digit3Inv (3 ^ a * t) (a + 1) = 2 := by sorry

/-- `lane_gates_antisymmetric` (A11 §3: exhaustive, `m ≤ 10^7`): the
gate kills EXACTLY ONE of each ±m pair, at row `v₃(m)+1` — a shadow of
either lane forces its `t`-class (`min(ρ⁺, ρ₋) = v₃(m)+1`). -/
theorem lane_gates_antisymmetric (m : Nat) (hm : m ≠ 0) :
    ((∀ p : Nat, digit3 (4 ^ m) p ≠ 2) → ∃ a t : Nat, m = 3 ^ a * t ∧ t % 3 = 1) ∧
      (NegShadowed m → ∃ a t : Nat, m = 3 ^ a * t ∧ t % 3 = 2) := by sorry

/-- **THE GATE LAW** (A11 §3: 0 failures, both directions, all
`m ≤ 10^7`): every NONZERO integer point of `E` has lowest nonzero
ternary digit ONE — `z / 3^{v₃(z)} ≡ 1 (mod 3)`.  Positive points read
`t ≡ 1`; negative points `z = −m` read `t(m) ≡ 2`, i.e. `−t ≡ 1` — one
law, both signs (route: `lane_gates_antisymmetric` on the two `Int`
cases). -/
theorem gate_law (z : Int) (hz : z ≠ 0) (hE : intShadowed z) :
    ∃ (a : Nat) (t : Int), z = (3 : Int) ^ a * t ∧ (3 : Int) ∣ t - 1 := by sorry

/-! ## §3 The offset-1 law — the exact residue identity -/

/-- **THE OFFSET-1 LAW** (A11 §4: 10,108 cases — 10^4 random
`(m, L ∈ [1,20])` + edges + full sweeps `L ≤ 3`; three methods,
pow-inverse ∥ positive-exponent rep ∥ structural, 0 fails).  For
`0 < m < 3^L` the mirror exponent `negExp (3^L − m) (L+1) =
m − 3^L + 3^(L+1)` represents the integer `m − 3^L`, and the EXACT
identity holds: `4^(m−3^L) ≡ 4^m − 3^(L+1) (mod 3^(L+2))` — row `L+1`
drops by one, rows `0..L` untouched (route: multiply by
`4^(3^L) = 1 + 3^(L+1)·λ_L` with `λ_L ≡ 1`, `4^(−n) ≡ 1 (mod 3)`). -/
theorem offset_one_law (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    (3 : Int) ^ (L + 2) ∣ Int.ofNat (4 ^ negExp (3 ^ L - m) (L + 1))
      - (Int.ofNat (4 ^ m) - Int.ofNat (3 ^ (L + 1))) := by sorry

/-- I15's `offset_one_reflection`, the digit form: the mirror's row
`L+1` is `4^m`'s row `L+1` MINUS ONE (`d ↦ (d+2) % 3`), all three
digit classes of `4^m` exercised (A11: 0/1/2 = 3633/3492/2983). -/
theorem offset_one_reflection (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    digit3Inv (3 ^ L - m) (L + 1) = (digit3 (4 ^ m) (L + 1) + 2) % 3 := by sorry

/-! ## §4 Shared death — the mirror dies at m's own row -/

/-- The shared prefix (I15 `shadow_mirror_prefix`; A11 §4: 0 fails,
independent inverse method): rows `0..L` of the mirror
`4^(−(3^L−m))` ARE `4^m`'s rows `0..L` — the mirror carries `m`'s full
digit prefix, CLEAN OR DIRTY (route: `negExp (3^L−m) p = m % 3^p`, then
`pow4_mod_window_class`). -/
theorem shadow_mirror_prefix (m L : Nat) (hml : m < 3 ^ L) :
    ∀ p : Nat, p ≤ L → digit3Inv (3 ^ L - m) p = digit3 (4 ^ m) p := by sorry

/-- **THE SHARED-DEATH LAW** (A11 §5(i): 4520/4520 on `m ≤ 60`,
`L ≤ 12`; A28 §2: fresh 14,961/14,961 on random `m ≤ 10^6`, own rows
1..22, 19 distinct values, ZERO mismatches).  If `4^m` first fires at
its OWN row `r ≤ L`, the mirror `3^L − m` fires at the SAME row `r` —
the mirror dies WITH `m`, at `m`'s own row (route:
`shadow_mirror_prefix` at rows `≤ r`). -/
theorem shared_death_law (L m r : Nat) (hm : 0 < m) (hml : m < 3 ^ L) (hr : r ≤ L)
    (hfire : digit3 (4 ^ m) r = 2)
    (hfirst : ∀ q : Nat, q < r → digit3 (4 ^ m) q ≠ 2) :
    digit3Inv (3 ^ L - m) r = 2 ∧
      ∀ q : Nat, q < r → digit3Inv (3 ^ L - m) q ≠ 2 := by sorry

/-! ## §5 The λ_L rider — the two-source certificate, total over all m -/

/-- **THE λ_L RIDER** (A28 §1: four equivalent forms, 15,000/15,000
random pairs `m ∈ [5,10^6]`, 3 scales each; anchor `m = 4, L = 4`:
`n = 77`, `λ_4 ≡ 33955 (mod 3^10)`, `ρ₋(77) = 14`; `256`'s rows 6..15
are all 0 while `4^(−77)`'s are `[0,1,1,1,1,0,1,1,2,0]` — the precision
gap).  The mirror's digit word is TWO-SOURCED and TOTAL over all
`0 < m < 3^L` (no clean-prefix hypothesis — mirrors inherit `m`'s dirt):

* `λ_L ≡ 1 (mod 3)`, FIXED BY `L` ALONE (source 2 is m-independent);
* SOURCE 1: rows `0..L` of the mirror are `4^m`'s rows `0..L`;
* SOURCES 1+2: rows `L+1..2L+1` are `4^m`'s rows `L+1..2L+1` MINUS
  `λ_L · (4^m`'s rows `0..L)`;
* multiplicative form: `4^(−n) · 4^(3^L) ≡ 4^m (mod 3^(2L+2))`;
* geometric form: `4^(−n) ≡ 4^m · (1 − 3^(L+1)·λ_L) (mod 3^(2L+2))`.

RIDER NECESSITY (A28: 67.9% of 353,097 row-slots in `(L, 2L+1]` are
NOT `4^m`'s own rows; 100% of pairs — and 100% of deep pairs — carry
≥ 1 mismatch): any grammar certificate must read BOTH sources. -/
theorem lambda_L_rider (L m : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    lambdaL L % 3 = 1 ∧
    mirrorVal (3 ^ L - m) (2 * L + 1) % 3 ^ (L + 1) = 4 ^ m % 3 ^ (L + 1) ∧
    (3 : Int) ^ (L + 1) ∣
      Int.ofNat (mirrorVal (3 ^ L - m) (2 * L + 1) / 3 ^ (L + 1) % 3 ^ (L + 1))
      - (Int.ofNat (4 ^ m / 3 ^ (L + 1) % 3 ^ (L + 1))
          - Int.ofNat (lambdaL L) * Int.ofNat (4 ^ m % 3 ^ (L + 1))) ∧
    mirrorVal (3 ^ L - m) (2 * L + 1) * 4 ^ (3 ^ L) % 3 ^ (2 * L + 2)
      = 4 ^ m % 3 ^ (2 * L + 2) ∧
    mirrorVal (3 ^ L - m) (2 * L + 1)
      = (4 ^ m % 3 ^ (2 * L + 2) + 3 ^ (2 * L + 2)
          - 3 ^ (L + 1) * ((4 ^ m * lambdaL L) % 3 ^ (L + 1))) % 3 ^ (2 * L + 2) := by
  sorry

/-- **THE RIDER'S SECOND ORDER** (A28 §1: 1,500/1,500 + stratified
400/400; the `m = 4, L = 4` reconstruction `(1 + 3^5·λ_4)⁻¹` matches
rows `0..12`, first divergence row 7).  Through window `3L+3` the
mirror reads the two-term geometric
`A − 3^(L+1)·A·λ_L + 3^(2L+2)·A·λ_L²` — rows `≥ 2L+2` genuinely need
the second source SQUARED. -/
theorem lambda_L_rider_second_order (L m : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    (3 : Int) ^ (3 * L + 3) ∣
      Int.ofNat (mirrorVal (3 ^ L - m) (3 * L + 2)) - Int.ofNat (4 ^ m)
      + (3 : Int) ^ (L + 1) * Int.ofNat (4 ^ m * lambdaL L % 3 ^ (2 * L + 2))
      - (3 : Int) ^ (2 * L + 2)
        * Int.ofNat (4 ^ m * ((lambdaL L * lambdaL L) % 3 ^ (L + 1)) % 3 ^ (L + 1)) := by
  sorry

/-! ## §6 The trichotomy, the empty lane, and the crown -/

/-- **THE QUOTA TRICHOTOMY** (A11 §5, CORRECTED — I15's
"deep ⟺ digit_{L+1} ≠ 0" is the SHADOW case only; read literally for
general m it FAILS 1405/4562, because mirrors inherit `m`'s dirt.  A11:
18,226/18,226 on `m ∈ [5,3000]`, `L ≤ 12`; A28: 16,215/16,215 pairs —
SHARED 14,961, OFFSET 12 + 409, DEEP 27 + 806).  For every
`0 < m < 3^L` EXACTLY ONE of:

* (i) SHARED DEATH — `4^m` fires at its own row `r ≤ L`, mirror at the
  same row `r` (`shared_death_law`);
* (ii) OFFSET DEATH — `4^m` clean through L, row `L+1` zero ⟹ mirror
  fires EXACTLY at `L+1` (`offset_one_reflection`: row `0 ↦ 2`);
* (iii) DEEP — `4^m` clean through L, row `L+1` nonzero ⟹ mirror
  SURVIVES `L+1` (rows `1, 2 ↦ 0, 1`).

Total over all m: the grammar needs no clean-prefix hypothesis.  Budget
`C(m) = #deep mirrors = #nonzero rows of 4^m at valid scales`:
`C(0) = C(1) = 0`, `C(4) = 1` (spent on n = 77), `min C = 3` over
`m ∈ [5,3000]` (at m = 5); NO `m ≥ 5` has `C ≤ 1` — the budget (=1) is
exceeded exactly when `m ≥ 5`. -/
theorem mirror_quota_trichotomy (m L : Nat) (hm : 0 < m) (hml : m < 3 ^ L) :
    (∃ r : Nat, r ≤ L ∧ digit3 (4 ^ m) r = 2 ∧ (∀ q : Nat, q < r → digit3 (4 ^ m) q ≠ 2)
        ∧ digit3Inv (3 ^ L - m) r = 2 ∧ (∀ q : Nat, q < r → digit3Inv (3 ^ L - m) q ≠ 2))
    ∨ ((∀ q : Nat, q ≤ L → digit3 (4 ^ m) q ≠ 2) ∧
        ((digit3 (4 ^ m) (L + 1) = 0 ∧ (∀ q : Nat, q ≤ L → digit3Inv (3 ^ L - m) q ≠ 2)
            ∧ digit3Inv (3 ^ L - m) (L + 1) = 2)
        ∨ (digit3 (4 ^ m) (L + 1) ≠ 0 ∧ (∀ q : Nat, q ≤ L + 1 → digit3Inv (3 ^ L - m) q ≠ 2)))) := by
  sorry

/-- **THE NEGATIVE LANE IS EMPTY** — `E ∩ Z_{<0} = ∅`, the TARGET
warm-up theorem (T*'s eventually-2 tail rejection on the same stabilized
operator; I15 §CROWN).  Receipts (A11 §1: 10^7 census, both signs,
three-way verification — pow-inverse ∥ extended-Euclid ∥ Hensel ∥
negExp rep): NO eternal survivor — nothing survives window 72 for
`|m| ≤ 10^7`; the two window-40 transients (m = 2555352 dies row 44,
m = 9168435 dies row 50, both `t ≡ 2 mod 3`) show any FIXED window
admits survivors — the window must scale with m (the two-lane δ-climb
is genuinely unbounded: δ = 49 @10⁷).  The negative half is the DEEPER
war; ν-reflection confirmed as same-war, different-records. -/
theorem negative_lane_empty : ∀ m : Nat, 0 < m → ∃ p : Nat, digit3Inv m p = 2 := by
  sorry

/-- **THE ALL-INTEGER CLASSIFICATION** (I15 §CROWN): positive war won
(`hpos`, exactly `THE_REMAINING_CONTENT`'s premise) + negative lane
empty (`hneg` = `negative_lane_empty`) ⟺ the integer points of `E` are
exactly `{0, 1, 4}`.  The small positives `m = 2, 3` are the banked
paid non-shadows (`16 = 121₃`, `64 = 2101₃`: `not_shadow_two`,
`not_shadow_three`); `1, 4, 256` are clean (`shadow_zero`,
`shadow_one`, `shadow_four`).  The negative half is free-standing; the
positive restriction is the war. -/
theorem all_integer_lane_classification
    (hpos : ∀ m : Nat, 5 ≤ m → ∃ p : Nat, digit3 (4 ^ m) p = 2)
    (hneg : ∀ m : Nat, 0 < m → ∃ p : Nat, digit3Inv m p = 2) :
    ∀ z : Int, intShadowed z ↔ z = 0 ∨ z = 1 ∨ z = 4 := by
  sorry

end GSTNegativeLane
