import ErdosTernary2
import GSTCanonicalTailLTE
import GSTNavigationUnitTail
import GSTFourPowerDirectResidue
import GSTShadowGapReceipt

/-!
# THE u* SPINE — the u* machinery of the I29 reduction, statements only

`u* = log 4 / 3` enters the campaign through the banked LTE stream
`4^(3^L) = 1 + 3^(L+1) * lteCoeff L` (`pow4_three_power_lte_exact`):
the coefficients STABILIZE — each cube lift preserves the residue mod
`3^(s+1)` (`lteCoeff_step_mod`, GSTNavigationUnitTail:36) — so they
define one 3-adic integer `u* = lim lteCoeff L` with digits
`1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, …₃` (I14-data `digits60`;
A25's two-method match, `u_80 ≡ u_100 [MOD 3^81]`), and
`u* ≡ 664 [MOD 2187]` once stabilized (A3).  This file is the u*
lane's spine — every object the reduction needs, as statements:

* **THE DIGIT STREAM** (Section 1): `uStarDigit` — the digits of the
  stabilized `lteCoeff` sequence; `uStarMod` — the level-truncated
  value `u* mod 3^n` as an explicit natural number via `lteCoeff n`,
  coherent as an inverse system.
* **THE u*-MULTIPLE READ** (Section 2): `uStarMulDigit` — digit `i` of
  `n * u*`, level-independent (`u* ≡ lteCoeff i [MOD 3^(i+1)]`).
* **THE ANCHOR DECOMPOSITION** (Section 3): every `m ≥ 5` writes
  `m = c + 3^k * j` with the anchor `c ∈ {0, 1, 4}` the deepest
  COVERED paid point — `c = 4` when `v₃ (m − 4) ≥ deg 4 = 5`, else
  `c = 1` when `v₃ (m − 1) ≥ deg 1 = 1` (the covered fallback), else
  `c = 0` — with `k = v₃ (m − c) ≥ deg c`, `3 ∤ j`, unique among
  covered anchors (I29 T5, repaired V02: the raw maximizer is UNPAID
  on the seam `m ≡ 4 [MOD 9]`, `v₃ (m − 4) < 5` — 21,398 m < 2·10⁵,
  first 13; V02-T5-REPAIR.md).
* **THE SPINE WINDOW** (Section 4): `spine_window_read` — rows
  `k+1 .. 2k+1` of `4^(c + 3^k * j)` are a CARRY-FREE read of digits
  `0..k` of the u*-multiple `j * 4^c * u*` (A25: **500/500**, the
  full window; I29 spine receipt 6042/6042); and `spine_break_law` —
  the FIRST mismatch with the u*-multiple read is exactly at row
  `2k + 2 + 2 * v₃ j` (A25: **500/500 + 200/200 stress with
  `v₃ j ∈ 1..8`**), the second-order boundary term
  `digit_0 (4^c * j² * u*² / 2)` firing at `2k+2` for `3 ∤ j`
  (**797/797**), delayed two rows per factor of three.
* **THE REDUCTION** (Section 5): `shadow_iff_ustar_stream_clean` —
  `m` is eternally shadowed exactly when the u*-lane stream read of
  `m` is clean at every row.  The stream is the all-order identity
  `4^m = 4^c * exp₃ (3^(k+1) * j * u*)` — **2996/2996 at N = 26 AND
  N = 34**, 325/325 on the deep family `k ≤ 12` — so the rows of
  `4^m` ARE the rows of the corrected u* stream; `uStarStream m` is
  the full stream predicate, and the socket the u*-lane war (I19)
  plugs into.

STATEMENTS ONLY (Operation 128, Wave F FORGER, seat F01).  Every
proof body is a `sorry` placeholder under a TODO receipt note; no
statement contains `sorry`.  Proofs are minor calculations on the
banked pieces named in each docstring (`GSTCanonicalTailLTE`,
`GSTNavigationUnitTail`, `GSTFourPowerDirectResidue`,
`GSTShadowGapReceipt`).  The `ℤ_[3]` lift (`uStar : ℤ_[3]`,
`uStar_eq_lteCoeff`, `exp3`, I29 T8 `power_is_exp_ustar` — the
engine behind Section 5) is deferred to the landing amendment: build
once in this namespace, share with selector/automaton/socket.
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 1000000

namespace GSTUSTARSpine

open GSTFourPowerDirectResidue (digit3 lteCoeff)
open GSTShadowGapReceipt (EternallyShadowed)

/-! ## Section 1 — the digit stream: `u*` from the stabilized LTE coefficients -/

/-- **`u*` DIGIT `n`.**  The `n`-th ternary digit of `u* = log 4 / 3`,
read off the banked LTE stream: by cube-lift stabilization
(`lteCoeff (s+1) ≡ lteCoeff s [MOD 3^(s+1)]`, `lteCoeff_step_mod`),
digit `n` of `lteCoeff L` is the same for every `L ≥ n`, so the
level-`n` coefficient itself is the canonical read.  Digits:
`1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, …₃`. -/
def uStarDigit (n : Nat) : Nat := digit3 (lteCoeff n) n

/-- Every `u*` digit is a ternary digit. -/
theorem uStarDigit_lt (n : Nat) : uStarDigit n < 3 := by
  sorry -- TODO(Wave-F): `unfold uStarDigit digit3; exact Nat.mod_lt _ (by norm_num)`.

/-- **`u*` MOD `3^n`, EXPLICIT.**  The level-`n` truncation of the
stream as a natural number: the low `n` digits of `lteCoeff n`, all
of them stabilized — `uStarMod n < 3^n`, its digits are `uStarDigit i`
for `i < n`, and the truncations cohere (`uStarMod_coherent`).
Stabilized receipts: `uStarMod 4 = 16` (`u* ≡ 16 [MOD 81]`),
`uStarMod 5 = 178` (`lteCoeff_mod243`, GSTNavigationUnitTail:60),
`uStarMod 7 = 664` (`u* ≡ 664 [MOD 2187]`, A3). -/
def uStarMod (n : Nat) : Nat := lteCoeff n % 3^n

/-- The truncation is a true level-`n` object: `uStarMod n < 3^n`. -/
theorem uStarMod_lt (n : Nat) : uStarMod n < 3^n := by
  sorry -- TODO(Wave-F): `Nat.mod_lt` with `0 < 3^n`.

/-- **THE STABILIZED READ (A3 `u_star_stabilizes`).**  Every level
reads the SAME stream: digit `n` of `lteCoeff L` is `uStarDigit n`
whenever `n ≤ L` — the digits of the stabilized `lteCoeff` sequence
ARE the digits of `u*`. -/
theorem lteCoeff_digits_stabilize (L : Nat) :
    ∀ n ≤ L, digit3 (lteCoeff L) n = uStarDigit n := by
  sorry -- TODO(Wave-F): induction on `L` with banked `lteCoeff_step_mod`
        -- (GSTNavigationUnitTail:36): the step preserves digits `< L+1`.

/-- The truncation carries exactly the first `n` stream digits. -/
theorem uStarMod_digits (n : Nat) :
    ∀ i < n, digit3 (uStarMod n) i = uStarDigit i := by
  sorry -- TODO(Wave-F): `uStarMod n = lteCoeff n % 3^n` keeps digits `< n`;
        -- then `lteCoeff_digits_stabilize` at `L := n`.

/-- **THE STREAM COHERENCE.**  The truncations form one inverse
system: `uStarMod (n+1)` reduces to `uStarMod n` mod `3^n` — `uStarMod`
is the natural-number avatar of the 3-adic `u* = lim lteCoeff L`. -/
theorem uStarMod_coherent (n : Nat) : uStarMod (n+1) % 3^n = uStarMod n := by
  sorry -- TODO(Wave-F): `lteCoeff_step_mod` + `Nat.mod_mod_of_dvd`.

/-! ## Section 2 — the u*-multiple read: digits of `n * u*` -/

/-- **DIGIT `i` OF THE u*-MULTIPLE `n * u*`** (A4's read, I17's
`uRead`).  The level-`i` read `digit i (n * lteCoeff i)`: since
`u* ≡ lteCoeff i [MOD 3^(i+1)]`, digit `i` of `n * u*` is digit `i`
of `n * lteCoeff i`, and the level is irrelevant
(`uStarMulDigit_level`).  This is the read the spine window runs on
(Section 4), the read the T* kernel `d1` runs on, and the read the
drop law's ρ measures. -/
def uStarMulDigit (n i : Nat) : Nat := digit3 (n * lteCoeff i) i

/-- **LEVEL INDEPENDENCE.**  Every level `L ≥ i` reads the same digit
of `n * u*`: the u*-multiple read is a function of the position only. -/
theorem uStarMulDigit_level (n i L : Nat) (h : i ≤ L) :
    digit3 (n * lteCoeff L) i = uStarMulDigit n i := by
  sorry -- TODO(Wave-F): `lteCoeff L ≡ lteCoeff i [MOD 3^(i+1)]` (a chain of
        -- `lteCoeff_step_mod`), then digit transport under `Nat.mul_mod`.

/-! ## Section 3 — the anchor decomposition: every `m ≥ 5` is `c + 3^k * j` -/

/-- **THE PAID SCALE of the anchor `c`** (I14/I29 conventions): `deg c`
is the least `d` with `4^c < 3^(d+1)` on the anchor set — `deg 0 = 0`
(`1 < 3`), `deg 1 = 1` (`4 < 9`), `deg 4 = 5` (`256 < 729 = 3^6`, and
`3^5 = 243 < 256`).  The catch-all arm is never read: `deg` is only
evaluated on `c ∈ {0, 1, 4}`. -/
def deg : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 5

/-- **THE `deg` SPEC.**  On the anchor set, `deg c` is exactly the
least scale above `4^c`. -/
theorem deg_spec (c : Nat) (hc : c ∈ ({0, 1, 4} : Set Nat)) :
    4^c < 3^(deg c + 1) ∧ ∀ d : Nat, 4^c < 3^(d+1) → deg c ≤ d := by
  sorry -- TODO(Wave-F): three decidable cases (`rcases` on `hc`, then
        -- `decide`).

/-- **THE COVERED ANCHOR DECOMPOSITION (I29 T5 existence, V02 repair).**
Every `m ≥ 5` writes `m = c + 3^k * j` with the anchor `c ∈ {0, 1, 4}`
chosen by the three-way COVERED priority — `c = 4` when `v₃ (m − 4) ≥
deg 4 = 5`, else `c = 1` when `v₃ (m − 1) ≥ deg 1 = 1` (the covered
fallback), else `c = 0` (the universal stratum: `deg 0 = 0`) — with
`k = v₃ (m − c) ≥ deg c` and `3 ∤ j`.  The spine window of `4^m` then
runs on the u*-multiple `j * 4^c * u*` (Section 4).  The bare argmax
of `v₃ (m − c)` is NOT the anchor on the seam `m ≡ 4 [MOD 9]` with
`v₃ (m − 4) < 5` (21,398 m < 2·10⁵, first `m = 13`): there it is
`c = 4`, UNPAID, and the fallback `c = 1` applies — `v₃ (m − 1) = 1 =
deg 1` exactly, `j = (m − 1) / 3` 3-free (V02-T5-REPAIR.md). -/
theorem covered_anchor_decomposition (m : Nat) (hm : 5 ≤ m) :
    ∃ c k j : Nat, c ∈ ({0, 1, 4} : Set Nat) ∧ m = c + 3^k * j ∧
      k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0 ∧
      ((deg 4 ≤ v3 (m - 4) ∧ c = 4) ∨
       (v3 (m - 4) < deg 4 ∧ deg 1 ≤ v3 (m - 1) ∧ c = 1) ∨
       (v3 (m - 4) < deg 4 ∧ v3 (m - 1) < deg 1 ∧ c = 0)) := by
  sorry -- TODO(Wave-F): the three covered arms of the V02 repair:
        -- `c = 4` when `v₃ (m−4) ≥ 5`, else `c = 1` when `m ≡ 1 [MOD 3]`,
        -- else `c = 0`; each arm by `Nat.div_add_mod` with
        -- `j := (m − c) / 3^k`.

/-- **THE COVERED ANCHOR, UNIQUE (I29 T5, repaired V02).**  The deepest
paid point among `{0, 1, 4}` is single, READ ON THE COVERED STRATA:
the maximum of `v₃ (m − c)` over the covered anchors
`deg c ≤ v₃ (m − c)` is attained exactly once.  Ties among covered
anchors are impossible — a tie `v₃ (m − c) = v₃ (m − c') = t` at
covered `c ≠ c'` forces `3^t ∣ c − c'` with `t ≤ v₃ (c − c') ≤ 1`;
both covered at `t = 1` needs `{c, c'} = {1, 4}`, i.e.
`5 ≤ v₃ (m − 4) > 1 = v₃ (m − 1)` — not a tie; and at `t = 0`
(`m ≡ 2 [MOD 3]`) only `c = 0` clears its `deg`.  The ORIGINAL
statement maximized over ALL anchors — FALSE on the seam
`m ≡ 4 [MOD 9]`, `v₃ (m − 4) < 5`, where the raw argmax `c = 4` is
unpaid and NO anchor is covered AND maximal (21,398 counterexamples
below `2·10^5`, first `m = 13`; V02-T5-REPAIR.md). -/
theorem covered_anchor_unique (m : Nat) (hm : 5 ≤ m) :
    ∃! c : Nat, c ∈ ({0, 1, 4} : Set Nat) ∧ deg c ≤ v3 (m - c) ∧
      ∀ c' ∈ ({0, 1, 4} : Set Nat), deg c' ≤ v3 (m - c') →
        v3 (m - c') ≤ v3 (m - c) := by
  sorry -- TODO(Wave-F): the covered tie analysis of the doc comment;
        -- the witness is `anchorOf m` in all three arms (see
        -- `anchorOf_deepest_covered`): seam arm `m ≡ 4 [MOD 9]`,
        -- `v₃ (m − 4) < 5` — there `v₃ (m − 1) = 1` strictly beats
        -- `v₃ m = 0` and `c = 4` is uncovered; off the seam the
        -- strict-dominance blocks (a covered tie forces `3^t ∣ c − c'`).

/-- **THE COMPUTABLE ANCHOR.**  Longest paid-prefix match on the input
head: `c = 4` when `v₃ (m − 4) ≥ deg 4`, else `c = 1` when
`v₃ (m − 1) ≥ deg 1` — the COVERED FALLBACK of the V02 repair: every
seam `m ≡ 4 [MOD 9]` with `v₃ (m − 4) < 5` lands here
(`v₃ (m − 1) = 1 = deg 1`, `j = (m − 1) / 3` 3-free) — else `c = 0`
(universal).  By `anchorOf_deepest_covered` this is THE deepest
covered anchor. -/
def anchorOf (m : Nat) : Nat :=
  if deg 4 ≤ v3 (m - 4) then 4
  else if deg 1 ≤ v3 (m - 1) then 1
  else 0

/-- **THE SELECTOR REALIZES THE COVERED UNIQUENESS (V02 repair).**
`anchorOf` — the three-way covered priority — IS the deepest covered
anchor: it lands in the anchor set, clears its `deg`, and dominates
every covered rival.  On the seam `m ≡ 4 [MOD 9]` with `v₃ (m − 4) < 5`
this is the covered FALLBACK: `anchorOf m = 1`, `k = v₃ (m − 1) = 1`,
`j = (m − 1) / 3` 3-free (verified on [5, 2·10⁵): 199,995/199,995,
zero exceptions; V02-T5-REPAIR.md). -/
theorem anchorOf_deepest_covered (m : Nat) (hm : 5 ≤ m) :
    anchorOf m ∈ ({0, 1, 4} : Set Nat) ∧
      deg (anchorOf m) ≤ v3 (m - anchorOf m) ∧
      ∀ c' ∈ ({0, 1, 4} : Set Nat), deg c' ≤ v3 (m - c') →
        v3 (m - c') ≤ v3 (m - anchorOf m) := by
  sorry -- TODO(Wave-F): unfold the if-chain; the three arms of the
        -- covered priority (seam arm: `v₃ (m − 4) < 5` with
        -- `m ≡ 4 [MOD 9]` forces `v₃ (m − 1) = 1` and `v₃ m = 0`).

/-- **THE SELECTOR SPEC.**  `anchorOf` lands in the anchor set, clears
its `deg`, and exhibits the decomposition's `j` with `3 ∤ j`. -/
theorem anchorOf_spec (m : Nat) (hm : 5 ≤ m) :
    anchorOf m ∈ ({0, 1, 4} : Set Nat) ∧ deg (anchorOf m) ≤ v3 (m - anchorOf m) ∧
      ∃ j : Nat, m = anchorOf m + 3^(v3 (m - anchorOf m)) * j ∧ j % 3 ≠ 0 := by
  sorry -- TODO(Wave-F): unfold the if-chain; the three arms of
        -- `anchorOf_deepest_covered` (V02 repair).

/-! ## Section 4 — the spine window and the break: A25's law -/

/-- **THE SPINE-WINDOW LAW (A25, 500/500; I29 T7 `spine_rows_ustar`,
spine receipt 6042/6042).**  Rows `k+1 .. 2k+1` of `4^(c + 3^k * j)`
are a CARRY-FREE read of digits `0..k` of the u*-multiple
`j * 4^c * u*` (`V_c = 4^c * u*`): no mod-`3^` correction, no
condition beyond the paid head `4^c < 3^(k+1)` and `3 ∤ j`,
`k`-independent.  A25: the FULL window `[k+1, 2k+1]` holds — the
conservative level bound was `[k+1, 2k−5]`. -/
theorem spine_window_read (c k j : Nat) (h : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) :
    ∀ i ≤ k, digit3 (4^(c + 3^k * j)) (k + 1 + i) = uStarMulDigit (j * 4^c) i := by
  sorry -- TODO(Wave-F): binomial head peel + `pow4_three_power_lte_exact`:
        -- `4^(c+3^k*j) = 4^c + 3^(k+1) * (j * 4^c * u*) + O(3^(2k+2))` — the
        -- head lives below row `k+1`, term two lands at `2k+2`, so the
        -- window is the exact shift read of `j * V_c` (6042/6042).

/-- **THE BREAK LAW (A25, 500/500 + 200/200 stress with `v₃ j ∈ 1..8`).**
The u*-read holds through the extended window, and the FIRST mismatch
with the u*-multiple read is exactly at row `s* = 2k + 2 + 2 * v₃ j`:
for `3 ∤ j` the second-order boundary fires — row `2k+2` reads
`digit_{k+1} (j * V_c) + digit_0 (4^c * j² * u*² / 2) [MOD 3]`, the
correction `2 * (4^c mod 3) ≢ 0` (797/797) — and each factor of three
in `j` delays the break by two more rows.  (`1 ≤ k + v₃ j` is the
no-collision floor: it keeps the third series term `x³/6` off the
break row — without it, e.g. `(c, k, j) = (0, 0, 5)`, the term-two
and term-three corrections can cancel at `2k+2` and the first
mismatch slides one row down.) -/
theorem spine_break_law (c k j : Nat) (h : 4^c < 3^(k+1)) (hj : 0 < j)
    (hk : 1 ≤ k + v3 j) :
    (∀ i ≤ k + 2 * v3 j,
        digit3 (4^(c + 3^k * j)) (k + 1 + i) = uStarMulDigit (j * 4^c) i) ∧
      digit3 (4^(c + 3^k * j)) (2 * k + 2 + 2 * v3 j)
        ≠ uStarMulDigit (j * 4^c) (k + 1 + 2 * v3 j) := by
  sorry -- TODO(Wave-F): re-anchor `c + 3^k * j = c + 3^(k+v) * j'` with
        -- `v := v₃ j`, `j' := j / 3^v`: the window is `spine_window_read`
        -- at `k + v` (digits shift by `v`; rows `k+1..k+v` are the zero
        -- head), the break at `2(k+v)+2` is the boundary term
        -- `digit_0 (4^c * j'^2 * u*²/2) ≢ 0 [MOD 3]` (797/797); `k + v ≥ 1`
        -- keeps the third term off the break row.

/-! ## Section 5 — the reduction: shadow ⟺ the u*-lane stream is clean -/

/-- **THE FULL STREAM PREDICATE.**  For `m ≥ 5` with anchor
decomposition `m = c + 3^k * j` (Section 3), the u*-lane stream of
`m` is the corrected multiple read `4^c * exp₃ (3^(k+1) * j * u*)` —
in deg-form `4^c * exp₃ (3^(deg c + 1) * M * u*)` with
`M = (m − c) / 3^(deg c)` — and the all-order identity (I29 T8,
**2996/2996 at N = 26 AND N = 34**, 325/325 deep `k ≤ 12`) identifies
its rows with the rows of `4^m` EXACTLY: the head is `4^c` (rows
`≤ k`, clean and free), the spine is `j * 4^c * u*` (Section 4), the
corrections live at rows `2k+2` and above.  `uStarStream m` says the
FULL stream read of `m` is clean: every row is a Cantor digit
(`≤ 1`). -/
def uStarStream (m : Nat) : Prop :=
  ∀ p : Nat, digit3 (4^m) p ≤ 1

/-- **THE REDUCTION THEOREM (I29 T9, spine form) — the socket.**
`m` is eternally shadowed exactly when the u*-lane stream read of `m`
is clean at every row: the survivor-tree question about `4^m` is ONE
statement about the u* stream `4^c * exp₃ (3^(k+1) * j * u*)`.
First-order caveat (I29, honest flag): "`M * u*` itself clean" is only
necessary — the `exp₃` corrections are load-bearing (`m = 7 * 3^k`
fires at row `2k+2` through `j² * u*²/2`), which is why the stream
read is the full row read, not the bare multiple.  The u*-lane war
(I19) refutes `uStarStream m` for every `m ≥ 5`;
`THE_REMAINING_CONTENT` (GSTShadowGapReceipt) turns that into the
conjecture's unconditional stamp. -/
theorem shadow_iff_ustar_stream_clean (m : Nat) (hm : 5 ≤ m) :
    EternallyShadowed m ↔ uStarStream m := by
  sorry -- TODO(Wave-F): the digit dichotomy `digit3 x p < 3`, so `≤ 1 ↔ ≠ 2`,
        -- over `eternally_shadowed_iff_no_digit_two` (banked,
        -- GSTShadowGapReceipt:108); the u*-lane identification of the rows
        -- is the all-order identity `power_is_exp_ustar` (I29 T8,
        -- 2996/2996) — it plugs in here.

end GSTUSTARSpine
