import ErdosTernary2
import GSTCanonicalSevenAxisBridge
import GSTCanonicalTailLTE
import GSTShadowGap
import GSTShadowGapReceipt
import GSTShadowExhibited
import GSTShadowPerfectTree

/-!
# GST QUIET LAWS — the ×4 mirror's fundamental asymmetry, forged (I24 ⟂ A09)

I24's consecutive-quiet frame, W1–W11, with the A09 adversarial audit's
repairs baked in and every clause receipted.  The objects: the ternary
word of a power of four — `Quiet` (all trits ≤ 1), `NoAdjOnes` (no `11`
block), the division-pass states (`passState`, `passAccepted`).  The
engine: on a quiet word the ×4 mirror is the TILE MAP
`digit₃(4X)_p = d_p + d_{p−1}` — carry-free for ANY quiet word (A09's
strengthening of I24's W1) — so the mirror of a no-adjacent clean word
always carries the hard block `11` at `(0,1)` and the SECOND mirror
fires at digit 1, depth-free; and the mod-9 cycle `4^m ≡ 1, 4, 7
(mod 9)` by `m mod 3` kills quiet TRIPLES outright, killing also every
quiet pair's second successor.

THE REPAIRS (I08's two literal falsehoods, PY-caught by I24,
adversarially confirmed and tightened by A09, `swarm/a09_audit.py`,
113.5 s, 0 failures):

* S8a was FALSE at `X = 1` (exhaustive: the counterexample set below
  `3^20` is EXACTLY `{1}`) — W6 adds `h4 : X % 4 = 0`: ZERO
  counterexamples below `3^20`; each of the four hypotheses is
  individually necessary (witnesses `1`, `16 = 121₃`, `4 = 11₃`,
  `28 = 1001₃`).
* S9 was FALSE at `m = 2, 5` (accepted powers `m = 0..5000` are
  exactly `{0, 1, 2, 5}`) — W7 adds the `Quiet` hypothesis; quiet ∧
  accepted = `{0, 1}` exactly, the paid pair, and `2 ≤ m` is tight.
* W1's tile map drops the `NoAdjOnes` hypothesis (carry-free for any
  quiet word; `256 = 100111₃ → 1024 = 1101221₃` exact, adjacent ones
  and all); `hN` is needed only for the `Quiet (4 * X)` conclusion (W1b).
* W8's topmost-2 localization is `p* − 1` (I08's prose said `p* − 2`;
  the coincidence rate of `p*−2` also carrying a 2: `0/7973`).

RECEIPTS (A09, zero failures unless noted): quiet `m ∈ 0..5000` =
`{0, 1, 4}`; quiet pairs = `{(0, 1)}`; quiet triples = `∅`; the tile
map and the mirror wall on 100,000 random clean words each; the
Fibonacci subtree `|T_k| = F_{k+1}` direct `k = 1..14`, lift-validated
`k ≤ 19` (with the `A_k = F_k`, `B_k = F_{k−1}` split, re-verified
direct `k = 1..14` + lift by `swarm/forge/f06_fib_check.py`, this
forge's pre-check); the W8/W9 pincer structure on 20,000 synthetic
least-shadow candidates (7,973 deaths; Case A 7,488, Case B 262); the
least-shadow census: `Quiet (4^m)` has NO solutions in `[5, 5000]` —
the empirical least shadow is `> 5000`.

STATEMENTS ONLY (Operation 128 output contract).  Proofs = assembly
on the banked pieces named in each docstring (`digit3_mul_four_exact`,
`carry4_forward_exact`, `pow4_three_power_lte_exact`,
`digit3_mod_window` / `pow4_mod_window_class`, `shadow_below_eight`,
`survivorTable7`, `crown_of_shadow_set`).  The unproven content this
file DECLARES, not assumes: W7 (the pumping / Case-B kill on the
21-class subtree) and the Case-A product walk behind W11 — A09
certifies their empirical basis and structure, not their proofs.

Refutation self-audit (I24's graves, restated): the wall is a mod-9
identity on the whole word (depth-free); the 21-class cut is a PIN via
the all-levels element law, never coverage at a fixed width; the tile
map is exact digit arithmetic at the true roof (no copied roofs); only
literal `4^(m±1)`, `4^(m±2)` appear (no signed or centered exponents);
the kills are rejections, not classifications; W7 is strictly weaker
than the conjecture (`m = 4` is quiet with both neighbors firing — no
pair, still a shadow); W11 is assembled from two declared finite
checks; no Cantorian dust — every object is literal digit/carry
arithmetic on `4^m`.
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTQuietLaws

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTShadowGap (digit3_mod_window pow4_mod_window_class)
open GSTShadowGapReceipt (EternallyShadowed)
open GSTShadowExhibited (shadow_below_eight crown_of_shadow_set)
open GSTShadowPerfectTree (survivor7 survivorTable7)

/-! ## Section 0 — the vocabulary (I24's four words, plus the shadow glue) -/

/-- A ternary word is QUIET when every digit is a trit below two —
the shadow condition, stated on the word itself. -/
def Quiet (X : Nat) : Prop := ∀ p, digit3 X p ≤ 1

/-- A word is NO-ADJACENT when no two consecutive positions both carry
a one — the mirror acceptance language (`{0, 11}* ↔ no-11`, tile for
tile). -/
def NoAdjOnes (X : Nat) : Prop := ∀ p, ¬ (digit3 X p = 1 ∧ digit3 X (p+1) = 1)

/-- The division-pass state at column `p` of the roof-down reading:
the descent `⌊X/3^p⌋ mod 4` (Bridge B's remainder lattice — the
states ARE carry residues, literally). -/
def passState (X p : Nat) : Nat := (X / 3^p) % 4

/-- The division pass ACCEPTS when every state is live (`0` or `1`):
the free monoid `{0, 11}*`, the even-1-run language. -/
def passAccepted (X : Nat) : Prop := ∀ p, passState X p ≤ 1

/-- The glue to the campaign's name: the eternal shadow predicate on
the exponent IS the quiet predicate on the power's word
(`eternally_shadowed_iff_no_digit_two` + digit trichotomy). -/
theorem eternally_shadowed_iff_quiet (m : Nat) :
    EternallyShadowed m ↔ Quiet (4^m) := by sorry

/-! ## Section 1 — the mirror block (W1–W3): the tile map, the wall, the iff -/

/-- **W1 — THE MIRROR-TILE MAP (A09-repaired: hypothesis dropped).**
For ANY quiet word the ×4 mirror is the carry-free TILE MAP
`digit₃(4X)_p = d_p + d_{p−1}`: `4X = Σ d_p (3^p + 3^{p+1})` with
disjoint supports and coefficients `≤ 2` are legal trits, so ADJACENT
ONES STAY CARRY-FREE — I24's `NoAdjOnes` hypothesis is unnecessary for
the digit identity (A09 catch #2; the paid instance
`256 = 100111₃ → 1024 = 1101221₃` is `d_p + d_{p−1}` exactly,
adjacent ones and all).  Receipt: 100,000 random clean words,
0 failures. -/
theorem mirror_tile_digits (X : Nat) (hQ : Quiet X) :
    ∀ p : Nat, digit3 (4 * X) p =
      digit3 X p + (if p = 0 then 0 else digit3 X (p - 1)) := by sorry

/-- **W1b — where `NoAdjOnes` does its work**: only the `Quiet (4 * X)`
conclusion of I24's W1 needs no-adjacency (a `d_p = d_{p−1} = 1` tile
sums to the legal-but-loud trit `2`).  One direction of the mirror law
W3.  Receipt: 100,000 random clean words, 0 failures. -/
theorem mirror_tile_quiet (X : Nat) (hQ : Quiet X) (hN : NoAdjOnes X) :
    Quiet (4 * X) := by sorry

/-- **W2 — THE MIRROR WALL.**  A clean no-adjacent word `X ≡ 1 (mod 3)`
has `d₀ = 1` and no-adjacency forces `d₁ = 0`, so the image `4X`
ALWAYS contains the hard block `11` at `(0,1)`: the mirror of a
no-adjacent clean word is clean but NEVER no-adjacent, and the second
mirror fires at digit 1 — depth-free, a whole-word mod-9 identity.
Receipt: 100,000 random clean no-adjacent power-shaped words with
`d₀ = 1` (I24: 20,000): `4X` quiet, `11` at `(0,1)`, `4X` never
no-adjacent, `X ≡ 1 (mod 9)`, `16X` fires at digit 1, second tile map
on the quiet image exact — 0 failures. -/
theorem mirror_wall (X : Nat) (hQ : Quiet X) (hN : NoAdjOnes X)
    (h1 : X % 3 = 1) :
    Quiet (4 * X) ∧ digit3 (4 * X) 0 = 1 ∧ digit3 (4 * X) 1 = 1 ∧
      digit3 (16 * X) 1 = 2 := by sorry

/-- **W3 — I08-S7, THE MIRROR LAW** (the mirror cell is the banked
`digit3_mul_four_exact`): on a quiet word the mirror is quiet exactly
on the no-adjacent words.  Receipt: 100,000 random clean words,
0 failures. -/
theorem mirror_quiet_iff_no_adjacent (X : Nat) (hQ : Quiet X) :
    Quiet (4 * X) ↔ NoAdjOnes X := by sorry

/-! ## Section 2 — W4, the consecutive-quiet law, and its two independent routes -/

/-- **W4 — THE CONSECUTIVE-QUIET LAW (I08-S8b).**  No three consecutive
powers of four are all quiet — the ×4 mirror's fundamental asymmetry.
Receipt: quiet `m ∈ 0..5000` = `{0, 1, 4}`; quiet triples = `∅`
(direct digit scan, `m = 0..4999`).  Two independent assemblies below. -/
theorem no_three_consecutive_quiet (m : Nat)
    (h0 : Quiet (4^m)) (h1 : Quiet (4^(m+1))) : ¬ Quiet (4^(m+2)) := by sorry

/-- **W4, ROUTE 1 — the automaton assembly (I08's five lines):
`S5 + S7 + W6`.**  The middle word `4^(m+1)` is quiet; its quotient
`4^m` is quiet, so the division pass accepts it (S5:
`passAccepted X ↔ Quiet (X / 4)` on a quiet `4 ∣ X`); its successor
`4^(m+2)` is quiet, so it is no-adjacent (S7 = W3); and `4^(m+1)` is
divisible by four — the repaired pumping lemma W6 forces
`4^(m+1) = 0`, absurd.  Receipt (the S5 engine
`Quiet (4^m) → (passAccepted (4^m) ↔ Quiet (4^(m−1)))`): powers
`m = 1, 4` and 20,000 random quiet `4 ∣ W` words, 0 failures. -/
theorem no_three_consecutive_quiet_automaton (m : Nat)
    (h0 : Quiet (4^m)) (h1 : Quiet (4^(m+1))) : ¬ Quiet (4^(m+2)) := by sorry

/-- **THE MOD-9 FIRE LAW (W4's second engine; no Bridge-B used).**
`4^m mod 9` cycles `1, 4, 7 = 21₃` with `m mod 3` (`ord₉(4) = 3`, from
the banked `pow4_three_power_lte_exact`), and `m ≡ 2 (mod 3)` is
EXACTLY the digit-1 fire.  Receipt: independent power check
`m = 0..5000`; all 1666 exponents `≡ 2 (mod 3)` in `5..5000` fire at
digit 1, and no exponent `≢ 2 (mod 3)` ever does; the state period
`3^(p−1)` spot-verified at `(m, p) = (4,4), (8,2), (12,3), (20,5)`. -/
theorem pow4_fires_digit_one_iff (m : Nat) :
    m % 3 = 2 ↔ digit3 (4^m) 1 = 2 := by sorry

/-- **W4, ROUTE 2 — the mod-9 wall assembly (A09's independent second
route: W5 + W2 + row-zero).**  A quiet word has `digit₁ ≤ 1`, so
`Quiet (4^m)` forces `4^m mod 9 ∈ {1, 4}`, i.e. `m ≢ 2 (mod 3)` (the
fire law above).  But three consecutive exponents cover all residues
mod 3 — one of any `m, m+1, m+2` fires at digit 1.  No quiet triple,
depth-free, no pumping. -/
theorem no_three_consecutive_quiet_mod9 (m : Nat)
    (h0 : Quiet (4^m)) (h1 : Quiet (4^(m+1))) : ¬ Quiet (4^(m+2)) := by sorry

/-! ## Section 3 — W5, the pair wall -/

/-- **W5 — THE PAIR WALL.**  Every quiet PAIR is pinned: `4^m ≡ 1
(mod 9)`, `m ≡ 0 (mod 3)`, and the second successor `4^(m+2) ≡ 7
(mod 9)` fires at digit 1 — the pair is constrained for free.  Proof:
`4^m ≡ 1 (mod 3)` + W3 (`Quiet (4^(m+1))` ⟹ `NoAdjOnes (4^m)`) + W2 +
row-zero.  Receipt: the only quiet pair in `0..5001` is the paid pair
`(0, 1)`; at `m = 0`: `4⁰ ≡ 1 (mod 9)`, `0 ≡ 0 (mod 3)`,
`digit₃(4²) 1 = 2` ✓. -/
theorem quiet_pair_wall (m : Nat) (h0 : Quiet (4^m)) (h1 : Quiet (4^(m+1))) :
    (4^m) % 9 = 1 ∧ m % 3 = 0 ∧ digit3 (4^(m+2)) 1 = 2 := by sorry

/-! ## Section 4 — the pumping prototype, REPAIRED (W6, W7) -/

/-- **W6 — S8a REPAIRED.**  I08's literal S8a was FALSE at `X = 1`
(quiet, accepted, no-adjacent — A09 reproduced it exhaustively: full
range `X < 3^12` and all `2^20` quiet words `< 3^20` give
counterexample set EXACTLY `{1}`).  The divisibility boundary
`h4 : X % 4 = 0` repairs it — ZERO counterexamples below `3^20`.  Proof
shape: quiet ∧ accepted ⟺ the word tiles roof-down by `{0, 11}` plus
an optional bottom lone `1` (final state `1 ⟺ X ≡ 1 (mod 4)`);
`NoAdjOnes` kills every `11`-tile, so the word lies in `{0, 1}`, and
`h4` kills `X = 1`.  TIGHT (A09): each hypothesis is individually
necessary — `X = 1` drops `h4`, `X = 16 = 121₃` drops `hQ`,
`X = 4 = 11₃` drops `hN`, `X = 28 = 1001₃` drops `hA`. -/
theorem quiet_pass_intersection_zero (X : Nat) (h4 : X % 4 = 0)
    (hQ : Quiet X) (hA : passAccepted X) (hN : NoAdjOnes X) : X = 0 := by
  sorry

/-- **W7 — S9 REPAIRED (the pumping target = the Case-B kill).**  I08's
literal S9 was FALSE (`passAccepted 16` at `m = 2`, also `m = 5`; A09:
accepted powers `m = 0..5000` are exactly `{0, 1, 2, 5}`, quiet powers
exactly `{0, 1, 4}`, and quiet ∧ accepted = `{0, 1}` — EXACTLY the
paid pair).  The `Quiet` hypothesis repairs it; the bound `2 ≤ m` is
TIGHT (`m = 1`: `Quiet 4 ∧ passAccepted 4`).  Equivalent to: no
adjacent quiet pair beyond `(0, 1)` — via the S5 engine
`Quiet (4^m) → (passAccepted (4^m) ↔ Quiet (4^(m−1)))`, verified on
powers `m = 1, 4` and 20,000 random quiet `4 ∣ W` words (0 failures).
DECLARED, not proved: the eventually-zero exponent walk on the
21-class Fibonacci subtree (W10) is the kill.  Note: W7 is strictly
weaker than the conjecture (`m = 4` is quiet with both neighbors
firing — no pair, still a shadow). -/
theorem quiet_pass_no_eventually_zero_cycle :
    ∀ m : Nat, 2 ≤ m → Quiet (4^m) → ¬ passAccepted (4^m) := by sorry

/-! ## Section 5 — the least shadow's death and fire interval (W8, W9) -/

/-- **W8 — DEATH STRUCTURE (I08-S12 sharpened: run language + topmost-2
localization).**  The least shadow `m` is rejected by the division
automaton (else `4^(m−1)` is a smaller shadow): the first exit from
the live states `{0, 1}` is into state `3` at `p*`, all states above
`p*` live, the death digits `d_{p*} = 0`, `d_{p*+1} = 1`, every maximal
1-run strictly above `p*+1` is EVEN, the 1-run terminating at `p*+1`
is ODD, and the topmost `2` of the predecessor `4^(m−1)` sits at
`p* − 1` — A09's adversarial catch #1: I08's prose said `p* − 2`; the
true localization is `p* − 1` (S2 at state 3 emits 2 one position
lower; the coincidence rate of `p*−2` also carrying a 2: `0/7973`).
The death recurs at every `m + k · 3^(p*−1)` (the ×4-cycle period,
`pow4_three_power_lte_exact`).  Receipt: 7,973 deaths among 20,000
synthetic least-shadow candidates — full structure, 0 failures. -/
theorem least_shadow_death_structure (m : Nat) (hm : 5 ≤ m)
    (hE : EternallyShadowed m)
    (hmin : ∀ k, 5 ≤ k → k < m → ¬ EternallyShadowed k) :
    ∃ p : Nat, 1 ≤ p ∧ passState (4^m) p = 3 ∧
      (∀ q, p < q → passState (4^m) q ≤ 1) ∧
      passState (4^m) (p+1) = 1 ∧
      digit3 (4^m) p = 0 ∧ digit3 (4^m) (p+1) = 1 ∧
      (∀ i j, p + 2 ≤ i → i ≤ j ∧ digit3 (4^m) (i-1) = 0 ∧ digit3 (4^m) (j+1) = 0
            → (∀ r, i ≤ r → r ≤ j → digit3 (4^m) r = 1) → 2 ∣ (j - i + 1)) ∧
      (∃ j, p + 1 ≤ j ∧ (∀ r, p + 1 ≤ r → r ≤ j → digit3 (4^m) r = 1) ∧
            digit3 (4^m) (j+1) = 0 ∧ ¬ 2 ∣ (j - p)) ∧
      digit3 (4^(m-1)) (p-1) = 2 ∧
      (∀ q, p - 1 < q → digit3 (4^(m-1)) q ≤ 1) := by sorry

/-- **W9 — THE FIRE INTERVAL: the pincer deployment.**  The least
shadow's full neighborhood, exactly localized.  The banked wall gives
`8 ≤ m` — and the census sharpens it empirically: `Quiet (4^m)` has NO
solutions in `[5, 5000]`, so the least shadow is `> 5000`.  The
predecessor fires (minimality), the shadow itself is pass-rejected
(S5), and the successor dichotomy: (A) `4^m` carries an adjacent pair
⟹ `4^(m+1)` fires at the TOP of the FIRST pair, all digits below it
clean (mirror death, LSB-up — the tile map W1); (B) `4^m` no-adjacent
⟹ `4^(m+1)` clean — a quiet PAIR — `m ≡ 0 (mod 3)` and `4^(m+2)`
fires at digit 1 (the wall W2/W5), pinning `m` into the 21-class
Fibonacci subtree (W10).  Receipts: the real quiet powers — `m = 0`
Case B (the paid pair; the wall fires at `4²` digit 1), `m = 1` Case A
(first pair of `11₃` at `(0,1)`, `4² = 16` fires at digit 1, clean
below), `m = 4` the FULL pincer (`4³ = 64 = 2101₃` fires at `m−1`,
`¬passAccepted (4⁴)` via S5, first pair of `100111₃` at `(0, 1)`,
`4⁵ = 1101221₃` fires at digit 1 = the pair's top); over `5..5000`
the implication is vacuously true — verified honestly, with the
consequent mechanisms separately loaded on 20,000 synthetic
candidates: Case A 7,488, Case B 262 (+223 row-zero no-pair words
where only S7 applies — the wall genuinely needs the row-zero digit),
0 failures.  BOUNDARY (A09 catch #4): the `m−1` and `¬passAccepted`
clauses genuinely FAIL at `m = 1` (`4⁰` quiet, `passAccepted 4`) —
`5 ≤ m`, `hE`, `hmin` are load-bearing. -/
theorem least_shadow_fire_interval (m : Nat) (hm : 5 ≤ m)
    (hE : EternallyShadowed m)
    (hmin : ∀ k, 5 ≤ k → k < m → ¬ EternallyShadowed k) :
    8 ≤ m ∧ ¬ Quiet (4^(m-1)) ∧ ¬ passAccepted (4^m) ∧
      ( (∃ a, digit3 (4^m) a = 1 ∧ digit3 (4^m) (a+1) = 1 ∧
            digit3 (4^(m+1)) (a+1) = 2 ∧
            (∀ q, q ≤ a → digit3 (4^(m+1)) q ≤ 1) ∧
            (∀ q, q < a → ¬ (digit3 (4^m) q = 1 ∧ digit3 (4^m) (q+1) = 1)))
      ∨ (NoAdjOnes (4^m) ∧ Quiet (4^(m+1)) ∧ m % 3 = 0 ∧
            digit3 (4^(m+2)) 1 = 2) ) := by sorry

/-! ## Section 6 — W10, the Case-B class cut: 21 of 128 -/

/-- **W10's table — the 21-class Fibonacci subtree of the 128-class
level-seven table.**  The classes whose eight-row windows are clean AND
no-adjacent: `T_7` (Section 7), ALL `≡ 0 (mod 3)` (wall-forced:
`d₀ = 1 ∧ no-adj ⟹ d₁ = 0 ⟹ 4^m ≡ 1 (mod 9) ⟺ m ≡ 0 (mod 3)`).
Receipts (A09, recomputed exactly): `survivorTable7` = `S_7` (128
classes, the repo table), `pairClasses7` = `T_7` (21 classes), paid
classes `0, 1, 4 ∈ S_7`, `|T_7| = 21 = F_8`. -/
def pairClasses7 : List Nat :=
  [0, 12, 93, 120, 324, 522, 594, 729, 822, 837, 849, 927, 972, 1092, 1227,
   1251, 1656, 1782, 1899, 1956, 2052]

/-- **THE W10 RECEIPT** (A09: the content is correct; the
parenthesization is repaired from I24's skeleton — there the `↔`
escaped the bounded quantifier, since `→` binds tighter than `↔` in
Lean, making the statement false at every non-member `r ≥ 2187`): the
no-adjacent survivor classes below `2187` are exactly the exhibited
21. -/
theorem pair_classes7_receipt : ∀ r : Nat, r < 2187 →
    ((survivor7 r = true ∧
        ∀ p, p < 7 → ¬ (digit3 (4^r) p = 1 ∧ digit3 (4^r) (p+1) = 1)) ↔
      r ∈ pairClasses7) := by sorry

/-- **ALL 21 PAIR CLASSES SIT AT `0 (mod 3)`** — the wall forced on the
subtree (row-zero digit + no-adjacency + `4^m ≡ 1 (mod 9)`). -/
theorem pair_classes7_all_zero_mod3 : ∀ r ∈ pairClasses7, r % 3 = 0 := by
  sorry

/-- **W10-pin — THE CASE-B CUT.**  Every least shadow whose word is
no-adjacent (W9's Case B) sits in the 21-class subtree: the
all-levels element law gives `survivor7 (m % 2187)`, `NoAdjOnes (4^m)`
gives the window no-adjacency, and the window transport
(`pow4_mod_window_class` + `digit3_mod_window`) reads them off
`m % 2187`.  Case B ⟺ repaired S9 (W7) — the pumping target on a 6×
smaller, `0.44`-dimensional object. -/
theorem least_shadow_caseB_pin (m : Nat) (hm : 5 ≤ m)
    (hE : EternallyShadowed m) (hN : NoAdjOnes (4^m)) :
    m % 2187 ∈ pairClasses7 := by sorry

/-! ## Section 7 — the Fibonacci subtree law: |T_k| = F_{k+1} -/

/-- Fibonacci, standard indexing (`F_0 = 0`, `F_1 = 1`). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fib k + fib (k + 1)

/-- The `(k+1)`-trit window cleanliness of `X` (rows `0..k`), as a
Bool. -/
def quietWin (X k : Nat) : Bool :=
  (List.range (k+1)).all (fun p => decide (digit3 X p ≤ 1))

/-- Window no-adjacency (no `11` inside rows `0..k`), as a Bool. -/
def noAdjWin (X k : Nat) : Bool :=
  (List.range k).all (fun p => decide (¬ (digit3 X p = 1 ∧ digit3 X (p+1) = 1)))

/-- The level-`k` SURVIVOR classes `S_k`: the `t < 3^k` whose
`(k+1)`-trit windows (rows `0..k` of `4^t`) are clean.  `|S_k| = 2^k`,
a perfect binary tree. -/
def Sclasses (k : Nat) : List Nat :=
  (List.range (3^k)).filter (fun t => quietWin (4^t) k)

/-- **THE FIBONACCI SUBTREE `T_k`**: the no-adjacent survivor classes
(`t < 3^k`, window rows `0..k` of `4^t` clean and no-adjacent).
`T_7 = pairClasses7` (21 classes); Case B lives here. -/
def Tclasses (k : Nat) : List Nat :=
  (Sclasses k).filter (fun t => noAdjWin (4^t) k)

/-- The top-window-digit-0 count `A_k` inside `T_k`. -/
def Tzero (k : Nat) : Nat := (Tclasses k).countP (fun t => digit3 (4^t) k == 0)

/-- The top-window-digit-1 count `B_k` inside `T_k`. -/
def Tone (k : Nat) : Nat := (Tclasses k).countP (fun t => digit3 (4^t) k == 1)

/-- **THE SURVIVOR TREE IS PERFECT-BINARY.**  `|S_k| = 2^k` — exactly
two surviving lifts per survivor (repo `shadow_perfect_binary_tree`).
Receipt: exact to `k = 14`; the two-lift property node-by-node to
`k = 12`; `S_7` = the repo `survivorTable7`. -/
theorem survivor_tree_card (k : Nat) (hk : 1 ≤ k) (hk14 : k ≤ 14) :
    (Sclasses k).length = 2^k := by sorry

/-- **THE 128-CLASS RECEIPT.**  The computed level-seven survivor
classes ARE the banked `survivorTable7` (128 classes; the paid classes
`0, 1, 4` are on it). -/
theorem survivor_seven_receipt : Sclasses 7 = survivorTable7 := by sorry

/-- **THE FIBONACCI SUBTREE LAW.**  The no-adjacent survivor tree has
`|T_k| = F_{k+1}` — 21 of 128 at level seven, 610 of 16384 at level
fourteen.  Receipts: direct enumeration `k = 1..14` (I24: `k ≤ 12`;
A09 extended, list exact), lifting validated against direct at
`12 → 13` and `13 → 14`, then run to `k = 19` (`|T_15..19| = 987,
1597, 2584, 4181, 6765 = F_{16..20}`); the split engine below
re-verified direct `k = 1..14` by `swarm/forge/f06_fib_check.py` (this
forge's pre-check, 0 failures). -/
theorem fibonacci_subtree_law (k : Nat) (hk : 1 ≤ k) (hk19 : k ≤ 19) :
    (Tclasses k).length = fib (k+1) := by sorry

/-- **THE A_k/B_k ENGINE (the Fibonacci recurrence as subtree
demography).**  Inside `T_k` the top-window digit splits: `A_k`
(zeros) `= F_k`, `B_k` (ones) `= F_{k−1}`; hence `|T_k| = A_k + B_k =
F_{k+1}`.  Receipt: direct `k = 1..14` + lift `k = 14..18`
(`swarm/forge/f06_fib_check.py`); A09's engine law. -/
theorem fibonacci_split_engine (k : Nat) (hk : 1 ≤ k) (hk18 : k ≤ 18) :
    Tzero k = fib k ∧ Tone k = fib (k - 1) := by sorry

/-- **THE LIFT RECURRENCE.**  `|T_{k+1}| = 2 · A_k + B_k`: a zero-top
survivor lifts to two no-adjacent children (both child tops allowed),
a one-top survivor to one (the child top must dodge the parent's
one).  This IS the Fibonacci recurrence. -/
theorem fibonacci_lift_recurrence (k : Nat) (hk : 1 ≤ k) (hk18 : k ≤ 18) :
    (Tclasses (k+1)).length = 2 * Tzero k + Tone k := by sorry

/-- **T_7 IS THE 21-CLASS TABLE.**  The Fibonacci subtree at level
seven is exactly I24's `pairClasses7` (ascending), all `≡ 0 (mod 3)`,
`|T_7| = 21 = F_8`. -/
theorem pair_classes7_eq_T7 : Tclasses 7 = pairClasses7 := by sorry

/-! ## Section 8 — W11, the pincer target and the crown entry -/

/-- **W11 — THE PINCER TARGET.**  Joint system unsat for `m ≥ 5`:
assembly W9 (the fire interval) + the W10-pin + W7 (Case B: the
eventually-zero exponent walk on the 21-class Fibonacci subtree) + the
Case-A product walk (`D₄ × run-parity × 128-class` over the exponent
trits, eventually-zero, start conditions W8/W9 — I08's `T*` with
W8/W9 start conditions, at the stabilized depth).  Both finite checks
are DECLARED, not assumed; if the Case-A walk finds a surviving cycle
family, the route dies honestly and the family is the witness. -/
theorem least_shadow_pincer_unsat : ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m := by
  sorry

/-- **THE CROWN ENTRY.**  The pincer delivers the comparator: shadows
below eight are exactly the paid `0, 1, 4` (`shadow_below_eight`), the
pincer kills everything from five up, `crown_of_shadow_set` closes the
comparator.  Slot-named entry, never a `tailF` form. -/
theorem crown_of_quiet_laws
    (hpincer : ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false := by sorry

end GSTQuietLaws
