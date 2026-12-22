import GSTCanonicalSevenAxisBridge       -- digit3 carry4 canonical_cell_exact (transitive: outDigit nextCarry — GST2DMixedEmergence.lean:20/:23)
import GSTFinalPurePowerResidueTransplant -- stripQuotient stripQuotient_succ_div4 (carryWord_eq_stripQuotient: GSTCanonicalBoundaryRigidity.lean:29)

/-!
# GST QUIET AUTOMATON — the D₄ division transducer, its ×4 mirror, and the
# repaired quiet laws (F13, forged from I08 + I24 + A09)

Bridge B's division pass IS a finite automaton.  Reading a quiet word
roof-down, the division cell (remainder `a ∈ Z/4`, digit `d`, emit
`⌊(3a+d)/4⌋`, next state `(3a+d) mod 4`) has state at column `p` equal to
the DESCENT `⌊X/3^p⌋ mod 4` (S1), emits exactly the quotient word (S2),
and — by `⌊4X/3^p⌋ = 4⌊X/3^p⌋ + carry4(X,p)` — the successor power's
division state at `p` IS the current power's ×4-carry at `p` (S6):
Bridge-B remainders, R10's transducer states and the horizontal strip
carries are ONE object `Z/4` (states = carry residues, literally).  The
transition monoid is the dihedral group `D₄` — `δ_d(a) = (d−a) mod 4`
reflections, `δ_0 δ_1 = τ_{+1}`, 8 elements, all bijections — every pass
is state-reversible.  The accepting language on quiet words is the FREE
MONOID `{0,11}*` (even 1-runs; pumping length 2), with the sole boundary
exception the bottom LONE ONE (final state `1 ⟺ X ≡ 1 mod 4`).  The ×4 map
is the inverse MIRROR automaton (LSB-up, carry states `Z/4`): on quiet
input its quiet-acceptance is exactly the no-adjacent-1s language, it
maps each isolated 1 to an `11`-pair one position up — the TILE MAP
`digit₃(4W)_p = d_p + d_{p−1}`, carry-free for ANY quiet word (A09's
strengthening of W1: no `NoAdjOnes` hypothesis needed) — and division /
mirror are inverse transducers between `{0,11}*` and no-11, tile for tile
(`×4`/`÷4` on carry words = append/delete one base-4 digit).  The pumping
intersection `{0,11}* ∩ no-11 = {0}*` and the density law `3W ≤ 4^N − 1`
(extremal = the all-ones word, mirror of the 21-tiling; sibling of
`gst_no22_nine_power_boundS`) squeeze each full ×4-period `3^{p−1}` of a
quiet tower into the BOTTOM THIRD `4^m mod 3^p ≤ 3^{p−1}`, whose period
carry word is the closed form `W_p = r(4^{3^{p−1}} − 1)/3^p` with
`r = 4^m mod 3^p` (LTE `pow4_three_power_lte_exact`).

## RECEIPTS
* I08 machine verification ([PY], pure integer arithmetic): division
  law, `D₄` = 8 bijections, interface, mirror, strip closed form,
  bottom-third, quiet `m < 200 = {0,1,4}`, no adjacent quiet pair but
  `(0,1)`, no quiet triple.
* A09 adversarial audit (`swarm/a09_audit.py`, 113.5 s, 0 failures):
  I08's literal S9 FALSE at `m = 2` (`passAccepted 16`, `16 = 121₃`) and
  `m = 5` — full scan `m = 0..5000`: accepted powers `{0,1,2,5}`, quiet
  `{0,1,4}`, `quiet ∧ accepted = {0,1}` = exactly the paid pair, bound
  `2 ≤ m` TIGHT at `m = 1`; I08's literal S8a FALSE at `X = 1` —
  counterexample set EXACTLY `{1}` (exhaustive `X < 3^12` and all `2^20`
  quiet words `< 3^20`), the `h4 : X % 4 = 0` repair has ZERO
  counterexamples `< 3^20`, each of the four hypotheses individually
  necessary (witnesses `X = 1, 16, 4, 28`); tile map exact on 100,000
  random clean words; `S1/S2/S3/S5/S7` engines 0 genuine failures; no
  quiet triple `m = 0..4999` (direct digit scan + the independent mod-9
  route `4^m mod 9 = 1,4,7` by `m mod 3`).  This file states the
  REPAIRED forms throughout.
* F13 pre-forge verification (`swarm/f13_forge_check.py`, 34/34 checks,
  0 failures): every statement below machine-checked (S1–S7, the
  `{0,11}*` dichotomy, D₄ closure/distinctness/reversibility, W6/W7/W4,
  S10a/S10b, S13) — including one NEW catch: I08's literal S13 is FALSE
  without the residue bound (`r = 28, p = 2`: `199 ≠ 196`); the bound
  `r < 3^p` (r is the residue `4^m mod 3^p`) is added below.

STATEMENTS ONLY (Operation 128 output contract).  Proofs = minor
calculations on the banked pieces named in each docstring (the 4×3 cell
tables are decidable; the CarryWordScratch div/mod toolkit assembles).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTQuietAutomaton

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTFinalPurePowerResidueTransplant (stripQuotient)

/-! ## §1 The division automaton (4 states, explicit transition) -/

/-- Division-pass state at column `p`: the descent `⌊X/3^p⌋ mod 4`, a
carry residue in `Z/4`.  Live states `{0,1}`. -/
def passState (X p : Nat) : Nat := (X / 3 ^ p) % 4

/-- The explicit transition: reading digit `d` roof-down from state `a`,
the next state is `(3a + d) mod 4`. -/
def passStep (a d : Nat) : Nat := (3 * a + d) % 4

/-- The division cell's emission: `⌊(3a+d)/4⌋`. -/
def passEmit (a d : Nat) : Nat := (3 * a + d) / 4

/-- Quiet word: every ternary digit is `0` or `1`. -/
def Quiet (X : Nat) : Prop := ∀ p : Nat, digit3 X p ≤ 1

/-- Bridge-B acceptance: every division state is live (`≤ 1`). -/
def passAccepted (X : Nat) : Prop := ∀ p : Nat, passState X p ≤ 1

/-- No adjacent ternary ones. -/
def NoAdjOnes (X : Nat) : Prop :=
  ∀ p : Nat, ¬ (digit3 X p = 1 ∧ digit3 X (p + 1) = 1)

/-- Length of the run of ones ENDING at position `j` (counting down). -/
def onesRunDown (X : Nat) : Nat → Nat
  | 0 => if digit3 X 0 = 1 then 1 else 0
  | j + 1 => if digit3 X (j + 1) = 1 then onesRunDown X j + 1 else 0

/-- **S1 — the descent lattice IS the automaton** [I08 NEW-minor; A09
engine: cell recurrence == direct divmod states, 48 powers incl.
`m = 2500, 5000` + 20k randoms, 0 failures]. -/
theorem pass_state_step (X p : Nat) :
    passState X p = passStep (passState X (p + 1)) (digit3 X p) := by
  sorry

/-- **S2 — the run emits exactly the quotient word** (Bridge-B cell law)
[I08 NEW-minor; A09: 5,363 words, 0 failures]. -/
theorem pass_emit_quotient (X p : Nat) (h4 : X % 4 = 0) :
    passEmit (passState X (p + 1)) (digit3 X p) = digit3 (X / 4) p := by
  sorry

/-- The death receipt (finite table, decidable): the only exit from the
live set on a quiet digit is `1 --0--> 3`, and FROM STATE 3 every quiet
input emits `2` — the first ternary two of the quotient word. -/
theorem division_death_cell :
    passStep 0 0 = 0 ∧ passStep 0 1 = 1 ∧ passStep 1 0 = 3 ∧
      passStep 1 1 = 0 ∧ passEmit 3 0 = 2 ∧ passEmit 3 1 = 2 := by
  sorry

/-! ## §2 The accepting language `{0,11}*` -/

/-- Even 1-runs: every maximal run of ternary ones has even length —
the `{0,11}*` membership condition (pumping length 2). -/
def EvenRuns (X : Nat) : Prop :=
  ∀ j : Nat, digit3 X j = 1 ∧ digit3 X (j + 1) ≠ 1 → 2 ∣ onesRunDown X j

/-- Roof-down `{0,11}` tiling of the top `B` digit positions: each tile
is `0` (one position) or `11` (two positions, read roof-down). -/
def Tiles01 (X : Nat) : Nat → Prop
  | 0 => True
  | 1 => digit3 X 0 = 0
  | p + 2 => (digit3 X (p + 1) = 0 ∧ Tiles01 X (p + 1)) ∨
      (digit3 X (p + 1) = 1 ∧ digit3 X p = 1 ∧ Tiles01 X p)

/-- Free-monoid membership `{0,11}*`: the whole digit word (to a roof)
tiles roof-down by `0` and `11`.  The bound `X < 3^B` is load-bearing —
without it a truncated word would tile spuriously. -/
def Tiled01 (X : Nat) : Prop := ∃ B : Nat, X < 3 ^ B ∧ Tiles01 X B

/-- **THE ACCEPTING LANGUAGE.**  On a quiet word the division automaton
accepts exactly the `{0,11}`-tilings, with the boundary dichotomy: the
final (bottom) state is `X % 4`; the sole exception to tiling is the
bottom LONE ONE (`final state 1 ⟺ X ≡ 1 mod 4`).  A09's proof-shape
receipt; F13 PY: dichotomy exact for all quiet `X < 20000`, and
`Tiled01 X → passAccepted X` unconditionally (every `11`-tile is
`3^p + 3^{p+1} = 4·3^p ≡ 0 [MOD 4]`, so every tiled word ends in state
`0`). -/
theorem quiet_pass_language (X : Nat) (hQ : Quiet X) :
    passAccepted X ↔ Tiled01 X ∨ (digit3 X 0 = 1 ∧ Tiled01 (X / 3)) := by
  sorry

/-- The purified form: under the divisibility boundary (`h4`) the lone-1
disjunct dies and the language is EXACTLY `{0,11}*`. -/
theorem quiet_pass_language_div4 (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ Tiled01 X := by
  sorry

/-- Even 1-runs ⟺ `{0,11}`-tiling (pair each run's ones from its top);
both directions need the word quiet (digit twos break tilings but no
runs). -/
theorem even_runs_iff_tiled01 (X : Nat) (hQ : Quiet X) :
    EvenRuns X ↔ Tiled01 X := by
  sorry

/-- **S4 — acceptance = even 1-runs = the `{0,11}` tiling** [I08
NEW-minor, Bridge-B banked; A09 S5 engine; F13 PY `< 20000`, 0 fails]. -/
theorem quiet_pass_even_runs (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ EvenRuns X := by
  sorry

/-- **S5 — Bridge B as automaton acceptance**: the pass accepts `X` iff
the quotient word `X / 4` is quiet [A09: 20k random quiet `4∣W` words,
0 fails; the S9-repair engine]. -/
theorem pass_accept_iff_quiet_quotient (X : Nat) (hQ : Quiet X) (h4 : X % 4 = 0) :
    passAccepted X ↔ Quiet (X / 4) := by
  sorry

/-! ## §3 The ×4 mirror automaton (LSB-up, carry states `Z/4`) -/

/-- Mirror state at column `p`: the ×4-carry residue `carry4 X p ∈ Z/4`
(reading LSB-up). -/
def mirrorState (X p : Nat) : Nat := carry4 X p

/-- Mirror transition (LSB-up): `(c + 4d) / 3` (= banked `nextCarry`,
GST2DMixedEmergence.lean:23). -/
def mirrorStep (c d : Nat) : Nat := (c + 4 * d) / 3

/-- Mirror emission: `(c + 4d) % 3` (= banked `outDigit`,
GST2DMixedEmergence.lean:20). -/
def mirrorEmit (c d : Nat) : Nat := (c + 4 * d) % 3

/-- The mirror cell laws — banked `digit3_mul_four_exact` +
`carry4_forward_exact` (GSTCanonicalSevenAxisBridge.lean:67/:52), i.e.
`canonical_cell_exact`: the mirror automaton computes the digits of
`4X` from `X`'s digits and carry states alone. -/
theorem mirror_cell (X p : Nat) :
    digit3 (4 * X) p = mirrorEmit (mirrorState X p) (digit3 X p) ∧
      mirrorState X (p + 1) = mirrorStep (mirrorState X p) (digit3 X p) := by
  sorry

/-- **THE TILE MAP, A09-strengthened (W1')**: on a QUIET word — no
`NoAdjOnes` hypothesis — the mirror writes each digit of `4X` as
`d_p + d_{p−1}` (`4·3^p = 3^p + 3^{p+1}`, disjoint supports; adjacent
ones give coefficient `2`, still a legal trit — CARRY-FREE for ANY
quiet word).  Paid instance with adjacent 1s: `256 = 100111₃ →
1024 = 1101221₃`, exact at every position.  [A09: 100,000 random clean
words, 0 failures.] -/
theorem mirror_tile_map (X : Nat) (hQ : Quiet X) :
    ∀ p : Nat, digit3 (4 * X) p = digit3 X p + (if p = 0 then 0 else digit3 X (p - 1)) := by
  sorry

/-- **S7 — the mirror's quiet-acceptance is exactly the
no-adjacent-1s language**: on quiet input, `4X` is quiet iff `X` has no
adjacent ones (by the tile map, `Quiet (4X)` ⟺ `d_p + d_{p−1} ≤ 1`
everywhere).  [A09: 0/100,000.] -/
theorem mirror_quiet_iff_no_adjacent (X : Nat) (hQ : Quiet X) :
    Quiet (4 * X) ↔ NoAdjOnes X := by
  sorry

/-- **INVERSE TRANSDUCERS, tile for tile**: the mirror of a quiet
no-adjacent word is `{0,11}`-tiled (each isolated 1 ↦ an `11`-pair one
position up), and the division pass of a quiet accepted word emits a
no-adjacent word (each `11`-tile ↦ an isolated 1 one position down) —
division and mirror are inverse transducers between `{0,11}*` and
no-11.  `×4`/`÷4` on carry words = append/delete one base-4 digit
(banked `carryWord_eq_stripQuotient` — GSTCanonicalBoundaryRigidity.lean:29 —
+ `stripQuotient_succ_div4`).
[F13 PY: both images exact `< 20000`, 0 fails.] -/
theorem mirror_division_inverse_transducers :
    (∀ X : Nat, Quiet X → NoAdjOnes X → Tiled01 (4 * X)) ∧
      (∀ X : Nat, Quiet X → X % 4 = 0 → passAccepted X → NoAdjOnes (X / 4)) := by
  sorry

/-! ## §4 The interface identity -/

/-- **S6 — THE INTERFACE**: the successor power's division state at
`p` IS the current power's ×4-carry at `p` — `⌊4X/3^p⌋ = 4⌊X/3^p⌋ +
carry4(X,p)`, so `(⌊4X/3^p⌋) mod 4 = carry4(X,p)`.  Bridge-B remainders,
R10's transducer states and the horizontal strip carries are ONE object
`Z/4`.  [I08 interface receipt [PY]; A09 S1 engine, 0 failures.] -/
theorem interface_identity (X p : Nat) :
    passState (4 * X) p = carry4 X p := by
  sorry

/-! ## §5 The transition monoid is dihedral `D₄` -/

/-- Digit action on carry residues: `δ_d : a ↦ (d − a) mod 4` — a
reflection of the residue square. -/
def deltaMap (d : Nat) : Nat → Nat := fun a => (d + 4 - a % 4) % 4

/-- Rotation of the residue square: `τ_k : a ↦ (a + k) mod 4`. -/
def tauMap (k : Nat) : Nat → Nat := fun a => (a + k) % 4

/-- A digit word's full run on the automaton: head digit read first
(roof-down). -/
def passRun : List Nat → Nat → Nat
  | [], a => a
  | d :: w, a => passRun w (passStep a d)

/-- Every digit is a REFLECTION: `passStep a d = δ_d a` (`3 ≡ −1 mod 4`).
[I08 S3; A09 D₄ identities, 0 failures.] -/
theorem passStep_reflection (a d : Nat) : passStep a d = deltaMap d a := by
  sorry

/-- **THE DIHEDRAL MONOID `D₄`**: each digit is the reflection `δ_d`;
reflections are involutions; two reflections compose to the translation
`τ_{e−d}` (so `δ_0 δ_1 = τ_{+1}` on the transition reading); the
rotation `τ_1` is a 4-cycle.  [I08: 8 elements, all bijections [PY];
A09 D₄ identities, 0 failures.] -/
theorem dihedral_monoid (d e a : Nat) :
    passStep a d = deltaMap d a ∧
      passStep (passStep a 0) 1 = tauMap 1 a ∧
      deltaMap d (deltaMap d a) = a % 4 ∧
      deltaMap e (deltaMap d a) = tauMap ((e + 4 - d) % 4) a ∧
      tauMap 1 (tauMap 1 (tauMap 1 (tauMap 1 a))) = a % 4 := by
  sorry

/-- **CLOSURE — the generated monoid is the eight maps**: every digit
word's run is one of `{τ_0, τ_1, τ_2, τ_3} ∪ {δ_0, δ_1, δ_2, δ_3}`.
[F13 PY: 3,000 random words, 0 exceptions.] -/
theorem dihedral_monoid_generated (w : List Nat) :
    (∃ k : Nat, k < 4 ∧ ∀ a : Nat, passRun w a = tauMap k a) ∨
      (∃ d : Nat, d < 4 ∧ ∀ a : Nat, passRun w a = deltaMap d a) := by
  sorry

/-- **EXACTLY EIGHT**: the translations and reflections are pairwise
distinct as maps (`τ_k = τ_{k'}` ⟺ `k ≡ k'` mod 4; `δ_d = δ_{d'}` ⟺
`d ≡ d'` mod 4; no translation is a reflection — test `a = 0, 1`). -/
theorem dihedral_monoid_eight :
    (∀ k k' : Nat, tauMap k = tauMap k' ↔ k % 4 = k' % 4) ∧
      (∀ d d' : Nat, deltaMap d = deltaMap d' ↔ d % 4 = d' % 4) ∧
      (∀ k d : Nat, tauMap k ≠ deltaMap d) := by
  sorry

/-- **STATE-REVERSIBLE**: every digit word's run is inverted by the
reversed word (each reflection is an involution) — every pass is
state-reversible.  [I08 [PY]; F13 PY: 3,000 random words, 0 failures.] -/
theorem pass_state_reversible (w : List Nat) :
    ∃ w' : List Nat, ∀ a : Nat, a < 4 → passRun w' (passRun w a) = a := by
  sorry

/-! ## §6 The pumping cycle rejection (A09-repaired) -/

/-- **W6 — `{0,11}* ∩ no-11 = {0}*`, THE A09-REPAIRED FORM** (I08's
literal S8a is FALSE at `X = 1`, the unique counterexample below
`3^20`): a quiet word accepted by BOTH readings is all-zero, and the
divisibility boundary `h4` kills the lone exception.  Proof shape
(A09): quiet ∧ accepted ⟺ `{0,11}`-tiling plus optional bottom lone 1;
`NoAdjOnes` kills every `11`-tile ⟹ word ∈ `{0,1}`; `h4` kills `X = 1`.
Each hypothesis individually necessary: `X = 1` (drops `h4`), `X = 16`
(drops `hQ`), `X = 4` (drops `hN`), `X = 28` (drops `hA`). -/
theorem quiet_pass_intersection_zero (X : Nat) (h4 : X % 4 = 0)
    (hQ : Quiet X) (hA : passAccepted X) (hN : NoAdjOnes X) : X = 0 := by
  sorry

/-- **W7 — THE CYCLE REJECTION, A09-REPAIRED** (I08's literal S9 is
FALSE at `m = 2` — `passAccepted 16` holds, `16 = 121₃` — and `m = 5`;
A09 full scan `m = 0..5000`: `quiet ∧ accepted = {0,1}` = exactly the
paid pair): no quiet power beyond the paid pair is pass-accepted — no
eventually-zero input closes the ×4-cycle except the paid points.  The
bound `2 ≤ m` is TIGHT (`m = 1`: `Quiet 4 ∧ passAccepted 4` both true);
via S5 this is exactly "no adjacent quiet pair beyond `(0,1)`". -/
theorem quiet_pass_no_eventually_zero_cycle :
    ∀ m : Nat, 2 ≤ m → Quiet (4 ^ m) → ¬ passAccepted (4 ^ m) := by
  sorry

/-- **W4 / S8b — NO THREE CONSECUTIVE QUIET POWERS** (I08's assembled
corollary: five lines from S5 + S7 + W6; I24's wall route W3+W2+row-zero
is the second independent assembly).  [A09: no quiet triple
`m = 0..4999`, direct digit scan + the independent mod-9 route.] -/
theorem no_three_consecutive_quiet (m : Nat)
    (h0 : Quiet (4 ^ m)) (h1 : Quiet (4 ^ (m + 1))) :
    ¬ Quiet (4 ^ (m + 2)) := by
  sorry

/-! ## §7 The density law and the ×4-period -/

/-- **S10a — THE DENSITY LAW**: a pass-quiet carry word (base-4 digits
all `≤ 1` over `N` positions) satisfies `3W ≤ 4^N − 1`; extremal = the
all-ones word `(4^N − 1)/3` (mirror of the 21-tiling).  Sibling of
`gst_no22_nine_power_boundS` (BadLanguageMagnitudeScratch.lean:103).
[F13 PY: exact for all `N ≤ 9`, all `W < 4^N`.] -/
theorem quiet_carry_word_density (W N : Nat) (hW : W < 4 ^ N)
    (h : ∀ j : Nat, j < N → (W / 4 ^ j) % 4 ≤ 1) :
    3 * W ≤ 4 ^ N - 1 := by
  sorry

/-- **S10b — THE BOTTOM-THIRD SQUEEZE**: over one full ×4-period
`3^{p−1}` at scale `p` (LTE: `ord_{3^p}(4) = 3^{p−1}`, banked
`pow4_three_power_lte_exact`), a fully pass-quiet tower cycle pins the
residue to the bottom third `4^m mod 3^p ≤ 3^{p−1}`.  [I08 [PY];
F13 PY: exact for all `p ≤ 6`, `m < 40`.] -/
theorem quiet_tower_bottom_third (m p : Nat) (hp : 1 ≤ p)
    (hT : ∀ j : Nat, j < 3 ^ (p - 1) → passState (4 ^ (m + 1 + j)) p ≤ 1) :
    (4 ^ m) % 3 ^ p ≤ 3 ^ (p - 1) := by
  sorry

/-- **S13 — THE PERIOD CARRY WORD'S CLOSED FORM**: the ×4 dynamics at
column `p` is a pure cycle of period `3^{p−1}` whose state stream is
the base-4 digit stream of the ONE natural `W_p = r(4^{3^{p−1}} −
1)/3^p`, `r = 4^m mod 3^p`.  F13 PY CATCH: I08's literal statement is
FALSE without the residue bound (`r = 28, p = 2`: `stripQuotient 28 9 3
= 199 ≠ 28·63/9 = 196`) — the bound `r < 3^p` is added; with it, exact
for all `p ≤ 5`, `r < 3^p`, `3 ∤ r`.  Via banked
`pow4_three_power_lte_exact` + `carryWord_eq_stripQuotient`
(GSTCanonicalBoundaryRigidity.lean:29). -/
theorem strip_period_closed (r p : Nat) (hp : 1 ≤ p)
    (hr : r % 3 ≠ 0) (hrlt : r < 3 ^ p) :
    stripQuotient r (3 ^ p) (3 ^ (p - 1)) = r * (4 ^ (3 ^ (p - 1)) - 1) / 3 ^ p := by
  sorry

end GSTQuietAutomaton
