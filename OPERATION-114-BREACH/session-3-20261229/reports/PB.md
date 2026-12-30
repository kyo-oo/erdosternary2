# PB — Division B (exotic space of ternary): THE PAST–MIRROR–ODOMETER ROTATION (Operation 114, wave 13)

Status labels: VERIFIED = runnable exact code (python3 -I, seat directory); PROVED = complete Lean proof,
kernel-checked here through the harness (see §4); the compile lane must repeat the check against the real
imports. Seat directory: `operation-114/wave-13/PB/`. Repository mathematics only.

## 1. EXACT PROPOSED THEOREMS (every hypothesis named)

Objects (all repository): `gstCarryS R p = (4·(R % 3^p))/3^p` (L8991), `gstDigitS R p = R/3^p % 3` (L8993),
`gstNavigationConstant s b = 4^(3^s·b)/3^(s+1)` (L5102), `gstParadoxPast t T j = 3^(t+1)·(T % 3^j)` (L8279),
the Ω state `GSTOmegaState` (L6844), the classifier `gstOmegaEventOfState` (L8033) and the cardinal mirror
`GSTOmegaEvent.mirror` (L8066). New definitions (PBDivisionBTransformationLaw.lean):

* `pbCell E R p` — the physical row `p` of the exact energy `R` as a Ω state: parent cell `(gstCarryS R p, gstDigitS R p)`
  (the two coordinates `gstOmega` L6870 uses for its child cell), carried by the Paradox energy `E`.
* `pbRowEvent R p := gstOmegaEventOfState (pbCell R R p)` — the physical event class of the row.
* `pbMirrorCell w` — the **signed mirror**: every coordinate kept, except `parentCarry := (3 − C % 3) % 3` and
  `parentDigit := gstOmegaParentOutputDigit w` (position digit and energy-step digit exchanged).
* `pbRotate s a k t := pbMirrorCell (pbCell R R (s+k+1))`, `R = 4^(3^s·(a + 3^k·t))` — **the master transformation**.

T1 (output = energy step). ∀ R, p ≥ 1: `gstOutputDigit (gstCarryS R p) (gstDigitS R p) = gstDigitS (4·R) p`.
T2 (mirror law). ∀ w : GSTOmegaState with `w.parentDigit < 3`: `gstOmegaEventOfState (pbMirrorCell w) = (gstOmegaEventOfState w).mirror`.
T3 (conservation, numerology). ∀ w: `(pbMirrorCell w).paradoxEnergy = w.paradoxEnergy`.
T4 (return). ∀ w (digit < 3): event of `pbMirrorCell (pbMirrorCell w)` = event of `w`; its carry is `C % 3`, its digit is `d % 3`.
    ∀ w with `C < 3`: `pbMirrorCell (pbMirrorCell w) = w` (involution on signed-trit carries).
T5 (mirror × mass). ∀ w, `C < 3`, `d < 3`: mass 2 or 5 (CREATE) ↦ mass 9 or 10 (DESTROY).
T6 (digit rotation). ∀ s a k, t < 3: `gstDigitS R_t (s+k+1) = (gstDigitS (4^(3^s·a)) (s+k+1) + t) % 3`, `R_t = 4^(3^s·(a+3^k·t))`.
T7 (residue conservation). ∀ s a k t: `R_t % 3^(s+k+1) = 4^(3^s·a) % 3^(s+k+1)`.
T8 (carry conservation). ∀ s a k t: `gstCarryS R_t (s+k+1) = gstCarryS (4^(3^s·a)) (s+k+1)`.
T9 (low digits conserved). ∀ s a k t, i with `i + 1 ≤ s + k + 1`: `gstDigitS R_t i = gstDigitS (4^(3^s·a)) i`.
T10 (Past conservation). ∀ s ≥ 1, a, k, t: `gstParadoxPast s (Nav(s, a + 3^k·t)) k = gstParadoxPast s (Nav(s,a)) k`.
T11 (Past absorbs the trit). ∀ s ≥ 1, a < 3^k, t < 3: `1 + gstParadoxPast s (Nav(s, a + 3^k·t)) (k+1) = R_t % 3^(s+k+2)`.
T12 (the Past sees the event). Under T11's hypotheses: `pbRowEvent (1 + Past(s, Nav(s,a+3^k·t), k+1)) (s+k+1) = pbRowEvent R_t (s+k+1)`.
T13 (orbit classes). With `d = gstDigitS (Nav(s,a)) k`, `C = gstCarryS (4^(3^s·a)) (s+k+1)`, t < 3:
    SURVIVE ↔ `(d+t) % 3 = 2 ∧ C % 3 = 0`; CREATE ↔ `(d+t) % 3 ≠ 2 ∧ (C + d + t) % 3 = 2`; DESTROY ↔ `(d+t) % 3 = 2 ∧ (C+d+t) % 3 ≠ 2`.
T14 (carry-0 sheet). If `C % 3 = 0`: some t < 3 is SURVIVE; no t < 3 is CREATE or DESTROY.
T15 (signed sheets). If `C % 3 ≠ 0`: some t is CREATE, some t is DESTROY, no t is SURVIVE.
T16 (mirror = lift by the carry trit). If world t is CREATE then world `t' = (t + C) % 3` is DESTROY; if world t is DESTROY then world `t' = (t + (3 − C % 3)) % 3` is CREATE.
T17 (master law). `gstOmegaEventOfState (pbRotate s a k t) = (pbRowEvent R_t (s+k+1)).mirror`; `(pbRotate s a k t).paradoxEnergy = R_t`;
    under T11's hypotheses this is also the mirror of the event of the Past at depth k+1, while the Past at depth k is that of the unlifted state;
    under T16 the transformed event is the physical event of world `t'`.
T18 (dual rotation). ∀ s n k: `gstDigitS (Nav(s,n)) k = (gstDigitS (Nav(s, n % 3^k)) k + n / 3^k) % 3`.
T19 (inverse chart). ∀ s a k, t < 3: `gstDigitS (Nav(s, (a + 3^k·t) + 3^k·((3−t) % 3))) k = gstDigitS (Nav(s,a)) k`.
T20 (forcing trit). ∀ s a k, v < 3: with `b = (v + 3 − d) % 3`, `gstDigitS (Nav(s, a + 3^k·b)) k = v` and `gstDigitS (4^(3^s·(a+3^k·b))) (s+k+1) = v`.

## 2. NEW CONSTRUCTION OR OPERATION

The transformation Π = `pbRotate` composes three repository maps on the Navigation state `(s, a)` at cut `k`:
(1) the Navigation cut: digit k of `Nav(s, b)` is the physical digit of row `s+k+1` of `4^(3^s·b)` (S4);
(2) the exponent-trit odometer: the lifted origin `a + 3^k·t` rotates that digit by t (S4, L12432);
(3) the cardinal mirror read as a **signed cell**: the position digit is replaced by the energy-step digit
(the digit of `4R` at the same row, T1) and the carry by its negative mod 3, so that the output digit becomes the old
position digit. The signed carry is *not* a physical carry (§5), so Π produces a complementary (signed) world; T17 says
that world's event is nevertheless the physical event of another member of the same odometer orbit (T16).

## 3. FULL DERIVATION / PROOF (PROVED in Lean, 49 theorems, no gaps)

* T1: `four_mul_digit_equation` (L4248) with the definitions of `gstCarryS`/`gstDigitS`/`gstOutputDigit`; `4·d ≡ d (mod 3)` for `d < 3`.
* T2–T5: S2's raw classifications (`gst_omega_event_create/destroy/survive_iff_raw`) applied to `w` and to `pbMirrorCell w`;
  the signed carry gives `output(mirror) = (−C + (C + 4d)) % 3 = d`; the three classes are exchanged exactly as the mirror does.
* T6: `op114_s4_lift_exponentS` + `op114_s4_odometer_law`. T7: `GSTBladeWave.wave_mod s k a t`. T8: T7 inside `gstCarryS`.
  T9: `wave_mod` + `Nat.mod_mod_of_dvd` + `GSTBladeWave.digit3_congr` + S4's `digit3 = gstDigitS` bridge.
* T10: S1 (`1 + Past = 4^(3^s·(n % 3^k)) % 3^(s+1+k)`) for `n = a + 3^k·t` and for `n = a`, with `(a + 3^k·t) % 3^k = a % 3^k`.
  T11: S1 at depth k+1 with `(a + 3^k·t) % 3^(k+1) = a + 3^k·t` (needs `a < 3^k`, `t < 3`). T12: `digit3_mod_pow` + `mod_mod_of_dvd`.
* T13–T16: T13 from T2's classifications with T6/T8 (`pb_orbit_*_iff`); T14–T16 are finite trit computations (`omega`) on T13.
* T17: T2 on the physical cell; T10/T12 for the Past; T16 for the realization. T18–T20: the S4 cut law alone.

## 4. MACHINE VERIFICATION

* Exact integers (`verify.py`, output `verify.out`), all 0 failures over 27 named checks:
  T1: 377 rows (K < 30, 1 ≤ p < 14). T2–T5: all 12 physical cells (C < 4, d < 3). T6–T13: 3600 lifted states
  (s ≤ 5, a < 40, k ≤ 4, t < 3). T14–T16: 1200 orbits = 668 carry-0 sheets + 532 signed sheets. T18–T20: 9600 cases.
* Lean: core Lean 4.33.0-rc2, no Mathlib (`~/.elan/bin/lean`, reinstalled: elan was absent in the sandbox).
  `PBDivisionBTransformationLaw.lean` was kernel-checked through the harness: a copy whose **import block only** is replaced by
  `HarnessPB.lean` (verbatim copies of 15 repository definitions + 23 ingredient statements as `axiom` stand-ins, every one
  checked verbatim against the sources by `check_statements.py`; `Function.Involutive` is a Mathlib definition and is
  copied as such). Result (`harness.log`): exit 0, 0 errors, 49 `#print axioms` (35 use repository ingredients, 14 are axiom-free), no `sorryAx`; the only axioms are the
  19 repository ingredients and Lean's `propext`, `Quot.sound`, `Classical.choice`. `PROBESPB.lean` (52 `#check`) elaborates
  against the same prelude with 0 errors. **The real imports (monolith, which needs Mathlib) were NOT compiled here**; the
  compile lane must run PROBESPB.lean then PBDivisionBTransformationLaw.lean.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN CLAIMS

* FAILED (stronger claim): "the signed mirror cell is the physical cell of the quadrupled energy", i.e.
  `gstCarryS (4R) p ≡ −gstCarryS R p (mod 3)`. False: 492 violations in 649 rows (4^K, K < 60, 1 ≤ p < 12). The mirror is genuinely a
  signed world; only its *event* is realized physically (T16/T17).
* FAILED (stronger claim): the mirror is an involution on all physical cells. False: the carry-3 SURVIVE cell (C,d) = (3,2),
  mass 11, is sent to the carry-0 SURVIVE cell (0,2), mass 8. The involution holds exactly for carries < 3 (T4).
* The two SURVIVE numerologies (mass 8 and 11) collapse to one in the signed world: the mirror identifies the two
  cells that S2's law 1 (L13020) distinguishes.
* Non-transfer (honesty, `verify.py` V7): the forced digit two of T20 belongs to the power of the lifted origin
  `a + 3^k·b`, not of `a`. In 1200 (s,a,k) triples the forced world has digit 2 at the cut row in 1200 cases, the original in 387.
  Nothing in T6–T20 produces a digit two of the original exponent: the conserved quantities (carry, low digits, Past at depth k)
  never include the cut digit of the original.

## 6. WEAKEST REMAINING ASSUMPTION / PRECISE OBSTRUCTION

Obstruction (structural): the odometer orbit at a cut has exactly one conserved scalar, the carry `C` at the cut row, and
the cut digit itself is the exchanged coordinate. A CREATE or DESTROY at the cut row exists in an orbit iff `C % 3 ≠ 0`, and
then it exists for *every* choice of the origin prefix — the event says nothing about the original exponent. To transfer a
transformed hit to the original physical column one would need a transformation preserving the *whole* exponent, i.e. an
invariance of `gstDigitS (4^K) p` under a non-trivial change of the GST tuple; none of the repository laws used here
(wave_mod, the odometer, the cut law, S1) provides one, and M5 item 16 already shows that at each cut exactly one trit is
forbidden. The signed mirror cannot be made physical inside an orbit because the carry is conserved (T8) while the mirror
negates it.

## 7. VERDICT: STRONG (as a law, 49 Lean theorems) — one new transformation with a proved conservation law (energy and Past at depth k conserved,
carry and all digits below the cut conserved; cut digit rotated; CREATE ↔ DESTROY exchanged, SURVIVE fixed; the mirror pair
physically realized as two worlds of one orbit with the conserved carry as rotation trit); no progress on the target itself.

Files: `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PROBESPB.lean`,
`.../gst-new/PBDivisionBTransformationLaw.lean` (617 lines, 49 theorems incl. 14 `rfl` bridges, definitions `pbCell`, `pbRowEvent`, `pbMirrorCell`, `pbRotate`);
harness `operation-114/wave-13/PB/{HarnessPB.lean, mk_harness.sh, check_statements.py, verify.py, verify.out, harness.log, probes.log, table.py}`.

## REPAIR (seat RB, 2026-12-30 17:05–17:30 HKT) — kernel-lane failure analysed; file aligned, harness regenerated

**Verdict of the lane on this file.** The failing log Boss cited (lane run 52714114298, commit `3bf1f086`, 16:42–16:59 HKT,
artifact `operation-114-gst-new-logs`) was produced from the OLD 540-line version of the file (the `git show 3bf1f086:…`
version).  Its 31 errors are proof bugs of that version, not stand-in/real differences: `Nat.pow_pos (by decide : 0 < 3)`
misapplied (L74), `if_pos/if_neg` + `omega` cannot unfold `.mirror` (L127–132), a `show` pattern with a doubled `% 3`
(L148), `Nat.mod_mod_of_dvd hdvd` with the explicit argument missing (L238, L278), `Nat.pow_succ` used as `3^(k+1) = 3*3^k`
(L259), `Nat.mod_lt` used to prove `< 4` (L196), a `GSTOmegaState.mk.injEq` with too many arguments (L173), and cascades.
The CURRENT version (617 lines, committed in `a9fa8b18` at 17:02 HKT together with PA) was compiled by the lane in run
**52717112536** (17:02:15 → 17:18:03 HKT, artifact 18227683373): `PASS PBDivisionBTransformationLaw.lean`, **0 errors**,
49 `#print axioms` lines, no `sorryAx`; axioms `propext`, `Quot.sound` and `Classical.choice` only (the latter inherited
from the real ingredient modules), one linter warning (L420: consecutive `intro`s).

**Why the stand-ins were not the cause.** Every stand-in in `wave-13/PB/HarnessPB.lean` is byte-identical to the real
statement.  RB made this mechanical: `wave-13/RB/gen_prelude.py` builds `HarnessRB.lean` from the real sources by
byte-exact line extraction — 14 definitions of ErdosTernary2.lean (L4769, L4874, L5102–5103, L6844–6854, L8023–8028,
L8030–8031, L8033–8039, L8066–8070, L8072–8076, L8279–8280, L8991, L8993, L13005, L13007), `digit3`
(GSTCanonicalSevenAxisBridge.lean L22) and 23 ingredient theorems of ErdosTernary2.lean, GSTBladeWave.lean, S1, S2 and S4
re-declared as axioms whose statement text is cut from `theorem NAME` up to the proof `:=` (no hand copy).

**Edits made in place (616 lines now; no statement changed, no theorem dropped — all 49 remain, each with `#print axioms`):**
1. L174–183 `pbMirrorCell_mirror_carry`, `pbMirrorCell_mirror_digit`: the two `show` proofs (the construction that failed at
   the lane's old L148) are replaced by rewrites through the file's own proved bridges
   (`pbMirrorCell_parentCarry`, `pbMirrorCell_parentDigit`, `pb_output_digit_eq`) followed by `omega`.  Same goals, no
   definitional-equality check on a hand-written pattern.  Axioms unchanged: `[propext, Quot.sound]`.
2. L420 `pb_orbit_signed_sheets`: `intro t ht` / `intro hs` merged (removes the lane's only warning).
3. Header: the tactic list now names what the file uses (rw, exact, refine, unfold of repository definitions only, cases,
   intro, omega, `by decide` on closed numerals, rfl; no `show`, no simp).

**RB harness status.** `sh operation-114/wave-13/RB/mk_harness.sh` → `HARNESS PASS`, **0 errors**, 49 axiom lines for 49
theorems; the harness copy of the deliverable differs from the deliverable in its import block only; hygiene grep (no
sorry/admit/native_decide/set_option/axiom outside comments) passes.  Limitation, stated plainly: the sandbox has no Mathlib
build (860 MB free disk), so the three edited spots are verified against the byte-exact stand-ins, not against the lane; the
lane-verified text differs from the present file only in those three spots.  Lane re-check of the edited file is pending Boss's
next commit (no git state was touched by RB).  Files: `operation-114/wave-13/RB/{gen_prelude.py, HarnessRB.lean, mk_harness.sh,
PBDivisionBTransformationLaw.harness.lean, HarnessRB.olean, harness.log}`.
