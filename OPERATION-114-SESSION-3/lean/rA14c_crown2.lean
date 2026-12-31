/-
rA14c_crown2.lean — SELECTOR ROUND r14c — THE CROWN, CORRECTED: THE COMPANION OF r9a_crown.lean
(Operation 114, session 3).

Lean 4.33.0-rc2 core only.  This file imports the crown `r9a_crown` (R9A) and the modules that sort
after it and carry the climb, the socket, the tables, the audit and the stream: `rA10a_climb` (R10A),
`rA11a_ustar` (R11A), `rA11b_tables` (R11B), `rA12b_audit` (R12B) and `rA13a_stream` (R13A).  Every
imported module sorts before this file (the capital `A` sorts after every digit and `rA14c` sorts
after `rA13a`), and none of them can be imported into the crown, whose name sorts before them all.
The crown of round r14c is corrected in place (the refuted linear 2-adic law is removed from
`sufficient_conditions` and the statuses in its comments are corrected); the theorems that need the
later modules are assembled here.  No new mathematics: every proof is an assembly of theorems of the
lane.  No placeholders, no new axioms, no kernel-bypass tactics, no kernel evaluation, no
`exponentiation.threshold`.

Vocabulary of the lane.  `d p x = x / 3 ^ p % 3` (LSB-indexed ternary digit).  The modules R1A, R1B,
R1D, R4D and R8A each define `quiet x := ∀ p, d p x ≠ 2` in their own namespace; the definitions are
the same expression (`quiet_vocab`), and a proof of one is passed to a theorem expecting another.
A SHADOW is `R4D.Shadow m := R4D.quiet (4 ^ m)`.  The gate is `R1D.Gate := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)`.

Contents.
  Part 1 — the corrected sufficient conditions: the crown's display without `R8A.TwoadicLaw`
    (`twoadic_status_corrected`: the linear law is FALSE, its implication is vacuous, the ratio law
    implies the gate), and the bridge between the crown's curried two faces and the audit's
    conjunction (`faces_curried_iff_conj`).
  Part 2 — the equivalences of the audit, in one place: the cut selector, the state selector and the
    general selector are the gate (`cut_selector_iff_gate`, `state_selector_iff_gate`,
    `selector_iff_gate`; at every instance the first two are refuted,
    `cut_selector_refuted_at_least`, `least_not_all_good`); the two faces are the gate, with and
    without the exclusion v ≠ 4 (`faces_iff_gate`, `faces_full_iff_gate`); the three lanes are the
    gate (`lanes_iff_gate`, `lanes_of_gate`); the sub-linear window is the window f = id
    (`sublinear_window_iff_window_id`) and the kill bound implies it (`window_id_of_kill_bound5`).
  Part 3 — the full portrait of a shadow (`shadow_portrait_full`): the crown's portrait, the level-14
    table (`shadow_survivor_fourteen`), the clean u*-stream (`shadow_stream`), the covered core in the
    socket set of its scale (`shadow_core_in_stratum`, `covered_anchor_exists`), and the carry law of
    the climb at a quiet power (`shadow_carry_le`, `shadow_carry_succ`, `shadow_succ_digits`,
    `shadow_no_happy`).
  Part 4 — the final ledger, proved: `ledger_equivalent`, `ledger_stronger`, `ledger_refuted`,
    `climb_of_even_iff_gate_imp_climb`, `climb_of_even_iff_climb_iff_gate`,
    `climb_of_even_or_gate`.
  Part 5 — THE FINAL LEDGER (a comment block): every hypothesis with its exact Lean statement and its
    status in one word.

Corrections of round r14c (exact arithmetic: `../scripts/r14c_check.py`).
  * `R8A.TwoadicLaw` (v2 x ≤ D x + 2 for every quiet x ≥ 1) is FALSE: the smallest counterexample is
    x = 711 830 699 769 856 = 10110100101100110101001000110011₃, quiet, with 32 ternary digits and the
    2-adic valuation 35 (`R12B.twoadic_counterexample`, `R12B.twoadic_law_refuted`).  The crown
    displayed it among the sufficient conditions; it is removed there and recorded here as refuted.
  * The crown's comments called the cut selector, the state selector, the general selector, the two
    faces and the three selector lanes "stronger than the gate".  They are EQUIVALENT to the gate
    (`R12B.cut_selector_iff_gate`, `R12B.state_selector_iff_gate`, `R12B.selector_iff_gate`,
    `R12B.faces_iff_gate`, `R12B.lanes_iff_gate`; Part 2).
  * `R10A.ClimbOfEven` is listed among the hypotheses that imply the gate; it does not: it is the
    implication from the gate to the climb (`climb_of_even_iff_gate_imp_climb`), and a shadow would
    make it vacuously true (`climb_of_even_or_gate`).
  * The covered core of a shadow: the lane proves that the core `j * 4 ^ c` lies in the socket set
    `MsetList (k + 1)` of the scale of its covered anchor (`R11A.shadow_core_in_strata_of_shadow`),
    not that it rides the strata at every level (`R11A.InStrata (j * 4 ^ c)`).  The full ride is not
    a consequence of the clean window of the power: the smallest counterexample at a covered anchor is
    m = 10, anchor (1, 2, 1) — rows 0 .. 6 of 4 ^ 10 are clean and digit 3 of the core 4 is 2
    (`R13A.refuted_window_extension_covered`); among the 24 858 covered anchors of the members m ≥ 5
    of the level-15 table whose window rows 0 .. 2 k + 1 are clean, every core has the digit 2 in its
    u*-multiple at a digit above k.  Whether a shadow forces the full ride is open (no shadow
    m ≥ 5 is known); the portrait states the proved membership.
-/

import r9a_crown
import rA10a_climb
import rA11a_ustar
import rA11b_tables
import rA12b_audit
import rA13a_stream

namespace R14C

/-! ### Part 1 — the corrected sufficient conditions -/

/-- The vocabulary of `quiet` is one expression in every module of the lane: `R1A.quiet x` and
`R1D.quiet x` are the same proposition. -/
theorem quiet_vocab (x : Nat) : R1A.quiet x ↔ R1D.quiet x := Iff.rfl

/-- THE CROWN'S TWO FACES ARE THE AUDIT'S TWO FACES.  The crown displays the two faces of
`R1D.gate_of_faces` as two curried hypotheses in the vocabulary of R1A; the audit states them as a
conjunction in the vocabulary of R1D.  The two forms imply the gate for the same hypotheses. -/
theorem faces_curried_iff_conj :
    ((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1A.quiet (4 ^ (3 * v + 1))) →
      (∀ v, 1 ≤ v → ¬ R1A.quiet (4 ^ (3 * v))) → R1D.Gate) ↔
    (((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) → R1D.Gate) :=
  ⟨fun h ⟨h1, h0⟩ => h h1 h0, fun h h1 h0 => h ⟨h1, h0⟩⟩

/-- THE STATUS OF THE TWO CANDIDATE 2-ADIC LAWS, CORRECTED.  The candidate linear law
`R8A.TwoadicLaw` (v2 x ≤ D x + 2 for every quiet x ≥ 1) is FALSE (`R12B.twoadic_law_refuted`: the
quiet number x = 711 830 699 769 856 has 32 ternary digits and the 2-adic valuation 35), so the
lane's implication from it to the gate (`R8A.gate_of_twoadic_law`) is vacuous, and it is no sufficient
condition: round r14c removes it from the crown's `sufficient_conditions`.  The candidate ratio law
`R8A.TwoadicRatio` (3 · v2 x ≤ 4 · D x) implies the gate (`R8A.gate_of_twoadic_ratio`); no
counterexample to it is known and no converse is proved. -/
theorem twoadic_status_corrected :
    ¬ R8A.TwoadicLaw ∧ (R8A.TwoadicLaw → R1D.Gate) ∧ (R8A.TwoadicRatio → R1D.Gate) :=
  ⟨R12B.twoadic_law_refuted, R8A.gate_of_twoadic_law, R8A.gate_of_twoadic_ratio⟩

/-! ### Part 2 — the equivalences of the audit (rA12b_audit.lean) -/

/-- THE CUT SELECTOR IS THE GATE.  The hypothesis of `R1A.gate_of_cut_selector` — every least
counterexample m ≥ 5 (quiet, with no quiet exponent in [5, m)) has a proper cut — holds exactly when
the gate holds: the direction → is the lane's theorem, the direction ← is immediate (under the gate
no exponent m ≥ 5 is quiet, so the hypothesis has no instance). -/
theorem cut_selector_iff_gate :
    (∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∃ L, R1A.ProperCut m L) ↔ R1D.Gate :=
  R12B.cut_selector_iff_gate

/-- AT EVERY INSTANCE THE CUT SELECTOR IS REFUTED: a least counterexample m has no proper cut at any
depth (`R1A.least_counterexample_no_cut`). -/
theorem cut_selector_refuted_at_least (m : Nat) (hm : 5 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) : ¬ ∃ L, R1A.ProperCut m L :=
  R12B.cut_selector_refuted_at_least m hm hq hleast

/-- THE STATE SELECTOR IS THE GATE.  The hypothesis of `gate_of_state_selector` (r3a_descent.lean) —
every least counterexample m ≥ 6 keeps all its alternating states inside {0, 1} — holds exactly when
the gate holds. -/
theorem state_selector_iff_gate :
    (∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) ↔ R1D.Gate :=
  R12B.state_selector_iff_gate

/-- AT EVERY INSTANCE THE CONCLUSION OF THE STATE SELECTOR IS REFUTED: a least counterexample m ≥ 6
has an alternating state of 4 ^ m outside {0, 1} (its predecessor power is loud). -/
theorem least_not_all_good (m : Nat) (hm : 6 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) :
    ¬ ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1 :=
  R12B.least_not_all_good m hm hq hleast

/-- THE GENERAL SELECTOR IS THE GATE.  The hypothesis of `R1A.gate_of_selector` — every least
counterexample m ≥ 5 is refuted — holds exactly when the gate holds. -/
theorem selector_iff_gate :
    (∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False) ↔
      R1D.Gate :=
  R12B.selector_iff_gate

/-- THE TWO FACES OF `R1D.gate_of_faces` ARE THE GATE: the conjunction of the two faces implies the
gate (the lane's certificate), and each face is a consequence of the gate
(`R12B.face_zero_of_gate`, `R12B.face_one_of_gate`). -/
theorem faces_iff_gate :
    ((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate :=
  R12B.faces_iff_gate

/-- THE TWO FACES WITHOUT THE EXCLUSION v ≠ 4 ARE THE GATE AS WELL: every v ≥ 2 gives a loud
4 ^ (3 v + 1) under the gate (the excluded exponent 13 is loud, `R1D.kill_K13`). -/
theorem faces_full_iff_gate :
    ((∀ v, 2 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔
      R1D.Gate :=
  R12B.faces_full_iff_gate

/-- EACH SELECTOR LANE IS A CONSEQUENCE OF THE GATE: under the gate no exponent m ≥ 5 is a shadow,
so the conclusion of every lane instance with 5 ≤ m is free, and below 5 the covered cores are no
rider cores. -/
theorem lanes_of_gate (hG : R1D.Gate) :
    R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane :=
  R12B.lanes_of_gate hG

/-- THE THREE SELECTOR LANES TOGETHER ARE THE GATE.  The dispatch `R6A.no_shadow_of_dispatch` turns
the three lanes into the gate, and each lane follows from the gate (`lanes_of_gate`).  Whether a
single lane implies the gate is not proved. -/
theorem lanes_iff_gate :
    (R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate :=
  R12B.lanes_iff_gate

/-- THE GATE FROM THE WINDOW f = id (`R12B.WindowId`: every exponent K ≥ 5 has the digit 2 in a
column at most K), the weakest instance of `R4A.gate_of_sublinear_window`. -/
theorem gate_of_window_id (h : R12B.WindowId) : R1D.Gate := R12B.gate_of_window_id h

/-- THE KILL BOUND IMPLIES THE WINDOW f = id (`R12B.window_id_of_kill_bound5`): the candidate kill
bound `R7C.KillBound5` is stronger than the weakest sub-linear window. -/
theorem window_id_of_kill_bound5 (h : R7C.KillBound5) : R12B.WindowId :=
  R12B.window_id_of_kill_bound5 h

/-- THE SUB-LINEAR WINDOW IS THE WINDOW f = id.  Some function f with f K ≤ K whose window property
holds for every K ≥ 5 exists exactly when every exponent K ≥ 5 has the digit 2 in a column at most K
(the direction ← takes f = id; the direction → bounds p ≤ f K ≤ K). -/
theorem sublinear_window_iff_window_id :
    (∃ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)) ↔
      R12B.WindowId := by
  constructor
  · intro h
    obtain ⟨f, hf, hw⟩ := h
    intro K hK
    obtain ⟨p, hp, hd⟩ := hw K hK
    have hle := hf K hK
    exact ⟨p, by omega, hd⟩
  · intro h
    exact ⟨fun K => K, fun K _ => Nat.le_refl K, h⟩

/-! ### Part 3 — the full portrait of a shadow -/

/-- A SHADOW LIES IN ONE OF THE 16 384 SURVIVING CLASSES MODULO 3 ^ 14 (`R11B.shadow_survivor_fourteen`). -/
theorem shadow_survivor_fourteen (m : Nat) (h : R4D.Shadow m) : m % 3 ^ 14 ∈ R11B.levelUp 14 :=
  R11B.shadow_survivor_fourteen m h

/-- THE STREAM OF A SHADOW IS CLEAN (`R13A.shadow_iff_ustar_stream_clean`): every digit of 4 ^ m is a
Cantor digit, at most 1. -/
theorem shadow_stream (m : Nat) (h : R4D.Shadow m) : R13A.uStarStream m :=
  (R13A.shadow_iff_ustar_stream_clean m).mp h

/-- A SHADOW PUTS EVERY COVERED CORE IN THE SOCKET SET OF ITS SCALE.  If `m = c + 3 ^ k * j` is a
covered anchor decomposition of a shadow m (`R11A.CoveredAnchor`), the core `j * 4 ^ c` lies in
`MsetList (k + 1)` (`R11A.shadow_core_in_strata_of_shadow`), i.e. the digits 0 .. k of its
u*-multiple `j * 4 ^ c * u*` are Cantor digits (`R11A.mem_MsetList_iff`).  The ride of the strata
at the levels above k + 1 (`R11A.InStrata (j * 4 ^ c)`) is NOT a consequence of the shadow: it is not
a consequence of the clean window (`R13A.refuted_window_extension`, smallest covered instance m = 10),
and no shadow m ≥ 5 is known on which it could be tested. -/
theorem shadow_core_in_stratum (m c k j : Nat) (hcov : R11A.CoveredAnchor m c k j) (h : R4D.Shadow m) :
    j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1) ∧
      ∀ i, i < k + 1 → R11A.uStarMulDigit (j * 4 ^ c) i ≤ 1 := by
  have hm := R11A.shadow_core_in_strata_of_shadow m c k j hcov h
  exact ⟨hm, (R11A.mem_MsetList_iff (k + 1) (by omega) (j * 4 ^ c)).mp hm⟩

/-- EVERY EXPONENT m ≥ 5 HAS A COVERED ANCHOR (`R11A.covered_anchor_decomposition`). -/
theorem covered_anchor_exists (m : Nat) (hm : 5 ≤ m) : ∃ c k j, R11A.CoveredAnchor m c k j := by
  obtain ⟨c, k, j, hc, heq, hk, hd, hj, -⟩ := R11A.covered_anchor_decomposition m hm
  refine ⟨c, k, j, ?_⟩
  unfold R11A.CoveredAnchor
  exact ⟨heq, hc, hk, hd, hj⟩

/-- THE CARRY OF A QUIET POWER IS AT MOST ONE (`R10A.carry4_of_quiet_prefix`): for a shadow m the
carry of 4 · 4 ^ m into every column is 0 or 1. -/
theorem shadow_carry_le (m p : Nat) (h : R4D.Shadow m) : R10A.carry4 (4 ^ m) p ≤ 1 :=
  R10A.carry4_of_quiet_prefix (4 ^ m) p (fun q _ => h q)

/-- THE CARRY INTO A COLUMN OF A SHADOW IS THE DIGIT BELOW IT (`R10A.carry4_succ_of_quiet`). -/
theorem shadow_carry_succ (m i : Nat) (h : R4D.Shadow m) :
    R10A.carry4 (4 ^ m) (i + 1) = d i (4 ^ m) :=
  R10A.carry4_succ_of_quiet (4 ^ m) h i

/-- THE SUCCESSOR POWER OF A SHADOW CARRIES THE SUMS OF ITS ADJACENT DIGITS (`R10A.digit_mul_four_of_carry`):
column i + 1 of 4 ^ (m + 1) is the sum of the digits i + 1 and i of 4 ^ m (two Cantor digits, so the
sum is at most 2 and a digit 2 of 4 ^ (m + 1) is born from two adjacent digits 1 of the shadow). -/
theorem shadow_succ_digits (m i : Nat) (h : R4D.Shadow m) :
    d (i + 1) (4 ^ (m + 1)) = d (i + 1) (4 ^ m) + d i (4 ^ m) := by
  have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := (Nat.pow_succ 4 m).trans (Nat.mul_comm _ _)
  rw [hpow]
  exact R10A.digit_mul_four_of_carry (4 ^ m) h i

/-- A SHADOW HAS NO HAPPY CELL (`R10A.HappyCell` needs the digit 2). -/
theorem shadow_no_happy (m p : Nat) (h : R4D.Shadow m) :
    ¬ R10A.HappyCell (R10A.carry4 (4 ^ m) p) (d p (4 ^ m)) := by
  intro hcell
  unfold R10A.HappyCell at hcell
  exact absurd hcell.1 (h p)

/-- A NUMBER WHOSE KILL COLUMN IS `none` IS A SHADOW (for m ≥ 1): the conjunct
`R4A.killColumn m = none` of the portrait already carries the shadow. -/
theorem shadow_of_kill_column (m : Nat) (hm : 1 ≤ m) (hkc : R4A.killColumn m = none) :
    R4D.Shadow m :=
  (R4A.killColumn_none_iff_quiet m hm).mp hkc

/-- THE FULL CORRECTED PORTRAIT OF A SHADOW.  If m ≥ 5 is a shadow, then:
  * the portrait of the crown `R9A.shadow_portrait` (its 23 conjuncts: the bounds 6, 501 and 2187,
    the survivor levels through the level-8 table, the dead distances, the cube laws, the lowest
    digit, the kill column, the cut descent, the 2-adic facts, the cube core, the bottom-half law,
    the clean quotient word and the omega tail);
  * [level 14] m % 3 ^ 14 is one of the 16 384 members of the level-15 table `R11B.levelUp 14`
    (`R11B.shadow_survivor_fourteen`);
  * [stream] every digit of 4 ^ m is a Cantor digit: `R13A.uStarStream m`
    (`R13A.shadow_iff_ustar_stream_clean`);
  * [covered core] every covered anchor decomposition m = c + 3 ^ k * j of m puts the core
    j * 4 ^ c in the socket set `R11A.MsetList (k + 1)` of its scale, and m has a covered anchor
    (`R11A.shadow_core_in_strata_of_shadow`, `R11A.covered_anchor_decomposition`);
  * [carry law] the carry of 4 · 4 ^ m into every column is at most 1, the carry into column i + 1 is
    the digit i of 4 ^ m, the column i + 1 of 4 ^ (m + 1) is the sum of the digits i + 1 and i of
    4 ^ m, and no column of 4 ^ m is a Happy cell (`R10A.carry4_of_quiet_prefix`,
    `R10A.carry4_succ_of_quiet`, `R10A.digit_mul_four_of_carry`, the definition of `R10A.HappyCell`).
The portrait is a portrait: for m ≥ 5 it holds for a number m exactly when m is a shadow, since its
conjunct `R4A.killColumn m = none` is the shadow (`shadow_of_kill_column`). -/
theorem shadow_portrait_full (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) :
    (6 ≤ m ∧ 501 ≤ m ∧ 2187 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ (∀ L, m % 3 ^ L ∈ surv (L + 1)) ∧
      m % 2187 ∈ R4D.level8 ∧
      (∀ dd ∈ [2, 6, 10, 13, 17, 21], ¬ R4D.Shadow (m + dd) ∧ (dd ≤ m → ¬ R4D.Shadow (m - dd))) ∧
      (m % 3 = 0 → ¬ R4D.Shadow (m + 3)) ∧ (m % 9 = 1 → ¬ R4D.Shadow (3 * m)) ∧
      (∃ j, m % 3 ^ (j + 1) = 3 ^ j) ∧
      (∀ j, 1 ≤ j → m % 3 ^ (j + 1) = 3 ^ j →
        (m / 3 ^ (j + 1)) % 3 = 1 ∨ (m / 3 ^ (j + 1)) % 3 = 2) ∧
      (∀ j, ¬ m % 3 ^ (j + 1) = 2 * 3 ^ j) ∧ R4A.killColumn m = none ∧
      (∀ L, R1A.ProperCut m L → R4D.Shadow (m % 3 ^ L) ∧ 5 ≤ m % 3 ^ L ∧ m % 3 ^ L < m) ∧
      (R8A.v2 (4 ^ m) = 2 * m ∧ 4 ^ m < 3 ^ (2 * m)) ∧
      (5 * m / 4 < R4A.D (4 ^ m) ∧ R4A.D (4 ^ m) ≤ 2 * m - 3) ∧
      R8A.countEq 0 (R8A.runsOf (4 ^ m)) % 2 = 0 ∧
      (∀ L, R8A.runsOf (4 ^ m) ≠ [L]) ∧
      (∃ m0, R8A.AllGE m0 (R8A.runsOf (4 ^ m)) ∧ 2 ≤ R8A.countEq m0 (R8A.runsOf (4 ^ m))) ∧
      (m % 3 = 0 → ∃ k, m = 3 * k ∧ k % 3 ≠ 2 ∧ k % 9 ≠ 1 ∧ R6C.F0 (4 ^ k) ∧ d 0 (4 ^ k) = 1 ∧
        (4 ^ k % 9 = 1 ∨ 4 ^ k % 9 = 4) ∧
        d 2 (4 ^ m) = d 1 (4 ^ k) ∧ d 3 (4 ^ m) = (2 * d 1 (4 ^ k) + d 2 (4 ^ k)) % 3 ∧
        (R4D.Shadow k → d 1 (4 ^ k) = 1 → d 2 (4 ^ k) = 1 ∧ (d 3 (4 ^ k) = 1 → d 4 (4 ^ k) = 1))) ∧
      (∀ k, 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2) ∧ (∀ q, d q (R9A.cleanQuot m) ≠ 2) ∧
      R8C.OmegaTail m) ∧
    m % 3 ^ 14 ∈ R11B.levelUp 14 ∧
    R13A.uStarStream m ∧
    (∀ c k j, R11A.CoveredAnchor m c k j → j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1)) ∧
    (∃ c k j, R11A.CoveredAnchor m c k j) ∧
    (∀ p, R10A.carry4 (4 ^ m) p ≤ 1) ∧
    (∀ i, R10A.carry4 (4 ^ m) (i + 1) = d i (4 ^ m)) ∧
    (∀ i, d (i + 1) (4 ^ (m + 1)) = d (i + 1) (4 ^ m) + d i (4 ^ m)) ∧
    ∀ p, ¬ R10A.HappyCell (R10A.carry4 (4 ^ m) p) (d p (4 ^ m)) :=
  ⟨R9A.shadow_portrait m hm h, shadow_survivor_fourteen m h, shadow_stream m h,
    fun c k j hcov => (shadow_core_in_stratum m c k j hcov h).1, covered_anchor_exists m hm,
    fun p => shadow_carry_le m p h, fun i => shadow_carry_succ m i h,
    fun i => shadow_succ_digits m i h, fun p => shadow_no_happy m p h⟩

/-! ### Part 4 — the final ledger, proved -/

/-- THE LEDGER — THE HYPOTHESES THAT ARE THE GATE.  The cut selector, the state selector, the general
selector, the two faces (with and without the exclusion v ≠ 4), the conjunction of the three selector
lanes, the socket, the omega-shadow wave tail, the clean-word equation, the even-exponent statement,
the tree gate, the monolith's statement and the remaining content are each EQUIVALENT to the gate. -/
theorem ledger_equivalent :
    ((∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∃ L, R1A.ProperCut m L) ↔ R1D.Gate) ∧
    ((∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) ↔ R1D.Gate) ∧
    ((∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False) ↔
      R1D.Gate) ∧
    (((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate) ∧
    (((∀ v, 2 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate) ∧
    ((R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate) ∧
    (R6A.ustar_socket ↔ R1D.Gate) ∧
    (R8C.TailF ↔ R1D.Gate) ∧
    ((∀ m : Nat, 5 ≤ m → ∃ q, d q (R9A.cleanQuot m) = 2) ↔ R1D.Gate) ∧
    (R10A.EvenLoud ↔ R1D.Gate) ∧
    (R2B.TreeGate ↔ R1D.Gate) ∧
    (R1D.ErdosTernary2 ↔ R1D.Gate) ∧
    (R9A.RemainingContent ↔ R1D.Gate) :=
  ⟨cut_selector_iff_gate, state_selector_iff_gate, selector_iff_gate, faces_iff_gate,
    faces_full_iff_gate, lanes_iff_gate, R9A.gate_iff_socket.symm, R8C.tailF_iff_gate,
    R9A.gate_iff_clean_word_equation.symm, R10A.even_iff_gate, R9A.gate_iff_tree_gate.symm,
    R9A.gate_iff_erdos_ternary_2.symm, R9A.remaining_content_iff_gate⟩

/-- THE LEDGER — THE HYPOTHESES STRONGER THAN THE GATE.  The candidate kill bound `R7C.KillBound5`,
some sub-linear window (equivalently, the window f = id `R12B.WindowId`), the candidate ratio law
`R8A.TwoadicRatio` and the climb `R10A.Climb` each imply the gate; no converse is proved.  The kill
bound implies the window f = id, and the climb implies the even-exponent statement. -/
theorem ledger_stronger :
    (R7C.KillBound5 → R1D.Gate) ∧
    ((∃ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)) →
      R1D.Gate) ∧
    (R8A.TwoadicRatio → R1D.Gate) ∧
    (R10A.Climb → R1D.Gate) ∧
    (R7C.KillBound5 → R12B.WindowId) ∧
    ((∃ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)) ↔
      R12B.WindowId) ∧
    (R10A.Climb → R10A.EvenLoud) :=
  ⟨R7C.gate_of_kill_bound5,
    fun h => gate_of_window_id (sublinear_window_iff_window_id.mp h),
    R8A.gate_of_twoadic_ratio, R10A.gate_of_climb, window_id_of_kill_bound5,
    sublinear_window_iff_window_id, R10A.even_of_climb⟩

/-- THE LEDGER — THE REFUTED HYPOTHESES AND THEIR COUNTEREXAMPLES.  The candidate linear 2-adic law
`R8A.TwoadicLaw` is false (smallest counterexample x = 711 830 699 769 856, `R12B.twoadic_counterexample`:
quiet, 32 ternary digits, valuation 35); the kill bound from K = 1, `R4A.KillBound`, is false (K = 1
and K = 4 are quiet, `R7C.kill_bound_refuted`); the climb from K = 5 is false (4 ^ 7 owns no Happy
cell, `R12B.climb_from_five_refuted`); the two faces from v = 0 resp. v = 1 are false (4 ^ 0 = 1 and
4 ^ 4 = 256 are quiet, `R12B.face_zero_from_zero_refuted`, `R12B.face_one_from_one_refuted`).  Each
implication to the gate from a false hypothesis is vacuous. -/
theorem ledger_refuted :
    ¬ R8A.TwoadicLaw ∧ ¬ R4A.KillBound ∧
      ¬ (∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))) ∧
      ¬ (∀ v, ¬ R1D.quiet (4 ^ (3 * v))) ∧ ¬ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) :=
  ⟨R12B.twoadic_law_refuted, R7C.kill_bound_refuted, R12B.climb_from_five_refuted,
    R12B.face_zero_from_zero_refuted, R12B.face_one_from_one_refuted⟩

/-- THE OPEN CONVERSE OF THE CLIMB.  `R10A.ClimbOfEven` is the implication from the even-exponent
statement to the climb; since `R10A.EvenLoud` is the gate (`R10A.even_iff_gate`), it is the implication
from the gate to the climb — the converse of `R10A.gate_of_climb`.  It is not a hypothesis that implies
the gate (`climb_of_even_or_gate`). -/
theorem climb_of_even_iff_gate_imp_climb : R10A.ClimbOfEven ↔ (R1D.Gate → R10A.Climb) :=
  ⟨fun h hG => h (R10A.even_iff_gate.mpr hG), fun h hE => h (R10A.even_iff_gate.mp hE)⟩

/-- The open converse, as an equivalence: `ClimbOfEven` holds exactly when the climb is the gate. -/
theorem climb_of_even_iff_climb_iff_gate : R10A.ClimbOfEven ↔ (R10A.Climb ↔ R1D.Gate) :=
  ⟨fun h => ⟨R10A.gate_of_climb, fun hG => h (R10A.even_iff_gate.mpr hG)⟩,
    fun h hE => h.mpr (R10A.even_iff_gate.mp hE)⟩

/-- UNDER THE GATE THE OPEN CONVERSE GIVES THE CLIMB (`R12B.climb_of_even_is_converse`). -/
theorem climb_of_even_is_converse (hOpen : R10A.ClimbOfEven) (hG : R1D.Gate) : R10A.Climb :=
  hOpen (R10A.even_iff_gate.mpr hG)

/-- THE OPEN CONVERSE DOES NOT IMPLY THE GATE.  Either the gate holds, or `ClimbOfEven` holds
vacuously: if the gate fails, some exponent K ≥ 5 is a shadow, hence K ≥ 2187 (`R9A.shadow_ge_2187`)
and 8 ≤ K; the power 4 ^ K has no digit 2, so the climb fails at K (no Happy cell) and the even
statement fails at K, and the implication `EvenLoud → Climb` is void. -/
theorem climb_of_even_or_gate : R10A.ClimbOfEven ∨ R1D.Gate := by
  by_cases hG : R1D.Gate
  · exact Or.inr hG
  · refine Or.inl ?_
    have hex : ∃ K, 5 ≤ K ∧ R1D.quiet (4 ^ K) := by
      apply Classical.byContradiction
      intro hc
      exact hG (fun K hK hq => hc ⟨K, hK, hq⟩)
    obtain ⟨K, hK, hq⟩ := hex
    have hs : R4D.Shadow K := hq
    have h2187 : 2187 ≤ K := R9A.shadow_ge_2187 K hK hs
    have hne : ¬ R10A.EvenLoud := by
      intro hE
      obtain ⟨p, hd⟩ := hE K (by omega)
      exact hs p hd
    exact fun hE => absurd hE hne

/-!
### THE FINAL LEDGER

Every hypothesis of the lane that implies the gate `R1D.Gate := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)`, with
its exact Lean statement (one line, in the vocabulary of the module that proves the implication) and
its status in one word.  `quiet x` is `∀ p, d p x ≠ 2` in every module (`quiet_vocab`).  Every status
is a theorem of this file or of the lane; the theorem is named next to the status.

EQUIVALENT — the lane proves both directions (`ledger_equivalent`); the hypothesis is the open problem
in another vocabulary, and no computation can refute it (an instance would be a least counterexample).

 1. Cut selector — EQUIVALENT (`cut_selector_iff_gate`; at every instance refuted, `cut_selector_refuted_at_least`):
    `∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → ∃ L, R1A.ProperCut m L`
 2. State selector — EQUIVALENT (`state_selector_iff_gate`; at every instance its conclusion is refuted, `least_not_all_good`):
    `∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1`
 3. General selector — EQUIVALENT (`selector_iff_gate`):
    `∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False`
 4. The two faces — EQUIVALENT (`faces_iff_gate`; EQUIVALENT also without the exclusion v ≠ 4, `faces_full_iff_gate`):
    `(∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))`
 5. The three selector lanes (their conjunction; whether one lane alone implies the gate is open) — EQUIVALENT (`lanes_iff_gate`):
    `R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane`
    with
    `R6A.SixExclusionLane := ∀ m c k j, R6A.CoveredAnchor m c k j → ∀ s m', R6A.SixRider s m' → R6A.Thin s m' (j * 4 ^ c) → ¬ R4D.Shadow m`
    `R6A.ParityStaircaseLane := ∀ m c k j, R6A.CoveredAnchor m c k j → ∀ s m', R6A.PinnedRider s m' → R6A.Thin s m' (j * 4 ^ c) → ¬ R4D.Shadow m`
    `R6A.UstarLane := ∀ m, 5 ≤ m → R6A.UstarStratumCase m → ¬ R4D.Shadow m`
 6. The socket — EQUIVALENT (`R9A.gate_iff_socket`, `R6A.ustar_socket_iff`):
    `R6A.ustar_socket := ∀ c k j, (c = 0 ∨ c = 1 ∨ c = 4) → R6A.deg c ≤ k → j % 3 ≠ 0 → 5 ≤ c + 3 ^ k * j → ¬ R6A.UstarClean c k j`
 7. The omega-shadow wave tail — EQUIVALENT (`R9A.gate_iff_tailF`, `R8C.tailF_iff_gate`):
    `R8C.TailF := ∀ K, 500 < K → R8C.OmegaTail K → ∃ p, d p (4 ^ K) = 2`
 8. The clean-word equation — EQUIVALENT (`R9A.gate_iff_clean_word_equation`; `R9A.cleanQuot m := (4 ^ m - 1) / 3`):
    `∀ m : Nat, 5 ≤ m → ∃ q, d q (R9A.cleanQuot m) = 2`

STRONGER — the lane proves the implication to the gate and no converse (`ledger_stronger`); these
hypotheses say more than the gate and are the ones a computation can test.

 9. Kill bound — STRONGER (`R7C.gate_of_kill_bound5`; implies the window f = id, `window_id_of_kill_bound5`; kernel receipt 5 ≤ K < 501, `R12B.kill_bound5_consistent`):
    `R7C.KillBound5 := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2`
10. Sub-linear window — STRONGER (`R4A.gate_of_sublinear_window`; equivalent to the window f = id `R12B.WindowId := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2`, `sublinear_window_iff_window_id`):
    `∃ f : Nat → Nat, (∀ K, 5 ≤ K → f K ≤ K) ∧ (∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2)`
11. Ratio law — STRONGER (`R8A.gate_of_twoadic_ratio`; holds on every quiet x < 3 ^ 22 and at the counterexample of the linear law):
    `R8A.TwoadicRatio := ∀ x, R8A.quiet x → 1 ≤ x → 3 * R8A.v2 x ≤ 4 * R4A.D x`
12. Climb — STRONGER (`R10A.gate_of_climb`; kernel receipt 8 ≤ K < 200, `R12B.climb_consistent`; its converse is item 14):
    `R10A.Climb := ∀ K, 8 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))`

FALSE — refuted with a counterexample theorem (`ledger_refuted`); the implication to the gate is vacuous
and the hypothesis is no sufficient condition of the lane.

13. Linear 2-adic law — FALSE (`R12B.twoadic_law_refuted`; counterexample `R12B.twoadic_counterexample`: x = 711830699769856 is quiet, `R4A.D x = 32`, `R8A.v2 x = 35`); removed from the crown's `sufficient_conditions` in round r14c:
    `R8A.TwoadicLaw := ∀ x, R8A.quiet x → 1 ≤ x → R8A.v2 x ≤ R4A.D x + 2`
    Further refuted forms: the kill bound from K = 1, `R4A.KillBound := ∀ K, 1 ≤ K → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2` (K = 1 and K = 4 are quiet, `R7C.kill_bound_refuted`); the climb from K = 5 (K = 7, `R12B.climb_from_five_refuted`); the faces from v = 0 resp. v = 1 (`R12B.face_zero_from_zero_refuted`, `R12B.face_one_from_one_refuted`).

CONVERSE — the one entry of the brief's list that is not a hypothesis implying the gate.

14. `R10A.ClimbOfEven := R10A.EvenLoud → R10A.Climb` — CONVERSE: it is the implication `R1D.Gate → R10A.Climb` (`climb_of_even_iff_gate_imp_climb`), i.e. `R10A.Climb ↔ R1D.Gate` (`climb_of_even_iff_climb_iff_gate`); under the gate it gives the climb (`climb_of_even_is_converse`); it does not imply the gate, since `R10A.ClimbOfEven ∨ R1D.Gate` is a theorem (`climb_of_even_or_gate`).  Open: it holds for every K < 3 ^ 12 (exact arithmetic) and in the kernel for 8 ≤ K < 200.

Exact arithmetic (`../scripts/r14c_check.py`, all K < 3 ^ 12, all MATCH, 0 MISMATCH): the shadows
below 3 ^ 12 are exactly 0, 1, 4, so the gate and every EQUIVALENT hypothesis hold on that range and
the three selector hypotheses have no instance; the STRONGER hypotheses hold on the range (kill bound,
window f = id, climb, ratio law); the refuted forms fail exactly at their counterexamples; the new
portrait conjuncts hold on the shadows 0, 1, 4 (exact integers) and their ingredients on every
exponent below 3 ^ 12.
-/

/-! ### Audit: axioms of the theorems of this file -/

#print axioms quiet_vocab
#print axioms faces_curried_iff_conj
#print axioms twoadic_status_corrected
#print axioms cut_selector_iff_gate
#print axioms cut_selector_refuted_at_least
#print axioms state_selector_iff_gate
#print axioms least_not_all_good
#print axioms selector_iff_gate
#print axioms faces_iff_gate
#print axioms faces_full_iff_gate
#print axioms lanes_of_gate
#print axioms lanes_iff_gate
#print axioms gate_of_window_id
#print axioms window_id_of_kill_bound5
#print axioms sublinear_window_iff_window_id
#print axioms shadow_survivor_fourteen
#print axioms shadow_stream
#print axioms shadow_core_in_stratum
#print axioms covered_anchor_exists
#print axioms shadow_carry_le
#print axioms shadow_carry_succ
#print axioms shadow_succ_digits
#print axioms shadow_no_happy
#print axioms shadow_of_kill_column
#print axioms shadow_portrait_full
#print axioms ledger_equivalent
#print axioms ledger_stronger
#print axioms ledger_refuted
#print axioms climb_of_even_iff_gate_imp_climb
#print axioms climb_of_even_iff_climb_iff_gate
#print axioms climb_of_even_is_converse
#print axioms climb_of_even_or_gate

end R14C
