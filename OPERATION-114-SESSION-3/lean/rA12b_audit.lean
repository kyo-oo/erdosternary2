/-
rA12b_audit.lean — SELECTOR ROUND r12b — AUDIT OF THE UNPROVED HYPOTHESES THAT IMPLY THE GATE, AND OF THE
CONSISTENCY RECEIPTS (Operation 114, session 3).

Lean 4.33.0-rc2 core only.  This file imports every module of the lane that sorts before it.  It
determines, for each hypothesis H of the lane that implies the gate `R1D.Gate`, whether H is
EQUIVALENT to the gate, STRONGER than it, or FALSE, using the lane's theorems and kernel receipts
only; it collects the receipts that show that no hypothesis is refuted on the range where the kernel
can test it; and it records the one hypothesis that is false beyond that range.  No placeholders, no
new axioms, no kernel-bypass tactics, no `exponentiation.threshold` (the kernel evaluations below
form 3 ^ 38 at most and 4 ^ K for K < 12).  The option `maxRecDepth` is raised for the 501-case
kernel receipts, as in r4a_kill.lean and r6b_distances.lean.

Vocabulary of the lane.  `d p x = x / 3 ^ p % 3` (LSB-indexed ternary digit); each of the modules
R1A, R1B, R1D, R4D, R8A defines `quiet x := ∀ p, d p x ≠ 2` (the same expression); a SHADOW is
`R4D.Shadow m := R4D.quiet (4 ^ m)`; `R4A.D K` is the number of ternary digits of K; `R8A.v2` is the
2-adic valuation; `R10A.carry4` and `R10A.HappyCell` are the carry and the Happy cell of the climb.

THE AUDIT TABLE (hypothesis | exact statement | tested range | status | relation to the gate).
Every range was tested by exact arithmetic (`../scripts/r12b_audit.py`, `python3 -I`); every relation
marked "proved" is a theorem of this file or of the lane.

 1  Cut selector        | ∀ m, 5 ≤ m → quiet (4^m) → least m → ∃ L, ProperCut m L
                        | an instance is a least counterexample: none exists unless the gate fails
                        | not refutable by an instance | EQUIVALENT to the gate (proved,
                          `cut_selector_iff_gate`); at every instance it is refuted
                          (`cut_selector_refuted_at_least`)
 2  State selector      | ∀ m, 6 ≤ m → quiet (4^m) → least m → ∀ k, alt (4^m) k ∈ {0, 1}
                        | same | EQUIVALENT (proved, `state_selector_iff_gate`); at every instance its
                          conclusion is refuted (`least_not_all_good`)
 3  General selector    | ∀ m, 5 ≤ m → least m → quiet (4^m) → False
                        | same | EQUIVALENT (proved, `selector_iff_gate`)
 4  Two faces h1 ∧ h0   | (∀ v ≥ 2, v ≠ 4 → ¬ quiet (4^(3v+1))) ∧ (∀ v ≥ 1 → ¬ quiet (4^(3v)))
                        | all v with 3 v + 1 < 3 ^ 16 | holds | EQUIVALENT (proved, `faces_iff_gate`);
                          each face alone is a consequence of the gate (`face_zero_of_gate`,
                          `face_one_of_gate`); the exclusion v ≠ 4 is unnecessary (`faces_full_iff_gate`)
 5  Three lanes         | SixExclusionLane ∧ ParityStaircaseLane ∧ UstarLane (r6a_selector)
                        | no lane instance below 3 ^ 12 (every covered core fails level 15)
                        | not refutable by an instance below 3 ^ 12 | each lane is a consequence of the
                          gate (`lanes_of_gate`); the conjunction is EQUIVALENT (proved, `lanes_iff_gate`);
                          under `NoThinCore` the stratum lane alone is the gate
 6  KillBound5          | ∀ K, 5 ≤ K → ∃ p, p ≤ 3 D K + 3 ∧ d p (4^K) = 2
                        | all K < 3 ^ 16 (5 ≤ K < 501 in the kernel) | holds; equality at K = 567 and
                          K = 124984 only | STRONGER: implies the gate (`R7C.gate_of_kill_bound5`) and
                          the window f = id (`window_id_of_kill_bound5`); no converse is proved.  The
                          form from K = 1 (`R4A.KillBound`) is FALSE at K = 1 and 4
 7  Sub-linear window   | ∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4^K) = 2 for an f with f K ≤ K; the weakest
                        | instance is f = id (`WindowId`)   | all K < 3 ^ 16 | holds | STRONGER
                          (`gate_of_window_id`); weaker than KillBound5
 8  Climb               | ∀ K, 8 ≤ K → ∃ p ≥ 3, HappyCell (carry4 (4^K) p) (d p (4^K))
                        | all K < 3 ^ 16 | holds (largest first Happy column 96) | STRONGER
                          (`R10A.gate_of_climb`); the converse is the open `R10A.ClimbOfEven`
                          (`climb_of_even_is_converse`); the form from K = 5 is FALSE at 5, 6, 7
                          (`climb_from_five_refuted`)
 9  TwoadicLaw          | ∀ x, quiet x → 1 ≤ x → v2 x ≤ D x + 2
                        | every quiet x < 3 ^ 22 (holds), then a meet-in-the-middle search through
                          D x ≤ 44 | FALSE: smallest counterexample x = 711 830 699 769 856 =
                          10110100101100110101001000110011₃, D x = 32, v2 x = 35 (`twoadic_law_refuted`);
                          the implication `R8A.gate_of_twoadic_law` is VACUOUS, like
                          `R4A.gate_of_kill_bound`.  No linear law v2 x ≤ D x + c with c ≤ 8 holds
                          (`twoadic_linear_eight_refuted`: x = 667 799 382 246 031 360, D = 38, v2 = 47)
10  TwoadicRatio        | ∀ x, quiet x → 1 ≤ x → 3 v2 x ≤ 4 D x
                        | the same ranges | holds (closest: 3 · 47 = 141 ≤ 4 · 38 = 152) | STRONGER
                          (`R8A.gate_of_twoadic_ratio`); no converse is proved; the linear law gave the
                          ratio law from 6 digits on (`twoadic_ratio_of_law`), so it was the first to fall
11  Socket, TailF, clean-word equation, remaining content, even form, TreeGate, ErdosTernary2
                        | see r9a_crown.lean | EQUIVALENT (proved in the lane)

The hypotheses 1 to 4 are displayed as "stronger than the gate" in the crown of r9a_crown.lean ("no
converse is proved in the lane").  Their converse is immediate: under the gate their hypotheses have no
instance (1, 2, 3) or their conclusion is the gate itself (4).  They are the open problem in another
vocabulary and no computation can refute them: an instance would be a least counterexample.  The
hypotheses 5 to 10 say more than the gate; they are the ones a computation can refute.  The receipts of
Part 5 record that none is refuted where the kernel can look; the refutations of Part 4 record what the
kernel range cannot see: `R4A.KillBound` (K = 1, 4), the climb from K = 5 (K = 5, 6, 7), the faces
from v = 0 resp. v = 1, and the linear 2-adic law (x = 711 830 699 769 856, beyond 3 ^ 22).

Exact arithmetic (`../scripts/r12b_audit.py`; all checks MATCH, 0 MISMATCH):
  A. every K < 3 ^ 16 = 43 046 721: the quiet exponents are 0, 1, 4; c (K) ≤ 3 D K + 3 for 5 ≤ K
     (equality at 567 and 124984; the largest kill column is 42, at K = 4538457); c (K) ≤ K for
     5 ≤ K; the two faces; every 8 ≤ K owns a Happy cell at a column ≥ 3 (the largest first Happy
     column is 96, at K = 33577220); 3 D K + 3 < 2 K.
  B. every quiet x < 3 ^ 22 (4 194 303 numbers): v2 x ≤ D x + 2 and 3 v2 x ≤ 4 D x, both attained at
     x = 256.  The meet-in-the-middle search through D x ≤ 44: the linear law fails from D x = 32 on
     (one counterexample with 32 digits, then the multiples by 3 of three cores with 38, 38 and 43
     digits), the ratio law has no violation.
  C. the rider cores of the six riders do not stabilise through level 60 (the level-60 core of
     each rider differs from its core at every level below 60); no natural core j · 4 ^ c
     (j < 3 ^ 12, 3 ∤ j, c ∈ {0, 1, 4}) agrees with a rider core beyond level 14; every covered core
     of an exponent m < 3 ^ 12 (710 772 covered anchors) fails the level-15 congruence of all six
     riders (the comment `lanes_consistent_below_14` below).
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1c_tree_gate
import r1d_statement
import r3a_descent
import r4a_kill
import r4d_element
import r6a_selector
import r7b_modpow
import r7c_records
import r8a_twoadic
import r8c_omegatail
import r9a_crown
import r9z_r10b_rider_lanes
import rA10a_climb
import r10b_rider

-- The 501-case kernel receipts nest 501 bounded-quantifier steps; the recursion depth of the
-- evaluator is raised for them (as in r4a_kill.lean and r6b_distances.lean).
set_option maxRecDepth 8192

namespace R12B

/-! ### Part 1 — the selector hypotheses are the gate -/

/-- THE CUT SELECTOR IS THE GATE.  The hypothesis of `R1A.gate_of_cut_selector` — every least
counterexample m ≥ 5 (quiet, with no quiet exponent in [5, m)) has a proper cut — holds exactly when
the gate holds.  The direction → is the lane's theorem; the direction ← is immediate: under the gate no
exponent m ≥ 5 is quiet, so the hypothesis has no instance. -/
theorem cut_selector_iff_gate :
    (∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∃ L, R1A.ProperCut m L) ↔ R1D.Gate :=
  ⟨R1A.gate_of_cut_selector, fun hG m hm hq _ => absurd hq (hG m hm)⟩

/-- AT EVERY INSTANCE THE CUT SELECTOR IS REFUTED.  A least counterexample m has no proper cut at any
depth (`R1A.least_counterexample_no_cut`): the hypothesis of the cut selector, at its only possible
instances, asserts the negation of a theorem of the lane. -/
theorem cut_selector_refuted_at_least (m : Nat) (hm : 5 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) : ¬ ∃ L, R1A.ProperCut m L :=
  fun ⟨L, hL⟩ => R1A.least_counterexample_no_cut m hm hq hleast L hL

/-- EVERY LEAST COUNTEREXAMPLE m ≥ 6 HAS A BAD ALTERNATING STATE.  The predecessor power 4 ^ (m − 1) is
loud (m − 1 ≥ 5 lies below m), so 4 ^ m = 4 · 4 ^ (m − 1) is not a good-state number
(`R1B.div_four_iff`): the alternating states of 4 ^ m do not all lie in {0, 1}.  Hence the conclusion
of the state selector is refuted at every least counterexample m ≥ 6. -/
theorem least_not_all_good (m : Nat) (hm : 6 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) :
    ¬ ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1 := by
  -- The binder `hq` belongs to the statement (m is a least counterexample, hence quiet);
  -- the argument itself needs only the loudness of the predecessor power.
  have _hq : R1A.quiet (4 ^ m) := hq
  intro hall
  have hx : 4 ^ m = 4 * 4 ^ (m - 1) := pow4_pred m (by omega)
  have hq' : R1A.quiet (4 ^ (m - 1)) := (R1B.div_four_iff (4 ^ m) (4 ^ (m - 1)) hx).mpr hall
  exact least_predecessor_loud m hm hleast hq'

/-- THE STATE SELECTOR IS THE GATE.  The hypothesis of `gate_of_state_selector` (r3a_descent.lean) —
every least counterexample m ≥ 6 keeps all its alternating states inside {0, 1} — holds exactly when
the gate holds: → is the lane's theorem, ← is immediate (no exponent m ≥ 6 is quiet under the gate). -/
theorem state_selector_iff_gate :
    (∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
        ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) ↔ R1D.Gate :=
  ⟨gate_of_state_selector, fun hG m _ hq _ => absurd hq (hG m (by omega))⟩

/-- THE GENERAL SELECTOR IS THE GATE.  The hypothesis of `R1A.gate_of_selector` — every least
counterexample m ≥ 5 is refuted — holds exactly when the gate holds (→ the lane's theorem, ← immediate). -/
theorem selector_iff_gate :
    (∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → R1A.quiet (4 ^ m) → False) ↔
      R1D.Gate :=
  ⟨R1A.gate_of_selector, fun hG m hm _ hq => hG m hm hq⟩

/-! ### Part 2 — the two faces are the gate -/

/-- FACE σ = 0 IS A CONSEQUENCE OF THE GATE: every v ≥ 1 gives a loud 4 ^ (3 v).  For v = 1 the power
4 ^ 3 = 64 = 2101₃ is loud (`R1A.loud_three`); for v ≥ 2 the exponent 3 v is at least 6 and the gate
applies.  So the hypothesis h0 of `R1D.gate_of_faces` cannot fail when the gate holds. -/
theorem face_zero_of_gate (hG : R1D.Gate) : ∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)) := by
  intro v hv
  by_cases hv1 : v = 1
  · subst hv1
    exact R1A.loud_three
  · exact hG (3 * v) (by omega)

/-- FACE σ = 1 IS A CONSEQUENCE OF THE GATE, WITHOUT THE EXCLUSION v = 4: every v ≥ 2 gives a loud
4 ^ (3 v + 1) (the exponent is at least 7).  The lane's hypothesis h1 excludes v = 4, i.e. K = 13, and
`R1D.not_quiet_pow4_of_faces` disposes of that exponent by the receipt `R1D.kill_K13`; the exclusion
is harmless (the conjunction is still the gate) and unnecessary. -/
theorem face_one_of_gate (hG : R1D.Gate) : ∀ v, 2 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1)) :=
  fun v hv => hG (3 * v + 1) (by omega)

/-- THE TWO FACES OF `R1D.gate_of_faces` ARE THE GATE: (h1 ∧ h0) → Gate is the lane's certificate,
and each face follows from the gate. -/
theorem faces_iff_gate :
    ((∀ v, 2 ≤ v → v ≠ 4 → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧
      (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔ R1D.Gate :=
  ⟨fun h => R1D.gate_of_faces h.1 h.2,
   fun hG => ⟨fun v hv _ => face_one_of_gate hG v hv, face_zero_of_gate hG⟩⟩

/-- THE TWO FACES WITHOUT THE EXCLUSION ARE THE GATE AS WELL. -/
theorem faces_full_iff_gate :
    ((∀ v, 2 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v)))) ↔
      R1D.Gate :=
  ⟨fun h => R1D.gate_of_faces (fun v hv _ => h.1 v hv) h.2,
   fun hG => ⟨face_one_of_gate hG, face_zero_of_gate hG⟩⟩

/-- THE FACE σ = 0 FROM v = 0 IS REFUTED (4 ^ (3 · 0) = 1 is quiet), so the face cannot start
below 1. -/
theorem face_zero_from_zero_refuted : ¬ (∀ v, ¬ R1D.quiet (4 ^ (3 * v))) := by
  intro h
  exact h 0 (R1D.quiet_pow_two_zero)

/-- THE FACE σ = 1 FROM v = 1 IS REFUTED (4 ^ (3 · 1 + 1) = 4 ^ 4 = 256 is quiet), so the face
cannot start below 2. -/
theorem face_one_from_one_refuted : ¬ (∀ v, 1 ≤ v → ¬ R1D.quiet (4 ^ (3 * v + 1))) := by
  intro h
  exact h 1 (by decide) (by
    have h4 : (3 : Nat) * 1 + 1 = 4 := by decide
    rw [h4]
    exact R1D.quiet_pow_two_eight)

/-! ### Part 3 — the three selector lanes -/

/-- EACH LANE IS A CONSEQUENCE OF THE GATE.  Under the gate no exponent m ≥ 5 is a shadow, so the
conclusion `¬ Shadow m` of every lane instance with 5 ≤ m is free (`R9A.gate_iff_no_shadow`); the
exponents m < 5 are disposed of by the lane itself: below 5 the covered cores are 1, 2 and 4 and none
of them is a rider core, so the lane on m ≥ 5 is the lane (`R10B.six_exclusion_lane5_iff`,
`R10B.parity_staircase_lane5_iff`). -/
theorem lanes_of_gate (hG : R1D.Gate) :
    R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane :=
  ⟨R10B.six_exclusion_lane5_iff.mp
      (fun m _ _ _ _ hm _ _ _ _ => R9A.gate_iff_no_shadow.mp hG m hm),
   R10B.parity_staircase_lane5_iff.mp
      (fun m _ _ _ _ hm _ _ _ _ => R9A.gate_iff_no_shadow.mp hG m hm),
   fun m hm _ => R9A.gate_iff_no_shadow.mp hG m hm⟩

/-- THE THREE LANES TOGETHER ARE THE GATE.  The dispatch `R6A.no_shadow_of_dispatch` turns the three
lanes into the universal non-shadow statement, which is the gate; conversely each lane follows from
the gate (`lanes_of_gate`).  The conjunction is therefore the open problem in the vocabulary of the
selector; whether a single lane implies the gate is not proved. -/
theorem lanes_iff_gate :
    (R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate :=
  ⟨fun h => R9A.gate_iff_no_shadow.mpr (R6A.no_shadow_of_dispatch h.1 h.2.1 h.2.2), lanes_of_gate⟩

/-- NO NATURAL THIN CORE.  The thin lock of the monolith (`R6A.Thin`) has no natural solution u for
any of its six riders.  By `R10B.thin_iff_all_levels` this says that no rider core `R10B.riderCore s m'`
stabilises to a natural number: the 3-adic number ± m' / (2 Λ), with Λ the tower limit of the cascade
units e s, is not a natural number.  Not proved.  Exact arithmetic (`../scripts/r12b_audit.py`, part
C): through level 60 no rider core stabilises — the level-60 core of each rider differs from its core
at every level below 60. -/
def NoThinCore : Prop :=
  ∀ s m' u : Nat, (R6A.SixRider s m' ∨ R6A.PinnedRider s m') → ¬ R6A.Thin s m' u

/-- UNDER `NoThinCore` THE TWO CITATION CASES ARE EMPTY: every m lies in the kernel case or in the
u*-stratum (`R6A.selector_exactly_one`). -/
theorem cases_of_no_thin_core (hnt : NoThinCore) (m : Nat) :
    ¬ R6A.SixExclusionCase m ∧ ¬ R6A.ParityStaircaseCase m := by
  constructor
  · intro h
    obtain ⟨-, c, -, j, -, s, m', hr, hthin⟩ := h
    exact hnt s m' (j * 4 ^ c) (Or.inl hr) hthin
  · intro h
    obtain ⟨-, -, c, -, j, -, s, m', hr, hthin⟩ := h
    exact hnt s m' (j * 4 ^ c) (Or.inr hr) hthin

/-- UNDER `NoThinCore` THE TWO CITATION LANES ARE VACUOUS: every instance carries a thin core. -/
theorem lanes_of_no_thin_core (hnt : NoThinCore) :
    R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane :=
  ⟨fun _ c _ j _ s m' hr hthin _ => hnt s m' (j * 4 ^ c) (Or.inl hr) hthin,
   fun _ c _ j _ s m' hr hthin _ => hnt s m' (j * 4 ^ c) (Or.inr hr) hthin⟩

/-- UNDER `NoThinCore` THE STRATUM LANE ALONE IS THE GATE: the two citation cases are empty, so the
dispatch needs the kernel case (dead, `R6A.kernel_case_dead`) and the stratum lane only. -/
theorem gate_of_ustar_lane_of_no_thin_core (hnt : NoThinCore) (h : R6A.UstarLane) : R1D.Gate :=
  R9A.gate_iff_no_shadow.mpr
    (R6A.no_shadow_of_dispatch (lanes_of_no_thin_core hnt).1 (lanes_of_no_thin_core hnt).2 h)

/-! ### Part 4 — the quantitative hypotheses: KillBound5, the window, the climb, the 2-adic laws -/

/-- THE WINDOW f = id: the weakest instance of `R4A.gate_of_sublinear_window` (every f of the theorem
satisfies f K ≤ K, so its hypothesis implies this one).  Every exponent K ≥ 5 has the digit 2 in a
column at most K. -/
def WindowId : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2

/-- THE GATE FROM THE WINDOW f = id. -/
theorem gate_of_window_id (h : WindowId) : R1D.Gate :=
  R4A.gate_of_sublinear_window (fun K => K) (fun K _ => Nat.le_refl K) h

/-- Arithmetic: 3 * n + 6 ≤ 3 ^ n for n ≥ 3 (15 ≤ 27 at n = 3; each step adds 3 to the left side and
multiplies the right side by 3, which adds at least 2 · 27 ≥ 3 + 9). -/
theorem bound_le_three_pow (n : Nat) (hn : 3 ≤ n) : 3 * n + 6 ≤ 3 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
      have hpow : 3 ^ (k + 1 + 3) = 3 * 3 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
      have h : 9 ≤ 2 * 3 ^ (k + 3) := by
        have hle := R1C.three_pow_le_of_le (show 2 ≤ k + 3 from by omega)
        rw [show (3 : Nat) ^ 2 = 9 from by decide] at hle
        omega
      omega

/-- KERNEL RECEIPT (12 exponents): for 5 ≤ K < 12 the columns 0 .. K of 4 ^ K contain the digit 2. -/
theorem window_id_small_kernel :
    ∀ K, K < 12 → 5 ≤ K → (R4A.firstTwoFrom 0 (K + 1) K).isSome = true := by
  decide

/-- The receipt in existential form. -/
theorem window_id_small : ∀ K, 5 ≤ K → K < 12 → ∃ p, p ≤ K ∧ d p (4 ^ K) = 2 := by
  intro K hK hK12
  obtain ⟨p, hp⟩ := R4A.firstTwoFrom_isSome 0 (K + 1) K (window_id_small_kernel K hK12 hK)
  obtain ⟨_, hp1, hp2, _⟩ := R4A.firstTwoFrom_some 0 (K + 1) K p hp
  exact ⟨p, by omega, hp2⟩

/-- `KillBound5` IMPLIES THE WINDOW f = id.  Where 3 * D K + 3 ≤ K the witness of the bound serves.
The exponents K ≥ 5 with 3 * D K + 3 > K are below 12 (D K ≤ 2: K < 3 ^ D K ≤ 9; D K = 3: K < 12;
D K ≥ 4: 3 * D K + 3 = 3 * (D K − 1) + 6 ≤ 3 ^ (D K − 1) ≤ K by `bound_le_three_pow` and
`R4A.three_pow_digits_le`), and the kernel receipt `window_id_small` covers them.  So the candidate
kill bound is stronger than the weakest sub-linear window. -/
theorem window_id_of_kill_bound5 (h : R7C.KillBound5) : WindowId := by
  intro K hK
  by_cases hle : 3 * R4A.D K + 3 ≤ K
  · obtain ⟨p, hp, hd⟩ := h K hK
    exact ⟨p, by omega, hd⟩
  · have hK12 : K < 12 := by
      rcases Nat.lt_or_ge (R4A.D K) 3 with hD2 | hD3
      · have hlt : K < 3 ^ R4A.D K := R4A.lt_three_pow_digits K
        have hle2 : 3 ^ R4A.D K ≤ 3 ^ 2 := R1C.three_pow_le_of_le (by omega)
        rw [show (3 : Nat) ^ 2 = 9 from by decide] at hle2
        omega
      · rcases Nat.lt_or_ge (R4A.D K) 4 with hD3eq | hD4
        · omega
        · have hge : 3 ^ (R4A.D K - 1) ≤ K := R4A.three_pow_digits_le K (by omega)
          have hb := bound_le_three_pow (R4A.D K - 1) (by omega)
          omega
    exact window_id_small K hK hK12

/-- THE STATUS OF THE CANDIDATE KILL BOUND.  The form of round 4, `R4A.KillBound`, is false (K = 1
and K = 4 are quiet), so its implication to the gate is vacuous; the corrected `R7C.KillBound5`
implies the gate (`R7C.gate_of_kill_bound5`) and the window f = id.  No converse is proved: a proof
of `Gate → KillBound5` would bound the kill column of every loud exponent, which no theorem of the
lane does. -/
theorem kill_bound_status :
    ¬ R4A.KillBound ∧ (R7C.KillBound5 → R1D.Gate) ∧ (R7C.KillBound5 → WindowId) :=
  ⟨R7C.kill_bound_refuted, R7C.gate_of_kill_bound5, window_id_of_kill_bound5⟩

/-- THE CLIMB FROM K = 5 IS REFUTED: 4 ^ 7 owns no Happy cell at all (`R10A.no_happy_seven`), so the
climb must start at 8 (4 ^ 5 and 4 ^ 6 own one, at column 2 only: `R10A.happy_five_six_seven`). -/
theorem climb_from_five_refuted :
    ¬ (∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))) := by
  intro h
  obtain ⟨p, _, hcell⟩ := h 7 (by decide)
  exact R10A.no_happy_seven p hcell

/-- THE CLIMB IS STRONGER THAN THE GATE (`R10A.gate_of_climb`); THE CONVERSE IS `R10A.ClimbOfEven`.
Since `EvenLoud` is the gate (`R10A.even_iff_gate`), the open implication of rA10a_climb.lean is
exactly `Gate → Climb`. -/
theorem climb_of_even_is_converse (hOpen : R10A.ClimbOfEven) (hG : R1D.Gate) : R10A.Climb :=
  hOpen (R10A.even_iff_gate.mpr hG)

/-- THE SMALLEST COUNTEREXAMPLE TO THE CANDIDATE LINEAR 2-ADIC LAW.  The number
x = 711 830 699 769 856 = 10110100101100110101001000110011₃ is quiet (its 32 ternary digits are 0 or 1),
it is positive, its 2-adic valuation is 35 (x = 2 ^ 35 · 20 717 with 20 717 odd) and it has 32 ternary
digits (3 ^ 31 ≤ x < 3 ^ 32).  Kernel evaluation on closed numerals. -/
theorem twoadic_counterexample :
    R8A.quiet 711830699769856 ∧ 1 ≤ 711830699769856 ∧ R8A.v2 711830699769856 = 35 ∧
      R4A.D 711830699769856 = 32 := by
  have hx : (711830699769856 : Nat) < 3 ^ 32 := by decide
  refine ⟨(R8A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt _ 32 hx (by decide)), by decide, ?_, ?_⟩
  · exact R8A.v2_eq_of_dvd_of_odd (m := 35) (by decide) (by decide)
  · rw [R4A.D_fuel 32 711830699769856 hx]
    decide

/-- REFUTED: THE CANDIDATE LINEAR 2-ADIC LAW.  `R8A.TwoadicLaw` asks for v2 x ≤ D x + 2 for every
quiet x ≥ 1; at x = 711 830 699 769 856 the valuation is 35 and the digit count 32.  The implication
`R8A.gate_of_twoadic_law : TwoadicLaw → Gate` is therefore vacuous, like `R4A.gate_of_kill_bound`.
The law held on every quiet number below 3 ^ 22 (exact arithmetic, r8a_twoadic.lean); the smallest
counterexample has 32 ternary digits.  The candidate 2-adic law that survives is the ratio law
`R8A.TwoadicRatio` (`twoadic_ratio_at_counterexample`). -/
theorem twoadic_law_refuted : ¬ R8A.TwoadicLaw := by
  intro h
  obtain ⟨hq, h1, hv, hD⟩ := twoadic_counterexample
  have hle := h 711830699769856 hq h1
  rw [hv, hD] at hle
  omega

/-- THE RATIO LAW HOLDS AT THE SMALLEST COUNTEREXAMPLE OF THE LINEAR LAW: 3 · 35 = 105 ≤ 4 · 32 = 128. -/
theorem twoadic_ratio_at_counterexample :
    3 * R8A.v2 711830699769856 ≤ 4 * R4A.D 711830699769856 := by
  obtain ⟨_, _, hv, hD⟩ := twoadic_counterexample
  rw [hv, hD]
  decide

/-- REFUTED: NO LINEAR LAW v2 x ≤ D x + c WITH c ≤ 8.  The number x = 667 799 382 246 031 360 =
11110010110101101110101010110010110001₃ is quiet, has 38 ternary digits and the 2-adic valuation
47 = 38 + 9 (x = 2 ^ 47 · 4 745 with 4 745 odd).  The linear laws fail by an unbounded excess in the
data (`../scripts/r12b_audit.py`); the ratio law 3 · v2 x ≤ 4 · D x is the candidate that survives
(3 · 47 = 141 ≤ 4 · 38 = 152 at this x; no violation through D x = 44). -/
theorem twoadic_linear_eight_refuted :
    ¬ (∀ x, R8A.quiet x → 1 ≤ x → R8A.v2 x ≤ R4A.D x + 8) := by
  intro h
  have hx : (667799382246031360 : Nat) < 3 ^ 38 := by decide
  have hq : R8A.quiet 667799382246031360 :=
    (R8A.quiet_iff_r1d _).mpr (R1D.quiet_of_lt _ 38 hx (by decide))
  have hv : R8A.v2 667799382246031360 = 47 :=
    R8A.v2_eq_of_dvd_of_odd (m := 47) (by decide) (by decide)
  have hD : R4A.D 667799382246031360 = 38 := by
    rw [R4A.D_fuel 38 667799382246031360 hx]
    decide
  have hle := h 667799382246031360 hq (by decide)
  rw [hv, hD] at hle
  omega

/-- THE STATUS OF THE TWO CANDIDATE 2-ADIC LAWS: the linear law is false, the ratio law implies the
gate (`R8A.gate_of_twoadic_ratio`); no converse is proved. -/
theorem twoadic_status : ¬ R8A.TwoadicLaw ∧ (R8A.TwoadicRatio → R1D.Gate) :=
  ⟨twoadic_law_refuted, R8A.gate_of_twoadic_ratio⟩

/-- From 6 digits on the linear law gives the ratio law (3 · (D x + 2) ≤ 4 · D x); up to 6 digits the
ratio law gives the linear law (4 · D x ≤ 3 · D x + 6).  Neither law implies the other on all quiet
numbers: the ratio law is the sharper one below 6 digits, the linear law from 6 digits on (both are
attained at x = 256, with 6 digits) — which is why the linear law is the first to fail. -/
theorem twoadic_ratio_of_law (x : Nat) (hD : 6 ≤ R4A.D x) (h : R8A.v2 x ≤ R4A.D x + 2) :
    3 * R8A.v2 x ≤ 4 * R4A.D x := by
  omega

/-- Up to 6 digits the ratio law gives the linear law. -/
theorem twoadic_law_of_ratio (x : Nat) (hD : R4A.D x ≤ 6) (h : 3 * R8A.v2 x ≤ 4 * R4A.D x) :
    R8A.v2 x ≤ R4A.D x + 2 := by
  omega

/-! ### Part 5 — the consistency receipts -/

/-- KERNEL RECEIPT (501 cases, `R7C.kill_bound5_501`): the candidate kill bound holds for every
exponent 5 ≤ K < 501. -/
theorem kill_bound5_consistent :
    ∀ K, 5 ≤ K → K < 501 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2 :=
  R7C.kill_bound5_501

/-- KERNEL RECEIPT (192 exponents, `R10A.happy_first_two`): the climb holds for every exponent
8 ≤ K < 200, with the Happy cell in the columns 3 .. 40. -/
theorem climb_consistent : ∀ K, 8 ≤ K → K < 200 →
    ∃ p, 3 ≤ p ∧ p ≤ 40 ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K)) :=
  R10A.happy_first_two

/-- THE 2-ADIC VALUATION ON FUEL: a structural recursion (on the fuel) that computes the lane's
valuation `R8A.v2` (defined by well-founded recursion) for every n < 2 ^ f. -/
def v2f : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n + 1 => if (n + 1) % 2 = 0 then v2f f ((n + 1) / 2) + 1 else 0

/-- THE VALUATION ON FUEL IS THE LANE'S VALUATION.  For n < 2 ^ f the structural recursion computes
`R8A.v2 n` (the recursion steps `R8A.v2_of_dvd` and `R8A.v2_of_not_dvd` are the two branches). -/
theorem v2f_eq : ∀ (f n : Nat), n < 2 ^ f → v2f f n = R8A.v2 n := by
  intro f
  induction f with
  | zero =>
      intro n hn
      rw [Nat.pow_zero] at hn
      obtain rfl : n = 0 := by omega
      simp only [v2f, R8A.v2]
  | succ f ih =>
      intro n hn
      rw [Nat.pow_succ] at hn
      cases n with
      | zero => simp only [v2f, R8A.v2]
      | succ m =>
          have hlt : (m + 1) / 2 < 2 ^ f := by
            have h1 : 1 ≤ m + 1 := Nat.succ_pos m
            omega
          simp only [v2f]
          by_cases hd : (m + 1) % 2 = 0
          · rw [if_pos hd, ih _ hlt, R8A.v2_of_dvd hd]
          · rw [if_neg hd, R8A.v2_of_not_dvd hd]

/-- KERNEL RECEIPT (501 cases): the ratio law holds on the quiet numbers below 501, with the
valuation on fuel 9 (every x < 501 is below 2 ^ 9).  A number below 501 < 3 ^ 6 has the digit 0 in
every column from 6 on, so the columns 0 .. 5 decide its quietness. -/
theorem twoadic_ratio_consistent_fuel : ∀ x, x < 501 → (∀ q, q < 6 → d q x ≠ 2) → 1 ≤ x →
    3 * v2f 9 x ≤ 4 * R4A.D x := by
  decide

/-- KERNEL RECEIPT (501 cases): the linear law holds on the quiet numbers below 501, with the
valuation on fuel 9.  The kernel range does not reach the counterexample `twoadic_counterexample`,
which has 32 ternary digits. -/
theorem twoadic_law_consistent_fuel : ∀ x, x < 501 → (∀ q, q < 6 → d q x ≠ 2) → 1 ≤ x →
    v2f 9 x ≤ R4A.D x + 2 := by
  decide

/-- KERNEL RECEIPT (501 cases): the ratio law on the quiet numbers below 501, in the lane's
valuation. -/
theorem twoadic_ratio_consistent : ∀ x, x < 501 → (∀ q, q < 6 → d q x ≠ 2) → 1 ≤ x →
    3 * R8A.v2 x ≤ 4 * R4A.D x := by
  intro x hx hq6 h1
  have hf : x < 2 ^ 9 := by omega
  rw [← v2f_eq 9 x hf]
  exact twoadic_ratio_consistent_fuel x hx hq6 h1

/-- KERNEL RECEIPT (501 cases): the linear law on the quiet numbers below 501, in the lane's
valuation. -/
theorem twoadic_law_consistent : ∀ x, x < 501 → (∀ q, q < 6 → d q x ≠ 2) → 1 ≤ x →
    R8A.v2 x ≤ R4A.D x + 2 := by
  intro x hx hq6 h1
  have hf : x < 2 ^ 9 := by omega
  rw [← v2f_eq 9 x hf]
  exact twoadic_law_consistent_fuel x hx hq6 h1

/-- The two 2-adic receipts for a quiet number below 501. -/
theorem twoadic_laws_of_quiet_below_501 (x : Nat) (hx : x < 501) (hq : R8A.quiet x) (h1 : 1 ≤ x) :
    3 * R8A.v2 x ≤ 4 * R4A.D x ∧ R8A.v2 x ≤ R4A.D x + 2 :=
  ⟨twoadic_ratio_consistent x hx (fun q _ => hq q) h1, twoadic_law_consistent x hx (fun q _ => hq q) h1⟩

/-- THE KILL BOUND ON THE LOUD NEIGHBOURS OF THE PAID SHADOWS: the form of the bound on the whole
kernel range 0 ≤ K < 501, with the three paid exponents 0, 1, 4 excluded (`R4A.kill_bound_501`).  The
bound itself is a statement about every exponent from 5 on; the paid shadows lie below. -/
def KillBound5' : Prop :=
  ∀ K, K < 501 → K ≠ 0 → K ≠ 1 → K ≠ 4 → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2

/-- `KillBound5'` holds (kernel receipt of round 4). -/
theorem kill_bound5_prime : KillBound5' :=
  fun K hK h0 h1 h4 => R4A.kill_bound_501 K hK (by omega) h1 h4

/-- NO HYPOTHESIS IS REFUTED BY THE PAID SHADOWS.  On the range where the kernel can test them:
the quiet exponents below 501 are exactly the three paid shadows 0, 1 and 4 (`R4D.shadow_below_three_pow`);
the kill bound holds on every other exponent below 501 (`KillBound5'`), i.e. on the loud neighbours of
the paid shadows; the climb holds on 8 ≤ K < 200; both 2-adic laws hold on the quiet numbers below
501; and the covered cores 1, 2, 4 of the exponents below 5 are no rider cores at level 4
(`R10B.small_cores_not_level_four`), so the two citation lanes have no instance at the paid shadows. -/
theorem shadow_zero_one_four_consistent :
    KillBound5' ∧
    (∀ K, K < 501 → (R4D.Shadow K ↔ K = 0 ∨ K = 1 ∨ K = 4)) ∧
    (∀ K, 8 ≤ K → K < 200 → ∃ p, 3 ≤ p ∧ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))) ∧
    (∀ x, x < 501 → (∀ q, q < 6 → d q x ≠ 2) → 1 ≤ x →
      3 * R8A.v2 x ≤ 4 * R4A.D x ∧ R8A.v2 x ≤ R4A.D x + 2) ∧
    (∀ s m' u : Nat, (R6A.SixRider s m' ∨ R6A.PinnedRider s m') → u = 1 ∨ u = 2 ∨ u = 4 →
      ¬ (2 * u * e (4 - 1)) % 3 ^ 4 = R10B.target s m' 4) := by
  refine ⟨kill_bound5_prime, fun K hK => R4D.shadow_below_three_pow K (by omega), ?_, ?_,
    R10B.small_cores_not_level_four⟩
  · intro K hK hK200
    obtain ⟨p, h3, -, hcell⟩ := climb_consistent K hK hK200
    exact ⟨p, h3, hcell⟩
  · intro x hx hq6 h1
    exact ⟨twoadic_ratio_consistent x hx hq6 h1, twoadic_law_consistent x hx hq6 h1⟩

/-! ### `lanes_consistent_below_14`: the two citation lanes have no instance below 3 ^ 12

No Lean statement is cheap here (the range 3 ^ 12 = 531 441 exceeds the 501 kernel cases the lane
allows), so the receipt is the exact-arithmetic one of `../scripts/r12b_audit.py` (part C, all MATCH):

  * the rider cores `R10B.riderCore s m' n` of the six riders (s, m') ∈ {(0,1), (0,7), (1,5), (0,5),
    (1,7), (1,1)} solve the level congruence at every level 1 .. 60 and do not stabilise: the
    level-60 core of each rider differs from its core at every level 0 .. 59 (the new trit vanishes
    at some levels, but never from some level on), so no natural number below 3 ^ 60 satisfies the
    thin lock of any rider through level 60;
  * the deepest level at which a natural core j · 4 ^ c (j < 3 ^ 12, 3 ∤ j, c ∈ {0, 1, 4}) agrees with
    a rider core modulo 3 ^ n is 14 (riders (1, 7) at c = 0 and c = 1); the table
    (rider | c = 0 | c = 1 | c = 4) is
      (0, 1) | 12 | 12 | 12      (0, 7) | 12 | 12 | 12      (1, 5) | 12 | 12 | 12
      (0, 5) | 13 | 13 | 12      (1, 7) | 14 | 14 | 12      (1, 1) | 12 | 13 | 12
  * every covered anchor of every m < 3 ^ 12 (710 772 covered anchors (m, c, k, j)) has a core
    j · 4 ^ c that fails the level-15 congruence of all six riders; the deepest agreement of any
    such core with any rider core is 14 (3 covered anchors), so `SixExclusionCase m` and
    `ParityStaircaseCase m` hold for no m < 3 ^ 12: the two citation lanes are vacuous on that range
    and every exponent m < 3 ^ 12 on the level-8 table lies in the u*-stratum.
-/

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms cut_selector_iff_gate
#print axioms cut_selector_refuted_at_least
#print axioms least_not_all_good
#print axioms state_selector_iff_gate
#print axioms selector_iff_gate
#print axioms face_zero_of_gate
#print axioms face_one_of_gate
#print axioms faces_iff_gate
#print axioms faces_full_iff_gate
#print axioms face_zero_from_zero_refuted
#print axioms face_one_from_one_refuted
#print axioms lanes_of_gate
#print axioms lanes_iff_gate
#print axioms cases_of_no_thin_core
#print axioms lanes_of_no_thin_core
#print axioms gate_of_ustar_lane_of_no_thin_core
#print axioms gate_of_window_id
#print axioms bound_le_three_pow
#print axioms window_id_small_kernel
#print axioms window_id_small
#print axioms window_id_of_kill_bound5
#print axioms kill_bound_status
#print axioms climb_from_five_refuted
#print axioms climb_of_even_is_converse
#print axioms twoadic_counterexample
#print axioms twoadic_law_refuted
#print axioms twoadic_ratio_at_counterexample
#print axioms twoadic_linear_eight_refuted
#print axioms twoadic_status
#print axioms twoadic_ratio_of_law
#print axioms twoadic_law_of_ratio
#print axioms kill_bound5_consistent
#print axioms climb_consistent
#print axioms v2f_eq
#print axioms twoadic_ratio_consistent_fuel
#print axioms twoadic_law_consistent_fuel
#print axioms twoadic_ratio_consistent
#print axioms twoadic_law_consistent
#print axioms twoadic_laws_of_quiet_below_501
#print axioms kill_bound5_prime
#print axioms shadow_zero_one_four_consistent

end R12B
