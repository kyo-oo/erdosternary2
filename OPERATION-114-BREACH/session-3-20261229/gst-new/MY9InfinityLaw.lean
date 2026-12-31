-- Operation 114, seat MY9 (wave 19): INFINITY AS A SPACE OF THE GRAPH -- THE HONEST INTERSECTION AND ITS EXACT
-- EQUIVALENTS (Boss's move 9 of BOSS-PALETTE §5; DIR:38-39).
--   DIR:38-39  "INFINITY: ∩_{λ∈Λ}A_λ(K) = ∅ (K≥5), each A_λ from the same counterexample's quietness; no
--               conclusion smuggled into any A_λ."
--   P35:425-427 "So GST bad infinity is a strict thin invariant subspace of the full ternary space. Infinity is
--               controlled by the graph itself; no finite witness bound is needed for this statement."
--   P38:376-406 "Assume a canonical Ω∞ ray is bad forever. ... Contradiction. Therefore: canonical Ω∞ paradox wave
--               → not complete-bad."  (checked step by step in §5)
-- One hypothetical counterexample K ≥ 5 (the repository's `CantorianPower K`: `4^K` has no ternary digit two
-- above row 0) fixes its residual chart (s,k,m), K = 3^s·(1+3^k·m), and the family {A_λ(K)}_λ∈Λ of §2: the
-- invariant spaces of the graph (the level-N approximations of MX3's greatest fixed point, the bad space) and the
-- canonical fibres of the counterexample's own Ω orbit (its first N cells).  No member mentions an exit, a Happy
-- Gate or a digit two.  The results:
--   (a) HONEST DIRECTION (§3): under quietness the canonical state of the counterexample sits in EVERY member, so
--       every member is nonempty and every finite subfamily is nonempty; the members are decreasing in N (§3).
--       Consequently Boss's INFINITY is REFUTED by the counterexample it is derived from (§3): the statement
--       "∩ A_λ(K) = ∅" is equivalent to "4^K is not quiet" for every family whose members the quietness forces.
--   (b) EXACT EQUIVALENCE (§4): ∩_λ A_λ(K) = ∅  ⟺  the Ω orbit of 4^K is not complete-bad ⟺ the orbit has a first
--       Happy cell ⟺ (MX1) it meets its active mirror-fixed sector ⟺ a Happy Gate row ≥ k on the parent Navigation
--       Constant.  INFINITY for all charts ⟺ UNCONDITIONAL RESIDUAL TERMINATION (`my9URT`), which implies the
--       repository's named open `GSTResidualOmegaTermination` and the target on every charted exponent (§4).
--   (c) THE LEDGER (§4-§5): the target on K ≥ 5 ⟺ sheet-zero piece ∧ charted piece; the charted piece follows from
--       termination + a child witness on the non-closed origins (the closed ones are paid by the repository); the P38
--       argument's missing step IS the equivalence (b) -- it is the negation of its own premise.
--   (d) STREAM FORM (§6): in the stream bad space B₀ the unconditional INFINITY "∩ = ∅ for K ≥ 5" is FALSE at
--       K = 7 (4^7 ∈ B₀, PROVED): the invariant space does not separate quiet from non-quiet powers.
-- Repository mathematics only: ErdosTernary2.lean, S4OdometerCutLaw, PADivisionAForcingLaw, PYResidualFaceLaw,
-- QW4RegenerationLaw, MX3BadSpaceFixedPointLaw, MX1ParadoxMirrorOmegaLaw.  Nothing is baked into a definition.
-- Every theorem carries a `-- LABEL:` line: RESTATEMENT (of which theorem) or NEW (which modules it combines).
-- Tactics: exact, apply, refine, intro, obtain, rcases, cases, by_cases, rw, unfold (own and repository definitions),
-- omega, `by decide` on closed numerals (≤ 4^7, ≤ 3^10), rfl.  No sorry / admit / axiom / native_decide /
-- set_option.  No Mathlib tactic.  Harness: operation-114/wave-19/MY9 (core Lean 4.33.0-rc2).
import ErdosTernary2
import S4OdometerCutLaw
import PADivisionAForcingLaw
import PYResidualFaceLaw
import QW4RegenerationLaw
import MX3BadSpaceFixedPointLaw
import MX1ParadoxMirrorOmegaLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## 1. The abstract intersection: what "each A_λ from the counterexample's quietness" can and cannot give -/

/-- A FAMILY OF SPACES OF THE GRAPH: an index type `Λ` (Boss's `Λ`) and, for each `λ`, a space of states `S`. -/
def my9Family (Λ S : Type) : Type := Λ → S → Prop

/-- **BOSS'S INFINITY** (DIR:38-39), `∩_{λ∈Λ} A_λ = ∅`: no state lies in every member. -/
def my9EmptyInter {Λ S : Type} (A : my9Family Λ S) : Prop := ∀ w : S, ∃ lam : Λ, ¬ A lam w

/-- The honest direction: the state `w` sits in every member of the family. -/
def my9InAll {Λ S : Type} (A : my9Family Λ S) (w : S) : Prop := ∀ lam : Λ, A lam w

/-- **NO SMUGGLING.**  A family that contains a state is not emptied by any law of the graph. -/
theorem my9_in_all_not_empty {Λ S : Type} (A : my9Family Λ S) (w : S) (h : my9InAll A w) :
    ¬ my9EmptyInter A := by
  intro he
  obtain ⟨lam, hlam⟩ := he w
  exact hlam (h lam)

/-- **THE HONEST DIRECTION IS THE NEGATION OF INFINITY.**  If a property `P` of states (the counterexample's
quietness) forces every `P`-state into every member of the family, then "∩ A_λ = ∅" excludes `P` outright.  So a
proof of INFINITY for such a family contains a proof that no `P`-state exists; the spaces add no constraint. -/
theorem my9_infinity_excludes {Λ S : Type} (A : my9Family Λ S) (P : S → Prop)
    (hforce : ∀ w, P w → my9InAll A w) (hempty : my9EmptyInter A) : ∀ w, ¬ P w :=
  fun w hw => my9_in_all_not_empty A w (hforce w hw) hempty

/-- Every FINITE subfamily of a family containing `w` contains `w`. -/
theorem my9_finite_subfamily_of_in_all {Λ S : Type} (A : my9Family Λ S) (w : S) (h : my9InAll A w)
    (L : List Λ) : ∀ lam ∈ L, A lam w := fun lam _ => h lam

/-! ## 2. The family {A_λ(K)}_λ∈Λ of ONE counterexample, Ω form -/

/-- The canonical FIBRE of level `N` of the chart `(s,k,m)`: the first `N` cells of the state's orbit are the cells
of the canonical Ω orbit `gstOmega s k m` (the orbit of the parent of `4^(3^s·(1+3^k·m))`). -/
def my9Cyl (s k m N : Nat) (w : GSTOmegaState) : Prop :=
  ∀ j, j < N → (mx3Orbit (4^(3^s)) w j).parentCarry = (gstOmega s k m j).parentCarry ∧
      (mx3Orbit (4^(3^s)) w j).parentDigit = (gstOmega s k m j).parentDigit

/-- The index type `Λ` of the family: the invariant spaces of the graph (`space N`: MX3's level-`N` approximation of
the bad space, the greatest fixed point of the graph operator) and the canonical fibres (`fibre N`). -/
inductive my9Index where
  | space : Nat → my9Index
  | fibre : Nat → my9Index

/-- **THE FAMILY `A_λ(K)`**, `K = 3^s·(1+3^k·m)`.  No member mentions an exit, a Happy Gate or a digit two. -/
def my9A (s k m : Nat) : my9Family my9Index GSTOmegaState
  | .space N, w => mx3BadApprox (4^(3^s)) N w
  | .fibre N, w => my9Cyl s k m N w

/-- Boss's INFINITY for the chart `(s,k,m)`: `∩_{λ ∈ my9Index} A_λ(K) = ∅`. -/
def my9INFINITY (s k m : Nat) : Prop := my9EmptyInter (my9A s k m)

/-- The canonical initial state is in every fibre. -/
theorem my9_canonical_in_fibre (s k m N : Nat) : my9A s k m (.fibre N) (gstOmega s k m 0) := by
  intro j hj
  rw [← mx3_omega_eq_orbit s k m j]
  exact ⟨rfl, rfl⟩

/-! ## 3. (a) The honest direction: the counterexample sits in every member -/

/-- (a) **IN THE SPACES.**  A quiet residual power puts the canonical state into every level-`N` approximation of
the bad space (PA forcing law 2 × MX3 containment).  LABEL: NEW (PA × MX3). -/
theorem my9_canonical_in_space_of_quiet (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) : ∀ N, my9A s k m (.space N) (gstOmega s k m 0) :=
  fun N => mx3_omega_trace_subset_approx s k m (op114_pa_cantorian_omega_bad s k m hs hC) N

/-- (a) **THE HONEST DIRECTION.**  Under quietness the canonical state of the counterexample is in EVERY member of
the family.  LABEL: NEW (PA × MX3). -/
theorem my9_canonical_in_all_of_quiet (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) : my9InAll (my9A s k m) (gstOmega s k m 0) := by
  intro lam
  cases lam with
  | space N => exact my9_canonical_in_space_of_quiet s k m hs hC N
  | fibre N => exact my9_canonical_in_fibre s k m N

/-- (a) Every member `A_λ(K)` is nonempty when `4^K` is quiet -- the counterexample really sits in each. -/
theorem my9_nonempty_of_quiet (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) : ∀ lam, ∃ w, my9A s k m lam w :=
  fun lam => ⟨gstOmega s k m 0, my9_canonical_in_all_of_quiet s k m hs hC lam⟩

/-- (b) Every FINITE subfamily `Λ₀` is nonempty under quietness: it contains the canonical state. -/
theorem my9_finite_subfamily_nonempty_of_quiet (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) (L : List my9Index) :
    ∃ w, ∀ lam ∈ L, my9A s k m lam w :=
  ⟨gstOmega s k m 0, my9_finite_subfamily_of_in_all (my9A s k m) _ (my9_canonical_in_all_of_quiet s k m hs hC) L⟩

/-- (b) DECREASING in the level: the space members. -/
theorem my9_space_decreasing (s k m N : Nat) (w : GSTOmegaState)
    (h : my9A s k m (.space (N+1)) w) : my9A s k m (.space N) w :=
  mx3BadApprox_decreasing _ N w h

/-- (b) The space members CONTAIN MX3's infinite bad space (the greatest fixed point of the graph operator). -/
theorem my9_space_contains_bad_space (s k m : Nat) (w : GSTOmegaState) (h : mx3BadSpace (4^(3^s)) w) :
    ∀ N, my9A s k m (.space N) w :=
  fun N => mx3BadSpace_subset_approx _ N w h

/-- (b) The space members alone intersect to MX3's infinite bad space (so without the canonical fibres the
intersection is never empty: the zero state is a bad orbit). -/
theorem my9_space_inter_iff_bad_space (s k m : Nat) (w : GSTOmegaState) :
    (∀ N, my9A s k m (.space N) w) ↔ mx3BadSpace (4^(3^s)) w :=
  ⟨fun h => (mx3BadSpace_iff_all_approx _ w).2 h, my9_space_contains_bad_space s k m w⟩

/-- (b) DECREASING in the level: the fibre members. -/
theorem my9_fibre_decreasing (s k m N : Nat) (w : GSTOmegaState)
    (h : my9A s k m (.fibre (N+1)) w) : my9A s k m (.fibre N) w :=
  fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- **QUIETNESS REFUTES INFINITY.**  The honest direction is the negation of Boss's statement: a quiet residual
power makes the intersection NONempty.  LABEL: NEW (PA × MX3 × §1). -/
theorem my9_quiet_not_infinity (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) : ¬ my9INFINITY s k m :=
  my9_in_all_not_empty _ _ (my9_canonical_in_all_of_quiet s k m hs hC)

/-- **INFINITY EXCLUDES THE COUNTEREXAMPLE.**  Boss's INFINITY for the chart of `K` implies that `4^K` is not
quiet.  (So INFINITY for all charts of all K ≥ 5 divisible by three IS the target on those exponents.) -/
theorem my9_not_cantorian_of_infinity (s k m : Nat) (hs : 1 ≤ s) (h : my9INFINITY s k m) :
    ¬ CantorianPower (3^s * (1 + 3^k * m)) :=
  fun hC => my9_quiet_not_infinity s k m hs hC h

/-- The canonical state is in every member whenever its orbit is complete-bad. -/
theorem my9_canonical_in_all_of_bad (s k m : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m) :
    my9InAll (my9A s k m) (gstOmega s k m 0) := by
  intro lam
  cases lam with
  | space N => exact mx3_omega_trace_subset_approx s k m hbad N
  | fibre N => exact my9_canonical_in_fibre s k m N

/-! ## 4. (c) The exact equivalence: INFINITY ⟺ the Ω orbit of 4^K is not complete-bad -/

/-- (c) **THE EXACT EQUIVALENCE.**  Boss's INFINITY for the chart `(s,k,m)` holds iff the canonical Ω orbit of the
parent of `4^K` is not a complete bad trace.  (⟸: a non-bad orbit has a first Happy cell `p`; no state can be bad
through level `p+1` and agree with the canonical cells through `p+1`.)  LABEL: NEW (MX3 exit law × containment). -/
theorem my9_infinity_iff_not_bad (s k m : Nat) :
    my9INFINITY s k m ↔ ¬ GSTOmegaInfiniteBadTrace s k m := by
  constructor
  · intro he hbad
    obtain ⟨lam, hlam⟩ := he (gstOmega s k m 0)
    exact hlam (my9_canonical_in_all_of_bad s k m hbad lam)
  · intro hnb
    obtain ⟨p, hp⟩ := mx3_omega_exit_of_no_trace s k m hnb
    intro w
    by_cases h1 : my9A s k m (.space (p+1)) w
    · by_cases h2 : my9A s k m (.fibre (p+1)) w
      · exfalso
        have hb := h1 p (Nat.lt_succ_self p)
        have heq := h2 p (Nat.lt_succ_self p)
        unfold mx3BadCell at hb
        rw [heq.1, heq.2, mx3_omega_eq_orbit s k m p] at hb
        exact hp.1 hb
      · exact ⟨.fibre (p+1), h2⟩
    · exact ⟨.space (p+1), h1⟩

/-- (c) INFINITY ⟺ the canonical orbit has a FIRST HAPPY CELL (MX3's exit law in the family's language). -/
theorem my9_infinity_iff_first_happy (s k m : Nat) :
    my9INFINITY s k m ↔ ∃ p, mx3FirstHappyAt (4^(3^s)) (gstOmega s k m 0) p := by
  constructor
  · intro h
    exact mx3_omega_exit_of_no_trace s k m ((my9_infinity_iff_not_bad s k m).1 h)
  · rintro ⟨p, hp⟩
    apply (my9_infinity_iff_not_bad s k m).2
    intro hbad
    exact hp.1 ((mx3BadSpace_subset_approx _ (p+1) _ ((mx3_omega_bad_iff_space s k m).1 hbad)) p (Nat.lt_succ_self p))

/-- (c) INFINITY ⟺ the orbit MEETS ITS ACTIVE MIRROR-FIXED SECTOR -- exactly the step P38:376-406 takes from
"the GST paradox/mirror law".  LABEL: NEW (MX3 × MX1). -/
theorem my9_infinity_iff_meets_fixed_sector (s k m : Nat) (hs : 1 ≤ s) :
    my9INFINITY s k m ↔
      ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j :=
  Iff.trans (my9_infinity_iff_not_bad s k m) (Iff.symm (mx1_meets_fixed_sector_iff_not_bad s k m hs))

/-- (c) INFINITY ⟺ a Happy Gate row `i ≥ k` on the parent Navigation Constant `Nav(s, 1+3^k·m)`. -/
theorem my9_infinity_iff_parent_witness_row (s k m : Nat) (hs : 1 ≤ s) :
    my9INFINITY s k m ↔
      ∃ i, k ≤ i ∧ gstDigit (gstNavigationConstant s (1 + 3^k * m)) i = 2 ∧
        (gstCarry (gstNavigationConstant s (1 + 3^k * m)) i = 0 ∨
          gstCarry (gstNavigationConstant s (1 + 3^k * m)) i = 3) :=
  Iff.trans (my9_infinity_iff_meets_fixed_sector s k m hs) (mx1_fixed_sector_iff_witness_rows s k m hs)

/-! ## 5. Boss's P38:376-406 argument against the repository's theorems -/

/-- P38's missing step ("the GST paradox/mirror law gives an active mirror-fixed event") is EQUIVALENT to P38's
conclusion ("not complete-bad").  LABEL: RESTATEMENT of `mx1_meets_fixed_sector_iff_not_bad`. -/
theorem my9_p38_step_iff_conclusion (s k m : Nat) (hs : 1 ≤ s) :
    (∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) ↔
      ¬ GSTOmegaInfiniteBadTrace s k m :=
  mx1_meets_fixed_sector_iff_not_bad s k m hs

/-- So P38's PREMISE ("the ray is bad forever") is the negation of P38's missing step: the argument assumes
exactly what it needs to prove.  LABEL: RESTATEMENT (classical form of the theorem above). -/
theorem my9_p38_premise_iff_not_step (s k m : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace s k m ↔
      ¬ ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j := by
  constructor
  · intro hbad ⟨j, hj⟩
    exact (my9_p38_step_iff_conclusion s k m hs).1 ⟨j, hj⟩ hbad
  · intro hns
    apply Classical.byContradiction
    intro hnb
    exact hns ((my9_infinity_iff_meets_fixed_sector s k m hs).1 ((my9_infinity_iff_not_bad s k m).2 hnb))

/-- P38's step is REFUTED by its own hypothesis when the ray is the counterexample's: a quiet residual power has a
complete-bad orbit (PA forcing law 2), and a complete-bad orbit has no active mirror-fixed event.  Hence the P38
contradiction cannot be derived for the counterexample: its second input is false exactly when the first is true.
LABEL: NEW (PA × MX1). -/
theorem my9_p38_step_refuted_by_quiet (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    ¬ ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j :=
  fun ⟨j, hj⟩ => (my9_p38_step_iff_conclusion s k m hs).1 ⟨j, hj⟩ (op114_pa_cantorian_omega_bad s k m hs hC)

/-! ## 4bis. INFINITY for all charts ⟺ unconditional residual termination -/

/-- **UNCONDITIONAL RESIDUAL TERMINATION**: no residual Ω orbit (`s,k,m ≥ 1`, `3 ∤ m`) is complete-bad.  This is
the repository's `GSTResidualOmegaTermination` (ErdosTernary2.lean L7058) without its two hypotheses (the origin
not closed, the child witnessed). -/
def my9URT : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOmegaInfiniteBadTrace s k m

/-- **BOSS'S INFINITY FOR ALL CHARTS IS EXACTLY UNCONDITIONAL RESIDUAL TERMINATION.** -/
theorem my9_infinity_all_iff_URT :
    (∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → my9INFINITY s k m) ↔ my9URT :=
  ⟨fun h s k m hs hk hm hm3 => (my9_infinity_iff_not_bad s k m).1 (h s k m hs hk hm hm3),
   fun h s k m hs hk hm hm3 => (my9_infinity_iff_not_bad s k m).2 (h s k m hs hk hm hm3)⟩

/-- INFINITY for all charts implies the repository's NAMED OPEN termination law. -/
theorem my9_URT_implies_termination (h : my9URT) : GSTResidualOmegaTermination :=
  fun s k m hs hk hm hm3 _ _ => h s k m hs hk hm hm3

/-- ... and the target on every CHARTED exponent (PA forcing law 2: quiet ⟹ complete-bad).  LABEL: NEW (PA × §4). -/
theorem my9_URT_implies_no_cantorian_residual (h : my9URT) :
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ CantorianPower (3^s * (1 + 3^k * m)) :=
  fun s k m hs hk hm hm3 hC => h s k m hs hk hm hm3 (op114_pa_cantorian_omega_bad s k m hs hC)

/-- An unconditional instance: the unit chart `(s,1,1)` (exponent `4·3^s`) has no bad orbit (repository L10653),
so its INFINITY holds with no premise. -/
theorem my9_infinity_unit_chart (s : Nat) (hs : 1 ≤ s) : my9INFINITY s 1 1 :=
  (my9_infinity_iff_not_bad s 1 1).2 (fun hbad => gst_residual_null_origin_one_bad_impossible_allS s hs hbad)

/-- **INFINITY ON THE ALL-ONES CHAIN.**  Residual termination implies Boss's INFINITY for every chart
`(s, 1, 1+3+9+…+3^t)` at every level `s ≥ 1` (termination ⟹ REGEN by QW4; no all-ones origin carries a bad trace
under REGEN by PZ; the family language by §4).  LABEL: NEW (QW4 × PZ × MX3). -/
theorem my9_infinity_ones_chain_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ t s : Nat, 1 ≤ s → my9INFINITY s 1 (op114_pz_ones (t+1)) :=
  fun t s hs => (my9_infinity_iff_not_bad s 1 _).2
    (op114_pz_ones_origin_impossible_of_regeneration (op114_qw4_regen_of_termination hT) t s hs)

/-- Hence no Cantorian power sits at an all-ones residual exponent `3^s·(1+3·(1+3+…+3^t))`. -/
theorem my9_no_cantorian_ones_chain_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ t s : Nat, 1 ≤ s → ¬ CantorianPower (3^s * (1 + 3 * op114_pz_ones (t+1))) := by
  intro t s hs hC
  have hC' : CantorianPower (3^s * (1 + 3^1 * op114_pz_ones (t+1))) := by rw [Nat.pow_one]; exact hC
  exact my9_not_cantorian_of_infinity s 1 _ hs (my9_infinity_ones_chain_of_termination hT t s hs) hC'

/-! ## 5bis. The ledger: which pieces of the target the named open statement pays -/

/-- A child witness on every non-closed residual origin: the second hypothesis of the repository's termination law,
here as a statement (open: no module produces a gate on the child from the parent). -/
def my9ChildWitnessAll : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    GSTNavigationWitness (gstNavigationConstant (s+k) m)

/-- THE CHARTED PIECE of the target: no Cantorian power at a residual exponent `3^s·(1+3^k·m)`. -/
def my9ChartedTarget : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ CantorianPower (3^s * (1 + 3^k * m))

/-- THE SHEET-ZERO PIECE of the target: no Cantorian exponent `K ≥ 5` outside the multiples of three (no Ω orbit
exists there; this is the row primitive's family). -/
def my9SheetZero : Prop := ∀ K : Nat, 5 ≤ K → ¬ 3 ∣ K → ¬ CantorianPower K

/-- **CLOSED ORIGINS ARE PAID.**  The repository gives the parent Navigation Constant of a closed origin a witness
(L5988); by the S4 bridge that is a digit two of the power above row 0, so the exponent is not Cantorian.  (The
repository's termination law says nothing on closed origins; their exclusion does not need it.)  LABEL: NEW
(monolith L5988 × S4 × GSTClimbInfiniteFamily). -/
theorem my9_not_cantorian_of_closed (s k m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hc : GSTOriginClosed s k (m % 3)) : ¬ CantorianPower (3^s * (1 + 3^k * m)) := by
  intro hC
  obtain ⟨i, hi, hsp⟩ := gst_navigation_constant_origin_closed_witness s k m (m % 3) hs hm hm3 rfl hc
  have hb : gstDigit (gstNavigationConstant s (1 + 3^k * m)) i = gstDigit (4^(3^s * (1 + 3^k * m))) (s + i + 1) :=
    op114_s4_navigation_digit_is_power_digit s (1 + 3^k * m) i
  have hd : digit3 (4^(3^s * (1 + 3^k * m))) (s + i + 1) = 2 := by
    show gstDigit (4^(3^s * (1 + 3^k * m))) (s + i + 1) = 2
    rw [← hb]
    exact hi
  exact hC (s + i + 1) (by omega) hd

/-- **THE CHARTED PIECE FROM TERMINATION AND THE CHILD WITNESSES.**  LABEL: NEW (monolith × S4 × PA × QW4-free
composition of `my9_not_cantorian_of_closed` with the repository's termination law). -/
theorem my9_charged_target_of_termination (hT : GSTResidualOmegaTermination) (hW : my9ChildWitnessAll) :
    my9ChartedTarget := by
  intro s k m hs hk hm hm3 hC
  by_cases hc : GSTOriginClosed s k (m % 3)
  · exact my9_not_cantorian_of_closed s k m hs hm hm3 hc hC
  · exact hT s k m hs hk hm hm3 hc (hW s k m hs hk hm hm3 hc) (op114_pa_cantorian_omega_bad s k m hs hC)

/-- INFINITY for all charts gives the charted piece. -/
theorem my9_charged_target_of_URT (h : my9URT) : my9ChartedTarget :=
  my9_URT_implies_no_cantorian_residual h

/-- **INFINITY FOR ONE CHART FROM THE NAMED OPEN LAW**: termination, with the origin not closed and the child
witnessed, empties the intersection of the counterexample's family.  LABEL: RESTATEMENT of MX3's termination exit
(`mx3_termination_exit`) in the family language. -/
theorem my9_infinity_of_termination (hT : GSTResidualOmegaTermination) (s k m : Nat) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hnc : ¬ GSTOriginClosed s k (m % 3))
    (hw : GSTNavigationWitness (gstNavigationConstant (s+k) m)) : my9INFINITY s k m :=
  (my9_infinity_iff_not_bad s k m).2 (hT s k m hs hk hm hm3 hnc hw)

/-- PY's boundary form of termination (boundary ⟺ not closed) gives the same from the boundary. -/
theorem my9_infinity_of_termination_boundary (hT : GSTResidualOmegaTermination) (s k m : Nat) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hb : GSTResidualBoundary s k (m % 3))
    (hw : GSTNavigationWitness (gstNavigationConstant (s+k) m)) : my9INFINITY s k m :=
  (my9_infinity_iff_not_bad s k m).2 ((op114_py_termination_iff_boundary.mp hT) s k m hs hk hm hm3 hb hw)

/-- The infinite-support bridge is the level-one stratum of termination (PY-7): it gives INFINITY at `k = 1`
from the child witness alone. -/
theorem my9_infinity_of_bridge (hB : GSTCanonicalResidualInfiniteSupportBridgeS) (s m : Nat) (hs : 1 ≤ s)
    (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hw : GSTNavigationWitness (gstNavigationConstant (s+1) m)) :
    my9INFINITY s 1 m :=
  (my9_infinity_iff_not_bad s 1 m).2 ((op114_py_bridge_iff_termination_level_one.mp hB) s m hs hm hm3 hw)

/-- **THE LEVEL-ONE DESCENT.**  At `k = 1` the origin is never closed (QW4), so termination needs only the child
witness; and by QW4 the child witness of `(s,1,3u+1)` is exactly the exit of the NEXT orbit `(s+1,1,u)`.  So under
termination Boss's INFINITY descends the trit-one branch of the exponent tree:
INFINITY at the deeper chart `(s+1,1,u)` gives INFINITY at `(s,1,3u+1)`.  LABEL: NEW (QW4 × §4). -/
theorem my9_level_one_descent (hT : GSTResidualOmegaTermination) (s u : Nat) (hs : 1 ≤ s)
    (hnext : my9INFINITY (s+1) 1 u) : my9INFINITY s 1 (3 * u + 1) := by
  rw [my9_infinity_iff_not_bad] at hnext ⊢
  have hm3 : (3 * u + 1) % 3 ≠ 0 := by
    have h : (3 * u + 1) % 3 = 1 := by omega
    omega
  refine hT s 1 (3 * u + 1) hs (by omega) (by omega) hm3 ?_ ?_
  · exact op114_qw4_origin_not_closed_k_one s (3 * u + 1)
  · apply Classical.byContradiction
    intro hw
    exact hnext ((op114_qw4_omega_next_iff_no_child_witness s u hs).2 hw)

/-- Every positive natural is `3^e·m` with `m ≥ 1` and `3 ∤ m` (core induction on `n`). -/
theorem my9_pow_three_shape : ∀ n : Nat, 1 ≤ n → ∃ e m : Nat, 1 ≤ m ∧ m % 3 ≠ 0 ∧ n = 3^e * m
  | 0, h => absurd h (by decide)
  | n + 1, h => by
      by_cases h3 : (n + 1) % 3 = 0
      · have hn : 1 ≤ (n+1)/3 := by omega
        obtain ⟨e, m, hm, hm3, heq⟩ := my9_pow_three_shape ((n+1)/3) hn
        refine ⟨e + 1, m, hm, hm3, ?_⟩
        have hd : (n + 1) = 3 * ((n+1)/3) := by omega
        rw [hd, heq, ← Nat.mul_assoc, Nat.pow_succ']
      · exact ⟨0, n + 1, by omega, by omega, by simp [Nat.pow_zero]⟩

/-- **EVERY CANTORIAN EXPONENT `K ≥ 5` DIVISIBLE BY THREE CARRIES A RESIDUAL CHART.**  `K = 3^s·b` with `3 ∤ b`:
`b = 1` is forbidden for `s ≥ 2` (PA FORBIDDEN 2), `b ≡ 2 (mod 3)` is forbidden (PA FORBIDDEN 1), and
`b = 1 + 3n` with `n = 3^e·m` is the chart `(s, e+1, m)`.  LABEL: NEW (PA × core arithmetic). -/
theorem my9_chart_of_cantorian (K : Nat) (hK : 5 ≤ K) (h3 : 3 ∣ K) (hC : CantorianPower K) :
    ∃ s k m, 1 ≤ s ∧ 1 ≤ k ∧ 1 ≤ m ∧ m % 3 ≠ 0 ∧ K = 3^s * (1 + 3^k * m) := by
  obtain ⟨s, b, hb, hb3, hKb⟩ := my9_pow_three_shape K (by omega)
  have hb3' : ¬ 3 ∣ b := fun hd => hb3 (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hs : 1 ≤ s := by
    cases s with
    | zero =>
        have hd : 3 ∣ b := by
          have h := h3
          rw [hKb, Nat.pow_zero, Nat.one_mul] at h
          exact h
        exact absurd hd hb3'
    | succ s => omega
  have hC' : CantorianPower (3^s * b) := by rw [← hKb]; exact hC
  rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
  · exact absurd hb (by omega)
  · subst b
    have hs2 : 2 ≤ s := by
      by_cases h : s ≤ 1
      · have h31 : 3^1 = 3 := Nat.pow_one 3
        have hle : 3^s ≤ 3^1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h
        rw [h31] at hle
        rw [hKb] at hK
        omega
      · omega
    exact absurd hC' (op114_pa_cantorian_forbids_origin_one s hs2)
  · rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb0 | hb1 | hb2m
    · exact absurd (Nat.dvd_iff_mod_eq_zero.mpr hb0) hb3'
    · obtain ⟨n, hn⟩ : ∃ n, b = 1 + 3 * n := ⟨(b - 1) / 3, by omega⟩
      have hn1 : 1 ≤ n := by omega
      obtain ⟨e, m, hm, hm3, hem⟩ := my9_pow_three_shape n hn1
      refine ⟨s, e + 1, m, hs, by omega, hm, hm3, ?_⟩
      have hkey : 3 * (3^e * m) = 3^(e+1) * m := by rw [Nat.pow_succ', ← Nat.mul_assoc]
      rw [hKb, hn, hem, hkey]
    · exact absurd hC' (op114_pa_cantorian_forbids_origin_two s b hs hb hb2m)

/-- **THE LEDGER OF THE TARGET.**  "Every `K ≥ 5` fails `CantorianPower`" is exactly the sheet-zero piece plus the
charted piece.  LABEL: NEW (PA × `my9_chart_of_cantorian`). -/
theorem my9_target_iff_sheet_zero_and_charged :
    (∀ K : Nat, 5 ≤ K → ¬ CantorianPower K) ↔ my9SheetZero ∧ my9ChartedTarget := by
  constructor
  · intro h
    refine ⟨fun K hK h3 hC => h K hK hC, ?_⟩
    intro s k m hs hk hm hm3 hC
    have hke : 3^1 ≤ 3^k := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
    have hle : 3^1 * (1 + 3^1 * 1) ≤ 3^s * (1 + 3^k * m) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hs)
        (Nat.add_le_add_left (Nat.mul_le_mul hke hm) 1)
    rw [Nat.pow_one] at hle
    exact h _ (by omega) hC
  · rintro ⟨hS, hCt⟩ K hK hC
    by_cases h3 : 3 ∣ K
    · obtain ⟨s, k, m, hs, hk, hm, hm3, hEq⟩ := my9_chart_of_cantorian K hK h3 hC
      rw [hEq] at hC
      exact hCt s k m hs hk hm hm3 hC
    · exact hS K hK h3 hC

/-- The sheet-zero piece reduces to the trit-one classes: a sheet-zero Cantorian exponent is `≡ 1 (mod 3)` (the PA
gate row), so only `K ≡ 1 (mod 3)` needs excluding. -/
theorem my9_sheet_zero_iff :
    my9SheetZero ↔ ∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K := by
  constructor
  · intro hS K hK h1 hC
    refine hS K hK (fun hd => ?_) hC
    rw [Nat.dvd_iff_mod_eq_zero.mp hd] at h1
    exact absurd h1 (by decide)
  · intro h K hK h3 hC
    have hC' : CantorianPower (3^0 * K) := by
      rw [Nat.pow_zero, Nat.one_mul]
      exact hC
    have h2 : K % 3 ≠ 2 := op114_pa_cantorian_forces_core_trit 0 K hC'
    have h0 : K % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_iff_mod_eq_zero.mpr h0)
    exact h K hK (by omega) hC

/-- **THE TARGET FROM THE NAMED OPEN LAW.**  The sheet-zero piece, residual termination and the child witnesses
give the target on every `K ≥ 5`. -/
theorem my9_target_of_sheet_zero_termination_witness (hS : my9SheetZero)
    (hT : GSTResidualOmegaTermination) (hW : my9ChildWitnessAll) :
    ∀ K : Nat, 5 ≤ K → ¬ CantorianPower K :=
  (my9_target_iff_sheet_zero_and_charged).2 ⟨hS, my9_charged_target_of_termination hT hW⟩

/-! ## 6. (d) The stream form: the invariant space does not separate quiet from non-quiet powers -/

/-- The index type of the stream family. -/
inductive my9StreamIndex where
  | space : Nat → my9StreamIndex
  | fibre : Nat → my9StreamIndex

/-- **THE STREAM FAMILY** of a number `X` (P35 §13's carry-indexed sets `B_D` are MX3's seeded language):
`space N` is the level-`N` approximation of the bad space `B₀` from the NULL carry; `fibre N` is the residue
cylinder `≡ X (mod 3^N)`. -/
def my9StreamA (X : Nat) : my9Family my9StreamIndex Nat
  | .space N, Y => mx3SeedApprox 0 Y N
  | .fibre N, Y => Y % 3^N = X % 3^N

/-- Boss's INFINITY for the stream family of `X`. -/
def my9STREAMINFINITY (X : Nat) : Prop := my9EmptyInter (my9StreamA X)

theorem my9_stream_canonical_in_fibre (X N : Nat) : my9StreamA X (.fibre N) X := rfl

/-- (a) The honest direction, stream form: a number without digit two sits in every member.  LABEL: NEW (PA × MX3). -/
theorem my9_stream_canonical_in_all_of_quiet (X : Nat) (hQ : ∀ i, gstDigit X i ≠ 2) :
    my9InAll (my9StreamA X) X := by
  intro lam
  cases lam with
  | space N =>
      exact (mx3_seed_space_iff_all_approx 0 X).mp
        ((mx3_seed_zero_iff_complete X).2 (op114_pa_complete_bad_of_quiet X hQ)) N
  | fibre N => rfl

/-- Quietness refutes the stream INFINITY. -/
theorem my9_stream_quiet_not_infinity (X : Nat) (hQ : ∀ i, gstDigit X i ≠ 2) :
    ¬ my9STREAMINFINITY X :=
  my9_in_all_not_empty _ _ (my9_stream_canonical_in_all_of_quiet X hQ)

/-- Cells below level `N` read only the residue mod `3^N`: two numbers in one fibre have the same carries. -/
theorem my9_prefix_carry (X N j : Nat) (hj : j ≤ N) (Y : Nat) (h : Y % 3^N = X % 3^N) :
    gstAffineMulCarry 4 0 Y j = gstAffineMulCarry 4 0 X j := by
  unfold gstAffineMulCarry
  have hd : 3^j ∣ 3^N := Nat.pow_dvd_pow 3 hj
  have h1 : Y % 3^j = Y % 3^N % 3^j := (Nat.mod_mod_of_dvd Y hd).symm
  have h2 : X % 3^j = X % 3^N % 3^j := (Nat.mod_mod_of_dvd X hd).symm
  rw [h1, h, ← h2]

/-- Two numbers in one fibre of level `N` have the same cells below `N`. -/
theorem my9_fibre_cells (X N j : Nat) (hj : j < N) (Y : Nat) (h : my9StreamA X (.fibre N) Y) :
    gstAffineMulCarry 4 0 Y j = gstAffineMulCarry 4 0 X j ∧ gstDigit Y j = gstDigit X j := by
  have hd : gstDigit Y j = gstDigit (Y % 3^N) j := (op114_pa_prefix_digit Y N j hj).symm
  have hd2 : gstDigit X j = gstDigit (X % 3^N) j := (op114_pa_prefix_digit X N j hj).symm
  rw [h] at hd
  rw [← hd2] at hd
  exact ⟨my9_prefix_carry X N j (Nat.le_of_lt hj) Y h, hd⟩

/-- The EXIT of the stream family: if `X` has a Happy cell at row `p`, no number of the fibre of level `p+1` is
in the space of level `p+1`. -/
theorem my9_stream_exit (X p : Nat) (hp : mx3SeedFirstHappyAt 0 X p) (Y : Nat)
    (h : my9StreamA X (.fibre (p+1)) Y) : ¬ my9StreamA X (.space (p+1)) Y := by
  intro hs
  have hc := hs p (Nat.lt_succ_self p)
  have heq := my9_fibre_cells X (p+1) p (Nat.lt_succ_self p) Y h
  rw [heq.1, heq.2] at hc
  exact hp.1 hc

/-- (c) The exact equivalence, stream form: INFINITY ⟺ `X` is not in the bad space `B₀`. -/
theorem my9_stream_infinity_iff_not_in_space (X : Nat) :
    my9STREAMINFINITY X ↔ ¬ GSTSeededAffineBadTrace 0 X := by
  constructor
  · intro he hX
    obtain ⟨lam, hlam⟩ := he X
    cases lam with
    | space N => exact hlam ((mx3_seed_space_iff_all_approx 0 X).mp hX N)
    | fibre N => exact hlam rfl
  · intro h
    obtain ⟨p, hp, hpX⟩ := (mx3_seed_approx_differs 0 X 0).1
      ⟨fun j hj => absurd hj (Nat.not_lt_zero j), h⟩
    intro Y
    by_cases hf : my9StreamA X (.fibre (p+1)) Y
    · exact ⟨.space (p+1), my9_stream_exit X p hpX Y hf⟩
    · exact ⟨.fibre (p+1), hf⟩

/-- The zero stream is bad from every seed: every cell is `(_, 0)`. -/
theorem my9_zero_stream_seed (D : Nat) : GSTSeededAffineBadTrace D 0 := by
  intro j h
  have hd : gstDigit 0 j = 0 := by simp only [gstDigit, Nat.zero_div, Nat.zero_mod]
  rw [hd] at h
  exact absurd h.1 (by decide)

/-- The bad-wave predicate is decidable (needed for the kernel's evaluation of the level-10 cells). -/
local instance my9BadPairDecidable (C d : Nat) : Decidable (GSTBadPair C d) := by
  unfold GSTBadPair
  infer_instance

/-- **`4^7 = 16384` IS IN THE BAD SPACE `B₀`.**  Its digit twos sit at rows 2 and 8 with carry one (ALT- cells, not
gates); through level 10 every cell is bad (kernel `decide`), the carry handed to row 10 is one and the remaining
stream is zero.  LABEL: NEW (MX3 depth law). -/
theorem my9_four_pow_seven_in_space : GSTSeededAffineBadTrace 0 (4^7) := by
  have h := (mx3_seed_depth 10 0 (4^7)).2
  have e : (∀ j, j < 10 → GSTBadPair (gstAffineMulCarry 4 0 (4^7) j) (gstDigit (4^7) j)) ∧
      gstAffineMulCarry 4 0 (4^7) 10 = 1 ∧ 4^7 / 3^10 = 0 := by decide
  rw [e.2.1, e.2.2] at h
  have h10 : mx3SeedApprox 0 (4^7) 10 := e.1
  exact h ⟨h10, my9_zero_stream_seed 1⟩

/-- `4^7` has a ternary digit two (row 2): the exponent 7 is NOT a counterexample. -/
theorem my9_seven_not_cantorian : ¬ CantorianPower 7 := fun h => h 2 (by decide) (by decide)

/-- **THE UNCONDITIONAL STREAM INFINITY IS FALSE AT `K = 7`.**  "∩_λ A_λ(4^K) = ∅ for every `K ≥ 5`" fails in the
stream bad space: `4^7` is in `B₀` although `4^7` is not quiet.  So the invariant space `B₀` does not separate the
quiet powers from all the others (MX3: `4^2`, `4^3` as well), and P35's separation
`C_s ∩ B₀ ∩ W_nat = E_s` needs an exceptional set strictly larger than the quiet powers. -/
theorem my9_stream_infinity_fails_at_seven : ¬ my9STREAMINFINITY (4^7) :=
  fun h => ((my9_stream_infinity_iff_not_in_space (4^7)).1 h) my9_four_pow_seven_in_space

/-- The stream INFINITY for every `K ≥ 5` still implies the target (a Happy cell is a digit two). -/
theorem my9_target_of_stream_infinity (h : ∀ K : Nat, 5 ≤ K → my9STREAMINFINITY (4^K)) :
    ∀ K : Nat, 5 ≤ K → ¬ CantorianPower K := by
  intro K hK hC
  exact my9_stream_quiet_not_infinity (4^K) (op114_pa_cantorian_power_quiet K hC) (h K hK)

/-! ## Axiom audit (every public theorem) -/
#print axioms my9_in_all_not_empty
#print axioms my9_infinity_excludes
#print axioms my9_finite_subfamily_of_in_all
#print axioms my9_canonical_in_fibre
#print axioms my9_canonical_in_space_of_quiet
#print axioms my9_canonical_in_all_of_quiet
#print axioms my9_nonempty_of_quiet
#print axioms my9_finite_subfamily_nonempty_of_quiet
#print axioms my9_space_decreasing
#print axioms my9_space_contains_bad_space
#print axioms my9_space_inter_iff_bad_space
#print axioms my9_fibre_decreasing
#print axioms my9_quiet_not_infinity
#print axioms my9_not_cantorian_of_infinity
#print axioms my9_canonical_in_all_of_bad
#print axioms my9_infinity_iff_not_bad
#print axioms my9_infinity_iff_first_happy
#print axioms my9_infinity_iff_meets_fixed_sector
#print axioms my9_infinity_iff_parent_witness_row
#print axioms my9_p38_step_iff_conclusion
#print axioms my9_p38_premise_iff_not_step
#print axioms my9_p38_step_refuted_by_quiet
#print axioms my9_infinity_all_iff_URT
#print axioms my9_URT_implies_termination
#print axioms my9_URT_implies_no_cantorian_residual
#print axioms my9_infinity_unit_chart
#print axioms my9_infinity_ones_chain_of_termination
#print axioms my9_no_cantorian_ones_chain_of_termination
#print axioms my9_not_cantorian_of_closed
#print axioms my9_charged_target_of_termination
#print axioms my9_charged_target_of_URT
#print axioms my9_infinity_of_termination
#print axioms my9_infinity_of_termination_boundary
#print axioms my9_infinity_of_bridge
#print axioms my9_level_one_descent
#print axioms my9_pow_three_shape
#print axioms my9_chart_of_cantorian
#print axioms my9_target_iff_sheet_zero_and_charged
#print axioms my9_sheet_zero_iff
#print axioms my9_target_of_sheet_zero_termination_witness
#print axioms my9_stream_canonical_in_fibre
#print axioms my9_stream_canonical_in_all_of_quiet
#print axioms my9_stream_quiet_not_infinity
#print axioms my9_prefix_carry
#print axioms my9_fibre_cells
#print axioms my9_stream_exit
#print axioms my9_stream_infinity_iff_not_in_space
#print axioms my9_zero_stream_seed
#print axioms my9_four_pow_seven_in_space
#print axioms my9_seven_not_cantorian
#print axioms my9_stream_infinity_fails_at_seven
#print axioms my9_target_of_stream_infinity
