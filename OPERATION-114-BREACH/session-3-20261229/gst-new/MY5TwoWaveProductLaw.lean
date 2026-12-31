import ErdosTernary2
import MX3BadSpaceFixedPointLaw
import QW3DualityCriterionLaw

/-!
# Operation 114, seat MY5 (alien builder): THE TWO-WAVE PRODUCT SPACE AS ONE TYPED OBJECT AND ITS COUNTING LAW
(Boss's unexecuted move 5)

modules/0035_docs_GST_GRAPH_OMEGA_INFINITY_INTEGRATED.md L644-680 ("For the two-wave product graph, track both carries
`(C₀,C₁)` for `R → 4R → 16R`.  A product edge is allowed only when neither adjacent wave has a Happy Gate.  The
resulting product bad-space graph has 16 carry states. ... Thus coupling two consecutive bad waves makes the allowed
infinite GST space strictly thinner than the one-wave bad space.").  BOSS-PALETTE §5 move 5.  Repository mathematics
only: the monolith ErdosTernary2.lean (GSTBadPair L4996, gstStepCarry L4871, gstOutputDigit L4874, gstCarry L4766,
gstDigit L4769, gstCarry_forward_exact_all L6057, gstOutputDigit_forward_exact L4884, GSTTwoWaveBadTrace L16921,
gst_twoWave_badTrace_of_no_navigation L16928, gstNavigationWitness_iff_not_badTrace L5127, GSTSeededAffineBadTrace
L7271, GSTCompleteBadTrace L8484), GSTU2DEventTransport (HappyCell L11) and the kernel-checked seat modules
MX3BadSpaceFixedPointLaw (the bad space as a greatest fixed point: its seeded approximation `mx3SeedApprox`, the carry
shift, the NULL-carry identification) and QW3DualityCriterionLaw (`op114_qw3_cell_criterion`: wave 0 outputs a digit
two exactly at its two-cells).  The characteristic polynomial and the Perron root ρ₂ ≈ 2.23669 of the module are NOT
used and NOT proved here (no real analysis): "thinner" is an exact integer inequality between two counting laws.

THE OBJECT.  A product state is a pair of carries `s = (C₀, C₁)` (16 states).  Wave 0 reads digit `d` from `C₀`;
wave 1 reads the OUTPUT digit of that cell from `C₁`.  A product cell `my5Cell s d` is allowed exactly when neither
cell is a Happy Gate; a product edge moves both carries by the repository's step (`my5Next`).  The two spaces:
  * THE TRACED PRODUCT SPACE: the repository's own `GSTTwoWaveBadTrace R` (the waves of `R` and `4·R`).
  * THE SEEDED PAIR SPACE `my5PairBad D₀ D₁ X Y`: the coupled pair language on the repository's seeded language.

LABELS.  Every public theorem is RESTATEMENT (of which repository theorem) or NEW (which modules it combines).
Section numbers are those of this file; the helper lemmas of §5 (counter, regrouping, shift, linear step) are NEW
and core-Lean only.

§0  my5_cell_iff_happy (RESTATEMENT by definition: GSTBadPair L4996 = ¬ HappyCell, L656 "neither adjacent wave has
    a Happy Gate"); my5_cell_iff_creation (NEW: QW3 `op114_qw3_cell_criterion` + the product cell): the product
    loses a digit exactly when wave 0 CREATEs a digit two that wave 1 reads from the NULL or GST+ carry.
§1  my5_output_digit (RESTATEMENT of gstOutputDigit_forward_exact L4884, row 0 added);
    my5_product_orbit (NEW: gstCarry_forward_exact_all L6057 applied to `4·R` under the coupling);
    my5_orbit (NEW: the pair of carries of `(R, 4·R)` IS the walk of the 16-state product automaton).
§2  my5_trace_iff_pair (NEW: MX3 `mx3_seed_zero_carry`), my5_pair_unfold (NEW), my5G_fixed_point and my5_greatest
    (NEW: the seeded pair space is the greatest fixed point of the product operator; MX3's method).
§3  my5_trace_iff_seeded / my5_trace_iff_complete (NEW: MX3 + the monolith: the product space lies in the one-wave
    bad space times itself), my5_trace_iff_no_navigation (NEW: the converse of L16928 through L5127),
    my5_approx_iff_walk (NEW: §1), my5_approx_iff (NEW: the depth-n projection onto MX3's approximation).
§4  my5_diagonal (NEW, NEGATIVE): for a legal carry the diagonal of the product space is the single trivial stream
    `(0, 0)` -- the one-wave bad space is NOT the diagonal of the product space (my5_old_space_not_diagonal,
    my5_four_not_diagonal with MX3's `4 = 11₃ ∈ B₀`).
§5  my5Count_add / my5Count_le / my5Count_eq / my5Count_zero / my5Count_lt / my5Count_regroup (NEW, core Lean),
    my5WalkG_shift / my5WalkBadB_shift (NEW: MX3's digit shift), my5Cnt_succ (NEW, core Lean + MX3): THE COUNTING
    LAW of a seeded cell automaton, one integer term per edge out of a state.
§6  my5_one_bad_iff (NEW: the one-wave acceptance IS MX3's `mx3SeedApprox`), my5_two_bad_iff (NEW: the product
    acceptance IS the depth-n form of `GSTTwoWaveBadTrace`), my5_walkBad_proj (NEW: the projection law for walks),
    my5_thin (NEW: `bₙ ≤ aₙ` for all `n`), my5_thin_strict (NEW: `bₙ < aₙ` for every `n ≥ 3`, witness `13 = 111₃`
    whose second wave `52 = 1221₃` meets the Happy Gate `(3, 2)` at row 2), my5_thin_small (NOT strict at
    `n = 1, 2`: both counts equal `2, 5`), my5A_ge_two, my5_thin_square (NEW: `bₙ < aₙ²` for `n ≥ 3`).
§7  my5Comb_linear / my5Comb_ind (NEW, core Lean: a linear recursion of the counts propagates along a set of states
    closed under allowed edges), my5Reach_next (NEW: closure of the 12 reachable carry pairs), my5_l6_base (NEW:
    kernel evaluation of the base on the 16 carry pairs), my5_l6_all, my5_b_recursion (NEW:
    `bₙ₊₆ + 3bₙ₊₃ + bₙ₊₁ + bₙ = 2bₙ₊₅ + 2bₙ₊₄` for every `n`; the Perron factor λ⁶ − 2λ⁵ − 2λ⁴ + 3λ³ + λ + 1 of
    module 0035 L662-664 as an integer recursion), my5_a_recursion (RESTATEMENT of the one-wave recursion of module
    0035 L397-425 in the seeded form; MX4 has the same recursion for the dodging classes),
    my5BRec_eq / my5_b_table / my5ARec_eq / my5_a_table (COROLLARIES: the exact tables for `n = 0..12`).

Harness verdict (core Lean 4.33.0-rc2, byte-exact stand-ins, operation-114/wave-19/MY5): 0 errors, 0 sorryAx; every
theorem depends only on propext, Classical.choice, Quot.sound and the named stand-ins (statements copied verbatim
from ErdosTernary2.lean, MX3 and QW3).  The target (every `4^K`, `K ≥ 5`, has a ternary digit 2) is NOT proved here.

Tactics: exact, refine, intro, rcases/obtain, by_cases, rw, simp only (core lemmas), unfold, induction, omega,
decide on closed numerals.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
-/

open GSTU2DEventTransport (HappyCell)

/-! ## 0. The product cells: the 16 carry-pair states on the repository's cells -/

/-- **THE PRODUCT CELL.**  Wave 0 reads digit `d` from carry `s.1`; wave 1 reads the OUTPUT digit of that cell from
carry `s.2`.  The cell is allowed exactly when neither cell is a Happy Gate (module 0035 L656). -/
def my5Cell (s : Nat × Nat) (d : Nat) : Prop :=
  GSTBadPair s.1 d ∧ GSTBadPair s.2 (gstOutputDigit s.1 d)

/-- **THE PRODUCT EDGE.**  Both carries advance by the repository's step `gstStepCarry`. -/
def my5Next (s : Nat × Nat) (d : Nat) : Nat × Nat :=
  (gstStepCarry s.1 d, gstStepCarry s.2 (gstOutputDigit s.1 d))

/-- Module 0035 L656, exactly: a product cell is allowed iff neither adjacent wave has a Happy Gate. -/
theorem my5_cell_iff_happy (s : Nat × Nat) (d : Nat) :
    my5Cell s d ↔ ¬ HappyCell s.1 d ∧ ¬ HappyCell s.2 (gstOutputDigit s.1 d) := Iff.rfl

/-- **THE CREATE-SURVIVE LAW OF THE PRODUCT** (NEW: QW3's cell criterion).  For a legal cell the product cell is
allowed exactly when wave 0's cell is bad and is NOT a CREATE cell read by wave 1 from the NULL or the GST+ carry:
wave 0 outputs a digit two exactly at its two-cells (QW3), a CREATE cell is one of them, and a digit two read from
carry `0` or `3` is wave 1's Happy Gate (SURVIVE).  This is where the product space is thinner than the product
of the one-wave spaces. -/
theorem my5_cell_iff_creation (c0 c1 d : Nat) (hc0 : c0 < 4) (hd : d < 3) :
    my5Cell (c0, c1) d ↔ GSTBadPair c0 d ∧ ¬ (op114_qw3_creationCell c0 d ∧ (c1 = 0 ∨ c1 = 3)) := by
  unfold my5Cell
  by_cases hcre : op114_qw3_creationCell c0 d
  · have hout : gstOutputDigit c0 d = 2 := (op114_qw3_cell_criterion c0 d hc0 hd).2 (Or.inr hcre)
    constructor
    · rintro ⟨hb, hb2⟩
      exact ⟨hb, fun ⟨_, h⟩ => hb2 (by rw [hout]; exact ⟨rfl, h⟩)⟩
    · rintro ⟨hb, hlost⟩
      refine ⟨hb, ?_⟩
      unfold GSTBadPair
      rintro ⟨he, hc1⟩
      exact hlost ⟨hcre, hc1⟩
  · constructor
    · rintro ⟨hb, hb2⟩
      exact ⟨hb, fun ⟨hc, _⟩ => hcre hc⟩
    · rintro ⟨hb, _⟩
      refine ⟨hb, fun ⟨he, _⟩ => ?_⟩
      have hout2 : gstCellOutputV2S c0 d = 2 := he
      rcases (op114_qw3_cell_criterion c0 d hc0 hd).1 hout2 with happy | cre
      · exact hb happy
      · exact hcre cre
#print axioms my5_cell_iff_creation

/-! ## 1. The product orbit: the pair of carries of `(R, 4·R)` is the walk of the product automaton -/

/-- Wave 1's digit at row `p` is wave 0's output digit at row `p` (the repository's output law L4884; row 0 added). -/
theorem my5_output_digit (R : Nat) (p : Nat) :
    gstDigit (4 * R) p = gstOutputDigit (gstCarry R p) (gstDigit R p) := by
  cases p with
  | zero =>
      show (4 * R) / 3 ^ 0 % 3 = _
      rw [Nat.pow_zero, Nat.div_one, mx3_carry_zero, mx3_digit_zero, gstOutputDigit]
      omega
  | succ p => exact gstOutputDigit_forward_exact R (p + 1) (Nat.succ_pos p)

/-- **THE PRODUCT ORBIT LAW** (NEW).  The carry of `4·R` advances by the repository's step under the output digit of
wave 0: the second coordinate of the product state is driven by the first. -/
theorem my5_product_orbit (R : Nat) (p : Nat) :
    gstCarry (4 * R) (p + 1) = gstStepCarry (gstCarry (4 * R) p) (gstOutputDigit (gstCarry R p) (gstDigit R p)) := by
  rw [gstCarry_forward_exact_all (4 * R) p, my5_output_digit R p]

/-- The walk of a seeded cell automaton: `my5Walk cellB next s X j` is the state reached from `s` after reading the
first `j` digits of the stream `X`. -/
def my5Walk (next : Nat × Nat → Nat → Nat × Nat) (s : Nat × Nat) (X : Nat) : Nat → Nat × Nat
  | 0 => s
  | j + 1 => next (my5Walk next s X j) (gstDigit X j)

/-- **THE ORBIT LAW** (NEW).  The pair of carries of `(R, 4·R)` is the walk of the product automaton
`(my5Cell, my5Next)` started at the NULL pair, driven by the digits of `R`. -/
theorem my5_orbit (R : Nat) : ∀ j, my5Walk my5Next (0, 0) R j = (gstCarry R j, gstCarry (4 * R) j) := by
  intro j
  induction j with
  | zero => simp [my5Walk, mx3_carry_zero]
  | succ j ih =>
      show my5Next (my5Walk my5Next (0, 0) R j) (gstDigit R j) = _
      rw [ih]
      show (gstStepCarry (gstCarry R j) (gstDigit R j), gstStepCarry (gstCarry (4 * R) j) _) = _
      rw [gstCarry_forward_exact_all R j, my5_product_orbit R j]

/-! ## 2. The product space as a typed object -/

/-- **THE SEEDED PAIR SPACE.**  Wave 0 reads `X` from carry `D₀`, wave 1 reads `Y` from carry `D₁`, coupled: the
digit of `Y` at every row is the output digit of wave 0's cell. -/
def my5PairBad (D0 D1 X Y : Nat) : Prop :=
  ∀ j, GSTBadPair (gstAffineMulCarry 4 D0 X j) (gstDigit X j) ∧
    GSTBadPair (gstAffineMulCarry 4 D1 Y j) (gstDigit Y j) ∧
    gstDigit Y j = gstOutputDigit (gstAffineMulCarry 4 D0 X j) (gstDigit X j)

/-- The depth-`n` approximation of the repository's two-wave trace. -/
def my5Approx (R : Nat) (n : Nat) : Prop :=
  ∀ j, j < n → GSTBadPair (gstCarry R j) (gstDigit R j) ∧ GSTBadPair (gstCarry (4 * R) j) (gstDigit (4 * R) j)

/-- The repository's two-wave trace is the pair space of `(R, 4·R)` from the NULL pair (MX3: `gstAffineMulCarry 4 0
= gstCarry`). -/
theorem my5_trace_iff_pair (R : Nat) : GSTTwoWaveBadTrace R ↔ my5PairBad 0 0 R (4 * R) := by
  constructor
  · intro h j
    obtain ⟨ha, hb⟩ := h j
    refine ⟨?_, ?_, ?_⟩
    · rw [mx3_seed_zero_carry]; exact ha
    · rw [mx3_seed_zero_carry]; exact hb
    · rw [mx3_seed_zero_carry]; exact my5_output_digit R j
  · intro h j
    obtain ⟨ha, hb, _⟩ := h j
    rw [← mx3_seed_zero_carry R j, ← mx3_seed_zero_carry (4 * R) j]
    exact ⟨ha, hb⟩

/-- **THE UNFOLD LAW OF THE PAIR SPACE.** -/
theorem my5_pair_unfold (D0 D1 X Y : Nat) :
    my5PairBad D0 D1 X Y ↔
      GSTBadPair D0 (gstDigit X 0) ∧ GSTBadPair D1 (gstDigit Y 0) ∧
        gstDigit Y 0 = gstOutputDigit D0 (gstDigit X 0) ∧
        my5PairBad (gstStepCarry D0 (gstDigit X 0)) (gstStepCarry D1 (gstDigit Y 0)) (X / 3) (Y / 3) := by
  constructor
  · intro h
    obtain ⟨h0a, h0b, h0c⟩ := h 0
    simp only [mx3_affine_carry_zero] at h0a h0b h0c
    refine ⟨h0a, h0b, h0c, fun j => ?_⟩
    obtain ⟨h1a, h1b, h1c⟩ := h (j + 1)
    simp only [mx3_seed_carry_shift D0 X j, mx3_seed_digit_shift X j, mx3_seed_carry_shift D1 Y j,
      mx3_seed_digit_shift Y j] at h1a h1b h1c
    exact ⟨h1a, h1b, h1c⟩
  · rintro ⟨h0a, h0b, h0c, h⟩ j
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · have hj0 : j = 0 := by omega
      simp only [hj0, mx3_affine_carry_zero]
      exact ⟨h0a, h0b, h0c⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [mx3_seed_carry_shift D0 X j', mx3_seed_digit_shift X j', mx3_seed_carry_shift D1 Y j',
        mx3_seed_digit_shift Y j']
      exact h j'

/-- **THE PRODUCT OPERATOR** on carry-indexed families of pairs (MX3's stream operator on both waves plus the
coupling at the first cell). -/
def my5G (B : Nat → Nat → Nat → Nat → Prop) : Nat → Nat → Nat → Nat → Prop :=
  fun D0 D1 X Y =>
    GSTBadPair D0 (gstDigit X 0) ∧ GSTBadPair D1 (gstDigit Y 0) ∧
      gstDigit Y 0 = gstOutputDigit D0 (gstDigit X 0) ∧
      B (gstStepCarry D0 (gstDigit X 0)) (gstStepCarry D1 (gstDigit Y 0)) (X / 3) (Y / 3)

theorem my5G_fixed_point : my5G my5PairBad = my5PairBad := by
  funext D0 D1 X Y
  exact propext (my5_pair_unfold D0 D1 X Y).symm

/-- **THE GREATEST-FIXED-POINT LAW OF THE PRODUCT SPACE** (NEW; MX3's method for the one-wave operator).  Every
fixed point of the product operator lies inside the pair space. -/
theorem my5_greatest (B : Nat → Nat → Nat → Nat → Prop) (hB : my5G B = B) (D0 D1 X Y : Nat) (h : B D0 D1 X Y) :
    my5PairBad D0 D1 X Y := by
  have hall : ∀ N, B (gstAffineMulCarry 4 D0 X N) (gstAffineMulCarry 4 D1 Y N) (X / 3^N) (Y / 3^N) := by
    intro N
    induction N with
    | zero =>
        simp only [mx3_affine_carry_zero, Nat.pow_zero, Nat.div_one]
        exact h
    | succ N ih =>
        have hstep : my5G B (gstAffineMulCarry 4 D0 X N) (gstAffineMulCarry 4 D1 Y N) (X / 3^N) (Y / 3^N) := by
          rw [hB]; exact ih
        obtain ⟨_, _, _, htail⟩ := hstep
        have e3x : (X / 3^N) / 3 = X / 3^(N+1) := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have e3y : (Y / 3^N) / 3 = Y / 3^(N+1) := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        simp only [mx3_digit_shiftN, Nat.add_zero, ← mx3_seed_carry_step] at htail
        rw [e3x, e3y] at htail
        exact htail
  intro j
  have hstep : my5G B (gstAffineMulCarry 4 D0 X j) (gstAffineMulCarry 4 D1 Y j) (X / 3^j) (Y / 3^j) := by
    rw [hB]; exact hall j
  obtain ⟨ha, hb, hc, _⟩ := hstep
  rw [mx3_digit_shiftN X j 0, Nat.add_zero] at ha hc
  rw [mx3_digit_shiftN Y j 0, Nat.add_zero] at hb hc
  exact ⟨ha, hb, hc⟩

/-! ## 3. The projection laws and the trace form -/

/-- **PROJECTION LAW, SEEDED FORM.**  A pair of the product space projects onto two one-wave seeded bad traces. -/
theorem my5_pair_proj (D0 D1 X Y : Nat) (h : my5PairBad D0 D1 X Y) :
    GSTSeededAffineBadTrace D0 X ∧ GSTSeededAffineBadTrace D1 Y :=
  ⟨fun j => (h j).1, fun j => (h j).2.1⟩

/-- **PROJECTION LAW, TRACE FORM** (NEW: MX3 + the monolith).  The two-wave trace is the conjunction of the two
one-wave traces, read from the NULL carry: the product space is contained in the one-wave bad space times itself. -/
theorem my5_trace_iff_seeded (R : Nat) :
    GSTTwoWaveBadTrace R ↔ GSTSeededAffineBadTrace 0 R ∧ GSTSeededAffineBadTrace 0 (4 * R) := by
  rw [my5_trace_iff_pair]
  constructor
  · intro h; exact my5_pair_proj 0 0 R (4 * R) h
  · rintro ⟨ha, hb⟩ j
    exact ⟨ha j, hb j, by rw [mx3_seed_zero_carry R j]; exact my5_output_digit R j⟩

/-- **PROJECTION LAW, COMPLETE-TRACE FORM** (MX3 `mx3_seed_zero_iff_complete`). -/
theorem my5_trace_iff_complete (R : Nat) :
    GSTTwoWaveBadTrace R ↔ GSTCompleteBadTrace R ∧ GSTCompleteBadTrace (4 * R) := by
  rw [my5_trace_iff_seeded, mx3_seed_zero_iff_complete, mx3_seed_zero_iff_complete]

/-- **THE NO-NAVIGATION FORM** (NEW: the converse of the monolith's L16928 through L5127). -/
theorem my5_trace_iff_no_navigation (R : Nat) :
    GSTTwoWaveBadTrace R ↔ ¬ GSTNavigationWitness R ∧ ¬ GSTNavigationWitness (4 * R) := by
  constructor
  · intro h
    refine ⟨fun w => (gstNavigationWitness_iff_not_badTrace R).1 w (fun j => (h j).1), ?_⟩
    exact fun w => (gstNavigationWitness_iff_not_badTrace (4 * R)).1 w (fun j => (h j).2)
  · intro h
    exact gst_twoWave_badTrace_of_no_navigation R h.1 h.2
#print axioms my5_trace_iff_no_navigation

/-- **THE WALK FORM OF THE APPROXIMATION** (NEW: §1).  Being two-wave bad through depth `n` is a walk of the
product automaton through allowed cells. -/
theorem my5_approx_iff_walk (R : Nat) (n : Nat) :
    my5Approx R n ↔ ∀ j, j < n → my5Cell (my5Walk my5Next (0, 0) R j) (gstDigit R j) := by
  constructor
  · intro h j hj
    obtain ⟨ha, hb⟩ := h j hj
    rw [my5_orbit R j]
    unfold my5Cell
    exact ⟨ha, by rw [← my5_output_digit R j]; exact hb⟩
  · intro h j hj
    unfold my5Cell at h
    obtain ⟨ha, hb⟩ := h j hj
    simp only [my5_orbit R j] at ha hb
    refine ⟨ha, ?_⟩
    rw [← my5_output_digit R j] at hb
    exact hb

/-- **THE DEPTH-`n` PROJECTION LAW** (NEW: MX3's approximation is the finite form of the seeded language).  The
depth-`n` two-wave approximation is the conjunction of the two depth-`n` one-wave approximations of MX3. -/
theorem my5_approx_iff (R : Nat) (n : Nat) :
    my5Approx R n ↔ mx3SeedApprox 0 R n ∧ mx3SeedApprox 0 (4 * R) n := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [mx3_seed_zero_carry]; exact (h j hj).1
    · rw [mx3_seed_zero_carry]; exact (h j hj).2
  · rintro ⟨ha, hb⟩ j hj
    have e1 := ha j hj
    have e2 := hb j hj
    rw [mx3_seed_zero_carry] at e1 e2
    exact ⟨e1, e2⟩

/-! ## 4. The diagonal of the product space (a negative law) -/

/-- The carry of `X` read from `D` at every row is a multiple of three (the coupling forces it). -/
theorem my5_diagonal_mod (D X : Nat) (h : my5PairBad D D X X) (j : Nat) :
    gstAffineMulCarry 4 D X j % 3 = 0 := by
  obtain ⟨_, _, hc⟩ := h j
  have h1 : gstDigit X j = (gstAffineMulCarry 4 D X j + 4 * gstDigit X j) % 3 :=
    hc.trans (by rw [gstOutputDigit])
  have hlt := gstDigit_lt_three X j
  omega

theorem my5_bad_pair_00 : GSTBadPair 0 0 := by
  unfold GSTBadPair
  decide

/-- All digits of `X` are zero only for the zero stream. -/
theorem my5_zero_of_digits_zero (X : Nat) (h : ∀ j, gstDigit X j = 0) : X = 0 := by
  have aux : ∀ (n X : Nat), X < 3 ^ n → (∀ j, gstDigit X j = 0) → X = 0 := by
    intro n
    induction n with
    | zero =>
        intro X hX _
        rw [Nat.pow_zero] at hX
        omega
    | succ n ih =>
        intro X hX h
        by_cases h3 : X % 3 = 0
        · by_cases hX0 : X = 0
          · exact hX0
          · have hdiv : 3 * (X / 3) + X % 3 = X := Nat.div_add_mod X 3
            rw [h3, Nat.add_zero] at hdiv
            have hrec := ih (X / 3) (by rw [Nat.pow_succ] at hX; omega)
              (fun j => by rw [← mx3_seed_digit_shift X j]; exact h (j + 1))
            omega
        · exact absurd h3 (by rw [← mx3_digit_zero, h 0]; decide)
  exact aux X X (Nat.lt_pow_self (by decide : 1 < 3)) h

/-- **THE DIAGONAL LAW** (NEW, NEGATIVE).  A pair whose two waves are the same stream read from the same LEGAL
carry (`D < 4`, as every carry of the repository is) lies in the product space only for the trivial stream from
the NULL carry: the diagonal of the product space is the single point `(0, 0)`.  The one-wave bad space is NOT
the diagonal of the product space. -/
theorem my5_diagonal (D X : Nat) (hD : D < 4) : my5PairBad D D X X ↔ D = 0 ∧ X = 0 := by
  constructor
  · intro h
    have hmod := my5_diagonal_mod D X h
    have hD3 : D % 3 = 0 := by have := hmod 0; rwa [mx3_affine_carry_zero] at this
    -- `D = 3` is impossible: its next carry is one or two
    have hD0 : D = 0 := by
      by_cases hne : D = 0
      · exact hne
      · obtain ⟨hcell, _, _⟩ := h 0
        rw [mx3_affine_carry_zero] at hcell
        have hD3' : D = 3 := by omega
        rw [hD3'] at hcell
        have hm := hmod 1
        rw [mx3_seed_carry_step, mx3_affine_carry_zero, hD3'] at hm
        rcases hd : gstDigit X 0 with _ | _ | _
        · rw [hd, gstStepCarry] at hm
          exact absurd hm (by decide)
        · rw [hd, gstStepCarry] at hm
          exact absurd hm (by decide)
        · have hlt := gstDigit_lt_three X 0
          exact absurd (hcell ⟨by rw [hd] at hlt; omega, Or.inr rfl⟩) id
    subst hD0
    -- from the NULL carry every digit is zero and every carry stays NULL
    have hcarry : ∀ j, gstAffineMulCarry 4 0 X j = 0 := by
      intro j
      induction j with
      | zero => exact mx3_affine_carry_zero 4 0 X
      | succ j ih =>
          rw [mx3_seed_carry_step, ih]
          obtain ⟨hcell, _, _⟩ := h j
          rw [ih] at hcell
          rcases hd : gstDigit X j with _ | _ | _
          · rfl
          · have hm := hmod (j + 1)
            rw [mx3_seed_carry_step, ih, hd, gstStepCarry] at hm
            exact absurd hm (by decide)
          · have hlt := gstDigit_lt_three X j
            exact absurd (hcell ⟨by rw [hd] at hlt; omega, Or.inl rfl⟩) id
    have hdigit : ∀ j, gstDigit X j = 0 := by
      intro j
      obtain ⟨hcell, _, _⟩ := h j
      rw [hcarry j] at hcell
      rcases hd : gstDigit X j with _ | _ | _
      · rfl
      · have hm := hmod (j + 1)
        rw [mx3_seed_carry_step, hcarry j, hd, gstStepCarry] at hm
        exact absurd hm (by decide)
      · have hlt := gstDigit_lt_three X j
        exact absurd (hcell ⟨by rw [hd] at hlt; omega, Or.inl rfl⟩) id
    exact ⟨rfl, my5_zero_of_digits_zero X hdigit⟩
  · rintro ⟨rfl, rfl⟩ j
    have e0 : gstAffineMulCarry 4 0 0 j = 0 := by simp [gstAffineMulCarry]
    have e1 : gstDigit 0 j = 0 := by simp [gstDigit]
    rw [e0, e1]
    exact ⟨my5_bad_pair_00, my5_bad_pair_00, rfl⟩

/-- **The old space is not the diagonal of the product space**: a nonzero one-wave bad stream (e.g. `4 = 11₃`, MX3)
is never coupled with itself. -/
theorem my5_old_space_not_diagonal (D X : Nat) (hD : D < 4) (hne : X ≠ 0) : ¬ my5PairBad D D X X := by
  intro h
  exact hne ((my5_diagonal D X hD).1 h).2

/-- `4 = 11₃` lies in the one-wave bad space `B₀` (MX3), but `(4, 4)` is not a product pair. -/
theorem my5_four_not_diagonal : GSTSeededAffineBadTrace 0 (4^1) ∧ ¬ my5PairBad 0 0 (4^1) (4^1) :=
  ⟨(mx3_cantorian_one_four_in_space).1, my5_old_space_not_diagonal 0 (4^1) (by decide) (by decide)⟩
#print axioms my5_diagonal
#print axioms my5_old_space_not_diagonal
#print axioms my5_four_not_diagonal

/-! ## 5. The counting law of a seeded cell automaton (core Lean) -/

/-- The walk of a seeded cell automaton on an arbitrary state type `S`. -/
def my5WalkG {S : Type} (next : S → Nat → S) (s : S) (X : Nat) : Nat → S
  | 0 => s
  | j + 1 => next (my5WalkG next s X j) (gstDigit X j)

/-- The stream `X` is accepted through depth `n` from state `s`: every one of its first `n` cells is allowed. -/
def my5WalkBadB {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (s : S) (X : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => my5WalkBadB cellB next s X n && cellB (my5WalkG next s X n) (gstDigit X n)

/-- The number of `x < m` with `p x = true` (a recursive counter over the interval `[0, m)`). -/
def my5Count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => my5Count p m + (p m).toNat

theorem my5Count_succ (p : Nat → Bool) (m : Nat) :
    my5Count p (m + 1) = my5Count p m + (p m).toNat := rfl

/-- **THE INTERVAL LAW OF THE COUNTER**: counting below `a + b` is counting below `a`, then the shifted rest. -/
theorem my5Count_add (p : Nat → Bool) : ∀ (a b : Nat),
    my5Count p (a + b) = my5Count p a + my5Count (fun x => p (a + x)) b := by
  intro a b
  induction b with
  | zero => simp [my5Count]
  | succ b ih =>
      rw [Nat.add_succ, my5Count_succ, ih, my5Count_succ, Nat.add_assoc]

theorem my5Count_le (p q : Nat → Bool) : ∀ (m : Nat), (∀ x, x < m → p x = true → q x = true) →
    my5Count p m ≤ my5Count q m := by
  intro m
  induction m with
  | zero => intro _; exact Nat.le_refl 0
  | succ m ih =>
      intro h
      rw [my5Count_succ, my5Count_succ]
      have h1 : my5Count p m ≤ my5Count q m := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
      by_cases hp : p m = true
      · have hq : q m = true := h m (Nat.lt_succ_self m) hp
        rw [hp, hq, Bool.toNat_true]
        omega
      · have hf : p m = false := by
          cases hq : p m with
          | true => exact absurd hq hp
          | false => rfl
        rw [hf, Bool.toNat_false]
        omega

theorem my5Count_eq (p q : Nat → Bool) : ∀ (m : Nat), (∀ x, x < m → p x = q x) → my5Count p m = my5Count q m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [my5Count_succ, my5Count_succ, ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h m (Nat.lt_succ_self m)]

theorem my5Count_zero (p : Nat → Bool) : ∀ (m : Nat), (∀ x, x < m → p x = false) → my5Count p m = 0 := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [my5Count_succ, ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h m (Nat.lt_succ_self m)]
      rfl

theorem my5Count_three (q : Nat → Bool) :
    my5Count q 3 = (q 0).toNat + (q 1).toNat + (q 2).toNat := by
  rw [show (3 : Nat) = 2 + 1 from rfl, my5Count_succ, show (2 : Nat) = 1 + 1 from rfl, my5Count_succ,
    my5Count_succ, show my5Count q 0 = 0 from rfl, Nat.zero_add]

theorem my5Count_add_one (q : Nat → Bool) (a : Nat) : my5Count (fun x => q (a + x)) 1 = (q a).toNat := by
  rw [show (1 : Nat) = 0 + 1 from rfl, my5Count_succ, show my5Count (fun x => q (a + x)) 0 = 0 from rfl,
    Nat.zero_add, Nat.add_zero]

/-- One step of a count over a lifted predicate. -/
theorem my5Count_succ' (q : Nat → Bool) (c m : Nat) :
    my5Count (fun x => q (c + 3 * x)) (m + 1) = my5Count (fun x => q (c + 3 * x)) m + (q (c + 3 * m)).toNat := by
  rw [my5Count_succ]

/-- **THE REGROUPING LAW.**  The numbers below `3 * m` are exactly the three lifts `d + 3 * x` (`d < 3`, `x < m`)
of the numbers below `m`: this is the first-digit decomposition of the ternary streams of length `n + 1`. -/
theorem my5Count_regroup (p : Nat → Bool) : ∀ (m : Nat),
    my5Count p (3 * m) =
      my5Count (fun x => p (0 + 3 * x)) m + my5Count (fun x => p (1 + 3 * x)) m +
        my5Count (fun x => p (2 + 3 * x)) m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      have e : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [e, my5Count_add p (3 * m) 3, my5Count_three, my5Count_succ', my5Count_succ', my5Count_succ', ih]
      have hc : ∀ d : Nat, p (3 * m + d) = p (d + 3 * m) := fun d => by rw [Nat.add_comm]
      rw [hc 0, hc 1, hc 2]
      omega

/-- The first digit of `d + 3 * X` is `d`; the others are those of `X`. -/
theorem my5_lift_div (d X : Nat) (hd : d < 3) : (d + 3 * X) / 3 = X := by
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd, Nat.zero_add]

/-- **THE SHIFT LAW OF THE WALK.**  After its first digit the walk on `d + 3 * X` is the walk on `X` from the
next state. -/
theorem my5WalkG_shift {S : Type} (next : S → Nat → S) (d : Nat) (s : S) (X : Nat) (hd : d < 3) : ∀ j,
    my5WalkG next s (d + 3 * X) (j + 1) = my5WalkG next (next s d) X j := by
  intro j
  induction j with
  | zero =>
      show next (my5WalkG next s (d + 3 * X) 0) (gstDigit (d + 3 * X) 0) = _
      rw [mx3_digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      rfl
  | succ j ih =>
      show next (my5WalkG next s (d + 3 * X) (j + 1)) (gstDigit (d + 3 * X) (j + 1)) = _
      rw [ih, mx3_seed_digit_shift, my5_lift_div d X hd]
      rfl

/-- **THE SHIFT LAW OF ACCEPTANCE.**  `d + 3 * X` is accepted through depth `n + 1` from `s` iff the first cell
is allowed and `X` is accepted through depth `n` from the next state. -/
theorem my5WalkBadB_shift {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (d : Nat) (s : S) (X : Nat)
    (hd : d < 3) : ∀ n,
    my5WalkBadB cellB next s (d + 3 * X) (n + 1) = (cellB s d && my5WalkBadB cellB next (next s d) X n) := by
  intro n
  induction n with
  | zero =>
      show (true && cellB (my5WalkG next s (d + 3 * X) 0) (gstDigit (d + 3 * X) 0)) = _
      rw [mx3_digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      show ((true && cellB s d) = (cellB s d && true))
      simp
  | succ n ih =>
      show (my5WalkBadB cellB next s (d + 3 * X) (n + 1) &&
          cellB (my5WalkG next s (d + 3 * X) (n + 1)) (gstDigit (d + 3 * X) (n + 1))) = _
      rw [ih, my5WalkG_shift next d s X hd n, mx3_seed_digit_shift, my5_lift_div d X hd, my5WalkBadB,
        Bool.and_assoc]

/-- The number of streams of length `n` accepted from state `s`: THE STATE-RESOLVED COUNT. -/
def my5Cnt {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (s : S) (n : Nat) : Nat :=
  my5Count (fun X => my5WalkBadB cellB next s X n) (3 ^ n)

theorem my5Cnt_zero {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (s : S) :
    my5Cnt cellB next s 0 = 1 := by
  show my5Count (fun X => my5WalkBadB cellB next s X 0) (3 ^ 0) = 1
  -- REPAIR (lane run 52925928228): under Mathlib the goal keeps `3 ^ 0`; reduce it before rewriting.
  rw [Nat.pow_zero]
  rw [show my5Count (fun X => my5WalkBadB cellB next s X 0) 1 =
    my5Count (fun X => my5WalkBadB cellB next s X 0) 0 + (my5WalkBadB cellB next s 0 0).toNat from rfl]
  rfl

/-- **THE COUNTING LAW OF A SEEDED CELL AUTOMATON** (NEW, core Lean).  The streams of length `n + 1` accepted
from `s` are the lifts `d + 3 * X` whose first cell `(s, d)` is allowed, and `X` is accepted from the next
state.  This is the exact integer recursion of the graph (one term per edge out of `s`). -/
theorem my5Cnt_succ {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (s : S) (n : Nat) :
    my5Cnt cellB next s (n + 1) =
      (cellB s 0).toNat * my5Cnt cellB next (next s 0) n +
      (cellB s 1).toNat * my5Cnt cellB next (next s 1) n +
      (cellB s 2).toNat * my5Cnt cellB next (next s 2) n := by
  have hstep (d : Nat) (hd : d < 3) :
      my5Count (fun X => my5WalkBadB cellB next s (d + 3 * X) (n + 1)) (3 ^ n) =
        (cellB s d).toNat * my5Cnt cellB next (next s d) n := by
    rw [my5Count_eq _ _ _ (fun x _ => my5WalkBadB_shift cellB next d s x hd n)]
    by_cases h : cellB s d = true
    · rw [h, Bool.toNat_true, Nat.one_mul]
      unfold my5Cnt
      exact my5Count_eq _ _ _ (fun x _ => by simp only [Bool.true_and])
    · have hf : cellB s d = false := by
        cases hc : cellB s d with
        | true => exact absurd hc h
        | false => rfl
      rw [hf, Bool.toNat_false, Nat.zero_mul]
      exact my5Count_zero _ _ (fun x _ => by simp only [Bool.false_and])
  unfold my5Cnt
  rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3, my5Count_regroup, hstep 0 (by decide), hstep 1 (by decide),
    hstep 2 (by decide)]
  rfl
#print axioms my5Cnt_succ
/-! ## 6. The two instances and the thinning law -/

/-- The repository's bad pair as a Boolean. -/
def my5BadB (C d : Nat) : Bool := !(decide (d = 2) && (decide (C = 0) || decide (C = 3)))

theorem my5BadB_iff (C d : Nat) : my5BadB C d = true ↔ GSTBadPair C d := by
  unfold GSTBadPair my5BadB
  by_cases h2 : d = 2 <;> by_cases h0 : C = 0 <;> by_cases h3 : C = 3 <;> simp [h2, h0, h3]

/-- The product cell as a Boolean. -/
def my5CellB (s : Nat × Nat) (d : Nat) : Bool := my5BadB s.1 d && my5BadB s.2 (gstOutputDigit s.1 d)

theorem my5CellB_iff (s : Nat × Nat) (d : Nat) : my5CellB s d = true ↔ my5Cell s d := by
  unfold my5CellB my5Cell
  rw [Bool.and_eq_true, my5BadB_iff, my5BadB_iff]

/-- **THE ONE-WAVE COUNTS** `aₙ`: the streams of length `n` accepted by the one-wave bad-wave automaton from the
NULL carry (they are exactly MX3's `mx3SeedApprox 0 X n`, by `my5_one_bad_iff`). -/
def my5A (n : Nat) : Nat := my5Cnt my5BadB gstStepCarry 0 n

/-- **THE TWO-WAVE COUNTS** `bₙ`: the streams of length `n` accepted by the product automaton from the NULL pair
(they are exactly the depth-`n` two-wave approximations of §3). -/
def my5B (n : Nat) : Nat := my5Cnt my5CellB my5Next (0, 0) n

theorem my5_walkG_eq (s : Nat × Nat) (X : Nat) (j : Nat) : my5WalkG my5Next s X j = my5Walk my5Next s X j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      show my5Next (my5WalkG my5Next s X j) (gstDigit X j) = _
      rw [ih]
      rfl

/-- The one-wave walk is MX3's seeded carry. -/
theorem my5_one_walk_eq (C X : Nat) : ∀ j, my5WalkG gstStepCarry C X j = gstAffineMulCarry 4 C X j := by
  intro j
  induction j with
  | zero =>
      show C = gstAffineMulCarry 4 C X 0
      exact (mx3_affine_carry_zero 4 C X).symm
  | succ j ih =>
      show gstStepCarry (my5WalkG gstStepCarry C X j) (gstDigit X j) = _
      rw [ih, mx3_seed_carry_step]

/-- **The one-wave acceptance IS MX3's approximation.** -/
theorem my5_one_bad_iff (C X n : Nat) :
    my5WalkBadB my5BadB gstStepCarry C X n = true ↔ mx3SeedApprox C X n := by
  induction n with
  | zero => simp [my5WalkBadB, mx3SeedApprox]
  | succ n ih =>
      rw [my5WalkBadB, Bool.and_eq_true, my5BadB_iff, my5_one_walk_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_or_ge j n with h | h
        · exact h1 j h
        · have : j = n := by omega
          rw [this]
          exact h2
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩

/-- The two-wave acceptance is the walk form of the product cells. -/
theorem my5_walkBad_iff (R n : Nat) :
    my5WalkBadB my5CellB my5Next (0, 0) R n = true ↔
      ∀ j, j < n → my5Cell (my5Walk my5Next (0, 0) R j) (gstDigit R j) := by
  induction n with
  | zero => simp [my5WalkBadB]
  | succ n ih =>
      rw [my5WalkBadB, Bool.and_eq_true, my5CellB_iff, my5_walkG_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_or_ge j n with h | h
        · exact h1 j h
        · have : j = n := by omega
          rw [this]
          exact h2
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩

/-- **The two-wave acceptance IS the depth-`n` two-wave approximation** of the repository's trace. -/
theorem my5_two_bad_iff (R n : Nat) : my5WalkBadB my5CellB my5Next (0, 0) R n = true ↔ my5Approx R n :=
  (my5_walkBad_iff R n).trans (my5_approx_iff_walk R n).symm

/-- The first coordinate of the product walk is the one-wave walk. -/
theorem my5_walk_proj (c0 c1 X : Nat) : ∀ j,
    (my5WalkG my5Next (c0, c1) X j).1 = my5WalkG gstStepCarry c0 X j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      show (my5Next (my5WalkG my5Next (c0, c1) X j) (gstDigit X j)).1 = _
      simp only [my5Next, ih, my5WalkG]

/-- **THE PROJECTION LAW FOR WALKS**: a stream accepted by the product automaton from `(c₀, c₁)` is accepted by
the one-wave automaton from `c₀`. -/
theorem my5_walkBad_proj (c0 c1 X : Nat) : ∀ n,
    my5WalkBadB my5CellB my5Next (c0, c1) X n = true →
      my5WalkBadB my5BadB gstStepCarry c0 X n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      rw [my5WalkBadB, Bool.and_eq_true] at h
      rw [my5WalkBadB, Bool.and_eq_true, ih h.1]
      refine ⟨rfl, ?_⟩
      rw [← my5_walk_proj c0 c1 X n]
      exact (my5BadB_iff _ _).2 ((my5CellB_iff _ _).1 h.2).1

/-- **CONTAINMENT** (NEW): at every depth the two-wave survivors are among the one-wave survivors, `bₙ ≤ aₙ`. -/
theorem my5_thin (n : Nat) : my5B n ≤ my5A n := by
  unfold my5B my5A
  exact my5Count_le _ _ _ (fun x _ => my5_walkBad_proj 0 0 x n)

/-- A point where `p` fails and `q` holds makes the count of `q` strictly larger below any bound past it. -/
theorem my5Count_lt (p q : Nat → Bool) (m x0 : Nat) (hx0 : x0 < m) (hle : ∀ x, x < m → p x = true → q x = true)
    (hp : p x0 = false) (hq : q x0 = true) : my5Count p m < my5Count q m := by
  have e : x0 + 1 + (m - (x0 + 1)) = m := by omega
  rw [← e, my5Count_add p (x0 + 1), my5Count_add q (x0 + 1), my5Count_add p x0 1, my5Count_add q x0 1,
    my5Count_add_one, my5Count_add_one, hp, hq, Bool.toNat_false, Bool.toNat_true]
  have h1 : my5Count p x0 ≤ my5Count q x0 := my5Count_le p q x0 (fun x hx => hle x (by omega))
  have h2 : my5Count (fun x => p (x0 + 1 + x)) (m - (x0 + 1)) ≤
      my5Count (fun x => q (x0 + 1 + x)) (m - (x0 + 1)) :=
    my5Count_le _ _ _ (fun x hx => hle (x0 + 1 + x) (by omega))
  omega

/-- The rows of `13 = 111₃` from row three on carry the digit zero. -/
theorem my5_digit_13 : ∀ j, 3 ≤ j → gstDigit 13 j = 0 := by
  intro j hj
  unfold gstDigit
  have hlt : 13 < 3 ^ j := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    rw [show (3 : Nat) ^ 3 = 27 from rfl] at this
    omega
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- The one-wave walk on `13` from the NULL carry sits in the NULL carry from row four on. -/
theorem my5_one_walk_13 : ∀ j, 4 ≤ j → my5WalkG gstStepCarry 0 13 j = 0 := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (by omega)
  | succ j ih =>
      intro h
      rcases Nat.lt_or_ge j 4 with h4 | h4
      · have : j = 3 := by omega
        rw [this]
        rfl
      · show gstStepCarry (my5WalkG gstStepCarry 0 13 j) (gstDigit 13 j) = 0
        rw [ih (by omega), my5_digit_13 j (by omega)]
        rfl

/-- **The witness**: the own wave of `13 = 111₃` is bad at every row (carries `0,1,1,1,0,0,...`, digits
`1,1,1,0,0,...`), so `13` is a one-wave survivor at every depth. -/
theorem my5_one_bad_13 : ∀ n, my5WalkBadB my5BadB gstStepCarry 0 13 n = true := by
  have base : ∀ n < 5, my5WalkBadB my5BadB gstStepCarry 0 13 n = true := by decide
  have step : ∀ k, my5WalkBadB my5BadB gstStepCarry 0 13 (4 + k) = true := by
    intro k
    induction k with
    | zero => exact base 4 (by omega)
    | succ k ih =>
        rw [show 4 + (k + 1) = (4 + k) + 1 from by omega, my5WalkBadB, ih, Bool.true_and]
        rw [my5_one_walk_13 (4 + k) (by omega), my5_digit_13 (4 + k) (by omega)]
        rfl
  intro n
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · exact base n (by omega)
  · rw [show n = 4 + (n - 4) from by omega]
    exact step (n - 4)

/-- **The witness lost**: the second wave of `13` is `4 · 13 = 52 = 1221₃`, which reads a digit two at row 2 from
the GST+ carry `3` -- the Happy Gate `(3, 2)`.  So `13` is a two-wave survivor at no depth `n ≥ 3`. -/
theorem my5_two_bad_13 : ∀ n, 3 ≤ n → my5WalkBadB my5CellB my5Next (0, 0) 13 n = false := by
  have base : my5WalkBadB my5CellB my5Next (0, 0) 13 3 = false := by decide
  have step : ∀ k, my5WalkBadB my5CellB my5Next (0, 0) 13 (3 + k) = false := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
        rw [show 3 + (k + 1) = (3 + k) + 1 from by omega, my5WalkBadB, ih, Bool.false_and]
  intro n hn
  rw [show n = 3 + (n - 3) from by omega]
  exact step (n - 3)

/-- **THE STRICT THINNING LAW** (NEW).  At every depth `n ≥ 3` the two-wave survivors are strictly fewer than the
one-wave survivors: `bₙ < aₙ`. -/
theorem my5_thin_strict (n : Nat) (hn : 3 ≤ n) : my5B n < my5A n := by
  unfold my5B my5A
  have hlt : 13 < 3 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    rw [show (3 : Nat) ^ 3 = 27 from rfl] at this
    omega
  exact my5Count_lt _ _ _ 13 hlt (fun x _ => my5_walkBad_proj 0 0 x n) (my5_two_bad_13 n hn) (my5_one_bad_13 n)

/-- At depths one and two the two counts are EQUAL (two and five): the thinning starts at depth three. -/
theorem my5_thin_small : my5B 1 = 2 ∧ my5B 2 = 5 ∧ my5A 1 = 2 ∧ my5A 2 = 5 ∧ my5B 3 = 11 ∧ my5A 3 = 12 := by
  decide
#print axioms my5_thin
#print axioms my5_thin_strict
/-- The zero stream is accepted from every state when the digit-zero cells are allowed. -/
theorem my5WB_zero {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (s : S)
    (h0 : ∀ t, cellB t 0 = true) : ∀ n, my5WalkBadB cellB next s 0 n = true := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [my5WalkBadB, ih, Bool.true_and, show gstDigit 0 n = 0 from by simp [gstDigit], h0 _]

/-- A count below a positive bound is positive when the zero stream is accepted. -/
theorem my5Count_pos (p : Nat → Bool) : ∀ (m : Nat), 0 < m → p 0 = true → 0 < my5Count p m := by
  intro m
  induction m with
  | zero => intro h; exact absurd h (Nat.not_lt_zero 0)
  | succ m ih =>
      intro _ h0
      rw [my5Count_succ]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show my5Count p 0 = 0 from rfl, h0]
        decide
      · have := ih hm h0
        omega

/-- The one-wave counts are at least two from depth one on (the lifts of the zero stream from the NULL carry). -/
theorem my5A_ge_two (n : Nat) : 2 ≤ my5A (n + 1) := by
  unfold my5A
  rw [my5Cnt_succ]
  have h0 : my5BadB 0 0 = true := rfl
  have h1 : my5BadB 0 1 = true := rfl
  have h2 : my5BadB 0 2 = false := rfl
  rw [h0, h1, h2, Bool.toNat_true, Bool.toNat_false, Nat.one_mul, Nat.one_mul, Nat.zero_mul,
    show gstStepCarry 0 0 = 0 from rfl, show gstStepCarry 0 1 = 1 from rfl]
  have c0 := my5Count_pos (fun X => my5WalkBadB my5BadB gstStepCarry 0 X n) (3 ^ n) (Nat.pow_pos (by decide : 0 < 3))
    (my5WB_zero my5BadB gstStepCarry 0 (fun t => rfl) n)
  have c1 := my5Count_pos (fun X => my5WalkBadB my5BadB gstStepCarry 1 X n) (3 ^ n) (Nat.pow_pos (by decide : 0 < 3))
    (my5WB_zero my5BadB gstStepCarry 1 (fun t => rfl) n)
  unfold my5Cnt
  omega

/-- **THE SQUARE FORM**: at every depth `n ≥ 3` the two-wave survivors are fewer than the SQUARE of the one-wave
survivors (the product space sits strictly inside the one-wave bad space times itself). -/
theorem my5_thin_square (n : Nat) (hn : 3 ≤ n) : my5B n < my5A n * my5A n := by
  have h := my5_thin_strict n hn
  have h2 := my5A_ge_two (n - 1)
  have : n - 1 + 1 = n := by omega
  rw [this] at h2
  exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (by omega))

/-! ## 7. The growth law: the exact integer recursions of the two counting laws -/

/-- The linear combination `Σᵢ lᵢ · v s (n + i)` of the shifts of a state-resolved sequence. -/
def my5Comb (v : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | n, c :: l => c * v n + my5Comb v (n + 1) l

/-- The same, state-resolved. -/
def my5CombS {S : Type} (v : S → Nat → Nat) (l : List Nat) (n : Nat) (s : S) : Nat := my5Comb (v s) n l

/-- **THE LINEAR STEP** (NEW, core Lean).  If `v` obeys the counting recursion of a seeded cell automaton, then
so does every linear combination of the shifts of `v`. -/
theorem my5Comb_linear {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (v : S → Nat → Nat)
    (hv : ∀ n s, v s (n + 1) = (cellB s 0).toNat * v (next s 0) n + (cellB s 1).toNat * v (next s 1) n +
      (cellB s 2).toNat * v (next s 2) n) (l : List Nat) : ∀ (n : Nat) (s : S),
    my5CombS v l (n + 1) s = (cellB s 0).toNat * my5CombS v l n (next s 0) +
      (cellB s 1).toNat * my5CombS v l n (next s 1) + (cellB s 2).toNat * my5CombS v l n (next s 2) := by
  induction l with
  | nil => intro n s; simp [my5CombS, my5Comb]
  | cons c l ih =>
      intro n s
      show c * v s (n + 1) + my5CombS v l (n + 1 + 1) s = _
      rw [hv n s, ih (n + 1) s]
      cases h0 : cellB s 0 <;> cases h1 : cellB s 1 <;> cases h2 : cellB s 2 <;>
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul,
          Nat.zero_add, Nat.add_zero, my5CombS, my5Comb] <;>
        omega

/-- A cell's weight times an equation that holds when the cell is allowed. -/
theorem my5_cell_mul {S : Type} (cellB : S → Nat → Bool) (s : S) (d : Nat) (x y : Nat)
    (h : cellB s d = true → x = y) : (cellB s d).toNat * x = (cellB s d).toNat * y := by
  cases hc : cellB s d with
  | false => rw [Bool.toNat_false, Nat.zero_mul, Nat.zero_mul]
  | true => rw [Bool.toNat_true, Nat.one_mul, Nat.one_mul]; exact h hc

/-- **THE INDUCTION ALONG THE REACHABLE STATES** (NEW, core Lean).  If a linear recursion of the counts holds at
depth `0` on a set of states closed under allowed edges, it holds at every depth on that set. -/
theorem my5Comb_ind {S : Type} (cellB : S → Nat → Bool) (next : S → Nat → S) (reach : S → Prop)
    (hreach : ∀ s, reach s → ∀ d, d < 3 → cellB s d = true → reach (next s d))
    (l r : List Nat)
    (h0 : ∀ s, reach s → my5CombS (my5Cnt cellB next) l 0 s = my5CombS (my5Cnt cellB next) r 0 s) :
    ∀ (n : Nat) (s : S), reach s →
      my5CombS (my5Cnt cellB next) l n s = my5CombS (my5Cnt cellB next) r n s := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
      intro s hs
      rw [my5Comb_linear cellB next _ (fun n s => my5Cnt_succ cellB next s n) l n s,
        my5Comb_linear cellB next _ (fun n s => my5Cnt_succ cellB next s n) r n s]
      have e0 := my5_cell_mul cellB s 0 _ _ (fun hc => ih (next s 0) (hreach s hs 0 (by decide) hc))
      have e1 := my5_cell_mul cellB s 1 _ _ (fun hc => ih (next s 1) (hreach s hs 1 (by decide) hc))
      have e2 := my5_cell_mul cellB s 2 _ _ (fun hc => ih (next s 2) (hreach s hs 2 (by decide) hc))
      omega

/-- The states reachable from the NULL pair by allowed product edges (12 of the 16 carry pairs). -/
def my5ReachB : Nat × Nat → Bool
  | (0, _) => true
  | (1, 0) => true
  | (1, 1) => true
  | (1, 2) => true
  | (1, 3) => true
  | (2, 0) => true
  | (2, 1) => true
  | (3, 0) => true
  | (3, 1) => true
  | _ => false

theorem my5ReachB_zero : my5ReachB (0, 0) = true := rfl

/-- **CLOSURE OF THE REACHABLE STATES** (kernel-checked on the `16 × 3` cells): an allowed product edge from a
reachable state lands in a reachable state. -/
theorem my5Reach_next : ∀ a < 4, ∀ b < 4, my5ReachB (a, b) = true → ∀ d < 3, my5CellB (a, b) d = true →
    my5ReachB (my5Next (a, b) d) = true := by decide

/-- The coefficient lists of the Perron factor `λ⁶ − 2λ⁵ − 2λ⁴ + 3λ³ + λ + 1` of module 0035 L662-664
(ascending; left: the positive signs, right: the negative signs). -/
def my5L6 : List Nat := [1, 1, 0, 3, 0, 0, 1]
def my5R6 : List Nat := [0, 0, 0, 0, 2, 2, 0]

/-- **THE BASE CASE** (kernel evaluation): the recursion holds at depth `0` on every reachable state.  The counts
through depth 6 are expanded by the counting law itself (so the kernel evaluates a shallow arithmetic tree of
allowed cells, not a walk over `3⁶` streams). -/
theorem my5_l6_base : ∀ a < 4, ∀ b < 4, my5ReachB (a, b) = true →
    my5CombS (my5Cnt my5CellB my5Next) my5L6 0 (a, b) = my5CombS (my5Cnt my5CellB my5Next) my5R6 0 (a, b) := by
  simp only [my5L6, my5R6, my5CombS, my5Comb, my5Cnt_succ]
  decide

/-- The combination of the coefficient lists, spelled out. -/
theorem my5Comb_l6 (v : Nat × Nat → Nat → Nat) (n : Nat) (s : Nat × Nat) :
    my5CombS v my5L6 n s = v s n + v s (n + 1) + 3 * v s (n + 3) + v s (n + 6) ∧
      my5CombS v my5R6 n s = 2 * v s (n + 4) + 2 * v s (n + 5) := by
  constructor <;>
    simp only [my5CombS, my5Comb, my5L6, my5R6, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
      Nat.add_assoc] <;> omega

/-- **THE GROWTH LAW OF THE PRODUCT SPACE ON THE REACHABLE STATES** (NEW). -/
theorem my5_l6_all : ∀ (n : Nat) (s : Nat × Nat), my5ReachB s = true → s.1 < 4 → s.2 < 4 →
    my5CombS (my5Cnt my5CellB my5Next) my5L6 n s = my5CombS (my5Cnt my5CellB my5Next) my5R6 n s := by
  intro n s h1 h2 h3
  refine my5Comb_ind my5CellB my5Next (fun s => my5ReachB s = true ∧ s.1 < 4 ∧ s.2 < 4) ?_ _ _ ?_ n s ⟨h1, h2, h3⟩
  · intro s hs d hd hc
    have hout : gstOutputDigit s.1 d < 3 := by
      unfold gstOutputDigit
      exact Nat.mod_lt _ (by decide)
    exact ⟨my5Reach_next s.1 hs.2.1 s.2 hs.2.2 hs.1 d hd hc, gstStepCarry_product_bounded s.1 d hs.2.1 hd,
      gstStepCarry_product_bounded s.2 (gstOutputDigit s.1 d) hs.2.2 hout⟩
  · intro s hs
    exact my5_l6_base s.1 hs.2.1 s.2 hs.2.2 hs.1
#print axioms my5_l6_all

/-- **THE EXACT INTEGER RECURSION OF THE TWO-WAVE COUNTS** (NEW).  For every `n`,
`bₙ₊₆ + 3 bₙ₊₃ + bₙ₊₁ + bₙ = 2 bₙ₊₅ + 2 bₙ₊₄`: the Perron factor of module 0035 L662-664 read as an integer
recursion, derived from the graph (§5, §7) and not from the spectral radius. -/
theorem my5_b_recursion (n : Nat) :
    my5B (n + 6) + 3 * my5B (n + 3) + my5B (n + 1) + my5B n = 2 * my5B (n + 5) + 2 * my5B (n + 4) := by
  have h := my5_l6_all n (0, 0) my5ReachB_zero (by decide) (by decide)
  rw [(my5Comb_l6 _ n (0, 0)).1, (my5Comb_l6 _ n (0, 0)).2] at h
  unfold my5B
  omega
#print axioms my5_b_recursion

/-- The coefficient lists of the one-wave factor `λ³ − 2λ² − 2λ + 2` of module 0035 L410 (ascending). -/
def my5L3 : List Nat := [2, 0, 0, 1]
def my5R3 : List Nat := [0, 2, 2, 0]

theorem my5_l3_base : ∀ c < 4,
    my5CombS (my5Cnt my5BadB gstStepCarry) my5L3 0 c = my5CombS (my5Cnt my5BadB gstStepCarry) my5R3 0 c := by
  simp only [my5L3, my5R3, my5CombS, my5Comb, my5Cnt_succ]
  decide

theorem my5Comb_c3 (v : Nat → Nat → Nat) (n : Nat) (c : Nat) :
    my5CombS v my5L3 n c = 2 * v c n + v c (n + 3) ∧ my5CombS v my5R3 n c = 2 * v c (n + 1) + 2 * v c (n + 2) := by
  constructor <;> simp [my5CombS, my5Comb, my5L3, my5R3] <;> omega

/-- **THE ONE-WAVE RECURSION** (RESTATEMENT of the one-wave recursion of module 0035 L397-425 in the seeded form;
MX4 proves the same recursion for the dodging classes): for every `n`, `2 aₙ + aₙ₊₃ = 2 aₙ₊₁ + 2 aₙ₊₂`. -/
theorem my5_a_recursion (n : Nat) : 2 * my5A n + my5A (n + 3) = 2 * my5A (n + 1) + 2 * my5A (n + 2) := by
  have h := my5Comb_ind my5BadB gstStepCarry (fun c => c < 4)
    (fun c hc d hd _ => gstStepCarry_product_bounded c d hc hd) _ _ my5_l3_base n 0 (by decide)
  rw [(my5Comb_c3 _ n 0).1, (my5Comb_c3 _ n 0).2] at h
  exact h
#print axioms my5_a_recursion

/-- The two-wave counts as a recursive sequence (the recursion of `my5_b_recursion` with the six initial values). -/
def my5BRec : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 11
  | 4 => 25
  | 5 => 56
  | n + 6 => 2 * my5BRec (n + 5) + 2 * my5BRec (n + 4) - (3 * my5BRec (n + 3) + my5BRec (n + 1) + my5BRec n)

theorem my5B_init :
    my5B 0 = 1 ∧ my5B (0 + 1) = 2 ∧ my5B (0 + 1 + 1) = 5 ∧ my5B (0 + 1 + 1 + 1) = 11 ∧
      my5B (0 + 1 + 1 + 1 + 1) = 25 ∧ my5B (0 + 1 + 1 + 1 + 1 + 1) = 56 := by
  unfold my5B
  simp only [my5Cnt_succ]
  decide

theorem my5BRec_eq : ∀ n, my5BRec n = my5B n := by
  intro n
  have aux : ∀ k n, n < k + 6 → my5BRec n = my5B n := by
    intro k
    induction k with
    | zero =>
        intro n hn
        have hv : my5BRec 0 = 1 ∧ my5BRec 1 = 2 ∧ my5BRec 2 = 5 ∧ my5BRec 3 = 11 ∧ my5BRec 4 = 25 ∧
            my5BRec 5 = 56 := by decide
        match n, hn with
        | 0, _ => exact hv.1.trans my5B_init.1.symm
        | 1, _ => exact hv.2.1.trans my5B_init.2.1.symm
        | 2, _ => exact hv.2.2.1.trans my5B_init.2.2.1.symm
        | 3, _ => exact hv.2.2.2.1.trans my5B_init.2.2.2.1.symm
        | 4, _ => exact hv.2.2.2.2.1.trans my5B_init.2.2.2.2.1.symm
        | 5, _ => exact hv.2.2.2.2.2.trans my5B_init.2.2.2.2.2.symm
        | (m + 6), h => exact absurd h (by omega)
    | succ k ih =>
        intro n hn
        rcases Nat.lt_or_ge n (k + 6) with h | h
        · exact ih n h
        · have hn6 : n = k + 6 := by omega
          rw [hn6]
          have hr : my5BRec (k + 6) = 2 * my5BRec (k + 5) + 2 * my5BRec (k + 4) -
              (3 * my5BRec (k + 3) + my5BRec (k + 1) + my5BRec k) := rfl
          rw [hr, ih (k + 5) (by omega), ih (k + 4) (by omega), ih (k + 3) (by omega), ih (k + 1) (by omega),
            ih k (by omega)]
          have := my5_b_recursion k
          omega
  exact aux n n (by omega)

/-- **THE TABLE OF THE TWO-WAVE COUNTS** (COROLLARY of the recursion; `n = 0..12`). -/
theorem my5_b_table :
    my5B 0 = 1 ∧ my5B 1 = 2 ∧ my5B 2 = 5 ∧ my5B 3 = 11 ∧ my5B 4 = 25 ∧ my5B 5 = 56 ∧ my5B 6 = 126 ∧
      my5B 7 = 282 ∧ my5B 8 = 632 ∧ my5B 9 = 1414 ∧ my5B 10 = 3165 ∧ my5B 11 = 7080 ∧ my5B 12 = 15840 := by
  rw [← my5BRec_eq 0, ← my5BRec_eq 1, ← my5BRec_eq 2, ← my5BRec_eq 3, ← my5BRec_eq 4, ← my5BRec_eq 5,
    ← my5BRec_eq 6, ← my5BRec_eq 7, ← my5BRec_eq 8, ← my5BRec_eq 9, ← my5BRec_eq 10, ← my5BRec_eq 11,
    ← my5BRec_eq 12]
  decide

/-- The one-wave counts as a recursive sequence. -/
def my5ARec : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | n + 3 => 2 * my5ARec (n + 2) + 2 * my5ARec (n + 1) - 2 * my5ARec n

theorem my5A_init : my5A 0 = 1 ∧ my5A (0 + 1) = 2 ∧ my5A (0 + 1 + 1) = 5 := by
  unfold my5A
  simp only [my5Cnt_succ]
  decide

theorem my5ARec_eq : ∀ n, my5ARec n = my5A n := by
  intro n
  have aux : ∀ k n, n < k + 3 → my5ARec n = my5A n := by
    intro k
    induction k with
    | zero =>
        intro n hn
        have hv : my5ARec 0 = 1 ∧ my5ARec 1 = 2 ∧ my5ARec 2 = 5 := by decide
        match n, hn with
        | 0, _ => exact hv.1.trans my5A_init.1.symm
        | 1, _ => exact hv.2.1.trans my5A_init.2.1.symm
        | 2, _ => exact hv.2.2.trans my5A_init.2.2.symm
        | (m + 3), h => exact absurd h (by omega)
    | succ k ih =>
        intro n hn
        rcases Nat.lt_or_ge n (k + 3) with h | h
        · exact ih n h
        · have hn3 : n = k + 3 := by omega
          rw [hn3]
          have hr : my5ARec (k + 3) = 2 * my5ARec (k + 2) + 2 * my5ARec (k + 1) - 2 * my5ARec k := rfl
          rw [hr, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
          have := my5_a_recursion k
          omega
  exact aux n n (by omega)

/-- **THE TABLE OF THE ONE-WAVE COUNTS** (COROLLARY; `n = 0..12`; MX3's report lists the same numbers). -/
theorem my5_a_table :
    my5A 0 = 1 ∧ my5A 1 = 2 ∧ my5A 2 = 5 ∧ my5A 3 = 12 ∧ my5A 4 = 30 ∧ my5A 5 = 74 ∧ my5A 6 = 184 ∧
      my5A 7 = 456 ∧ my5A 8 = 1132 ∧ my5A 9 = 2808 ∧ my5A 10 = 6968 ∧ my5A 11 = 17288 ∧ my5A 12 = 42896 := by
  rw [← my5ARec_eq 0, ← my5ARec_eq 1, ← my5ARec_eq 2, ← my5ARec_eq 3, ← my5ARec_eq 4, ← my5ARec_eq 5,
    ← my5ARec_eq 6, ← my5ARec_eq 7, ← my5ARec_eq 8, ← my5ARec_eq 9, ← my5ARec_eq 10, ← my5ARec_eq 11,
    ← my5ARec_eq 12]
  decide

/-! ### Axioms of every public theorem -/
#print axioms my5_cell_iff_happy
#print axioms my5_cell_iff_creation
#print axioms my5_output_digit
#print axioms my5_product_orbit
#print axioms my5_orbit
#print axioms my5_trace_iff_pair
#print axioms my5_pair_unfold
#print axioms my5G_fixed_point
#print axioms my5_greatest
#print axioms my5_pair_proj
#print axioms my5_trace_iff_seeded
#print axioms my5_trace_iff_complete
#print axioms my5_trace_iff_no_navigation
#print axioms my5_approx_iff_walk
#print axioms my5_approx_iff
#print axioms my5_diagonal_mod
#print axioms my5_bad_pair_00
#print axioms my5_zero_of_digits_zero
#print axioms my5_diagonal
#print axioms my5_old_space_not_diagonal
#print axioms my5_four_not_diagonal
#print axioms my5Count_succ
#print axioms my5Count_add
#print axioms my5Count_le
#print axioms my5Count_eq
#print axioms my5Count_zero
#print axioms my5Count_three
#print axioms my5Count_add_one
#print axioms my5Count_succ'
#print axioms my5Count_regroup
#print axioms my5_lift_div
#print axioms my5WalkG_shift
#print axioms my5WalkBadB_shift
#print axioms my5Cnt_zero
#print axioms my5Cnt_succ
#print axioms my5BadB_iff
#print axioms my5CellB_iff
#print axioms my5_walkG_eq
#print axioms my5_one_walk_eq
#print axioms my5_one_bad_iff
#print axioms my5_walkBad_iff
#print axioms my5_two_bad_iff
#print axioms my5_walk_proj
#print axioms my5_walkBad_proj
#print axioms my5_thin
#print axioms my5Count_lt
#print axioms my5_digit_13
#print axioms my5_one_walk_13
#print axioms my5_one_bad_13
#print axioms my5_two_bad_13
#print axioms my5_thin_strict
#print axioms my5_thin_small
#print axioms my5WB_zero
#print axioms my5Count_pos
#print axioms my5A_ge_two
#print axioms my5_thin_square
#print axioms my5Comb_linear
#print axioms my5_cell_mul
#print axioms my5Comb_ind
#print axioms my5ReachB_zero
#print axioms my5Reach_next
#print axioms my5_l6_base
#print axioms my5Comb_l6
#print axioms my5_l6_all
#print axioms my5_b_recursion
#print axioms my5_l3_base
#print axioms my5Comb_c3
#print axioms my5_a_recursion
#print axioms my5B_init
#print axioms my5BRec_eq
#print axioms my5_b_table
#print axioms my5A_init
#print axioms my5ARec_eq
#print axioms my5_a_table
