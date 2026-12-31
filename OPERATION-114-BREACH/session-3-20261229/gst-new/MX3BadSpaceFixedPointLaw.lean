import ErdosTernary2
import S3ResidueNavigationLaw
import PFDivisionFCarryGeometryLaw
import PADivisionAForcingLaw
import PYResidualFaceLaw
import PZOmegaDescentLaw

/-!
# Operation 114, seat MX3 (alien builder): THE BAD SPACE AS A GREATEST FIXED POINT OF THE GRAPH (Boss's unexecuted move 3)

modules/0035_docs_GST_GRAPH_OMEGA_INFINITY_INTEGRATED.md L373-387 ("The exact GST transition table gives the
following greatest-fixed-point equations ... They describe all infinite bad GST paths simultaneously") and L425-427
("GST bad infinity is a strict thin invariant subspace of the full ternary space. Infinity is controlled by the
graph itself; no finite witness bound is needed for this statement.").  The plan's names `GSTBadStream`,
`GSTBadSpace`, `gst_badSpace_unfold` exist in no Lean file (BOSS-PALETTE §4, plan 2).  Repository mathematics
only: the monolith ErdosTernary2.lean (GSTBadPair L4996, gstStepCarry L4871, gstAffineMulCarry L6777,
GSTSeededAffineBadTrace L7271, GSTOmegaState L6844, gstOmegaStep L6857, gstOmega L6870, GSTOmegaGatePolynomial
L6939, GSTOmegaBadSet L7013, GSTOmegaInfiniteBadTrace L7035, GSTResidualOmegaTermination L7058) and the
kernel-checked law modules S3, PF, PA, PY, PZ.  Line numbers of the ingredients are in operation-114/reports/MX3.md.

Two spaces carry the same graph.  (a) THE Ω STATE SPACE: the operator `mx3F` on sets of Ω states ("one Ω step
keeps the state bad", §1); the repository's `GSTOmegaInfiniteBadTrace s k m` is its greatest fixed point read on
the canonical initial state `gstOmega s k m 0` (§4).  (b) THE STREAM SPACE of module 0035 §13: the carry-indexed
sets `B_D` are the repository's seeded language `GSTSeededAffineBadTrace D` (the carry injected by the seed IS
the initial carry); its unfold equations are §6 (the four equations of module 0035 L377-383 are PROVED exactly
as printed), its mod-27 residual decomposition §7.  Nothing is baked into a definition: every `mx3_` name below is either a transparent definition in repository objects or a theorem.
Tactics: exact, intro, rw, simp only (core lemmas), unfold, induction, rcases, omega, decide on closed numerals
(27 residue classes; 4^5 = 1024), funext.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
-/

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## 0. Cells: the bad-wave automaton on an Ω state -/

/-- The bad cell of an Ω state: its parent cell `(parentCarry, parentDigit)` is accepted by the repository's
four-state bad-wave automaton (`GSTBadPair`, L4996) -- it is not a Happy Gate. -/
def mx3BadCell (w : GSTOmegaState) : Prop := GSTBadPair w.parentCarry w.parentDigit

/-- The Happy (gate) cell of an Ω state: the complement of the bad cell. -/
def mx3HappyCell (w : GSTOmegaState) : Prop := ¬ mx3BadCell w

/-- The monolith's collision polynomial (L6939) is nonzero exactly on bad cells. -/
theorem mx3_gate_ne_zero_iff_bad_cell (w : GSTOmegaState) :
    GSTOmegaGatePolynomial w ≠ 0 ↔ mx3BadCell w := by
  unfold mx3BadCell GSTBadPair
  constructor
  · intro h hgate
    exact h ((gst_omega_gate_polynomial_zero_iff w).2 hgate)
  · intro h h0
    exact h ((gst_omega_gate_polynomial_zero_iff w).1 h0)

/-! ## 1. The graph operator on sets of Ω states -/

/-- The step orbit of an Ω state under `gstOmegaStep A` (core-only iteration: `f^[n]` is Mathlib's). -/
def mx3Orbit (A : Nat) (w : GSTOmegaState) : Nat → GSTOmegaState
  | 0 => w
  | j+1 => gstOmegaStep A (mx3Orbit A w j)

theorem mx3Orbit_succ (A : Nat) (w : GSTOmegaState) (j : Nat) :
    mx3Orbit A w (j+1) = gstOmegaStep A (mx3Orbit A w j) := rfl

/-- The orbit of the stepped state is the shifted orbit (the causality of the step). -/
theorem mx3Orbit_shift (A : Nat) (w : GSTOmegaState) (j : Nat) :
    mx3Orbit A w (j+1) = mx3Orbit A (gstOmegaStep A w) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mx3Orbit_succ, ih, mx3Orbit_succ]

/-- **THE GRAPH OPERATOR** (Boss's move 3): `mx3F A X` is the set of Ω states whose own cell is bad and whose
Ω step lands in `X` -- "one Ω step keeps the state bad". -/
def mx3F (A : Nat) (X : GSTOmegaState → Prop) : GSTOmegaState → Prop :=
  fun w => mx3BadCell w ∧ X (gstOmegaStep A w)

/-- **THE INFINITE BAD SPACE**: every iterate of the state is bad. -/
def mx3BadSpace (A : Nat) (w : GSTOmegaState) : Prop := ∀ j, mx3BadCell (mx3Orbit A w j)

/-- The finite approximation at level `N`: the state is bad through its first `N` cells. -/
def mx3BadApprox (A : Nat) (N : Nat) (w : GSTOmegaState) : Prop :=
  ∀ j, j < N → mx3BadCell (mx3Orbit A w j)

/-- **THE UNFOLD LAW OF THE APPROXIMATION**: being bad through `N+1` steps is being bad now and bad through
`N` steps after one step. -/
theorem mx3BadApprox_succ (A : Nat) (N : Nat) (w : GSTOmegaState) :
    mx3BadApprox A (N+1) w ↔ mx3BadCell w ∧ mx3BadApprox A N (gstOmegaStep A w) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ N), fun j hj => ?_⟩
    rw [← mx3Orbit_shift]
    exact h (j+1) (Nat.succ_lt_succ hj)
  · rintro ⟨hb, h⟩ j hj
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · have h0 : j = 0 := by omega
      rw [h0]
      exact hb
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [mx3Orbit_shift]
      exact h j' (by omega)

/-! ## 2. The fixed point -/

/-- **THE UNFOLD LAW OF THE BAD SPACE** (`gst_badSpace_unfold` of module 0035, Ω form). -/
theorem mx3BadSpace_unfold (A : Nat) (w : GSTOmegaState) :
    mx3BadSpace A w ↔ (mx3BadCell w ∧ mx3BadSpace A (gstOmegaStep A w)) := by
  constructor
  · intro h
    refine ⟨h 0, fun j => ?_⟩
    rw [← mx3Orbit_shift]
    exact h (j+1)
  · rintro ⟨hb, h⟩ j
    cases j with
  | zero => exact hb
  | succ j =>
    rw [mx3Orbit_shift]
    exact h j

/-- **THE FIXED-POINT LAW.**  The infinite bad space is a fixed point of the graph operator. -/
theorem mx3BadSpace_fixed_point (A : Nat) : mx3F A (mx3BadSpace A) = mx3BadSpace A := by
  funext w
  exact propext ((mx3BadSpace_unfold A w).symm)

/-- **THE GREATEST-FIXED-POINT LAW.**  Every fixed point of the graph operator lies inside the bad space. -/
theorem mx3_greatest_fixed_point (A : Nat) (X : GSTOmegaState → Prop) (hX : mx3F A X = X)
    (w : GSTOmegaState) (hw : X w) : mx3BadSpace A w := by
  have hall : ∀ j, X (mx3Orbit A w j) := by
    intro j
    induction j with
    | zero => exact hw
    | succ j ih =>
      have hstep : mx3F A X (mx3Orbit A w j) := by rw [hX]; exact ih
      exact hstep.2
  intro j
  have hstep : mx3F A X (mx3Orbit A w j) := by rw [hX]; exact hall j
  exact hstep.1

/-- The bad space is the intersection of all its finite approximations. -/
theorem mx3BadSpace_iff_all_approx (A : Nat) (w : GSTOmegaState) :
    mx3BadSpace A w ↔ ∀ N, mx3BadApprox A N w :=
  ⟨fun h _ j _ => h j, fun h j => h (j+1) j (Nat.lt_succ_self j)⟩

/-- The approximations are the iterates of the graph operator on the full space. -/
theorem mx3BadApprox_eq_F (A : Nat) (N : Nat) :
    mx3F A (mx3BadApprox A N) = mx3BadApprox A (N+1) := by
  funext w
  exact propext ((mx3BadApprox_succ A N w).symm)

/-- The iterates of the graph operator on the full space. -/
def mx3FPow (A : Nat) : Nat → (GSTOmegaState → Prop)
  | 0 => fun _ => True
  | N+1 => mx3F A (mx3FPow A N)

/-- The level-`N` approximation IS the `N`-th iterate of the graph operator on the full space; hence the bad
space, the greatest fixed point, is the intersection `⋂_N mx3FPow A N` of all the iterates. -/
theorem mx3FPow_iff (A : Nat) : ∀ N w, mx3FPow A N w ↔ mx3BadApprox A N w
  | 0, _ => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => trivial⟩
  | N+1, w => by
      show (mx3BadCell w ∧ mx3FPow A N (gstOmegaStep A w)) ↔ _
      rw [mx3FPow_iff A N, ← mx3BadApprox_succ]

/-! ## 3. The no-finite-search principle, made exact -/

/-- The approximations are decreasing in the level. -/
theorem mx3BadApprox_decreasing (A : Nat) (N : Nat) (w : GSTOmegaState) (h : mx3BadApprox A (N+1) w) :
    mx3BadApprox A N w := fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- **CONTAINMENT.**  At every level `N` the finite approximation contains the infinite bad space. -/
theorem mx3BadSpace_subset_approx (A : Nat) (N : Nat) (w : GSTOmegaState) (h : mx3BadSpace A w) :
    mx3BadApprox A N w := fun j _ => h j

/-- LEAST-INDEX LAW (core-only: Mathlib's `Nat.find` is not available in the lane). -/
theorem mx3_least (Q : Nat → Prop) (h : ∃ j, Q j) : ∃ p, Q p ∧ ∀ i, i < p → ¬ Q i := by
  obtain ⟨j, hj⟩ := h
  have key : ∀ n : Nat, ∀ j, Q j → j ≤ n → ∃ p, p ≤ j ∧ Q p ∧ ∀ i, i < p → ¬ Q i := by
    intro n
    induction n with
    | zero =>
        intro j hj _
        have h0 : j = 0 := by omega
        subst h0
        exact ⟨0, Nat.le_refl 0, hj, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
        intro j hj hle
        rcases Classical.em (∃ i, i < j ∧ Q i) with ⟨i, hilt, hQi⟩ | hnone
        · obtain ⟨p, hpj, hpQ, hpmin⟩ := ih i hQi (by omega)
          exact ⟨p, by omega, hpQ, hpmin⟩
        · exact ⟨j, Nat.le_refl j, hj, fun i hi hqi => hnone ⟨i, hi, hqi⟩⟩
  obtain ⟨p, _, hpQ, hpmin⟩ := key j j hj (Nat.le_refl j)
  exact ⟨p, hpQ, hpmin⟩

/-- `p` is the first Happy cell of the orbit of `w`: a Happy cell with every earlier cell bad. -/
def mx3FirstHappyAt (A : Nat) (w : GSTOmegaState) (p : Nat) : Prop :=
  mx3HappyCell (mx3Orbit A w p) ∧ ∀ j, j < p → mx3BadCell (mx3Orbit A w j)

/-- A state outside the bad space has a first Happy cell. -/
theorem mx3FirstHappyAt_exists (A : Nat) (w : GSTOmegaState) (h : ¬ mx3BadSpace A w) :
    ∃ p, mx3FirstHappyAt A w p := by
  obtain ⟨j, hj⟩ := Classical.not_forall.mp h
  obtain ⟨p, hp, hpmin⟩ := mx3_least (fun j => mx3HappyCell (mx3Orbit A w j)) ⟨j, hj⟩
  exact ⟨p, hp, fun i hi => Classical.byContradiction (fun hbad => hpmin i hi hbad)⟩

/-- The first Happy cell is unique. -/
theorem mx3FirstHappyAt_unique (A : Nat) (w : GSTOmegaState) (p q : Nat)
    (hp : mx3FirstHappyAt A w p) (hq : mx3FirstHappyAt A w q) : p = q := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact absurd (hq.2 p h) hp.1
  · exact h
  · exact absurd (hp.2 q h) hq.1

/-- **THE DIFFERENCE LAW, abstract form.**  For any cell predicate, "bad through `N` but not bad forever"
is exactly "the first non-bad cell lies at a step `≥ N`". -/
theorem mx3_approx_differs_general (bad : Nat → Prop) (N : Nat) :
    ((∀ j, j < N → bad j) ∧ ¬ ∀ j, bad j) ↔ ∃ p, N ≤ p ∧ ¬ bad p ∧ ∀ j, j < p → bad j := by
  constructor
  · rintro ⟨hN, hs⟩
    obtain ⟨p, hp, hpmin⟩ := mx3_least (fun j => ¬ bad j) (Classical.not_forall.mp hs)
    refine ⟨p, ?_, hp, fun j hj => Classical.byContradiction (fun hb => hpmin j hj hb)⟩
    refine Classical.byContradiction (fun hlt => ?_)
    exact hp (hN p (by omega))
  · rintro ⟨p, hpN, hp, hpmin⟩
    exact ⟨fun j hj => hpmin j (by omega), fun hs => hp (hs p)⟩

/-- **THE DIFFERENCE LAW.**  The level-`N` approximation and the bad space differ exactly by the states whose
first Happy cell lies at a step `≥ N`. -/
theorem mx3_approx_differs (A : Nat) (N : Nat) (w : GSTOmegaState) :
    (mx3BadApprox A N w ∧ ¬ mx3BadSpace A w) ↔ ∃ p, N ≤ p ∧ mx3FirstHappyAt A w p :=
  mx3_approx_differs_general (fun j => mx3BadCell (mx3Orbit A w j)) N

/-- **THE EXIT LEVEL.**  A state whose first Happy cell is at step `p` is in the approximation through level `p`
and leaves it exactly at level `p+1`. -/
theorem mx3_exit_level (A : Nat) (w : GSTOmegaState) (p : Nat) (hp : mx3FirstHappyAt A w p) :
    mx3BadApprox A p w ∧ ¬ mx3BadApprox A (p+1) w :=
  ⟨fun j hj => hp.2 j hj, fun h => hp.1 (h p (Nat.lt_succ_self p))⟩

/-! ## 4. The repository's Ω orbit inside the fixed point -/

/-- The canonical Ω∞ orbit `gstOmega s k m` is the step orbit of its initial state under `gstOmegaStep (4^(3^s))`
(the universal equation L6890, iterated). -/
theorem mx3_omega_eq_orbit (s k m : Nat) :
    ∀ j, gstOmega s k m j = mx3Orbit (4^(3^s)) (gstOmega s k m 0) j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [gst_omega_universal_equation, mx3Orbit_succ, ih]

/-- **THE REPOSITORY'S INFINITE BAD TRACE IS THE GREATEST FIXED POINT**, read on the canonical initial state. -/
theorem mx3_omega_bad_iff_space (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔ mx3BadSpace (4^(3^s)) (gstOmega s k m 0) := by
  constructor
  · intro h j
    rw [← mx3_omega_eq_orbit]
    exact (mx3_gate_ne_zero_iff_bad_cell _).1 (h j)
  · intro h j
    show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    rw [mx3_omega_eq_orbit]
    exact (mx3_gate_ne_zero_iff_bad_cell _).2 (h j)

/-- **CONTAINMENT, repository form.**  An infinite bad trace is in every finite approximation of its orbit. -/
theorem mx3_omega_trace_subset_approx (s k m : Nat) (h : GSTOmegaInfiniteBadTrace s k m) (N : Nat) :
    mx3BadApprox (4^(3^s)) N (gstOmega s k m 0) :=
  mx3BadSpace_subset_approx _ N _ ((mx3_omega_bad_iff_space s k m).1 h)

/-- **EXIT, repository form.**  A terminating orbit has a first Happy cell: it leaves the approximation at a
finite level. -/
theorem mx3_omega_exit_of_no_trace (s k m : Nat) (h : ¬ GSTOmegaInfiniteBadTrace s k m) :
    ∃ p, mx3FirstHappyAt (4^(3^s)) (gstOmega s k m 0) p :=
  mx3FirstHappyAt_exists _ _ (fun hs => h ((mx3_omega_bad_iff_space s k m).2 hs))


/-- The bad-wave predicate is decidable (needed for the kernel's evaluation of the 27 residue classes). -/
local instance mx3BadPairDecidable (C d : Nat) : Decidable (GSTBadPair C d) := by
  unfold GSTBadPair
  infer_instance

/-! ## 5. The stream space: the repository's seeded language IS the bad space `B_D` of module 0035 §13 -/

theorem mx3_affine_carry_zero (A z T : Nat) : gstAffineMulCarry A z T 0 = z := by
  simp only [gstAffineMulCarry, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]

theorem mx3_digit_zero (X : Nat) : gstDigit X 0 = X % 3 := by
  simp only [gstDigit, Nat.pow_zero, Nat.div_one]

/-- Digits shift by one under `X ↦ X / 3`. -/
theorem mx3_seed_digit_shift (X : Nat) (j : Nat) : gstDigit X (j+1) = gstDigit (X / 3) j := by
  unfold gstDigit
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- **CARRY SHIFT.**  Reading `X` from the incoming carry `D` past its first digit is reading `X / 3` from the
next carry `gstStepCarry D (gstDigit X 0)` (the repository's forward law L6812, iterated). -/
theorem mx3_seed_carry_shift (D X : Nat) :
    ∀ j, gstAffineMulCarry 4 D X (j+1) = gstAffineMulCarry 4 (gstStepCarry D (gstDigit X 0)) (X / 3) j := by
  intro j
  induction j with
  | zero =>
      -- REPAIR (wave-19/RY): `3 ^ (0 + 1)` is not a syntactic `3 ^ 1` under Mathlib's `simp only`; reduce it explicitly.
      simp only [gstAffineMulCarry, gstStepCarry, gstDigit, Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.mod_one,
        Nat.mul_zero, Nat.add_zero, Nat.div_one]
  | succ j ih =>
      rw [gst_affine_mul_carry_forward, ih, gst_affine_mul_carry_forward, mx3_seed_digit_shift]

/-- The finite approximation of the seeded language at level `N`. -/
def mx3SeedApprox (D : Nat) (X : Nat) (N : Nat) : Prop :=
  ∀ j, j < N → GSTBadPair (gstAffineMulCarry 4 D X j) (gstDigit X j)

/-- **THE APPROXIMATION UNFOLDS ONE CELL AT A TIME.** -/
theorem mx3SeedApprox_succ (D X : Nat) (N : Nat) :
    mx3SeedApprox D X (N+1) ↔
      GSTBadPair D (gstDigit X 0) ∧ mx3SeedApprox (gstStepCarry D (gstDigit X 0)) (X / 3) N := by
  constructor
  · intro h
    have hc0 : GSTBadPair (gstAffineMulCarry 4 D X 0) (gstDigit X 0) := h 0 (Nat.zero_lt_succ N)
    rw [mx3_affine_carry_zero] at hc0
    refine ⟨hc0, fun j hj => ?_⟩
    rw [← mx3_seed_carry_shift D X j, ← mx3_seed_digit_shift X j]
    exact h (j+1) (Nat.succ_lt_succ hj)
  · rintro ⟨h0, h⟩ j hj
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · have hj0 : j = 0 := by omega
      rw [hj0, mx3_affine_carry_zero]
      exact h0
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [mx3_seed_carry_shift D X j', mx3_seed_digit_shift X j']
      exact h j' (by omega)

/-- **THE FIXED-POINT EQUATION OF THE STREAM SPACE** (module 0035 L373-387, on the repository's seeded language):
`X` is bad from carry `D` iff its first cell is bad and the rest `X / 3` is bad from the next carry. -/
theorem mx3_seed_unfold (D X : Nat) :
    GSTSeededAffineBadTrace D X ↔
      GSTBadPair D (gstDigit X 0) ∧ GSTSeededAffineBadTrace (gstStepCarry D (gstDigit X 0)) (X / 3) := by
  constructor
  · intro h
    have hc0 : GSTBadPair (gstAffineMulCarry 4 D X 0) (gstDigit X 0) := h 0
    rw [mx3_affine_carry_zero] at hc0
    refine ⟨hc0, fun j => ?_⟩
    rw [← mx3_seed_carry_shift D X j, ← mx3_seed_digit_shift X j]
    exact h (j+1)
  · rintro ⟨h0, h⟩ j
    rcases Nat.lt_or_ge j 1 with h1 | h1
    · have hj0 : j = 0 := by omega
      rw [hj0, mx3_affine_carry_zero]
      exact h0
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [mx3_seed_carry_shift D X j', mx3_seed_digit_shift X j']
      exact h j'

/-- **THE STREAM OPERATOR**: `mx3G B D X` holds when the first cell of `X` read from `D` is bad and the rest
of `X` is in `B` from the next carry -- the operator of module 0035 §13 on carry-indexed families. -/
def mx3G (B : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun D X => GSTBadPair D (gstDigit X 0) ∧ B (gstStepCarry D (gstDigit X 0)) (X / 3)

/-- The seeded language is a fixed point of the stream operator. -/
theorem mx3G_fixed_point :
    mx3G (fun D X => GSTSeededAffineBadTrace D X) = fun D X => GSTSeededAffineBadTrace D X := by
  funext D X
  exact propext (mx3_seed_unfold D X).symm

theorem mx3_seed_carry_step (D X N : Nat) :
    gstAffineMulCarry 4 D X (N+1) = gstStepCarry (gstAffineMulCarry 4 D X N) (gstDigit X N) :=
  gst_affine_mul_carry_forward 4 D X N

theorem mx3_digit_shiftN (X : Nat) : ∀ N j, gstDigit (X / 3^N) j = gstDigit X (N + j)
  | 0, _ => by simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add]
  | N+1, j => by
      have e3 : X / 3^(N+1) = X / 3^N / 3 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rw [e3, ← mx3_seed_digit_shift (X / 3^N) j, mx3_digit_shiftN X N (j+1)]
      congr 1
      omega

/-- **THE GREATEST-FIXED-POINT LAW, STREAM FORM.**  Every fixed point of the stream operator lies inside the
repository's seeded language. -/
theorem mx3G_greatest (B : Nat → Nat → Prop) (hB : mx3G B = B) (D X : Nat) (h : B D X) :
    GSTSeededAffineBadTrace D X := by
  have hall : ∀ N, B (gstAffineMulCarry 4 D X N) (X / 3^N) := by
    intro N
    induction N with
    | zero =>
        rw [mx3_affine_carry_zero, Nat.pow_zero, Nat.div_one]
        exact h
    | succ N ih =>
        have hstep : mx3G B (gstAffineMulCarry 4 D X N) (X / 3^N) := by rw [hB]; exact ih
        obtain ⟨_, htail⟩ := hstep
        have e3 : (X / 3^N) / 3 = X / 3^(N+1) := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        rw [mx3_digit_shiftN X N 0, Nat.add_zero, ← mx3_seed_carry_step, e3] at htail
        exact htail
  intro j
  have hstep : mx3G B (gstAffineMulCarry 4 D X j) (X / 3^j) := by rw [hB]; exact hall j
  obtain ⟨hb, _⟩ := hstep
  rw [mx3_digit_shiftN X j 0, Nat.add_zero] at hb
  exact hb

/-- **THE DEPTH-`N` UNFOLD**: `X` is bad from `D` iff its first `N` cells are bad and the tail `X / 3^N` is bad
from the carry those `N` cells produce. -/
theorem mx3_seed_depth (N : Nat) : ∀ D X, GSTSeededAffineBadTrace D X ↔
    mx3SeedApprox D X N ∧ GSTSeededAffineBadTrace (gstAffineMulCarry 4 D X N) (X / 3^N) := by
  induction N with
  | zero =>
      intro D X
      constructor
      · intro h
        refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
        rw [mx3_affine_carry_zero, Nat.pow_zero, Nat.div_one]
        exact h
      · intro h
        rw [mx3_affine_carry_zero, Nat.pow_zero, Nat.div_one] at h
        exact h.2
  | succ N ih =>
      intro D X
      rw [mx3_seed_unfold D X, ih _ _, mx3SeedApprox_succ]
      have e2 := mx3_seed_carry_shift D X N
      have e3 : X / 3^(N+1) = (X / 3) / 3^N := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      constructor
      · rintro ⟨h0, hN, hB⟩
        rw [e2, e3]
        exact ⟨⟨h0, hN⟩, hB⟩
      · rintro ⟨⟨h0, hN⟩, hB⟩
        rw [e2, e3] at hB
        exact ⟨h0, hN, hB⟩

/-- The no-finite-search principle on the stream space. -/
theorem mx3_seed_space_iff_all_approx (D X : Nat) :
    GSTSeededAffineBadTrace D X ↔ ∀ N, mx3SeedApprox D X N :=
  ⟨fun h _ j _ => h j, fun h j => h (j+1) j (Nat.lt_succ_self j)⟩

theorem mx3_seed_approx_decreasing (D X : Nat) (N : Nat) (h : mx3SeedApprox D X (N+1)) :
    mx3SeedApprox D X N := fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- `p` is the first Happy cell of the stream `X` read from the carry `D`. -/
def mx3SeedFirstHappyAt (D X p : Nat) : Prop :=
  ¬ GSTBadPair (gstAffineMulCarry 4 D X p) (gstDigit X p) ∧
    ∀ j, j < p → GSTBadPair (gstAffineMulCarry 4 D X j) (gstDigit X j)

theorem mx3_seed_approx_differs (D X : Nat) (N : Nat) :
    (mx3SeedApprox D X N ∧ ¬ GSTSeededAffineBadTrace D X) ↔ ∃ p, N ≤ p ∧ mx3SeedFirstHappyAt D X p :=
  mx3_approx_differs_general (fun j => GSTBadPair (gstAffineMulCarry 4 D X j) (gstDigit X j)) N

/-- **THE EXIT LEVEL OF A STREAM.**  A stream whose first Happy cell is at row `p` is in the approximation through
level `p` and leaves it exactly at level `p+1`. -/
theorem mx3_seed_exit_level (D X p : Nat) (hp : mx3SeedFirstHappyAt D X p) :
    mx3SeedApprox D X p ∧ ¬ mx3SeedApprox D X (p+1) :=
  ⟨fun j hj => hp.2 j hj, fun h => hp.1 (h p (Nat.lt_succ_self p))⟩

/-! ## 6. The greatest-fixed-point equations of module 0035 §13, proved on the repository's seeded language -/

/-- **ONE STEP OF THE TABLE.**  A stream `d + 3·X'` whose first cell `(D, d)` is bad is bad from `D` iff `X'` is
bad from the next carry. -/
theorem mx3_seed_step (D d X' : Nat) (hd : d < 3) (hbad : GSTBadPair D d) :
    GSTSeededAffineBadTrace D (d + 3 * X') ↔ GSTSeededAffineBadTrace (gstStepCarry D d) X' := by
  rw [mx3_seed_unfold]
  have e1 : gstDigit (d + 3 * X') 0 = d := by
    rw [mx3_digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have e2 : (d + 3 * X') / 3 = X' := by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [e1, e2]
  exact ⟨fun h => h.2, fun h => ⟨hbad, h⟩⟩

/-- Digit two at carry zero or carry three is a Happy Gate: such a stream is never bad. -/
theorem mx3_gate_at (D : Nat) (X' : Nat) (hD : D = 0 ∨ D = 3) : ¬ GSTSeededAffineBadTrace D (2 + 3 * X') := by
  intro h
  have h0 := (mx3_seed_unfold D (2 + 3 * X')).1 h
  rw [show gstDigit (2 + 3 * X') 0 = 2 by
    rw [mx3_digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 2 < 3)]] at h0
  exact h0.1 ⟨rfl, hD⟩

/-- **`B₀ = 3 B₀ ∪ (1 + 3 B₁)`** (module 0035 L377): a stream read from the NULL carry opens with digit `0`
(staying NULL) or digit `1` (entering carry one); digit two at carry zero IS the NULL Happy Gate. -/
theorem mx3_p35_B0 (X' : Nat) :
    (GSTSeededAffineBadTrace 0 (0 + 3 * X') ↔ GSTSeededAffineBadTrace 0 X') ∧
      (GSTSeededAffineBadTrace 0 (1 + 3 * X') ↔ GSTSeededAffineBadTrace 1 X') ∧
      ¬ GSTSeededAffineBadTrace 0 (2 + 3 * X') :=
  ⟨mx3_seed_step 0 0 X' (by decide) (by decide), mx3_seed_step 0 1 X' (by decide) (by decide), mx3_gate_at 0 X' (Or.inl rfl)⟩

/-- **`B₁ = 3 B₀ ∪ (1 + 3 B₁) ∪ (2 + 3 B₃)`** (module 0035 L379): all three digits are allowed at carry one; the
digit-two cell `(1,2)` is ALT- and enters the GST+ channel. -/
theorem mx3_p35_B1 (X' : Nat) :
    (GSTSeededAffineBadTrace 1 (0 + 3 * X') ↔ GSTSeededAffineBadTrace 0 X') ∧
      (GSTSeededAffineBadTrace 1 (1 + 3 * X') ↔ GSTSeededAffineBadTrace 1 X') ∧
      (GSTSeededAffineBadTrace 1 (2 + 3 * X') ↔ GSTSeededAffineBadTrace 3 X') :=
  ⟨mx3_seed_step 1 0 X' (by decide) (by decide), mx3_seed_step 1 1 X' (by decide) (by decide), mx3_seed_step 1 2 X' (by decide) (by decide)⟩

/-- **`B₂ = 3 B₀ ∪ (1 + 3 B₂) ∪ (2 + 3 B₃)`** (module 0035 L381). -/
theorem mx3_p35_B2 (X' : Nat) :
    (GSTSeededAffineBadTrace 2 (0 + 3 * X') ↔ GSTSeededAffineBadTrace 0 X') ∧
      (GSTSeededAffineBadTrace 2 (1 + 3 * X') ↔ GSTSeededAffineBadTrace 2 X') ∧
      (GSTSeededAffineBadTrace 2 (2 + 3 * X') ↔ GSTSeededAffineBadTrace 3 X') :=
  ⟨mx3_seed_step 2 0 X' (by decide) (by decide), mx3_seed_step 2 1 X' (by decide) (by decide), mx3_seed_step 2 2 X' (by decide) (by decide)⟩

/-- **`B₃ = 3 B₁ ∪ (1 + 3 B₂)`** (module 0035 L383): digit two at carry three IS the GST+ Happy Gate (SURVIVE). -/
theorem mx3_p35_B3 (X' : Nat) :
    (GSTSeededAffineBadTrace 3 (0 + 3 * X') ↔ GSTSeededAffineBadTrace 1 X') ∧
      (GSTSeededAffineBadTrace 3 (1 + 3 * X') ↔ GSTSeededAffineBadTrace 2 X') ∧
      ¬ GSTSeededAffineBadTrace 3 (2 + 3 * X') :=
  ⟨mx3_seed_step 3 0 X' (by decide) (by decide), mx3_seed_step 3 1 X' (by decide) (by decide), mx3_gate_at 3 X' (Or.inr rfl)⟩

/-- The adjacency of the four carry spaces (the matrix M of module 0035 L397-402, kernel-checked numerals):
`B₀ → {0,1}`, `B₁ → {0,1,3}`, `B₂ → {0,2,3}`, `B₃ → {1,2}`; the two gate cells `(0,2)` and `(3,2)` are the
only digit-two cells outside the table. -/
theorem mx3_matrix_M : ((gstStepCarry 0 0 = 0 ∧ gstStepCarry 0 1 = 1) ∧
    (gstStepCarry 1 0 = 0 ∧ gstStepCarry 1 1 = 1 ∧ gstStepCarry 1 2 = 3) ∧
    (gstStepCarry 2 0 = 0 ∧ gstStepCarry 2 1 = 2 ∧ gstStepCarry 2 2 = 3) ∧
    (gstStepCarry 3 0 = 1 ∧ gstStepCarry 3 1 = 2)) ∧ gstStepCarry 0 2 = 2 ∧ gstStepCarry 3 2 = 3 := by
  decide


/-- **PF'S CELL TABLE, repository form.**  A digit-two cell is bad exactly when its carry is nonzero (PF's
carry-three entry L165: such a cell moves to carry three), and it is the Happy Gate exactly at carry zero
(PF's carry-two entry L190) or carry three. -/
theorem mx3_digit_two_cell (C : Nat) (hC : C < 4) : GSTBadPair C 2 ↔ C = 1 ∨ C = 2 := by
  unfold GSTBadPair
  omega

/-- PF's carry-three entry: a bad digit-two cell (carry one or two) enters the GST+ channel `3`. -/
theorem mx3_bad_digit_two_enters_plus (R : Nat) (p : Nat) (hC : carry4 R p = 1 ∨ carry4 R p = 2)
    (hd : digit3 R p = 2) : carry4 R (p+1) = 3 :=
  (op114_pf_carry_three_entry R p).2 ⟨hd, by rcases hC with h | h <;> rw [h] <;> decide⟩

/-- PF's quiet move table: a quiet cell (digit `0` or `1`, by the table) is bad, whatever its carry. -/
theorem mx3_quiet_cell_bad (R : Nat) (p : Nat) (hq : digit3 R p ≠ 2) : GSTBadPair (carry4 R p) (digit3 R p) := by
  have hd : digit3 R p = 0 ∨ digit3 R p = 1 := by
    rcases op114_pf_quiet_move_table R p hq with ⟨_, h0, _⟩ | ⟨_, h⟩ | ⟨_, h1, _⟩
    · exact Or.inl h0
    · rcases h with ⟨_, h0⟩ | ⟨h0, _⟩
      · exact Or.inl h0
      · exact Or.inr h0
    · exact Or.inr h1
  intro h
  rw [h.1] at hd
  rcases hd with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

/-! ## 7. The residual decomposition modulo 27 -/

theorem mx3_three_pow_dvd_27 : ∀ j, j ≤ 3 → 3^j ∣ 27 := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with h | h | h | h
  · rw [h]; exact ⟨27, by decide⟩
  · rw [h]; exact ⟨9, by decide⟩
  · rw [h]; exact ⟨3, by decide⟩
  · rw [h]; exact ⟨1, by decide⟩

/-- The cells of the first three rows of `X` are the cells of its residue mod 27. -/
theorem mx3_seed_residue_cells (X : Nat) {j : Nat} (hj : j < 3) :
    gstAffineMulCarry 4 0 X j = gstAffineMulCarry 4 0 (X % 27) j ∧ gstDigit X j = gstDigit (X % 27) j := by
  have hd3 : 3^j ∣ 27 := mx3_three_pow_dvd_27 j (by omega)
  have hd4 : 3^(j+1) ∣ 27 := mx3_three_pow_dvd_27 (j+1) (by omega)
  constructor
  · unfold gstAffineMulCarry
    rw [Nat.mod_mod_of_dvd X hd3]
  · unfold gstDigit
    rw [digit_identity (X % 27) j, Nat.mod_mod_of_dvd X hd4, ← digit_identity X j]

/-- The carry handed to row 3 by the residue class of `X`. -/
theorem mx3_carry_three (X : Nat) : gstAffineMulCarry 4 0 X 3 = 4 * (X % 27) / 27 := by
  have h27 : (3:Nat)^3 = 27 := by decide
  unfold gstAffineMulCarry
  rw [h27]
  simp only [Nat.zero_add]

/-- A residue class is good when its three cells (rows 0, 1, 2, read from the NULL carry) are all bad. -/
def mx3Good3 (r : Nat) : Prop := mx3SeedApprox 0 r 3

/-- Bounded quantifier decidability (core-only: `Nat.decidableBallLT` is Mathlib's). -/
def mx3BallBelow (P : Nat → Prop) [DecidablePred P] : (n : Nat) → Decidable (∀ j, j < n → P j)
  | 0 => isTrue fun j hj => absurd hj (Nat.not_lt_zero j)
  | n+1 =>
    match mx3BallBelow P n with
    | isFalse h => isFalse fun hall => h fun j hj => hall j (Nat.lt_succ_of_lt hj)
    | isTrue h =>
      if hP : P n then isTrue fun j hj => by
        rcases (show j < n ∨ j = n by omega) with hl | he
        · exact h j hl
        · exact he ▸ hP
      else isFalse fun hall => hP (hall n (Nat.lt_succ_self n))

/-- **THE 27 RESIDUE CLASSES** (kernel-checked): exactly twelve classes survive three rows from the NULL carry
-- `0, 1, 3, 4` hand over carry `0`; `7, 9, 10, 12, 13` carry `1`; `16` carry `2`; `21, 22` carry `3` -- and the
other fifteen contain a Happy Gate. -/
local instance mx3Good3Decidable (r : Nat) : Decidable (mx3Good3 r) := mx3BallBelow _ 3

local instance mx3SeedApproxDecidable (D X N : Nat) : Decidable (mx3SeedApprox D X N) := mx3BallBelow _ N

theorem mx3_good3_table : ∀ r, r < 27 → (mx3Good3 r ↔ r ∈ [0, 1, 3, 4, 7, 9, 10, 12, 13, 16, 21, 22]) := by
  decide

theorem mx3_good3_carry : ∀ r, r < 27 → gstAffineMulCarry 4 0 r 3 = 4 * r / 27 := by
  intro r hr
  rw [mx3_carry_three, Nat.mod_eq_of_lt hr]

/-- **THE RESIDUAL DECOMPOSITION (mod 27).**  A stream is in the bad space `B₀` iff its residue class mod 27 is one
of the twelve good classes AND the rest of the stream `X / 27` is bad from the carry that class hands over. -/
theorem mx3_residual_decomposition (X : Nat) :
    GSTSeededAffineBadTrace 0 X ↔
      mx3Good3 (X % 27) ∧ GSTSeededAffineBadTrace (4 * (X % 27) / 27) (X / 27) := by
  have hdepth := mx3_seed_depth 3 0 X
  have hcells : mx3SeedApprox 0 X 3 ↔ mx3Good3 (X % 27) := by
    constructor <;> intro h j hj
    · obtain ⟨hc, hd⟩ := mx3_seed_residue_cells X hj
      rw [← hc, ← hd]
      exact h j hj
    · obtain ⟨hc, hd⟩ := mx3_seed_residue_cells X hj
      rw [hc, hd]
      exact h j hj
  have h27 : (3:Nat)^3 = 27 := by decide
  rw [hdepth, hcells, mx3_carry_three, h27]

/-- Seed zero is the unseeded carry of the monolith. -/
theorem mx3_seed_zero_carry (X j : Nat) : gstAffineMulCarry 4 0 X j = gstCarry X j := by
  simp only [gstAffineMulCarry, gstCarry, Nat.zero_add]

theorem mx3_carry_zero (R : Nat) : gstCarry R 0 = 0 := by
  simp only [gstCarry, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

/-- Seed zero is the unseeded language: `GSTSeededAffineBadTrace 0` is `GSTCompleteBadTrace` (L8484). -/
theorem mx3_seed_zero_iff_complete (X : Nat) : GSTSeededAffineBadTrace 0 X ↔ GSTCompleteBadTrace X :=
  ⟨fun h j => by rw [← mx3_seed_zero_carry]; exact h j, fun h j => by rw [mx3_seed_zero_carry]; exact h j⟩

/-- **S3's NULL-gate classes exit.**  `R ≡ 18, 19, 20 (mod 27)`: row 2 is a digit two with carry zero (S3), a NULL
Happy Gate -- `R` is not in the bad space and leaves the approximation at level 3. -/
theorem mx3_s3_null2_exit (R : Nat) (hR : R % 27 = 18 ∨ R % 27 = 19 ∨ R % 27 = 20) :
    ¬ mx3SeedApprox 0 R 3 := by
  obtain ⟨hd, hc, -⟩ := op114_s3_residue_null2_cells R hR
  intro h
  have h2 := h 2 (by decide)
  rw [mx3_seed_zero_carry, hc, hd] at h2
  exact h2 ⟨rfl, Or.inl rfl⟩

/-- **S3's class 23** (`212₃`): a NULL gate at row 0 -- the class leaves the approximation at level 1. -/
theorem mx3_s3_23_exit (R : Nat) (hR : R % 27 = 23) : ¬ mx3SeedApprox 0 R 1 := by
  obtain ⟨hd, hc, -, -, -⟩ := op114_s3_residue23_cells R hR
  intro h
  have h0 := h 0 (by decide)
  rw [mx3_seed_zero_carry, hc, hd] at h0
  exact h0 ⟨rfl, Or.inl rfl⟩

/-- **S3's class 24** (`220₃`): a NULL gate at row 1 -- the class leaves the approximation at level 2. -/
theorem mx3_s3_24_exit (R : Nat) (hR : R % 27 = 24) : ¬ mx3SeedApprox 0 R 2 := by
  obtain ⟨hd, hc, -⟩ := op114_s3_residue24_cells R hR
  intro h
  have h1 := h 1 (by decide)
  rw [mx3_seed_zero_carry, hc, hd] at h1
  exact h1 ⟨rfl, Or.inl rfl⟩

/-- **S3's digit-2-with-carry classes survive three rows** and enter the GST+ channel.  `R ≡ 21, 22 (mod 27)`:
row 2 is the cell `(1,2)` -- a digit two with carry one, S3's ALT- vertex, which PF's carry-three entry sends into
the GST+ channel -- and rows 0 and 1 are quiet cells (`210₃`, `211₃`: bad whatever their carry). -/
theorem mx3_s3_carry1_survive (R : Nat) (hR : R % 27 = 21 ∨ R % 27 = 22) :
    mx3SeedApprox 0 R 3 ∧ gstCarry R 3 = 3 := by
  obtain ⟨hd, hc, _⟩ := op114_s3_residue_carry1_cells R hR
  have e0 := mx3_seed_residue_cells R (by decide : 0 < 3)
  have e1 := mx3_seed_residue_cells R (by decide : 1 < 3)
  refine ⟨fun j hj => ?_, mx3_bad_digit_two_enters_plus R 2 (Or.inl hc) hd⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h | h | h
  · rw [h, e0.1, e0.2]
    rcases hR with h' | h' <;> rw [h'] <;> decide
  · rw [h, e1.1, e1.2]
    rcases hR with h' | h' <;> rw [h'] <;> decide
  · rw [h, mx3_seed_zero_carry, hc, hd]
    decide

/-- **S3's residue navigation law, read in the bad space.**  For `s ≥ 2`: the exponent classes `b ≡ 3, 25 (mod 27)`
put `Nav s b` into the digit-2-with-carry classes (it survives three rows and enters GST+); the classes
`b ≡ 8, 13, 18 (mod 27)` put it into a NULL gate at row 2 (it leaves the approximation at level 3). -/
theorem mx3_nav_classes (s b : Nat) (hs : 2 ≤ s) :
    ((b % 27 = 3 ∨ b % 27 = 25) → mx3SeedApprox 0 (gstNavigationConstant s b) 3) ∧
      ((b % 27 = 8 ∨ b % 27 = 13 ∨ b % 27 = 18) → ¬ mx3SeedApprox 0 (gstNavigationConstant s b) 3) := by
  have h := op114_s3_residue_navigation_law s hs
  constructor
  · rintro (hb | hb)
    · exact (mx3_s3_carry1_survive _ (Or.inl (h.2.1 b hb).1)).1
    · exact (mx3_s3_carry1_survive _ (Or.inr (h.2.2.1 b hb).1)).1
  · rintro (hb | hb | hb)
    · exact mx3_s3_null2_exit _ (Or.inr (Or.inr (h.2.2.2.1 b hb).1))
    · exact mx3_s3_null2_exit _ (Or.inr (Or.inl (h.2.2.2.2.1 b hb).1))
    · exact mx3_s3_null2_exit _ (Or.inl (h.2.2.2.2.2.1 b hb).1)

/-- **The repository's Ω orbit decomposes the same way** (its parent stream is the seeded affine product of L7276). -/
theorem mx3_omega_trace_decomposition (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔
      mx3SeedApprox ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) 3 ∧
        GSTSeededAffineBadTrace
          (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) 3)
          ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^3) :=
  (gst_omega_infiniteBadTrace_iff_seededAffine s k m).trans (mx3_seed_depth 3 _ _)

/-! ## 8. Tested exponents: which powers of four the bad space contains, and where the others leave it -/

/-- **PA (FORCING LAW 1), STREAM FORM.**  A Cantorian power lies in the bad space `B₀`: quietness is the
complete bad language (L8495). -/
theorem mx3_cantorian_stream_in_space (K : Nat) (hC : CantorianPower K) : GSTSeededAffineBadTrace 0 (4^K) :=
  (mx3_seed_zero_iff_complete _).2 (op114_pa_complete_bad_of_quiet _ (op114_pa_cantorian_power_quiet K hC))

/-- The two quiet powers `4^1 = 11₃` and `4^4 = 100111₃` (PA) never leave any approximation. -/
theorem mx3_cantorian_one_four_in_space : GSTSeededAffineBadTrace 0 (4^1) ∧ GSTSeededAffineBadTrace 0 (4^4) :=
  ⟨mx3_cantorian_stream_in_space 1 op114_pa_cantorian_one_and_four.1,
    mx3_cantorian_stream_in_space 4 op114_pa_cantorian_one_and_four.2⟩

/-- The all-zero stream is bad from the NULL carry: every cell is `(0,0)`. -/
theorem mx3_zero_stream : GSTSeededAffineBadTrace 0 0 := by
  intro j h
  have hd : gstDigit 0 j = 0 := by simp only [gstDigit, Nat.zero_div, Nat.zero_mod]
  rw [hd] at h
  exact absurd h.1 (by decide)

/-- `4^2 = 16 = 121₃`: a digit two at row 1 with carry one (ALT-, not a gate) and then the zero stream -- `16`
is in the bad space although it is not Cantorian. -/
theorem mx3_sixteen_in_space : GSTSeededAffineBadTrace 0 (4^2) := by
  have h := (mx3_seed_depth 4 0 16).2
  have e : gstAffineMulCarry 4 0 16 4 = 0 ∧ 16 / 3^4 = 0 := by decide
  rw [e.1, e.2] at h
  exact h ⟨by decide, mx3_zero_stream⟩

/-- `4^3 = 64 = 2101₃`: a digit two at row 3 with carry one (ALT-, not a gate) and then the zero stream. -/
theorem mx3_sixty_four_in_space : GSTSeededAffineBadTrace 0 (4^3) := by
  have h := (mx3_seed_depth 6 0 64).2
  have e : gstAffineMulCarry 4 0 64 6 = 0 ∧ 64 / 3^6 = 0 := by decide
  rw [e.1, e.2] at h
  exact h ⟨by decide, mx3_zero_stream⟩

/-- **THE EXIT LEVEL OF A POWER.**  If `p` is the first Happy cell of `4^K` read from the NULL carry, `4^K` is in
the approximation through level `p` and leaves it exactly at level `p+1`. -/
theorem mx3_power_exit (K p : Nat) (hp : mx3SeedFirstHappyAt 0 (4^K) p) :
    mx3SeedApprox 0 (4^K) p ∧ ¬ mx3SeedApprox 0 (4^K) (p+1) :=
  mx3_seed_exit_level 0 (4^K) p hp

/-- **THE EXIT LEVEL OF `4^5`** (kernel-checked): `4^5 = 1024 = 1101221₃`; row 1 is the ALT- cell `(1,2)`, row 2
is the GST+ cell `(3,2)` -- a Happy Gate.  So `4^5` is in the approximation through level 2 and leaves it at
level 3. -/
theorem mx3_four_pow_five_exit : mx3SeedApprox 0 (4^5) 2 ∧ ¬ mx3SeedApprox 0 (4^5) 3 := by decide

/-- A power that is not in the bad space leaves at some finite level (the contrapositive of containment). -/
theorem mx3_power_leaves_of_not_in_space (K : Nat) (h : ¬ GSTSeededAffineBadTrace 0 (4^K)) :
    ∃ p, mx3SeedApprox 0 (4^K) p ∧ ¬ mx3SeedApprox 0 (4^K) (p+1) := by
  obtain ⟨p, _, hp, hpmin⟩ := (mx3_seed_approx_differs 0 (4^K) 0).1 ⟨fun j hj => absurd hj (Nat.not_lt_zero j), h⟩
  exact ⟨p, fun j hj => hpmin j (by omega), fun hall => hp (hall p (Nat.lt_succ_self p))⟩

/-! ## 9. The boss-level consequence: Cantorian orbits, termination, and the exact residual -/

/-- **PA (FORCING LAW 2) INSIDE THE FIXED POINT.**  A Cantorian residual exponent puts its Ω orbit inside the
greatest fixed point of the graph operator -- and therefore inside every finite approximation. -/
theorem mx3_cantorian_orbit_in_space (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    mx3BadSpace (4^(3^s)) (gstOmega s k m 0) :=
  (mx3_omega_bad_iff_space s k m).1 (op114_pa_cantorian_omega_bad s k m hs hC)

/-- **PY (TERMINATION, BOUNDARY FORM) INSIDE THE FIXED POINT.**  Under residual Ω termination every residual orbit
with a witnessed child has a first Happy cell: it is one of the states of the difference law (§3). -/
theorem mx3_termination_exit (h : GSTResidualOmegaTermination) (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hb : GSTResidualBoundary s k (m % 3))
    (hw : GSTNavigationWitness (gstNavigationConstant (s+k) m)) :
    ∃ p, mx3FirstHappyAt (4^(3^s)) (gstOmega s k m 0) p :=
  mx3_omega_exit_of_no_trace s k m (op114_py_termination_iff_boundary.1 h s k m hs hk hm hm3 hb hw)

/-- **THE BOSS-LEVEL CONSEQUENCE.**  Under residual Ω termination no residual Cantorian exponent has a witnessed
child: a Cantorian power's orbit can lie in the bad space only where termination fails, the origin is closed,
or the child Navigation state has no witness. -/
theorem mx3_no_cantorian_orbit_of_termination (h : GSTResidualOmegaTermination) (s k m : Nat) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hb : GSTResidualBoundary s k (m % 3))
    (hw : GSTNavigationWitness (gstNavigationConstant (s+k) m)) :
    ¬ CantorianPower (3^s * (1 + 3^k * m)) := fun hC =>
  (op114_py_termination_iff_boundary.1 h s k m hs hk hm hm3 hb hw) (op114_pa_cantorian_omega_bad s k m hs hC)

/-- **THE RESIDUAL, exact form.**  If a residual Cantorian exponent exists, then residual Ω termination fails, OR
its origin is not on the residual boundary, OR its child Navigation state has no witness.  This is what would
have to hold for the bad space to contain the orbit of a Cantorian residual exponent. -/
theorem mx3_cantorian_residual (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    ¬ GSTResidualOmegaTermination ∨ ¬ GSTResidualBoundary s k (m % 3) ∨
      ¬ GSTNavigationWitness (gstNavigationConstant (s+k) m) := by
  by_cases hb : GSTResidualBoundary s k (m % 3)
  · by_cases hw : GSTNavigationWitness (gstNavigationConstant (s+k) m)
    · exact Or.inl (fun h => mx3_no_cantorian_orbit_of_termination h s k m hs hk hm hm3 hb hw hC)
    · exact Or.inr (Or.inr hw)
  · exact Or.inr (Or.inl hb)

/-- **THE RESIDUAL, bad-language form.**  The third alternative reads: the child Navigation state is a complete
bad trace (no Happy Gate anywhere) -- the descent situation of PZ. -/
theorem mx3_cantorian_residual_trace (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    ¬ GSTResidualOmegaTermination ∨ ¬ GSTResidualBoundary s k (m % 3) ∨
      GSTCompleteBadTrace (gstNavigationConstant (s+k) m) := by
  rcases mx3_cantorian_residual s k m hs hk hm hm3 hC with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (fun j => Classical.byContradiction (fun hbad => ?_)))
    exact h ((gstNavigationWitness_iff_not_badTrace _).2 (fun hall => hbad (hall j)))

/-- **THE RESIDUAL AT LEVEL ONE.**  At `k = 1` every origin is on the residual boundary (the repository's
`gst_origin_not_closed_boundary`, L5980), so the middle alternative vanishes: a Cantorian exponent
`3^s (1 + 3m)` with `s ≥ 1` whose child `Nav (s+1, m)` has a witness forces the failure of termination. -/
theorem mx3_cantorian_level_one_residual (s m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0)
    (hC : CantorianPower (3^s * (1 + 3 * m))) :
    ¬ GSTResidualOmegaTermination ∨ ¬ GSTNavigationWitness (gstNavigationConstant (s+1) m) := by
  have hr : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hnc : ¬ GSTOriginClosed s 1 (m % 3) := by
    intro hc
    simp only [GSTOriginClosed, GSTLargePrefixClosed] at hc
    omega
  have hb := gst_origin_not_closed_boundary s 1 (m % 3) hs (by omega) hr hnc
  have hC' : CantorianPower (3^s * (1 + 3^1 * m)) := by simpa only [Nat.pow_one] using hC
  rcases mx3_cantorian_residual s 1 m hs (by omega) hm hm3 hC' with h | h | h
  · exact Or.inl h
  · exact absurd hb h
  · exact Or.inr h

/-- **PZ DESCENT LAW INSIDE THE FIXED POINT.**  The repository's Ω orbit is in the bad space iff every
handwritten U-jump along it is nonnegative (PZ's exact Lyapunov reading). -/
theorem mx3_omega_space_iff_jumps (s k m : Nat) :
    mx3BadSpace (4^(3^s)) (gstOmega s k m 0) ↔
      ∀ j, 0 ≤ gstHandwrittenUJumpS
        (gstAffineMulCarryS 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j)
        (gstDigitS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j) :=
  (mx3_omega_bad_iff_space s k m).symm.trans (op114_pz_omega_bad_iff_jumps_nonnegative s k m)

#print axioms mx3_gate_ne_zero_iff_bad_cell
#print axioms mx3Orbit_succ
#print axioms mx3Orbit_shift
#print axioms mx3BadApprox_succ
#print axioms mx3BadSpace_unfold
#print axioms mx3BadSpace_fixed_point
#print axioms mx3_greatest_fixed_point
#print axioms mx3BadSpace_iff_all_approx
#print axioms mx3BadApprox_eq_F
#print axioms mx3FPow_iff
#print axioms mx3BadApprox_decreasing
#print axioms mx3BadSpace_subset_approx
#print axioms mx3_least
#print axioms mx3FirstHappyAt_exists
#print axioms mx3FirstHappyAt_unique
#print axioms mx3_approx_differs_general
#print axioms mx3_approx_differs
#print axioms mx3_exit_level
#print axioms mx3_omega_eq_orbit
#print axioms mx3_omega_bad_iff_space
#print axioms mx3_omega_trace_subset_approx
#print axioms mx3_omega_exit_of_no_trace
#print axioms mx3_affine_carry_zero
#print axioms mx3_digit_zero
#print axioms mx3_seed_digit_shift
#print axioms mx3_seed_carry_shift
#print axioms mx3SeedApprox_succ
#print axioms mx3_seed_unfold
#print axioms mx3G_fixed_point
#print axioms mx3_seed_carry_step
#print axioms mx3_digit_shiftN
#print axioms mx3G_greatest
#print axioms mx3_seed_depth
#print axioms mx3_seed_space_iff_all_approx
#print axioms mx3_seed_approx_decreasing
#print axioms mx3_seed_approx_differs
#print axioms mx3_seed_exit_level
#print axioms mx3_seed_step
#print axioms mx3_gate_at
#print axioms mx3_p35_B0
#print axioms mx3_p35_B1
#print axioms mx3_p35_B2
#print axioms mx3_p35_B3
#print axioms mx3_matrix_M
#print axioms mx3_digit_two_cell
#print axioms mx3_bad_digit_two_enters_plus
#print axioms mx3_quiet_cell_bad
#print axioms mx3_three_pow_dvd_27
#print axioms mx3_seed_residue_cells
#print axioms mx3_carry_three
#print axioms mx3_good3_table
#print axioms mx3_good3_carry
#print axioms mx3_residual_decomposition
#print axioms mx3_seed_zero_carry
#print axioms mx3_carry_zero
#print axioms mx3_seed_zero_iff_complete
#print axioms mx3_s3_null2_exit
#print axioms mx3_s3_23_exit
#print axioms mx3_s3_24_exit
#print axioms mx3_s3_carry1_survive
#print axioms mx3_nav_classes
#print axioms mx3_omega_trace_decomposition
#print axioms mx3_cantorian_stream_in_space
#print axioms mx3_cantorian_one_four_in_space
#print axioms mx3_zero_stream
#print axioms mx3_sixteen_in_space
#print axioms mx3_sixty_four_in_space
#print axioms mx3_power_exit
#print axioms mx3_four_pow_five_exit
#print axioms mx3_power_leaves_of_not_in_space
#print axioms mx3_cantorian_orbit_in_space
#print axioms mx3_termination_exit
#print axioms mx3_no_cantorian_orbit_of_termination
#print axioms mx3_cantorian_residual
#print axioms mx3_cantorian_residual_trace
#print axioms mx3_cantorian_level_one_residual
#print axioms mx3_omega_space_iff_jumps
