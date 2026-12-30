-- syntactic-containment checker (scratch tool; NOT part of the deliverable): succeeds only if the
-- elaborated term `t` occurs STRUCTURALLY (Expr structural equality, no defeq) in the goal or in
-- the type of hypothesis `h`.
import Lean
import HarnessRD
open Lean Elab Tactic Meta in
partial def subTerm? (e pat : Expr) : Bool :=
  e == pat || match e with
    | .app f a => subTerm? f pat || subTerm? a pat
    | .lam _ d b _ | .forallE _ d b _ => subTerm? d pat || subTerm? b pat
    | .letE _ t v b _ => subTerm? t pat || subTerm? v pat || subTerm? b pat
    | .mdata _ b | .proj _ _ b => subTerm? b pat
    | _ => false
open Lean Elab Tactic Meta in
elab (name := synGoal) "synGoal" t:term : tactic => withMainContext do
  let pat ← instantiateMVars (← withRef t <| elabTerm t none)
  let ty ← instantiateMVars (← getMainTarget)
  let found := subTerm? ty pat
  unless found do throwError "pattern not a structural subterm of the goal:{indentExpr pat}{indentExpr ty}"
open Lean Elab Tactic Meta in
elab (name := synHyp) "synHyp" h:ident "~" t:term : tactic => withMainContext do
  let pat ← instantiateMVars (← withRef t <| elabTerm t none)
  let fvarId ← getFVarId h
  let ty ← instantiateMVars (← inferType (.fvar fvarId))
  let found := subTerm? ty pat
  unless found do throwError "pattern not a structural subterm of {h}:{indentExpr pat}{indentExpr ty}"
open Lean Elab Tactic Meta in
elab (name := synRefl) "synRefl" : tactic => withMainContext do
  -- the goal must be `Eq/Iff a a` with STRUCTURALLY equal sides (no defeq)
  let ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let args := ty.getAppArgs
  let lhs := if ty.getAppFn.isConstOf ``Eq then args[1]? |>.getD (.bvar 0) else args[0]? |>.getD (.bvar 0)
  let rhs := if ty.getAppFn.isConstOf ``Eq then args[2]? |>.getD (.bvar 1) else args[1]? |>.getD (.bvar 1)
  if !(ty.getAppFn.isConstOf ``Eq || ty.getAppFn.isConstOf ``Iff) || lhs != rhs then
    throwError "goal is not a syntactic reflexivity:{indentExpr ty}"

section SynCheck
-- Operation 114, seat PD (Division D — integer-point exclusion, GST-only law builder):
-- THE NAVIGATION-STATE DECIMATION LAW, ITS CLASS RESTRICTION, AND THE TOWER-CANDIDATE WALL.
--
-- Repository mathematics only: ErdosTernary2.lean (the monolith), GSTGraphV2OmegaWaveLaw.lean,
-- GSTHypothesisKill.lean, GSTTowerFire.lean, GSTGhostRayExclusion.lean, GSTClimbInfiniteFamily.lean,
-- GSTWorldtraceMahlerRelativePrecision.lean, GSTInfiniteFourPowerNavigation.lean, and the kernel-checked
-- seat module S4OdometerCutLaw (the exponent-trit odometer = the Navigation cut law).  Ingredient line
-- numbers are listed in operation-114/reports/PD.md and in the doc comments.
--
-- Object.  `gstNavigationConstant s b = 4^(3^s * b) / 3^(s+1)` (L5102) is the Navigation state of the
-- origin `b` at level `s`; its row `j` is `gstDigitS (gstNavigationConstant s b) j` (L8993) = digit
-- `s+1+j` of the power `4^(3^s * b)` (S4 L20).  `op114_pd_free s b` says: the Navigation state of `b` at
-- level `s` is free of digit 2 in rows 0..s.  This file proves, with the repository's own laws:
--   * THE LIFT LAW (§1): rows `< s` of the state of `a + 3^s * τ` are those of `a` (the prefix law,
--     gst_canonical_prefix_recurrenceS L8919 re-derived for every level through the LTE block
--     GSTTowerFire.four_pow_three_pow_eq L55); row `s` is the odometer `(d_s + τ) % 3`
--     (op114_s4_navigation_cut_law_via_odometerS, from L12432 + L371 + L435).
--   * THE DECIMATION LAW (§2): `free s (a + 3^s * τ)` ↔ the base is free in rows `< s` AND
--     `(d_s + τ) % 3 ≠ 2`; so the survivors of level `s` are exactly the two-trit lifts of the survivors of
--     rows `< s`, the forbidden trit being `(2 + 2 * d_s) % 3` — a function of ONE trit of memory `d_s`.
--   * THE CLASS RESTRICTION (§3): survival depends only on `b % 3^(s+1)`; the classes are listed for
--     levels 0..3 by kernel evaluation, and there are exactly `2^(s+1)` of them at every level (§5:
--     the survivor tree is a full binary tree — each surviving class has exactly two surviving lifts).
--   * STABILISATION (§4): rows `≤ v` of the state at level `s ≥ v` are rows `≤ v` of the state at level
--     `v` (omega_cut_diagonal L652 + wave_word_freeze L700): rows `≤ v` are the digits of `b * c v`.
--   * THE TOWER-CANDIDATE WALL (§6): a Cantorian exponent `K ≥ 5` lies in `omegaShadow`; at sheet
--     `s ≥ 1` its core is a survivor class of level `s`; at sheets `s ≥ 2` the core is `4, 7, 16 or 22
--     mod 27`; under the explicit hypotheses ResidualGhostCompression / GhostRay the core lies in one of
--     TWO classes mod 3^1000 (from the six of ghost_pin L489); under the happy climb the wall is empty.
--
-- Tactics: core Lean only (exact, rw, simp only, omega, decide, by_cases, rcases, obtain, calc).
-- No sorry / admit / axiom / native_decide / set_option.

/-! ## 0. Bridges between the repository's copies of the same objects -/

/-- Every ternary digit is `0`, `1` or `2`. -/
theorem op114_pd_digit_lt (R p : Nat) : gstDigitS R p < 3 :=
  Nat.mod_lt _ (by decide : 0 < 3)

theorem op114_pd_pow3_pos (n : Nat) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide : 0 < 3)

theorem op114_pd_one_lt_pow3 (n : Nat) : 1 < 3 ^ (n + 1) :=
  Nat.one_lt_pow (by omega : n + 1 ≠ 0) (by decide : 1 < 3)

theorem op114_pd_nine_le_pow3 (s : Nat) (hs : 2 ≤ s) : 9 ≤ 3 ^ s := by
  have h := Nat.pow_le_pow_right (show 0 < 3 by decide) (show 2 ≤ s by omega)
  simpa using h

/-- The Navigation Constant is determined by its defining equation `4^(3^s * b) = 1 + 3^(s+1) * W`
(the quotient of `1 + M * W` by `M > 1` is `W`). -/
theorem op114_pd_nav_of_eq (s b W : Nat) (h : 4 ^ (3 ^ s * b) = 1 + 3 ^ (s + 1) * W) :
    gstNavigationConstant s b = W := by
  unfold gstNavigationConstant
  rw [h, Nat.add_mul_div_left _ _ (op114_pd_pow3_pos _), Nat.div_eq_of_lt (op114_pd_one_lt_pow3 s),
    Nat.zero_add]

/-- The Ω cut word `omegaCutWord a core` (GSTGraphV2OmegaWaveLaw.lean L138) satisfies the defining
equation of the Navigation Constant (omega_cut_factor, L145): the cut word IS the Navigation Constant. -/
theorem op114_pd_omega_cut_word_eq_navigation (a core : Nat) :
    GSTGraphV2OmegaWaveLaw.omegaCutWord a core = gstNavigationConstant a core :=
  (op114_pd_nav_of_eq a core _ (GSTGraphV2OmegaWaveLaw.omega_cut_factor a core)).symm

/-- The tower coefficient `GSTTowerFire.c s = (4^(3^s) - 1) / 3^(s+1)` (GSTTowerFire.lean L50) is the
Navigation Constant of the unit origin at level `s`. -/
theorem op114_pd_tower_c_eq_navigation (s : Nat) : GSTTowerFire.c s = gstNavigationConstant s 1 := by
  have h : 4 ^ (3 ^ s * 1) = 1 + 3 ^ (s + 1) * GSTTowerFire.c s := by
    rw [Nat.mul_one]; exact GSTTowerFire.four_pow_three_pow_eq s
  exact (op114_pd_nav_of_eq s 1 _ h).symm

/-- The direct-residue LTE coefficient and the canonical one satisfy the same exact LTE identity, so
they are equal (the argument of GSTGhostRay.c_eq_lteCoeff, L56); hence the direct-residue coefficient is
the tower coefficient. -/
theorem op114_pd_direct_lteCoeff_eq_tower (s : Nat) :
    GSTFourPowerDirectResidue.lteCoeff s = GSTTowerFire.c s := by
  have h1 := GSTFourPowerDirectResidue.pow4_three_power_lte_exact s
  have h2 := GSTCanonicalTailLTE.pow4_three_power_lte_exact s
  have h3 : 3 ^ (s + 1) * GSTFourPowerDirectResidue.lteCoeff s
      = 3 ^ (s + 1) * GSTCanonicalTailLTE.lteCoeff s := by
    omega
  rw [Nat.eq_of_mul_eq_mul_left (op114_pd_pow3_pos _) h3, GSTGhostRay.c_eq_lteCoeff s]

/-- **THE CUT DIAGONAL IN TOWER FORM.**  `omega_cut_diagonal` (GSTHypothesisKill.lean L652):
`Nav(s,b) ≡ b * c s (mod 3^(s+1))`. -/
theorem op114_pd_cut_diagonal (s b : Nat) :
    gstNavigationConstant s b % 3 ^ (s + 1) = (GSTTowerFire.c s * b) % 3 ^ (s + 1) := by
  rw [← op114_pd_omega_cut_word_eq_navigation, GSTHypothesisKill.omega_cut_diagonal,
    op114_pd_direct_lteCoeff_eq_tower]

/-! ## 1. The lift law: rows below the cut keep the base, the cut row is the odometer -/

/-- `(1 + d) ^ m = 1 + d * y` for some `y`. -/
theorem op114_pd_one_add_pow (d m : Nat) : ∃ y, (1 + d) ^ m = 1 + d * y := by
  induction m with
  | zero => exact ⟨0, by rw [Nat.pow_zero]; omega⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨1 + y + d * y, ?_⟩
    rw [Nat.pow_succ, hy]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A digit at a position strictly below `q` ignores a multiple of `3^q`. -/
theorem op114_pd_digit_add_pow (N X q j : Nat) (hj : j < q) :
    gstDigitS (N + 3 ^ q * X) j = gstDigitS N j := by
  have hq : 3 ^ q = 3 ^ j * 3 ^ (q - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e1 : N % 3 ^ j + 3 ^ j * (N / 3 ^ j + 3 ^ (q - j) * X) = N + 3 ^ q * X := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hq]
    have hdm := Nat.div_add_mod N (3 ^ j)
    omega
  unfold gstDigitS
  rw [← e1, Nat.add_mul_div_left _ _ (op114_pd_pow3_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt N (op114_pd_pow3_pos j)), Nat.zero_add]
  have hqj : 3 ^ (q - j) = 3 * 3 ^ (q - j - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  rw [hqj, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- **THE PREFIX LAW, AT EVERY LEVEL `s ≥ 0`.**  Lifting the origin by `3^q * m` adds a multiple of
`3^q` to the Navigation state.  (The monolith's `gst_canonical_prefix_recurrenceS`, L8919, is the exact
identity with `X = 4^(3^s * a) * Nav (s+q) m` for `s ≥ 1`; here the existence of `X` is re-derived for all
`s` from the LTE block `4^(3^(s+q)) = 1 + 3^(s+q+1) * c (s+q)`, GSTTowerFire L55, and the cut factor.) -/
theorem op114_pd_prefix_law (s a q m : Nat) :
    ∃ X, gstNavigationConstant s (a + 3 ^ q * m) = gstNavigationConstant s a + 3 ^ q * X := by
  have hexp : 3 ^ s * (a + 3 ^ q * m) = 3 ^ s * a + 3 ^ (s + q) * m := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
  have hbase : 4 ^ (3 ^ s * a) = 1 + 3 ^ (s + 1) * gstNavigationConstant s a := by
    rw [← op114_pd_omega_cut_word_eq_navigation]
    exact GSTGraphV2OmegaWaveLaw.omega_cut_factor s a
  obtain ⟨y0, hy0⟩ := op114_pd_one_add_pow (3 ^ (s + q + 1) * GSTTowerFire.c (s + q)) m
  obtain ⟨y, hy⟩ : ∃ y, 4 ^ (3 ^ (s + q) * m) = 1 + 3 ^ (s + q + 1) * y :=
    ⟨GSTTowerFire.c (s + q) * y0, by
      rw [show 4 ^ (3 ^ (s + q) * m) = (4 ^ (3 ^ (s + q))) ^ m from
        Nat.pow_mul 4 (3 ^ (s + q)) m, GSTTowerFire.four_pow_three_pow_eq, hy0, ← Nat.mul_assoc]⟩
  have key : 3 ^ (s + q + 1) = 3 ^ q * 3 ^ (s + 1) := by
    rw [show s + q + 1 = q + (s + 1) from by omega, Nat.pow_add]
  refine ⟨y + gstNavigationConstant s a * 3 ^ (s + 1) * y, ?_⟩
  have hfull : 4 ^ (3 ^ s * (a + 3 ^ q * m))
      = 1 + 3 ^ (s + 1) * (gstNavigationConstant s a
          + 3 ^ q * (y + gstNavigationConstant s a * 3 ^ (s + 1) * y)) := by
    rw [hexp, Nat.pow_add, hbase, hy, key]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact op114_pd_nav_of_eq s (a + 3 ^ q * m) _ hfull

/-- **ROWS BELOW THE CUT KEEP THE BASE** (controlled memory: the rows below `q` of the lifted state
depend on the base `a` only). -/
theorem op114_pd_rows_stable (s a q m j : Nat) (hj : j < q) :
    gstDigitS (gstNavigationConstant s (a + 3 ^ q * m)) j = gstDigitS (gstNavigationConstant s a) j := by
  obtain ⟨X, hX⟩ := op114_pd_prefix_law s a q m
  rw [hX, op114_pd_digit_add_pow _ X q j hj]

/-- A digit at position `≤ p` ignores everything above `3^(p+1)`. -/
theorem op114_pd_digit_mod (x p j : Nat) (hj : j ≤ p) :
    gstDigitS x j = gstDigitS (x % 3 ^ (p + 1)) j := by
  have hb : x % 3 ^ (p + 1) + 3 ^ (p + 1) * (x / 3 ^ (p + 1)) = x := by
    rw [Nat.add_comm]
    exact Nat.div_add_mod x (3 ^ (p + 1))
  calc gstDigitS x j
      = gstDigitS (x % 3 ^ (p + 1) + 3 ^ (p + 1) * (x / 3 ^ (p + 1))) j := by rw [hb]
    _ = gstDigitS (x % 3 ^ (p + 1)) j := op114_pd_digit_add_pow _ _ (p + 1) j (by omega)

/-! ## 2. The decimation law -/

/-- **FREE OF DIGIT 2 UP TO ROW `s`.**  The Navigation state of the origin `b` at level `s` has no
digit 2 in rows `0..s` (repository predicates: `gstDigitS`, `gstNavigationConstant`). -/
def op114_pd_free (s b : Nat) : Prop :=
  ∀ j, j ≤ s → gstDigitS (gstNavigationConstant s b) j ≠ 2

/-- **THE DECIMATION LAW.**  For every level `s`, base `a` and trit `τ`: the lifted state of
`a + 3^s * τ` is free up to row `s` if and only if the base state is free in the rows below `s` and the
odometer `(d_s + τ) % 3` at row `s` avoids 2.  Ingredients: the prefix law (§1) and the exponent-trit
odometer as the Navigation cut law (S4 L138; L12432 + L371 + L435 + Main.lean L86-88). -/
theorem op114_pd_free_lift (s a τ : Nat) :
    op114_pd_free s (a + 3 ^ s * τ) ↔
      ((∀ j, j < s → gstDigitS (gstNavigationConstant s a) j ≠ 2) ∧
        (gstDigitS (gstNavigationConstant s a) s + τ % 3) % 3 ≠ 2) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← op114_pd_rows_stable s a s τ j hj]
      exact h j (by omega)
    · rw [← op114_s4_navigation_cut_law_via_odometerS s a s τ]
      exact h s (Nat.le_refl s)
  · intro h j hj
    obtain ⟨h1, h2⟩ := h
    by_cases hjs : j < s
    · rw [op114_pd_rows_stable s a s τ j hjs]
      exact h1 j hjs
    · have hjq : j = s := by omega
      rw [hjq, op114_s4_navigation_cut_law_via_odometerS s a s τ]
      exact h2

/-- The forbidden trit as a function of the memory trit `d < 3`: `(d + τ) % 3 ≠ 2` iff `τ ≠ (2 + 2d) % 3`. -/
theorem op114_pd_forbidden (d τ : Nat) (hd : d < 3) (hτ : τ < 3) :
    ((d + τ % 3) % 3 ≠ 2) ↔ τ ≠ (2 + 2 * d) % 3 := by
  omega

/-- **DECIMATION WITH ONE TRIT OF MEMORY.**  If the base is free in the rows below `s`, the lift
`a + 3^s * τ` survives level `s` iff `τ` is not the forbidden trit `(2 + 2 * d_s) % 3`, where
`d_s = gstDigitS (gstNavigationConstant s a) s` is the single row-`s` digit of the base state: the lift
rule depends on the base through one trit only. -/
theorem op114_pd_decimation (s a τ : Nat) (hτ : τ < 3)
    (hbase : ∀ j, j < s → gstDigitS (gstNavigationConstant s a) j ≠ 2) :
    op114_pd_free s (a + 3 ^ s * τ) ↔ τ ≠ (2 + 2 * gstDigitS (gstNavigationConstant s a) s) % 3 := by
  rw [op114_pd_free_lift s a τ]
  have hd : gstDigitS (gstNavigationConstant s a) s < 3 := op114_pd_digit_lt _ _
  constructor
  · intro h
    exact (op114_pd_forbidden (gstDigitS (gstNavigationConstant s a) s) τ hd hτ).1 h.2
  · intro h
    exact ⟨hbase, (op114_pd_forbidden (gstDigitS (gstNavigationConstant s a) s) τ hd hτ).2 h⟩

/-- A base that already has a digit 2 below row `s` has NO surviving lift. -/
theorem op114_pd_lifts_die (s a τ : Nat)
    (hdead : ∃ j, j < s ∧ gstDigitS (gstNavigationConstant s a) j = 2) :
    ¬ op114_pd_free s (a + 3 ^ s * τ) := by
  intro h
  obtain ⟨j, hj, hj2⟩ := hdead
  have hrow := (op114_pd_free_lift s a τ).1 h
  exact hrow.1 j hj hj2

/-- **EXACTLY TWO OF THE THREE LIFTS SURVIVE.**  If the base is free below row `s`, precisely two of
`a`, `a + 3^s`, `a + 2 * 3^s` are free up to row `s`. -/
theorem op114_pd_exactly_two_lifts (s a : Nat)
    (hbase : ∀ j, j < s → gstDigitS (gstNavigationConstant s a) j ≠ 2) :
    ∃ τ₁ τ₂ : Nat, τ₁ < τ₂ ∧ τ₂ < 3 ∧ op114_pd_free s (a + 3 ^ s * τ₁)
      ∧ op114_pd_free s (a + 3 ^ s * τ₂)
      ∧ ∀ τ < 3, op114_pd_free s (a + 3 ^ s * τ) → τ = τ₁ ∨ τ = τ₂ := by
  have key : ∀ τ < 3, op114_pd_free s (a + 3 ^ s * τ)
      ↔ τ ≠ (2 + 2 * gstDigitS (gstNavigationConstant s a) s) % 3 :=
    fun τ hτ => op114_pd_decimation s a τ hτ hbase
  by_cases hf0 : (2 + 2 * gstDigitS (gstNavigationConstant s a) s) % 3 = 0
  · refine ⟨1, 2, by decide, by decide, (key 1 (by decide)).2 (by rw [hf0]; decide),
      (key 2 (by decide)).2 (by rw [hf0]; decide), ?_⟩
    intro τ hτ hfree
    have hne := (key τ hτ).1 hfree
    omega
  · by_cases hf1 : (2 + 2 * gstDigitS (gstNavigationConstant s a) s) % 3 = 1
    · refine ⟨0, 2, by decide, by decide, (key 0 (by decide)).2 (by rw [hf1]; decide),
        (key 2 (by decide)).2 (by rw [hf1]; decide), ?_⟩
      intro τ hτ hfree
      have hne := (key τ hτ).1 hfree
      omega
    · have hf2 : (2 + 2 * gstDigitS (gstNavigationConstant s a) s) % 3 = 2 := by omega
      refine ⟨0, 1, by decide, by decide, (key 0 (by decide)).2 (by rw [hf2]; decide),
        (key 1 (by decide)).2 (by rw [hf2]; decide), ?_⟩
      intro τ hτ hfree
      have hne := (key τ hτ).1 hfree
      omega

/-! ## 3. The class restriction: which residue classes mod 3^(s+1) can survive -/

/-- **SURVIVAL IS A CLASS PROPERTY.**  The state of `b` is free up to row `s` iff the state of
`b % 3^(s+1)` is: exactly `3^(s+1)` classes are in play at level `s`. -/
theorem op114_pd_free_class (s b : Nat) :
    op114_pd_free s b ↔ op114_pd_free s (b % 3 ^ (s + 1)) := by
  have hb : b % 3 ^ (s + 1) + 3 ^ (s + 1) * (b / 3 ^ (s + 1)) = b := by
    rw [Nat.add_comm]
    exact Nat.div_add_mod b (3 ^ (s + 1))
  have hrow : ∀ j, j ≤ s → gstDigitS (gstNavigationConstant s b) j
      = gstDigitS (gstNavigationConstant s (b % 3 ^ (s + 1))) j := by
    intro j hj
    calc gstDigitS (gstNavigationConstant s b) j
        = gstDigitS (gstNavigationConstant s (b % 3 ^ (s + 1) + 3 ^ (s + 1) * (b / 3 ^ (s + 1)))) j := by
          rw [hb]
      _ = gstDigitS (gstNavigationConstant s (b % 3 ^ (s + 1))) j :=
        op114_pd_rows_stable s _ (s + 1) _ j (by omega)
  constructor
  · intro h j hj
    rw [← hrow j hj]
    exact h j hj
  · intro h j hj
    rw [hrow j hj]
    exact h j hj

/-- Decidable (Boolean) form of `op114_pd_free`. -/
def op114_pd_freeB (s b : Nat) : Bool :=
  (List.range (s + 1)).all (fun j => decide (gstDigitS (gstNavigationConstant s b) j ≠ 2))

theorem op114_pd_freeB_iff (s b : Nat) : op114_pd_freeB s b = true ↔ op114_pd_free s b := by
  constructor
  · intro h j hj
    have hjr : j ∈ List.range (s + 1) := List.mem_range.2 (by omega)
    exact of_decide_eq_true ((List.all_eq_true).1 h j hjr) 
  · intro h
    refine (List.all_eq_true).2 fun j hj => ?_
    exact decide_eq_true (h j (by have := List.mem_range.1 hj; omega))

/-- The survivor classes of level `s`: the residues `b < 3^(s+1)` whose Navigation state is free up
to row `s`. -/
def op114_pd_classes (s : Nat) : List Nat :=
  (List.range (3 ^ (s + 1))).filter (op114_pd_freeB s)

/-- Membership form of the class restriction. -/
theorem op114_pd_class_mem (s b : Nat) :
    op114_pd_free s b ↔ b % 3 ^ (s + 1) ∈ op114_pd_classes s := by
  rw [op114_pd_free_class s b]
  unfold op114_pd_classes
  rw [List.mem_filter, List.mem_range]
  constructor
  · intro h
    exact ⟨Nat.mod_lt _ (op114_pd_pow3_pos _), (op114_pd_freeB_iff _ _).2 h⟩
  · intro h
    exact (op114_pd_freeB_iff _ _).1 h.2

/-- The survivor classes of levels 0, 1, 2 and 3 (kernel evaluation of the repository's definitions). -/
theorem op114_pd_classes_0 : op114_pd_classes 0 = [0, 1] := by decide

theorem op114_pd_classes_1 : op114_pd_classes 1 = [0, 3, 4, 7] := by decide

theorem op114_pd_classes_2 : op114_pd_classes 2 = [0, 4, 7, 9, 12, 16, 21, 22] := by decide

theorem op114_pd_classes_3 :
    op114_pd_classes 3 = [0, 7, 12, 16, 21, 22, 27, 31, 36, 43, 48, 58, 61, 63, 66, 76] := by decide

/-! ## 4. Stabilisation of the LTE ladder: the rows `≤ v` of every level `s ≥ v` are the digits of `b * c v` -/

/-- **ROWS STABILISE ACROSS LEVELS.**  For `v ≤ s` the state of `b` at level `s` and the state of `b`
at level `v` agree on all rows `≤ v` (they are the digits of `b * c v mod 3^(v+1)`).  Ingredients:
omega_cut_diagonal (L652), wave_word_freeze (L700, the stabilisation of the LTE ladder `c s`). -/
theorem op114_pd_rows_stabilise (v s b : Nat) (hv : v ≤ s) :
    gstNavigationConstant s b % 3 ^ (v + 1) = gstNavigationConstant v b % 3 ^ (v + 1) := by
  have hdvd : 3 ^ (v + 1) ∣ 3 ^ (s + 1) := Nat.pow_dvd_pow 3 (by omega)
  calc gstNavigationConstant s b % 3 ^ (v + 1)
      = (gstNavigationConstant s b % 3 ^ (s + 1)) % 3 ^ (v + 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
    _ = ((GSTTowerFire.c s * b) % 3 ^ (s + 1)) % 3 ^ (v + 1) := by rw [op114_pd_cut_diagonal s b]
    _ = (GSTTowerFire.c s * b) % 3 ^ (v + 1) := Nat.mod_mod_of_dvd _ hdvd
    _ = (GSTTowerFire.c s % 3 ^ (v + 1) * b) % 3 ^ (v + 1) := (Nat.mod_mul_mod _ _ _).symm
    _ = (GSTTowerFire.c v % 3 ^ (v + 1) * b) % 3 ^ (v + 1) := by
        rw [GSTHypothesisKill.wave_word_freeze v s hv]
    _ = (GSTTowerFire.c v * b) % 3 ^ (v + 1) := Nat.mod_mul_mod _ _ _
    _ = gstNavigationConstant v b % 3 ^ (v + 1) := (op114_pd_cut_diagonal v b).symm

theorem op114_pd_rows_stabilise_digit (v s b j : Nat) (hv : v ≤ s) (hj : j ≤ v) :
    gstDigitS (gstNavigationConstant s b) j = gstDigitS (gstNavigationConstant v b) j := by
  rw [op114_pd_digit_mod (gstNavigationConstant s b) v j hj, op114_pd_rows_stabilise v s b hv,
    op114_pd_digit_mod (gstNavigationConstant v b) v j hj]

theorem op114_pd_free_stabilises (v s b : Nat) (hv : v ≤ s) :
    (∀ j, j ≤ v → gstDigitS (gstNavigationConstant s b) j ≠ 2) ↔ op114_pd_free v b := by
  constructor <;> intro h j hj
  · rw [← op114_pd_rows_stabilise_digit v s b j hv hj]
    exact h j hj
  · rw [op114_pd_rows_stabilise_digit v s b j hv hj]
    exact h j hj

/-- **THE DECIMATION LAW ACROSS LEVELS.**  At level `s ≥ 1` the lifted state of `a + 3^s * τ` is free
up to row `s` iff the state of `a` is free up to row `s - 1` (level `s - 1`) and `τ` is not the forbidden
trit — the survivors of level `s` are exactly the two-trit lifts of the survivors of level `s - 1`. -/
theorem op114_pd_decimation_levels (s a τ : Nat) (hs : 1 ≤ s) (hτ : τ < 3) :
    op114_pd_free s (a + 3 ^ s * τ) ↔
      (op114_pd_free (s - 1) a ∧ τ ≠ (2 + 2 * gstDigitS (gstNavigationConstant s a) s) % 3) := by
  rw [op114_pd_free_lift s a τ]
  have hd : gstDigitS (gstNavigationConstant s a) s < 3 := op114_pd_digit_lt _ _
  constructor
  · intro h
    have hfree : op114_pd_free (s - 1) a :=
      (op114_pd_free_stabilises (s - 1) s a (by omega)).1 fun j hj => h.1 j (by omega)
    exact ⟨hfree, (op114_pd_forbidden _ _ hd hτ).1 h.2⟩
  · intro h
    exact ⟨fun j hj => (op114_pd_free_stabilises (s - 1) s a (by omega)).2 h.1 j (by omega),
      (op114_pd_forbidden _ _ hd hτ).2 h.2⟩

/-! ## 5. The survivor tree: exactly `2^(s+1)` classes survive at level `s` -/

/-- The two surviving lifts of a class `a` of level `s`: among `a + 3^(s+1) * τ`, `τ = 0, 1, 2`, those
whose Navigation state at level `s + 1` is free up to row `s + 1`. -/
def op114_pd_lifts (s a : Nat) : List Nat :=
  ((List.range 3).filter (fun τ => op114_pd_freeB (s + 1) (a + 3 ^ (s + 1) * (τ % 3)))).map
    (fun τ => a + 3 ^ (s + 1) * τ)

/-- For any forbidden trit `f < 3`, exactly two of `0, 1, 2` differ from it. -/
theorem op114_pd_filter_two_of_three (f : Nat) (hf : f < 3) :
    ((List.range 3).filter (fun τ => decide (τ % 3 ≠ f))).length = 2 := by
  match f, hf with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- **EACH SURVIVOR CLASS HAS EXACTLY TWO SURVIVING LIFTS** (list form of
`op114_pd_exactly_two_lifts`). -/
theorem op114_pd_lifts_length (s a : Nat) (hbase : op114_pd_free s a) :
    (op114_pd_lifts s a).length = 2 := by
  unfold op114_pd_lifts
  rw [List.length_map]
  have hf : (2 + 2 * gstDigitS (gstNavigationConstant (s + 1) a) (s + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hfun : (fun τ => op114_pd_freeB (s + 1) (a + 3 ^ (s + 1) * (τ % 3)))
      = (fun τ => decide (τ % 3 ≠ (2 + 2 * gstDigitS (gstNavigationConstant (s + 1) a) (s + 1)) % 3)) := by
    funext τ
    have hτ : τ % 3 < 3 := Nat.mod_lt _ (by decide)
    by_cases hne : τ % 3 ≠ (2 + 2 * gstDigitS (gstNavigationConstant (s + 1) a) (s + 1)) % 3
    · rw [decide_eq_true hne, op114_pd_freeB_iff]
      exact ((op114_pd_decimation_levels (s + 1) a (τ % 3) (by omega) hτ).2 ⟨hbase, hne⟩)
    · have hb : op114_pd_freeB (s + 1) (a + 3 ^ (s + 1) * (τ % 3)) = false := by
        cases hb : op114_pd_freeB (s + 1) (a + 3 ^ (s + 1) * (τ % 3)) with
        | true =>
          exact absurd ((op114_pd_freeB_iff _ _).1 hb)
            (fun h => hne ((op114_pd_decimation_levels (s + 1) a (τ % 3) (by omega) hτ).1 h).2)
        | false => rfl
      rw [decide_eq_false hne, hb]
  rw [hfun]
  exact op114_pd_filter_two_of_three _ hf

/-- Membership form of the lifts: `x` is a surviving lift of `a` iff `x = a + 3^(s+1) * τ` for a trit
`τ < 3` and the state of `x` at level `s + 1` is free. -/
theorem op114_pd_lifts_mem (s a x : Nat) :
    x ∈ op114_pd_lifts s a ↔ ∃ τ, τ < 3 ∧ x = a + 3 ^ (s + 1) * τ ∧ op114_pd_free (s + 1) x := by
  unfold op114_pd_lifts
  rw [List.mem_map]
  constructor
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨ht3, htest⟩ := List.mem_filter.mp hτ
    rw [Nat.mod_eq_of_lt (List.mem_range.mp ht3), op114_pd_freeB_iff] at htest
    exact ⟨τ, List.mem_range.mp ht3, hx.symm, by rw [← hx]; exact htest⟩
  · rintro ⟨τ, ht3, hx, hfree⟩
    refine ⟨τ, List.mem_filter.mpr ⟨List.mem_range.mpr ht3, ?_⟩, hx.symm⟩
    rw [Nat.mod_eq_of_lt ht3, op114_pd_freeB_iff, ← hx]
    exact hfree

/-- A lift determines its class and its trit. -/
theorem op114_pd_lift_inj (s a τ a' τ' : Nat) (ha : a < 3 ^ (s + 1)) (ha' : a' < 3 ^ (s + 1))
    (h : a + 3 ^ (s + 1) * τ = a' + 3 ^ (s + 1) * τ') : a = a' ∧ τ = τ' := by
  have hmod : (a + 3 ^ (s + 1) * τ) % 3 ^ (s + 1) = (a' + 3 ^ (s + 1) * τ') % 3 ^ (s + 1) := by rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt ha'] at hmod
  refine ⟨hmod, ?_⟩
  have hτ : 3 ^ (s + 1) * τ = 3 ^ (s + 1) * τ' := by rw [← hmod] at h; omega
  exact Nat.eq_of_mul_eq_mul_left (op114_pd_pow3_pos _) hτ

/-! ### Generic list lemmas (core Lean; the pattern of Command's `quiet_tree.lean`, session 3) -/

theorem op114_pd_nodup_filter {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.filter_cons]
    by_cases hp : p a = true
    · rw [if_pos hp, List.nodup_cons]
      exact ⟨fun hmem => (List.nodup_cons.mp h).1 (List.mem_filter.mp hmem).1, ih (List.nodup_cons.mp h).2⟩
    · rw [if_neg hp]
      exact ih (List.nodup_cons.mp h).2

theorem op114_pd_nodup_flatMap {α β : Type} (f : α → List β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, (f a).Nodup) →
    (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) →
    (l.flatMap f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro hl hf hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ?_, ?_⟩
    · refine ih (List.nodup_cons.mp hl).2 (fun b hb => hf b (by simp [hb])) ?_
      intro b hb c hc hbc x hx y hy
      exact hd b (by simp [hb]) c (by simp [hc]) hbc x hx y hy
    · intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      exact hd a (by simp) b (by simp [hb]) (fun h => (List.nodup_cons.mp hl).1 (h ▸ hb)) x hx y hyb

theorem op114_pd_sum_map_const {α : Type} (f : α → Nat) (c : Nat) : ∀ (l : List α), (∀ a ∈ l, f a = c) →
    (List.map f l).sum = l.length * c := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.sum_cons, List.length_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb])), Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

/-- Two duplicate-free lists with the same members have the same length. -/
theorem op114_pd_length_eq_of_mem {α : Type} (l₁ : List α) : ∀ l₂ : List α, l₁.Nodup → l₂.Nodup →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
  induction l₁ with
  | nil =>
    intro l₂ _ h₂ h
    cases l₂ with
    | nil => rfl
    | cons a l => exact absurd ((h a).mpr (by simp)) (by simp)
  | cons a l ih =>
    intro l₂ h₁ h₂ h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((h a).mp (by simp))
    obtain ⟨hs, hat, hdisj⟩ := List.nodup_append.mp h₂
    have hst : (s ++ t).Nodup := by
      rw [List.nodup_append]
      exact ⟨hs, (List.nodup_cons.mp hat).2, fun x hx y hy => hdisj x hx y (by simp [hy])⟩
    have hmem : ∀ x, x ∈ l ↔ x ∈ s ++ t := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        constructor
        · intro hxl
          exact absurd hxl (List.nodup_cons.mp h₁).1
        · intro hxs
          rcases List.mem_append.mp hxs with h | h
          · exact ((hdisj x h) x (by simp) rfl).elim
          · exact ((List.nodup_cons.mp hat).1 h).elim
      · have hx := h x
        rw [List.mem_cons, List.mem_append, List.mem_cons] at hx
        rw [List.mem_append]
        simp only [hxa, false_or] at hx
        exact hx
    rw [List.length_cons, List.length_append, List.length_cons]
    have hlen := ih (s ++ t) (List.nodup_cons.mp h₁).2 hst hmem
    rw [List.length_append] at hlen
    omega

theorem op114_pd_nodup_map_of_inj {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hl hinj
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hl).2 (fun b hb c hc => hinj b (by simp [hb]) c (by simp [hc]))⟩
    intro hmem
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
    exact (List.nodup_cons.mp hl).1 (hinj a (by simp) b (by simp [hb]) hba.symm ▸ hb)

/-! ### The survivor tree -/

/-- The survivor classes of level `s` (classes mod `3^(s+1)`), built by lifting: level 0 is `0, 1`. -/
def op114_pd_surv : Nat → List Nat
  | 0 => [0, 1]
  | s + 1 => (op114_pd_surv s).flatMap (op114_pd_lifts s)

theorem op114_pd_surv_succ (s : Nat) :
    op114_pd_surv (s + 1) = (op114_pd_surv s).flatMap (op114_pd_lifts s) := rfl

/-- **THE SURVIVOR TREE IS A FULL BINARY TREE.**  The lifted list is exactly the set of survivor
classes: `x ∈ surv s ↔ x < 3^(s+1) ∧ free s x`. -/
theorem op114_pd_surv_mem (s : Nat) : ∀ x, x ∈ op114_pd_surv s ↔ x < 3 ^ (s + 1) ∧ op114_pd_free s x := by
  induction s with
  | zero =>
    intro x
    have hd : x % 3 ^ (0 + 1) = x % 3 := by rw [Nat.zero_add, Nat.pow_one]
    constructor
    · intro h
      have h' : x ∈ [0, 1] := h
      have hx : x < 3 := by
        rcases List.mem_cons.1 h' with h0 | h1
        · rw [h0]; decide
        · rw [List.mem_singleton.1 h1]; decide
      exact ⟨hx, (op114_pd_class_mem 0 x).2
        (by rw [op114_pd_classes_0, hd, Nat.mod_eq_of_lt hx]; exact h')⟩
    · rintro ⟨hx, hfree⟩
      have hmem : x % 3 ^ (0 + 1) ∈ op114_pd_classes 0 := (op114_pd_class_mem 0 x).1 hfree
      -- `hx : x < 3 ^ (0 + 1)` rewrites the residue `x % 3 ^ (0 + 1)` itself (syntactic match)
      rw [op114_pd_classes_0] at hmem
      synHyp hmem ~ (x % 3 ^ (0 + 1))
      rw [Nat.mod_eq_of_lt hx] at hmem
      synHyp hmem ~ (x)
      exact hmem
  | succ s ih =>
    have hpow : 3 ^ (s + 2) = 3 ^ (s + 1) * 3 := by rw [← Nat.pow_succ]
    intro x
    rw [op114_pd_surv_succ]
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
      obtain ⟨τ, hτ, hxa, hfree⟩ := (op114_pd_lifts_mem s a x).mp hxa
      obtain ⟨halt, hfreea⟩ := (ih a).mp ha
      refine ⟨?_, hfree⟩
      rw [hpow, hxa]
      have hmul : 3 ^ (s + 1) * τ ≤ 3 ^ (s + 1) * 2 :=
        Nat.mul_le_mul_left _ (show τ ≤ 2 by omega)
      omega
    · rintro ⟨hx, hfree⟩
      rw [hpow] at hx
      have hrlt : x % 3 ^ (s + 1) < 3 ^ (s + 1) := Nat.mod_lt x (op114_pd_pow3_pos _)
      have htl : x / 3 ^ (s + 1) < 3 := by
        rcases Nat.lt_or_ge (x / 3 ^ (s + 1)) 3 with h | h
        · exact h
        · exfalso
          have hle : 3 ^ (s + 1) * 3 ≤ 3 ^ (s + 1) * (x / 3 ^ (s + 1)) := Nat.mul_le_mul_left _ h
          have hsplit := Nat.div_add_mod x (3 ^ (s + 1))
          omega
      have hlift : x = x % 3 ^ (s + 1) + 3 ^ (s + 1) * (x / 3 ^ (s + 1)) := by
        have hsplit := Nat.div_add_mod x (3 ^ (s + 1))
        omega
      have hfreea : op114_pd_free s (x % 3 ^ (s + 1)) :=
        ((op114_pd_decimation_levels (s + 1) (x % 3 ^ (s + 1)) (x / 3 ^ (s + 1)) (by omega) htl).1
          (by rw [← hlift]; exact hfree)).1
      exact List.mem_flatMap.mpr ⟨x % 3 ^ (s + 1), (ih _).mpr ⟨hrlt, hfreea⟩,
        (op114_pd_lifts_mem s _ x).mpr ⟨x / 3 ^ (s + 1), htl, hlift, hfree⟩⟩

theorem op114_pd_surv_length (s : Nat) : (op114_pd_surv s).length = 2 ^ (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [op114_pd_surv_succ, List.length_flatMap, op114_pd_sum_map_const _ 2 _
      (fun a ha => op114_pd_lifts_length s a ((op114_pd_surv_mem s a).mp ha).2), ih]
    simp only [Nat.pow_succ, Nat.mul_comm]

theorem op114_pd_surv_nodup (s : Nat) : (op114_pd_surv s).Nodup := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [op114_pd_surv_succ]
    refine op114_pd_nodup_flatMap _ _ ih (fun a ha => ?_) ?_
    · unfold op114_pd_lifts
      apply op114_pd_nodup_map_of_inj
      · exact op114_pd_nodup_filter _ _ List.nodup_range
      · intro τ _ τ' _ h
        exact (op114_pd_lift_inj s a τ a τ' ((op114_pd_surv_mem s a).mp ha).1 ((op114_pd_surv_mem s a).mp ha).1 h).2
    intro a ha b hb hab x hx y hy
    obtain ⟨τ, hτ, rfl, -⟩ := (op114_pd_lifts_mem s a x).mp hx
    obtain ⟨τ', hτ', hy', -⟩ := (op114_pd_lifts_mem s b y).mp hy
    obtain ⟨ha_lt, -⟩ := (op114_pd_surv_mem s a).mp ha
    obtain ⟨hb_lt, -⟩ := (op114_pd_surv_mem s b).mp hb
    intro hxy
    obtain ⟨rfl, rfl⟩ := op114_pd_lift_inj s a τ b τ' ha_lt hb_lt (hxy.trans hy')
    exact hab rfl

/-- **THE COUNT.**  Exactly `2^(s+1)` residue classes mod `3^(s+1)` have a Navigation state free of
digit 2 up to row `s`, at every level `s`. -/
theorem op114_pd_classes_count (s : Nat) : (op114_pd_classes s).length = 2 ^ (s + 1) := by
  refine Eq.trans (?_ : _ = (op114_pd_surv s).length) (op114_pd_surv_length s)
  apply op114_pd_length_eq_of_mem
  · exact op114_pd_nodup_filter _ _ List.nodup_range
  · exact op114_pd_surv_nodup s
  · intro x
    unfold op114_pd_classes
    rw [List.mem_filter, List.mem_range, op114_pd_freeB_iff]
    exact (op114_pd_surv_mem s x).symm

/-- **THE CLASSES MOD 27 AT EVERY LEVEL `s ≥ 2`.**  Rows 0..2 of the Navigation state of `b` at any
level `s ≥ 2` are free of digit 2 iff `b mod 27` is one of `0, 4, 7, 9, 12, 16, 21, 22`. -/
theorem op114_pd_rows_mod27 (s b : Nat) (hs : 2 ≤ s) :
    (∀ j, j ≤ 2 → gstDigitS (gstNavigationConstant s b) j ≠ 2) ↔ b % 27 ∈ [0, 4, 7, 9, 12, 16, 21, 22] := by
  have h1 : (∀ j, j ≤ 2 → gstDigitS (gstNavigationConstant s b) j ≠ 2) ↔ op114_pd_free 2 b :=
    op114_pd_free_stabilises 2 s b hs
  have h2 : op114_pd_free 2 b ↔ b % 3 ^ (2 + 1) ∈ [0, 4, 7, 9, 12, 16, 21, 22] := by
    rw [op114_pd_class_mem 2 b, op114_pd_classes_2]
  -- `3 ^ (2 + 1) = 27` by kernel evaluation: the class residue is rewritten into the `b % 27` form
  have h27 : 3 ^ (2 + 1) = 27 := by decide
  rewrite [h1, h2]
  synGoal (3 ^ (2 + 1))
  rewrite [h27]
  synRefl

/-- A ghost ray has every row `≥ 2` of its Navigation state equal to 1, at every level: `GhostRay u`
says digit `k - 1` of `c (k-1) * u` is 1 for `k ≥ 3` (GSTGhostRayExclusion.lean L46), the rows of the
state are the digits of `u * c j` (cut diagonal + freeze). -/
theorem op114_pd_ghost_rows_one (u : Nat) (hg : GSTGhostRay.GhostRay u) (s j : Nat) (hj : 2 ≤ j)
    (hjs : j ≤ s) : gstDigitS (gstNavigationConstant s u) j = 1 := by
  have h := hg (j + 1) (by omega)
  have hj' : j + 1 - 1 = j := by omega
  rw [hj'] at h
  have hmod : gstNavigationConstant s u % 3 ^ (j + 1) = (GSTTowerFire.c j * u) % 3 ^ (j + 1) := by
    calc gstNavigationConstant s u % 3 ^ (j + 1) = gstNavigationConstant j u % 3 ^ (j + 1) :=
          op114_pd_rows_stabilise j s u (by omega)
      _ = (GSTTowerFire.c j * u) % 3 ^ (j + 1) := op114_pd_cut_diagonal j u
  have hd : gstDigitS (gstNavigationConstant s u) j
      = gstDigitS (gstNavigationConstant s u % 3 ^ (j + 1)) j :=
    op114_pd_digit_mod (gstNavigationConstant s u) j j (Nat.le_refl j)
  unfold gstDigitS at hd
  rw [hmod] at hd
  have ht : (GSTTowerFire.c j * u) % 3 ^ (j + 1) / 3 ^ j = 1 := by
    have hs : (GSTTowerFire.c j * u) % 3 ^ (j + 1)
        = ((GSTTowerFire.c j * u) % 3 ^ (j + 1) - 3 ^ j) + 3 ^ j := by omega
    rw [hs, Nat.add_div_right _ (op114_pd_pow3_pos j), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  unfold gstDigitS
  rw [hd, ht, Nat.one_mod]

/-! ## 6. The tower-candidate wall -/

/-- Digits `1..s` of the power `4^(3^s * core)` vanish (the forced zero prefix above the unit digit). -/
theorem op114_pd_power_low_digit (s core p : Nat) (hp1 : 1 ≤ p) (hp : p ≤ s) :
    gstDigitS (4 ^ (3 ^ s * core)) p = 0 := by
  have hf : 4 ^ (3 ^ s * core) = 1 + 3 ^ (s + 1) * gstNavigationConstant s core := by
    rw [← op114_pd_omega_cut_word_eq_navigation]
    exact GSTGraphV2OmegaWaveLaw.omega_cut_factor s core
  have hpow : 3 ^ (s + 1) = 3 ^ p * 3 ^ (s + 1 - p) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1p : 1 < 3 ^ p := by
    have h := op114_pd_one_lt_pow3 (p - 1)
    rw [Nat.sub_add_cancel hp1] at h
    exact h
  unfold gstDigitS
  rw [hf, hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (op114_pd_pow3_pos _),
    Nat.div_eq_of_lt h1p, Nat.zero_add]
  have hq : 3 ^ (s + 1 - p) = 3 * 3 ^ (s - p) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  rw [hq, Nat.mul_assoc, Nat.mul_mod_right]

/-- **CANTORIAN = FREE AT EVERY ROW.**  `4^(3^s * core)` has no digit 2 from row 1 upward iff the
Navigation state of `core` at level `s` has no digit 2 at any row. -/
theorem op114_pd_cantorian_iff_free (s core : Nat) :
    GSTClimbInfiniteFamily.CantorianPower (3 ^ s * core) ↔
      ∀ j, gstDigitS (gstNavigationConstant s core) j ≠ 2 := by
  constructor
  · intro hC j
    have h1 : 1 ≤ s + 1 + j := by omega
    have h := hC (s + 1 + j) h1
    rw [op114_s4_digit3_eq_gstDigitS, Nat.add_right_comm, ← op114_s4_navigation_digit_is_power_digit] at h
    exact h
  · intro h p hp1
    by_cases hp : p ≤ s
    · rw [op114_s4_digit3_eq_gstDigitS, op114_pd_power_low_digit s core p hp1 hp]
      decide
    · have hp' : s + (p - (s + 1)) + 1 = p := by omega
      rw [op114_s4_digit3_eq_gstDigitS, ← hp', ← op114_s4_navigation_digit_is_power_digit]
      exact h (p - (s + 1))

/-- A Cantorian power has no ternary digit 2 at all (its digit 0 is 1: GSTClimbInfiniteFamily.pow4_mod3). -/
theorem op114_pd_cantorian_digit (K p : Nat) (hC : GSTClimbInfiniteFamily.CantorianPower K)
    (hp : gstDigit (4 ^ K) p = 2) : False := by
  by_cases hp0 : p = 0
  · subst hp0
    unfold gstDigit at hp
    rw [Nat.pow_zero, Nat.div_one, GSTClimbInfiniteFamily.pow4_mod3 K] at hp
    exact absurd hp (by decide)
  · have hp1 : 1 ≤ p := by omega
    have h := hC p hp1
    rw [op114_s4_digit3_eq_gstDigitS] at h
    exact h hp

/-- **THE TOWER-CANDIDATE WALL, UNCONDITIONAL.**  Every Cantorian exponent `K ≥ 5` lies in the Ω-shadow
(GSTGraphV2OmegaWaveLaw.omegaShadow, L617): `K = 3^s * core`, `3 ∤ core`, and `core ≡ 4 (mod 9)`, or
`s = 0` and `core ≡ 1 (mod 9)`, or `s ≥ 1` and `core ≡ 7 (mod 9)`.  Ingredients:
erdos_ternary_2_unconditional_except_shadow (ErdosTernary2.lean L17017) with `n = 2 * K`, and the
digit witness of the monolith (L18354). -/
theorem op114_pd_tower_wall_unconditional (K : Nat) (hK : 5 ≤ K)
    (hC : GSTClimbInfiniteFamily.CantorianPower K) : GSTGraphV2OmegaWaveLaw.omegaShadow K := by
  by_cases hS : GSTGraphV2OmegaWaveLaw.omegaShadow K
  · exact hS
  · exfalso
    have hcov : (2 * K) % 2 = 1 ∨ ¬ GSTGraphV2OmegaWaveLaw.omegaShadow ((2 * K) / 2) :=
      Or.inr fun hc => hS (by rw [Nat.mul_div_cancel_left K (by decide : 0 < 2)] at hc; exact hc)
    have hno := erdos_ternary_2_unconditional_except_shadow (2 * K) (by omega) hcov
    rw [Nat.pow_mul, show (2 ^ 2 : Nat) = 4 from by decide] at hno
    obtain ⟨p, hp⟩ := no_two_false_digit_witness _ hno
    exact op114_pd_cantorian_digit K p hC hp

theorem op114_pd_three_pow_mul (x y z : Nat) : 3 ^ (x + y) * z = 3 ^ x * (3 ^ y * z) := by
  rw [← Nat.mul_assoc, ← Nat.pow_add]

/-- `3^y * z` is a multiple of 3 when `y ≥ 1`. -/
theorem op114_pd_three_pow_dvd (y z : Nat) (hy : 1 ≤ y) : 3 ∣ 3 ^ y * z := by
  have hq : y = 1 + (y - 1) := by omega
  rw [hq, op114_pd_three_pow_mul]
  exact ⟨3 ^ (y - 1) * z, rfl⟩

/-- Uniqueness of the three-free decomposition. -/
theorem op114_pd_three_free_unique (s core sigma u : Nat) (h : 3 ^ s * core = 3 ^ sigma * u)
    (hc : ¬ 3 ∣ core) (hu : ¬ 3 ∣ u) : s = sigma ∧ core = u := by
  rcases Nat.lt_trichotomy s sigma with hlt | heq | hgt
  · exfalso
    have hsig : sigma = s + (sigma - s) := by omega
    rw [hsig, op114_pd_three_pow_mul] at h
    have hcu : core = 3 ^ (sigma - s) * u := Nat.eq_of_mul_eq_mul_left (op114_pd_pow3_pos s) h
    exact hc (hcu ▸ op114_pd_three_pow_dvd (sigma - s) u (by omega))
  · subst heq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (op114_pd_pow3_pos _) h⟩
  · exfalso
    have hs : s = sigma + (s - sigma) := by omega
    rw [hs, op114_pd_three_pow_mul] at h
    have hcu : u = 3 ^ (s - sigma) * core :=
      Nat.eq_of_mul_eq_mul_left (op114_pd_pow3_pos _) h.symm
    exact hu (hcu ▸ op114_pd_three_pow_dvd (s - sigma) core (by omega))

/-- **THE WALL AS A CLASS RESTRICTION, UNCONDITIONAL.**  If `K = 3^s * core` is Cantorian, the core
is a survivor class of level `s`: `core mod 3^(s+1)` is one of the `2^(s+1)` classes whose Navigation
state is free up to row `s`. -/
theorem op114_pd_tower_wall_classes (K s core : Nat) (hK : K = 3 ^ s * core)
    (hC : GSTClimbInfiniteFamily.CantorianPower K) : core % 3 ^ (s + 1) ∈ op114_pd_classes s := by
  have hC' : GSTClimbInfiniteFamily.CantorianPower (3 ^ s * core) := by rw [← hK]; exact hC
  have hfree : op114_pd_free s core :=
    (op114_pd_free_stabilises s s core (Nat.le_refl s)).1 fun j _ => (op114_pd_cantorian_iff_free s core).1 hC' j
  exact (op114_pd_class_mem s core).1 hfree

/-- The rows of the Navigation state of a Cantorian exponent's core are free at every level `≤ s`. -/
theorem op114_pd_tower_wall_rows (K s core : Nat) (hK : K = 3 ^ s * core)
    (hC : GSTClimbInfiniteFamily.CantorianPower K) (v : Nat) (hv : v ≤ s) : op114_pd_free v core := by
  have h : ∀ j, gstDigitS (gstNavigationConstant s core) j ≠ 2 :=
    (op114_pd_cantorian_iff_free s core).1 (by rw [← hK]; exact hC)
  exact (op114_pd_free_stabilises v s core hv).1 fun j _ => h j

/-- **THE WALL MOD 27.**  A Cantorian exponent at sheet `s ≥ 2` (canonical decomposition
`K = 3^s * core`, `3 ∤ core`) has `core ≡ 4, 7, 16 or 22 (mod 27)`: the Ω-shadow forces `core ≡ 1
(mod 3)` and the decimation law forces rows 0..2 of the state of `core` to avoid 2. -/
theorem op114_pd_tower_wall_mod27 (K s core : Nat) (hK : K = 3 ^ s * core) (hs : 2 ≤ s)
    (hcore : ¬ 3 ∣ core) (hC : GSTClimbInfiniteFamily.CantorianPower K) :
    core % 27 ∈ [4, 7, 16, 22] := by
  have hfree : op114_pd_free 2 core := op114_pd_tower_wall_rows K s core hK hC 2 (by omega)
  have h27 : core % 27 ∈ [0, 4, 7, 9, 12, 16, 21, 22] := by
    have h := (op114_pd_class_mem 2 core).1 hfree
    rw [op114_pd_classes_2] at h
    exact h
  have hc0 : core ≠ 0 := fun h => hcore (by rw [h]; exact ⟨0, rfl⟩)
  have h9 : 9 ≤ 3 ^ s := op114_pd_nine_le_pow3 s hs
  have hK5 : 5 ≤ K := by
    have hc0' : 0 < core := Nat.pos_of_ne_zero hc0
    calc 5 ≤ 9 := by decide
      _ ≤ 3 ^ s := h9
      _ ≤ 3 ^ s * core := Nat.le_mul_of_pos_right _ hc0'
      _ = K := hK.symm
  have hS := op114_pd_tower_wall_unconditional K hK5 hC
  obtain ⟨sigma, u, hsu, hu, hclass⟩ := hS
  obtain ⟨hsig, hcu⟩ := op114_pd_three_free_unique s core sigma u (hK.symm.trans hsu) hcore hu
  rw [← hcu, ← hsig] at hclass
  have hc9 : core % 9 = 4 ∨ core % 9 = 7 := by
    rcases hclass with h | ⟨hs0, _⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact absurd hs0 (by omega)
    · exact Or.inr h
  have hc3 : core % 3 = 1 := by
    have h := (Nat.mod_mod_of_dvd core (by decide : 3 ∣ 9)).symm
    rcases hc9 with h9 | h9 <;> rw [h9] at h <;> omega
  -- `core % 27 = A` forces `core % 3 = A % 3`
  have key : ∀ A : Nat, core % 27 = A → core % 3 = A % 3 := by
    intro A hA
    have h := (Nat.mod_mod_of_dvd core (by decide : 3 ∣ 27)).symm
    rw [hA] at h
    exact h
  have hzero : ∀ A : Nat, A % 3 = 0 → ¬ core % 27 = A := by
    intro A hA h
    have := key A h
    rw [hc3] at this
    rw [hA] at this
    exact absurd this (by decide)
  simp only [List.mem_cons, List.not_mem_nil, List.mem_singleton, false_or] at h27 ⊢
  rcases h27 with h | h | h | h | h | h | h | h
  · exact absurd h (hzero 0 (by decide))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h (hzero 9 (by decide))
  · exact absurd h (hzero 12 (by decide))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd h (hzero 21 (by decide))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `head9 u` (GSTHypothesisKill.lean L382) is the state of `u` at level `s ≥ 1` modulo 9. -/
theorem op114_pd_head9_eq_navigation (s u : Nat) (hs : 1 ≤ s) :
    GSTHypothesisKill.head9 u = gstNavigationConstant s u % 9 := by
  unfold GSTHypothesisKill.head9
  -- `9 = 3 ^ (1 + 1)` by kernel evaluation: the goal takes the `3 ^ (v + 1)` form of the two laws
  have h9 : 9 = 3 ^ (1 + 1) := by decide
  synGoal (9)
  rw [h9]
  synGoal (gstNavigationConstant s u % 3 ^ (1 + 1))
  rw [op114_pd_rows_stabilise 1 s u hs]
  synGoal (gstNavigationConstant 1 u % 3 ^ (1 + 1))
  rewrite [op114_pd_cut_diagonal 1 u]
  synRefl

/-- **THE WALL UNDER A GHOST RAY.**  If `u` is a ghost ray (hypothesis), `3 ∤ u`, and the Navigation
state of `u` at level `s ≥ 2` is free up to row `s`, then `u` lies in one of TWO classes mod 3^1000:
`pi1000Head 1` or `pi1000Head 4` (ghost_pin L489 gives six; rows 0, 1 of the state kill four). -/
theorem op114_pd_ghost_pin_two (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GSTGhostRay.GhostRay u) (s : Nat)
    (hs : 2 ≤ s) (hrows : op114_pd_free s u) :
    u % 3 ^ 1000 = GSTHypothesisKill.pi1000Head1 ∨ u % 3 ^ 1000 = GSTHypothesisKill.pi1000Head4 := by
  have h9 : GSTHypothesisKill.head9 u = gstNavigationConstant s u % 9 :=
    op114_pd_head9_eq_navigation s u (by omega)
  have h9lt : GSTHypothesisKill.head9 u < 9 := by rw [h9]; exact Nat.mod_lt _ (by decide)
  -- `3 ^ (1 + 1) = 9` by kernel evaluation: the rows of the state below are taken mod `9` syntactically
  have hp9 : 3 ^ (1 + 1) = 9 := by decide
  -- row 0 of the state is `u % 3` (head9_mod3, L547)
  have d0 : gstDigitS (gstNavigationConstant s u) 0 = u % 3 := by
    rw [op114_pd_digit_mod (gstNavigationConstant s u) 1 0 (by omega)]
    unfold gstDigitS
    rw [Nat.pow_zero, Nat.div_one]
    synGoal (3 ^ (1 + 1))
    rw [hp9]
    synGoal (gstNavigationConstant s u % 9)
    rw [← h9]
    exact GSTHypothesisKill.head9_mod3 u
  have hu3 : u % 3 = 1 := by
    have h0 : u % 3 ≠ 0 := fun h0 => hfree ((Nat.dvd_iff_mod_eq_zero : (3 : Nat) ∣ u ↔ u % 3 = 0).2 h0)
    have h2 : u % 3 ≠ 2 := by
      rw [← d0]
      exact hrows 0 (by omega)
    omega
  -- row 1 of the state is `(head9 u) / 3 % 3`
  have d1 : (GSTHypothesisKill.head9 u / 3 ^ 1) % 3 ≠ 2 := by
    have h := op114_pd_digit_mod (gstNavigationConstant s u) 1 1 (by omega)
    have h1 := hrows 1 (by omega)
    rw [h] at h1
    unfold gstDigitS at h1
    synHyp h1 ~ (3 ^ (1 + 1))
    rw [hp9] at h1
    synHyp h1 ~ (gstNavigationConstant s u % 9)
    rw [← h9] at h1
    exact h1
  have hmem : GSTHypothesisKill.head9 u = 1 ∨ GSTHypothesisKill.head9 u = 4 := by
    have hhm := GSTHypothesisKill.head9_mod3 u
    omega
  obtain ⟨h, hpi⟩ | ⟨h, hpi⟩ | ⟨h, hpi⟩ | ⟨h, hpi⟩ | ⟨h, hpi⟩ | ⟨h, hpi⟩ :=
    GSTHypothesisKill.ghost_pin u hfree hg
  · exact Or.inl hpi
  · exact absurd h (by omega)
  · exact Or.inr hpi
  · exact absurd h (by omega)
  · exact absurd h (by omega)
  · exact absurd h (by omega)

/-- **THE TOWER-CANDIDATE WALL, `ResidualGhostCompression` AS AN EXPLICIT ARGUMENT.**  Under the
repository hypothesis `H : ResidualGhostCompression` (GSTWorldtraceMahlerRelativePrecision.lean L57) every
Cantorian exponent `K > 500` at sheet `σ ≥ 2` has its three-free core in one of two classes mod 3^1000. -/
theorem op114_pd_tower_wall_ghost (H : GSTWorldtraceMahler.ResidualGhostCompression) (K sigma u : Nat)
    (hK : 500 < K) (hKu : K = 3 ^ sigma * u) (hu : ¬ 3 ∣ u) (hs : 2 ≤ sigma)
    (hC : GSTClimbInfiniteFamily.CantorianPower K) :
    u % 3 ^ 1000 = GSTHypothesisKill.pi1000Head1 ∨ u % 3 ^ 1000 = GSTHypothesisKill.pi1000Head4 := by
  have hg : GSTGhostRay.GhostRay u := H K sigma u hK hKu hu hC
  exact op114_pd_ghost_pin_two u hu hg sigma hs (op114_pd_tower_wall_rows K sigma u hKu hC sigma (Nat.le_refl sigma))

/-- **THE TOWER-CANDIDATE WALL UNDER THE HAPPY CLIMB.**  With the repository hypothesis
`four_power_happy_climb` (GSTInfiniteFourPowerNavigation.lean L141) as an explicit argument the wall is
empty: no exponent `K ≥ 8` is Cantorian (hypothesis_faces L100 + the_hypothesis_of_climb L132). -/
theorem op114_pd_tower_wall_climb (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb)
    (K : Nat) (hK : 8 ≤ K) : ¬ GSTClimbInfiniteFamily.CantorianPower K := fun hC =>
  (GSTHypothesisKill.hypothesis_faces.1.mp (GSTHypothesisKill.the_hypothesis_of_climb hClimb)) ⟨K, hK, hC⟩

/-! ## 7. Kernel audit -/

#print axioms op114_pd_nav_of_eq
#print axioms op114_pd_omega_cut_word_eq_navigation
#print axioms op114_pd_tower_c_eq_navigation
#print axioms op114_pd_direct_lteCoeff_eq_tower
#print axioms op114_pd_nine_le_pow3
#print axioms op114_pd_cut_diagonal
#print axioms op114_pd_one_add_pow
#print axioms op114_pd_digit_add_pow
#print axioms op114_pd_prefix_law
#print axioms op114_pd_rows_stable
#print axioms op114_pd_digit_mod
#print axioms op114_pd_free_lift
#print axioms op114_pd_forbidden
#print axioms op114_pd_decimation
#print axioms op114_pd_lifts_die
#print axioms op114_pd_exactly_two_lifts
#print axioms op114_pd_free_class
#print axioms op114_pd_freeB_iff
#print axioms op114_pd_class_mem
#print axioms op114_pd_classes_0
#print axioms op114_pd_classes_1
#print axioms op114_pd_classes_2
#print axioms op114_pd_classes_3
#print axioms op114_pd_filter_two_of_three
#print axioms op114_pd_lifts_length
#print axioms op114_pd_lifts_mem
#print axioms op114_pd_lift_inj
#print axioms op114_pd_nodup_filter
#print axioms op114_pd_nodup_flatMap
#print axioms op114_pd_sum_map_const
#print axioms op114_pd_length_eq_of_mem
#print axioms op114_pd_nodup_map_of_inj
#print axioms op114_pd_surv_mem
#print axioms op114_pd_surv_length
#print axioms op114_pd_surv_nodup
#print axioms op114_pd_classes_count
#print axioms op114_pd_rows_stabilise
#print axioms op114_pd_rows_stabilise_digit
#print axioms op114_pd_free_stabilises
#print axioms op114_pd_decimation_levels
#print axioms op114_pd_rows_mod27
#print axioms op114_pd_ghost_rows_one
#print axioms op114_pd_power_low_digit
#print axioms op114_pd_cantorian_iff_free
#print axioms op114_pd_cantorian_digit
#print axioms op114_pd_tower_wall_unconditional
#print axioms op114_pd_three_pow_mul
#print axioms op114_pd_three_pow_dvd
#print axioms op114_pd_three_free_unique
#print axioms op114_pd_tower_wall_classes
#print axioms op114_pd_tower_wall_rows
#print axioms op114_pd_tower_wall_mod27
#print axioms op114_pd_head9_eq_navigation
#print axioms op114_pd_ghost_pin_two
#print axioms op114_pd_tower_wall_ghost
#print axioms op114_pd_tower_wall_climb
#print axioms op114_pd_digit_lt
#print axioms op114_pd_pow3_pos
#print axioms op114_pd_one_lt_pow3
#print axioms op114_pd_surv_succ

end SynCheck
