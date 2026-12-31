-- Operation 114, seat SZ1 (wave 19): THE RESIDUAL FACE OF THE TARGET -- ONE CHAIN OF EQUIVALENCES AMONG THE OPEN
-- STATEMENTS OF THIS WAVE, IN THE REPOSITORY'S OWN VOCABULARY.
--   (T)  sz1Target             every 4^K, K ≥ 5, owns a ternary digit two above row 0
--   (R)  GSTResidualOmegaTermination   (ErdosTernary2.lean L7058; the repository's statement with its two hypotheses)
--   (U)  my9URT                no residual Ω orbit (s,k,m ≥ 1, 3 ∤ m) is complete-bad      (MY9)
--   (I)  sz1Infinity           Boss's INFINITY, Ω form, for every residual chart              (MY9's my9INFINITY)
--   (D)  sz1Descent            the least-shadow terminal witness                              (MY31)
--   (G)  sz1TritOne            QW4's trit-one branch  ΩBad s 1 (3u+1) → ΩBad (s+1) 1 u        (= REGEN)
--   (H)  GSTInfiniteFourPowerNavigation.four_power_happy_climb
--   (F)  GSTFourPowerDirectExistence.FourPowerDirectExistence
--   (TF) GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF  (the repository's terminal input)
-- plus the pieces S = my9SheetZero (sheet-zero piece), C = my9ChartedTarget (charted piece),
-- W = my9ChildWitnessAll (child witnesses).
-- THE PROVED CHAIN (every arrow below is a theorem of this file; nothing else is claimed):
--   T ⟺ ¬CantorianPower on K ≥ 5 ⟺ S ∧ C (master)          TF ⟺ T          H → F → T
--   I ⟺ U → R, U → C, U → (Π-stability exclusion)          R → W → C, R → G   (W is NOT an extra hypothesis)
--   U ⟺ R ∧ (closed origins carry no bad orbit)            D ⟺ T
--   S ∧ R → T  (two independent routes) ; under R the target ⟺ its sheet-zero piece K ≡ 1 (mod 3).
-- THE TARGET IS NOT PROVED: the sheet-zero piece S is paid by nothing here, and R, U, H, F, TF are open.
-- Repository mathematics only: ErdosTernary2.lean, GSTFourPowerDirectExistenceFromHappy, and the kernel-checked law
-- modules S4, PA, PY, QW4, PZ, MX3, MX1, MY7, MY9, MY31.  Nothing is baked into a definition.
-- Every theorem carries a `-- LABEL:` line: RESTATEMENT (of which theorem) or NEW (which modules it combines).
-- Tactics: exact, apply, refine, intro, obtain, rcases, rintro, cases, by_cases, rw, omega, `by decide` on closed
-- numerals (≤ 4^7).  No sorry / admit / axiom / native_decide / set_option.  Harness: operation-114/wave-19/SZ1.
import ErdosTernary2
import S4OdometerCutLaw
import PADivisionAForcingLaw
import PYResidualFaceLaw
import QW4RegenerationLaw
import PZOmegaDescentLaw
import MX3BadSpaceFixedPointLaw
import MX1ParadoxMirrorOmegaLaw
import MY7PiTransformLaw
import MY9InfinityLaw
import MY31RoofDescentLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower pow4_mod3)

/-! ## §0 The statements, in the repository's vocabulary -/

/-- **(T) THE TARGET**: every `4^K` with `K ≥ 5` has a ternary digit two (above row zero). -/
def sz1Target : Prop := ∀ K : Nat, 5 ≤ K → ∃ p : Nat, 1 ≤ p ∧ digit3 (4 ^ K) p = 2

/-- (T) in MY9's ledger form: no exponent `K ≥ 5` is a `CantorianPower`. -/
def sz1NoCantorian : Prop := ∀ K : Nat, 5 ≤ K → ¬ CantorianPower K

/-- **(I) BOSS'S INFINITY**, Ω form (DIR:38-39), for every residual chart. -/
def sz1Infinity : Prop := ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → my9INFINITY s k m

/-- **(D) THE DESCENT SELECTOR'S SURVIVING BRANCH** (MY31): on every least eternal shadow, a witnessed terminal
digit two. -/
def sz1Descent : Prop := ∀ m : Nat, my31LeastShadow m → my31Terminal m

/-- (D') Boss's three-way selector (AS:35-39). -/
def sz1Selector : Prop := ∀ m : Nat, my31LeastShadow m → my31Cut m ∨ my31Descent m ∨ my31Terminal m

/-- **(G) THE TRIT-ONE BRANCH** in orbit form: a bad orbit at `(s,1,3u+1)` descends to a bad orbit at `(s+1,1,u)`. -/
def sz1TritOne : Prop := ∀ s u : Nat, 1 ≤ s → 1 ≤ u →
  GSTOmegaInfiniteBadTrace s 1 (3 * u + 1) → GSTOmegaInfiniteBadTrace (s + 1) 1 u

/-- (G) in QW4's form: the right side of `op114_qw4_regen_iff_trit_one_branch` (the child witness kills the orbit). -/
def sz1TritOneWitness : Prop := ∀ s u : Nat, 1 ≤ s → 1 ≤ u →
  GSTNavigationWitness (gstNavigationConstant (s + 1) (3 * u + 1)) → ¬ GSTOmegaInfiniteBadTrace s 1 (3 * u + 1)

/-- **REGEN**, QW4's regeneration proposition (the left side of `op114_qw4_regen_iff_trit_one_branch`), verbatim. -/
def sz1REGEN : Prop :=
  ∀ s u, 1 ≤ s → 1 ≤ u →
    GSTSeededBadTraceS 0 ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 +
      GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s + 1) u) →
    GSTOmegaInfiniteBadTrace (s + 1) 1 u

/-- **P38's STEP** (P38:376-406): every residual orbit meets its active mirror-fixed sector. -/
def sz1P38 : Prop := ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
  ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j

/-- **Π-STABILITY EXCLUSION**: no canonical residual state lies in MY7's Π-stable core of the bad space. -/
def sz1PiStableExcluded : Prop := ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
  ¬ my7Stable (4 ^ (3 ^ s)) (gstOmega s k m 0)

/-- **Π-FORCING ON THE ACTUAL EXPONENT** (Boss's move 8, MY7 T6): the forced CREATE-or-SURVIVE at the chart's cut
row, read as the repository's digit statement. -/
def sz1PiForcing : Prop := ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
  gstDigitS (4 ^ (3 ^ s * (1 + 3 ^ k * m))) (s + k + 1) = 2

/-- The `k = 1` stratum of residual termination (PY's level-one form of the infinite-support bridge). -/
def sz1LevelOne : Prop := ∀ s m : Nat, 1 ≤ s → 1 ≤ m → m % 3 ≠ 0 →
  GSTNavigationWitness (gstNavigationConstant (s + 1) m) → ¬ GSTOmegaInfiniteBadTrace s 1 m

/-- The part of `my9URT` that the repository's termination law does not quantify over: CLOSED origins. -/
def sz1ClosedBad : Prop := ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
  GSTOriginClosed s k (m % 3) → ¬ GSTOmegaInfiniteBadTrace s k m

/-- The other part: residual orbits whose child carries NO Navigation witness. -/
def sz1UnwitnessedBad : Prop := ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
  ¬ GSTNavigationWitness (gstNavigationConstant (s + k) m) → ¬ GSTOmegaInfiniteBadTrace s k m

/-! ## §1 Dictionary: the wave's vocabularies for the same objects -/

/-- `my9URT` IS "no residual orbit is complete-bad", in MX3's vocabulary `GSTOmegaInfiniteBadTrace`.
LABEL: NEW (identification, definitional). -/
theorem sz1_urt_iff_not_bad_all :
    my9URT ↔ ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOmegaInfiniteBadTrace s k m :=
  Iff.rfl

/-- QW4's `ΩBad` IS MX3's infinite bad space on the canonical state.
LABEL: RESTATEMENT of `mx3_omega_bad_iff_space` (MX3 T8). -/
theorem sz1_bad_iff_space (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔ mx3BadSpace (4 ^ (3 ^ s)) (gstOmega s k m 0) :=
  mx3_omega_bad_iff_space s k m

/-- The stream bad space `B₀` (MX3) IS the repository's `GSTCompleteBadTrace` from the NULL carry.
LABEL: RESTATEMENT of `mx3_seed_zero_iff_complete` (MX3 T10). -/
theorem sz1_stream_iff_complete (X : Nat) : GSTSeededAffineBadTrace 0 X ↔ GSTCompleteBadTrace X :=
  mx3_seed_zero_iff_complete X

/-- A Navigation witness IS the negation of a complete bad trace (ErdosTernary2.lean L5127).
LABEL: RESTATEMENT. -/
theorem sz1_witness_iff_not_complete (R : Nat) : GSTNavigationWitness R ↔ ¬ GSTCompleteBadTrace R :=
  gstNavigationWitness_iff_not_badTrace R

/-- MY7's Π-stable core lies inside the bad space (`my7MirrorPow 0 w = w`).  LABEL: RESTATEMENT of
`my7_stable_subset` (MY7 T4). -/
theorem sz1_pi_stable_to_bad (A : Nat) (w : GSTOmegaState) (h : my7Stable A w) : mx3BadSpace A w := h 0

/-- The exact three-condition form of the core.  LABEL: RESTATEMENT of `my7_stable_iff_three` (MY7 T4). -/
theorem sz1_pi_stable_iff_three (A : Nat) (w : GSTOmegaState) :
    my7Stable A w ↔
      (mx3BadSpace A w ∧ mx3BadSpace A (pbMirrorCell w) ∧ mx3BadSpace A (pbMirrorCell (pbMirrorCell w))) :=
  my7_stable_iff_three A w

/-- **Π-STABILITY IS NOT A SYMMETRY OF THE BAD SPACE**: a decidable state of the bad space whose mirror leaves it.
LABEL: RESTATEMENT of `my7_mirror_not_invariant` (MY7 T2). -/
theorem sz1_pi_not_invariant : mx3BadSpace 4 my7w0 ∧ ¬ mx3BadSpace 4 (pbMirrorCell my7w0) :=
  my7_mirror_not_invariant

/-- A state of the bad space need not be Π-stable.  LABEL: RESTATEMENT of `my7_w0_not_stable` (MY7 T4). -/
theorem sz1_bad_not_pi_stable : mx3BadSpace 4 my7w0 ∧ ¬ my7Stable 4 my7w0 := my7_w0_not_stable

/-! ## §2 The target (T): its forms -/

/-- Row zero of a power of four is the digit one, never two.  LABEL: NEW (GSTClimbInfiniteFamily `pow4_mod3`). -/
theorem sz1_row_zero (K : Nat) : digit3 (4 ^ K) 0 = 1 := by
  show 4 ^ K / 3 ^ 0 % 3 = 1
  rw [Nat.pow_zero, Nat.div_one, pow4_mod3 K]

/-- `gstDigit` and `digit3` are the same digit.  LABEL: NEW (definitional). -/
theorem sz1_gstDigit_eq_digit3 (R p : Nat) : gstDigit R p = digit3 R p := rfl

/-- **(T) IS THE FAILURE OF `CantorianPower` ON `K ≥ 5`** (MY9's ledger form; MY31's `my31Terminal` form).
LABEL: NEW bridge (PA `op114_pa_exists_digit_two_of_not_cantorian` × `GSTClimbInfiniteFamily.CantorianPower`). -/
theorem sz1_target_iff_not_cantorian : sz1Target ↔ sz1NoCantorian :=
  ⟨fun h K hK hC => by
    obtain ⟨p, hp, hd⟩ := h K hK
    exact hC p hp hd,
   fun h K hK => op114_pa_exists_digit_two_of_not_cantorian K (h K hK)⟩

/-- **(T) FOR `K ≥ 5` IS (T) FOR `K ≥ 8`**: the exponents 5, 6, 7 are decided by the kernel.
LABEL: NEW bridge (monolith `hasTernaryTwo_of_digit`, `has_two_imp_not_no_two`, `no_two_false_digit_witness`). -/
theorem sz1_target_iff_no_two_eight :
    sz1Target ↔ (∀ K : Nat, 8 ≤ K → noTernaryTwo (4 ^ K) = false) := by
  constructor
  · intro h K hK
    obtain ⟨p, _, hd⟩ := h K (by omega)
    exact has_two_imp_not_no_two (4 ^ K) (hasTernaryTwo_of_digit (4 ^ K) p hd)
  · intro h K hK
    by_cases hK8 : 8 ≤ K
    · obtain ⟨p, hp⟩ := no_two_false_digit_witness (4 ^ K) (h K hK8)
      by_cases hp0 : p = 0
      · subst hp0
        have h1 : gstDigit (4 ^ K) 0 = 1 := sz1_row_zero K
        rw [h1] at hp
        exact absurd hp (by decide)
      · exact ⟨p, by omega, hp⟩
    · rcases (by omega : K = 5 ∨ K = 6 ∨ K = 7) with rfl | rfl | rfl
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩

/-- **THE TERMINAL INPUT (TF) IS THE TARGET.**  The repository's terminal identity
`erdos_even_conjecture_iff_tailF` (L18425) is stated from eight onward; the exponents 5, 6, 7 are decided.
LABEL: NEW bridge (monolith `erdos_even_conjecture_iff_tailF` × `sz1_target_iff_no_two_eight`). -/
theorem sz1_tailF_iff_target :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ↔ sz1Target :=
  ⟨fun h => sz1_target_iff_no_two_eight.2 (erdos_even_conjecture_iff_tailF.mpr h),
   fun h => erdos_even_conjecture_iff_tailF.mp (sz1_target_iff_no_two_eight.1 h)⟩

/-! ## §3 The climb (H) and the direct existence (F) -/

/-- **(F) → (T)**: a common two at a row `≥ 1` is a digit two of `4^K`; the exception `K = 7` is decided.
LABEL: NEW bridge (`GSTFourPowerDirectExistence.CommonTwo` × kernel decide). -/
theorem sz1_direct_to_target (hF : GSTFourPowerDirectExistence.FourPowerDirectExistence) : sz1Target := by
  intro K hK
  by_cases hK7 : K = 7
  · subst hK7
    exact ⟨2, by decide, by decide⟩
  · obtain ⟨p, hp, hd, _⟩ := hF K hK hK7
    exact ⟨p, hp, hd⟩

/-- **(H) → (F)**: the repository's own theorem from the climb primitive to the direct common-two statement.
LABEL: RESTATEMENT of `GSTFourPowerDirectExistenceFromHappy.fourPowerDirectExistence_closed`. -/
theorem sz1_climb_to_direct (hH : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    GSTFourPowerDirectExistence.FourPowerDirectExistence :=
  GSTFourPowerDirectExistenceFromHappy.fourPowerDirectExistence_closed hH

/-- **(H) → (T)**.  LABEL: NEW (composition of the two theorems above). -/
theorem sz1_climb_to_target (hH : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : sz1Target :=
  sz1_direct_to_target (sz1_climb_to_direct hH)

/-! ## §4 INFINITY (I), unconditional termination (U), termination (R), P38 -/

/-- **(I) ⟺ (U)**: Boss's INFINITY for every residual chart is exactly unconditional residual termination.
LABEL: RESTATEMENT of `my9_infinity_all_iff_URT` (MY9 T6). -/
theorem sz1_infinity_iff_urt : sz1Infinity ↔ my9URT := my9_infinity_all_iff_URT

/-- **(U) → (R)**.  LABEL: RESTATEMENT of `my9_URT_implies_termination` (MY9 T6). -/
theorem sz1_urt_to_termination : my9URT → GSTResidualOmegaTermination := my9_URT_implies_termination

/-- **(U) → C**: the charted piece follows from unconditional termination (PA forcing law 2).
LABEL: RESTATEMENT of `my9_URT_implies_no_cantorian_residual` (MY9 T6). -/
theorem sz1_urt_to_charted : my9URT → my9ChartedTarget := my9_URT_implies_no_cantorian_residual

/-- **P38's STEP ⟺ "NOT COMPLETE-BAD"** (one chart): the step the argument takes from the paradox/mirror law is
equivalent to its conclusion.  LABEL: RESTATEMENT of `my9_p38_step_iff_conclusion` (MY9 T5 / MX1). -/
theorem sz1_p38_step_iff_not_bad (s k m : Nat) (hs : 1 ≤ s) :
    (∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) ↔
      ¬ GSTOmegaInfiniteBadTrace s k m :=
  my9_p38_step_iff_conclusion s k m hs

/-- P38's PREMISE is the negation of P38's step: the argument assumes exactly what it needs.  LABEL: RESTATEMENT of
`my9_p38_premise_iff_not_step` (MY9 T5). -/
theorem sz1_p38_premise_iff_not_step (s k m : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace s k m ↔
      ¬ ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j :=
  my9_p38_premise_iff_not_step s k m hs

/-- **(P38) ⟺ (I)**: the Paradox–Mirror Ω∞ route, for every residual chart, is Boss's INFINITY.
LABEL: NEW bridge (MX1 `mx1_meets_fixed_sector_iff_not_bad` × MX3 exit law, through MY9's family equivalence). -/
theorem sz1_p38_iff_infinity : sz1P38 ↔ sz1Infinity :=
  ⟨fun h s k m hs hk hm hm3 => (my9_infinity_iff_meets_fixed_sector s k m hs).2 (h s k m hs hk hm hm3),
   fun h s k m hs hk hm hm3 => (my9_infinity_iff_meets_fixed_sector s k m hs).1 (h s k m hs hk hm hm3)⟩

/-- **THE STREAM-FORM INFINITY IS FALSE.**  The reading "∩_λ A_λ(4^K) = ∅ for every `K ≥ 5`" in the stream bad
space `B₀` fails at `K = 7` (`4^7 ∈ B₀` although `4^7` is not quiet).  LABEL: RESTATEMENT of
`my9_stream_infinity_fails_at_seven` (MY9 T8). -/
theorem sz1_stream_infinity_is_false : ¬ (∀ K : Nat, 5 ≤ K → my9STREAMINFINITY (4 ^ K)) :=
  fun h => my9_stream_infinity_fails_at_seven (h 7 (by decide))

/-! ## §5 The trit-one branch (G) is REGEN -/

/-- **(G) IN ORBIT FORM ⟺ (G) IN WITNESS FORM.**  By QW4-F the orbit at `(s+1,1,u)` is bad iff the child
`Nav (s+1, 3u+1)` has no witness; so "bad descends to bad" is the contrapositive of "witness kills the orbit".
LABEL: NEW bridge (QW4 `op114_qw4_omega_next_iff_no_child_witness`). -/
theorem sz1_trit_one_iff_witness_form : sz1TritOne ↔ sz1TritOneWitness := by
  constructor
  · intro h s u hs hu hw hbad
    exact (op114_qw4_omega_next_iff_no_child_witness s u hs).1 (h s u hs hu hbad) hw
  · intro h s u hs hu hbad
    apply (op114_qw4_omega_next_iff_no_child_witness s u hs).2
    intro hw
    exact h s u hs hu hw hbad

/-- **REGEN ⟺ (G).**  MY26's identification, as a theorem in both directions.
LABEL: NEW bridge (QW4 `op114_qw4_regen_iff_trit_one_branch` × `sz1_trit_one_iff_witness_form`). -/
theorem sz1_regen_iff_trit_one : sz1REGEN ↔ sz1TritOne :=
  Iff.trans op114_qw4_regen_iff_trit_one_branch (Iff.symm sz1_trit_one_iff_witness_form)

/-! ## §6 Termination (R) pays the child witnesses; the exact difference between (U) and (R) -/

/-- **TERMINATION PAYS EVERY CHILD WITNESS.**  The second hypothesis of `GSTResidualOmegaTermination` is not an
independent assumption: residual termination gives the Navigation lift (L7066), and the repository's witness theorem
(L6013, strong induction on the core) hands a Navigation witness to every residual child `Nav (s+k, m)`.
LABEL: NEW bridge (monolith L7066 × L6013). -/
theorem sz1_termination_to_child_witness (hT : GSTResidualOmegaTermination) : my9ChildWitnessAll :=
  fun s k m hs hk hm hm3 _ =>
    gst_navigation_witness_all_of_residual (gst_residual_navigation_lift_of_omega_termination hT)
      (s + k) m (by omega) hm hm3 (Or.inl (by omega))

/-- **(R) → C**: the charted piece follows from residual termination ALONE (MY9's theorem needs the child witnesses;
the theorem above supplies them).  LABEL: NEW (monolith × `my9_charged_target_of_termination`). -/
theorem sz1_charted_of_termination (hT : GSTResidualOmegaTermination) : my9ChartedTarget :=
  my9_charged_target_of_termination hT (sz1_termination_to_child_witness hT)

/-- **(U) IS (R) PLUS THE CLOSED ORIGINS.**  Unconditional residual termination is exactly the repository's
termination law together with "no closed residual origin carries a bad orbit": the unwitnessed-child instances are
vacuous under (R) by the theorem above.  LABEL: NEW (exact difference; logic × `sz1_termination_to_child_witness`). -/
theorem sz1_urt_iff_termination_and_closed : my9URT ↔ GSTResidualOmegaTermination ∧ sz1ClosedBad := by
  constructor
  · intro h
    exact ⟨sz1_urt_to_termination h, fun s k m hs hk hm hm3 _ => h s k m hs hk hm hm3⟩
  · rintro ⟨hT, hC⟩ s k m hs hk hm hm3
    by_cases hc : GSTOriginClosed s k (m % 3)
    · exact hC s k m hs hk hm hm3 hc
    · exact hT s k m hs hk hm hm3 hc (sz1_termination_to_child_witness hT s k m hs hk hm hm3 hc)

/-- The raw split of (U) into the three kinds of residual origin (closed; open and witnessed; open and unwitnessed).
LABEL: NEW (logic). -/
theorem sz1_urt_iff_termination_and_rest :
    my9URT ↔ GSTResidualOmegaTermination ∧ sz1ClosedBad ∧ sz1UnwitnessedBad := by
  constructor
  · intro h
    exact ⟨sz1_urt_to_termination h, fun s k m hs hk hm hm3 _ => h s k m hs hk hm hm3,
      fun s k m hs hk hm hm3 _ => h s k m hs hk hm hm3⟩
  · rintro ⟨hT, hC, hU⟩ s k m hs hk hm hm3
    by_cases hc : GSTOriginClosed s k (m % 3)
    · exact hC s k m hs hk hm hm3 hc
    · by_cases hw : GSTNavigationWitness (gstNavigationConstant (s + k) m)
      · exact hT s k m hs hk hm hm3 hc hw
      · exact hU s k m hs hk hm hm3 hw

/-- **(R) → (G)**: residual termination implies the trit-one branch (the `k = 1` origins are never closed).
LABEL: NEW bridge (QW4 `op114_qw4_regen_of_termination` × `sz1_regen_iff_trit_one`). -/
theorem sz1_termination_to_trit_one (hT : GSTResidualOmegaTermination) : sz1TritOne :=
  sz1_regen_iff_trit_one.1 (op114_qw4_regen_of_termination hT)

/-- **(R) → the `k = 1` stratum**: at `k = 1` the origin is never closed, so termination needs only the child
witness, which is its own hypothesis.  LABEL: NEW bridge (QW4 `op114_qw4_origin_not_closed_k_one`). -/
theorem sz1_level_one_of_termination (hT : GSTResidualOmegaTermination) : sz1LevelOne :=
  fun s m hs hm hm3 hw => hT s 1 m hs (by omega) hm hm3 (op114_qw4_origin_not_closed_k_one s m) hw

/-- The `k = 1` stratum contains the trit-one branch: (G) is ONE HALF of the `k = 1` part of (R) (the trit-two
half is not implied by (G)).  LABEL: NEW (inclusion). -/
theorem sz1_level_one_to_trit_one (h : sz1LevelOne) : sz1TritOneWitness :=
  fun s u hs hu hw => h s (3 * u + 1) hs (by omega) (by omega) hw

/-- PY's level-one form of the infinite-support bridge IS the `k = 1` stratum.
LABEL: RESTATEMENT of `op114_py_bridge_iff_termination_level_one` (PY-7). -/
theorem sz1_bridge_iff_level_one : GSTCanonicalResidualInfiniteSupportBridgeS ↔ sz1LevelOne :=
  op114_py_bridge_iff_termination_level_one

/-- (R) → the bridge.  LABEL: RESTATEMENT of `op114_py_bridge_of_termination` (PY-8). -/
theorem sz1_termination_to_bridge (hT : GSTResidualOmegaTermination) :
    GSTCanonicalResidualInfiniteSupportBridgeS :=
  op114_py_bridge_of_termination hT

/-- PY's boundary form of termination.  LABEL: RESTATEMENT of `op114_py_termination_iff_boundary` (PY-6). -/
theorem sz1_termination_iff_boundary : GSTResidualOmegaTermination ↔
    ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      GSTResidualBoundary s k (m % 3) →
      GSTNavigationWitness (gstNavigationConstant (s + k) m) → ¬ GSTOmegaInfiniteBadTrace s k m :=
  op114_py_termination_iff_boundary

/-! ## §7 The descent selector (D) -/

/-- **(D) ⟺ (T)**: on the least eternal shadow the cut and the descent are refuted (MY31), so the selector's
surviving branch IS the target.  LABEL: RESTATEMENT of `my31_least_shadow_selector_reduces_to_terminal` (MY31 T6),
through `sz1_target_iff_not_cantorian`. -/
theorem sz1_descent_iff_target : sz1Descent ↔ sz1Target :=
  Iff.trans (Iff.symm my31_least_shadow_selector_reduces_to_terminal) (Iff.symm sz1_target_iff_not_cantorian)

/-- **THE THREE-WAY SELECTOR ⟺ (T)**.  LABEL: RESTATEMENT of `my31_selector_iff_target` (MY31 T6). -/
theorem sz1_selector_iff_target : sz1Selector ↔ sz1Target :=
  Iff.trans my31_selector_iff_target (Iff.symm sz1_target_iff_not_cantorian)

/-- Bridge A is closed: the least eternal shadow has no cut.  LABEL: RESTATEMENT of `my31_least_shadow_no_cut`. -/
theorem sz1_least_shadow_no_cut (m : Nat) (h : my31LeastShadow m) : ¬ my31Cut m := my31_least_shadow_no_cut m h

/-- **UNDER (R) A COUNTEREXAMPLE IS A SHEET-ZERO EXPONENT.**  If the least eternal shadow `m` were divisible by
three it would carry a residual chart (MY9); its origin is not closed (a closed origin forces a digit two, MY9),
its child is witnessed (termination pays it), and the chart descent (MY31) gives False.
LABEL: NEW (MY9 `my9_chart_of_cantorian` × MY31 `my31_chart_descent_of_termination` × §5). -/
theorem sz1_least_shadow_not_divisible_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ m : Nat, my31LeastShadow m → ¬ 3 ∣ m := by
  intro m hm h3
  obtain ⟨s, k, u, hs, hk, hu, hu3, hEq⟩ := my9_chart_of_cantorian m hm.1 h3 hm.2.1
  have hCm : CantorianPower m := hm.2.1
  rw [hEq] at hCm
  have hnc : ¬ GSTOriginClosed s k (u % 3) :=
    fun hc => my9_not_cantorian_of_closed s k u hs hu hu3 hc hCm
  have hW : GSTNavigationWitness (gstNavigationConstant (s + k) u) :=
    sz1_termination_to_child_witness hT s k u hs hk hu hu3 hnc
  exact my31_chart_descent_of_termination m s k u hm hs hk hu hu3 hEq hT hW

/-! ## §8 The master theorem: the target is sheet-zero ∧ charted; and the sheet-zero piece -/

/-- **THE MASTER THEOREM.**  "Every `4^K` with `K ≥ 5` has a ternary digit two" ⟺ sheet-zero piece ∧ charted
piece.  LABEL: RESTATEMENT of `my9_target_iff_sheet_zero_and_charged` (MY9 T7) through `sz1_target_iff_not_cantorian`. -/
theorem op114_sz1_master : sz1Target ↔ my9SheetZero ∧ my9ChartedTarget :=
  sz1_target_iff_not_cantorian.trans my9_target_iff_sheet_zero_and_charged

/-- The sheet-zero piece reduces to the classes `K ≡ 1 (mod 3)` (the PA gate row forbids `K ≡ 2`).
LABEL: RESTATEMENT of `my9_sheet_zero_iff` (MY9 T7). -/
theorem sz1_sheet_zero_iff_trit_one_class :
    my9SheetZero ↔ (∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K) :=
  my9_sheet_zero_iff

/-- **(U) ∧ S → (T)**: unconditional termination plus the sheet-zero piece give the target.
LABEL: NEW (composition). -/
theorem sz1_target_of_urt_sheet_zero (h : my9URT) (hS : my9SheetZero) : sz1Target :=
  op114_sz1_master.2 ⟨hS, sz1_urt_to_charted h⟩

/-- **(R) ∧ S → (T), ROUTE 1** (MY9's ledger with the child witnesses paid by termination).
LABEL: NEW (composition of §5 with the master theorem). -/
theorem sz1_target_of_sheet_zero_termination (hS : my9SheetZero) (hT : GSTResidualOmegaTermination) : sz1Target :=
  op114_sz1_master.2 ⟨hS, sz1_charted_of_termination hT⟩

/-- The sheet-zero piece gives PY's row primitive (every 3-free core `> 500` with `core % 9 ∈ {1,4}` owns a digit
two).  LABEL: NEW bridge (PY `op114_py_row_primitive_of_not_cantorian`). -/
theorem sz1_row_primitive_of_sheet_zero (hS : my9SheetZero) :
    GSTTailFFourthDimension.tailF_row_primitive :=
  op114_py_row_primitive_of_not_cantorian (fun core h500 hfree _ => hS core (by omega) hfree)

/-- **(R) ∧ S → (T), ROUTE 2** (the repository's terminal input: PY-3 gives tailF from the row primitive and
termination; the terminal identity gives the target).  No child witness, no chart, no Ω orbit is used.
LABEL: NEW bridge (PY `op114_py_tailF_of_row_and_termination` × `sz1_tailF_iff_target`). -/
theorem sz1_target_of_sheet_zero_termination_via_tailF (hS : my9SheetZero)
    (hT : GSTResidualOmegaTermination) : sz1Target :=
  sz1_tailF_iff_target.1 (op114_py_tailF_of_row_and_termination (sz1_row_primitive_of_sheet_zero hS) hT)

/-- **UNDER (R) THE TARGET IS ITS SHEET-ZERO PIECE**: modulo residual termination, "every `K ≥ 5`" reduces to
"`K ≡ 1 (mod 3)`".  LABEL: NEW (composition). -/
theorem sz1_target_iff_trit_one_class_of_termination (hT : GSTResidualOmegaTermination) :
    sz1Target ↔ (∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K) :=
  ⟨fun h K hK _ hC => sz1_target_iff_not_cantorian.1 h K hK hC,
   fun h => sz1_target_of_sheet_zero_termination (sz1_sheet_zero_iff_trit_one_class.2 h) hT⟩

/-- **MODULO (U) THE TARGET IS THE SHEET-ZERO PIECE** (the exact conjunction form of the reduction).
LABEL: NEW (logic × the master theorem). -/
theorem sz1_target_iff_urt_sheet_zero :
    (sz1Target ∧ my9URT) ↔ (my9SheetZero ∧ my9URT) :=
  ⟨fun h => ⟨(op114_sz1_master.1 h.1).1, h.2⟩, fun h => ⟨sz1_target_of_urt_sheet_zero h.2 h.1, h.2⟩⟩

/-- The all-ones chain: an unconditional instance of (I) under (R).  LABEL: RESTATEMENT of
`my9_infinity_ones_chain_of_termination` (MY9 T6, QW4 × PZ). -/
theorem sz1_infinity_ones_chain_of_termination (hT : GSTResidualOmegaTermination) :
    ∀ t s : Nat, 1 ≤ s → my9INFINITY s 1 (op114_pz_ones (t + 1)) :=
  my9_infinity_ones_chain_of_termination hT

/-! ## §9 Π-stability and Π-forcing -/

/-- **(U) → THE Π-STABILITY EXCLUSION**: the Π-stable core lies in the bad space, so a non-bad canonical orbit is
not Π-stable.  LABEL: NEW (MY7 `my7_stable_subset` × MX3 `mx3_omega_bad_iff_space`). -/
theorem sz1_pi_stable_excluded_of_not_bad (s k m : Nat) (h : ¬ GSTOmegaInfiniteBadTrace s k m) :
    ¬ my7Stable (4 ^ (3 ^ s)) (gstOmega s k m 0) :=
  fun hSt => h ((sz1_bad_iff_space s k m).2 (sz1_pi_stable_to_bad _ _ hSt))

/-- The exclusion for every residual chart follows from (U).  LABEL: NEW (composition). -/
theorem sz1_urt_to_pi_stable_excluded (h : my9URT) : sz1PiStableExcluded :=
  fun s k m hs hk hm hm3 => sz1_pi_stable_excluded_of_not_bad s k m (h s k m hs hk hm hm3)

/-- The exclusion on the open origins follows from (R) alone (the child witness is paid by termination).
LABEL: NEW (§6 × the theorem above). -/
theorem sz1_termination_to_pi_stable_excluded_open (hT : GSTResidualOmegaTermination) :
    ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
      ¬ my7Stable (4 ^ (3 ^ s)) (gstOmega s k m 0) :=
  fun s k m hs hk hm hm3 hnc =>
    sz1_pi_stable_excluded_of_not_bad s k m
      (hT s k m hs hk hm hm3 hnc (sz1_termination_to_child_witness hT s k m hs hk hm hm3 hnc))

/-- **THE Π-FORCING ROUTE PAYS THE CHARTED PIECE**: a digit two at the chart's cut row `s+k+1` is a digit two
above row zero.  (The converse is not a theorem: (U) places the Happy cell anywhere on the orbit.)
LABEL: NEW (`GSTClimbInfiniteFamily.CantorianPower` × `gstDigitS` = `digit3`). -/
theorem sz1_pi_forcing_to_charted (h : sz1PiForcing) : my9ChartedTarget := by
  intro s k m hs hk hm hm3 hC
  have hd := h s k m hs hk hm hm3
  exact hC (s + k + 1) (by omega) hd

/-! ## §10 The residual face as one typed object, and the consolidated obstruction -/

/-- **THE RESIDUAL FACE**: one field per proved arrow (each field a theorem of this file). -/
structure ResidualFace : Prop where
  /-- (T) ⟺ failure of `CantorianPower` on `K ≥ 5` -/
  target_iff_not_cantorian : sz1Target ↔ sz1NoCantorian
  /-- (T) ⟺ sheet-zero piece ∧ charted piece -/
  master : sz1Target ↔ my9SheetZero ∧ my9ChartedTarget
  /-- the sheet-zero piece ⟺ the classes `K ≡ 1 (mod 3)` -/
  sheet_zero_iff_trit_one_class : my9SheetZero ↔ (∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K)
  /-- (TF) ⟺ (T) -/
  tailF_iff_target : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ↔ sz1Target
  /-- (H) → (F) -/
  climb_to_direct : GSTInfiniteFourPowerNavigation.four_power_happy_climb →
    GSTFourPowerDirectExistence.FourPowerDirectExistence
  /-- (F) → (T) -/
  direct_to_target : GSTFourPowerDirectExistence.FourPowerDirectExistence → sz1Target
  /-- (H) → (T) -/
  climb_to_target : GSTInfiniteFourPowerNavigation.four_power_happy_climb → sz1Target
  /-- (I) ⟺ (U) -/
  infinity_iff_urt : sz1Infinity ↔ my9URT
  /-- P38 ⟺ (I) -/
  p38_iff_infinity : sz1P38 ↔ sz1Infinity
  /-- the stream-form INFINITY for all `K ≥ 5` is false -/
  stream_infinity_is_false : ¬ (∀ K : Nat, 5 ≤ K → my9STREAMINFINITY (4 ^ K))
  /-- (U) → (R) -/
  urt_to_termination : my9URT → GSTResidualOmegaTermination
  /-- (U) → C -/
  urt_to_charted : my9URT → my9ChartedTarget
  /-- (U) ⟺ (R) ∧ "closed origins carry no bad orbit" -/
  urt_iff_termination_and_closed : my9URT ↔ GSTResidualOmegaTermination ∧ sz1ClosedBad
  /-- (R) → W: termination pays every child witness -/
  termination_to_child_witness : GSTResidualOmegaTermination → my9ChildWitnessAll
  /-- (R) → C -/
  termination_to_charted : GSTResidualOmegaTermination → my9ChartedTarget
  /-- (R) → (G) -/
  termination_to_trit_one : GSTResidualOmegaTermination → sz1TritOne
  /-- REGEN ⟺ (G) -/
  trit_one_iff_regen : sz1REGEN ↔ sz1TritOne
  /-- (R) → the `k = 1` stratum -/
  level_one_of_termination : GSTResidualOmegaTermination → sz1LevelOne
  /-- the `k = 1` stratum → the trit-one branch (witness form) -/
  level_one_to_trit_one : sz1LevelOne → sz1TritOneWitness
  /-- the infinite-support bridge ⟺ the `k = 1` stratum -/
  bridge_iff_level_one : GSTCanonicalResidualInfiniteSupportBridgeS ↔ sz1LevelOne
  /-- (D) ⟺ (T) -/
  descent_iff_target : sz1Descent ↔ sz1Target
  /-- the three-way selector ⟺ (T) -/
  selector_iff_target : sz1Selector ↔ sz1Target
  /-- under (R) every least eternal shadow has `3 ∤ m` -/
  least_shadow_not_divisible_of_termination :
    GSTResidualOmegaTermination → ∀ m : Nat, my31LeastShadow m → ¬ 3 ∣ m
  /-- (R) ∧ S → (T) -/
  target_of_sheet_zero_termination : my9SheetZero → GSTResidualOmegaTermination → sz1Target
  /-- under (R): (T) ⟺ its sheet-zero piece -/
  target_iff_trit_one_class_of_termination :
    GSTResidualOmegaTermination → (sz1Target ↔ ∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K)
  /-- (U) → the Π-stability exclusion -/
  urt_to_pi_stable_excluded : my9URT → sz1PiStableExcluded
  /-- (R) → the Π-stability exclusion on the open origins -/
  termination_to_pi_stable_excluded_open :
    GSTResidualOmegaTermination → ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      ¬ GSTOriginClosed s k (m % 3) → ¬ my7Stable (4 ^ (3 ^ s)) (gstOmega s k m 0)
  /-- (R) ∧ S → (T) through the repository's terminal input (PY-3 × the terminal identity) -/
  target_of_sheet_zero_termination_via_tailF : my9SheetZero → GSTResidualOmegaTermination → sz1Target
  /-- modulo (U) the target is the sheet-zero piece -/
  target_iff_urt_sheet_zero : (sz1Target ∧ my9URT) ↔ (my9SheetZero ∧ my9URT)
  /-- Π-stable ⟹ in the bad space -/
  pi_stable_to_bad : ∀ (A : Nat) (w : GSTOmegaState), my7Stable A w → mx3BadSpace A w
  /-- Π-stability is not a symmetry of the bad space -/
  pi_not_invariant : mx3BadSpace 4 my7w0 ∧ ¬ mx3BadSpace 4 (pbMirrorCell my7w0)
  /-- the Π-forcing route pays the charted piece -/
  pi_forcing_to_charted : sz1PiForcing → my9ChartedTarget

/-- **THE RESIDUAL FACE, AS ONE TYPED OBJECT**: every field is a theorem of this file.  LABEL: NEW (assembled object). -/
theorem op114_sz1_face : ResidualFace where
  target_iff_not_cantorian := sz1_target_iff_not_cantorian
  master := op114_sz1_master
  sheet_zero_iff_trit_one_class := sz1_sheet_zero_iff_trit_one_class
  tailF_iff_target := sz1_tailF_iff_target
  climb_to_direct := sz1_climb_to_direct
  direct_to_target := sz1_direct_to_target
  climb_to_target := sz1_climb_to_target
  infinity_iff_urt := sz1_infinity_iff_urt
  p38_iff_infinity := sz1_p38_iff_infinity
  stream_infinity_is_false := sz1_stream_infinity_is_false
  urt_to_termination := sz1_urt_to_termination
  urt_to_charted := sz1_urt_to_charted
  urt_iff_termination_and_closed := sz1_urt_iff_termination_and_closed
  termination_to_child_witness := sz1_termination_to_child_witness
  termination_to_charted := sz1_charted_of_termination
  termination_to_trit_one := sz1_termination_to_trit_one
  trit_one_iff_regen := sz1_regen_iff_trit_one
  level_one_of_termination := sz1_level_one_of_termination
  level_one_to_trit_one := sz1_level_one_to_trit_one
  bridge_iff_level_one := sz1_bridge_iff_level_one
  descent_iff_target := sz1_descent_iff_target
  selector_iff_target := sz1_selector_iff_target
  least_shadow_not_divisible_of_termination := sz1_least_shadow_not_divisible_of_termination
  target_of_sheet_zero_termination := fun hS hT => sz1_target_of_sheet_zero_termination hS hT
  target_iff_trit_one_class_of_termination := sz1_target_iff_trit_one_class_of_termination
  urt_to_pi_stable_excluded := sz1_urt_to_pi_stable_excluded
  termination_to_pi_stable_excluded_open := sz1_termination_to_pi_stable_excluded_open
  target_of_sheet_zero_termination_via_tailF := fun hS hT => sz1_target_of_sheet_zero_termination_via_tailF hS hT
  target_iff_urt_sheet_zero := sz1_target_iff_urt_sheet_zero
  pi_stable_to_bad := fun A w h => sz1_pi_stable_to_bad A w h
  pi_not_invariant := sz1_pi_not_invariant
  pi_forcing_to_charted := sz1_pi_forcing_to_charted

/-- **THE CONSOLIDATED OBSTRUCTION** (the exact, corrected form of "every Boss route reduces to U ∨ the sheet-zero
piece").  Read as four clauses.
(1) ORBIT CONTENT.  Every route of this wave whose statement lives on the residual Ω orbits is paid by unconditional
    residual termination (U): INFINITY and the Paradox–Mirror step are each EQUIVALENT to (U); REGEN and the
    Π-stability exclusion are IMPLIED by (U) -- indeed by the repository's termination (R) alone on the open origins.
    (U) itself is exactly (R) plus "no closed origin carries a bad orbit".
(2) CHARTED PIECE.  The charted piece C is paid by (U) and by (R) ALONE: the child witness, the second hypothesis of
    the repository's termination law, is a theorem of termination (L7066 × L6013), not an extra assumption.
(3) THE TARGET MODULO THE SHEET-ZERO PIECE.  (T) ⟺ S ∧ C, (D) ⟺ (T); so `S ∧ R → (T)` (two routes), `(U) ∧ S → (T)`,
    and under (R) the target is EQUIVALENT to its sheet-zero piece `K ≡ 1 (mod 3)`.  Under (R) a counterexample
    (a least eternal shadow) cannot be divisible by three.
(4) THE DISJUNCTION IS NOT AVAILABLE.  The true form is the CONJUNCTION `(U) ∧ S`: the sheet-zero piece alone pays
    nothing on the charted exponents, and the unconditional stream-form INFINITY "∩ = ∅ for all `K ≥ 5`" is FALSE
    (at `K = 7`).  No theorem of this file derives the sheet-zero piece from (U), (R), (G), (H), (F) or (TF).
LABEL: NEW (conjunction of the theorems above). -/
theorem op114_sz1_obstruction :
    -- (1) orbit content
    (sz1Infinity ↔ my9URT) ∧ (sz1P38 ↔ sz1Infinity) ∧
    (my9URT ↔ GSTResidualOmegaTermination ∧ sz1ClosedBad) ∧
    (GSTResidualOmegaTermination → sz1TritOne) ∧ (my9URT → sz1PiStableExcluded) ∧
    (GSTResidualOmegaTermination → ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      ¬ GSTOriginClosed s k (m % 3) → ¬ my7Stable (4 ^ (3 ^ s)) (gstOmega s k m 0)) ∧
    -- (2) the charted piece
    (my9URT → my9ChartedTarget) ∧ (GSTResidualOmegaTermination → my9ChartedTarget) ∧
    (GSTResidualOmegaTermination → my9ChildWitnessAll) ∧
    -- (3) the target modulo the sheet-zero piece
    (sz1Target ↔ my9SheetZero ∧ my9ChartedTarget) ∧ (sz1Descent ↔ sz1Target) ∧
    (my9SheetZero → GSTResidualOmegaTermination → sz1Target) ∧
    (my9URT → my9SheetZero → sz1Target) ∧
    (∀ (_hT : GSTResidualOmegaTermination),
      sz1Target ↔ (∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K)) ∧
    (GSTResidualOmegaTermination → ∀ m : Nat, my31LeastShadow m → ¬ 3 ∣ m) ∧
    -- (4) the disjunctive reading is not available
    ¬ (∀ K : Nat, 5 ≤ K → my9STREAMINFINITY (4 ^ K)) :=
  ⟨sz1_infinity_iff_urt, sz1_p38_iff_infinity, sz1_urt_iff_termination_and_closed,
   sz1_termination_to_trit_one, sz1_urt_to_pi_stable_excluded, sz1_termination_to_pi_stable_excluded_open,
   sz1_urt_to_charted, sz1_charted_of_termination, sz1_termination_to_child_witness,
   op114_sz1_master, sz1_descent_iff_target,
   fun hS hT => sz1_target_of_sheet_zero_termination hS hT, sz1_target_of_urt_sheet_zero,
   sz1_target_iff_trit_one_class_of_termination,
   sz1_least_shadow_not_divisible_of_termination,
   sz1_stream_infinity_is_false⟩

/-! ### NOT THEOREMS of this file (open; listed so that nothing is rounded up)
The following arrows are NOT proved here and are not implied by any law of the repository:
  (R) → (U)  [the closed origins];   (T) → (U), (T) → (R)  [PA forcing is one-way: quiet ⟹ bad orbit];
  (G) → (R)  [(G) is the trit-one half of the `k = 1` stratum];   (G) → (T), (G) → S;
  (U), (R), (G), (H), (F), (TF) → S  [the sheet-zero piece: no Ω orbit exists at `s = 0`];
  (H) → (R), (F) → (H), (T) → (H), (T) → (F)  [(F), (H) name rows and carries];
  (U) → Π-forcing  [(U) places the Happy cell anywhere on the orbit];
  "∩ A_λ(4^K) = ∅ for all `K ≥ 5`" in the stream bad space  [FALSE, `sz1_stream_infinity_is_false`].
The target (T) is open. -/

/-! ## Axiom audit (every public theorem) -/
#print axioms sz1_urt_iff_not_bad_all
#print axioms sz1_bad_iff_space
#print axioms sz1_stream_iff_complete
#print axioms sz1_witness_iff_not_complete
#print axioms sz1_pi_stable_to_bad
#print axioms sz1_pi_stable_iff_three
#print axioms sz1_pi_not_invariant
#print axioms sz1_bad_not_pi_stable
#print axioms sz1_row_zero
#print axioms sz1_gstDigit_eq_digit3
#print axioms sz1_target_iff_not_cantorian
#print axioms sz1_target_iff_no_two_eight
#print axioms sz1_tailF_iff_target
#print axioms sz1_direct_to_target
#print axioms sz1_climb_to_direct
#print axioms sz1_climb_to_target
#print axioms sz1_infinity_iff_urt
#print axioms sz1_urt_to_termination
#print axioms sz1_urt_to_charted
#print axioms sz1_p38_step_iff_not_bad
#print axioms sz1_p38_premise_iff_not_step
#print axioms sz1_p38_iff_infinity
#print axioms sz1_stream_infinity_is_false
#print axioms sz1_termination_to_child_witness
#print axioms sz1_charted_of_termination
#print axioms sz1_urt_iff_termination_and_closed
#print axioms sz1_urt_iff_termination_and_rest
#print axioms sz1_termination_to_trit_one
#print axioms sz1_level_one_of_termination
#print axioms sz1_level_one_to_trit_one
#print axioms sz1_bridge_iff_level_one
#print axioms sz1_termination_to_bridge
#print axioms sz1_termination_iff_boundary
#print axioms sz1_trit_one_iff_witness_form
#print axioms sz1_regen_iff_trit_one
#print axioms sz1_descent_iff_target
#print axioms sz1_selector_iff_target
#print axioms sz1_least_shadow_no_cut
#print axioms sz1_least_shadow_not_divisible_of_termination
#print axioms op114_sz1_master
#print axioms sz1_sheet_zero_iff_trit_one_class
#print axioms sz1_target_of_urt_sheet_zero
#print axioms sz1_target_of_sheet_zero_termination
#print axioms sz1_row_primitive_of_sheet_zero
#print axioms sz1_target_of_sheet_zero_termination_via_tailF
#print axioms sz1_target_iff_trit_one_class_of_termination
#print axioms sz1_target_iff_urt_sheet_zero
#print axioms sz1_infinity_ones_chain_of_termination
#print axioms sz1_pi_stable_excluded_of_not_bad
#print axioms sz1_urt_to_pi_stable_excluded
#print axioms sz1_termination_to_pi_stable_excluded_open
#print axioms sz1_pi_forcing_to_charted
#print axioms ResidualFace
#print axioms op114_sz1_face
#print axioms op114_sz1_obstruction
