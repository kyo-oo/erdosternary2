/-
T2ConsequencesLaw.lean — OPERATION 114, seat T2 (wave 20): THE CONSEQUENCES OF RESIDUAL TERMINATION — ONE
HYPOTHESIS IN PLACE OF MANY.  EVERY THEOREM OF THIS FILE IS CONDITIONAL ON RESIDUAL TERMINATION.

Status, stated plainly: the target of Operation 114 is NOT proved.  `GSTResidualOmegaTermination`
(ErdosTernary2.lean L7058) is an open statement of the repository — the monolith's former proof block
(L7347–L7459) is quarantined dead text — and nothing here proves it.

What this file does.  Many results of `ErdosTernary2.lean` and of the law files of this folder are conditional on
ONE OF the operation's open statements: the target `sz1Target`, the sheet-zero piece `my9SheetZero`, the charted
piece `my9ChartedTarget`, the child witnesses `my9ChildWitnessAll`, the terminal input
`four_power_omega_shadow_wave_tailF`, the infinite-support bridge, the row primitive, the repository's even
statement `∀ K ≥ 8, noTernaryTwo (4^K) = false`, or on residual termination TOGETHER with a child witness.  D4 and
SZ1 proved that residual termination alone pays the target (`d4_target_of_termination`), both ledger pieces and
every child witness.  So all of those hypotheses reduce to the single hypothesis `hT : GSTResidualOmegaTermination`.
Each theorem below is the residual-termination form of one conditional theorem of the repository: the conditional
theorem applied to `d4_target_of_termination hT`, `d4_sheet_zero_of_termination hT`, `sz1_charted_of_termination hT`,
`sz1_termination_to_child_witness hT` and `hT` itself.

The main line (repository mathematics only, every step a theorem of the clone):
  * THE CROWN of the monolith, fed from one hypothesis (§2): `erdos_ternary_2_universal_of_even_conjecture` takes
    the even statement and returns every `2^n` from nine onward; the even statement is `sz1Target` in the
    monolith's Boolean vocabulary (`sz1_target_iff_no_two_eight`); the target is `d4_target_of_termination hT`.
  * THE TERMINAL INPUT (§1): `four_power_omega_shadow_wave_tailF` IS the target (`sz1_tailF_iff_target`), so the
    second-observer input, the closed wave, the Ω-shadow wave and every input of the weakening chain follow from `hT`.
  * THE LEDGER (§3): `sz1Target ↔ my9SheetZero ∧ my9ChartedTarget`; both pieces and the child witnesses follow
    from `hT`, so no exponent `K ≥ 5` is a `CantorianPower`, in particular none of the sheet-zero shape
    `1 + 3^s (1 + 3^k m)`.
  * THE WITNESSES AND THE ORBITS (§4–§5): `hT` pays every child witness, hence every residual parent Navigation
    Constant has a digit two, no open residual origin carries a complete-bad Ω∞ orbit, every boundary chart has a
    first Happy cell, and REGEN / the trit-one branch / the infinite-support bridge follow from `hT`.
  * The descent selector, the row primitive and the second route to the terminal input (§6), and one conjunction
    collecting the content (§7).  The repunit reduction and the survive form follow through a wider import
    closure (§8).

NOT PAID BY `hT` (and not claimed): `my9URT` (= termination PLUS "no closed origin carries a bad orbit"; SZ1's
exact difference), the full Π-stability exclusion `sz1PiStableExcluded`, Π-forcing, the climb
`four_power_happy_climb` and the direct existence `FourPowerDirectExistence` (SZ1: (T) → (H), (T) → (F) are not
theorems), the tower primitive (needs PY's window).  The stream-form INFINITY for all `K ≥ 5` is FALSE (MY9).
Every theorem carries a `LABEL:` line naming the conditional theorem it reduces to one hypothesis.
No sorry / admit / axiom / native_decide / set_option.
-/
import ErdosTernary2
import D4LevelZeroDescentLaw
import SZ1ResidualFaceLaw
import MY9InfinityLaw
import PYResidualFaceLaw
import MX3BadSpaceFixedPointLaw
import MY31RoofDescentLaw
import BX1RepunitReductionLaw
import MY37NamedOnceLaw

open GSTCanonicalSevenAxisBridge (digit3)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## §1 The terminal input and the weakening chain — every input of the Ω-shadow wave follows from `hT` -/

/-- **THE TERMINAL INPUT IS PAID BY `hT`.**  The repository's second-observer input, the fixed point of the
terminal identity, is the target (`sz1_tailF_iff_target`), and the target is `d4_target_of_termination hT`.
LABEL: NEW (residual-termination form of the right side of `sz1_tailF_iff_target` in SZ1ResidualFaceLaw.lean /
of `erdos_even_conjecture_iff_tailF` in ErdosTernary2.lean). -/
theorem op114_t2_tailF (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  sz1_tailF_iff_target.2 (d4_target_of_termination hT)

/-- **THE CLOSED WAVE**, conditional on residual termination: the campaign's closed zero-input statement (every
shadow exponent from eight onward owns its digit two).  LABEL: NEW (residual-termination form of
`four_power_omega_shadow_wave_closed_of_tailF` in ErdosTernary2.lean). -/
theorem op114_t2_shadow_wave_closed (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed :=
  four_power_omega_shadow_wave_closed_of_tailF (op114_t2_tailF hT)

/-- **THE Ω-SHADOW WAVE**, conditional on residual termination.  LABEL: NEW (residual-termination form of
`four_power_omega_shadow_wave_of_tailF` in ErdosTernary2.lean). -/
theorem op114_t2_shadow_wave (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave :=
  four_power_omega_shadow_wave_of_tailF (op114_t2_tailF hT)

/-- The third weakening (second-sheet form) follows from `hT`: the closed-wave receipt read backwards.
LABEL: NEW (residual-termination form of the input `hTail3` of `erdos_ternary_2_universal_tail3` in
ErdosTernary2.lean, through `four_power_omega_shadow_wave_closed_iff_tail3`). -/
theorem op114_t2_tail3 (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail3 :=
  four_power_omega_shadow_wave_closed_iff_tail3.mp (op114_t2_shadow_wave_closed hT)

/-- The fifth weakening follows from `hT`.  LABEL: NEW (residual-termination form of the input `hTail4` of
`erdos_ternary_2_universal_tail4` in ErdosTernary2.lean, through
`four_power_omega_shadow_wave_closed_iff_tail4`). -/
theorem op114_t2_tail4 (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail4 :=
  four_power_omega_shadow_wave_closed_iff_tail4.mp (op114_t2_shadow_wave_closed hT)

/-- The sixth weakening follows from `hT`.  LABEL: NEW (residual-termination form of the input `hTail5` of
`erdos_ternary_2_universal_tail5` in ErdosTernary2.lean, through
`four_power_omega_shadow_wave_closed_iff_tail5`). -/
theorem op114_t2_tail5 (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail5 :=
  four_power_omega_shadow_wave_closed_iff_tail5.mp (op114_t2_shadow_wave_closed hT)

/-- The observer form follows from `hT`.  LABEL: NEW (residual-termination form of the input `hTailE` of
`erdos_ternary_2_universal_tailE` in ErdosTernary2.lean, through
`four_power_omega_shadow_wave_closed_iff_tailE`). -/
theorem op114_t2_tailE (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailE :=
  four_power_omega_shadow_wave_closed_iff_tailE.mp (op114_t2_shadow_wave_closed hT)

/-! ## §2 The target in the monolith's vocabularies — and the crown, conditional on residual termination -/

/-- **THE EVEN STATEMENT**, conditional on residual termination: every `4 ^ K` from eight onward fails
`noTernaryTwo`.  SZ1's Boolean form of the target, whose `sz1Target` hypothesis is paid by
`d4_target_of_termination hT`.  LABEL: NEW (residual-termination form of `sz1_target_iff_no_two_eight` in
SZ1ResidualFaceLaw.lean / of `erdos_even_conjecture_of_tailF` in ErdosTernary2.lean). -/
theorem op114_t2_even_conjecture (hT : GSTResidualOmegaTermination) :
    ∀ K : Nat, 8 ≤ K → noTernaryTwo (4 ^ K) = false :=
  sz1_target_iff_no_two_eight.1 (d4_target_of_termination hT)

/-- **THE CROWN, CONDITIONAL ON RESIDUAL TERMINATION.**  Every `2 ^ n` from nine onward fails `noTernaryTwo` —
odd and even exponents alike.  The monolith's `erdos_ternary_2_universal_of_even_conjecture` fed the even
statement of the theorem above.  LABEL: NEW (residual-termination form of
`erdos_ternary_2_universal_of_even_conjecture` in ErdosTernary2.lean). -/
theorem op114_t2_ternary_two_universal (hT : GSTResidualOmegaTermination) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false :=
  erdos_ternary_2_universal_of_even_conjecture (op114_t2_even_conjecture hT)

/-- The crown with the digit written out, conditional on residual termination: for every `n ≥ 9` some position
`p` of `2 ^ n` carries the ternary digit two (the monolith's witness extraction).  LABEL: NEW (composition of
`no_two_false_digit_witness` in ErdosTernary2.lean with `op114_t2_ternary_two_universal`). -/
theorem op114_t2_ternary_two_universal_digit (hT : GSTResidualOmegaTermination) :
    ∀ n : Nat, 9 ≤ n → ∃ p : Nat, 2 ^ n / 3 ^ p % 3 = 2 := by
  intro n hn
  obtain ⟨p, hp⟩ := no_two_false_digit_witness (2 ^ n) (op114_t2_ternary_two_universal hT n hn)
  exact ⟨p, hp⟩

/-- The crown in the `hasTernaryTwo` vocabulary of the monolith's final theorem, conditional on residual
termination.  LABEL: NEW (composition of `hasTernaryTwo_of_digit` in ErdosTernary2.lean with the theorem above). -/
theorem op114_t2_ternary_two_universal_has_two (hT : GSTResidualOmegaTermination) :
    ∀ n : Nat, 9 ≤ n → hasTernaryTwo (2 ^ n) = true := by
  intro n hn
  obtain ⟨p, hp⟩ := op114_t2_ternary_two_universal_digit hT n hn
  exact hasTernaryTwo_of_digit (2 ^ n) p hp

/-- The even statement in the `hasTernaryTwo` vocabulary: the monolith's Ω-route even theorem with its shadow
input paid by residual termination (through §1).  LABEL: NEW (residual-termination form of
`erdos_ternary_2_even_universal_omega` in ErdosTernary2.lean). -/
theorem op114_t2_even_has_two (hT : GSTResidualOmegaTermination) : ∀ a : Nat, 5 ≤ a → hasTernaryTwo (4 ^ a) = true :=
  erdos_ternary_2_even_universal_omega (op114_t2_shadow_wave hT)

/-- **THE FULL COVERAGE FORM**, conditional on residual termination: from the closed wave, every exponent from
eight onward owns its digit two — shadow or not.  LABEL: NEW (residual-termination form of
`omega_shadow_kill_all_of_closed` in ErdosTernary2.lean). -/
theorem op114_t2_kill_all (hT : GSTResidualOmegaTermination) : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 4 ^ K / 3 ^ p % 3 = 2 :=
  omega_shadow_kill_all_of_closed (op114_t2_shadow_wave_closed hT)

/-- **THE INFINITE-CONTROLLER CHOKEHOLD**, conditional on residual termination: for every exponent from nine
onward the infinite GST-V2 control graph shows the ternary two in its column `(1 + n % 2, n / 2)`.
LABEL: NEW (residual-termination form of `infinite_controller_ternary_two_chokehold` in ErdosTernary2.lean). -/
theorem op114_t2_controller_chokehold (hT : GSTResidualOmegaTermination) : ∀ n : Nat, 9 ≤ n → ∃ p : Nat,
    (GSTGraphV2InfiniteControl.graph (1 + n % 2) (n / 2) p).seven.digit = 2 :=
  infinite_controller_ternary_two_chokehold (op114_t2_tailF hT)

/-! ## §3 Cantorian powers — residual termination pays both ledger pieces and the child witnesses -/

/-- **RESIDUAL TERMINATION PAYS EVERY CHILD WITNESS**: the second hypothesis of the repository's termination law
is a theorem of `hT`.  LABEL: NEW (residual-termination form of `sz1_termination_to_child_witness` in
SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_child_witness_all (hT : GSTResidualOmegaTermination) : my9ChildWitnessAll :=
  sz1_termination_to_child_witness hT

/-- **RESIDUAL TERMINATION PAYS THE SHEET-ZERO PIECE**: no Cantorian exponent `K ≥ 5` outside the multiples of
three.  LABEL: NEW (residual-termination form of `d4_sheet_zero_of_termination` in D4LevelZeroDescentLaw.lean). -/
theorem op114_t2_sheet_zero (hT : GSTResidualOmegaTermination) : my9SheetZero :=
  d4_sheet_zero_of_termination hT

/-- **RESIDUAL TERMINATION PAYS THE CHARTED PIECE**: no Cantorian power at a residual exponent
`3^s (1 + 3^k m)`, `s, k, m ≥ 1`, `3 ∤ m`.  LABEL: NEW (residual-termination form of
`sz1_charted_of_termination` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_charted (hT : GSTResidualOmegaTermination) : my9ChartedTarget :=
  sz1_charted_of_termination hT

/-- **NO CANTORIAN EXPONENT**, conditional on residual termination: no `K ≥ 5` is a `CantorianPower` — SZ1's
ledger form of the target.  LABEL: NEW (residual-termination form of the right side of
`sz1_target_iff_not_cantorian` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_no_cantorian (hT : GSTResidualOmegaTermination) : sz1NoCantorian :=
  sz1_target_iff_not_cantorian.1 (d4_target_of_termination hT)

/-- The same, written out.  MY9's ledger needs three inputs — the sheet-zero piece, residual termination and the
child witnesses — and `hT` pays all three.  LABEL: NEW (residual-termination form of
`my9_target_of_sheet_zero_termination_witness` in MY9InfinityLaw.lean). -/
theorem op114_t2_not_cantorian_all (hT : GSTResidualOmegaTermination) : ∀ K : Nat, 5 ≤ K → ¬ CantorianPower K :=
  my9_target_of_sheet_zero_termination_witness (op114_t2_sheet_zero hT) hT (op114_t2_child_witness_all hT)

/-- **THE MASTER LEDGER UNDER `hT`**: the target is sheet-zero ∧ charted, and both follow from `hT`.
LABEL: NEW (residual-termination form of `d4_both_pieces_of_termination` in D4LevelZeroDescentLaw.lean, through
`op114_sz1_master` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_both_pieces (hT : GSTResidualOmegaTermination) : my9SheetZero ∧ my9ChartedTarget :=
  op114_sz1_master.1 (d4_target_of_termination hT)

/-- The sheet-zero piece on its trit-one classes, conditional on residual termination: no Cantorian exponent
`K ≥ 5` with `K % 3 = 1`.  LABEL: NEW (residual-termination form of `sz1_sheet_zero_iff_trit_one_class` in
SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_sheet_zero_trit_one_class (hT : GSTResidualOmegaTermination) :
    ∀ K : Nat, 5 ≤ K → K % 3 = 1 → ¬ CantorianPower K :=
  sz1_sheet_zero_iff_trit_one_class.1 (op114_t2_sheet_zero hT)

/-- The trit-one sheet-zero exponents `1 + 3^s (1 + 3^k m)` of the residual charts are not Cantorian, conditional
on residual termination.  LABEL: NEW (residual-termination form of `d4_trit_one_sheet_of_termination` in
D4LevelZeroDescentLaw.lean). -/
theorem op114_t2_trit_one_sheet (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ¬ CantorianPower (1 + 3 ^ s * (1 + 3 ^ k * m)) :=
  d4_trit_one_sheet_of_termination hT

/-- No Cantorian power sits at an all-ones residual exponent `3^s (1 + 3 (1 + 3 + … + 3^t))`, conditional on
residual termination.  LABEL: NEW (residual-termination form of `my9_no_cantorian_ones_chain_of_termination` in
MY9InfinityLaw.lean). -/
theorem op114_t2_no_cantorian_ones_chain (hT : GSTResidualOmegaTermination) : ∀ t s : Nat, 1 ≤ s →
    ¬ CantorianPower (3 ^ s * (1 + 3 * op114_pz_ones (t + 1))) :=
  my9_no_cantorian_ones_chain_of_termination hT

/-! ## §4 Navigation witnesses — residual termination pays every parent and every child -/

/-- **THE RESIDUAL NAVIGATION LIFT**, conditional on residual termination: the monolith's lift (L7066).
LABEL: NEW (residual-termination form of `gst_residual_navigation_lift_of_omega_termination` in
ErdosTernary2.lean). -/
theorem op114_t2_navigation_lift (hT : GSTResidualOmegaTermination) : GSTResidualNavigationLift :=
  gst_residual_navigation_lift_of_omega_termination hT

/-- **EVERY RESIDUAL NAVIGATION CONSTANT IS WITNESSED**, conditional on residual termination: `Nav s b`
(`s ≥ 1`, `b ≥ 1`, `3 ∤ b`, not the unit origin) has a Happy Gate — the monolith's witness theorem (L6013) fed
the lift above.  LABEL: NEW (residual-termination form of `gst_navigation_witness_all_of_residual` in
ErdosTernary2.lean). -/
theorem op114_t2_residual_witness_all (hT : GSTResidualOmegaTermination) : ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 →
    (2 ≤ s ∨ 1 < b) → GSTNavigationWitness (gstNavigationConstant s b) :=
  gst_navigation_witness_all_of_residual (op114_t2_navigation_lift hT)

/-- **EVERY RESIDUAL PARENT IS WITNESSED**, conditional on residual termination — open origins through the
termination law, closed origins through the repository's closed-origin witness.  LABEL: NEW
(residual-termination form of `d4_parent_witness_of_termination` in D4LevelZeroDescentLaw.lean). -/
theorem op114_t2_parent_witness_all (hT : GSTResidualOmegaTermination) : ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) :=
  d4_parent_witness_of_termination hT

/-- **EVERY RESIDUAL PARENT CARRIES A DIGIT TWO**, conditional on residual termination — PY's forced parent two
with its two further hypotheses paid (the origin is allowed to be closed, the child witness is paid by `hT`).
LABEL: NEW (residual-termination form of `op114_py_termination_forces_parent_two` in PYResidualFaceLaw.lean,
through `d4_parent_witness_of_termination`). -/
theorem op114_t2_parent_digit_two (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ∃ i : Nat, gstDigit (gstNavigationConstant s (1 + 3 ^ k * m)) i = 2 := by
  intro s k m hs hk hm hm3
  obtain ⟨j, hj, _⟩ := op114_t2_parent_witness_all hT s k m hs hk hm hm3
  exact ⟨j, hj⟩

/-- **THE U-DESCENT FORM ON THE OPEN ORIGINS**, conditional on residual termination: PY's reading of residual
termination — along every residual orbit with a child witness the parent word has a cell that is not bad at or
beyond the cut row `k` — with the child witness paid by `hT`.  LABEL: NEW (residual-termination form of
`op114_py_termination_iff_u_descent` in PYResidualFaceLaw.lean). -/
theorem op114_t2_u_descent_open (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    ∃ j : Nat, ¬ GSTBadPairS (gstCarry (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j))
      (gstDigit (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j)) :=
  fun s k m hs hk hm hm3 hnc =>
    (op114_py_termination_iff_u_descent.mp hT) s k m hs hk hm hm3 hnc
      (op114_t2_child_witness_all hT s k m hs hk hm hm3 hnc)

/-! ## §5 Ω∞ orbits — no open residual origin is complete-bad; Happy cells; REGEN — all from `hT` -/

/-- **NO OPEN RESIDUAL ORBIT IS COMPLETE-BAD.**  The repository's termination law with its child-witness
hypothesis paid by `hT` itself: for every residual chart `(s, k, m)` whose origin is not closed, the canonical
Ω∞ orbit is not a bad trace.  LABEL: NEW (residual-termination form of `GSTResidualOmegaTermination` in
ErdosTernary2.lean with the child witness paid by `sz1_termination_to_child_witness`). -/
theorem op114_t2_no_bad_open_origin (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) → ¬ GSTOmegaInfiniteBadTrace s k m :=
  fun s k m hs hk hm hm3 hnc =>
    hT s k m hs hk hm hm3 hnc (op114_t2_child_witness_all hT s k m hs hk hm hm3 hnc)

/-- The `k = 1` stratum, conditional on residual termination: at `k = 1` the origin is never closed, so the
child witness is the only hypothesis.  LABEL: NEW (residual-termination form of `sz1_level_one_of_termination`
in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_level_one_not_bad (hT : GSTResidualOmegaTermination) : ∀ s m : Nat, 1 ≤ s → 1 ≤ m → m % 3 ≠ 0 →
    GSTNavigationWitness (gstNavigationConstant (s + 1) m) → ¬ GSTOmegaInfiniteBadTrace s 1 m :=
  sz1_level_one_of_termination hT

/-- **THE INFINITE-SUPPORT BRIDGE**, conditional on residual termination: a bad `k = 1` orbit with a witnessed
child forces infinite ternary support.  LABEL: NEW (residual-termination form of `sz1_termination_to_bridge` /
`op114_py_bridge_of_termination` in SZ1ResidualFaceLaw.lean / PYResidualFaceLaw.lean). -/
theorem op114_t2_bridge (hT : GSTResidualOmegaTermination) : GSTCanonicalResidualInfiniteSupportBridgeS :=
  sz1_termination_to_bridge hT

/-- **THE TRIT-ONE BRANCH**, conditional on residual termination: a bad orbit at `(s, 1, 3u+1)` descends to a
bad orbit at `(s+1, 1, u)`.  LABEL: NEW (residual-termination form of `sz1_termination_to_trit_one` in
SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_trit_one (hT : GSTResidualOmegaTermination) : ∀ s u : Nat, 1 ≤ s → 1 ≤ u →
    GSTOmegaInfiniteBadTrace s 1 (3 * u + 1) → GSTOmegaInfiniteBadTrace (s + 1) 1 u :=
  sz1_termination_to_trit_one hT

/-- **REGEN**, QW4's regeneration proposition, conditional on residual termination.  LABEL: NEW
(residual-termination form of `sz1_regen_iff_trit_one` in SZ1ResidualFaceLaw.lean /
`op114_qw4_regen_of_termination` in QW4RegenerationLaw.lean). -/
theorem op114_t2_regen (hT : GSTResidualOmegaTermination) : sz1REGEN :=
  sz1_regen_iff_trit_one.2 (op114_t2_trit_one hT)

/-- **EVERY BOUNDARY CHART HAS A FIRST HAPPY CELL**, conditional on residual termination: MX3's exit law under
`hT`, with the child witness paid (a boundary origin is never closed, PY).  LABEL: NEW (residual-termination form
of `mx3_termination_exit` in MX3BadSpaceFixedPointLaw.lean). -/
theorem op114_t2_termination_exit (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → GSTResidualBoundary s k (m % 3) →
    ∃ p, mx3FirstHappyAt (4 ^ (3 ^ s)) (gstOmega s k m 0) p :=
  fun s k m hs hk hm hm3 hb =>
    mx3_termination_exit hT s k m hs hk hm hm3 hb
      (op114_t2_child_witness_all hT s k m hs hk hm hm3 (op114_py_not_closed_of_boundary s k (m % 3) hb))

/-- **BOSS'S INFINITY ON EVERY OPEN RESIDUAL CHART**, conditional on residual termination: the intersection of
the counterexample's family is empty for every chart whose origin is not closed.  LABEL: NEW
(residual-termination form of `my9_infinity_of_termination` in MY9InfinityLaw.lean). -/
theorem op114_t2_infinity_open (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) → my9INFINITY s k m :=
  fun s k m hs hk hm hm3 hnc =>
    my9_infinity_of_termination hT s k m hs hk hm hm3 hnc
      (op114_t2_child_witness_all hT s k m hs hk hm hm3 hnc)

/-- Boss's INFINITY on the all-ones chain `(s, 1, 1 + 3 + … + 3^t)` at every level `s ≥ 1`, conditional on
residual termination.  LABEL: NEW (residual-termination form of `my9_infinity_ones_chain_of_termination` in
MY9InfinityLaw.lean). -/
theorem op114_t2_infinity_ones_chain (hT : GSTResidualOmegaTermination) :
    ∀ t s : Nat, 1 ≤ s → my9INFINITY s 1 (op114_pz_ones (t + 1)) :=
  my9_infinity_ones_chain_of_termination hT

/-- **THE Π-STABILITY EXCLUSION ON THE OPEN ORIGINS**, conditional on residual termination: no canonical
residual state of an open chart lies in MY7's Π-stable core of the bad space.  LABEL: NEW (residual-termination
form of `sz1_termination_to_pi_stable_excluded_open` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_pi_stable_excluded_open (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) → ¬ my7Stable (4 ^ (3 ^ s)) (gstOmega s k m 0) :=
  sz1_termination_to_pi_stable_excluded_open hT

/-! ## §6 The descent selector, the row primitive, and the second route to the terminal input -/

/-- **THE DESCENT SELECTOR'S SURVIVING BRANCH**, conditional on residual termination: on every least eternal
shadow, a witnessed terminal digit two.  LABEL: NEW (residual-termination form of the left side of
`sz1_descent_iff_target` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_descent (hT : GSTResidualOmegaTermination) : sz1Descent :=
  sz1_descent_iff_target.2 (d4_target_of_termination hT)

/-- The same with the digit written out, conditional on residual termination.  LABEL: NEW (residual-termination
form of `my31Terminal` on least eternal shadows, i.e. of `sz1Descent` unfolded, through
`sz1_descent_iff_target`). -/
theorem op114_t2_descent_digit (hT : GSTResidualOmegaTermination) :
    ∀ m : Nat, my31LeastShadow m → ∃ p : Nat, 1 ≤ p ∧ digit3 (4 ^ m) p = 2 :=
  op114_t2_descent hT

/-- **Boss's THREE-WAY SELECTOR**, conditional on residual termination: on every least eternal shadow one of
cut / descent / terminal holds.  LABEL: NEW (residual-termination form of the left side of
`sz1_selector_iff_target` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_selector (hT : GSTResidualOmegaTermination) : sz1Selector :=
  sz1_selector_iff_target.2 (d4_target_of_termination hT)

/-- Under residual termination no least eternal shadow is divisible by three.  LABEL: NEW (residual-termination
form of `sz1_least_shadow_not_divisible_of_termination` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_least_shadow_not_divisible (hT : GSTResidualOmegaTermination) :
    ∀ m : Nat, my31LeastShadow m → ¬ 3 ∣ m :=
  sz1_least_shadow_not_divisible_of_termination hT

/-- **THE ROW PRIMITIVE**, conditional on residual termination: every 3-free core above 500 with
`core % 9 ∈ {1, 4}` owns a digit two (the tailF package's row primitive), paid by the sheet-zero piece.
LABEL: NEW (residual-termination form of `sz1_row_primitive_of_sheet_zero` in SZ1ResidualFaceLaw.lean). -/
theorem op114_t2_row_primitive (hT : GSTResidualOmegaTermination) :
    GSTTailFFourthDimension.tailF_row_primitive :=
  sz1_row_primitive_of_sheet_zero (op114_t2_sheet_zero hT)

/-- **ROUTE 2 TO THE TERMINAL INPUT**, conditional on residual termination: PY's composition of the row
primitive and residual termination — no child witness, no chart, no Ω orbit.  LABEL: NEW (residual-termination
form of `op114_py_tailF_of_row_and_termination` in PYResidualFaceLaw.lean). -/
theorem op114_t2_tailF_via_row (hT : GSTResidualOmegaTermination) :
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF :=
  op114_py_tailF_of_row_and_termination (op114_t2_row_primitive hT) hT

/-! ## §7 One hypothesis pays the whole list -/

/-- **ONE HYPOTHESIS, THE WHOLE LIST.**  Residual termination alone yields: the crown (`2 ^ n`, `n ≥ 9`), no
Cantorian exponent `K ≥ 5`, both ledger pieces, every child witness, the terminal input, the closed wave, the
residual Navigation lift, the infinite-support bridge, the trit-one branch, REGEN, the descent selector's surviving
branch, the three-way selector, the row primitive, no complete-bad orbit on an open residual origin, a witness on
every residual parent, and `3 ∤ m` for every least eternal shadow `m`.  LABEL: NEW (conjunction of the theorems
of §1–§6). -/
theorem op114_t2_one_hypothesis_pays (hT : GSTResidualOmegaTermination) :
    (∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false) ∧
    (∀ K : Nat, 5 ≤ K → ¬ CantorianPower K) ∧
    my9SheetZero ∧ my9ChartedTarget ∧ my9ChildWitnessAll ∧
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF ∧
    GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed ∧
    GSTResidualNavigationLift ∧ GSTCanonicalResidualInfiniteSupportBridgeS ∧ sz1TritOne ∧ sz1REGEN ∧
    sz1Descent ∧ sz1Selector ∧ GSTTailFFourthDimension.tailF_row_primitive ∧
    (∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
      ¬ GSTOmegaInfiniteBadTrace s k m) ∧
    (∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
      GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m))) ∧
    (∀ m : Nat, my31LeastShadow m → ¬ 3 ∣ m) :=
  ⟨op114_t2_ternary_two_universal hT, op114_t2_not_cantorian_all hT, op114_t2_sheet_zero hT,
    op114_t2_charted hT, op114_t2_child_witness_all hT, op114_t2_tailF hT, op114_t2_shadow_wave_closed hT,
    op114_t2_navigation_lift hT, op114_t2_bridge hT, op114_t2_trit_one hT, op114_t2_regen hT,
    op114_t2_descent hT, op114_t2_selector hT, op114_t2_row_primitive hT, op114_t2_no_bad_open_origin hT,
    op114_t2_parent_witness_all hT, op114_t2_least_shadow_not_divisible hT⟩

/-! ## §8 Results imported through a wider closure (BX1, MY37)
(These two law files import more law files than §1–§7 need; this section and its two imports may be dropped
without touching the rest of the file.) -/

/-- **(A)**, conditional on residual termination — every repunit-shaped number `Z_m` (`m ≥ 1`) has a ternary
digit two.  LABEL: NEW (residual-termination form of `op114_bx1_sz1_target_iff` ×
`op114_bx1_target_iff_A_and_B` in BX1RepunitReductionLaw.lean). -/
theorem op114_t2_bx1_A (hT : GSTResidualOmegaTermination) : op114_bx1_A :=
  (op114_bx1_target_iff_A_and_B).1 (op114_bx1_sz1_target_iff.1 (d4_target_of_termination hT)) |>.1

/-- **(B)**, conditional on residual termination — every `4 * Z_m` (`m ≥ 2`) has a ternary digit two.
LABEL: NEW (residual-termination form of `op114_bx1_sz1_target_iff` × `op114_bx1_target_iff_A_and_B` in
BX1RepunitReductionLaw.lean). -/
theorem op114_t2_bx1_B (hT : GSTResidualOmegaTermination) : op114_bx1_B :=
  (op114_bx1_target_iff_A_and_B).1 (op114_bx1_sz1_target_iff.1 (d4_target_of_termination hT)) |>.2

/-- **(A) IN THE LANGUAGE OF THE TREES**, conditional on residual termination: every `Z_m` (`m ≥ 1`) leaves the
(A)-tree at some finite level.  LABEL: NEW (residual-termination form of `op114_bx1_A_iff_leaves_tree` in
BX1RepunitReductionLaw.lean). -/
theorem op114_t2_bx1_A_leaves (hT : GSTResidualOmegaTermination) :
    ∀ m, 1 ≤ m → ∃ r, ¬ sz2QuietBelow (op114_bx1_Z m) r :=
  op114_bx1_A_iff_leaves_tree.mp (op114_t2_bx1_A hT)

/-- **(B) IN THE LANGUAGE OF THE TREES**, conditional on residual termination: every `4 * Z_m` (`m ≥ 2`) leaves
the (B)-tree at some finite level.  LABEL: NEW (residual-termination form of `op114_bx1_B_iff_leaves_tree` in
BX1RepunitReductionLaw.lean). -/
theorem op114_t2_bx1_B_leaves (hT : GSTResidualOmegaTermination) :
    ∀ m, 2 ≤ m → ∃ r, ¬ sz2QuietBelow (4 * op114_bx1_Z m) r :=
  op114_bx1_B_iff_leaves_tree.mp (op114_t2_bx1_B hT)

/-- **THE RESIDUAL FACE IN SURVIVE FORM**, conditional on residual termination: every open residual orbit with
its child witnessed (the witness is paid by `hT`) has a SURVIVE cell — a genuine digit two with carry `0` or `3`
of the genuine parent.  LABEL: NEW (residual-termination form of
`op114_my37_residual_termination_iff_survive_row` in MY37NamedOnceLaw.lean). -/
theorem op114_t2_survive_row (hT : GSTResidualOmegaTermination) : ∀ s k m : Nat, 1 ≤ s → 1 ≤ k → 1 ≤ m →
    m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    ∃ j, gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.survive :=
  fun s k m hs hk hm hm3 hnc =>
    (op114_my37_residual_termination_iff_survive_row.mp hT) s k m hs hk hm hm3 hnc
      (op114_t2_child_witness_all hT s k m hs hk hm hm3 hnc)

/-! ## Axiom audit (every public theorem) -/
#print axioms op114_t2_even_conjecture
#print axioms op114_t2_ternary_two_universal
#print axioms op114_t2_ternary_two_universal_digit
#print axioms op114_t2_ternary_two_universal_has_two
#print axioms op114_t2_even_has_two
#print axioms op114_t2_kill_all
#print axioms op114_t2_controller_chokehold
#print axioms op114_t2_tailF
#print axioms op114_t2_shadow_wave_closed
#print axioms op114_t2_shadow_wave
#print axioms op114_t2_tail3
#print axioms op114_t2_tail4
#print axioms op114_t2_tail5
#print axioms op114_t2_tailE
#print axioms op114_t2_child_witness_all
#print axioms op114_t2_sheet_zero
#print axioms op114_t2_charted
#print axioms op114_t2_no_cantorian
#print axioms op114_t2_not_cantorian_all
#print axioms op114_t2_both_pieces
#print axioms op114_t2_sheet_zero_trit_one_class
#print axioms op114_t2_trit_one_sheet
#print axioms op114_t2_no_cantorian_ones_chain
#print axioms op114_t2_navigation_lift
#print axioms op114_t2_residual_witness_all
#print axioms op114_t2_parent_witness_all
#print axioms op114_t2_parent_digit_two
#print axioms op114_t2_u_descent_open
#print axioms op114_t2_no_bad_open_origin
#print axioms op114_t2_level_one_not_bad
#print axioms op114_t2_bridge
#print axioms op114_t2_trit_one
#print axioms op114_t2_regen
#print axioms op114_t2_termination_exit
#print axioms op114_t2_infinity_open
#print axioms op114_t2_infinity_ones_chain
#print axioms op114_t2_pi_stable_excluded_open
#print axioms op114_t2_descent
#print axioms op114_t2_descent_digit
#print axioms op114_t2_selector
#print axioms op114_t2_least_shadow_not_divisible
#print axioms op114_t2_row_primitive
#print axioms op114_t2_tailF_via_row
#print axioms op114_t2_one_hypothesis_pays
#print axioms op114_t2_bx1_A
#print axioms op114_t2_bx1_B
#print axioms op114_t2_bx1_A_leaves
#print axioms op114_t2_bx1_B_leaves
#print axioms op114_t2_survive_row
