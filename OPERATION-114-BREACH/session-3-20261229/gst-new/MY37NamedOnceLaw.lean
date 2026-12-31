-- Operation 114, seat MY37 (wave-19): THE OBJECTS BOSS NAMED ONCE — Boss's moves 35, 37, 38, 39
-- (BOSS-PALETTE §5), proved on the repository's own objects with the names Boss gave them.
-- Repository mathematics only: the monolith ErdosTernary2.lean (GSTOmegaState L6844, gstOmega L6870,
-- GSTOmegaEvent L8023, gstOmegaEventOfState L8033, gst_omega_event_survive_iff_raw L8044,
-- gst_omega_parent_projection L6925, GSTBadPair L4996, GSTNavigationWitness L5108,
-- gstNavigationWitness_iff_not_badTrace L5127, gst_navigation_affine_split L5583, c_mod3 L435,
-- GSTOmegaInfiniteBadTrace L7035, GSTResidualOmegaTermination L7058) and the kernel-checked law files
-- S2MirrorLaw, PFDivisionFCarryGeometryLaw, QW3DualityCriterionLaw, PADivisionAForcingLaw,
-- PZOmegaDescentLaw, S3ResidueNavigationLaw, S4OdometerCutLaw, MX3BadSpaceFixedPointLaw,
-- PYResidualFaceLaw, PGDivisionGNavigationLaw.  Every theorem is marked RESTATEMENT (of which) or NEW.
-- Tactics: exact, apply, refine, intro, rintro, obtain, rcases, rw, show, by_cases, omega,
-- decide on closed numerals only.  No sorry / admit / axiom / native_decide / set_option.
-- Pre-checked on core Lean 4.33.0-rc2 with the harness operation-114/wave-19/MY37/ (verbatim definitions +
-- verbatim ingredient statements as stand-ins); the file itself needs the repository's Mathlib build.
import ErdosTernary2
import S2MirrorLaw
import PFDivisionFCarryGeometryLaw
import QW3DualityCriterionLaw
import PADivisionAForcingLaw
import PZOmegaDescentLaw
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import MX3BadSpaceFixedPointLaw
import PYResidualFaceLaw
import PGDivisionGNavigationLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. The wave event of a number (P37 §8: "Add only an event projection") -/

/-- `gstEventOfDigits` (P37 §8; the name exists in no Lean file): the classifier `gstOmegaEventOfState`
(L8033) read on an input digit `d` and an output digit `e` instead of a state. -/
def gstEventOfDigits (d e : Nat) : GSTOmegaEvent :=
  if d = 2 then
    (if e = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
  else
    (if e = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)

/-- `gstWaveEvent` (P37 §7; the name exists in no Lean file): the event of the GST edge of the number `R`
at row `p`: input digit `gstDigit R p` (L4769), output digit `gstOutputDigit (gstCarry R p) (gstDigit R p)`
(L4874) — the digit of `4 * R` at the same row. -/
def gstWaveEvent (R p : Nat) : GSTOmegaEvent :=
  gstEventOfDigits (gstDigit R p) (gstOutputDigit (gstCarry R p) (gstDigit R p))

/-- RESTATEMENT of `gstOmegaEventOfState` (L8033): the state classifier IS the two-digit classifier on the
state's parent coordinates (definitional). -/
theorem op114_my37_event_of_state_eq_event_of_digits (w : GSTOmegaState) :
    gstOmegaEventOfState w = gstEventOfDigits w.parentDigit (gstOutputDigit w.parentCarry w.parentDigit) :=
  rfl

/-- RESTATEMENT of `gstWaveEvent` (above) as one equation (definitional). -/
theorem op114_my37_waveEvent_eq_if (R p : Nat) :
    gstWaveEvent R p =
      (if gstDigit R p = 2 then
         (if gstOutputDigit (gstCarry R p) (gstDigit R p) = 2 then
            GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
       else
         (if gstOutputDigit (gstCarry R p) (gstDigit R p) = 2 then
            GSTOmegaEvent.create else GSTOmegaEvent.neither)) :=
  rfl

/-- RESTATEMENT (of `op114_pf_carry4_eq_gstCarryS`, PF L26): the monolith's carry `gstCarry` (L4766) is
PF's `carry4`. -/
theorem op114_my37_gstCarry_eq_carry4 (R p : Nat) : gstCarry R p = carry4 R p :=
  (op114_pf_carry4_eq_gstCarryS R p).symm

/-- RESTATEMENT (of `op114_qw3_digit3_eq_gstDigit`, QW3 L326): the monolith's digit `gstDigit` (L4769)
is QW3's `digit3`. -/
theorem op114_my37_gstDigit_eq_digit3 (R p : Nat) : gstDigit R p = digit3 R p :=
  (op114_qw3_digit3_eq_gstDigit R p).symm

/-- NEW (bridge).  The output digit of the number's edge is the digit of `4 * R` at the same row: PF's
horizontal arm `op114_pf_cell_horizontal` (L69) read through the digit identifications. -/
theorem op114_my37_wave_output_digit (R p : Nat) :
    gstOutputDigit (gstCarry R p) (gstDigit R p) = digit3 (4 * R) p := by
  rw [op114_pf_cell_horizontal, op114_my37_gstCarry_eq_carry4, op114_my37_gstDigit_eq_digit3]
  rfl

/-- RESTATEMENT (of `op114_pf_carry4_lt_four`, PF L53, through `op114_pf_carry4_eq_gstCarryS`): the carry
of any number is below four at every row (row zero included). -/
theorem op114_my37_carry_lt_four (R p : Nat) : gstCarry R p < 4 := by
  rw [op114_my37_gstCarry_eq_carry4]
  exact op114_pf_carry4_lt_four R p

/-- RESTATEMENT (of `op114_pf_digit3_lt_three`, PF L56, through `op114_qw3_digit3_eq_gstDigit`). -/
theorem op114_my37_digit_lt_three (R p : Nat) : gstDigit R p < 3 := by
  rw [op114_my37_gstDigit_eq_digit3]
  exact op114_pf_digit3_lt_three R p

/-! ## 1. MOVE 37 — `gst_omega_event_exact`: the Ω-projected event is the event of the represented number -/

/-- P37 §9's `GSTOmegaRepresents Ω R`, made explicit on the two coordinates the event reads (the name exists
in no Lean file): the Ω orbit `Ω` represents the number `R` from row `k` on — the Ω row `j` is the physical
row `k + j` of `R`.  (The canonical orbit `gstOmega s k m` represents the parent `Nav(s, 1 + 3^k·m)` from
its cut row `k` on: L6925 "shifted by the generalized-cascade depth `k`".) -/
def GSTOmegaRepresents (Ω : Nat → GSTOmegaState) (R k : Nat) : Prop :=
  ∀ j, (Ω j).parentCarry = gstCarry R (k + j) ∧ (Ω j).parentDigit = gstDigit R (k + j)

/-- **MOVE 37, THE EXACTNESS BRIDGE (NEW).**  P37 §9 (L478-486): the event projected from Ω is exactly the
event of the represented number at the physical row.  "It prevents the paradox/mirror graph from becoming a
disconnected abstraction."  No hypothesis beyond the representation. -/
theorem op114_my37_omega_event_exact (Ω : Nat → GSTOmegaState) (R k p : Nat)
    (hexact : GSTOmegaRepresents Ω R k) :
    gstOmegaEventOfState (Ω p) = gstWaveEvent R (k + p) := by
  rw [op114_my37_event_of_state_eq_event_of_digits, gstWaveEvent, (hexact p).1, (hexact p).2]

/-- The printed shape of P37 §9 (an orbit representing `R` itself, no cut). -/
theorem op114_my37_omega_event_exact_zero (Ω : Nat → GSTOmegaState) (R p : Nat)
    (hexact : GSTOmegaRepresents Ω R 0) :
    gstOmegaEventOfState (Ω p) = gstWaveEvent R p := by
  rw [op114_my37_omega_event_exact Ω R 0 p hexact, Nat.zero_add]

/-- RESTATEMENT of `gst_omega_parent_projection` (L6925) as a representation.  The hypothesis `1 ≤ s` is
the monolith's; it is necessary (two theorems below). -/
theorem op114_my37_canonical_represents (s k m : Nat) (hs : 1 ≤ s) :
    GSTOmegaRepresents (gstOmega s k m) (gstNavigationConstant s (1 + 3^k * m)) k := by
  intro j
  exact ⟨((gst_omega_parent_projection s k m j hs).2).symm,
         ((gst_omega_parent_projection s k m j hs).1).symm⟩

/-- NEW.  The cut hypothesis `1 ≤ s` of the canonical bridge is NECESSARY: at the cut `s = 0` the unit
constant is the convention `c 0 = 7` (PG L87-88) and the Ω digit at row one is not the parent's digit.
Closed numerals, evaluated by the kernel. -/
theorem op114_my37_canonical_projection_fails_at_cut_zero :
    (gstOmega 0 0 1 1).parentDigit ≠
      gstDigit (gstNavigationConstant 0 (1 + 3^0 * 1)) (0 + 1) := by
  decide

theorem op114_my37_canonical_represents_needs_cut :
    ¬ GSTOmegaRepresents (gstOmega 0 0 1) (gstNavigationConstant 0 (1 + 3^0 * 1)) 0 := by
  intro h
  exact op114_my37_canonical_projection_fails_at_cut_zero (h 1).2

/-- **MOVE 37, CANONICAL FORM (NEW).**  For `1 ≤ s` the event of the Ω∞ state `gstOmega s k m j` is the
wave event of the genuine parent `Nav(s, 1 + 3^k·m)` at its physical row `k + j`. -/
theorem op114_my37_omega_event_exact_canonical (s k m j : Nat) (hs : 1 ≤ s) :
    gstOmegaEventOfState (gstOmega s k m j) =
      gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) (k + j) :=
  op114_my37_omega_event_exact (gstOmega s k m) _ k j (op114_my37_canonical_represents s k m hs)

/-- NEW (generalizes `gst_omega_prefix_one_parentCarry_lt_four` L8091, which is `k = 1`, to every depth):
through the bridge the Ω parent carry is the genuine carry, hence below four at every row. -/
theorem op114_my37_canonical_parentCarry_lt_four (s k m : Nat) (hs : 1 ≤ s) (j : Nat) :
    (gstOmega s k m j).parentCarry < 4 := by
  rw [(op114_my37_canonical_represents s k m hs j).1]
  exact op114_my37_carry_lt_four _ _

/-- NEW.  The Ω parent digit is a ternary digit at every row. -/
theorem op114_my37_canonical_parentDigit_lt_three (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m j).parentDigit < 3 := by
  rw [(op114_my37_canonical_represents s k m hs j).2]
  exact op114_my37_digit_lt_three _ _

/-! ## 2. MOVE 38 — the wave event of an arbitrary number: SURVIVE and the Navigation witness -/

/-- **MOVE 38 (NEW), P37 §7 L316-323.**  For an arbitrary `R` (no hypothesis): the wave event at row `p` is
SURVIVE exactly when the row is a digit-two row whose entering carry is `0` or `3`.  The output digit is
the digit of `4 * R` (PF's horizontal arm), and at a digit-two row that digit is two exactly for carry
`0` or `3`: QW3's survival half `op114_qw3_survive_iff_carry`. -/
theorem op114_my37_waveEvent_survive_iff (R p : Nat) :
    gstWaveEvent R p = GSTOmegaEvent.survive ↔
      gstDigit R p = 2 ∧ (gstCarry R p = 0 ∨ gstCarry R p = 3) := by
  constructor
  · intro h
    rw [op114_my37_waveEvent_eq_if] at h
    have hd : gstDigit R p = 2 := by
      by_cases hd2 : gstDigit R p = 2
      · exact hd2
      rw [if_neg hd2] at h
      by_cases he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2
      · rw [if_pos he] at h; exact GSTOmegaEvent.noConfusion h
      · rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
    rw [if_pos hd] at h
    have he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2 := by
      by_cases he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2
      · exact he
      · rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
    refine ⟨hd, ?_⟩
    have hout : digit3 (4 * R) p = 2 := by
      rw [op114_my37_wave_output_digit] at he
      exact he
    have hd' : digit3 R p = 2 := by
      rw [op114_pf_digit3_eq_gstDigitS, ← op114_pz_digit_eq]; exact hd
    rw [op114_my37_gstCarry_eq_carry4]
    exact (op114_qw3_survive_iff_carry R p hd').mp hout
  · rintro ⟨hd, hC⟩
    rw [op114_my37_waveEvent_eq_if, if_pos hd]
    have he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2 := by
      rcases hC with h0 | h3
      · rw [h0, hd] <;> decide
      · rw [h3, hd] <;> decide
    rw [if_pos he]

/-- RESTATEMENT of the previous theorem: SURVIVE is the Happy cell (GSTU2DEventTransport L11) of the row. -/
theorem op114_my37_waveEvent_survive_iff_happyCell (R p : Nat) :
    gstWaveEvent R p = GSTOmegaEvent.survive ↔ HappyCell (gstCarry R p) (gstDigit R p) :=
  op114_my37_waveEvent_survive_iff R p

/-- NEW.  The rest of the event table, i.e. QW3's row criterion `op114_qw3_row_criterion` (L136) as an
event statement: CREATE is exactly a QW3 creation cell, DESTROY a digit-two row whose carry is `1` or `2`. -/
theorem op114_my37_waveEvent_table (R p : Nat) :
    (gstWaveEvent R p = GSTOmegaEvent.create ↔ op114_qw3_creationCell (gstCarry R p) (gstDigit R p)) ∧
    (gstWaveEvent R p = GSTOmegaEvent.destroy ↔
      gstDigit R p = 2 ∧ ¬ (gstCarry R p = 0 ∨ gstCarry R p = 3)) := by
  have hout : digit3 (4 * R) p = 2 ↔
      op114_qw3_twoCell (gstCarry R p) (gstDigit R p) := by
    rw [op114_qw3_row_criterion, op114_my37_gstCarry_eq_carry4, op114_my37_gstDigit_eq_digit3]
  constructor
  · constructor
    · intro h
      rw [op114_my37_waveEvent_eq_if] at h
      by_cases hd : gstDigit R p = 2
      · rw [if_pos hd] at h
        by_cases he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2
        · rw [if_pos he] at h; exact GSTOmegaEvent.noConfusion h
        · rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
      · rw [if_neg hd] at h
        have he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2 := by
          by_cases he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2
          · exact he
          · rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
        rw [op114_my37_wave_output_digit] at he
        rcases (hout.mp he) with hs | hc
        · exact absurd hs.1 hd
        · exact hc
    · intro h
      rw [op114_my37_waveEvent_eq_if]
      have hd : gstDigit R p ≠ 2 := by
        rcases h with ⟨_, h0⟩ | ⟨_, h1⟩
        · intro h2; rw [h2] at h0; exact absurd h0 (by decide)
        · intro h2; rw [h2] at h1; exact absurd h1 (by decide)
      rw [if_neg hd]
      have he : digit3 (4 * R) p = 2 := hout.mpr (Or.inr h)
      have he' : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2 := by
        rw [op114_my37_wave_output_digit]; exact he
      rw [if_pos he']
  · constructor
    · intro h
      rw [op114_my37_waveEvent_eq_if] at h
      have hd : gstDigit R p = 2 := by
        by_cases hd2 : gstDigit R p = 2
        · exact hd2
        rw [if_neg hd2] at h
        by_cases he : gstOutputDigit (gstCarry R p) (gstDigit R p) = 2
        · rw [if_pos he] at h; exact GSTOmegaEvent.noConfusion h
        · rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
      rw [if_pos hd] at h
      have he : gstOutputDigit (gstCarry R p) (gstDigit R p) ≠ 2 := by
        intro he
        rw [if_pos he] at h
        exact GSTOmegaEvent.noConfusion h
      refine ⟨hd, ?_⟩
      intro hC
      apply he
      rcases hC with h0 | h3
      · rw [h0, hd] <;> decide
      · rw [h3, hd] <;> decide
    · rintro ⟨hd, hC⟩
      rw [op114_my37_waveEvent_eq_if, if_pos hd]
      have he : gstOutputDigit (gstCarry R p) (gstDigit R p) ≠ 2 := by
        intro he
        apply hC
        have hout : digit3 (4 * R) p = 2 := by
          rw [← op114_my37_wave_output_digit]; exact he
        have hd' : digit3 R p = 2 := by
          rw [op114_pf_digit3_eq_gstDigitS, ← op114_pz_digit_eq]; exact hd
        rw [op114_my37_gstCarry_eq_carry4]
        exact (op114_qw3_survive_iff_carry R p hd').mp hout
      rw [if_neg he]

/-- **MOVE 38 (NEW), P37 §7 L413-417.**  For an arbitrary `R`: `R` has a Navigation witness (L5108: a
digit-two vertex in GST+ or NULL) exactly when some row of `R` is a SURVIVE event. -/
theorem op114_my37_navigationWitness_iff_survive (R : Nat) :
    GSTNavigationWitness R ↔ ∃ p, gstWaveEvent R p = GSTOmegaEvent.survive := by
  constructor
  · rintro ⟨j, hd, hspace⟩
    refine ⟨j, (op114_my37_waveEvent_survive_iff R j).mpr ⟨hd, ?_⟩⟩
    have hmod := gstGoodSpace_carry_mod3_zero R j hspace
    have hlt := op114_my37_carry_lt_four R j
    omega
  · rintro ⟨p, hp⟩
    obtain ⟨hd, hC⟩ := (op114_my37_waveEvent_survive_iff R p).mp hp
    refine ⟨p, hd, ?_⟩
    rcases hC with h0 | h3
    · exact Or.inr (gstSpaceAt_of_carry_zero R p h0)
    · exact Or.inl (gstSpaceAt_of_carry_three R p h3)

/-! ## 3. MOVE 39 — complete Ω badness as a projection of `GSTBadPair` -/

/-- The pointwise core of MOVE 39 (NEW): on a legal cell (`parentCarry < 4`, the carry bound of P34 §22) the
SURVIVE event of a state is exactly its Happy cell — QW3's cell criterion `op114_qw3_cell_criterion`
(L105) read through S2's `gst_omega_parent_output_digit_eq_cell_outputV2S`. -/
theorem op114_my37_survive_iff_happy_cell (w : GSTOmegaState) (hC : w.parentCarry < 4) :
    gstOmegaEventOfState w = GSTOmegaEvent.survive ↔ HappyCell w.parentCarry w.parentDigit := by
  constructor
  · intro h
    obtain ⟨hd, he⟩ := (gst_omega_event_survive_iff_raw w).mp h
    rw [gst_omega_parent_output_digit_eq_cell_outputV2S] at he
    have hhd : w.parentDigit < 3 := by rw [hd]; decide
    rcases (op114_qw3_cell_criterion _ _ hC hhd).mp he with h | ⟨h | h⟩
    · exact h
    · exact absurd h.2 (by rw [hd]; decide)
    · exact absurd h.2 (by rw [hd]; decide)
  · intro h
    rw [gst_omega_event_survive_iff_raw, gst_omega_parent_output_digit_eq_cell_outputV2S]
    exact ⟨h.1, (op114_qw3_cell_criterion _ _ hC (by rw [h.1]; decide)).mpr (Or.inl h)⟩

/-- P37 §12 (L583-589): complete Ω badness is the PROJECTION of the repository's `GSTBadPair` (L4996) on
the parent cell of every state — not a new arithmetic system. -/
def My37OmegaCompleteBad (Ω : Nat → GSTOmegaState) : Prop :=
  ∀ p, GSTBadPair (Ω p).parentCarry (Ω p).parentDigit

/-- **MOVE 39 (NEW), P37 §12 L591-603.**  Complete badness of the Ω orbit ⟺ no SURVIVE cell on it.
The hypothesis is the carry bound (P34 §22), an explicit hypothesis `hC` here; for the canonical orbit it
is supplied by the exactness bridge (`op114_my37_canonical_parentCarry_lt_four`). -/
theorem op114_my37_omega_completeBad_iff_no_survive (Ω : Nat → GSTOmegaState)
    (hC : ∀ p, (Ω p).parentCarry < 4) :
    My37OmegaCompleteBad Ω ↔ ∀ p, gstOmegaEventOfState (Ω p) ≠ GSTOmegaEvent.survive := by
  constructor
  · intro hbad p hs
    exact hbad p ((op114_my37_survive_iff_happy_cell (Ω p) (hC p)).mp hs)
  · intro hno p
    show ¬ HappyCell (Ω p).parentCarry (Ω p).parentDigit
    intro hcell
    apply hno p
    exact (op114_my37_survive_iff_happy_cell (Ω p) (hC p)).mpr hcell

/-- NEW.  The carry bound of MOVE 39 is NECESSARY: a state with parent carry `6` and parent digit `2`
is SURVIVE (its output digit is `14 mod 3 = 2`) although its cell is a bad pair (`6` is neither `0`
nor `3`).  So P37's `hexact : GSTOmegaExact Ω` must buy the carry bound. -/
def my37CarrySixState : GSTOmegaState where
  paradoxEnergy := 0
  descent := 0
  childCarry := 0
  childDigit := 0
  affineCarry := 0
  parentCarry := 6
  parentDigit := 2
  bridgeResidue := 0
  cascadeDepth := 0

theorem op114_my37_omega_completeBad_needs_carry_bound :
    My37OmegaCompleteBad (fun _ => my37CarrySixState) ∧
      gstOmegaEventOfState my37CarrySixState = GSTOmegaEvent.survive := by
  refine ⟨?_, ?_⟩
  · intro p h
    have h' : (my37CarrySixState.parentCarry = 0 ∨ my37CarrySixState.parentCarry = 3) := h.2
    exact absurd h' (by decide)
  · decide

/-- NEW.  On the canonical orbit, complete badness is the repository's infinite bad trace (L7035): the
collision polynomial is nonzero exactly on bad cells (MX3 `mx3_gate_ne_zero_iff_bad_cell`). -/
theorem op114_my37_omega_completeBad_iff_infiniteBadTrace (s k m : Nat) :
    My37OmegaCompleteBad (gstOmega s k m) ↔ GSTOmegaInfiniteBadTrace s k m := by
  constructor
  · intro h j
    show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    exact (mx3_gate_ne_zero_iff_bad_cell _).mpr (h j)
  · intro h p
    exact (mx3_gate_ne_zero_iff_bad_cell _).mp (h p)

/-- NEW.  Complete badness of a represented orbit is the complete bad language of the represented number
from the cut row on. -/
theorem op114_my37_omega_completeBad_of_represents (Ω : Nat → GSTOmegaState) (R k : Nat)
    (hexact : GSTOmegaRepresents Ω R k) :
    My37OmegaCompleteBad Ω ↔ ∀ j, GSTBadPair (gstCarry R (k + j)) (gstDigit R (k + j)) := by
  constructor
  · intro h j
    have h' := h j
    rw [(hexact j).1, (hexact j).2] at h'
    exact h'
  · intro h p
    rw [(hexact p).1, (hexact p).2]
    exact h p

/-- **MOVE 39, trace form (RESTATEMENT of `gstNavigationWitness_iff_not_badTrace` L5127 through MOVE 38).**
For any number: complete bad trace ⟺ no SURVIVE row ⟺ no Navigation witness. -/
theorem op114_my37_completeBad_trace_iff_no_survive (R : Nat) :
    GSTCompleteBadTrace R ↔ ∀ p, gstWaveEvent R p ≠ GSTOmegaEvent.survive := by
  constructor
  · intro htrace p hs
    have hw : GSTNavigationWitness R := (op114_my37_navigationWitness_iff_survive R).mpr ⟨p, hs⟩
    exact (gstNavigationWitness_iff_not_badTrace R).mp hw htrace
  · intro hno
    have hw : ¬ GSTNavigationWitness R := by
      intro w
      obtain ⟨p, hp⟩ := (op114_my37_navigationWitness_iff_survive R).mp w
      exact hno p hp
    exact Classical.byContradiction (fun hneg =>
      hw ((gstNavigationWitness_iff_not_badTrace R).mpr hneg))

/-- RESTATEMENT (of `op114_pa_complete_bad_of_quiet` L108 of PA through the previous theorem): a quiet
number has no SURVIVE row. -/
theorem op114_my37_quiet_no_survive (T : Nat) (hQ : ∀ i, gstDigit T i ≠ 2) :
    ∀ p, gstWaveEvent T p ≠ GSTOmegaEvent.survive := by
  intro p hs
  exact hQ p ((op114_my37_waveEvent_survive_iff T p).mp hs).1

/-- NEW (the identifications are NOT exclusions).  `63` read low to high is `0,0,1,2,0`: its digit two at
row three carries `1` (ALT−, S3 `op114_s3_residue63_cells`), so it is a complete bad trace with no
Navigation witness (S3 `op114_s3_residue63_not_witness`) although it is not quiet. -/
theorem op114_my37_complete_bad_not_quiet_counterexample :
    GSTCompleteBadTrace 63 ∧ gstDigit 63 3 = 2 := by
  refine ⟨gst_complete_bad_of_no_navigation 63 op114_s3_residue63_not_witness, ?_⟩
  exact (op114_s3_residue63_cells 63 (by decide)).1

/-! ## 4. The consequence for the target: identification, not exclusion -/

/-- NEW.  The Navigation constant of a quiet power is quiet at every row (S4's digit bridge
`op114_s4_navigation_digit_is_power_digit`, read through PZ's `op114_pz_digit_eq`). -/
theorem op114_my37_navigation_quiet_of_power_quiet (s b : Nat)
    (hQ : ∀ i, gstDigit (4 ^ (3^s * b)) i ≠ 2) :
    ∀ i, gstDigit (gstNavigationConstant s b) i ≠ 2 := by
  intro i hi
  have h1 : gstDigitS (gstNavigationConstant s b) i = gstDigitS (4 ^ (3^s * b)) (s + i + 1) :=
    op114_s4_navigation_digit_is_power_digit s b i
  have h2 : gstDigit (gstNavigationConstant s b) i = gstDigit (4 ^ (3^s * b)) (s + i + 1) :=
    (op114_pz_digit_eq _ _).trans (h1.trans (op114_pz_digit_eq _ _).symm)
  rw [h2] at hi
  exact hQ (s + i + 1) hi

/-- **THE CONSEQUENCE FOR THE TARGET (NEW).**  Let `4^K` be quiet and let `(s, k, m)` be any cut of `K`
(`K = 3^s·(1 + 3^k·m)`, `1 ≤ s`).  Then the Ω∞ orbit of the cut is the complete bad trace of the quiet
parent `Nav(s, 1 + 3^k·m)` (PA `op114_pa_omega_bad_of_quiet`), hence it has no SURVIVE cell (MOVE 39), the
genuine parent has no SURVIVE event at any row from the cut row on (MOVE 37) and no Navigation witness.
These are identifications: by `op114_my37_complete_bad_not_quiet_counterexample` the converse fails. -/
theorem op114_my37_quiet_power_is_complete_bad (K s k m : Nat)
    (hK : 3^s * (1 + 3^k * m) = K) (hs : 1 ≤ s) (hQ : ∀ i, gstDigit (4 ^ K) i ≠ 2) :
    GSTOmegaInfiniteBadTrace s k m ∧
    My37OmegaCompleteBad (gstOmega s k m) ∧
    (∀ j, gstOmegaEventOfState (gstOmega s k m j) ≠ GSTOmegaEvent.survive) ∧
    (∀ j, gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) (k + j) ≠ GSTOmegaEvent.survive) ∧
    ¬ GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) := by
  have hQ' : ∀ i, gstDigit (4 ^ (3^s * (1 + 3^k * m))) i ≠ 2 := by
    have h := hQ
    rw [← hK] at h
    exact h
  have hQnav : ∀ i, gstDigit (gstNavigationConstant s (1 + 3^k * m)) i ≠ 2 :=
    op114_my37_navigation_quiet_of_power_quiet s (1 + 3^k * m) hQ'
  have htrace : GSTOmegaInfiniteBadTrace s k m := op114_pa_omega_bad_of_quiet s k m hs hQnav
  have hbad : My37OmegaCompleteBad (gstOmega s k m) :=
    (op114_my37_omega_completeBad_iff_infiniteBadTrace s k m).mpr htrace
  have hnos := (op114_my37_omega_completeBad_iff_no_survive (gstOmega s k m)
    (op114_my37_canonical_parentCarry_lt_four s k m hs)).mp hbad
  refine ⟨htrace, hbad, hnos, ?_, op114_pa_no_witness_of_quiet _ hQnav⟩
  intro j
  rw [← op114_my37_omega_event_exact_canonical s k m j hs]
  exact hnos j

/-- NEW.  The residual face in SURVIVE form: residual Ω termination (L7058) says exactly that every residual
orbit with a child witness has a SURVIVE cell — a genuine digit two with carry `0` or `3` of the genuine
parent at a physical row at or beyond the cut.  Well-posedness, not a proof of termination. -/
theorem op114_my37_residual_termination_iff_survive_row :
    GSTResidualOmegaTermination ↔
      ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
        GSTNavigationWitness (gstNavigationConstant (s+k) m) →
        ∃ j, gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.survive := by
  constructor
  · intro h s k m hs hk hm hm3 hnc hw
    have hno := h s k m hs hk hm hm3 hnc hw
    have hnotbad : ¬ My37OmegaCompleteBad (gstOmega s k m) :=
      fun hbad => hno ((op114_my37_omega_completeBad_iff_infiniteBadTrace s k m).mp hbad)
    have hnos := (not_congr (op114_my37_omega_completeBad_iff_no_survive (gstOmega s k m)
      (op114_my37_canonical_parentCarry_lt_four s k m hs))).mp hnotbad
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hnos
    exact ⟨p, Classical.byContradiction hp⟩
  · intro h s k m hs hk hm hm3 hnc hw hbad
    obtain ⟨p, hp⟩ := h s k m hs hk hm hm3 hnc hw
    have hbad' : My37OmegaCompleteBad (gstOmega s k m) :=
      (op114_my37_omega_completeBad_iff_infiniteBadTrace s k m).mpr hbad
    exact (op114_my37_omega_completeBad_iff_no_survive (gstOmega s k m)
      (op114_my37_canonical_parentCarry_lt_four s k m hs)).mp hbad' p hp

/-- NEW.  PY's U-descent form of termination (`op114_py_termination_iff_u_descent`, L253) is the SURVIVE-row
form: a non-bad pair at a physical row is exactly a SURVIVE cell of the Ω orbit (PZ `op114_pz_bad_pair_iff`,
MOVE 37 and MOVE 39). -/
theorem op114_my37_u_descent_iff_survive_row (s k m : Nat) (hs : 1 ≤ s) :
    (∃ j, ¬ GSTBadPairS (gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j))
        (gstDigit (gstNavigationConstant s (1 + 3^k * m)) (k + j))) ↔
    ∃ j, gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.survive := by
  have hrepr := op114_my37_canonical_represents s k m hs
  have hcar (j : Nat) : (gstOmega s k m j).parentCarry < 4 :=
    op114_my37_canonical_parentCarry_lt_four s k m hs j
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hj' := hj
    rw [← (hrepr j).1, ← (hrepr j).2] at hj'
    have hj'' : ¬ GSTBadPair (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit :=
      (not_congr (op114_pz_bad_pair_iff _ _)).mpr hj'
    exact (op114_my37_survive_iff_happy_cell _ (hcar j)).mpr
      (Classical.byContradiction (fun hn => hj'' hn))
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [← (hrepr j).1, ← (hrepr j).2]
    intro hbad
    have hb : GSTBadPair (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit :=
      (op114_pz_bad_pair_iff _ _).symm.mp hbad
    exact hb ((op114_my37_survive_iff_happy_cell _ (hcar j)).mp hj)

/-- **THE EXACT GUARD, NAMED ONCE** (HH:20: "upgrading Navigation to return an exact guard, a forbidden
remainder and its physical position").  What Navigation returns at a cut. -/
structure My37Guard : Type where
  /-- The guard: a predicate on the cut. -/
  guard : Prop
  /-- The forbidden remainder of the exact division performed by the recurrence. -/
  remainder : Nat
  /-- The physical row where it acts. -/
  position : Nat

/-- Navigation at the cut `(s, k)` of the origin `m`: the parent is `Nav(s, 1 + 3^k·m)` and the Navigation
recurrence (PG `pg_navigation_recurrence_all_cuts`, iterated — the repository's
`gst_navigation_affine_split` L5583) performs the exact division of the unit constant `c s` by `3^k`.
* `guard`: the Happy-cell predicate of the cut row, read on the two objects the recurrence produces — the
  carry seed `(4 · remainder)/3^k` that the remainder injects and the first digit of the shifted tail
  `c s / 3^k + 4^(3^s)·Nav(s+k, m)`;
* `remainder`: `c s % 3^k` — below the cut, invisible to the tail's digits, but not discardable: it enters
  the cut row as the carry seed (L5609 "The lower prefix is not discarded");
* `position`: `k`, the physical row of the parent where the tail begins and the remainder enters. -/
def my37Guard (s k m : Nat) : My37Guard where
  guard :=
    HappyCell ((4 * (c s % 3^k)) / 3^k)
      (gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) 0)
  remainder := c s % 3^k
  position := k

/-- RESTATEMENT of `gst_navigation_affine_split` (L5583): the exact division of the parent by `3^k` —
quotient `c s / 3^k + 4^(3^s)·Nav(s+k, m)`, remainder `c s % 3^k`. -/
theorem op114_my37_guard_exact_division (s k m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3^k * m) =
      (my37Guard s k m).remainder +
        3^k * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) :=
  gst_navigation_affine_split s k m hs

/-- RESTATEMENT (of PG `pg_navigation_recurrence_all_cuts` L112 with `gstNavigationConstant_one` L5845 and
`c_mod3` L435): the same exact division at depth one, straight from the Navigation recurrence. -/
theorem op114_my37_guard_exact_division_pg (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3 * m) =
      (my37Guard s 1 m).remainder +
        3 * (c s / 3 + 4^(3^s) * gstNavigationConstant (s+1) m) := by
  show gstNavigationConstant s (1 + 3 * m) =
    c s % 3^1 + 3 * (c s / 3^1 + 4^(3^s) * gstNavigationConstant (s+1) m)
  rw [Nat.pow_one, pg_navigation_recurrence_all_cuts s m, gstNavigationConstant_one s hs,
    Nat.mul_assoc]
  have hc : c s % 3 + 3 * (c s / 3) = c s := Nat.mod_add_div (c s) 3
  rw [Nat.mul_add]
  omega

/-- The remainder is below the cut: it is a genuine remainder. -/
theorem op114_my37_guard_remainder_lt (s k m : Nat) : (my37Guard s k m).remainder < 3^k :=
  Nat.mod_lt (c s) (op114_pz_three_pow_pos k)

/-- NEW.  The remainder is FORBIDDEN at every depth `k ≥ 1`: it never vanishes (the bridge signature
`c s ≡ 1 (mod 3)`), and its seed is a legal carry at every depth (PZ `op114_pz_seed_lt_four`). -/
theorem op114_my37_guard_remainder_forbidden (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (my37Guard s k m).remainder ≠ 0 ∧ (4 * (my37Guard s k m).remainder) / 3^k < 4 := by
  have hdvd : 3 ∣ 3^k := ⟨3^(k-1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  have h : (c s % 3^k) % 3 = c s % 3 := Nat.mod_mod_of_dvd (c s) hdvd
  have h1 := c_mod3 s hs
  constructor
  · intro hzero
    have hz : c s % 3^k = 0 := hzero
    rw [hz] at h
    rw [h1] at h
    exact absurd h (by decide)
  · exact op114_pz_seed_lt_four s k

/-- NEW.  At depth one the remainder takes the LEAST value that violates the guard: the remainder is `1`
(the bridge signature `c s ≡ 7 (mod 9)`), its seed `(4·1)/3 = 1` is the least carry that is neither `0`
nor `3`, and every smaller remainder (`0`) has seed `0`. -/
theorem op114_my37_guard_remainder_least_violation (s m : Nat) (hs : 1 ≤ s) :
    (my37Guard s 1 m).remainder = 1 ∧
    (4 * (my37Guard s 1 m).remainder) / 3^1 = 1 ∧
    (∀ ρ < (my37Guard s 1 m).remainder, (4 * ρ) / 3^1 = 0) ∧
    ¬ ((4 * (my37Guard s 1 m).remainder) / 3^1 = 0 ∨ (4 * (my37Guard s 1 m).remainder) / 3^1 = 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show c s % 3^1 = 1
    rw [Nat.pow_one]; exact c_mod3 s hs
  · show (4 * (c s % 3^1)) / 3^1 = 1
    rw [Nat.pow_one, c_mod3 s hs] <;> try decide
  · intro ρ hρ
    show (4 * ρ) / 3^1 = 0
    have hr : c s % 3^1 = 1 := by rw [Nat.pow_one]; exact c_mod3 s hs
    have hρ' : ρ < c s % 3^1 := hρ
    rw [hr] at hρ'
    rw [Nat.pow_one]; omega
  · intro h
    have h' : (4 * (c s % 3^1)) / 3^1 = 0 ∨ (4 * (c s % 3^1)) / 3^1 = 3 := h
    rw [Nat.pow_one, c_mod3 s hs] at h'
    exact absurd h' (by decide)

/-- NEW.  The guard IS the Happy cell of the Ω∞ state at row zero, i.e. of the parent at the cut row
(the exactness bridge at `j = 0`). -/
theorem op114_my37_guard_eq_omega_zero (s k m : Nat) :
    (my37Guard s k m).guard = HappyCell (gstOmega s k m 0).parentCarry (gstOmega s k m 0).parentDigit := by
  have hcar : (gstOmega s k m 0).parentCarry = (4 * (c s % 3^k)) / 3^k :=
    mx3_affine_carry_zero _ _ _
  have hdig : (gstOmega s k m 0).parentDigit =
      gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) 0 := rfl
  show HappyCell ((4 * (c s % 3^k)) / 3^k)
      (gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) 0) = _
  rw [← hcar, ← hdig]

/-- **THE GUARD DECIDES THE DIGIT-TWO EVENT AT THE CUT ROW (NEW).**  For `1 ≤ s` the guard holds exactly
when the wave event of the genuine parent at the physical cut row is SURVIVE — a digit two that survives
the ×4 step (a Navigation witness cell) — and fails exactly when that event is not SURVIVE. -/
theorem op114_my37_guard_decides_cut_row (s k m : Nat) (hs : 1 ≤ s) :
    (my37Guard s k m).guard ↔
      gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) (my37Guard s k m).position =
        GSTOmegaEvent.survive := by
  have hΩ := op114_my37_omega_event_exact_canonical s k m 0 hs
  rw [Nat.add_zero] at hΩ
  rw [op114_my37_guard_eq_omega_zero]
  show HappyCell (gstOmega s k m 0).parentCarry (gstOmega s k m 0).parentDigit ↔
    gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) k = GSTOmegaEvent.survive
  rw [← hΩ]
  exact (op114_my37_survive_iff_happy_cell (gstOmega s k m 0)
    (op114_my37_canonical_parentCarry_lt_four s k m hs 0)).symm

/-- NEW.  The decision spelled out at a digit-two cut row: the guard is exactly "entering carry `0` or
`3`"; the event is SURVIVE when the guard holds and DESTROY when it fails. -/
theorem op114_my37_guard_decides_digit_two (s k m : Nat) (hs : 1 ≤ s)
    (hd : gstDigit (gstNavigationConstant s (1 + 3^k * m)) k = 2) :
    ((my37Guard s k m).guard ↔
        gstCarry (gstNavigationConstant s (1 + 3^k * m)) k = 0 ∨
          gstCarry (gstNavigationConstant s (1 + 3^k * m)) k = 3) ∧
    (gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) k = GSTOmegaEvent.survive ↔
        (my37Guard s k m).guard) ∧
    (gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) k = GSTOmegaEvent.destroy ↔
        ¬ (my37Guard s k m).guard) := by
  have hdec := op114_my37_guard_decides_cut_row s k m hs
  have hpos : (my37Guard s k m).position = k := rfl
  rw [hpos] at hdec
  have hiff := op114_my37_waveEvent_survive_iff (gstNavigationConstant s (1 + 3^k * m)) k
  have hdes := (op114_my37_waveEvent_table (gstNavigationConstant s (1 + 3^k * m)) k).2
  refine ⟨⟨fun hg => (hiff.mp (hdec.mp hg)).2, fun hC => hdec.mpr (hiff.mpr ⟨hd, hC⟩)⟩, hdec.symm, ?_⟩
  constructor
  · intro h hg
    rw [hdec.mp hg] at h
    exact GSTOmegaEvent.noConfusion h
  · intro hg
    rw [hdes]
    exact ⟨hd, fun hC => hg (hdec.mpr (hiff.mpr ⟨hd, hC⟩))⟩

/-- NEW.  Rows below the cut read the remainder alone: the shifted tail `3^k · X` does not reach them. -/
theorem op114_my37_rows_below_cut_read_remainder (ρ X k j : Nat) (hj : j < k) :
    gstDigit (ρ + 3^k * X) j = gstDigit ρ j := by
  obtain ⟨t, ht⟩ : ∃ t, k = j + 1 + t := ⟨k - j - 1, by omega⟩
  subst ht
  have hpow : 3^(j + 1 + t) * X = 3^j * (3 * (3^t * X)) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl
  show ((ρ + 3^(j + 1 + t) * X) / 3^j) % 3 = (ρ / 3^j) % 3
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  exact Nat.add_mul_mod_self_left _ _ _

/-- **THE POSITION IS THE FIRST ROW WHERE IT ACTS (NEW).**  For `1 ≤ s`: the position is the cut row `k`;
at row `k` the parent reads the first digit of the shifted tail and its entering carry is exactly the seed
`(4 · remainder)/3^k` of the remainder (the repository's `gst_affine_shift_carry_exact` through the bridge);
at every row below `k` the parent reads the remainder alone. -/
theorem op114_my37_guard_position_components (s k m : Nat) (hs : 1 ≤ s) :
    (my37Guard s k m).position = k ∧
    gstDigit (gstNavigationConstant s (1 + 3^k * m)) k =
      gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) 0 ∧
    gstCarry (gstNavigationConstant s (1 + 3^k * m)) k = (4 * (my37Guard s k m).remainder) / 3^k ∧
    ∀ j < k, gstDigit (gstNavigationConstant s (1 + 3^k * m)) j = gstDigit (my37Guard s k m).remainder j := by
  have hj := gst_omega_parent_projection s k m 0 hs
  rw [Nat.add_zero] at hj
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hj.1] <;> rfl
  · rw [hj.2]; exact mx3_affine_carry_zero _ _ _
  · intro j hjk
    rw [op114_my37_guard_exact_division s k m hs]
    exact op114_my37_rows_below_cut_read_remainder _ _ _ _ hjk

/-- NEW.  At depth one the guard NEVER fires, whatever the origin: the cut row is an ALT− row (its
entering carry is `1`), so a digit two there is a DESTROY, never a SURVIVE. -/
theorem op114_my37_guard_depth_one_never_fires (s m : Nat) (hs : 1 ≤ s) :
    ¬ (my37Guard s 1 m).guard ∧
    gstCarry (gstNavigationConstant s (1 + 3^1 * m)) 1 = 1 ∧
    gstSpaceAt (gstNavigationConstant s (1 + 3^1 * m)) 1 = GSTSpace.altMinus := by
  have hseed : (4 * (c s % 3^1)) / 3^1 = 1 := by
    rw [Nat.pow_one, c_mod3 s hs] <;> try decide
  have hpos := op114_my37_guard_position_components s 1 m hs
  have hcar : gstCarry (gstNavigationConstant s (1 + 3^1 * m)) 1 = 1 := by
    rw [hpos.2.2.1]; exact hseed
  refine ⟨?_, hcar, gstSpaceAt_of_carry_one_or_two _ _ (Or.inl hcar)⟩
  intro hg
  have hg' : HappyCell ((4 * (c s % 3^1)) / 3^1)
      (gstDigit (c s / 3^1 + 4^(3^s) * gstNavigationConstant (s+1) m) 0) := hg
  rw [hseed] at hg'
  exact absurd hg'.2 (by omega)

/-- NEW.  Under a non-bad orbit the guard fires for the first time at some row: the first SURVIVE cell of
the orbit exists and is unique in the sense of MX3's least element (`mx3_least`). -/
theorem op114_my37_guard_first_fire (s k m : Nat) (hs : 1 ≤ s) (h : ¬ GSTOmegaInfiniteBadTrace s k m) :
    ∃ j, gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) (k + j) = GSTOmegaEvent.survive ∧
      ∀ i < j, gstWaveEvent (gstNavigationConstant s (1 + 3^k * m)) (k + i) ≠ GSTOmegaEvent.survive := by
  have hnotall : ¬ ∀ j, gstOmegaEventOfState (gstOmega s k m j) ≠ GSTOmegaEvent.survive := by
    intro hall
    exact h ((op114_my37_omega_completeBad_iff_infiniteBadTrace s k m).mp
      ((op114_my37_omega_completeBad_iff_no_survive _ (op114_my37_canonical_parentCarry_lt_four s k m hs)).mpr
        hall))
  obtain ⟨j, hj⟩ := Classical.not_forall.mp hnotall
  obtain ⟨p, hp, hpmin⟩ := mx3_least
    (fun i => gstOmegaEventOfState (gstOmega s k m i) = GSTOmegaEvent.survive)
    ⟨j, Classical.byContradiction hj⟩
  refine ⟨p, ?_, fun i hi => ?_⟩
  · rw [← op114_my37_omega_event_exact_canonical s k m p hs]; exact hp
  · rw [← op114_my37_omega_event_exact_canonical s k m i hs]
    exact fun hs' => absurd hs' (hpmin i hi)

#print axioms op114_my37_event_of_state_eq_event_of_digits
#print axioms op114_my37_waveEvent_eq_if
#print axioms op114_my37_gstCarry_eq_carry4
#print axioms op114_my37_gstDigit_eq_digit3
#print axioms op114_my37_wave_output_digit
#print axioms op114_my37_carry_lt_four
#print axioms op114_my37_digit_lt_three
#print axioms op114_my37_omega_event_exact
#print axioms op114_my37_omega_event_exact_zero
#print axioms op114_my37_canonical_represents
#print axioms op114_my37_canonical_projection_fails_at_cut_zero
#print axioms op114_my37_canonical_represents_needs_cut
#print axioms op114_my37_omega_event_exact_canonical
#print axioms op114_my37_canonical_parentCarry_lt_four
#print axioms op114_my37_canonical_parentDigit_lt_three
#print axioms op114_my37_waveEvent_survive_iff
#print axioms op114_my37_waveEvent_survive_iff_happyCell
#print axioms op114_my37_waveEvent_table
#print axioms op114_my37_navigationWitness_iff_survive
#print axioms op114_my37_survive_iff_happy_cell
#print axioms op114_my37_omega_completeBad_iff_no_survive
#print axioms op114_my37_omega_completeBad_needs_carry_bound
#print axioms op114_my37_omega_completeBad_iff_infiniteBadTrace
#print axioms op114_my37_omega_completeBad_of_represents
#print axioms op114_my37_completeBad_trace_iff_no_survive
#print axioms op114_my37_quiet_no_survive
#print axioms op114_my37_complete_bad_not_quiet_counterexample
#print axioms op114_my37_navigation_quiet_of_power_quiet
#print axioms op114_my37_quiet_power_is_complete_bad
#print axioms op114_my37_residual_termination_iff_survive_row
#print axioms op114_my37_u_descent_iff_survive_row
#print axioms op114_my37_guard_exact_division
#print axioms op114_my37_guard_exact_division_pg
#print axioms op114_my37_guard_remainder_lt
#print axioms op114_my37_guard_remainder_forbidden
#print axioms op114_my37_guard_remainder_least_violation
#print axioms op114_my37_guard_eq_omega_zero
#print axioms op114_my37_guard_decides_cut_row
#print axioms op114_my37_guard_decides_digit_two
#print axioms op114_my37_guard_depth_one_never_fires
#print axioms op114_my37_rows_below_cut_read_remainder
#print axioms op114_my37_guard_position_components
#print axioms op114_my37_guard_first_fire
