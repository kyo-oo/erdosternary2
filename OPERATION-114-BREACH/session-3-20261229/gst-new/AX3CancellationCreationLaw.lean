-- Operation 114, seat AX3 (alien builder: WORLDS IN WHICH CANCELLATION BECOMES CREATION, through signed sheets
-- and residue classes): THE CANCELLATION <-> CREATION WORLD LAW.  Repository mathematics only: the monolith
-- ErdosTernary2.lean (gstDigitS/gstCarryS/gstOutputDigit L8993/L8991/L4874, the cell mass laws L13020-13042,
-- four_pow_mod27 L3568) and the kernel-checked modules PFDivisionFCarryGeometryLaw (the unified cell equation),
-- QW3DualityCriterionLaw (the cell criterion: a digit two appears on the next sheet exactly at the four two-cells
-- (0,2), (3,2), (1,1), (2,0)), S2MirrorLaw (the raw CREATE/DESTROY/SURVIVE classifications and the mirror),
-- PBDivisionBTransformationLaw (pbCell/pbRowEvent, the signed mirror pbMirrorCell, the lift-by-C mirror laws),
-- S4OdometerCutLaw (the exponent-trit odometer), S3ResidueNavigationLaw and S6GhostRayLockLaw (residue classes).
-- Every theorem below is a composition of repository theorems with Lean core arithmetic.
-- Tactics: exact, apply, refine, intro, rw, obtain, rcases, by_cases, decide on closed numerals, omega, simp only.
-- No sorry / admit / axiom / native_decide / set_option.
import QW3DualityCriterionLaw
import PBDivisionBTransformationLaw
import S3ResidueNavigationLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. Bridges -/

/-- `gstOutputDigit C d` (L4874) is `(C + d) % 3`: the ×4 step adds the digit to the carry modulo three. -/
theorem op114_ax3_output_mod (C d : Nat) : gstOutputDigit C d = (C + d) % 3 := by
  unfold gstOutputDigit
  have h : C + 4 * d = (C + d) + 3 * d := by omega
  rw [h, Nat.add_mul_mod_self_left]
#print axioms op114_ax3_output_mod

/-- **THE ROTATION LAW OF A CELL.**  Adding the trit `t` to the digit of a cell `(C, d)` adds `t` to its output
digit: the three cells `(C, (d + t) % 3)`, `t = 0, 1, 2`, have the three output digits `(C + d + t) % 3`. -/
theorem op114_ax3_output_rot (C d t : Nat) : gstOutputDigit C ((d + t) % 3) = (C + d + t) % 3 := by
  rw [op114_ax3_output_mod]
  omega
#print axioms op114_ax3_output_rot

theorem op114_ax3_cell_rot (C d t : Nat) : (C + 4 * ((d + t) % 3)) % 3 = (C + d + t) % 3 :=
  op114_ax3_output_rot C d t
#print axioms op114_ax3_cell_rot

/-! ## 1. The trit lifts of a world -/

/-- **THE TRIT LIFT.**  `R + 3^p * t` adds the trit `t` at row `p` of the world `R`. -/
def op114_ax3_lift (R p t : Nat) : Nat := R + 3^p * t

/-- THE EXACT ROW (digit).  The lift changes exactly the digit of row `p`: it advances it by `t` modulo three. -/
theorem op114_ax3_lift_digit (R p t : Nat) :
    digit3 (op114_ax3_lift R p t) p = (digit3 R p + t) % 3 := by
  unfold op114_ax3_lift digit3
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  omega
#print axioms op114_ax3_lift_digit

/-- THE EXACT ROW (carry).  The carry of row `p` is the same in the three lifts. -/
theorem op114_ax3_lift_carry (R p t : Nat) :
    carry4 (op114_ax3_lift R p t) p = carry4 R p := by
  unfold op114_ax3_lift carry4
  rw [Nat.add_mul_mod_self_left]
#print axioms op114_ax3_lift_carry

/-- THE EXACT ROW (below).  Every row strictly below `p` is unchanged by the lift. -/
theorem op114_ax3_lift_below (R p q t : Nat) (hq : q < p) :
    digit3 (op114_ax3_lift R p t) q = digit3 R q := by
  obtain ⟨k, hk⟩ : ∃ k, p = q + k + 1 := ⟨p - q - 1, by omega⟩
  rw [hk]
  unfold op114_ax3_lift digit3
  have hpow : q + k + 1 = q + (k + 1) := by omega
  have hsplit : 3^(q + k + 1) * t = 3^q * (3 * (3^k * t)) := by
    rw [hpow, Nat.pow_add, Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc 3 (3^k) t]
  rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  rw [Nat.add_mul_mod_self_left]
#print axioms op114_ax3_lift_below

/-- **THE LIFT OUTPUT.**  The digit of the ×4 sheet of the lift at row `p` is `(C + d + t) % 3`. -/
theorem op114_ax3_lift_output (R p t : Nat) :
    digit3 (4 * op114_ax3_lift R p t) p = (carry4 R p + digit3 R p + t) % 3 := by
  rw [op114_pf_cell_horizontal, op114_ax3_lift_carry, op114_ax3_lift_digit]
  exact op114_ax3_cell_rot (carry4 R p) (digit3 R p) t
#print axioms op114_ax3_lift_output

/-! ## 2. Every trit creates exactly once -/

/-- The creating trit: the unique lift whose ×4 sheet shows a digit two at row `p`. -/
def op114_ax3_creationTrit (R p : Nat) : Nat := (2 + 3 - ((carry4 R p + digit3 R p) % 3)) % 3

/-- The two-trit: the unique lift that itself carries a digit two at row `p`. -/
def op114_ax3_twoTrit (R p : Nat) : Nat := (2 + 3 - digit3 R p) % 3

theorem op114_ax3_creationTrit_lt (R p : Nat) : op114_ax3_creationTrit R p < 3 := Nat.mod_lt _ (by decide)
theorem op114_ax3_twoTrit_lt (R p : Nat) : op114_ax3_twoTrit R p < 3 := Nat.mod_lt _ (by decide)

/-- **CREATION CRITERION FOR A LIFT.**  The sheet `4 * (R + 3^p * t)` shows a two at row `p` exactly for the
creating trit `t = (2 + 3 - (C + d)) % 3`. -/
theorem op114_ax3_creates_iff (R p t : Nat) :
    digit3 (4 * op114_ax3_lift R p t) p = 2 ↔ t % 3 = op114_ax3_creationTrit R p := by
  rw [op114_ax3_lift_output, ← Nat.mod_add_mod]
  have hs : (carry4 R p + digit3 R p) % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold op114_ax3_creationTrit
  by_cases h0 : (carry4 R p + digit3 R p) % 3 = 0
  · rw [h0]; omega
  · by_cases h1 : (carry4 R p + digit3 R p) % 3 = 1
    · rw [h1]; omega
    · have h2 : (carry4 R p + digit3 R p) % 3 = 2 := by omega
      rw [h2]; omega
#print axioms op114_ax3_creates_iff

/-- **EVERY TRIT CREATES EXACTLY ONCE (the world law).**  For every world `R` and every row `p`, among the three
lifts `R, R + 3^p, R + 2 * 3^p` exactly one has a digit two at row `p` of its ×4 sheet. -/
theorem op114_ax3_exactly_once (R p : Nat) :
    ∃ t : Nat, t < 3 ∧ digit3 (4 * op114_ax3_lift R p t) p = 2 ∧
      ∀ t' : Nat, t' < 3 → digit3 (4 * op114_ax3_lift R p t') p = 2 → t' = t := by
  refine ⟨op114_ax3_creationTrit R p, op114_ax3_creationTrit_lt R p, ?_, ?_⟩
  · rw [op114_ax3_creates_iff, Nat.mod_eq_of_lt (op114_ax3_creationTrit_lt R p)]
  · intro t' ht' h
    have h9 := (op114_ax3_creates_iff R p t').1 h
    rw [Nat.mod_eq_of_lt ht'] at h9
    exact h9
#print axioms op114_ax3_exactly_once

/-- The other two lifts are cancellations: their sheets show digit `0` or `1` at row `p`. -/
theorem op114_ax3_others_cancel (R p t : Nat) (ht : t < 3) (hne : t ≠ op114_ax3_creationTrit R p) :
    digit3 (4 * op114_ax3_lift R p t) p = 0 ∨ digit3 (4 * op114_ax3_lift R p t) p = 1 := by
  have hlt := op114_pf_digit3_lt_three (4 * op114_ax3_lift R p t) p
  have hne' : t % 3 ≠ op114_ax3_creationTrit R p := by
    rw [Nat.mod_eq_of_lt ht]; exact hne
  have h2 : digit3 (4 * op114_ax3_lift R p t) p ≠ 2 := fun h => hne' ((op114_ax3_creates_iff R p t).1 h)
  omega
#print axioms op114_ax3_others_cancel

/-- The created lift's cell is one of QW3's four two-cells `(0,2), (3,2), (1,1), (2,0)`. -/
theorem op114_ax3_created_is_two_cell (R p : Nat) :
    op114_qw3_twoCell (carry4 (op114_ax3_lift R p (op114_ax3_creationTrit R p)) p)
      (digit3 (op114_ax3_lift R p (op114_ax3_creationTrit R p)) p) := by
  have h2 : digit3 (4 * op114_ax3_lift R p (op114_ax3_creationTrit R p)) p = 2 := by
    rw [op114_ax3_creates_iff, Nat.mod_eq_of_lt (op114_ax3_creationTrit_lt R p)]
  exact (op114_qw3_row_criterion _ _).1 h2
#print axioms op114_ax3_created_is_two_cell

/-- The cancelled lifts' cells are none of QW3's two-cells. -/
theorem op114_ax3_cancelled_not_two_cell (R p t : Nat) (ht : t < 3)
    (hne : t ≠ op114_ax3_creationTrit R p) :
    ¬ op114_qw3_twoCell (carry4 (op114_ax3_lift R p t) p) (digit3 (op114_ax3_lift R p t) p) := by
  intro h
  have hne' : t % 3 ≠ op114_ax3_creationTrit R p := by
    rw [Nat.mod_eq_of_lt ht]; exact hne
  exact hne' ((op114_ax3_creates_iff R p t).1 ((op114_qw3_row_criterion _ _).2 h))
#print axioms op114_ax3_cancelled_not_two_cell

/-! ## 3. The events of the lifts: the sheet dichotomy and the mirror -/

/-- **THE EVENT OF A WORLD AT A ROW**, in the repository's classifier `pbRowEvent` (PB), read through S2's raw
classifications and the unified cell equation. -/
theorem op114_ax3_event_cell (X p : Nat) :
    (pbRowEvent X p = GSTOmegaEvent.create ↔ (digit3 X p ≠ 2 ∧ digit3 (4 * X) p = 2)) ∧
    (pbRowEvent X p = GSTOmegaEvent.destroy ↔ (digit3 X p = 2 ∧ digit3 (4 * X) p ≠ 2)) ∧
    (pbRowEvent X p = GSTOmegaEvent.survive ↔ (digit3 X p = 2 ∧ digit3 (4 * X) p = 2)) := by
  have ho : gstOmegaParentOutputDigit (pbCell X X p) = digit3 (4 * X) p := by
    rw [pbCell_output, op114_pf_cell_horizontal]
    rfl
  rw [pbRowEvent_eq, gst_omega_event_create_iff_raw, gst_omega_event_destroy_iff_raw,
    gst_omega_event_survive_iff_raw, pbCell_parentDigit, ho]
  exact ⟨⟨fun h => h, fun h => h⟩, ⟨fun h => h, fun h => h⟩, ⟨fun h => h, fun h => h⟩⟩
#print axioms op114_ax3_event_cell

theorem op114_ax3_event_neither (X p : Nat) :
    pbRowEvent X p = GSTOmegaEvent.neither ↔ (digit3 X p ≠ 2 ∧ digit3 (4 * X) p ≠ 2) := by
  have h := op114_ax3_event_cell X p
  cases he : pbRowEvent X p with
  | create =>
    have hd := (h.1).1 he
    constructor
    · intro hn
      exact absurd hn GSTOmegaEvent.noConfusion
    · rintro ⟨_, ho'⟩
      exact absurd hd.2 ho'
  | destroy =>
    have hd := (h.2.1).1 he
    constructor
    · intro hn
      exact absurd hn GSTOmegaEvent.noConfusion
    · rintro ⟨hd', _⟩
      exact absurd hd.1 hd'
  | survive =>
    have hd := (h.2.2).1 he
    constructor
    · intro hn
      exact absurd hn GSTOmegaEvent.noConfusion
    · rintro ⟨hd', _⟩
      exact absurd hd.1 hd'
  | neither =>
    constructor
    · intro _
      have hne : digit3 X p ≠ 2 ∧ digit3 (4 * X) p ≠ 2 := by
        by_cases hd : digit3 X p = 2
        · by_cases ho : digit3 (4 * X) p = 2
          · exact absurd ((h.2.2).2 ⟨hd, ho⟩) (fun hs => by rw [he] at hs; exact GSTOmegaEvent.noConfusion hs)
          · exact absurd ((h.2.1).2 ⟨hd, ho⟩) (fun hs => by rw [he] at hs; exact GSTOmegaEvent.noConfusion hs)
        · by_cases ho : digit3 (4 * X) p = 2
          · exact absurd ((h.1).2 ⟨hd, ho⟩) (fun hs => by rw [he] at hs; exact GSTOmegaEvent.noConfusion hs)
          · exact ⟨hd, ho⟩
      exact hne
    · intro _
      rfl
#print axioms op114_ax3_event_neither

/-- **THE SIGNED SHEET (carry `C ≢ 0 mod 3`).**  Among the three lifts: the creating lift is a CREATE, the
two-carrying lift `t₂ = (2 + 3 - d) % 3` is a DESTROY (its own two is cancelled: its sheet shows no two), and
`t₂ = (t* + C) % 3`: the cancelled lift is the created one lifted once more by the carry. -/
theorem op114_ax3_signed_sheet (R p : Nat) (hc : carry4 R p % 3 ≠ 0) :
    pbRowEvent (op114_ax3_lift R p (op114_ax3_creationTrit R p)) p = GSTOmegaEvent.create ∧
    pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p = GSTOmegaEvent.destroy ∧
    digit3 (4 * op114_ax3_lift R p (op114_ax3_creationTrit R p)) p = 2 ∧
    digit3 (4 * op114_ax3_lift R p (op114_ax3_twoTrit R p)) p ≠ 2 ∧
    op114_ax3_twoTrit R p = (op114_ax3_creationTrit R p + carry4 R p) % 3 := by
  have hC := op114_pf_carry4_lt_four R p
  have hD := op114_pf_digit3_lt_three R p
  have hne : op114_ax3_twoTrit R p ≠ op114_ax3_creationTrit R p := by
    unfold op114_ax3_twoTrit op114_ax3_creationTrit
    omega
  have hpair : op114_ax3_twoTrit R p = (op114_ax3_creationTrit R p + carry4 R p) % 3 := by
    unfold op114_ax3_twoTrit op114_ax3_creationTrit
    omega
  have hdtwo : digit3 (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p = 2 := by
    rw [op114_ax3_lift_digit]
    unfold op114_ax3_twoTrit
    omega
  have hdcre : digit3 (op114_ax3_lift R p (op114_ax3_creationTrit R p)) p ≠ 2 := by
    rw [op114_ax3_lift_digit]
    unfold op114_ax3_creationTrit
    omega
  have hcre : digit3 (4 * op114_ax3_lift R p (op114_ax3_creationTrit R p)) p = 2 := by
    rw [op114_ax3_creates_iff, Nat.mod_eq_of_lt (op114_ax3_creationTrit_lt R p)]
  have hdes : digit3 (4 * op114_ax3_lift R p (op114_ax3_twoTrit R p)) p ≠ 2 := by
    intro h
    have h9 := (op114_ax3_creates_iff R p _).1 h
    rw [Nat.mod_eq_of_lt (op114_ax3_twoTrit_lt R p)] at h9
    exact hne h9
  exact ⟨(op114_ax3_event_cell _ p).1.2 ⟨hdcre, hcre⟩, (op114_ax3_event_cell _ p).2.1.2 ⟨hdtwo, hdes⟩,
    hcre, hdes, hpair⟩
#print axioms op114_ax3_signed_sheet

/-- **THE CARRY-ZERO SHEET (carry `C ≡ 0 mod 3`, i.e. `C = 0` or `C = 3`).**  The created lift is the
two-carrying lift itself (a SURVIVE: the two is neither created nor cancelled), the other two are NEITHER. -/
theorem op114_ax3_zero_sheet (R p : Nat) (hc : carry4 R p % 3 = 0) :
    op114_ax3_twoTrit R p = op114_ax3_creationTrit R p ∧
    pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p = GSTOmegaEvent.survive ∧
    (∀ t : Nat, t < 3 → t ≠ op114_ax3_twoTrit R p →
      pbRowEvent (op114_ax3_lift R p t) p = GSTOmegaEvent.neither) := by
  have hC := op114_pf_carry4_lt_four R p
  have hD := op114_pf_digit3_lt_three R p
  have heq : op114_ax3_twoTrit R p = op114_ax3_creationTrit R p := by
    unfold op114_ax3_twoTrit op114_ax3_creationTrit
    omega
  have hdtwo : digit3 (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p = 2 := by
    rw [op114_ax3_lift_digit]
    unfold op114_ax3_twoTrit
    omega
  have hcre : digit3 (4 * op114_ax3_lift R p (op114_ax3_twoTrit R p)) p = 2 := by
    rw [heq]
    exact (op114_ax3_creates_iff R p _).2 (Nat.mod_eq_of_lt (op114_ax3_creationTrit_lt R p))
  refine ⟨heq, (op114_ax3_event_cell _ p).2.2.2 ⟨hdtwo, hcre⟩, ?_⟩
  intro t ht hne
  have hne' : t % 3 ≠ op114_ax3_creationTrit R p := by
    have hiff : t % 3 = op114_ax3_creationTrit R p ↔ t = op114_ax3_twoTrit R p := by
      rw [Nat.mod_eq_of_lt ht, heq]
    exact fun h => hne (hiff.1 h)
  have hdes : digit3 (4 * op114_ax3_lift R p t) p ≠ 2 := fun h => hne' ((op114_ax3_creates_iff R p t).1 h)
  have hdne : digit3 (op114_ax3_lift R p t) p ≠ 2 := by
    rw [op114_ax3_lift_digit]
    intro h
    apply hne
    have h9 : op114_ax3_twoTrit R p % 3 = op114_ax3_creationTrit R p := (op114_ax3_creates_iff R p _).1 hcre
    rw [Nat.mod_eq_of_lt (op114_ax3_twoTrit_lt R p)] at h9
    have ht2 : digit3 (4 * op114_ax3_lift R p t) p = 2 := by
      rw [op114_ax3_lift_output]
      omega
    have h9' := (op114_ax3_creates_iff R p t).1 ht2
    rw [Nat.mod_eq_of_lt ht] at h9'
    omega
  exact (op114_ax3_event_neither _ p).2 ⟨hdne, hdes⟩
#print axioms op114_ax3_zero_sheet

/-- **THE MIRROR EXCHANGE ON THE LIFTS (S2).**  On a signed sheet the cardinal mirror exchanges the created
lift and the cancelled lift. -/
theorem op114_ax3_mirror_exchange (R p : Nat) (hc : carry4 R p % 3 ≠ 0) :
    GSTOmegaEvent.mirror (pbRowEvent (op114_ax3_lift R p (op114_ax3_creationTrit R p)) p) =
      pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p ∧
    GSTOmegaEvent.mirror (pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p) =
      pbRowEvent (op114_ax3_lift R p (op114_ax3_creationTrit R p)) p := by
  have h := op114_ax3_signed_sheet R p hc
  exact ⟨(congrArg GSTOmegaEvent.mirror h.1).trans (Eq.trans rfl h.2.1.symm),
    (congrArg GSTOmegaEvent.mirror h.2.1).trans (Eq.trans rfl h.1.symm)⟩
#print axioms op114_ax3_mirror_exchange

/-- On the carry-zero sheet the mirror fixes the created (SURVIVE) lift. -/
theorem op114_ax3_mirror_fixed_zero (R p : Nat) (hc : carry4 R p % 3 = 0) :
    GSTOmegaEvent.mirror (pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p) =
      pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p := by
  have hsu := (op114_ax3_zero_sheet R p hc).2.1
  have hact : (pbRowEvent (op114_ax3_lift R p (op114_ax3_twoTrit R p)) p).Active := by
    rw [hsu]
    trivial
  have hmir : GSTOmegaEvent.mirror GSTOmegaEvent.survive = GSTOmegaEvent.survive := rfl
  exact (congrArg GSTOmegaEvent.mirror hsu).trans (hmir.trans hsu.symm)
#print axioms op114_ax3_mirror_fixed_zero

/-! ## 4. The exponent lifts of a power of four: the same law at row `p + 1` (the odometer) -/

/-- Carry conservation at row `p + 1` (PB's `pb_lift_carry` at level `0`). -/
theorem op114_ax3_power_lift_carry (K p t : Nat) :
    carry4 (4^(K + t * 3^p)) (p + 1) = carry4 (4^K) (p + 1) := by
  have h := pb_lift_carry 0 K p t
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
  rw [Nat.mul_comm (3^p) t, ← op114_pf_carry4_eq_gstCarryS, ← op114_pf_carry4_eq_gstCarryS] at h
  exact h
#print axioms op114_ax3_power_lift_carry

/-- **EVERY EXPONENT TRIT CREATES EXACTLY ONCE.**  Among the powers `4^(K + t * 3^p)`, `t < 3`, exactly one has
a digit two at row `p + 1` of its successor power: `4^(K + t * 3^p + 1)`. -/
theorem op114_ax3_power_creates_iff (K p t : Nat) (ht : t < 3) :
    digit3 (4^(K + t * 3^p + 1)) (p + 1) = 2 ↔ t = op114_ax3_creationTrit (4^K) (p + 1) := by
  have hd : digit3 (4^(K + t * 3^p)) (p + 1) = (digit3 (4^K) (p + 1) + t) % 3 :=
    op114_s4_odometer_law p K t ht
  have hc := op114_ax3_power_lift_carry K p t
  rw [Nat.pow_succ', op114_pf_cell_horizontal, hc, hd, op114_ax3_cell_rot]
  unfold op114_ax3_creationTrit
  omega
#print axioms op114_ax3_power_creates_iff

theorem op114_ax3_power_exactly_once (K p : Nat) :
    ∃ t : Nat, t < 3 ∧ digit3 (4^(K + t * 3^p + 1)) (p + 1) = 2 ∧
      ∀ t' : Nat, t' < 3 → digit3 (4^(K + t' * 3^p + 1)) (p + 1) = 2 → t' = t := by
  refine ⟨op114_ax3_creationTrit (4^K) (p + 1), op114_ax3_creationTrit_lt _ _, ?_, ?_⟩
  · rw [op114_ax3_power_creates_iff K p _ (op114_ax3_creationTrit_lt _ _)]
  · intro t' ht' h
    exact (op114_ax3_power_creates_iff K p t' ht').1 h
#print axioms op114_ax3_power_exactly_once

/-- **PB'S MIRROR IS THE LIFT BY THE CARRY** (at level `0`): the mirror partner (DESTROY) of a CREATE power
world `t` is the power world `t' = (t + C) % 3` lifted by the conserved carry. -/
theorem op114_ax3_pb_create_to_destroy (K p t t' : Nat) (ht : t < 3)
    (ht' : t' = (t + carry4 (4^K) (p + 1)) % 3)
    (h : pbRowEvent (4^(K + t * 3^p)) (p + 1) = GSTOmegaEvent.create) :
    pbRowEvent (4^(K + t' * 3^p)) (p + 1) = GSTOmegaEvent.destroy := by
  have hc : carry4 (4^K) (p + 1) = gstCarryS (4^(3^0 * K)) (0 + p + 1) := by
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact op114_pf_carry4_eq_gstCarryS (4^K) (p + 1)
  have h' := pb_orbit_mirror_create_to_destroy 0 K p t t' ht (by rw [ht', hc]) (by
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_comm (3^p) t]
    exact h)
  rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_comm (3^p) t'] at h'
  exact h'
#print axioms op114_ax3_pb_create_to_destroy

/-- The mirror partner (CREATE) of a DESTROY power world `t` is the power world lifted by the complementary
trit `t' = (t + (3 - C)) % 3`. -/
theorem op114_ax3_pb_destroy_to_create (K p t t' : Nat) (ht : t < 3)
    (ht' : t' = (t + (3 - carry4 (4^K) (p + 1) % 3)) % 3)
    (h : pbRowEvent (4^(K + t * 3^p)) (p + 1) = GSTOmegaEvent.destroy) :
    pbRowEvent (4^(K + t' * 3^p)) (p + 1) = GSTOmegaEvent.create := by
  have hc : carry4 (4^K) (p + 1) = gstCarryS (4^(3^0 * K)) (0 + p + 1) := by
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact op114_pf_carry4_eq_gstCarryS (4^K) (p + 1)
  have h' := pb_orbit_mirror_destroy_to_create 0 K p t t' ht (by rw [ht', hc]) (by
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_comm (3^p) t]
    exact h)
  rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_comm (3^p) t'] at h'
  exact h'
#print axioms op114_ax3_pb_destroy_to_create

/-! ## 5. The worlds modulo 27, classified by the row-2 cell -/

/-- The row-2 cell of a world depends only on its residue modulo 27. -/
theorem op114_ax3_class_cell (R r : Nat) (hR : R % 27 = r) :
    digit3 R 2 = r / 9 ∧ carry4 R 2 = 4 * (r % 9) / 9 := by
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  constructor
  · show R / 3 ^ 2 % 3 = r / 9
    rw [h9]
    omega
  · show 4 * (R % 3 ^ 2) / 3 ^ 2 = 4 * (r % 9) / 9
    rw [h9]
    omega
#print axioms op114_ax3_class_cell

/-- **CREATION WORLD**: the row-2 cell is a CREATE cell (the sheet `4 * R` shows a two at row 2 that `R` lacks). -/
def op114_ax3_CreationWorld (R : Nat) : Prop := pbRowEvent R 2 = GSTOmegaEvent.create

/-- **NULL-GATE WORLD**: the row-2 cell is the Happy cell `(0, 2)` (S3's NULL gate). -/
def op114_ax3_NullGateWorld (R : Nat) : Prop := digit3 R 2 = 2 ∧ carry4 R 2 = 0

/-- **CANCELLATION WORLD**: the world carries a two at row 2 that its sheet does not show (DESTROY cell). -/
def op114_ax3_CancellationWorld (R : Nat) : Prop := pbRowEvent R 2 = GSTOmegaEvent.destroy

theorem op114_ax3_creation_classes : ∀ r : Nat, r < 27 →
    ((4 * (r % 9) / 9 + r / 9) % 3 = 2 ∧ r / 9 ≠ 2 ↔ (r = 5 ∨ r = 6 ∨ r = 12 ∨ r = 13)) := by decide
#print axioms op114_ax3_creation_classes

theorem op114_ax3_nullgate_classes : ∀ r : Nat, r < 27 →
    ((r / 9 = 2 ∧ 4 * (r % 9) / 9 = 0) ↔ (r = 18 ∨ r = 19 ∨ r = 20)) := by decide
#print axioms op114_ax3_nullgate_classes

theorem op114_ax3_cancellation_classes : ∀ r : Nat, r < 27 →
    ((r / 9 = 2 ∧ (4 * (r % 9) / 9 + r / 9) % 3 ≠ 2) ↔ (r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24)) := by decide
#print axioms op114_ax3_cancellation_classes

theorem op114_ax3_quiet3_classes : ∀ r : Nat, r < 27 →
    ((r % 3 ≠ 2 ∧ r / 3 % 3 ≠ 2 ∧ r / 9 ≠ 2) ↔
      (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 10 ∨ r = 12 ∨ r = 13)) := by decide
#print axioms op114_ax3_quiet3_classes

theorem op114_ax3_creationWorld_iff (R : Nat) :
    op114_ax3_CreationWorld R ↔ (R % 27 = 5 ∨ R % 27 = 6 ∨ R % 27 = 12 ∨ R % 27 = 13) := by
  have hc := op114_ax3_class_cell R (R % 27) rfl
  have hout : digit3 (4 * R) 2 = (4 * (R % 27 % 9) / 9 + R % 27 / 9) % 3 := by
    rw [op114_pf_cell_horizontal, hc.1, hc.2]
    exact op114_ax3_output_mod _ _
  rw [op114_ax3_CreationWorld, (op114_ax3_event_cell R 2).1, hout, hc.1]
  exact And.comm.trans (op114_ax3_creation_classes (R % 27) (Nat.mod_lt _ (by decide)))
#print axioms op114_ax3_creationWorld_iff

theorem op114_ax3_nullgateWorld_iff (R : Nat) :
    op114_ax3_NullGateWorld R ↔ (R % 27 = 18 ∨ R % 27 = 19 ∨ R % 27 = 20) := by
  have hc := op114_ax3_class_cell R (R % 27) rfl
  rw [op114_ax3_NullGateWorld, hc.1, hc.2]
  exact op114_ax3_nullgate_classes (R % 27) (Nat.mod_lt _ (by decide))
#print axioms op114_ax3_nullgateWorld_iff

theorem op114_ax3_cancellationWorld_iff (R : Nat) :
    op114_ax3_CancellationWorld R ↔ (R % 27 = 21 ∨ R % 27 = 22 ∨ R % 27 = 23 ∨ R % 27 = 24) := by
  have hc := op114_ax3_class_cell R (R % 27) rfl
  have hout : digit3 (4 * R) 2 = (4 * (R % 27 % 9) / 9 + R % 27 / 9) % 3 := by
    rw [op114_pf_cell_horizontal, hc.1, hc.2]
    exact op114_ax3_output_mod _ _
  rw [op114_ax3_CancellationWorld, (op114_ax3_event_cell R 2).2.1, hout, hc.1]
  exact op114_ax3_cancellation_classes (R % 27) (Nat.mod_lt _ (by decide))
#print axioms op114_ax3_cancellationWorld_iff

/-- **THE MIRROR WORLD**: the signed mirror (PB's `pbMirrorCell`) of the row-2 cell of `R`, realized as a
world: digit = the output digit of the cell, carry = the signed carry `(3 - C mod 3) mod 3`. -/
def op114_ax3_mirrorWorld (R : Nat) : Nat :=
  9 * gstOutputDigit (carry4 R 2) (digit3 R 2) + 3 * ((3 - carry4 R 2 % 3) % 3)

theorem op114_ax3_mirrorWorld_cells (R : Nat) :
    digit3 (op114_ax3_mirrorWorld R) 2 = gstOutputDigit (carry4 R 2) (digit3 R 2) ∧
      carry4 (op114_ax3_mirrorWorld R) 2 = (3 - carry4 R 2 % 3) % 3 := by
  constructor
  · unfold op114_ax3_mirrorWorld digit3
    rw [op114_ax3_output_mod]
    omega
  · unfold op114_ax3_mirrorWorld carry4
    rw [op114_ax3_output_mod]
    omega
#print axioms op114_ax3_mirrorWorld_cells

/-- The signed-carry identity: the sheet of the mirror world shows, at row 2, the digit of the original world. -/
theorem op114_ax3_mirrorWorld_output (R : Nat) :
    digit3 (4 * op114_ax3_mirrorWorld R) 2 = digit3 R 2 := by
  rw [op114_pf_cell_horizontal, (op114_ax3_mirrorWorld_cells R).1, (op114_ax3_mirrorWorld_cells R).2]
  have hc := op114_pf_carry4_lt_four R 2
  have hd := op114_pf_digit3_lt_three R 2
  unfold gstOutputDigit
  omega
#print axioms op114_ax3_mirrorWorld_output

/-- **THE MIRROR ON THE WORLDS.**  The row-2 event of the mirror world is the cardinal mirror of the row-2
event of `R`. -/
theorem op114_ax3_mirrorWorld_event (R : Nat) :
    pbRowEvent (op114_ax3_mirrorWorld R) 2 = GSTOmegaEvent.mirror (pbRowEvent R 2) := by
  have h := op114_ax3_event_cell R 2
  have hm := op114_ax3_event_cell (op114_ax3_mirrorWorld R) 2
  have hme : digit3 (op114_ax3_mirrorWorld R) 2 = digit3 (4 * R) 2 :=
    (op114_ax3_mirrorWorld_cells R).1.trans (op114_pf_cell_horizontal R 2).symm
  have hout := op114_ax3_mirrorWorld_output R
  have key : ∀ e : GSTOmegaEvent, pbRowEvent R 2 = e →
      pbRowEvent (op114_ax3_mirrorWorld R) 2 = GSTOmegaEvent.mirror e := by
    intro e he
    cases e with
    | create =>
        have hd := (h.1).1 he
        have hmde : pbRowEvent (op114_ax3_mirrorWorld R) 2 = GSTOmegaEvent.destroy :=
          (hm.2.1).2 ⟨by rw [hme]; exact hd.2, by rw [hout]; exact hd.1⟩
        have hmir : GSTOmegaEvent.mirror GSTOmegaEvent.create = GSTOmegaEvent.destroy := rfl
        exact hmde.trans hmir.symm
    | destroy =>
        have hd := (h.2.1).1 he
        have hmcr : pbRowEvent (op114_ax3_mirrorWorld R) 2 = GSTOmegaEvent.create :=
          (hm.1).2 ⟨by rw [hme]; exact hd.2, by rw [hout]; exact hd.1⟩
        have hmir : GSTOmegaEvent.mirror GSTOmegaEvent.destroy = GSTOmegaEvent.create := rfl
        exact hmcr.trans hmir.symm
    | survive =>
        have hd := (h.2.2).1 he
        have hmsu : pbRowEvent (op114_ax3_mirrorWorld R) 2 = GSTOmegaEvent.survive :=
          (hm.2.2).2 ⟨by rw [hme]; exact hd.2, by rw [hout]; exact hd.1⟩
        have hmir : GSTOmegaEvent.mirror GSTOmegaEvent.survive = GSTOmegaEvent.survive := rfl
        exact hmsu.trans hmir.symm
    | neither =>
        have hd := (op114_ax3_event_neither R 2).1 he
        have hmne : pbRowEvent (op114_ax3_mirrorWorld R) 2 = GSTOmegaEvent.neither :=
          (op114_ax3_event_neither _ 2).2 ⟨by rw [hme]; exact hd.2, by rw [hout]; exact hd.1⟩
        have hmir : GSTOmegaEvent.mirror GSTOmegaEvent.neither = GSTOmegaEvent.neither := rfl
        exact hmne.trans hmir.symm
  exact key _ rfl
#print axioms op114_ax3_mirrorWorld_event

/-- **THE MIRROR MAPS CREATION WORLDS TO CANCELLATION WORLDS.** -/
theorem op114_ax3_mirror_creation_to_cancellation (R : Nat) (h : op114_ax3_CreationWorld R) :
    op114_ax3_CancellationWorld (op114_ax3_mirrorWorld R) :=
  (op114_ax3_mirrorWorld_event R).trans ((congrArg GSTOmegaEvent.mirror h).trans rfl)
#print axioms op114_ax3_mirror_creation_to_cancellation

/-- **THE MIRROR MAPS CANCELLATION WORLDS TO CREATION WORLDS.** -/
theorem op114_ax3_mirror_cancellation_to_creation (R : Nat) (h : op114_ax3_CancellationWorld R) :
    op114_ax3_CreationWorld (op114_ax3_mirrorWorld R) :=
  (op114_ax3_mirrorWorld_event R).trans ((congrArg GSTOmegaEvent.mirror h).trans rfl)
#print axioms op114_ax3_mirror_cancellation_to_creation

/-- **THE MIRROR FIXES THE NULL-GATE WORLDS.** -/
theorem op114_ax3_mirror_fixes_nullgate (R : Nat) (h : op114_ax3_NullGateWorld R) :
    op114_ax3_NullGateWorld (op114_ax3_mirrorWorld R) ∧ pbRowEvent R 2 = GSTOmegaEvent.survive := by
  have hout : digit3 (4 * R) 2 = (0 + 4 * 2) % 3 := by
    rw [op114_pf_cell_horizontal, h.1, h.2]
  have hsu : pbRowEvent R 2 = GSTOmegaEvent.survive := by
    refine (op114_ax3_event_cell R 2).2.2.2 ⟨h.1, ?_⟩
    omega
  have hme0 := (op114_ax3_mirrorWorld_cells R).1
  rw [op114_ax3_output_mod, h.1, h.2] at hme0
  have hme : digit3 (op114_ax3_mirrorWorld R) 2 = 2 := by omega
  have hmc0 := (op114_ax3_mirrorWorld_cells R).2
  rw [h.2] at hmc0
  have hmc : carry4 (op114_ax3_mirrorWorld R) 2 = 0 := by omega
  exact ⟨⟨hme, hmc⟩, hsu⟩
#print axioms op114_ax3_mirror_fixes_nullgate

/-- Every null-gate world is a Navigation witness (the repository's NULL gate law at row 2). -/
theorem op114_ax3_nullgate_witness (R : Nat) (h : op114_ax3_NullGateWorld R) : GSTNavigationWitness R :=
  gstNavigationWitness_of_digit_carry_zero R 2 h.1 h.2
#print axioms op114_ax3_nullgate_witness

theorem op114_ax3_power_worlds : ∀ k : Nat, k < 9 →
    (((4^k % 27) / 9 ≠ 2 ∧ (4 * ((4^k % 27) % 9) / 9 + (4^k % 27) / 9) % 3 = 2) ↔ k = 4) ∧
    (((4^k % 27) / 9 = 2 ∧ 4 * ((4^k % 27) % 9) / 9 = 0) ↔ k = 6) ∧
    (((4^k % 27) / 9 = 2 ∧ (4 * ((4^k % 27) % 9) / 9 + (4^k % 27) / 9) % 3 ≠ 2) ↔ k = 7) := by decide
#print axioms op114_ax3_power_worlds

theorem op114_ax3_power_creation (K : Nat) : op114_ax3_CreationWorld (4^K) ↔ K % 9 = 4 := by
  have hc := op114_ax3_class_cell (4^K) (4^K % 27) rfl
  rw [four_pow_mod27] at hc
  have hout : digit3 (4 * 4^K) 2 = (4 * (4^(K % 9) % 27 % 9) / 9 + 4^(K % 9) % 27 / 9) % 3 := by
    rw [op114_pf_cell_horizontal, hc.1, hc.2]
    exact op114_ax3_output_mod _ _
  rw [op114_ax3_CreationWorld, (op114_ax3_event_cell _ 2).1, hout, hc.1]
  exact (op114_ax3_power_worlds (K % 9) (Nat.mod_lt _ (by decide))).1
#print axioms op114_ax3_power_creation

theorem op114_ax3_power_nullgate (K : Nat) : op114_ax3_NullGateWorld (4^K) ↔ K % 9 = 6 := by
  have hc := op114_ax3_class_cell (4^K) (4^K % 27) rfl
  rw [four_pow_mod27] at hc
  rw [op114_ax3_NullGateWorld, hc.1, hc.2]
  exact (op114_ax3_power_worlds (K % 9) (Nat.mod_lt _ (by decide))).2.1
#print axioms op114_ax3_power_nullgate

/-- **THE POWER WORLDS mod 27**: creation world exactly for `K ≡ 4 (mod 9)` (`4^4 ≡ 13`), null-gate world
exactly for `K ≡ 6` (`19`), cancellation world exactly for `K ≡ 7` (`22`). -/
theorem op114_ax3_power_cancellation (K : Nat) : op114_ax3_CancellationWorld (4^K) ↔ K % 9 = 7 := by
  have hc := op114_ax3_class_cell (4^K) (4^K % 27) rfl
  rw [four_pow_mod27] at hc
  have hout : digit3 (4 * 4^K) 2 = (4 * (4^(K % 9) % 27 % 9) / 9 + 4^(K % 9) % 27 / 9) % 3 := by
    rw [op114_pf_cell_horizontal, hc.1, hc.2]
    exact op114_ax3_output_mod _ _
  rw [op114_ax3_CancellationWorld, (op114_ax3_event_cell _ 2).2.1, hout, hc.1]
  exact (op114_ax3_power_worlds (K % 9) (Nat.mod_lt _ (by decide))).2.2
#print axioms op114_ax3_power_cancellation

/-! ## 6. The quiet world: pure cancellation whose every branch creates -/

/-- **QUIET WORLD**: no row carries a digit two. -/
def op114_ax3_Quiet (X : Nat) : Prop := ∀ q : Nat, digit3 X q ≠ 2

/-- **THE QUIET-WORLD THEOREM.** -/
theorem op114_ax3_quiet_world (X : Nat) (hX : op114_ax3_Quiet X) (p : Nat) :
    (digit3 X p = 0 ∨ digit3 X p = 1) ∧
    (pbRowEvent X p = GSTOmegaEvent.create ∨ pbRowEvent X p = GSTOmegaEvent.neither) ∧
    (1 ≤ op114_ax3_twoTrit X p ∧ digit3 (op114_ax3_lift X p (op114_ax3_twoTrit X p)) p = 2) ∧
    digit3 (4 * op114_ax3_lift X p (op114_ax3_creationTrit X p)) p = 2 ∧
    (∀ t : Nat, t < 3 → digit3 (4 * op114_ax3_lift X p t) p = 2 → t = op114_ax3_creationTrit X p) ∧
    (digit3 (4 * X) p = 2 ↔ op114_ax3_creationTrit X p = 0) := by
  have hd := hX p
  have hlt := op114_pf_digit3_lt_three X p
  obtain ⟨t, ht, h2, huniq⟩ := op114_ax3_exactly_once X p
  have htc : t = op114_ax3_creationTrit X p :=
    (huniq _ (op114_ax3_creationTrit_lt X p)
      ((op114_ax3_creates_iff X p _).2 (Nat.mod_eq_of_lt (op114_ax3_creationTrit_lt X p)))).symm
  rw [htc] at h2
  have hlift0 : op114_ax3_lift X p 0 = X := by
    unfold op114_ax3_lift
    omega
  refine ⟨by omega, ?_, ⟨?_, ?_⟩, h2, ?_, ?_⟩
  · by_cases ho : digit3 (4 * X) p = 2
    · exact Or.inl (((op114_ax3_event_cell X p).1).2 ⟨hd, ho⟩)
    · exact Or.inr ((op114_ax3_event_neither X p).2 ⟨hd, ho⟩)
  · unfold op114_ax3_twoTrit
    omega
  · rw [op114_ax3_lift_digit]
    unfold op114_ax3_twoTrit
    omega
  · intro t' ht' h2'
    have h9 := (op114_ax3_creates_iff X p t').1 h2'
    rw [Nat.mod_eq_of_lt ht'] at h9
    exact h9
  · constructor
    · intro ho
      have h0 : digit3 (4 * op114_ax3_lift X p 0) p = 2 := by
        rw [hlift0]; exact ho
      have h9 := (op114_ax3_creates_iff X p 0).1 h0
      rw [Nat.zero_mod] at h9
      exact h9.symm
    · intro h0
      have h0' := h2
      rw [h0, hlift0] at h0'
      exact h0'
#print axioms op114_ax3_quiet_world

/-- **A DOUBLY QUIET WORLD IS A WORLD OF PURE CANCELLATION WHOSE EVERY BRANCH CREATES IN A PROPER LIFT.** -/
theorem op114_ax3_doubly_quiet (X : Nat) (hX : op114_ax3_Quiet X) (h4X : op114_ax3_Quiet (4 * X)) (p : Nat) :
    digit3 (4 * X) p ≠ 2 ∧ op114_ax3_creationTrit X p ≠ 0 ∧ 1 ≤ op114_ax3_creationTrit X p ∧
      digit3 (4 * op114_ax3_lift X p (op114_ax3_creationTrit X p)) p = 2 := by
  have h := op114_ax3_quiet_world X hX p
  have ho := h4X p
  have hne : op114_ax3_creationTrit X p ≠ 0 := fun h0 => ho ((h.2.2.2.2.2).2 h0)
  exact ⟨ho, hne, by omega, h.2.2.2.1⟩
#print axioms op114_ax3_doubly_quiet

/-- **THE TAIL LAW.**  Beyond the last digit of `4 * X` the cell is `(0, 0)`: the creating trit is `2` and the
creation is the SURVIVE of the two-carrying lift. -/
theorem op114_ax3_tail (X p : Nat) (h : 4 * X < 3^p) :
    digit3 X p = 0 ∧ carry4 X p = 0 ∧ op114_ax3_creationTrit X p = 2 ∧ op114_ax3_twoTrit X p = 2 ∧
      pbRowEvent (op114_ax3_lift X p 2) p = GSTOmegaEvent.survive := by
  have hX : X < 3^p := by omega
  have hd : digit3 X p = 0 := by
    unfold digit3
    rw [Nat.div_eq_of_lt hX]
  have hc : carry4 X p = 0 := by
    unfold carry4
    rw [Nat.mod_eq_of_lt hX, Nat.div_eq_of_lt h]
  refine ⟨hd, hc, ?_, ?_, ?_⟩
  · unfold op114_ax3_creationTrit
    omega
  · unfold op114_ax3_twoTrit
    omega
  · have hdtwo : digit3 (op114_ax3_lift X p 2) p = 2 := by
      rw [op114_ax3_lift_digit]
      omega
    have hcre : digit3 (4 * op114_ax3_lift X p 2) p = 2 := by
      rw [op114_ax3_lift_output]
      omega
    exact (op114_ax3_event_cell _ p).2.2.2 ⟨hdtwo, hcre⟩
#print axioms op114_ax3_tail

/-! ## 7. The quiet exponents 1 and 4: which lift creates at which row -/

theorem op114_ax3_quiet_four : op114_ax3_Quiet 4 := by
  intro q
  by_cases hq : q < 2
  · have h : ∀ q : Nat, q < 2 → digit3 4 q ≠ 2 := by decide
    exact h q hq
  · have hq2 : 2 ≤ q := by omega
    have hlt : 4 < 3^q :=
      Nat.lt_of_lt_of_le (by decide : 4 < 3^2) (Nat.pow_le_pow_right (by decide : 0 < 3) hq2)
    unfold digit3
    rw [Nat.div_eq_of_lt hlt]
    decide
#print axioms op114_ax3_quiet_four

theorem op114_ax3_quiet_256 : op114_ax3_Quiet 256 := by
  intro q
  by_cases hq : q < 6
  · have h : ∀ q : Nat, q < 6 → digit3 256 q ≠ 2 := by decide
    exact h q hq
  · have hq6 : 6 ≤ q := by omega
    have hlt : 256 < 3^q :=
      Nat.lt_of_lt_of_le (by decide : 256 < 3^6) (Nat.pow_le_pow_right (by decide : 0 < 3) hq6)
    unfold digit3
    rw [Nat.div_eq_of_lt hlt]
    decide
#print axioms op114_ax3_quiet_256

/-- **THE QUIET EXPONENT 1** (`4 = 11₃`): the creation is carried by the base world itself at row 1 (the cell
`(1,1)`, so `4^2 = 121₃` shows the two), by the lift `t = 1` at row 0 and 2, and by the lift `t = 2` at every
row `p ≥ 3`. -/
theorem op114_ax3_instance_k1 :
    op114_ax3_creationTrit 4 0 = 1 ∧ op114_ax3_creationTrit 4 1 = 0 ∧ op114_ax3_creationTrit 4 2 = 1 ∧
      digit3 (4^2) 1 = 2 := by decide
#print axioms op114_ax3_instance_k1

theorem op114_ax3_instance_k1_tail (p : Nat) (hp : 3 ≤ p) : op114_ax3_creationTrit 4 p = 2 := by
  have h16 : 4 * 4 = 16 := by decide
  have hlt : 4 * 4 < 3 ^ p := by
    rw [h16]
    exact Nat.lt_of_lt_of_le (by decide : 16 < 3^3) (Nat.pow_le_pow_right (by decide : 0 < 3) hp)
  have h := op114_ax3_tail 4 p hlt
  exact h.2.2.1
#print axioms op114_ax3_instance_k1_tail

/-- **THE QUIET EXPONENT 4** (`256 = 100111₃`): the creation is carried by the base world at rows 1 and 2 (cells
`(1,1)`, so `4^5 = 1101221₃` shows the two at rows 1 and 2), by the lift `t = 1` at rows 0, 3, 5, 6, by the
lift `t = 2` at row 4 and at every row `p ≥ 7`. -/
theorem op114_ax3_instance_k4 :
    op114_ax3_creationTrit 256 0 = 1 ∧ op114_ax3_creationTrit 256 1 = 0 ∧ op114_ax3_creationTrit 256 2 = 0 ∧
      op114_ax3_creationTrit 256 3 = 1 ∧ op114_ax3_creationTrit 256 4 = 2 ∧ op114_ax3_creationTrit 256 5 = 1 ∧
      op114_ax3_creationTrit 256 6 = 1 ∧ digit3 (4^5) 1 = 2 ∧ digit3 (4^5) 2 = 2 := by decide
#print axioms op114_ax3_instance_k4

theorem op114_ax3_instance_k4_tail (p : Nat) (hp : 7 ≤ p) : op114_ax3_creationTrit 256 p = 2 := by
  have h4 : 4 * 256 = 1024 := by decide
  have hlt : 4 * 256 < 3 ^ p := by
    rw [h4]
    exact Nat.lt_of_lt_of_le (by decide : 1024 < 3^7) (Nat.pow_le_pow_right (by decide : 0 < 3) hp)
  have h := op114_ax3_tail 256 p hlt
  exact h.2.2.1
#print axioms op114_ax3_instance_k4_tail

theorem op114_ax3_k4_is_creation_world : op114_ax3_CreationWorld (4^4) :=
  (op114_ax3_power_creation 4).2 (by decide)
#print axioms op114_ax3_k4_is_creation_world
