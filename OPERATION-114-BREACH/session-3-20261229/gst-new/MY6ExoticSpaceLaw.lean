-- Operation 114, seat MY6 (wave 19): THE EXOTIC SPACE OF TERNARY AS ONE TYPED OBJECT (Boss's unexecuted
-- move 6 of BOSS-PALETTE §5), ITS SECTORS, AND ITS TRANSPORT LAW.
--   HH:16  "Work inside the proposed exotic ternary space and its worlds. GST is conceived as infinite,
--          dimensionless, complex and non-Euclidean ... GST graph, causality, cardinal arithmetic, seven axes,
--          GST+/ALT−/NULL and cosmological waves are part of the proposed geometry. The typed graph/carry/
--          Worldtrace objects below are the source-backed pieces. Do not advertise the unified space as a
--          finished formal construction."
-- WHAT THIS FILE IS: a typed bundle of the seven axes for the canonical world; NOT a finished formal
-- construction of the unified space.  `ExoticSpace` is one structure whose fields are the repository's laws
-- S1..S7 INSTANTIATED on the world `4^(3^s * b)` (each field names its law), plus the three sectors as the
-- repository's classifier `gstSpaceAt`.  Nothing is baked into a definition: every sector law and every
-- transport statement below is a theorem about the fields.
-- WHAT IS NOT HERE: the dimensionless non-Euclidean geometry itself, the cosmological waves as one object,
-- and any conclusion on the target (every 4^K, K >= 5, carries a ternary digit 2).  §3 names the one
-- proposed sector law that the repository's own definitions refute (Boss's Principle 4: no global GST+/ALT−
-- mirror); §4 names the exact unpaid premise of the transport law.
-- LABELS: every theorem carries LABEL: RESTATEMENT (of which theorem) or LABEL: NEW (which modules it composes).
-- Repository mathematics only: ErdosTernary2.lean, S1NavigationParadox, S2MirrorLaw, S3ResidueNavigationLaw,
-- S4OdometerCutLaw, S5WorldtraceTailLaw, S6GhostRayLockLaw, S7OmegaObservedDigitLaw, MX3BadSpaceFixedPointLaw,
-- MY7PiTransformLaw, AX2HorizonDimensionLaw.  Tactics: core Lean only (exact, intro, rw, refine, obtain,
-- rcases, induction, by_cases, unfold, decide on closed numerals and on the 12 signed cells, omega).
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import S5WorldtraceTailLaw
import S6GhostRayLockLaw
import S7OmegaObservedDigitLaw
import MX3BadSpaceFixedPointLaw
import MY7PiTransformLaw
import AX2HorizonDimensionLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. Cells, events and worlds -/

/-- The canonical world at scale `s`: the orbit of `4^(3^s * b)`. -/
def my6Power (s b : Nat) : Nat := 4^(3^s * b)

/-- A cell `(C, d)` — carry and ternary digit — as an Ω state.  Only the parent cell is nonzero; the event
of a state (L8034) reads nothing else, so this is "the event of a cell". -/
def my6CellState (C d : Nat) : GSTOmegaState where
  paradoxEnergy := 0
  descent := 0
  childCarry := 0
  childDigit := 0
  affineCarry := 0
  parentCarry := C
  parentDigit := d
  bridgeResidue := 0
  cascadeDepth := 0

/-- The event of a cell `(C, d)`: CREATE, DESTROY, SURVIVE or NEITHER. -/
def my6CellEvent (C d : Nat) : GSTOmegaEvent := gstOmegaEventOfState (my6CellState C d)

/-- LABEL: RESTATEMENT (definitional; S2 `gst_omega_event_of_state_eq_if` reads the parent cell only):
the event of a state is the event of its parent cell. -/
theorem my6_event_of_state (w : GSTOmegaState) :
    gstOmegaEventOfState w = my6CellEvent w.parentCarry w.parentDigit := rfl

/-- A cell is MIRROR-MOVING when the event mirror does not fix its event (CREATE or DESTROY, L8087). -/
def my6Moving (C d : Nat) : Prop := (my6CellEvent C d).mirror ≠ my6CellEvent C d

/-- Row `p` of a world `R` is mirror-moving. -/
def my6RowMoving (R p : Nat) : Prop := my6Moving (gstCarry R p) (gstDigit R p)

/-- The bad window: rows `a .. a+n-1` of the world `R` are bad cells (MX3's cell predicate L4996: no digit
two in NULL or GST+). -/
def my6WindowBad (R a n : Nat) : Prop := ∀ j, j < n → GSTBadPair (gstCarry R (a + j)) (gstDigit R (a + j))

/-- A source at horizon `H`: AX2's horizon set (exponent classes below `3^(H+1)` whose physical word is
quiet up to `H`; `x ∈ op114_pd_surv H` iff this, `ax2_fibre`). -/
def my6Source (H x : Nat) : Prop := x < 3^(H+1) ∧ ax2Quiet H x

/-- The Π-stable bad approximation at level `N` (MY7's Π-stable sector cut at depth `N`): every cell of
the orbit of `w`, of its mirror `Π w` and of every further Π-image is bad through the first `N` steps. -/
def my6StableApprox (A N : Nat) (w : GSTOmegaState) : Prop := ∀ n, mx3BadApprox A N (my7MirrorPow n w)

/-! ## 1. THE TYPED OBJECT: the seven axes instantiated on the canonical world, with its sectors -/

/-- **THE EXOTIC SPACE OF TERNARY AS ONE TYPED OBJECT** (HH:16).  One structure whose data is the chart
`(scale, origin)` of the canonical world `4^(3^scale * origin)` and whose fields are the seven laws, each
INSTANTIATED on that world: axis 1 S1 Navigation/Paradox, axis 2 S2 mirror, axis 3 S3 residue navigation,
axis 4 S4 odometer cut, axis 5 S5 Worldtrace tail, axis 6 S6 GhostRay lock, axis 7 S7 observed digit — and
the three sectors GST+ / ALT− / NULL as the repository's classifier `gstSpaceAt` on the world's rows.
A typed bundle of the seven axes; NOT a finished formal construction of the unified space. -/
structure ExoticSpace : Type where
  /-- the scale of the chart. -/
  scale : Nat
  /-- the origin class: the world is the orbit of `4^(3^scale * origin)`. -/
  origin : Nat
  /-- the hypothesis the laws of S1, S3, S7 and the Ω projection carry (`1 ≤ s`). -/
  one_le : 1 ≤ scale
  /-- AXIS 1 — Navigation / Paradox (S1): at every depth `K`, the Paradox Past of the world's Navigation
  state is the perfect-power residue of the origin prefix minus one. -/
  past : ∀ K, 1 + gstParadoxPast scale (gstNavigationConstant scale origin) K
      = 4^(3^scale * (origin % 3^K)) % 3^(scale+1+K)
  /-- AXIS 2 — the mirror (S2): on every cell of the world the event mirror is an involution, its active
  fixed class is exactly SURVIVE, and it exchanges CREATE and DESTROY. -/
  mirror : ∀ j, let e := my6CellEvent (gstCarry (4^(3^scale * origin)) j) (gstDigit (4^(3^scale * origin)) j)
      e.mirror.mirror = e ∧ (e.Active ∧ e.mirror = e ↔ e = GSTOmegaEvent.survive) ∧
      (e = GSTOmegaEvent.create → e.mirror = GSTOmegaEvent.destroy) ∧
      (e = GSTOmegaEvent.destroy → e.mirror = GSTOmegaEvent.create)
  /-- AXIS 3 — residue navigation (S3): the world's Navigation state is navigated by the residue class of
  its origin modulo 27 (class equation and class transport). -/
  residue : gstNavigationConstant scale origin % 27 = gstNavigationConstant scale (origin % 27) % 27 ∧
    ∀ r v, origin % 27 = r → gstNavigationConstant scale r % 27 = v →
      gstNavigationConstant scale origin % 27 = v
  /-- AXIS 4 — the odometer cut law (S4): the Navigation Constant recurrence at every cut, and the bridge
  that identifies row `k` of the Navigation state with row `scale+k+1` of the world itself. -/
  odometer : (∀ a k m, origin = a + 3^k * m →
      gstDigitS (gstNavigationConstant scale origin) k
        = (gstDigitS (gstNavigationConstant scale a) k + m % 3) % 3) ∧
    ∀ k, gstDigitS (gstNavigationConstant scale origin) k = gstDigitS (4^(3^scale * origin)) (scale + k + 1)
  /-- AXIS 5 — the Worldtrace tail law (S5): the scale-zero worlds `4^(1+3m)` of the space are the chart
  `4 + 252·H m`, and from row 2 on their rows are the rows of the Worldtrace tail `28·H m`. -/
  worldtrace : (∀ m, 4^(1 + 3 * m) = 4 + 252 * op114_s5_wtTail m) ∧
    ∀ m q, gstDigitS (4^(1 + 3 * m)) (q + 2) = gstDigitS (28 * op114_s5_wtTail m) q
  /-- AXIS 6 — the GhostRay lock (S6): the world's orbit on the unit sheet of the graph reads the x4 carry
  and the ternary digit of the world itself; conditional on a ghost ray `u`, the tower lock at every
  level `t ≥ 2` (the hypothesis `GhostRay u` is named, not discharged). -/
  lock : (∀ p, (GSTGraphV2InfiniteControl.graph 1 (3^scale * origin) p).seven.carry = carry4 (4^(3^scale * origin)) p ∧
      (GSTGraphV2InfiniteControl.graph 1 (3^scale * origin) p).seven.digit = digit3 (4^(3^scale * origin)) p) ∧
    ∀ u, GSTGhostRay.GhostRay u → ∀ t, 2 ≤ t →
      ∃ m, 2 * (u * GSTCanonicalTailLTE.lteCoeff t) + 9
        = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(t+1) * m
  /-- AXIS 7 — the observed digit (S7): the LTE cut row `scale+1` of the world carries carry zero and the
  origin's own trit; a digit-two origin makes that cell a Happy Gate. -/
  observed : carry4 (4^(3^scale * origin)) (scale + 1) = 0 ∧
    digit3 (4^(3^scale * origin)) (scale + 1) = origin % 3 ∧
    (origin % 3 = 2 → HappyCell (carry4 (4^(3^scale * origin)) (scale + 1))
      (digit3 (4^(3^scale * origin)) (scale + 1)))
  /-- THE SECTORS: every row of the world is in GST+, ALT− or NULL (`gstSpaceAt`, L4778). -/
  sectors : ∀ p, gstSpaceAt (4^(3^scale * origin)) p = GSTSpace.gstPlus ∨
    gstSpaceAt (4^(3^scale * origin)) p = GSTSpace.altMinus ∨
    gstSpaceAt (4^(3^scale * origin)) p = GSTSpace.null

/-- The world of a typed exotic space. -/
def ExoticSpace.world (E : ExoticSpace) : Nat := 4^(3^E.scale * E.origin)

/-- The Navigation state of a typed exotic space. -/
def ExoticSpace.nav (E : ExoticSpace) : Nat := gstNavigationConstant E.scale E.origin

/-- The sector GST+ of a typed exotic space, as a predicate on its rows. -/
def ExoticSpace.plus (E : ExoticSpace) (p : Nat) : Prop := gstSpaceAt E.world p = GSTSpace.gstPlus

/-- The sector ALT− of a typed exotic space. -/
def ExoticSpace.altMinus (E : ExoticSpace) (p : Nat) : Prop := gstSpaceAt E.world p = GSTSpace.altMinus

/-- The sector NULL of a typed exotic space. -/
def ExoticSpace.null (E : ExoticSpace) (p : Nat) : Prop := gstSpaceAt E.world p = GSTSpace.null

/-! ## 2. The cut row of a world (S7's gate-row law at `k = j = 0`) -/

/-- LABEL: NEW (S7 `op114_s7_gate_row_cut_digit` x `op114_s7_gate_row_eq_succ` at `k = j = 0`): the LTE cut
row `s+1` of the world carries the origin's own trit. -/
theorem my6_cut_digit (s b : Nat) : digit3 (my6Power s b) (s + 1) = b % 3 := by
  have h := op114_s7_gate_row_cut_digit s 0 b 0
  rw [op114_s7_gate_row_eq_succ, Nat.add_zero, Nat.pow_zero, Nat.div_one] at h
  exact h

/-- LABEL: NEW (S7 `op114_s7_gate_row_cut_carry_zero` x `op114_s7_gate_row_eq_succ` at `k = j = 0`): for
`1 ≤ s` the LTE cut row `s+1` of the world carries carry zero — a NULL cell. -/
theorem my6_cut_carry_zero (s b : Nat) (hs : 1 ≤ s) : carry4 (my6Power s b) (s + 1) = 0 := by
  have h := op114_s7_gate_row_cut_carry_zero s 0 b 0 (by simpa using hs)
  rw [op114_s7_gate_row_eq_succ, Nat.add_zero, Nat.pow_zero, Nat.div_one] at h
  exact h

/-- LABEL: NEW (S7 `op114_s7_gate_row_happy` x `op114_s7_gate_row_eq_succ` at `k = j = 0`): for `1 ≤ s`, a
digit-two origin makes the cut row `s+1` of the world a Happy Gate (digit two with carry zero). -/
theorem my6_cut_happy (s b : Nat) (hs : 1 ≤ s) (hb : b % 3 = 2) :
    HappyCell (carry4 (my6Power s b) (s + 1)) (digit3 (my6Power s b) (s + 1)) := by
  have h := op114_s7_gate_row_happy s 0 b 0 (by simpa using hs) (by simpa [Nat.div_one] using hb)
  rw [op114_s7_gate_row_eq_succ, Nat.add_zero, Nat.pow_zero, Nat.div_one] at h
  exact h

/-! ## 3. (a) INSTANCE: the canonical world at scale `s` is an exotic space -/

/-- LABEL: NEW as a typed object (the bundle); each field is a RESTATEMENT of the law it names, applied to
`(s, b)`: `past` = S1 `op114_s1_paradox_past_navigation_power_residueS`; `mirror` = L8078, L8083, L8089 and
S2 `gst_mirror_exchanges_create_destroy`; `residue` = S3 `op114_s3_class_mod27`, `op114_s3_class_transport`;
`odometer` = S4 `op114_s4_navigation_cut_law_via_odometerS`, `op114_s4_navigation_digit_is_power_digit`;
`worldtrace` = S5 `op114_s5_dust_chart`, `op114_s5_dust_row_shift`; `lock` = S6 `op114_s6_unit_graph_carry_digit`,
`op114_s6_ghost_lock_nat` (hypothesis `GhostRay u` carried, not discharged); `observed` = §2; `sectors` = L4778.
Hypothesis `1 ≤ s` is the one S1, S3, S7 and the Ω projection carry. -/
def my6Canonical (s b : Nat) (hs : 1 ≤ s) : ExoticSpace where
  scale := s
  origin := b
  one_le := hs
  past := fun K => op114_s1_paradox_past_navigation_power_residueS s b K hs
  mirror := fun j =>
    have hw : gstOmegaEventOfState (my6CellState (gstCarry (4^(3^s * b)) j) (gstDigit (4^(3^s * b)) j))
        = my6CellEvent (gstCarry (4^(3^s * b)) j) (gstDigit (4^(3^s * b)) j) := rfl
    ⟨gst_omega_event_mirror_involutive _, gst_omega_active_mirror_fixed_iff_survive _,
      gst_mirror_exchanges_create_destroy (my6CellState _ _)⟩
  residue := ⟨op114_s3_class_mod27 s b hs, fun r v hb hr => op114_s3_class_transport s b r v hs hb hr⟩
  odometer := ⟨fun a k m hb => by rw [hb]; exact op114_s4_navigation_cut_law_via_odometerS s a k m,
    fun k => op114_s4_navigation_digit_is_power_digit s b k⟩
  worldtrace := ⟨fun m => op114_s5_dust_chart m, fun m q => op114_s5_dust_row_shift m q⟩
  lock := ⟨fun p => op114_s6_unit_graph_carry_digit (3^s * b) p, fun u hg t ht => op114_s6_ghost_lock_nat u hg t ht⟩
  observed := ⟨my6_cut_carry_zero s b hs, my6_cut_digit s b, fun hb => my6_cut_happy s b hs hb⟩
  sectors := fun p => by
    unfold gstSpaceAt
    by_cases h0 : gstCarry (4^(3^s * b)) p = 0
    · simp [h0]
    · by_cases h3 : gstCarry (4^(3^s * b)) p = 3
      · simp [h3]
      · simp [h0, h3]

/-- LABEL: RESTATEMENT (definitional): the data of the canonical instance. -/
theorem my6Canonical_scale (s b : Nat) (hs : 1 ≤ s) : (my6Canonical s b hs).scale = s := rfl

/-- LABEL: RESTATEMENT (definitional): the data of the canonical instance. -/
theorem my6Canonical_origin (s b : Nat) (hs : 1 ≤ s) : (my6Canonical s b hs).origin = b := rfl

/-- LABEL: RESTATEMENT (definitional): the data of the canonical instance. -/
theorem my6Canonical_world (s b : Nat) (hs : 1 ≤ s) : (my6Canonical s b hs).world = my6Power s b := rfl

/-! ## 4. (b) SECTORS: partition, and what the mirror really does to them -/

/-- LABEL: RESTATEMENT (of `gstSpaceAt`, L4778, read through `gstCarry`): the classifier by sectors. -/
theorem my6_space_eq (R p : Nat) :
    (gstSpaceAt R p = GSTSpace.gstPlus ↔ gstCarry R p = 3) ∧
    (gstSpaceAt R p = GSTSpace.null ↔ gstCarry R p = 0) ∧
    (gstSpaceAt R p = GSTSpace.altMinus ↔ gstCarry R p = 1 ∨ gstCarry R p = 2) := by
  have hlt : gstCarry R p < 4 := gst_carryS_lt_four_allS R p
  unfold gstSpaceAt
  by_cases h0 : gstCarry R p = 0
  · rw [if_pos h0]
    exact ⟨⟨fun h => absurd h (show ¬ (GSTSpace.null = GSTSpace.gstPlus) by decide),
      fun h => absurd h (show ¬ (gstCarry R p = 3) by omega)⟩,
      ⟨fun _ => h0, fun _ => rfl⟩,
      fun h => absurd h (show ¬ (GSTSpace.null = GSTSpace.altMinus) by decide),
      fun h => absurd h (show ¬ (gstCarry R p = 1 ∨ gstCarry R p = 2) by omega)⟩
  · by_cases h3 : gstCarry R p = 3
    · rw [if_neg h0, if_pos h3]
      exact ⟨⟨fun _ => h3, fun _ => rfl⟩,
        ⟨fun h => absurd h (show ¬ (GSTSpace.gstPlus = GSTSpace.null) by decide),
        fun h => absurd h (show ¬ (gstCarry R p = 0) from h0)⟩,
        fun h => absurd h (show ¬ (GSTSpace.gstPlus = GSTSpace.altMinus) by decide),
        fun h => absurd h (show ¬ (gstCarry R p = 1 ∨ gstCarry R p = 2) by omega)⟩
    · rw [if_neg h0, if_neg h3]
      exact ⟨⟨fun h => absurd h (show ¬ (GSTSpace.altMinus = GSTSpace.gstPlus) by decide),
        fun h => absurd h (show ¬ (gstCarry R p = 3) from h3)⟩,
        ⟨fun h => absurd h (show ¬ (GSTSpace.altMinus = GSTSpace.null) by decide),
        fun h => absurd h (show ¬ (gstCarry R p = 0) from h0)⟩,
        fun _ => by omega, fun _ => rfl⟩

/-- LABEL: RESTATEMENT (of `gstSpaceAt`, L4778): the three sectors partition the rows of any world. -/
theorem my6_partition (R p : Nat) : gstSpaceAt R p = GSTSpace.gstPlus ∨
    gstSpaceAt R p = GSTSpace.altMinus ∨ gstSpaceAt R p = GSTSpace.null := by
  unfold gstSpaceAt
  by_cases h0 : gstCarry R p = 0
  · simp [h0]
  · by_cases h3 : gstCarry R p = 3
    · simp [h3]
    · simp [h0, h3]

/-- LABEL: RESTATEMENT (of `gstSpaceAt`, L4778): the three sectors are pairwise disjoint. -/
theorem my6_disjoint (R p : Nat) : ¬ (gstSpaceAt R p = GSTSpace.gstPlus ∧ gstSpaceAt R p = GSTSpace.altMinus) ∧
    ¬ (gstSpaceAt R p = GSTSpace.gstPlus ∧ gstSpaceAt R p = GSTSpace.null) ∧
    ¬ (gstSpaceAt R p = GSTSpace.altMinus ∧ gstSpaceAt R p = GSTSpace.null) := by
  exact ⟨fun h => GSTSpace.noConfusion (h.1.symm.trans h.2), fun h => GSTSpace.noConfusion (h.1.symm.trans h.2),
    fun h => GSTSpace.noConfusion (h.1.symm.trans h.2)⟩

/-- LABEL: NEW (the typed object carries its partition): the sectors of an exotic space are exactly the
rows of its world, and disjoint. -/
theorem my6_sectors (E : ExoticSpace) (p : Nat) :
    (E.plus p ∨ E.altMinus p ∨ E.null p) ∧ ¬ (E.plus p ∧ E.altMinus p) ∧ ¬ (E.plus p ∧ E.null p) ∧
    ¬ (E.altMinus p ∧ E.null p) :=
  ⟨E.sectors p, (my6_disjoint E.world p).1, (my6_disjoint E.world p).2.1, (my6_disjoint E.world p).2.2⟩

/-- LABEL: NEW (decidable cell law on L8034/L8066): every NULL cell is mirror-fixed. -/
theorem my6_cell_null_fixed (d : Nat) (hd : d < 3) : ¬ my6Moving 0 d := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  unfold my6Moving
  rcases hd' with h | h | h <;> subst h <;> decide

/-- LABEL: NEW (decidable cell law on L8034/L8066): every GST+ cell is mirror-fixed. -/
theorem my6_cell_gstPlus_fixed (d : Nat) (hd : d < 3) : ¬ my6Moving 3 d := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  unfold my6Moving
  rcases hd' with h | h | h <;> subst h <;> decide

/-- LABEL: NEW (decidable cell law on L8034/L8066): the digit-two cell of ALT− is mirror-moving. -/
theorem my6_cell_altMinus_two_moves (C : Nat) (hC : C = 1 ∨ C = 2) : my6Moving C 2 := by
  rcases hC with h | h <;> subst h <;> unfold my6Moving <;> decide

/-- LABEL: NEW (decidable cell law on L8034/L8066): in ALT− exactly one of the two digits below two moves. -/
theorem my6_cell_altMinus_xor (C : Nat) (hC : C = 1 ∨ C = 2) :
    (my6Moving C 0 ↔ ¬ my6Moving C 1) := by
  rcases hC with h | h <;> subst h <;> unfold my6Moving <;> decide

/-- LABEL: NEW (S2 mirror x `gstSpaceV2S` L12037; the 12 signed cells by kernel `decide`): a mirror-moving
cell lies in ALT− — the mirror moves nothing in NULL or GST+. -/
theorem my6_moving_altMinus (C d : Nat) (hC : C < 4) (hd : d < 3) (hm : my6Moving C d) :
    gstSpaceV2S C = GSTSpaceV2S.altMinus := by
  have hC' : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  unfold my6Moving at hm
  rcases hC' with h | h | h | h <;> rcases hd' with h' | h' | h' <;> subst h <;> subst h' <;>
    unfold gstSpaceV2S <;> first
    | exact absurd (by decide) hm
    | decide

/-- LABEL: NEW (S2 mirror x `gstSpaceAt` x L14671/L14678): a mirror-moving row of any world lies in ALT−. -/
theorem my6_row_moving_altMinus (R p : Nat) (h : my6RowMoving R p) :
    gstSpaceAt R p = GSTSpace.altMinus := by
  have hC : gstCarry R p < 4 := gst_carryS_lt_four_allS R p
  have hd : gstDigit R p < 3 := gst_digitS_lt_three_allS R p
  have hcell : gstSpaceV2S (gstCarry R p) = GSTSpaceV2S.altMinus := my6_moving_altMinus _ _ hC hd h
  unfold gstSpaceV2S at hcell
  by_cases h0 : gstCarry R p = 0
  · rw [if_pos h0] at hcell; exact GSTSpaceV2S.noConfusion hcell
  · by_cases h3 : gstCarry R p = 3
    · rw [if_neg h0, if_pos h3] at hcell; exact GSTSpaceV2S.noConfusion hcell
    · rw [if_neg h0, if_neg h3] at hcell
      have h12 : gstCarry R p = 1 ∨ gstCarry R p = 2 := by omega
      unfold gstSpaceAt
      rw [if_neg h0, if_neg h3]

/-- LABEL: NEW (S2 mirror x `gstSpaceAt`): every row of NULL or GST+ is mirror-fixed — "NULL / GST+ =
mirror-fixed spaces" (P38:277-278), on the world's rows. -/
theorem my6_row_fixed_of_null_or_plus (R p : Nat) (h : gstSpaceAt R p = GSTSpace.null ∨ gstSpaceAt R p = GSTSpace.gstPlus) :
    ¬ my6RowMoving R p := by
  intro hm
  have := my6_row_moving_altMinus R p hm
  rcases h with h | h
  · exact GSTSpace.noConfusion (h.symm.trans this)
  · exact GSTSpace.noConfusion (h.symm.trans this)

/-- LABEL: NEW (the typed object carries its mirror law): in an exotic space the mirror moves only ALT− rows,
and fixes every NULL row and every GST+ row. -/
theorem my6_mirror_sectors (E : ExoticSpace) (p : Nat) :
    (my6RowMoving E.world p → E.altMinus p) ∧ ((E.null p ∨ E.plus p) → ¬ my6RowMoving E.world p) :=
  ⟨fun h => my6_row_moving_altMinus E.world p h, fun h => my6_row_fixed_of_null_or_plus E.world p h⟩

/-- LABEL: NEW (S2 raw SURVIVE law L8044 x `gstOutputDigit` L4874 x `gstSpaceAt`): a digit-two cell is
mirror-fixed (SURVIVE) exactly when it lies in NULL or GST+ — the Happy Gate; in ALT− it is moved. -/
theorem my6_digit_two_fixed_iff_gate (C d : Nat) (hC : C < 4) (hd : d < 3) (hd2 : d = 2) :
    ¬ my6Moving C d ↔ (C = 0 ∨ C = 3) := by
  have hC' : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  subst hd2
  rcases hC' with h | h | h | h <;> subst h
  · exact ⟨fun _ => Or.inl rfl, fun _ => my6_cell_null_fixed 2 hd⟩
  · exact ⟨fun hnm => absurd (my6_cell_altMinus_two_moves 1 (Or.inl rfl)) hnm, fun h => absurd h (by decide)⟩
  · exact ⟨fun hnm => absurd (my6_cell_altMinus_two_moves 2 (Or.inr rfl)) hnm, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => my6_cell_gstPlus_fixed 2 hd⟩

/-- LABEL: NEW (decidable cell law on L8034/L8066): the digit-two cell of ALT− is DESTROY, whose mirror is
CREATE; the digit-two cells of NULL and GST+ are SURVIVE, the mirror-fixed active event. -/
theorem my6_cell_digit_two_event (C : Nat) (hC : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3) :
    (my6CellEvent C 2 = GSTOmegaEvent.survive ↔ (C = 0 ∨ C = 3)) ∧
    (my6CellEvent C 2 = GSTOmegaEvent.destroy ↔ (C = 1 ∨ C = 2)) ∧
    (my6CellEvent C 2).mirror.mirror = my6CellEvent C 2 := by
  rcases hC with h | h | h | h <;> subst h <;> decide

/-- LABEL: NEW (Boss's Principle 4 — "no global GST+/ALT− mirror", DI:26-27, DI:173): the proposed sector
law "the mirror exchanges GST+ and ALT−" is refuted by the decide-checkable GST+ cell `(3, 2)`, which is
SURVIVE — the active mirror-FIXED event — and by `(3, 0)`, `(3, 1)`, which are NEITHER. -/
theorem my6_no_global_mirror :
    ¬ ∀ (C d : Nat), C < 4 → d < 3 → (my6Moving C d ↔ gstSpaceV2S C = GSTSpaceV2S.gstPlus) := by
  intro h
  have h1 := h 3 2 (by decide) (by decide)
  have h3 : gstSpaceV2S 3 = GSTSpaceV2S.gstPlus := by decide
  exact absurd (h1.mpr h3) (by unfold my6Moving; decide)

/-- LABEL: NEW (PB `pbMirrorCell_parentCarry` x `gstSpaceV2S`): the repository's mirror cell Π folds GST+
into NULL (a carry-three cell is mirrored to a carry-zero cell), fixes NULL and preserves ALT− as a set —
it never sends GST+ to ALT−. -/
theorem my6_pi_sector (w : GSTOmegaState) (hC : w.parentCarry < 4) :
    gstSpaceV2S (pbMirrorCell w).parentCarry =
      (if gstSpaceV2S w.parentCarry = GSTSpaceV2S.gstPlus then GSTSpaceV2S.null else gstSpaceV2S w.parentCarry) := by
  rw [pbMirrorCell_parentCarry]
  have hC' : w.parentCarry = 0 ∨ w.parentCarry = 1 ∨ w.parentCarry = 2 ∨ w.parentCarry = 3 := by omega
  rcases hC' with h | h | h | h <;> rw [h] <;> unfold gstSpaceV2S <;> decide

/-- LABEL: NEW (the GST graph's sector transition — "causality" of HH:16 as a local law of L6857/L12037):
GST+ is left exactly by a digit below two. -/
theorem my6_cell_gstPlus_left (C d : Nat) (hC : C < 4) (hd : d < 3) (hd2 : d ≠ 2) :
    gstSpaceV2S ((C + 4 * d) / 3) ≠ GSTSpaceV2S.gstPlus := by
  have hC' : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hC' with h | h | h | h <;> rcases hd' with h' | h' <;> subst h <;> subst h' <;>
    unfold gstSpaceV2S <;> decide

/-- LABEL: NEW (the sector transition law, second half): GST+ is entered exactly by a digit two outside NULL. -/
theorem my6_cell_gstPlus_enter (C d : Nat) (hC : C < 4) (hd : d < 3) (hd2 : d = 2) (hC0 : C ≠ 0) :
    gstSpaceV2S ((C + 4 * d) / 3) = GSTSpaceV2S.gstPlus := by
  have hC' : C = 1 ∨ C = 2 ∨ C = 3 := by omega
  rcases hC' with h | h | h <;> subst h <;> subst hd2 <;> unfold gstSpaceV2S <;> decide

/-- LABEL: NEW (the sector transition law, third part): NULL is left exactly by a nonzero digit. -/
theorem my6_cell_null_left (C d : Nat) (hC : C < 4) (hd : d < 3) (hd0 : d ≠ 0) :
    gstSpaceV2S ((C + 4 * d) / 3) ≠ GSTSpaceV2S.null := by
  have hC' : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hd' : d = 1 ∨ d = 2 := by omega
  rcases hC' with h | h | h | h <;> rcases hd' with h' | h' <;> subst h <;> subst h' <;>
    unfold gstSpaceV2S <;> decide

/-- LABEL: RESTATEMENT (definitional, L6857): the Ω step carries the cell mass into the next carry. -/
theorem my6_step_carry (A : Nat) (w : GSTOmegaState) :
    (gstOmegaStep A w).parentCarry = (w.parentCarry + 4 * w.parentDigit) / 3 := rfl

/-- LABEL: NEW (L6857 x L12037): along the world's orbit GST+ is left exactly by a digit below two. -/
theorem my6_gstPlus_left (A : Nat) (w : GSTOmegaState) (hd : w.parentDigit ≠ 2) (hd3 : w.parentDigit < 3)
    (hC : w.parentCarry < 4) : gstSpaceV2S (gstOmegaStep A w).parentCarry ≠ GSTSpaceV2S.gstPlus := by
  rw [my6_step_carry]
  exact my6_cell_gstPlus_left _ _ hC hd3 hd

/-- LABEL: NEW (L6857 x L12037): along the world's orbit GST+ is entered exactly by a digit two outside NULL. -/
theorem my6_gstPlus_enter (A : Nat) (w : GSTOmegaState) (hd : w.parentDigit = 2) (hd3 : w.parentDigit < 3)
    (hC0 : w.parentCarry ≠ 0) (hC : w.parentCarry < 4) :
    gstSpaceV2S (gstOmegaStep A w).parentCarry = GSTSpaceV2S.gstPlus := by
  rw [my6_step_carry]
  exact my6_cell_gstPlus_enter _ _ hC hd3 hd hC0

/-- LABEL: NEW (L6857 x L12037): along the world's orbit NULL is left exactly by a nonzero digit. -/
theorem my6_null_left (A : Nat) (w : GSTOmegaState) (hd : w.parentDigit ≠ 0) (hd3 : w.parentDigit < 3)
    (hC : w.parentCarry < 4) : gstSpaceV2S (gstOmegaStep A w).parentCarry ≠ GSTSpaceV2S.null := by
  rw [my6_step_carry]
  exact my6_cell_null_left _ _ hC hd3 hd

/-- LABEL: NEW (decidable cell law): a NULL cell with a digit below two is NEITHER (mirror-fixed). -/
theorem my6_cell_null_neither (d : Nat) (hd : d ≠ 2) (hd3 : d < 3) :
    my6CellEvent 0 d = GSTOmegaEvent.neither := by
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hd' with h | h <;> subst h <;> decide

/-! ## 5. (c) THE TRANSPORT LAW: the typed object carries its subobjects -/

/-- LABEL: NEW (AX2 horizon x S4 bridge `op114_s4_navigation_digit_is_power_digit` through the field
`odometer`): if the origin of an exotic space is a source at its own horizon, rows `scale+1 .. 2·scale+1`
of its world carry no digit two. -/
theorem my6_horizon_window_quiet (E : ExoticSpace) (hsrc : ax2Quiet E.scale E.origin) :
    ∀ j, j ≤ E.scale → gstDigit E.world (E.scale + 1 + j) ≠ 2 := by
  intro j hj
  have h := E.odometer.2 j
  have hq : gstDigitS (gstNavigationConstant E.scale E.origin) j ≠ 2 := hsrc j hj
  rw [h] at hq
  rw [Nat.add_right_comm]
  exact hq

/-- LABEL: NEW (AX2 horizon x S4 bridge x MX3 cell predicate): the world of a source is BAD on the window
`scale+1 .. 2·scale+1` — the horizon set is transported into MX3's bad cells on that window. -/
theorem my6_horizon_bad_window (E : ExoticSpace) (hsrc : ax2Quiet E.scale E.origin) :
    my6WindowBad E.world (E.scale + 1) (E.scale + 1) := by
  intro j hj
  have hd := my6_horizon_window_quiet E hsrc j (by omega : j ≤ E.scale)
  intro hcell
  exact hd hcell.1

/-- LABEL: NEW (the window above x S6 unit-sheet bridge `op114_s6_unit_graph_carry_digit` through the field
`lock`): on the graph, the cells of the world's orbit on the unit sheet are not Happy on the window. -/
theorem my6_horizon_bad_graph (E : ExoticSpace) (hsrc : ax2Quiet E.scale E.origin) (p : Nat)
    (hp : E.scale < p ∧ p ≤ 2 * E.scale + 1) :
    ¬ HappyCell (GSTGraphV2InfiniteControl.graph 1 (3^E.scale * E.origin) p).seven.carry (GSTGraphV2InfiniteControl.graph 1 (3^E.scale * E.origin) p).seven.digit := by
  intro hh
  have h := E.lock.1 p
  rw [h.1, h.2] at hh
  have hd : digit3 E.world p ≠ 2 := by
    have hq := my6_horizon_window_quiet E hsrc (p - (E.scale + 1)) (by omega : p - (E.scale + 1) ≤ E.scale)
    rw [show E.scale + 1 + (p - (E.scale + 1)) = p from by omega] at hq
    exact hq
  exact hd hh.1

/-- LABEL: NEW (S7 cut-row law through the field `observed` x `gstSpaceAt`): the cut row `scale+1` of any
exotic space is a NULL cell carrying the origin's trit. -/
theorem my6_gate_cell_null (E : ExoticSpace) :
    E.null (E.scale + 1) ∧ gstDigit E.world (E.scale + 1) = E.origin % 3 := by
  have h := E.observed
  exact ⟨(my6_space_eq E.world (E.scale + 1)).2.1.2 h.1, h.2.1⟩

/-- LABEL: NEW (AX2 gate `ax2_gate_s7` x S7 cut row x the NULL cell law of §4): the cut row of a source is a
NULL cell with event NEITHER — mirror-fixed; in particular no source at horizon `H ≥ 1` is ever a GST+ or
ALT− cell at its cut row. -/
theorem my6_source_gate_neither (E : ExoticSpace) (hsrc : ax2Quiet E.scale E.origin) :
    my6CellEvent (gstCarry E.world (E.scale + 1)) (gstDigit E.world (E.scale + 1)) = GSTOmegaEvent.neither := by
  have hd : gstDigit E.world (E.scale + 1) ≠ 2 := by
    intro h
    exact ax2_gate_s7 E.scale E.origin ((my6_gate_cell_null E).2.symm.trans h) ((ax2Quiet_iff_free _ _).1 hsrc)
  have h0 : gstCarry E.world (E.scale + 1) = 0 := E.observed.1
  rw [h0]
  exact my6_cell_null_neither _ hd (gst_digitS_lt_three_allS _ _)

/-- LABEL: NEW (AX2 `ax2_dimension`, `ax2_fibre` x §2): THE SECTOR COUNT OF THE HORIZON SET.  For `H ≥ 1`
every one of the `2^(H+1)` sources at horizon `H` has its gate cell in NULL: the per-sector count of the
gate cells over the horizon set is (NULL, GST+, ALT−) = (2^(H+1), 0, 0). -/
theorem my6_gate_sectors (H : Nat) (hH : 1 ≤ H) :
    (∀ x ∈ op114_pd_surv H, gstSpaceAt (my6Power H x) (H + 1) = GSTSpace.null) ∧
    ((op114_pd_surv H).filter (fun x => gstSpaceAt (my6Power H x) (H + 1) = GSTSpace.null)).length = 2^(H+1) := by
  have hmem : ∀ x ∈ op114_pd_surv H, gstSpaceAt (my6Power H x) (H + 1) = GSTSpace.null := by
    intro x hx
    have hf := (ax2_fibre H x).1 hx
    have h0 : carry4 (my6Power H x) (H + 1) = 0 := my6_cut_carry_zero H x hH
    exact (my6_space_eq _ _).2.1.2 h0
  refine ⟨hmem, ?_⟩
  rw [(List.filter_eq_self).2 (fun x hx => decide_eq_true (hmem x hx))]
  exact ax2_dimension H

/-- LABEL: NEW (AX2 gate `ax2_gate_s7` x `gstSpaceAt`; the sector count at horizon zero): the two sources at
horizon `0` have their gate cells in ALT−: the per-sector count of the gate cells over the horizon set is
(NULL, GST+, ALT−) = (0, 0, 2) at `H = 0`, and (2^(H+1), 0, 0) at every `H ≥ 1` (`my6_gate_sectors`). -/
theorem my6_gate_sectors_zero (x : Nat) (hx : my6Source 0 x) : gstSpaceAt (my6Power 0 x) 1 = GSTSpace.altMinus := by
  have hx2 : x % 3 ≠ 2 := fun h => ax2_gate_s7 0 x h ((ax2Quiet_iff_free 0 x).1 hx.2)
  have hx3 : x < 3 := by simpa using hx.1
  have hx01 : x = 0 ∨ x = 1 := by omega
  rcases hx01 with h | h
  · subst h
    exact (my6_space_eq _ _).2.2.2 (Or.inl (by decide))
  · subst h
    exact (my6_space_eq _ _).2.2.2 (Or.inl (by decide))

/-- LABEL: NEW (MX3 stream bad space L7271 x `gstSpaceAt` x the monolith's `GSTNavigationWitness` L5108):
the stream bad space B₀ is exactly the set of worlds whose digit twos all lie in ALT− — a world is bad
iff it has no digit two in NULL or GST+. -/
theorem my6_bad_trace_iff_altMinus (X : Nat) :
    GSTSeededAffineBadTrace 0 X ↔ ∀ j, gstDigit X j = 2 → gstSpaceAt X j = GSTSpace.altMinus := by
  constructor
  · intro h j hd
    have hb := h j
    have hc : gstAffineMulCarry 4 0 X j = gstCarry X j := by unfold gstAffineMulCarry gstCarry; rw [Nat.zero_add]
    rw [hc] at hb
    unfold GSTBadPair at hb
    by_cases h0 : gstCarry X j = 0
    · exact absurd (⟨hd, Or.inl h0⟩ : gstDigit X j = 2 ∧ (gstCarry X j = 0 ∨ gstCarry X j = 3)) hb
    · by_cases h3 : gstCarry X j = 3
      · exact absurd (⟨hd, Or.inr h3⟩ : gstDigit X j = 2 ∧ (gstCarry X j = 0 ∨ gstCarry X j = 3)) hb
      · unfold gstSpaceAt
        rw [if_neg h0, if_neg h3]
  · intro h j
    have ha := h j
    unfold GSTBadPair
    intro hcell
    have hc : gstAffineMulCarry 4 0 X j = gstCarry X j := by unfold gstAffineMulCarry gstCarry; rw [Nat.zero_add]
    rw [hc] at hcell
    have hs := ha hcell.1
    rcases hcell.2 with h0 | h3
    · unfold gstSpaceAt at hs
      rw [if_pos h0] at hs
      exact GSTSpace.noConfusion hs
    · unfold gstSpaceAt at hs
      rw [if_neg (by omega), if_pos h3] at hs
      exact GSTSpace.noConfusion hs

/-- LABEL: NEW (the same, in the monolith's witness vocabulary L5108): B₀ = the worlds without a
Navigation Witness (a digit two in GST+ or NULL). -/
theorem my6_bad_trace_iff_no_witness (X : Nat) :
    GSTSeededAffineBadTrace 0 X ↔ ¬ GSTNavigationWitness X := by
  rw [my6_bad_trace_iff_altMinus]
  constructor
  · intro h hw
    obtain ⟨j, hd, hs⟩ := hw
    rcases hs with hs | hs
    · exact GSTSpace.noConfusion (h j hd |>.symm.trans hs)
    · exact GSTSpace.noConfusion (h j hd |>.symm.trans hs)
  · intro h j hd
    have : ¬ (gstSpaceAt X j = GSTSpace.gstPlus ∨ gstSpaceAt X j = GSTSpace.null) := by
      intro hs
      exact h ⟨j, hd, hs⟩
    rcases my6_partition X j with hs | hs | hs
    · exact absurd (Or.inl hs) this
    · exact hs
    · exact absurd (Or.inr hs) this

/-- LABEL: NEW (MY7 `my7MirrorPow`, `my7_mirror_bad_cell` x PB `pbMirrorCell_parentCarry/parentDigit` x S2
`gst_omega_parent_output_digit_eq_cell_outputV2S`): every Π-image of a signed bad cell is a signed bad cell. -/
theorem my6_pi_chain_cells (w : GSTOmegaState) (hC : w.parentCarry < 4) (hd : w.parentDigit < 3)
    (hcell : mx3BadCell w) : ∀ n, mx3BadCell (my7MirrorPow n w) ∧ (my7MirrorPow n w).parentCarry < 4 ∧
    (my7MirrorPow n w).parentDigit < 3 := by
  intro n
  induction n with
  | zero => exact ⟨hcell, hC, hd⟩
  | succ n ih =>
    have hcell := ih.1
    have hC := ih.2.1
    have hd := ih.2.2
    have e : my7MirrorPow (n+1) w = pbMirrorCell (my7MirrorPow n w) := rfl
    show mx3BadCell (my7MirrorPow (n+1) w) ∧ _
    rw [e]
    refine ⟨(my7_mirror_bad_cell _ hC hd).mpr hcell, ?_, ?_⟩
    · rw [pbMirrorCell_parentCarry]; omega
    · rw [pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S]
      unfold gstCellOutputV2S
      omega

/-- LABEL: RESTATEMENT (definitional, L6857): the next position digit of the Ω step. -/
theorem my6_step_digit (A : Nat) (w : GSTOmegaState) :
    (gstOmegaStep A w).parentDigit = (((w.affineCarry + A*w.childDigit) / 3) + A*((w.descent / 3) % 3)) % 3 := rfl

/-- LABEL: RESTATEMENT (definitional, L6857): the affine cascade coordinate of the Ω step. -/
theorem my6_step_affine (A : Nat) (w : GSTOmegaState) :
    (gstOmegaStep A w).affineCarry = (w.affineCarry + A*w.childDigit) / 3 := rfl

/-- LABEL: RESTATEMENT (definitional, L6857): the child digit of the Ω step. -/
theorem my6_step_childDigit (A : Nat) (w : GSTOmegaState) :
    (gstOmegaStep A w).childDigit = (w.descent / 3) % 3 := rfl

/-- LABEL: RESTATEMENT (definitional, L6857): the descent of the Ω step. -/
theorem my6_step_descent (A : Nat) (w : GSTOmegaState) : (gstOmegaStep A w).descent = w.descent / 3 := rfl

/-- LABEL: NEW (definitional core of L6857): the Ω step's digit and its non-parent coordinates depend on
the affine carry, the child digit and the descent only — never on the parent cell. -/
theorem my6_step_core (A : Nat) (x y : GSTOmegaState) (h1 : x.affineCarry = y.affineCarry)
    (h2 : x.childDigit = y.childDigit) (h3 : x.descent = y.descent) :
    (gstOmegaStep A x).parentDigit = (gstOmegaStep A y).parentDigit ∧
    (gstOmegaStep A x).affineCarry = (gstOmegaStep A y).affineCarry ∧
    (gstOmegaStep A x).childDigit = (gstOmegaStep A y).childDigit ∧
    (gstOmegaStep A x).descent = (gstOmegaStep A y).descent := by
  rw [my6_step_digit, my6_step_affine, my6_step_childDigit, my6_step_descent, h1, h2, h3]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- LABEL: NEW (definitional induction along MX3 `mx3Orbit`): the non-parent coordinates of the orbits of a
state and of its mirror cell agree at every step, and the position digits agree from step 1 on. -/
theorem my6_orbit_core (A : Nat) (w : GSTOmegaState) : ∀ n,
    ((mx3Orbit A (pbMirrorCell w) n).affineCarry = (mx3Orbit A w n).affineCarry ∧
     (mx3Orbit A (pbMirrorCell w) n).childDigit = (mx3Orbit A w n).childDigit ∧
     (mx3Orbit A (pbMirrorCell w) n).descent = (mx3Orbit A w n).descent) ∧
    (0 < n → (mx3Orbit A (pbMirrorCell w) n).parentDigit = (mx3Orbit A w n).parentDigit) := by
  intro n
  induction n with
  | zero => exact ⟨⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
  | succ n ih =>
    rw [mx3Orbit_succ, mx3Orbit_succ]
    have hs := my6_step_core A (mx3Orbit A (pbMirrorCell w) n) (mx3Orbit A w n) ih.1.1 ih.1.2.1 ih.1.2.2
    exact ⟨⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩, fun _ => hs.1⟩

/-- LABEL: NEW (MY7 `my7_step_digit_invariant` iterated on MX3 `mx3Orbit`): the position digit of the orbit
at every positive step is the same for a state and for its mirror cell. -/
theorem my6_orbit_digit_invariant (A : Nat) (w : GSTOmegaState) (n : Nat) :
    (mx3Orbit A (pbMirrorCell w) (n+1)).parentDigit = (mx3Orbit A w (n+1)).parentDigit :=
  (my6_orbit_core A w (n+1)).2 (Nat.succ_pos n)

/-- LABEL: NEW (MY7 `my7_step_digit_invariant` iterated along MX3's `mx3Orbit`; PB changes only the parent cell):
the digit stream of the orbit is Π-invariant — mirroring the start state changes no digit from step 1 on. -/
theorem my6_orbit_digits_pi (A : Nat) (w : GSTOmegaState) : ∀ n j, 0 < j →
    (mx3Orbit A (my7MirrorPow n w) j).parentDigit = (mx3Orbit A w j).parentDigit := by
  intro n
  induction n with
  | zero => intro j _; rfl
  | succ n ih =>
    intro j hj
    have e : my7MirrorPow (n+1) w = pbMirrorCell (my7MirrorPow n w) := rfl
    rw [e]
    have h := my6_orbit_digit_invariant A (my7MirrorPow n w) (j - 1)
    rw [show j - 1 + 1 = j from by omega] at h
    exact h.trans (ih j hj)

/-- LABEL: NEW (the transport of a quiet digit stream under Π): a state whose cell is bad and whose orbit
carries no digit two in its first `N` steps has every Π-image bad through the same `N` steps. -/
theorem my6_stable_approx_of_quiet (A N : Nat) (w : GSTOmegaState) (hC : w.parentCarry < 4)
    (hd : w.parentDigit < 3) (hcell : mx3BadCell w)
    (hq : ∀ n, n < N → (mx3Orbit A w n).parentDigit ≠ 2) : my6StableApprox A N w := by
  intro n
  have hbad : ∀ j (hj : j < N), (mx3Orbit A (my7MirrorPow n w) j).parentDigit ≠ 2 →
      mx3BadCell (mx3Orbit A (my7MirrorPow n w) j) := by
    intro j _ hdj
    exact fun hcell => hdj hcell.1
  have hdigits : ∀ j (hj0 : 0 < j) (hj : j < N), (mx3Orbit A (my7MirrorPow n w) j).parentDigit ≠ 2 := by
    intro j hj0 hj
    rw [my6_orbit_digits_pi A w n j hj0]
    exact hq j hj
  intro j hj
  by_cases hj0 : j = 0
  · rw [hj0]
    exact (my6_pi_chain_cells w hC hd hcell n).1
  · exact hbad j hj (hdigits j (by omega) hj)

/-- LABEL: NEW (AX2 horizon x monolith Ω projection L6925 x MX3 `mx3_omega_eq_orbit` x MY7 Π-stable sector):
THE TRANSPORT LAW.  If the origin of an exotic space is a source at its own horizon, the world's Ω state
`gstOmega scale 0 (origin − 1) 0` lies in the Π-stable bad approximation of depth `scale + 1`: every cell
of its orbit, of its mirror Π and of every further Π-image is bad through the first `scale + 1` steps.
The horizon set is carried by the axes into the Π-stable sector, up to the horizon depth. -/
theorem my6_horizon_stable (E : ExoticSpace) (hsrc : ax2Quiet E.scale E.origin) (ho : 1 ≤ E.origin) :
    my6StableApprox (4^(3^E.scale)) (E.scale + 1) (gstOmega E.scale 0 (E.origin - 1) 0) := by
  -- the parent cells of the orbit are the cells of the world's Navigation state (L6925 at k = 0)
  have hproj : ∀ j, gstDigit (gstNavigationConstant E.scale E.origin) j = (gstOmega E.scale 0 (E.origin - 1) j).parentDigit := by
    intro j
    have h := (gst_omega_parent_projection E.scale 0 (E.origin - 1) j E.one_le).1
    have h1 : 1 + 3^0 * (E.origin - 1) = E.origin := by rw [Nat.pow_zero, Nat.one_mul]; omega
    rw [h1, Nat.zero_add] at h
    exact h
  have hq : ∀ n (hn : n < E.scale + 1), (mx3Orbit (4^(3^E.scale)) (gstOmega E.scale 0 (E.origin - 1) 0) n).parentDigit ≠ 2 := by
    intro n hn
    rw [← mx3_omega_eq_orbit E.scale 0 (E.origin - 1) n]
    rw [← hproj n]
    exact hsrc n (by omega : n ≤ E.scale)
  have hC : (gstOmega E.scale 0 (E.origin - 1) 0).parentCarry < 4 := by
    have h := (gst_omega_parent_projection E.scale 0 (E.origin - 1) 0 E.one_le).2
    have h1 : 1 + 3^0 * (E.origin - 1) = E.origin := by rw [Nat.pow_zero, Nat.one_mul]; omega
    rw [h1, Nat.zero_add] at h
    rw [← h]
    exact gst_carryS_lt_four_allS _ _
  have hd : (gstOmega E.scale 0 (E.origin - 1) 0).parentDigit < 3 := by
    rw [← hproj 0]
    exact gst_digitS_lt_three_allS _ _
  have hcell : mx3BadCell (gstOmega E.scale 0 (E.origin - 1) 0) := by
    have h := hq 0 (by omega)
    unfold mx3BadCell
    intro hcell
    exact h hcell.1
  exact my6_stable_approx_of_quiet _ _ _ hC hd hcell hq

/-- LABEL: NEW (AX2 `ax2_fibre` x the instance x the transport law): THE TRANSPORT LAW ON THE HORIZON SET.
Every member `x` of the horizon set `op114_pd_surv H` (`H ≥ 1`) is the origin of an exotic space whose world
is bad on the window `H+1 .. 2H+1`, and (for `x ≥ 1`) whose Ω state lies in the Π-stable bad approximation
of depth `H+1`. -/
theorem my6_transport_every_source (H x : Nat) (hH : 1 ≤ H) (hx : x ∈ op114_pd_surv H) :
    my6WindowBad (my6Power H x) (H + 1) (H + 1) ∧
    (1 ≤ x → my6StableApprox (4^(3^H)) (H + 1) (gstOmega H 0 (x - 1) 0)) := by
  have hf := (ax2_fibre H x).1 hx
  have hbad := my6_horizon_bad_window (my6Canonical H x hH) hf.2
  rw [my6Canonical_world] at hbad
  refine ⟨hbad, fun ho => ?_⟩
  have h := my6_horizon_stable (my6Canonical H x hH) hf.2 ho
  exact h

/-- LABEL: NEW (MX3 `mx3BadSpace_iff_all_approx` x §5): the unpaid premise named.  If the orbit carries no
digit two at ANY step, the state is in MY7's Π-stable core itself — so the transport law reaches the full
Π-stable sector exactly when the horizon is dropped, i.e. under an all-rows quietness statement. -/
theorem my6_stable_of_all_quiet (A : Nat) (w : GSTOmegaState) (hC : w.parentCarry < 4)
    (hd : w.parentDigit < 3) (hcell : mx3BadCell w)
    (hq : ∀ n, (mx3Orbit A w n).parentDigit ≠ 2) : my7Stable A w := by
  intro n
  rw [mx3BadSpace_iff_all_approx]
  intro N
  exact my6_stable_approx_of_quiet A N w hC hd hcell (fun n _ => hq n) n

/-- LABEL: NEW (MY7 `my7_stable_iff_three` x PB `pbMirrorCell_parentCarry/parentDigit` x `pbState_eq`): on
a NULL cell the mirror cell is the cell itself, so there Π-stable = bad. -/
theorem my6_stable_null (A : Nat) (w : GSTOmegaState) (h0 : w.parentCarry = 0) (hd : w.parentDigit < 3) :
    my7Stable A w ↔ mx3BadSpace A w := by
  have e : pbMirrorCell w = w := by
    have hC : (pbMirrorCell w).parentCarry = w.parentCarry := by rw [pbMirrorCell_parentCarry, h0]
    have hD : (pbMirrorCell w).parentDigit = w.parentDigit := by
      rw [pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S]
      unfold gstCellOutputV2S
      rw [h0]
      omega
    exact pbState_eq (pbMirrorCell w) w rfl rfl rfl rfl rfl hC hD rfl rfl
  rw [my7_stable_iff_three, e, e]
  exact ⟨fun h => h.1, fun h => ⟨h, h, h⟩⟩

/-- LABEL: NEW (decidable witness; the transport law does NOT reach the bad space itself): the world of the
source `3` at horizon `1` (`4^9 = 10012122011100000000₃`) is bad on its window `2..3` but has a Happy
cell at row 7 (digit two, carry three = GST+), so it is not in the stream bad space B₀. -/
theorem my6_source_world_exits : my6Source 1 3 ∧ ¬ GSTSeededAffineBadTrace 0 (my6Power 1 3) := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with h | h <;> subst h <;> decide
  · intro h
    have h7 := h 7
    exact h7 ⟨by decide, Or.inr (by decide)⟩

/-- LABEL: NEW (S1 Past law through the field `past` x AX2 `ax2_projection_constant` x §5 window law): the
Paradox Past of a source's Navigation state at the horizon depth `scale+1` is the prefix (minus one) of a
world — the world of the origin's `(scale+1)`-prefix — whose rows `scale+1 .. 2·scale+1` carry no digit two. -/
theorem my6_past_of_source (E : ExoticSpace) (hsrc : ax2Quiet E.scale E.origin) :
    1 + gstParadoxPast E.scale E.nav (E.scale + 1) = 4^(3^E.scale * (E.origin % 3^(E.scale+1))) % 3^(2 * E.scale + 2) ∧
    ∀ j, j ≤ E.scale → gstDigit (4^(3^E.scale * (E.origin % 3^(E.scale+1)))) (E.scale + 1 + j) ≠ 2 := by
  have xlt : E.origin % 3^(E.scale+1) < 3^(E.scale+1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hx : ax2Quiet E.scale (E.origin % 3^(E.scale+1)) := by
    intro j hj
    have h := ax2_projection_constant E.scale (E.origin % 3^(E.scale+1)) (E.origin / 3^(E.scale+1)) j hj
    rw [Nat.mod_add_div E.origin (3^(E.scale+1))] at h
    rw [← h]
    exact hsrc j hj
  constructor
  · rw [show 2 * E.scale + 2 = E.scale + 1 + (E.scale + 1) from by omega]
    exact E.past (E.scale + 1)
  · intro j hj
    have h := my6_horizon_window_quiet (my6Canonical E.scale (E.origin % 3^(E.scale+1)) E.one_le) hx j hj
    rw [my6Canonical_world] at h
    exact h

/-- LABEL: NEW (S5 `op114_s5_dust_row_shift` x S6 `op114_s6_unit_graph_carry_digit`): on the unit sheet of
the graph, the scale-zero worlds `4^(1+3m)` of the space read the Worldtrace tail — row `q+2` of the
world is row `q` of `28·H m`. -/
theorem my6_worldtrace_on_graph (m q : Nat) :
    (GSTGraphV2InfiniteControl.graph 1 (1 + 3 * m) (q + 2)).seven.digit = digit3 (28 * op114_s5_wtTail m) q := by
  have h := (op114_s6_unit_graph_carry_digit (1 + 3 * m) (q + 2)).2
  rw [h]
  show gstDigitS (4^(1 + 3 * m)) (q + 2) = gstDigitS (28 * op114_s5_wtTail m) q
  exact op114_s5_dust_row_shift m q

/-- LABEL: NEW (S5 `op114_s5_dust_chart` x S3 class transport, through the fields `worldtrace` and `residue`):
the residue-class law of the space is the same statement for the world and for its origin class, and the
scale-zero worlds of the space are the chart `4 + 252·H m`. -/
theorem my6_space_laws (E : ExoticSpace) :
    (∀ m, 4^(1 + 3 * m) = 4 + 252 * op114_s5_wtTail m) ∧
    ∀ r v, E.origin % 27 = r → gstNavigationConstant E.scale r % 27 = v → E.nav % 27 = v :=
  ⟨fun m => E.worldtrace.1 m, fun r v hr hv => E.residue.2 r v hr hv⟩

/-- LABEL: NEW (S3 `op114_s3_altMinus_not_gate` x `gstSpaceAt` x the sector count §5): at horizon `H ≥ 1`
the gate row of every source is NULL, hence — by S3 — never a gate row in the ALT− sense: the Happy
Gate of a source cannot sit at the cut row. -/
theorem my6_source_not_gate_at_cut (H x : Nat) (hH : 1 ≤ H) (hx : my6Source H x) :
    ¬ (gstSpaceAt (my6Power H x) (H + 1) = GSTSpace.gstPlus) := by
  have h := (my6_gate_sectors H hH).1 x ((ax2_fibre H x).2 ⟨hx.1, hx.2⟩)
  intro hg
  exact GSTSpace.noConfusion (h.symm.trans hg)

#print axioms my6_event_of_state
#print axioms my6_cut_digit
#print axioms my6_cut_carry_zero
#print axioms my6_cut_happy
#print axioms my6Canonical
#print axioms my6Canonical_scale
#print axioms my6Canonical_origin
#print axioms my6Canonical_world
#print axioms my6_space_eq
#print axioms my6_partition
#print axioms my6_disjoint
#print axioms my6_sectors
#print axioms my6_cell_null_fixed
#print axioms my6_cell_gstPlus_fixed
#print axioms my6_cell_altMinus_two_moves
#print axioms my6_cell_altMinus_xor
#print axioms my6_moving_altMinus
#print axioms my6_row_moving_altMinus
#print axioms my6_row_fixed_of_null_or_plus
#print axioms my6_mirror_sectors
#print axioms my6_digit_two_fixed_iff_gate
#print axioms my6_cell_digit_two_event
#print axioms my6_no_global_mirror
#print axioms my6_pi_sector
#print axioms my6_cell_gstPlus_left
#print axioms my6_cell_gstPlus_enter
#print axioms my6_cell_null_left
#print axioms my6_step_carry
#print axioms my6_gstPlus_left
#print axioms my6_gstPlus_enter
#print axioms my6_null_left
#print axioms my6_cell_null_neither
#print axioms my6_horizon_window_quiet
#print axioms my6_horizon_bad_window
#print axioms my6_horizon_bad_graph
#print axioms my6_gate_cell_null
#print axioms my6_source_gate_neither
#print axioms my6_gate_sectors
#print axioms my6_gate_sectors_zero
#print axioms my6_bad_trace_iff_altMinus
#print axioms my6_bad_trace_iff_no_witness
#print axioms my6_pi_chain_cells
#print axioms my6_orbit_digit_invariant
#print axioms my6_step_digit
#print axioms my6_step_affine
#print axioms my6_step_childDigit
#print axioms my6_step_descent
#print axioms my6_step_core
#print axioms my6_orbit_core
#print axioms my6_orbit_digits_pi
#print axioms my6_stable_approx_of_quiet
#print axioms my6_horizon_stable
#print axioms my6_transport_every_source
#print axioms my6_stable_of_all_quiet
#print axioms my6_stable_null
#print axioms my6_source_world_exits
#print axioms my6_past_of_source
#print axioms my6_worldtrace_on_graph
#print axioms my6_space_laws
#print axioms my6_source_not_gate_at_cut
