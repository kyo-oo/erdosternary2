/-
N6ExoticSpaceLaw.lean — THE EXOTIC SPACE OF TERNARY AS ONE TYPED OBJECT, THE WORLD PROJECTION IN IT, AND THE
CAMPAIGN'S STATEMENT IN IT (Operation 114, wave 20, seat N6).  Boss's unexecuted moves 6, 10, 11 of
BOSS-PALETTE §5.

Boss's vocabulary (HFTAIL_HANDOFF.md L16-17): "Work inside the proposed exotic ternary space and its worlds.  GST is
conceived as infinite, dimensionless, complex and non-Euclidean ... GST graph, causality, cardinal arithmetic, seven
axes, GST+/ALT−/NULL and cosmological waves are part of the proposed geometry."  "the cardinality/wave/cosmology
constructions ... N-cohomology, recursive geometric cardinal chains".  Boss's caveat (HH:16): "Do not advertise the
unified space as a finished formal construction."  World projection: GST_V2_11_EQUATION_INTERCONNECTION_MASTER.md
§7-§9 (`4 D_R(3/K) - E_R(3/K) = (K-1) C_R(3/K)`, `E_∞(R) = (2/5) D_R(1/2)`, the factors 5 and 7).

WHAT THIS FILE IS.  Two typed objects whose fields are ONLY propositions the repository already states — no new
axiom, no new definition inside a structure:
  §0 `N6ExoticSpace R` — the world `R` with its GST graph law (the ×4 cell law and the forward-edge law), its seven
      axes (the canonical graph vertex and its forward edge), its spaces GST+/ALT−/NULL (the classifier
      `gstSpaceAt`), its causality law (the state at a position depends only on the prefix residue through that
      position), its mirror (CREATE ↔ DESTROY, SURVIVE the active mirror-fixed class), its waves (the two-wave bad
      trace) and its Paradox energy conservation.  The instance `N6ExoticSpace.instCanonical R` is built from the
      repository's theorems (PF `op114_pf_cell_mass`, `op114_pf_carry4_zero`; ErdosTernary2.lean L4880, L4858, L9256,
      L8078, L8083, L16928, L6830).
  §3 `N6CardinalArithmetic` — the worlds `Q t n` with the cardinal arithmetic the monolith itself states for a
      canonical origin-energy map: the perfect-power decomposition (L8861), the additive law (L9628), the origin
      causality law (L8971), the origin modulus law (L9680), the regeneration law (L8885).  The instance is the
      Navigation Constant (`gst_navigation_constant_origin_energyS`, L10354).
THE CONTENT: (a) the typed objects and their instances; (b) the world projection proved IN the typed object — from
its two fields `cell` and `carryZero` alone — with the exact boundary term of a finite block, the cleared form
`4 D = E + (K-1) C`, and the factors 5 (K = 6, x = 1/2) and 7 (K = 8, x = 3/8); (c) the cross-world evaluation and
the binary projection (RESTATEMENT of MY10); (d) THE CAMPAIGN IN THE SPACE: residual termination IS the statement
"every open chart with a child SURVIVE has a parent SURVIVE at an index ≥ k", read in the typed object as "the
parent's world has a digit-two vertex in GST+ or NULL (an active mirror-fixed vertex) at an index ≥ k".
LABELS: every theorem carries a LABEL line — RESTATEMENT (of which repository theorem) or NEW (which fields it
combines).

WHAT IS NOT HERE.  The target (every 4^K, K ≥ 5, carries a ternary digit 2) is NOT proved; residual termination
(`GSTResidualOmegaTermination`, ErdosTernary2.lean L7058) stays open — §2 states it in the vocabulary of the typed
object and proves that reading EQUIVALENT to it (nothing more).  Every field of `N6ExoticSpace` is an unconditional
theorem of the repository, so the typed object is a record of the repository's own laws (a typed bundle), not a new
invariant; the non-Euclidean geometry and the cosmological waves as one object are not built (HH:16).  The world
projection is an identity of every number: it carries no exclusion content (MY10's no-go stands).

Repository mathematics only: ErdosTernary2.lean, GSTCanonicalSevenAxisBridge (digit3, carry4), and the law files of
gst-new PFDivisionFCarryGeometryLaw, PBDivisionBTransformationLaw, N2SurviveCellLaw, MY10WorldProjectionLaw,
MY11CardinalChainLaw, T0TargetLaw.  Tactics: exact, intro, refine, obtain, rintro, rcases, induction, rw, unfold, split, simp only
(core rewriting lemmas), omega, decide on closed numerals.  No sorry / admit / axiom / native_decide / set_option.
-/
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import PBDivisionBTransformationLaw
import N2SurviveCellLaw
import MY10WorldProjectionLaw
import MY11CardinalChainLaw
import T0TargetLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

-- ============================================================================
-- §0  THE TYPED OBJECT: the Exotic Space of Ternary of one world
-- ============================================================================

/-- **THE EXOTIC SPACE OF TERNARY OF THE WORLD `R`, AS ONE TYPED OBJECT** (HH:16).  Every field is a proposition the
repository already states for `R`; nothing is added.  GST graph: the ×4 cell law `C_p + 4 d_p = e_p + 3 C_(p+1)`
(PF `op114_pf_cell_mass`) and the forward-edge law (ErdosTernary2.lean L4880).  Seven axes: the canonical vertex
`gstGraphNode R N p` and its genuinely forward edge (L4801, L4818, L4858).  Spaces: GST+ / ALT− / NULL, the
classifier `gstSpaceAt` (L4778).  Causality: the state at position `j` depends only on the residue through `j+1`
(L9256).  Mirror: CREATE ↔ DESTROY, SURVIVE = the active mirror-fixed class (L8078, L8083).  Waves: two consecutive
witness-free waves are a two-wave bad trace (L16928).  Paradox energy: `1 + future + past = 1 + 3^(t+1) T` (L6830). -/
class N6ExoticSpace (R : Nat) : Prop where
  /-- GST graph — the exact ×4 cell law of the world at every row (PF `op114_pf_cell_mass`). -/
  cell : ∀ p, carry4 R p + 4 * digit3 R p = digit3 (4 * R) p + 3 * carry4 R (p + 1)
  /-- GST graph — the carry entering row zero is zero (PF `op114_pf_carry4_zero`). -/
  carryZero : carry4 R 0 = 0
  /-- GST graph — the forward-edge law: every edge moves forward by one ternary position (L4880). -/
  graph : ∀ p, 1 ≤ p → gstCarry R (p + 1) = gstStepCarry (gstCarry R p) (gstDigit R p)
  /-- Seven axes — the canonical vertex `(x,x',y,y',z,z',n→n')` at every position, its edge genuinely forward. -/
  axes : ∀ N p, GSTForwardEdge (gstGraphNode R N p) (gstGraphNode R N (p + 1))
  /-- The spaces GST+ / ALT− / NULL partition the rows of the world (L4778). -/
  spaces : ∀ p, gstSpaceAt R p = GSTSpace.gstPlus ∨
    gstSpaceAt R p = GSTSpace.altMinus ∨ gstSpaceAt R p = GSTSpace.null
  /-- The causality law: equal prefix residues through `j+1` give the same state at `j` (L9256). -/
  causality : ∀ S j, R % 3 ^ (j + 1) = S % 3 ^ (j + 1) →
    gstDigit R j = gstDigit S j ∧ gstCarry R j = gstCarry S j
  /-- The mirror: an involution exchanging CREATE and DESTROY whose active fixed class is SURVIVE (L8078, L8083). -/
  mirror : ∀ e : GSTOmegaEvent, e.mirror.mirror = e ∧ (e.Active ∧ e.mirror = e ↔ e = GSTOmegaEvent.survive)
  /-- The waves: two consecutive witness-free waves form the exact two-wave bad trace (L16928). -/
  waves : ¬ GSTNavigationWitness R → ¬ GSTNavigationWitness (4 * R) → GSTTwoWaveBadTrace R
  /-- The Paradox energy is conserved: origin + future + past = `1 + 3^(t+1) T` (L6830). -/
  energy : ∀ t T j, gstInfiniteParadoxEnergy t T j = 1 + 3 ^ (t + 1) * T

/-- LABEL: NEW as a typed object (the bundle); each field is a RESTATEMENT of the law it names: `cell` =
PF `op114_pf_cell_mass`, `carryZero` = PF `op114_pf_carry4_zero`, `graph` = L4880 `gstCarry_forward_exact`,
`axes` = L4858 `gstGraphNode_forward`, `spaces` = L4778 `gstSpaceAt` (case split on the carry), `causality` =
L9256 `gst_state_eq_of_prefix_residueS` (`gstDigitS`/`gstCarryS` are the same definitions as `gstDigit`/`gstCarry`),
`mirror` = L8078 + L8083, `waves` = L16928 `gst_twoWave_badTrace_of_no_navigation`, `energy` = L6830.
Every world `R` of the repository is an exotic space. -/
instance N6ExoticSpace.instCanonical (R : Nat) : N6ExoticSpace R where
  cell := op114_pf_cell_mass R
  carryZero := op114_pf_carry4_zero R
  graph := gstCarry_forward_exact R
  axes := gstGraphNode_forward R
  spaces := fun p => by
    unfold gstSpaceAt
    split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  causality := fun S j h => gst_state_eq_of_prefix_residueS R S j h
  mirror := fun e => ⟨gst_omega_event_mirror_involutive e, gst_omega_active_mirror_fixed_iff_survive e⟩
  waves := gst_twoWave_badTrace_of_no_navigation R
  energy := gst_infinite_paradox_energy_conservation


-- ============================================================================
-- §1  The vocabulary of the typed object: spaces, mirror, causality
-- ============================================================================

/-- A row of the world of the typed object `E` whose event is ACTIVE and fixed by the mirror — the active
mirror-fixed sector of Boss's Principle 4 (P38:220-225).  Definitional abbreviation. -/
def N6ExoticSpace.activeMirrorFixed {R : Nat} (_E : N6ExoticSpace R) (p : Nat) : Prop :=
  (gstOmegaEventOfState (pbCell R R p)).Active ∧
    (gstOmegaEventOfState (pbCell R R p)).mirror = gstOmegaEventOfState (pbCell R R p)

/-- The ALT− sector of a world: a row whose space is ALT−. -/
def op114_n6_altMinus (R p : Nat) : Prop := gstSpaceAt R p = GSTSpace.altMinus

/-- A **Happy Gate of the typed object `E`** (P35:151 "A Happy Gate is a digit-two vertex in GST+ or NULL"): a row
of its world with digit two whose space is GST+ or NULL.  Definitional abbreviation of the repository's own words
(it reads the world; the laws in the fields are what relate it to SURVIVE, to the mirror and to the waves). -/
def N6ExoticSpace.gate {R : Nat} (_E : N6ExoticSpace R) (p : Nat) : Prop :=
  gstDigit R p = 2 ∧ (gstSpaceAt R p = GSTSpace.gstPlus ∨ gstSpaceAt R p = GSTSpace.null)

/-- LABEL: NEW (field `spaces`).  The spaces of a typed world partition its rows. -/
theorem op114_n6_spaces_partition (R : Nat) (E : N6ExoticSpace R) (p : Nat) :
    gstSpaceAt R p = GSTSpace.gstPlus ∨ op114_n6_altMinus R p ∨ gstSpaceAt R p = GSTSpace.null := E.spaces p

/-- LABEL: RESTATEMENT (of L5108 `GSTNavigationWitness`, definitional): a Navigation witness of a world is a Happy
Gate of its typed object at some row. -/
theorem op114_n6_witness_iff_gate (R : Nat) (_E : N6ExoticSpace R) :
    GSTNavigationWitness R ↔ ∃ p, _E.gate p := Iff.rfl

/-- LABEL: NEW (the classifier L4778 behind the field `spaces`).  A NULL row has carry zero, a GST+ row has carry
three, an ALT− row has carry one or two: the spaces of the typed object read the carry. -/
theorem op114_n6_space_carry (R : Nat) (E : N6ExoticSpace R) (p : Nat) :
    (gstSpaceAt R p = GSTSpace.null ↔ gstCarry R p = 0) ∧
      (gstSpaceAt R p = GSTSpace.gstPlus ↔ gstCarry R p = 3) ∧
      (op114_n6_altMinus R p ↔ gstCarry R p = 1 ∨ gstCarry R p = 2) := by
  refine ⟨⟨?_, fun h => gstSpaceAt_of_carry_zero R p h⟩, ⟨?_, fun h => gstSpaceAt_of_carry_three R p h⟩,
    ⟨?_, fun h => gstSpaceAt_of_carry_one_or_two R p h⟩⟩
  · unfold gstSpaceAt
    intro h
    by_cases h0 : gstCarry R p = 0
    · exact h0
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · rw [if_pos h3] at h; exact GSTSpace.noConfusion h
      · rw [if_neg h3] at h; exact GSTSpace.noConfusion h
  · unfold gstSpaceAt
    intro h
    by_cases h0 : gstCarry R p = 0
    · rw [if_pos h0] at h; exact GSTSpace.noConfusion h
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · exact h3
      · rw [if_neg h3] at h; exact GSTSpace.noConfusion h
  · unfold op114_n6_altMinus gstSpaceAt
    intro h
    by_cases h0 : gstCarry R p = 0
    · rw [if_pos h0] at h; exact GSTSpace.noConfusion h
    · rw [if_neg h0] at h
      by_cases h3 : gstCarry R p = 3
      · rw [if_pos h3] at h; exact GSTSpace.noConfusion h
      · rw [if_neg h3] at h
        have hlt : gstCarry R p < 4 := by
          cases p with
          | zero =>
              have hz : gstCarry R 0 = 0 := E.carryZero
              omega
          | succ p => exact gstCarry_lt_four R (p + 1) (Nat.succ_pos p)
        omega

/-- LABEL: NEW (N2 `op114_n2_survive_row_iff` + L4845/L4849 through the field `spaces`): in the typed object a
SURVIVE cell of the world (N2) is exactly a Happy Gate of the typed object — a digit-two vertex in GST+ or NULL. -/
theorem op114_n6_survive_iff_gate (R : Nat) (E : N6ExoticSpace R) (i : Nat) :
    op114_n2_surviveCell R i ↔ E.gate i := by
  unfold op114_n2_surviveCell
  rw [op114_n2_survive_row_iff]
  unfold N6ExoticSpace.gate
  constructor
  · rintro ⟨h2, h0 | h3⟩
    · exact ⟨h2, Or.inr (gstSpaceAt_of_carry_zero R i h0)⟩
    · exact ⟨h2, Or.inl (gstSpaceAt_of_carry_three R i h3)⟩
  · rintro ⟨h2, hs | hs⟩
    · refine ⟨h2, Or.inr ?_⟩
      have hc := ((op114_n6_space_carry R E i).2.1).mp hs
      rw [hc]
    · refine ⟨h2, Or.inl ?_⟩
      have hc := ((op114_n6_space_carry R E i).1).mp hs
      rw [hc]

/-- LABEL: NEW (field `mirror`): in the typed object a SURVIVE cell is exactly a row whose event is ACTIVE and
fixed by the mirror — the active mirror-fixed sector of Boss's Principle 4 (P38:220-225). -/
theorem op114_n6_survive_iff_active_mirror_fixed (R : Nat) (E : N6ExoticSpace R) (i : Nat) :
    op114_n2_surviveCell R i ↔ E.activeMirrorFixed i := by
  unfold op114_n2_surviveCell N6ExoticSpace.activeMirrorFixed
  rw [pbRowEvent_eq]
  constructor
  · intro h
    rw [h]
    exact ⟨trivial, rfl⟩
  · intro h
    exact ((E.mirror _).2).mp h

/-- LABEL: NEW (via §1 `op114_n6_survive_iff_gate`): an ALT− row of the typed object is never a SURVIVE cell —
the active fixed sector lives in GST+ and NULL only. -/
theorem op114_n6_altMinus_not_survive (R : Nat) (E : N6ExoticSpace R) (i : Nat) (h : op114_n6_altMinus R i) :
    ¬ op114_n2_surviveCell R i := by
  intro hsurv
  have hg := (op114_n6_survive_iff_gate R E i).1 hsurv
  unfold N6ExoticSpace.gate at hg
  obtain ⟨_, hs | hs⟩ := hg
  · unfold op114_n6_altMinus at h
    exact GSTSpace.noConfusion (hs.symm.trans h)
  · unfold op114_n6_altMinus at h
    exact GSTSpace.noConfusion (hs.symm.trans h)

/-- LABEL: NEW (fields `causality` + `graph`): causality propagates along the forward edge.  If two worlds agree
through the residue `3^(j+1)` (`j ≥ 1`) then their carries at the NEXT position agree too — the next layer is
created from the layer below it and cannot be rewritten by deeper digits of the world. -/
theorem op114_n6_causality_next (R S : Nat) (E : N6ExoticSpace R) (F : N6ExoticSpace S) (j : Nat) (hj : 1 ≤ j)
    (h : R % 3 ^ (j + 1) = S % 3 ^ (j + 1)) : gstCarry R (j + 1) = gstCarry S (j + 1) := by
  rw [E.graph j hj, F.graph j hj, (E.causality S j h).1, (E.causality S j h).2]

/-- LABEL: NEW (field `waves`, definitional): in the typed object two consecutive witness-free waves have no
Happy Gate at any row of either wave. -/
theorem op114_n6_two_waves_bad (R : Nat) (E : N6ExoticSpace R) (hR : ¬ GSTNavigationWitness R)
    (h4R : ¬ GSTNavigationWitness (4 * R)) (j : Nat) :
    GSTBadPair (gstCarry R j) (gstDigit R j) ∧ GSTBadPair (gstCarry (4 * R) j) (gstDigit (4 * R) j) :=
  E.waves hR h4R j


-- ============================================================================
-- §2  THE WORLD PROJECTION IN THE TYPED OBJECT (master file §7-§9)
-- ============================================================================

/-- **THE WORLD PROJECTION IN THE EXOTIC SPACE** (master file §9, L332 and L271).  For every typed world, every
cardinality `K` and every block of `N` rows: `4 D + C = E + K C + 3^N C_N`, i.e. `4 D_R(3/K) - E_R(3/K) =
(K-1) C_R(3/K)` cleared of denominators with the exact boundary term `3^N * carry4 R N` of the block — the cell law
of the world summed with the weights `3^i K^(N-1-i)`.  Proved from the two fields `cell` and `carryZero` alone.
LABEL: RESTATEMENT of EQ:332 / master L271 (MY10 `op114_my10_world_projection` is the same identity for the
repository's `R`; here it is a theorem about the typed object). -/
theorem op114_n6_world_projection (R : Nat) (E : N6ExoticSpace R) (K N : Nat) :
    4 * op114_my10_wsum (digit3 R) K N + op114_my10_wsum (carry4 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + K * op114_my10_wsum (carry4 R) K N + 3 ^ N * carry4 R N := by
  induction N with
  | zero =>
      rw [op114_my10_wsum_zero (digit3 R) K, op114_my10_wsum_zero (carry4 R) K,
        op114_my10_wsum_zero (digit3 (4 * R)) K, E.carryZero, Nat.pow_zero]
      omega
  | succ N ih =>
      have hcell : carry4 R N + 4 * digit3 R N = digit3 (4 * R) N + 3 * carry4 R (N + 1) := E.cell N
      have hK := congrArg (fun x : Nat => K * x) ih
      have hc := congrArg (fun x : Nat => 3 ^ N * x) hcell
      simp only [op114_my10_wsum_succ, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] at hK hc ⊢
      omega

/-- **EQ:332 CLEARED, IN THE EXOTIC SPACE**: on a block whose outgoing carry vanishes the world projection has no
boundary term: `4 D_R(3/K) = E_R(3/K) + (K-1) C_R(3/K)`, exactly as printed in the master file.
LABEL: RESTATEMENT of EQ:332 (from the theorem above). -/
theorem op114_n6_world_projection_cleared (R : Nat) (E : N6ExoticSpace R) (K N : Nat) (hK : 1 ≤ K)
    (hN : carry4 R N = 0) :
    4 * op114_my10_wsum (digit3 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + (K - 1) * op114_my10_wsum (carry4 R) K N := by
  have h := op114_n6_world_projection R E K N
  rw [hN, Nat.mul_zero, Nat.add_zero] at h
  rw [Nat.sub_mul]
  have hKC : 1 * op114_my10_wsum (carry4 R) K N ≤ K * op114_my10_wsum (carry4 R) K N :=
    Nat.mul_le_mul_right _ hK
  omega

/-- Every typed world has blocks with vanishing outgoing carry: every block with `4 R < 3^N`.
LABEL: NEW (from the theorem above and MY10 `op114_my10_carry4_eq_zero_of_lt`). -/
theorem op114_n6_world_projection_of_lt (R : Nat) (E : N6ExoticSpace R) (K N : Nat) (hK : 1 ≤ K)
    (hR : 4 * R < 3 ^ N) :
    4 * op114_my10_wsum (digit3 R) K N
      = op114_my10_wsum (digit3 (4 * R)) K N + (K - 1) * op114_my10_wsum (carry4 R) K N :=
  op114_n6_world_projection_cleared R E K N hK (op114_my10_carry4_eq_zero_of_lt R N hR)

/-- **THE FACTOR FIVE** (master file §7-§9: `K = 6`, `x = 3/6 = 1/2`, the binary shadow): the world projection of
the cardinality 6 carries the factor `6 - 1 = 5`.
LABEL: RESTATEMENT of master L275 / L346 (the cleared projection at `K = 6`). -/
theorem op114_n6_factor_five (R : Nat) (E : N6ExoticSpace R) (N : Nat) (hN : carry4 R N = 0) :
    4 * op114_my10_wsum (digit3 R) 6 N
      = op114_my10_wsum (digit3 (4 * R)) 6 N + 5 * op114_my10_wsum (carry4 R) 6 N := by
  have h := op114_n6_world_projection_cleared R E 6 N (by decide) hN
  rw [show (6 : Nat) - 1 = 5 from by decide] at h
  exact h

/-- **THE FACTOR SEVEN** (master file §8: `K = 8`, `x = 3/8`): the world projection of the cardinality 8 carries
the factor `8 - 1 = 7`; with the factor five this is Boss's `35 = 5 * 7 = 6^2 - 1`.
LABEL: RESTATEMENT of master L296-L300 (the cleared projection at `K = 8`). -/
theorem op114_n6_factor_seven (R : Nat) (E : N6ExoticSpace R) (N : Nat) (hN : carry4 R N = 0) :
    4 * op114_my10_wsum (digit3 R) 8 N
      = op114_my10_wsum (digit3 (4 * R)) 8 N + 7 * op114_my10_wsum (carry4 R) 8 N := by
  have h := op114_n6_world_projection_cleared R E 8 N (by decide) hN
  rw [show (8 : Nat) - 1 = 7 from by decide] at h
  exact h

/-- **THE CROSS-WORLD EVALUATION** (master file §7, L256 `E_∞(R) = (2/5) D_R(1/2)`) in exact integer form:
`5 E + R mod 3^(N+1) = 2 * 3^(N+1) * D_R(1/2)` — the ternary digit word read at the binary coordinate `x = 1/2`
(the world `K = 6`).  A law of every world of the typed object.
LABEL: RESTATEMENT of EQ:256 (MY10 `op114_my10_cross_world`; its proof is residue arithmetic, not a field). -/
theorem op114_n6_cross_world (R : Nat) (_E : N6ExoticSpace R) : ∀ N,
    5 * op114_my10_eres R (N + 1) + R % 3 ^ (N + 1)
      = 2 * 3 ^ (N + 1) * op114_my10_bsum (digit3 R) (N + 1) :=
  op114_my10_cross_world R

/-- **THE BINARY PROJECTION** (master file L275, `4 D_R(1/2) - E_R(1/2) = 5 C_R(1/2)`) with its exact boundary term.
LABEL: RESTATEMENT of master L275 (MY10 `op114_my10_binary_projection`). -/
theorem op114_n6_binary_projection (R : Nat) (_E : N6ExoticSpace R) (N : Nat) :
    4 * op114_my10_bsum (digit3 R) N
      = op114_my10_bsum (digit3 (4 * R)) N + 5 * op114_my10_bsum (carry4 R) N + 3 * carry4 R N :=
  op114_my10_binary_projection R N


-- ============================================================================
-- §3  THE CARDINAL ARITHMETIC AS A TYPED OBJECT: the recursive geometric cardinal chains
-- ============================================================================

/-- **THE CARDINAL ARITHMETIC OF THE SPACE** (HH:16-17 "cardinal arithmetic", "recursive geometric cardinal
chains").  The monolith's own abstract interface for the worlds `Q t n` (ErdosTernary2.lean L8861
`GSTCanonicalOriginEnergyS`: "Abstract certificate that Q is the canonical perfect-power Navigation map") bundled
with the laws the monolith proves from it.  Every field is a proposition the repository already states. -/
class N6CardinalArithmetic : Type where
  /-- The worlds of the space: `Q t n` is the world of scale `t` and origin `n`. -/
  Q : Nat → Nat → Nat
  /-- The perfect-power decomposition `4^(3^t n) = 1 + 3^(t+1) Q t n` (L8861). -/
  decomposition : GSTCanonicalOriginEnergyS Q
  /-- The additive law `Q t (a+b) = Q t a + 4^(3^t a) * Q t b` (L9628). -/
  add : ∀ t a b, 1 ≤ t → Q t (a + b) = Q t a + 4 ^ (3 ^ t * a) * Q t b
  /-- THE CAUSALITY LAW at the origin: the first `q` ternary digits of a world depend only on the first `q` trits
  of the origin (L8971, P35:475-477 "Future exponent digits cannot rewrite an already-created GST layer"). -/
  causality : ∀ t n q, 1 ≤ t → Q t n % 3 ^ q = Q t (n % 3 ^ q) % 3 ^ q
  /-- The origin modulus law `Q t b mod Q t m = Q t (b mod m) mod Q t m` (L9680). -/
  modulus : ∀ t b m, 1 ≤ t → Q t b % Q t m = Q t (b % m) % Q t m
  /-- The regeneration law (L8885): the origin energy survives one origin descent as a pure power of four times
  the deeper canonical energy. -/
  regenerates : ∀ t n, 1 ≤ t → 1 + 3 ^ (t + 1) * Q t n
    = 4 ^ (3 ^ t * (n % 3)) * (1 + 3 ^ (t + 2) * Q (t + 1) (n / 3))

/-- LABEL: NEW as a typed object (the bundle); each field is a RESTATEMENT: `decomposition` = L10354
`gst_navigation_constant_origin_energyS`, `add` = L9628, `causality` = L8971, `modulus` = L9680, `regenerates` =
L8885, all applied to the Navigation Constant.  The worlds of the cardinal arithmetic are the Navigation Constants. -/
instance N6CardinalArithmetic.instCanonical : N6CardinalArithmetic where
  Q := gstNavigationConstant
  decomposition := gst_navigation_constant_origin_energyS
  add := gst_canonical_origin_addS gstNavigationConstant gst_navigation_constant_origin_energyS
  causality := gst_canonical_prefix_residueS gstNavigationConstant gst_navigation_constant_origin_energyS
  modulus := gst_canonical_origin_modulusS gstNavigationConstant gst_navigation_constant_origin_energyS
  regenerates := gst_canonical_origin_energy_regeneratesS gstNavigationConstant gst_navigation_constant_origin_energyS


/-- LABEL: NEW (field `decomposition`): at origin zero a world of the cardinal arithmetic is zero. -/
theorem op114_n6_Q_zero (C : N6CardinalArithmetic) (t : Nat) (ht : 1 ≤ t) : C.Q t 0 = 0 := by
  have h := C.decomposition t 0 ht
  rw [Nat.mul_zero, Nat.pow_zero] at h
  have hz : 3 ^ (t + 1) * C.Q t 0 = 0 := by omega
  rcases Nat.mul_eq_zero.mp hz with h0 | h1
  · exact absurd h0 (by have hp : (0 : Nat) < 3 ^ (t + 1) := Nat.pow_pos (by decide); omega)
  · exact h1

/-- **ORIGIN CAUSALITY IS STATE CAUSALITY.**  In the cardinal arithmetic of the space, the state of the world
`Q t n` at position `j` is the state of the world of the origin prefix `n mod 3^(j+1)` (the monolith's L9277, here a
theorem of the typed object: field `causality` + the sheet law L9256).
LABEL: RESTATEMENT of L9277 `gst_canonical_state_from_origin_prefixS` (through the field). -/
theorem op114_n6_origin_causality_is_state_causality (C : N6CardinalArithmetic) (t n j : Nat) (ht : 1 ≤ t) :
    gstDigitS (C.Q t n) j = gstDigitS (C.Q t (n % 3 ^ (j + 1))) j ∧
      gstCarryS (C.Q t n) j = gstCarryS (C.Q t (n % 3 ^ (j + 1))) j :=
  gst_state_eq_of_prefix_residueS _ _ _ (C.causality t n (j + 1) ht)

/-- **A HAPPY GATE IS ALREADY IN THE ORIGIN PREFIX**: a gate of the world `Q t n` at position `j` is a gate of the
world of the prefix `n mod 3^(j+1)` at the same position — the finite origin prefix that ends exactly at the gate's
causal depth (L9290).
LABEL: RESTATEMENT of L9290 `gst_canonical_gate_from_origin_prefixS` (through the theorem above). -/
theorem op114_n6_gate_in_origin_prefix (C : N6CardinalArithmetic) (t n j : Nat) (ht : 1 ≤ t)
    (hgate : gstDigitS (C.Q t n) j = 2 ∧ (gstCarryS (C.Q t n) j = 0 ∨ gstCarryS (C.Q t n) j = 3)) :
    gstDigitS (C.Q t (n % 3 ^ (j + 1))) j = 2 ∧
      (gstCarryS (C.Q t (n % 3 ^ (j + 1))) j = 0 ∨ gstCarryS (C.Q t (n % 3 ^ (j + 1))) j = 3) := by
  have h := op114_n6_origin_causality_is_state_causality C t n j ht
  refine ⟨?_, ?_⟩
  · rw [← h.1]; exact hgate.1
  · rw [← h.2]; exact hgate.2

/-- **THE RECURSIVE GEOMETRIC CARDINAL CHAIN** (HH:17): `D` blocks of width `m` compose geometrically —
`Q t (D * m) = Q t m * Σ_{i<D} A^(i m)`, `A = 4^(3^t)` — a theorem of the typed object proved from the additive law
alone (any canonical origin-energy map with the additive law carries the chain).
LABEL: RESTATEMENT of MY11 `op114_my11_dfold` (here for the typed object, from the field `add`). -/
theorem op114_n6_dfold (C : N6CardinalArithmetic) (t m D : Nat) (ht : 1 ≤ t) :
    C.Q t (D * m) = C.Q t m * op114_my11_blocks t m D := by
  induction D with
  | zero =>
      rw [Nat.zero_mul, op114_n6_Q_zero C t ht]
      exact (Nat.mul_zero (C.Q t m)).symm
  | succ D ih =>
      have hstep : (D + 1) * m = D * m + m := Nat.succ_mul D m
      rw [hstep, C.add t (D * m) m ht, ih, op114_my11_blocks, Nat.mul_add]
      ac_rfl

/-- The chain's recursion (the geometric step of the block sum): the `D`-th block contributes the `D`-th power of
the block factor `A^m = 4^(3^t m)`, `A = 4^(3^t)` — a geometric sum.
LABEL: NEW (definitional, for the record). -/
theorem op114_n6_blocks_step (t m D : Nat) :
    op114_my11_blocks t m (D + 1) = (4 ^ (3 ^ t * m)) ^ D + op114_my11_blocks t m D := by
  show 4 ^ (3 ^ t * (D * m)) + op114_my11_blocks t m D = (4 ^ (3 ^ t * m)) ^ D + op114_my11_blocks t m D
  rw [← Nat.pow_mul]
  congr 1
  ac_rfl


-- ============================================================================
-- §4  THE CAMPAIGN IN THE SPACE: residual termination as the closing statement of the typed object
-- ============================================================================

/-- **RESIDUAL TERMINATION IN THE EXOTIC SPACE.**  In the typed object, residual termination
(`GSTResidualOmegaTermination`, L7058) IS the statement: *every open chart with a child SURVIVE has a parent SURVIVE
at an index ≥ k* — read in the typed object: the parent's world `Q(s, 1 + 3^k m)`, as an exotic space, has a Happy
Gate (a digit-two vertex in GST+ or NULL; equivalently an active mirror-fixed row) at an index `≥ k`.
LABEL: NEW as a reading of the typed object; RESTATEMENT of N2 `op114_n2_residual_termination_iff_closing_cell`
(closing statement) composed with §1 `op114_n6_survive_iff_gate`.  The statement is NOT proved: it is residual
termination. -/
theorem op114_n6_residual_termination_iff_space_closing :
    GSTResidualOmegaTermination ↔
      ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
        ∀ E : N6ExoticSpace (gstNavigationConstant s (1 + 3 ^ k * m)),
          (∃ j, op114_n2_surviveCell (gstNavigationConstant (s + k) m) j) →
          ∃ i, k ≤ i ∧ E.gate i := by
  rw [op114_n2_residual_termination_iff_closing_cell]
  unfold op114_n2_closing_cell
  constructor
  · intro h s k m hs hk hm hm3 hnc E hchild
    obtain ⟨i, hi, hsurv⟩ := h s k m hs hk hm hm3 hnc hchild
    exact ⟨i, hi, (op114_n6_survive_iff_gate _ E i).1 hsurv⟩
  · intro h s k m hs hk hm hm3 hnc hchild
    obtain ⟨i, hi, hg⟩ :=
      h s k m hs hk hm hm3 hnc (N6ExoticSpace.instCanonical _) hchild
    exact ⟨i, hi, (op114_n6_survive_iff_gate _ (N6ExoticSpace.instCanonical _) i).2 hg⟩

/-- The same statement with the SURVIVE of the parent read through the mirror of the typed object: an ACTIVE
mirror-fixed row of the parent's world at an index `≥ k`.
LABEL: NEW (from the theorem above and §1 `op114_n6_survive_iff_active_mirror_fixed`). -/
theorem op114_n6_residual_termination_iff_space_mirror_closing :
    GSTResidualOmegaTermination ↔
      ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
        ∀ E : N6ExoticSpace (gstNavigationConstant s (1 + 3 ^ k * m)),
          (∃ j, op114_n2_surviveCell (gstNavigationConstant (s + k) m) j) →
          ∃ i, k ≤ i ∧ E.activeMirrorFixed i := by
  rw [op114_n6_residual_termination_iff_space_closing]
  constructor
  · intro h s k m hs hk hm hm3 hnc E hchild
    obtain ⟨i, hi, hg⟩ := h s k m hs hk hm hm3 hnc E hchild
    exact ⟨i, hi, (op114_n6_survive_iff_active_mirror_fixed _ E i).1 ((op114_n6_survive_iff_gate _ E i).2 hg)⟩
  · intro h s k m hs hk hm hm3 hnc E hchild
    obtain ⟨i, hi, hf⟩ := h s k m hs hk hm hm3 hnc E hchild
    exact ⟨i, hi, (op114_n6_survive_iff_gate _ E i).1 ((op114_n6_survive_iff_active_mirror_fixed _ E i).2 hf)⟩

/-- The target follows from the statement in the space (through the repository's reduction certificate T0).
The typed object is thereby tied to the campaign at both ends: the statement in the space IS residual termination,
and residual termination implies the target.  The hypothesis is the missing object, not a proved fact.
LABEL: RESTATEMENT (N2's equivalence × T0TargetLaw `op114_t0_of_termination_raw`). -/
theorem op114_n6_target_of_space_closing
    (h : ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
        ∀ E : N6ExoticSpace (gstNavigationConstant s (1 + 3 ^ k * m)),
          (∃ j, op114_n2_surviveCell (gstNavigationConstant (s + k) m) j) →
          ∃ i, k ≤ i ∧ E.gate i) :
    ∀ K : Nat, 5 ≤ K → ∃ p : Nat, 1 ≤ p ∧ (4 ^ K / 3 ^ p) % 3 = 2 :=
  op114_t0_of_termination_raw ((op114_n6_residual_termination_iff_space_closing).2 h)


-- ============================================================================
-- §5  Axiom audit
-- ============================================================================

#print axioms N6ExoticSpace.instCanonical
#print axioms op114_n6_spaces_partition
#print axioms op114_n6_witness_iff_gate
#print axioms op114_n6_space_carry
#print axioms op114_n6_survive_iff_gate
#print axioms op114_n6_survive_iff_active_mirror_fixed
#print axioms op114_n6_altMinus_not_survive
#print axioms op114_n6_causality_next
#print axioms op114_n6_two_waves_bad
#print axioms op114_n6_world_projection
#print axioms op114_n6_world_projection_cleared
#print axioms op114_n6_world_projection_of_lt
#print axioms op114_n6_factor_five
#print axioms op114_n6_factor_seven
#print axioms op114_n6_cross_world
#print axioms op114_n6_binary_projection
#print axioms N6CardinalArithmetic.instCanonical
#print axioms op114_n6_Q_zero
#print axioms op114_n6_origin_causality_is_state_causality
#print axioms op114_n6_gate_in_origin_prefix
#print axioms op114_n6_dfold
#print axioms op114_n6_blocks_step
#print axioms op114_n6_residual_termination_iff_space_closing
#print axioms op114_n6_residual_termination_iff_space_mirror_closing
#print axioms op114_n6_target_of_space_closing
