/-
N12ParadoxMirrorLaw.lean — THE PARADOX–MIRROR Ω∞ LAW AND THE CANONICAL INVARIANT-SPACE SEPARATION
(Operation 114, wave 20, seat N12).  Boss's Tier-A moves 1 and 2 (BOSS-PALETTE §5), in Boss's vocabulary:

  move 1  "paradox space + mirror alternative space + Ω∞ wave recurrence → active mirror-fixed intersection"
          (modules/0037_docs_GST_OMEGA_PARADOX_MIRROR_LEAN_SURGERY_PLAN.md L506-L512; the proposed name
          `gst_paradox_active_fixed`, L520, never built);
  move 2  "C_s ∩ B₀ ∩ W_nat = E_s" (modules/0035_docs_GST_GRAPH_OMEGA_INFINITY_INTEGRATED.md L724; the Lean-facing form
          `gst_canonical_omega_separation`, L834-L841, never built) and its operational form
          `gst_no_complete_bad_paradox_omega` → `gst_canonical_omega_navigation` (modules/0037 L623-L644,
          modules/0038_docs_GST_PARADOX_MIRROR_OMEGA_CLOSURE.md L642, never built).

Boss's words used here (BOSS-PALETTE Principles 3 and 4): the Paradox energy is conserved, "exactly the same quantum
leaves FUTURE and enters PAST" (P36 L762-L763); the mirror is the inverse edge, CREATE ↔ DESTROY, SURVIVE fixed;
"event is ACTIVE and mirror(event) = event ↔ event = SURVIVE" (P38 L220-L225), so only the ACTIVE mirror-fixed
sector is a Happy Gate; there is no global mirror (the mirror image of an orbit is not an orbit, N2).

Repository mathematics only: ErdosTernary2.lean (gstInfiniteParadoxEnergy L6827, gstParadoxOrigin / gstParadoxFuture /
gstParadoxPast L8274-L8280, gstParadoxTransfer L8319, the transfer law L8359, gstOmega L6870,
gst_omega_parent_projection L6925, the event layer L8023-L8088, GSTSeededAffineBadTrace L7271 and L7276,
GSTCompleteBadTrace L8484, gstDigit_eq_zero_above_nat_ceiling L8435, GSTResidualOmegaTermination L7058) and the law
files of this folder N2SurviveCellLaw (the SURVIVE-cell law), N9DustLaw and N3RegenerationLaw (the counterexample
chart, the minimal origin).  No external or classical mathematics, no named outside theorem.

WHAT IS PROVED AND WHAT IS NOT.
  §0  The PARENT NUMBER X = z + A·T of a chart (L6875) decomposes as ORIGIN + FUTURE + PAST at every cut, the energy
      is the same at every cut, and the SHIFT LAW holds: as the index increases by one exactly the quantum
      `3^(s+1+j) · parentDigit` leaves the FUTURE and enters the PAST (both halves re-proved from the definitions; the
      monolith's L8359 is the same law).  The parent perfect power is origin + prefix + 3^k · (future + past).
  §1  The ACTIVE MIRROR-FIXED sector of the parent stream of a chart: ACTIVE ∧ mirror-fixed ↔ SURVIVE ↔ the
      Happy-Gate polynomial vanishes ↔ the parent number's cell at position k + j is SURVIVE ↔ the index lies in
      the Ω∞ zero set.  The stream is partitioned into SURVIVE / CREATE ∨ DESTROY / NEITHER.
  §2  A COMPLETE-BAD PARENT STREAM lies in the bad space: every cell of the parent's ×4 graph from position k on is
      accepted by the four-state bad-wave automaton, the stream IS the seeded bad language of the parent number, and
      every cell is CREATE, DESTROY or NEITHER -- never the active mirror-fixed sector.  The only direction that
      holds: meeting the active mirror-fixed sector ⟹ not complete-bad (and classically the converse).  Boss's
      operational form `gst_no_complete_bad_paradox_omega` (P37 L623-L644) is proved with the paradox wave as its
      hypothesis (`op114_n12_no_complete_bad_paradox_wave`): the wave itself is what no Lean file proves.
  §3  THE SEPARATION `C_s ∩ B₀ ∩ W_nat = E_s` is stated as a definition on the residual charts with the repository's
      objects (in_C = level s, in_B0 = the complete-bad Ω∞ trace, in_W_nat = the eventually-zero ternary ray of the
      origin, in_E = the closed origins and the unwitnessed children).  VERDICT: it is EXACTLY residual termination
      (`op114_n12_separation_iff_residual_termination`), i.e. N2's closing statement; it is NOT proved.  What is
      proved: every chart lies in C_s and in W_nat; the bad space from carry zero contains the stream; a
      counterexample chart lies in the intersection outside E_s; under N9's descent step a violation of the
      separation occurs at a MINIMAL ORIGIN; the separation follows from the descent step and the residual
      statement on minimal origins; the quiet parents lie in B₀.
THE TARGET IS NOT PROVED.  `GSTResidualOmegaTermination` (ErdosTernary2.lean L7058) stays open.
Tactics: exact, intro, refine, obtain, rcases, rintro, by_cases, rw, unfold, show, change, calc, omega (linear leaves,
one modular leaf), rfl, Classical.byContradiction (two theorems).
No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
-/
import ErdosTernary2
import N2SurviveCellLaw
import N9DustLaw

-- ============================================================================
-- §0  The parent number X = z + A·T of a chart: ORIGIN + FUTURE + PAST at every cut, the shift law
-- ============================================================================

/-- The PARENT NUMBER of a chart `(s, k, m)`: the `X` of `gstOmega` (L6875), `z + A·T` with `z = c s / 3^k`,
`A = 4^(3^s)` and `T = gstNavigationConstant (s+k) m`.  Its ternary digits at `j` are the Ω∞ parent digits
(L6883). -- LABEL: NEW (definition; the `X` of L6875 named once) -/
def op114_n12_X (s k m : Nat) : Nat :=
  c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m

/-- The parent number expanded. -- LABEL: NEW (definitional) -/
theorem op114_n12_X_eq (s k m : Nat) :
    op114_n12_X s k m = c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m := rfl

/-- The Ω∞ parent digit at index `j` is the parent number's ternary digit at `j` (L6883). -- LABEL: NEW (definitional) -/
theorem op114_n12_parent_digit (s k m j : Nat) :
    (gstOmega s k m j).parentDigit = gstDigit (op114_n12_X s k m) j := rfl

/-- **THE PARENT NUMBER DECOMPOSES AS ORIGIN + FUTURE + PAST AT EVERY CUT** (level `t = s`).
-- LABEL: RESTATEMENT of gst_infinite_paradox_energy_split (L8282) at the parent number -/
theorem op114_n12_parent_energy_split (s k m j : Nat) :
    gstInfiniteParadoxEnergy s (op114_n12_X s k m) j =
      gstParadoxOrigin + gstParadoxFuture s (op114_n12_X s k m) j +
        gstParadoxPast s (op114_n12_X s k m) j :=
  gst_infinite_paradox_energy_split s (op114_n12_X s k m) j

/-- **CONSERVATION**: at every cut the three parts sum to `1 + 3^(s+1)·X`.
-- LABEL: RESTATEMENT of gst_infinite_paradox_energy_conservation (L6830) at the parent number -/
theorem op114_n12_parent_energy_conserved (s k m j : Nat) :
    gstInfiniteParadoxEnergy s (op114_n12_X s k m) j = 1 + 3^(s+1) * op114_n12_X s k m :=
  gst_infinite_paradox_energy_conservation s (op114_n12_X s k m) j

/-- The Paradox energy of the parent number is the same at every cut. -- LABEL: NEW -/
theorem op114_n12_parent_energy_cut_invariant (s k m j : Nat) :
    gstInfiniteParadoxEnergy s (op114_n12_X s k m) (j+1) =
      gstInfiniteParadoxEnergy s (op114_n12_X s k m) j := by
  rw [op114_n12_parent_energy_conserved, op114_n12_parent_energy_conserved]

/-- **THE QUANTUM OF STEP j**: `3^(s+1+j)` times the Ω∞ parent digit (L8319 read on the parent number).
-- LABEL: NEW (definitional) -/
theorem op114_n12_parent_transfer_eq (s k m j : Nat) :
    gstParadoxTransfer s (op114_n12_X s k m) j = 3^(s+1+j) * (gstOmega s k m j).parentDigit := rfl

/-- The quantum read on the parent number's own ×4 graph: `3^(s+1+j)` times the digit at position `k + j`.
-- LABEL: NEW (gst_omega_parent_projection L6925) -/
theorem op114_n12_parent_transfer_row (s k m j : Nat) (hs : 1 ≤ s) :
    gstParadoxTransfer s (op114_n12_X s k m) j =
      3^(s+1+j) * gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j) := by
  rw [op114_n12_parent_transfer_eq, (gst_omega_parent_projection s k m j hs).1]

/-- **ONE QUANTUM LEAVES THE FUTURE**: the future at cut `j` is the future at cut `j+1` plus the quantum of
step `j` -- proved from the definitions (the monolith's `gst_paradox_future_transfer` L8322 at the parent number).
-- LABEL: NEW (re-proved from L8276 / L8319 through gst_residue_succ_exact L6780) -/
theorem op114_n12_parent_future_transfer (s k m j : Nat) :
    gstParadoxFuture s (op114_n12_X s k m) j =
      gstParadoxFuture s (op114_n12_X s k m) (j+1) + gstParadoxTransfer s (op114_n12_X s k m) j := by
  unfold gstParadoxFuture gstParadoxTransfer
  have hsplit :
      op114_n12_X s k m / 3^j =
        3 * (op114_n12_X s k m / 3^(j+1)) + gstDigit (op114_n12_X s k m) j := by
    have h := Nat.mod_add_div (op114_n12_X s k m / 3^j) 3
    have hq : op114_n12_X s k m / 3^j / 3 = op114_n12_X s k m / 3^(j+1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hq] at h
    calc
      op114_n12_X s k m / 3^j =
          (op114_n12_X s k m / 3^j) % 3 + 3 * (op114_n12_X s k m / 3^(j+1)) := h.symm
      _ = 3 * (op114_n12_X s k m / 3^(j+1)) + gstDigit (op114_n12_X s k m) j :=
          Nat.add_comm ((op114_n12_X s k m / 3^j) % 3) (3 * (op114_n12_X s k m / 3^(j+1)))
  have hpow : 3^(s+1+j) * 3 = 3^(s+1+(j+1)) := by
    rw [show s+1+(j+1) = (s+1+j)+1 by omega, Nat.pow_succ]
  have hfirst :
      3^(s+1+j) * (3 * (op114_n12_X s k m / 3^(j+1))) =
        3^(s+1+(j+1)) * (op114_n12_X s k m / 3^(j+1)) := by
    calc
      3^(s+1+j) * (3 * (op114_n12_X s k m / 3^(j+1))) =
          3^(s+1+j) * 3 * (op114_n12_X s k m / 3^(j+1)) :=
            (Nat.mul_assoc (3^(s+1+j)) 3 (op114_n12_X s k m / 3^(j+1))).symm
      _ = 3^(s+1+(j+1)) * (op114_n12_X s k m / 3^(j+1)) := by rw [hpow]
  calc
    3^(s+1+j) * (op114_n12_X s k m / 3^j) =
        3^(s+1+j) * (3 * (op114_n12_X s k m / 3^(j+1)) + gstDigit (op114_n12_X s k m) j) := by
      rw [hsplit]
    _ = 3^(s+1+j) * (3 * (op114_n12_X s k m / 3^(j+1))) + 3^(s+1+j) * gstDigit (op114_n12_X s k m) j :=
        Nat.mul_add _ _ _
    _ = 3^(s+1+(j+1)) * (op114_n12_X s k m / 3^(j+1)) + 3^(s+1+j) * gstDigit (op114_n12_X s k m) j := by
      rw [hfirst]

/-- **ONE QUANTUM ENTERS THE PAST**: the past at cut `j+1` is the past at cut `j` plus the same quantum -- proved
from the definitions (the monolith's `gst_paradox_past_transfer` L8348 at the parent number).
-- LABEL: NEW (re-proved from L8279 / L8319 through gst_residue_succ_exact L6780) -/
theorem op114_n12_parent_past_transfer (s k m j : Nat) :
    gstParadoxPast s (op114_n12_X s k m) (j+1) =
      gstParadoxPast s (op114_n12_X s k m) j + gstParadoxTransfer s (op114_n12_X s k m) j := by
  unfold gstParadoxPast gstParadoxTransfer
  rw [gst_residue_succ_exact, Nat.mul_add]
  have hpow :
      3^(s+1) * (3^j * gstDigit (op114_n12_X s k m) j) =
        3^(s+1+j) * gstDigit (op114_n12_X s k m) j := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [hpow]

/-- **THE SHIFT LAW OF THE PARENT STREAM** (Boss, P36 L762-L763): as the index increases by one, exactly the same
quantum leaves the FUTURE and enters the PAST (the monolith's `gst_paradox_transfer_exact` L8359 at the parent
number). -- LABEL: RESTATEMENT of gst_paradox_transfer_exact (L8359); both halves proved above -/
theorem op114_n12_parent_quantum_step (s k m j : Nat) :
    gstParadoxFuture s (op114_n12_X s k m) j =
        gstParadoxFuture s (op114_n12_X s k m) (j+1) + gstParadoxTransfer s (op114_n12_X s k m) j ∧
      gstParadoxPast s (op114_n12_X s k m) (j+1) =
        gstParadoxPast s (op114_n12_X s k m) j + gstParadoxTransfer s (op114_n12_X s k m) j :=
  ⟨op114_n12_parent_future_transfer s k m j, op114_n12_parent_past_transfer s k m j⟩

/-- **NO LOSS**: FUTURE + PAST is invariant under the step; the origin is untouched. -- LABEL: NEW -/
theorem op114_n12_parent_no_loss (s k m j : Nat) :
    gstParadoxFuture s (op114_n12_X s k m) j + gstParadoxPast s (op114_n12_X s k m) j =
      gstParadoxFuture s (op114_n12_X s k m) (j+1) + gstParadoxPast s (op114_n12_X s k m) (j+1) := by
  have h := op114_n12_parent_quantum_step s k m j
  omega

/-- The quantum moved over `N` consecutive steps of the parent stream starting at `j` (an explicit sum).
-- LABEL: NEW (definition) -/
def op114_n12_parentQuantumSum (s k m j N : Nat) : Nat :=
  match N with
  | 0 => 0
  | N+1 => op114_n12_parentQuantumSum s k m j N + gstParadoxTransfer s (op114_n12_X s k m) (j + N)

/-- **ACCUMULATION**: after `N` steps the FUTURE has lost, and the PAST has gained, exactly the sum of the `N`
quanta. -- LABEL: NEW -/
theorem op114_n12_parent_quantum_sum (s k m j N : Nat) :
    gstParadoxFuture s (op114_n12_X s k m) j =
        gstParadoxFuture s (op114_n12_X s k m) (j+N) + op114_n12_parentQuantumSum s k m j N ∧
      gstParadoxPast s (op114_n12_X s k m) (j+N) =
        gstParadoxPast s (op114_n12_X s k m) j + op114_n12_parentQuantumSum s k m j N := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    have hstep := op114_n12_parent_quantum_step s k m (j + N)
    have hsum : op114_n12_parentQuantumSum s k m j (N+1) =
        op114_n12_parentQuantumSum s k m j N +
          gstParadoxTransfer s (op114_n12_X s k m) (j + N) := rfl
    have hrow : j + (N + 1) = j + N + 1 := rfl
    rw [hsum, hrow]
    have h1 := ih.1
    have h2 := ih.2
    have h3 := hstep.1
    have h4 := hstep.2
    omega

/-- The quantum is positive exactly at the indices whose parent digit is nonzero. -- LABEL: NEW -/
theorem op114_n12_parent_transfer_pos_iff (s k m j : Nat) :
    0 < gstParadoxTransfer s (op114_n12_X s k m) j ↔ (gstOmega s k m j).parentDigit ≠ 0 := by
  rw [op114_n12_parent_transfer_eq]
  constructor
  · intro h hd0
    rw [hd0, Nat.mul_zero] at h
    exact absurd h (Nat.not_lt_zero _)
  · intro hd
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (Nat.pos_of_ne_zero hd)

/-- At a digit-two cell of the parent stream (SURVIVE or DESTROY) the quantum is exactly two units.
-- LABEL: NEW -/
theorem op114_n12_parent_transfer_two_units (s k m j : Nat) (hd : (gstOmega s k m j).parentDigit = 2) :
    gstParadoxTransfer s (op114_n12_X s k m) j = 2 * 3^(s+1+j) := by
  rw [op114_n12_parent_transfer_eq, hd]
  exact Nat.mul_comm _ _

/-- **THE PARENT PERFECT POWER**: `4^(3^s·(1+3^k·m))` is the origin, plus `3^(s+1)` times the handled prefix
`c s % 3^k`, plus `3^k` copies of the parent number's FUTURE + PAST -- at every cut.
-- LABEL: NEW (L6830 at the parent number × gst_navigation_affine_split L5583 × gst_navigation_decomposition L5220) -/
theorem op114_n12_parent_power_decomposition (s k m j : Nat) (hs : 1 ≤ s) :
    gstParadoxOrigin + 3^(s+1) * (c s % 3^k) +
        3^k * (gstParadoxFuture s (op114_n12_X s k m) j + gstParadoxPast s (op114_n12_X s k m) j) =
      4^(3^s * (1 + 3^k * m)) := by
  have hsplit := op114_n12_parent_energy_split s k m j
  have hcons := op114_n12_parent_energy_conserved s k m j
  have hFP : gstParadoxFuture s (op114_n12_X s k m) j + gstParadoxPast s (op114_n12_X s k m) j =
      3^(s+1) * op114_n12_X s k m := by
    have h1 : gstParadoxOrigin = 1 := rfl
    omega
  rw [hFP]
  have hmul : 3^k * (3^(s+1) * op114_n12_X s k m) = 3^(s+1) * (3^k * op114_n12_X s k m) := by
    calc
      3^k * (3^(s+1) * op114_n12_X s k m) = 3^k * 3^(s+1) * op114_n12_X s k m :=
          (Nat.mul_assoc (3^k) (3^(s+1)) (op114_n12_X s k m)).symm
      _ = 3^(s+1) * 3^k * op114_n12_X s k m := by rw [Nat.mul_comm (3^k) (3^(s+1))]
      _ = 3^(s+1) * (3^k * op114_n12_X s k m) := Nat.mul_assoc (3^(s+1)) (3^k) (op114_n12_X s k m)
  rw [hmul, Nat.add_assoc, ← Nat.mul_add, op114_n12_X_eq, ← gst_navigation_affine_split s k m hs]
  show gstParadoxOrigin + 3^(s+1) * gstNavigationConstant s (1 + 3^k * m) = 4^(3^s * (1 + 3^k * m))
  have h1 : gstParadoxOrigin = 1 := rfl
  rw [h1]
  exact (gst_navigation_decomposition s (1 + 3^k * m) hs).symm

/-- The parent ORIGIN energy (the parent Navigation Constant's Paradox energy at any depth) is the block `4^(3^s)`
times the child's Paradox energy carried by the Ω∞ orbit.
-- LABEL: RESTATEMENT of pg_energy_transport (PGDivisionGNavigationLaw L189) on the orbit -/
theorem op114_n12_parent_origin_transport (s k m K j : Nat) (hs : 1 ≤ s) :
    gstInfiniteParadoxEnergy s (gstNavigationConstant s (1 + 3^k * m)) K =
      4^(3^s) * (gstOmega s k m j).paradoxEnergy :=
  pg_energy_transport s k m K j hs

-- ============================================================================
-- §1  The ACTIVE MIRROR-FIXED sector of the parent stream of a chart
-- ============================================================================

/-- **ACTIVE AND MIRROR-FIXED ↔ SURVIVE**, on the parent stream of a chart (the four-case theorem, P38 L220-L225).
-- LABEL: RESTATEMENT of gst_omega_active_mirror_fixed_iff_survive (L8083) at the chart's parent stream -/
theorem op114_n12_active_fixed_iff_survive (s k m j : Nat) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      gstOmegaEvent s k m j = GSTOmegaEvent.survive :=
  gst_omega_active_mirror_fixed_iff_survive (gstOmegaEvent s k m j)

/-- ... and it is the vanishing of the Happy-Gate polynomial at the index.
-- LABEL: NEW (L8083 × N2 `op114_n2_omega_survive_iff_gate`) -/
theorem op114_n12_active_fixed_iff_gate (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  rw [op114_n12_active_fixed_iff_survive]
  exact op114_n2_omega_survive_iff_gate s k m j hs hk

/-- ... and it is the Happy cell of the parent stream: digit two at carry zero (NULL) or three (GST+).
-- LABEL: NEW (gst_omega_gate_polynomial_zero_iff L6943) -/
theorem op114_n12_active_fixed_iff_happy_cell (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      (gstOmega s k m j).parentDigit = 2 ∧
        ((gstOmega s k m j).parentCarry = 0 ∨ (gstOmega s k m j).parentCarry = 3) := by
  rw [op114_n12_active_fixed_iff_gate s k m j hs hk]
  exact gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)

/-- **THE PARENT STREAM OF A CHART IS THE PARENT NUMBER'S ×4 GRAPH FROM POSITION k**: the active mirror-fixed
sector of the stream at index `j` is the parent's SURVIVE cell at position `k + j`.
-- LABEL: NEW (gst_omega_parent_projection L6925 × N2 `op114_n2_parent_row_event`) -/
theorem op114_n12_active_fixed_iff_parent_row (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      pbRowEvent (gstNavigationConstant s (1 + 3^k*m)) (k + j) = GSTOmegaEvent.survive := by
  rw [op114_n12_active_fixed_iff_survive, op114_n2_parent_row_event s k m j hs]

/-- The active mirror-fixed sector of the parent stream IS the Ω∞ zero set (the Happy-Gate positions, L7009).
-- LABEL: NEW -/
theorem op114_n12_active_fixed_iff_zero_set (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      j ∈ GSTOmegaZeroSet s k m := by
  rw [op114_n12_active_fixed_iff_gate s k m j hs hk]
  exact Iff.rfl

/-- Inactive ↔ NEITHER (P38 L212-L218). -- LABEL: NEW (L8072, L8066) -/
theorem op114_n12_inactive_iff_neither (e : GSTOmegaEvent) :
    ¬ e.Active ↔ e = GSTOmegaEvent.neither := by
  cases e with
  | create => exact ⟨fun h => absurd trivial h, fun h => nomatch h⟩
  | destroy => exact ⟨fun h => absurd trivial h, fun h => nomatch h⟩
  | survive => exact ⟨fun h => absurd trivial h, fun h => nomatch h⟩
  | neither => exact ⟨fun _ => rfl, fun _ h' => h'⟩

/-- The active FREE sector (CREATE or DESTROY, P38 L212-L215) is the active part of the Ω∞ bad set.
-- LABEL: NEW -/
theorem op114_n12_active_free_iff_bad_set (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror ≠ gstOmegaEvent s k m j ↔
      j ∈ GSTOmegaBadSet s k m ∧ (gstOmegaEvent s k m j).Active := by
  constructor
  · rintro ⟨ha, hf⟩
    refine ⟨?_, ha⟩
    show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro hzero
    have hs' : gstOmegaEvent s k m j = GSTOmegaEvent.survive :=
      (op114_n2_omega_survive_iff_gate s k m j hs hk).2 hzero
    rw [hs'] at hf
    exact hf rfl
  · rintro ⟨hbad, ha⟩
    refine ⟨ha, ?_⟩
    intro hfixed
    have hs' : gstOmegaEvent s k m j = GSTOmegaEvent.survive :=
      (gst_omega_active_mirror_fixed_iff_survive (gstOmegaEvent s k m j)).1 ⟨ha, hfixed⟩
    change GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 at hbad
    exact hbad ((op114_n2_omega_survive_iff_gate s k m j hs hk).1 hs')

/-- **THE PARTITION OF THE PARENT STREAM** (P38 L53-L59): at every index exactly one of
ACTIVE mirror-fixed (= SURVIVE), ACTIVE free (= CREATE or DESTROY), inactive (= NEITHER).
-- LABEL: NEW -/
theorem op114_n12_stream_partition (s k m j : Nat) :
    ((gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) ∨
      ((gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror ≠ gstOmegaEvent s k m j) ∨
      ¬ (gstOmegaEvent s k m j).Active := by
  by_cases ha : (gstOmegaEvent s k m j).Active
  · by_cases hf : (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j
    · exact Or.inl ⟨ha, hf⟩
    · exact Or.inr (Or.inl ⟨ha, hf⟩)
  · exact Or.inr (Or.inr ha)

/-- **THE MIRROR IS THE INVERSE EDGE** on the stream: the event of the signed mirror cell of the Ω∞ parent state
is the mirror of the event (CREATE ↔ DESTROY, SURVIVE fixed, NEITHER fixed).
-- LABEL: RESTATEMENT of N2 `op114_n2_omega_mirror_event` (N2SurviveCellLaw L390; PB L116) -/
theorem op114_n12_mirror_event (s k m j : Nat) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = (gstOmegaEvent s k m j).mirror :=
  op114_n2_omega_mirror_event s k m j

/-- **THE Ω∞ WAVE RECURRENCE** (P37 L510, L537-L547): the parent stream is generated step by step by the
Ω∞ transition `gstOmegaStep` -- "the wave continues infinitely" belongs to the Ω-space dynamics.
-- LABEL: RESTATEMENT of gst_omega_universal_equation (L6890) -/
theorem op114_n12_wave_recurrence (s k m j : Nat) :
    gstOmega s k m (j+1) = gstOmegaStep (4^(3^s)) (gstOmega s k m j) :=
  gst_omega_universal_equation s k m j

/-- The parent carry of the stream advances by the ×4 edge equation of the physical graph (so the stream IS a
physical orbit -- unlike its mirror image, N2). -- LABEL: RESTATEMENT of gst_omega_parentCarry_succ (L7098) -/
theorem op114_n12_parent_carry_step (s k m j : Nat) :
    (gstOmega s k m (j+1)).parentCarry =
      ((gstOmega s k m j).parentCarry + 4 * (gstOmega s k m j).parentDigit) / 3 := by
  rw [op114_n12_wave_recurrence]
  rfl

/-- **THE ONLY DIRECTION THAT HOLDS** (the converse needs the wave recurrence, which no Lean file carries): if the
parent stream meets its active mirror-fixed sector at some index, it is not complete-bad.
-- LABEL: NEW -/
theorem op114_n12_meets_fixed_sector_of_not_bad (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : ¬ GSTOmegaInfiniteBadTrace s k m) :
    ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j := by
  obtain ⟨j, hj⟩ := (gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty s k m).1 h
  have hs' : gstOmegaEvent s k m j = GSTOmegaEvent.survive :=
    (op114_n2_omega_survive_iff_gate s k m j hs hk).2 hj
  exact ⟨j, by rw [hs']; trivial, by rw [hs']; rfl⟩

/-- **THE SECTOR LAW OF THE PARENT STREAM**: the stream meets its active mirror-fixed sector iff it is not
complete-bad (classical logic through L7040). -- LABEL: NEW (L7040 × L8083) -/
theorem op114_n12_meets_fixed_sector_iff_not_bad (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) ↔
      ¬ GSTOmegaInfiniteBadTrace s k m := by
  constructor
  · rintro ⟨j, ha, hf⟩ hbad
    exact op114_n2_bad_trace_active_free s k m hs hk hbad j ha hf
  · intro h
    exact op114_n12_meets_fixed_sector_of_not_bad s k m hs hk h

-- ============================================================================
-- §2  A COMPLETE-BAD PARENT STREAM LIES IN THE BAD SPACE; ITS CELLS ARE CREATE, DESTROY OR NEITHER
-- ============================================================================

/-- The complete-bad Ω∞ trace IS membership of every index in the Ω∞ bad set (L7035, L7013).
-- LABEL: NEW (definitional) -/
theorem op114_n12_bad_trace_iff_all_bad (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔ ∀ j, j ∈ GSTOmegaBadSet s k m := Iff.rfl

/-- **A COMPLETE-BAD PARENT STREAM LIES IN THE BAD SPACE OF THE PARENT NUMBER FROM POSITION k ON**: every cell of
the parent's ×4 graph at position `k + j` is accepted by the four-state bad-wave automaton (`GSTBadPair`, L4996).
-- LABEL: NEW (gst_omega_parent_projection L6925 × gst_omega_gate_polynomial_zero_iff L6943) -/
theorem op114_n12_bad_trace_parent_rows_bad (s k m : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    GSTBadPair (gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k+j))
      (gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j)) := by
  have hp := gst_omega_parent_projection s k m j hs
  intro hgate
  obtain ⟨hd, hC⟩ := hgate
  have hzero : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 :=
    (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).2
      ⟨hp.1.symm.trans hd, by rw [← hp.2]; exact hC⟩
  exact hbad j hzero

/-- The bad space from carry zero contains the stream: a parent number whose ×4 graph is complete-bad from
position zero (`GSTCompleteBadTrace`, L8484) has a complete-bad Ω∞ parent stream.
-- LABEL: NEW -/
theorem op114_n12_complete_bad_parent_in_stream (s k m : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k)
    (hbad : GSTCompleteBadTrace (gstNavigationConstant s (1 + 3^k*m))) :
    GSTOmegaInfiniteBadTrace s k m := by
  intro j
  change GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
  intro hzero
  obtain ⟨hd, hC⟩ := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).1 hzero
  have hp := gst_omega_parent_projection s k m j hs
  exact hbad (k + j) ⟨by rw [hp.1]; exact hd, by rw [hp.2]; exact hC⟩

/-- **THE STREAM IS THE SEEDED BAD LANGUAGE OF THE PARENT NUMBER** (L7276): the seed is the carry
`δ = (4·(c s % 3^k))/3^k` injected by the prefix `c s % 3^k`; the lower prefix is not discarded.
-- LABEL: RESTATEMENT of gst_omega_infiniteBadTrace_iff_seededAffine (L7276) -/
theorem op114_n12_bad_trace_iff_seeded (s k m : Nat) :
    GSTOmegaInfiniteBadTrace s k m ↔
      GSTSeededAffineBadTrace ((4 * (c s % 3^k)) / 3^k) (op114_n12_X s k m) :=
  gst_omega_infiniteBadTrace_iff_seededAffine s k m

/-- **ON A COMPLETE-BAD PARENT STREAM EVERY CELL IS CREATE, DESTROY OR NEITHER -- never the active mirror-fixed
sector.** -- LABEL: RESTATEMENT of N2 `op114_n2_bad_trace_cell_kinds` (N2SurviveCellLaw L287) -/
theorem op114_n12_bad_trace_cell_kinds (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create ∨ gstOmegaEvent s k m j = GSTOmegaEvent.destroy ∨
      gstOmegaEvent s k m j = GSTOmegaEvent.neither :=
  op114_n2_bad_trace_cell_kinds s k m hs hk hbad j

/-- The complete-bad parent stream never meets its active mirror-fixed sector. -- LABEL: NEW (N2 L267) -/
theorem op114_n12_bad_trace_never_active_fixed (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    ¬ ((gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) :=
  fun ⟨ha, hf⟩ => op114_n2_bad_trace_active_free s k m hs hk hbad j ha hf

/-- Every ACTIVE cell of a complete-bad parent stream is a free mirror pair: CREATE or DESTROY.
-- LABEL: RESTATEMENT of N2 `op114_n2_bad_trace_active_is_create_or_destroy` (N2SurviveCellLaw L277) -/
theorem op114_n12_bad_trace_active_is_create_or_destroy (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) (hActive : (gstOmegaEvent s k m j).Active) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create ∨ gstOmegaEvent s k m j = GSTOmegaEvent.destroy :=
  op114_n2_bad_trace_active_is_create_or_destroy s k m hs hk hbad j hActive

/-- **NO GLOBAL MIRROR** (the cell-level statement N2 proved): the mirror image of a complete-bad stream has no
active mirror-fixed cell either -- mirroring the cells exchanges CREATE ↔ DESTROY and fixes SURVIVE, so the mirror
image has exactly the stream's SURVIVE cells, and there are none.
-- LABEL: NEW (PB L116 × N2 L267 × L8078) -/
theorem op114_n12_mirror_image_never_active_fixed (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    ¬ ((gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j))).Active ∧
      (gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j))).mirror =
        gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j))) := by
  rintro ⟨ha, hf⟩
  rw [op114_n12_mirror_event s k m j] at ha hf
  have hinv := gst_omega_event_mirror_involutive (gstOmegaEvent s k m j)
  refine op114_n12_bad_trace_never_active_fixed s k m hs hk hbad j ⟨?_, (hinv.symm.trans hf).symm⟩
  cases hb : gstOmegaEvent s k m j with
  | create => trivial
  | destroy => trivial
  | survive => trivial
  | neither =>
    rw [hb] at ha
    exact ha.elim

/-- **COMPLETE Ω BADNESS AS A PROJECTION** (P37 L584-L590, the proposed `GSTOmegaCompleteBad`): every parent cell
of an Ω∞ stream is accepted by the four-state bad-wave automaton. -- LABEL: NEW (definition) -/
def op114_n12_complete_bad (Ω : Nat → GSTOmegaState) : Prop :=
  ∀ p, GSTBadPair (Ω p).parentCarry (Ω p).parentDigit

/-- **COMPLETE-BAD ↔ NO SURVIVE** (P37 L597-L604, the proposed `gst_omega_completeBad_iff_no_survive`) on every Ω∞
stream whose parent carries stay on the 12-cell lattice. -- LABEL: NEW (L8044 × L4996) -/
theorem op114_n12_complete_bad_iff_no_survive (Ω : Nat → GSTOmegaState) (hlattice : ∀ p, (Ω p).parentCarry < 4) :
    op114_n12_complete_bad Ω ↔ ∀ p, gstOmegaEventOfState (Ω p) ≠ GSTOmegaEvent.survive := by
  constructor
  · intro hbad p hsurvive
    have hraw := (gst_omega_event_survive_iff_raw (Ω p)).1 hsurvive
    have hout : gstOmegaParentOutputDigit (Ω p) = 2 := hraw.2
    unfold gstOmegaParentOutputDigit gstOutputDigit at hout
    rw [hraw.1] at hout
    have hC := hlattice p
    apply hbad p
    exact ⟨hraw.1, by omega⟩
  · intro hno p hgate
    obtain ⟨hd, hC⟩ := hgate
    apply hno p
    apply (gst_omega_event_survive_iff_raw (Ω p)).2
    refine ⟨hd, ?_⟩
    unfold gstOmegaParentOutputDigit gstOutputDigit
    rw [hd]
    rcases hC with h0 | h3
    · rw [h0]
    · rw [h3]

/-- **THE OPERATIONAL FORM OF `gst_no_complete_bad_paradox_omega`** (P37 L623-L644; P38 L610-L631): an Ω∞ stream
that carries a paradox/mirror wave -- some cell is ACTIVE and mirror-fixed -- is not complete-bad.  The wave itself
("an infinite canonical active wave ... must intersect the active mirror-fixed sector", P38 L310-L313) is the
hypothesis that no Lean file of the repository proves. -- LABEL: NEW (L8083 × L8044) -/
theorem op114_n12_no_complete_bad_paradox_wave (Ω : Nat → GSTOmegaState)
    (hlattice : ∀ p, (Ω p).parentCarry < 4)
    (hwave : ∃ p, (gstOmegaEventOfState (Ω p)).Active ∧
      (gstOmegaEventOfState (Ω p)).mirror = gstOmegaEventOfState (Ω p)) :
    ¬ op114_n12_complete_bad Ω := by
  intro hbad
  obtain ⟨p, ha, hf⟩ := hwave
  have hs : gstOmegaEventOfState (Ω p) = GSTOmegaEvent.survive :=
    (gst_omega_active_mirror_fixed_iff_survive _).1 ⟨ha, hf⟩
  exact (op114_n12_complete_bad_iff_no_survive Ω hlattice).1 hbad p hs

/-- The operational form on the parent stream of a chart (its carries stay on the lattice, N2 L185).
-- LABEL: NEW -/
theorem op114_n12_no_complete_bad_paradox_chart (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hwave : ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) :
    ¬ op114_n12_complete_bad (gstOmega s k m) :=
  op114_n12_no_complete_bad_paradox_wave (gstOmega s k m)
    (fun j => op114_n2_omega_parentCarry_lt_four s k m j hs hk) hwave

/-- On the chart, the projection form of complete badness IS the Ω∞ complete-bad trace.
-- LABEL: NEW -/
theorem op114_n12_complete_bad_iff_bad_trace (s k m : Nat) :
    op114_n12_complete_bad (gstOmega s k m) ↔ GSTOmegaInfiniteBadTrace s k m := by
  constructor
  · intro hbad j
    change GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro hzero
    obtain ⟨hd, hC⟩ := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).1 hzero
    exact hbad j ⟨hd, hC⟩
  · intro hbad
    intro p hgate
    obtain ⟨hd, hC⟩ := hgate
    have hzero : GSTOmegaGatePolynomial (gstOmega s k m p) = 0 :=
      (gst_omega_gate_polynomial_zero_iff (gstOmega s k m p)).2 ⟨hd, hC⟩
    have hne := hbad p
    change GSTOmegaGatePolynomial (gstOmega s k m p) ≠ 0 at hne
    exact hne hzero

-- ============================================================================
-- §3  THE CANONICAL INVARIANT-SPACE SEPARATION `C_s ∩ B₀ ∩ W_nat = E_s` (Boss's move 2)
-- ============================================================================

/-- `C_s` (P35 L703): "the canonical perfect-power Ω∞ manifold generated by `Q_s`".  On a chart: the parent
`Q_s (1 + 3^k m)` with its Ω∞ orbit `gstOmega s k m` (L6870) lies on the manifold at level `s`.
-- LABEL: NEW (definition) -/
def op114_n12_in_C (s _k _m : Nat) : Prop := 1 ≤ s

/-- `B₀` (P35 L711): "the greatest-fixed-point GST bad space starting from carry zero" (P35 L377-L387).  On a
chart: the parent stream is complete-bad -- every index of the Ω∞ parent stream lies in the bad space (L7035),
which IS the seeded bad language of the parent number (L7276). -- LABEL: NEW (definition) -/
def op114_n12_in_B0 (s k m : Nat) : Prop := GSTOmegaInfiniteBadTrace s k m

/-- `W_nat` (P35 L719): "the natural-origin component: exponent rays that are eventually zero".  On a chart: the
ternary ray of the origin `m` is eventually zero (L8435 for every natural `m`). -- LABEL: NEW (definition) -/
def op114_n12_in_W_nat (_s _k m : Nat) : Prop := ∀ j, m + 1 ≤ j → gstDigit m j = 0

/-- `E_s` (P35 L727): "the explicitly handled exceptional/base component".  On a chart: the closed origins
(`GSTOriginClosed`, L5964 -- the origins the residual statement already handles) and the unwitnessed children (the
child `Q_(s+k) m` has no Navigation witness: the exceptional Cantorian component). -- LABEL: NEW (definition) -/
def op114_n12_in_E (s k m : Nat) : Prop :=
  GSTOriginClosed s k (m % 3) ∨ ¬ GSTNavigationWitness (gstNavigationConstant (s+k) m)

/-- **Boss's separation `C_s ∩ B₀ ∩ W_nat = E_s`**, in the form the repository supports: every residual chart lying
in the three spaces lies in the handled component (the theorem `gst_canonical_omega_separation` of P35 L834-L841 and
the operational form `gst_no_complete_bad_paradox_omega` of P37 L623-L644, never built).
-- LABEL: NEW (definition) -/
def op114_n12_separation : Prop :=
  ∀ s k m, 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 →
    op114_n12_in_C s k m → op114_n12_in_B0 s k m → op114_n12_in_W_nat s k m → op114_n12_in_E s k m

/-- Every chart at level `s ≥ 1` lies in `C_s`. -- LABEL: NEW -/
theorem op114_n12_chart_in_C (s k m : Nat) (hs : 1 ≤ s) : op114_n12_in_C s k m := hs

/-- Every natural origin lies in `W_nat`: its ternary ray is eventually zero (L8435).
-- LABEL: NEW (gstDigit_eq_zero_above_nat_ceiling L8435) -/
theorem op114_n12_chart_in_W_nat (s _k _m : Nat) : op114_n12_in_W_nat s _k _m :=
  fun j hj => gstDigit_eq_zero_above_nat_ceiling _m j hj

/-- Membership in `B₀` on the chart, in N2's cell language: the parent number's ×4 graph has no SURVIVE cell from
position `k` on. -- LABEL: RESTATEMENT of N2 `op114_n2_bad_trace_iff_parent_no_survive_from_k` (L250) -/
theorem op114_n12_in_B0_iff_parent_no_survive_from_k (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    op114_n12_in_B0 s k m ↔
      ∀ i, k ≤ i → ¬ op114_n2_surviveCell (gstNavigationConstant s (1 + 3^k*m)) i :=
  op114_n2_bad_trace_iff_parent_no_survive_from_k s k m hs hk

/-- The bad space from carry zero contains the parent stream: `GSTCompleteBadTrace` of the parent number puts the
chart in `B₀`. -- LABEL: NEW -/
theorem op114_n12_complete_bad_parent_in_B0 (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTCompleteBadTrace (gstNavigationConstant s (1 + 3^k*m))) : op114_n12_in_B0 s k m :=
  op114_n12_complete_bad_parent_in_stream s k m hs hk hbad

/-- Membership in `B₀` read on the parent number: the seeded bad language with the prefix carry as seed.
-- LABEL: NEW (L7276) -/
theorem op114_n12_in_B0_iff_seeded (s k m : Nat) :
    op114_n12_in_B0 s k m ↔
      GSTSeededAffineBadTrace ((4 * (c s % 3^k)) / 3^k) (op114_n12_X s k m) :=
  op114_n12_bad_trace_iff_seeded s k m

/-- **THE SEPARATION IS EXACTLY RESIDUAL TERMINATION.**  In the repository's objects, Boss's
`C_s ∩ B₀ ∩ W_nat ⊆ E_s` on the residual charts (the operational form of `gst_no_complete_bad_paradox_omega`) is
the campaign's missing object `GSTResidualOmegaTermination` (L7058).  NOT PROVED.
-- LABEL: NEW -/
theorem op114_n12_separation_iff_residual_termination :
    op114_n12_separation ↔ GSTResidualOmegaTermination := by
  constructor
  · intro hsep s k m hs hk hm hm3 hnot hw hbad
    rcases hsep s k m hk hm hm3 hs hbad (op114_n12_chart_in_W_nat s k m) with hclosed | hnow
    · exact hnot hclosed
    · exact hnow hw
  · intro hT s k m hk hm hm3 hC hB hW
    by_cases hclosed : GSTOriginClosed s k (m % 3)
    · exact Or.inl hclosed
    · by_cases hw : GSTNavigationWitness (gstNavigationConstant (s+k) m)
      · exact absurd (hT s k m hC hk hm hm3 hclosed hw hB) (not_false)
      · exact Or.inr hw

/-- The separation is N2's closing statement in cell language. -- LABEL: NEW (× N2 L318) -/
theorem op114_n12_separation_iff_closing_cell :
    op114_n12_separation ↔ op114_n2_closing_cell :=
  (op114_n12_separation_iff_residual_termination).trans (op114_n2_residual_termination_iff_closing_cell)

/-- **A COUNTEREXAMPLE CHART lies in `C_s ∩ B₀ ∩ W_nat` and outside `E_s`** (N3's `op114_n3_bad_chart`).
-- LABEL: NEW -/
theorem op114_n12_counterexample_outside_E (s k m : Nat) (h : op114_n3_bad_chart s k m) :
    op114_n12_in_C s k m ∧ op114_n12_in_B0 s k m ∧ op114_n12_in_W_nat s k m ∧
      ¬ op114_n12_in_E s k m := by
  obtain ⟨hs, hk, hm, hm3, hnc, hw, hbad⟩ := h
  refine ⟨hs, hbad, op114_n12_chart_in_W_nat s k m, ?_⟩
  intro hE
  rcases hE with hc | hnow
  · exact hnc hc
  · exact hnow hw

/-- The separation holds iff no counterexample chart exists. -- LABEL: NEW -/
theorem op114_n12_separation_of_no_counterexample (h : ¬ ∃ s k m, op114_n3_bad_chart s k m) :
    op114_n12_separation := by
  intro s k m hk hm hm3 hC hB hW
  by_cases hc : GSTOriginClosed s k (m % 3)
  · exact Or.inl hc
  · refine Or.inr ?_
    intro hw
    exact h ⟨s, k, m, hC, hk, hm, hm3, hc, hw, hB⟩

/-- A VIOLATION of the separation: a residual chart that lies in the three spaces and outside `E_s`.
-- LABEL: NEW (definition) -/
def op114_n12_violation (s k m : Nat) : Prop :=
  1 ≤ k ∧ 1 ≤ m ∧ m % 3 ≠ 0 ∧
    op114_n12_in_C s k m ∧ op114_n12_in_B0 s k m ∧ op114_n12_in_W_nat s k m ∧ ¬ op114_n12_in_E s k m

/-- A violation of the separation IS a counterexample chart (N3's `op114_n3_bad_chart`, L552).
-- LABEL: NEW -/
theorem op114_n12_violation_iff_bad_chart (s k m : Nat) :
    op114_n12_violation s k m ↔ op114_n3_bad_chart s k m := by
  constructor
  · intro ⟨hk, hm, hm3, hC, hB, hW, hnotE⟩
    have hc : ¬ GSTOriginClosed s k (m % 3) := fun hc => hnotE (Or.inl hc)
    have hw : GSTNavigationWitness (gstNavigationConstant (s+k) m) :=
      Classical.byContradiction (fun hnow => hnotE (Or.inr hnow))
    exact ⟨hC, hk, hm, hm3, hc, hw, hB⟩
  · intro ⟨hs, hk, hm, hm3, hnc, hw, hbad⟩
    refine ⟨hk, hm, hm3, hs, hbad, op114_n12_chart_in_W_nat s k m, ?_⟩
    intro hE
    rcases hE with hc | hnow
    · exact hnc hc
    · exact hnow hw

/-- A violation of the separation refutes it. -- LABEL: NEW -/
theorem op114_n12_not_separation_of_violation (h : ∃ s k m, op114_n12_violation s k m) :
    ¬ op114_n12_separation := by
  obtain ⟨s, k, m, hv⟩ := h
  intro hsep
  obtain ⟨hk, hm, hm3, hC, hB, hW, hnotE⟩ := hv
  exact hnotE (hsep s k m hk hm hm3 hC hB hW)

/-- A refuted separation has a violation (classical logic). -- LABEL: NEW -/
theorem op114_n12_violation_of_not_separation (h : ¬ op114_n12_separation) :
    ∃ s k m, op114_n12_violation s k m := by
  refine Classical.byContradiction (fun hno => ?_)
  apply h
  intro s k m hk hm hm3 hC hB hW
  by_cases hE : op114_n12_in_E s k m
  · exact hE
  · exact absurd ⟨s, k, m, hk, hm, hm3, hC, hB, hW, hE⟩ hno

/-- **THE INCLUSION N9 GIVES**: a violation of the separation is a counterexample chart; under the descent step
some counterexample chart has a MINIMAL ORIGIN -- `m = 1`, `m = 2 mod 3`, or a closed descendant (N9's assembly).
The separation therefore reduces to the residual charts with a minimal origin.
-- LABEL: NEW (× N9 `op114_n9_minimal_bad_chart_is_minimal_origin` L521) -/
theorem op114_n12_minimal_violation (hstep : op114_n9_descent_step)
    (h : ∃ s k m, op114_n12_violation s k m) :
    ∃ s k m, op114_n12_violation s k m ∧ op114_n9_minimal_origin s k m := by
  have hbad : ∃ s k m, op114_n3_bad_chart s k m := by
    obtain ⟨s, k, m, hv⟩ := h
    exact ⟨s, k, m, (op114_n12_violation_iff_bad_chart s k m).1 hv⟩
  obtain ⟨s, k, m, hb, hmo⟩ := op114_n9_minimal_bad_chart_is_minimal_origin hstep hbad
  exact ⟨s, k, m, (op114_n12_violation_iff_bad_chart s k m).2 hb, hmo⟩

/-- **THE SEPARATION FROM THE DESCENT STEP AND THE MINIMAL ORIGINS** (N9's ledger in the separation vocabulary).
-- LABEL: NEW (× N9 `op114_n9_termination_of_descent_step_and_minimal` L554) -/
theorem op114_n12_separation_of_descent_step_and_minimal (hstep : op114_n9_descent_step)
    (hmin : op114_n9_residual_minimal) : op114_n12_separation :=
  (op114_n12_separation_iff_residual_termination).2 (op114_n9_termination_of_descent_step_and_minimal hstep hmin)

/-- The quiet component lies in `B₀`: a parent number without any ternary digit two has a complete-bad stream (no
SURVIVE cell and no DESTROY cell: every cell is NEITHER or CREATE).
-- LABEL: NEW -/
theorem op114_n12_quiet_parent_in_B0 (s k m : Nat) (hs : 1 ≤ s)
    (hquiet : ∀ i, gstDigit (gstNavigationConstant s (1 + 3^k*m)) i ≠ 2) : op114_n12_in_B0 s k m := by
  show GSTOmegaInfiniteBadTrace s k m
  intro j
  change GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
  intro hzero
  obtain ⟨hd, hC⟩ := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).1 hzero
  have hp := gst_omega_parent_projection s k m j hs
  exact hquiet (k + j) (by rw [hp.1]; exact hd)

-- ============================================================================
-- Axiom audit
-- ============================================================================
#print axioms op114_n12_X
#print axioms op114_n12_X_eq
#print axioms op114_n12_parent_digit
#print axioms op114_n12_parent_energy_split
#print axioms op114_n12_parent_energy_conserved
#print axioms op114_n12_parent_energy_cut_invariant
#print axioms op114_n12_parent_transfer_eq
#print axioms op114_n12_parent_transfer_row
#print axioms op114_n12_parent_future_transfer
#print axioms op114_n12_parent_past_transfer
#print axioms op114_n12_parent_quantum_step
#print axioms op114_n12_parent_no_loss
#print axioms op114_n12_parentQuantumSum
#print axioms op114_n12_parent_quantum_sum
#print axioms op114_n12_parent_transfer_pos_iff
#print axioms op114_n12_parent_transfer_two_units
#print axioms op114_n12_parent_power_decomposition
#print axioms op114_n12_parent_origin_transport
#print axioms op114_n12_active_fixed_iff_survive
#print axioms op114_n12_active_fixed_iff_gate
#print axioms op114_n12_active_fixed_iff_happy_cell
#print axioms op114_n12_active_fixed_iff_parent_row
#print axioms op114_n12_active_fixed_iff_zero_set
#print axioms op114_n12_inactive_iff_neither
#print axioms op114_n12_active_free_iff_bad_set
#print axioms op114_n12_stream_partition
#print axioms op114_n12_mirror_event
#print axioms op114_n12_meets_fixed_sector_of_not_bad
#print axioms op114_n12_meets_fixed_sector_iff_not_bad
#print axioms op114_n12_bad_trace_iff_all_bad
#print axioms op114_n12_bad_trace_parent_rows_bad
#print axioms op114_n12_complete_bad_parent_in_stream
#print axioms op114_n12_bad_trace_iff_seeded
#print axioms op114_n12_bad_trace_cell_kinds
#print axioms op114_n12_bad_trace_never_active_fixed
#print axioms op114_n12_bad_trace_active_is_create_or_destroy
#print axioms op114_n12_mirror_image_never_active_fixed
#print axioms op114_n12_wave_recurrence
#print axioms op114_n12_parent_carry_step
#print axioms op114_n12_complete_bad
#print axioms op114_n12_complete_bad_iff_no_survive
#print axioms op114_n12_no_complete_bad_paradox_wave
#print axioms op114_n12_no_complete_bad_paradox_chart
#print axioms op114_n12_complete_bad_iff_bad_trace
#print axioms op114_n12_in_C
#print axioms op114_n12_in_B0
#print axioms op114_n12_in_W_nat
#print axioms op114_n12_in_E
#print axioms op114_n12_separation
#print axioms op114_n12_chart_in_C
#print axioms op114_n12_chart_in_W_nat
#print axioms op114_n12_in_B0_iff_parent_no_survive_from_k
#print axioms op114_n12_complete_bad_parent_in_B0
#print axioms op114_n12_in_B0_iff_seeded
#print axioms op114_n12_separation_iff_residual_termination
#print axioms op114_n12_separation_iff_closing_cell
#print axioms op114_n12_counterexample_outside_E
#print axioms op114_n12_separation_of_no_counterexample
#print axioms op114_n12_violation
#print axioms op114_n12_violation_iff_bad_chart
#print axioms op114_n12_not_separation_of_violation
#print axioms op114_n12_violation_of_not_separation
#print axioms op114_n12_minimal_violation
#print axioms op114_n12_separation_of_descent_step_and_minimal
#print axioms op114_n12_quiet_parent_in_B0
