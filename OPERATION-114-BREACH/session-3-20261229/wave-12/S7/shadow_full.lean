-- Operation 114, seat S7 — SHADOW CHECK (Lean core only; NOT a deliverable).
-- The repository modules need Mathlib and cannot be built in this sandbox (4.3 GB disk, no cache).
-- This file copies the repository DEFINITIONS verbatim (under their namespaces; structures trimmed to
-- the fields the laws touch, each copied field keeping its exact definition) and postulates the
-- ingredient THEOREMS as axioms with their exact statements; the new laws are then proved exactly as
-- in the deliverable S7OmegaObservedDigitLaw.lean.  It checks the composition proofs, not the ingredients.
namespace Finset
/-- shadow stand-in (core has no Finset): `range n` is the bound n; `p ∈ range n` is `p < n`. -/
def range (n : Nat) : Nat := n
instance : Membership Nat Nat := ⟨fun p s => p < s⟩
axiom mem_range {p n : Nat} : p ∈ range n ↔ p < n
/-- shadow stand-in: sum of f over p < s. -/
def sum (s : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun n ih => ih + f n) s
axiom sum_congr {s₁ s₂ : Nat} (h : s₁ = s₂) {f g : Nat → Nat} (hfg : ∀ x ∈ s₂, f x = g x) :
    sum s₁ f = sum s₂ g
end Finset

namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
structure Vertex where
  carry : Nat
  digit : Nat
def vertex (E t p : Nat) : Vertex where
  carry := carry4 (4^t * E) p
  digit := digit3 (4^t * E) p
end GSTCanonicalSevenAxisBridge

namespace GSTU2DEventTransport
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)
end GSTU2DEventTransport

namespace GSTFourPowerDirectResidue
def lteCoeff : Nat → Nat
  | 0 => 1
  | r+1 =>
      let c := lteCoeff r
      c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3
end GSTFourPowerDirectResidue

namespace GSTGraphV2InfiniteControl
structure InfiniteCell where
  seven : GSTCanonicalSevenAxisBridge.Vertex
def cell (E t p : Nat) : InfiniteCell :=
  let v := GSTCanonicalSevenAxisBridge.vertex E t p
  { seven := v }
def graph (E : Nat) : Nat → Nat → InfiniteCell := fun t p => cell E t p
end GSTGraphV2InfiniteControl

namespace GSTGraphV2OmegaWaveLaw
open GSTCanonicalSevenAxisBridge
open GSTU2DEventTransport
open GSTFourPowerDirectResidue (lteCoeff)
def omegaGeoSum (a core : Nat) : Nat :=
  Finset.sum (Finset.range core) (fun j => (4^(3^a))^j)
def omegaCutWord (a core : Nat) : Nat :=
  lteCoeff a * omegaGeoSum a core

axiom omega_observed_digit (s core k : Nat) (hk : 1 ≤ k) (hks : k ≤ s+1) :
    digit3 (4^(3^s * core)) (s + k) = ((omegaCutWord s 1 * core) % 3^k) / 3^(k-1)
axiom digit3_window (X j : Nat) : (X / 3^j) % 3 = (X % 3^(j+1)) / 3^j
axiom omega_cut_factor (a core : Nat) :
    4^(3^a * core) = 1 + 3^(a+1) * omegaCutWord a core
axiom graph_column_digit_exact (E t p : Nat) :
    (GSTGraphV2InfiniteControl.graph E t p).seven.digit = digit3 (4^t * E) p
axiom graph_column_carry_exact (E t p : Nat) :
    (GSTGraphV2InfiniteControl.graph E t p).seven.carry = carry4 (4^t * E) p
axiom omega_cut_digit (a core : Nat) : digit3 (4^(3^a * core)) (a+1) = core % 3
axiom omega_cut_carry_zero (a core : Nat) (ha : 1 ≤ a) :
    carry4 (4^(3^a * core)) (a+1) = 0
axiom omega_cut_happy_gate (a core : Nat) (ha : 1 ≤ a) (hcore : core % 3 = 2) :
    HappyCell (carry4 (4^(3^a * core)) (a+1)) (digit3 (4^(3^a * core)) (a+1))
end GSTGraphV2OmegaWaveLaw

namespace GSTGraphV2HandwrittenExponentialCascade
def originSuffix (n K : Nat) : Nat := n / 3^K
def uTailExponent (t n K : Nat) : Nat := 3^(t+K) * originSuffix n K
def uTailEnergy (t n K : Nat) : Nat := 4^(uTailExponent t n K)
end GSTGraphV2HandwrittenExponentialCascade

namespace GSTGraphV2HandwrittenOmegaUBlock
def originTrit (n : Nat) : Nat := n % 3
def originTail (n : Nat) : Nat := n / 3
def residualEnergy (s k m : Nat) : Nat := 4^(3^(s+k) * m)
def residualWidth (s : Nat) : Nat := 3^s
end GSTGraphV2HandwrittenOmegaUBlock

namespace GSTGraphV2PerfectPowerBlock
open GSTCanonicalSevenAxisBridge
axiom digit3_weighted_prefix_nat (R K : Nat) :
    Finset.sum (Finset.range K) (fun p => 3^p * digit3 R p) = R % 3^K
axiom digit3_add_shift (R b q : Nat) : digit3 R (b+q) = digit3 (R / 3^b) q
end GSTGraphV2PerfectPowerBlock

namespace GSTGraphV2Production
open GSTCanonicalSevenAxisBridge
open GSTGraphV2InfiniteControl
open GSTGraphV2HandwrittenOmegaUBlock
open GSTGraphV2HandwrittenExponentialCascade
structure Cell where
  seven : GSTCanonicalSevenAxisBridge.Vertex
def cell (E t p : Nat) : Cell :=
  let g := GSTGraphV2InfiniteControl.graph E t p
  { seven := g.seven }
structure Rectangle where
  left : Cell
def rectangle (E N p : Nat) : Rectangle := { left := cell E 0 p }
structure ResidualFrame where
  originTail : Nat
  childEnergy : Nat
  nextTailEnergy : Nat
  block : Rectangle
def residualFrame (s k m p : Nat) : ResidualFrame :=
  {
    originTail := originTail m
    childEnergy := residualEnergy s k m
    nextTailEnergy := 4^(3^(s+k+1) * originTail m)
    block := rectangle (residualEnergy s k m) (residualWidth s) p
  }
def residualGateRow (s k j : Nat) : Nat := s + k + 1 + j
structure OriginFrame where
  fullEnergy : Nat
  full : Cell
def originFrame (t n K x p : Nat) : OriginFrame :=
  {
    fullEnergy := 4^(3^t * n)
    full := cell (4^(3^t * n)) x p
  }
structure ResidualGateFrame where
  row : Nat
  residual : ResidualFrame
  originFrame : OriginFrame
def residualGateFrame (s k m j : Nat) : ResidualGateFrame :=
  let p := residualGateRow s k j
  {
    row := p
    residual := residualFrame s k m p
    originFrame := originFrame (s+k) m (j+1) 0 p
  }
end GSTGraphV2Production
-- Operation 114, seat S7 (GST-only law builder): THE WINDOW LAW AND THE GATE-ROW LTE CUT LAW.
-- Repository mathematics only (root GST files; no external mathematics):
--   law (a)  GSTGraphV2OmegaWaveLaw.omega_observed_digit × GSTGraphV2PerfectPowerBlock.digit3_weighted_prefix_nat
--            (+ digit3_add_shift, digit3_window):  for K ≤ s+1 the K digits of 4^(3^s * core) at rows
--            s+1, …, s+K are the base-3 digits of the mean rotation omegaCutWord s 1 * core:
--            (4^(3^s * core) / 3^(s+1)) % 3^K = (omegaCutWord s 1 * core) % 3^K.            (A2, A3)
--            The window wording of the seat map (division by 3^s, rows s..s+K-1) is FALSE (A4, A7);
--            it holds at K = 1 exactly when 3 | core.
--   law (b)  GSTGraphV2Production.residualGateRow × GSTGraphV2OmegaWaveLaw.omega_cut_digit /
--            omega_cut_carry_zero / omega_cut_happy_gate:  gate row j (= s+k+1+j) is the LTE cut row
--            of the j-th tail energy 4^(3^(s+k+j) * (m / 3^j)); it is a Happy cell whenever
--            (m / 3^j) % 3 = 2 and s+k+j ≥ 1.  j = 0: the residual child energy (origin trit);
--            j = 1: the frame's own nextTailEnergy (ORIGIN TAIL).                               (B, C)
-- Ingredient line numbers: operation-114/reports/S7.md.  Tactics: exact, rw, refine, unfold, omega,
-- decide on closed numerals only, rfl.  No sorry / admit / axiom / native_decide / set_option.

open GSTCanonicalSevenAxisBridge GSTU2DEventTransport GSTGraphV2OmegaWaveLaw GSTGraphV2PerfectPowerBlock

/-! ## A. The observer law read as a window: the tower digits are the mean rotation -/

/-- **A1 — one window digit.**  For `p + 1 ≤ s + 1`: digit `p` of the window
`4^(3^s * core) / 3^(s+1)` (row `s + 1 + p` of the power) is digit `p` of the mean rotation
`omegaCutWord s 1 * core`.  Composition: `digit3_add_shift` (shift the row by `s+1`),
`omega_observed_digit` (row `s + k`, `k = p+1`), `digit3_window` (digit of a window = digit of
the number). -/
theorem op114_s7_window_digit_eq_mean_rotation_digit (s core p : Nat) (hp : p + 1 ≤ s + 1) :
    digit3 (4^(3^s * core) / 3^(s+1)) p = digit3 (omegaCutWord s 1 * core) p := by
  have h1 : digit3 (4^(3^s * core)) (s + (p + 1))
      = ((omegaCutWord s 1 * core) % 3^(p+1)) / 3^(p+1-1) :=
    omega_observed_digit s core (p+1) (Nat.succ_pos p) hp
  rw [Nat.add_sub_cancel] at h1
  have h2 : digit3 (4^(3^s * core) / 3^(s+1)) p = digit3 (4^(3^s * core)) (s + 1 + p) :=
    (digit3_add_shift (4^(3^s * core)) (s+1) p).symm
  rw [h2]
  have h3 : s + 1 + p = s + (p + 1) := by omega
  rw [h3]
  exact h1.trans (digit3_window (omegaCutWord s 1 * core) p).symm

/-- **A2 — THE WINDOW LAW** (`omega_observed_digit` × `digit3_weighted_prefix_nat`).
For every `K ≤ s + 1` the `K` ternary digits of the power `4^(3^s * core)` at rows
`s+1, …, s+K` are the base-3 digits of the mean rotation `omegaCutWord s 1 * core`:
`(4^(3^s * core) / 3^(s+1)) % 3^K = (omegaCutWord s 1 * core) % 3^K`. -/
theorem op114_s7_window_prefix_nat (s core K : Nat) (hK : K ≤ s + 1) :
    (4^(3^s * core) / 3^(s+1)) % 3^K = (omegaCutWord s 1 * core) % 3^K := by
  have hL := digit3_weighted_prefix_nat (4^(3^s * core) / 3^(s+1)) K
  have hR := digit3_weighted_prefix_nat (omegaCutWord s 1 * core) K
  rw [← hL, ← hR]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpK : p + 1 ≤ K := by have := Finset.mem_range.mp hp; omega
  have hp1 : p + 1 ≤ s + 1 := Nat.le_trans hpK hK
  rw [op114_s7_window_digit_eq_mean_rotation_digit s core p hp1]

/-- **A3 — the same law as a sum of the power's own tower digits.** -/
theorem op114_s7_tower_digits_sum_nat (s core K : Nat) (hK : K ≤ s + 1) :
    Finset.sum (Finset.range K) (fun p => 3^p * digit3 (4^(3^s * core)) (s + 1 + p))
      = (omegaCutWord s 1 * core) % 3^K := by
  have h := op114_s7_window_prefix_nat s core K hK
  rw [← digit3_weighted_prefix_nat (4^(3^s * core) / 3^(s+1)) K] at h
  refine (Finset.sum_congr rfl (fun p _ => ?_)).trans h
  rw [digit3_add_shift]

/-- **A4 — the window wording of the seat map (M7 law F7) is FALSE.**  The window that starts at
row `s` (division by `3^s`) is not the mean rotation: its digit 0 is digit `s` of the power,
which is `0` for `s ≥ 1`, whereas digit 0 of the mean rotation is `core % 3`.  Instance
`s = 1`, `core = 1`, `K = 1`: `64 / 3 = 21 = 0211_3` has digit 0 equal to `0`, but the mean
rotation `omegaCutWord 1 1 = 7 = 21_3` is odd.  (The mean rotation's value is read off the
repository's `omega_cut_factor 1 1`: `64 = 1 + 9 * omegaCutWord 1 1`.) -/
theorem op114_s7_window_from_row_s_is_false :
    (4^(3^1 * 1) / 3^1) % 3^1 ≠ (omegaCutWord 1 1 * 1) % 3^1 := by
  have hp : (4:Nat)^(3^1 * 1) = 64 := rfl
  have h9 : (3:Nat)^(1+1) = 9 := rfl
  have hf : (4:Nat)^(3^1 * 1) = 1 + 3^(1+1) * omegaCutWord 1 1 := omega_cut_factor 1 1
  rw [hp, h9] at hf
  have hcut : omegaCutWord 1 1 = 7 := by omega
  have hL : (4^(3^1 * 1) / 3^1) % 3^1 = 0 := by
    show (64:Nat) / 3 % 3 = 0
    decide
  intro h
  rw [hL, hcut] at h
  have h' : (0:Nat) = (7:Nat) * 1 % 3 := h
  omega

/-- **A5 — why the window starts at row `s + 1`, not at row `s`.**  Above sheet zero, digit `s`
of the power `4^(3^s * core)` is `0` (the power is `1 + 3^(s+1) * omegaCutWord s core`). -/
theorem op114_s7_row_s_digit_zero (s core : Nat) (hs : 1 ≤ s) :
    digit3 (4^(3^s * core)) s = 0 := by
  have hf := omega_cut_factor s core
  have hp : 0 < 3^s := Nat.pow_pos (by decide)
  have h1 : 1 < 3^s := by
    have h3 : (3:Nat)^1 ≤ 3^s := by
      simpa using Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (by omega : 1 ≤ s)
    omega
  unfold digit3
  rw [hf, Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1,
    Nat.zero_add, Nat.mul_mod_right]

/-- **A6 — digit 0 of the mean rotation is the core's first trit** (observer law at `k = 1`
combined with the ν-law). -/
theorem op114_s7_mean_rotation_mod3 (s core : Nat) :
    (omegaCutWord s 1 * core) % 3 = core % 3 := by
  have h := omega_observed_digit s core 1 (by decide) (by omega)
  rw [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.div_one] at h
  exact h.symm.trans (omega_cut_digit s core)

/-- **A7 — the map's window (rows `s`, …, `s+K-1`) agrees with the mean rotation at `K = 1` exactly
when `3 | core`.**  Together with A4: the law F7 of the seat map, as literally worded, fails for
every `s ≥ 1` and every core with `core % 3 ≠ 0`; its corrected form is A2. -/
theorem op114_s7_window_from_row_s_K1_iff (s core : Nat) (hs : 1 ≤ s) :
    (4^(3^s * core) / 3^s) % 3^1 = (omegaCutWord s 1 * core) % 3^1 ↔ core % 3 = 0 := by
  rw [Nat.pow_one, op114_s7_mean_rotation_mod3]
  have hd : (4^(3^s * core) / 3^s) % 3 = digit3 (4^(3^s * core)) (s + 0) := by
    unfold digit3
    rw [Nat.add_zero]
  rw [hd, Nat.add_zero, op114_s7_row_s_digit_zero s core hs]
  exact eq_comm

/-! ## B. The production gate rows are LTE cut rows -/

/-- **B1 — index law.**  The `j`-th residual gate row is one above the sheet index `s + k + j`. -/
theorem op114_s7_gate_row_eq_succ (s k j : Nat) :
    GSTGraphV2Production.residualGateRow s k j = (s + k + j) + 1 := by
  unfold GSTGraphV2Production.residualGateRow
  omega

/-- **B2 — the gate row is the LTE cut row** (`residualGateRow` × `omega_cut_digit`).
Digit `residualGateRow s k j` of the `j`-th tail energy `4^(3^(s+k+j) * (m / 3^j))` is the
first ternary trit of its core. -/
theorem op114_s7_gate_row_cut_digit (s k m j : Nat) :
    digit3 (4^(3^(s+k+j) * (m / 3^j))) (GSTGraphV2Production.residualGateRow s k j)
      = (m / 3^j) % 3 := by
  rw [op114_s7_gate_row_eq_succ]
  exact omega_cut_digit (s+k+j) (m / 3^j)

/-- **B3 — the cut carry vanishes** (`residualGateRow` × `omega_cut_carry_zero`). -/
theorem op114_s7_gate_row_cut_carry_zero (s k m j : Nat) (h : 1 ≤ s + k + j) :
    carry4 (4^(3^(s+k+j) * (m / 3^j))) (GSTGraphV2Production.residualGateRow s k j) = 0 := by
  rw [op114_s7_gate_row_eq_succ]
  exact omega_cut_carry_zero (s+k+j) (m / 3^j) h

/-- **B4 — THE GATE-ROW GATE** (`residualGateRow` × `omega_cut_happy_gate`).
Whenever the `j`-th tail `(m / 3^j)` of the origin is ≡ 2 (mod 3), the `j`-th gate row of the
production frame carries digit two with carry zero: a Happy cell. -/
theorem op114_s7_gate_row_happy (s k m j : Nat) (h : 1 ≤ s + k + j) (hm : (m / 3^j) % 3 = 2) :
    HappyCell (carry4 (4^(3^(s+k+j) * (m / 3^j))) (GSTGraphV2Production.residualGateRow s k j))
      (digit3 (4^(3^(s+k+j) * (m / 3^j))) (GSTGraphV2Production.residualGateRow s k j)) := by
  rw [op114_s7_gate_row_eq_succ]
  exact omega_cut_happy_gate (s+k+j) (m / 3^j) h hm

/-- **B5 — the frame's own row field** is the gate row. -/
theorem op114_s7_gate_frame_row (s k m j : Nat) :
    (GSTGraphV2Production.residualGateFrame s k m j).row
      = GSTGraphV2Production.residualGateRow s k j := rfl

/-- **B6 — the first gate row (`j = 0`) is the LTE cut row of the residual child energy**
`residualEnergy s k m = 4^(3^(s+k) * m)` (the frame's `childEnergy`): digit = `m % 3`. -/
theorem op114_s7_first_gate_row_cut_digit (s k m : Nat) :
    digit3 (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m)
        (GSTGraphV2Production.residualGateRow s k 0) = m % 3 := by
  have h := op114_s7_gate_row_cut_digit s k m 0
  rw [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h
  exact h

/-- **B7 — the first gate row's cut carry is zero** from sheet index one onward. -/
theorem op114_s7_first_gate_row_cut_carry_zero (s k m : Nat) (h : 1 ≤ s + k) :
    carry4 (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m)
        (GSTGraphV2Production.residualGateRow s k 0) = 0 := by
  have h0 := op114_s7_gate_row_cut_carry_zero s k m 0 (by omega)
  rw [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h0
  exact h0

/-- **B8 — THE FIRST-GATE GATE on the residual child energy**: a Happy cell on the first gate
row whenever the origin trit `m % 3` is 2. -/
theorem op114_s7_first_gate_row_happy (s k m : Nat) (h : 1 ≤ s + k) (hm : m % 3 = 2) :
    HappyCell
      (carry4 (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m)
        (GSTGraphV2Production.residualGateRow s k 0))
      (digit3 (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m)
        (GSTGraphV2Production.residualGateRow s k 0)) := by
  have h0 := op114_s7_gate_row_happy s k m 0 (by omega) (by omega)
  rw [Nat.pow_zero, Nat.div_one, Nat.add_zero] at h0
  exact h0

/-- **B9 — the gate row `j = 1` is the LTE cut row of the frame's own `nextTailEnergy`**
`4^(3^(s+k+1) * originTail m)` (sheet `s+k+1`, core = the origin tail `m / 3`): digit two
there whenever the ORIGIN TAIL is ≡ 2 (mod 3). -/
theorem op114_s7_tail_gate_row_cut_digit (s k m : Nat) :
    digit3 (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m))
        (GSTGraphV2Production.residualGateRow s k 1)
      = GSTGraphV2HandwrittenOmegaUBlock.originTail m % 3 :=
  op114_s7_gate_row_cut_digit s k m 1

/-- **B10 — the tail gate's cut carry is zero** from sheet index two onward. -/
theorem op114_s7_tail_gate_row_cut_carry_zero (s k m : Nat) (h : 2 ≤ s + k) :
    carry4 (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m))
        (GSTGraphV2Production.residualGateRow s k 1) = 0 :=
  op114_s7_gate_row_cut_carry_zero s k m 1 (by omega)

/-- **B11 — THE ORIGIN-TAIL GATE**: a Happy cell on gate row `j = 1` whenever the origin tail
is ≡ 2 (mod 3). -/
theorem op114_s7_tail_gate_row_happy (s k m : Nat) (h : 2 ≤ s + k)
    (hm : GSTGraphV2HandwrittenOmegaUBlock.originTail m % 3 = 2) :
    HappyCell
      (carry4 (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m))
        (GSTGraphV2Production.residualGateRow s k 1))
      (digit3 (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m))
        (GSTGraphV2Production.residualGateRow s k 1)) :=
  op114_s7_gate_row_happy s k m 1 (by omega) hm

/-! ## C. The laws on the production frame's own cells -/

/-- **C1 — definitional bridge.**  The `nextTailEnergy` field of a residual frame is the
sheet-`(s+k+1)` energy of its `originTail` field. -/
theorem op114_s7_frame_nextTailEnergy (s k m p : Nat) :
    (GSTGraphV2Production.residualFrame s k m p).nextTailEnergy
      = 4^(3^(s+k+1) * (GSTGraphV2Production.residualFrame s k m p).originTail) := rfl

/-- **C2 — definitional bridge.**  The `childEnergy` field of a residual frame is the residual
child energy. -/
theorem op114_s7_frame_childEnergy (s k m p : Nat) :
    (GSTGraphV2Production.residualFrame s k m p).childEnergy
      = GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m := rfl

/-- **C3 — the production frame's row `j` is pinned to the gate row** (the `residual` field is
the residual frame at the gate row). -/
theorem op114_s7_gate_frame_residual_block_left (s k m j : Nat) :
    ((GSTGraphV2Production.residualGateFrame s k m j).residual.block.left)
      = GSTGraphV2Production.cell
          (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m) 0
          (GSTGraphV2Production.residualGateRow s k j) := rfl

/-- **C4 — digit bridge.**  Digit of a production cell at horizontal stride 0 = digit of its
energy (`graph_column_digit_exact`). -/
theorem op114_s7_cell_digit (E p : Nat) :
    (GSTGraphV2Production.cell E 0 p).seven.digit = digit3 E p := by
  show (GSTGraphV2InfiniteControl.graph E 0 p).seven.digit = digit3 E p
  rw [GSTGraphV2OmegaWaveLaw.graph_column_digit_exact, Nat.pow_zero, Nat.one_mul]

/-- **C5 — carry bridge.**  Carry of a production cell at horizontal stride 0 = carry of its
energy (`graph_column_carry_exact`). -/
theorem op114_s7_cell_carry (E p : Nat) :
    (GSTGraphV2Production.cell E 0 p).seven.carry = carry4 E p := by
  show (GSTGraphV2InfiniteControl.graph E 0 p).seven.carry = carry4 E p
  rw [GSTGraphV2OmegaWaveLaw.graph_column_carry_exact, Nat.pow_zero, Nat.one_mul]

/-- **C6 — THE PRODUCTION GATE CELL (first gate row).**  The left cell of the residual
rectangle of the production gate frame `residualGateFrame s k m 0` is Happy whenever the
origin trit `m % 3` is 2 (and `s + k ≥ 1`): digit two with carry zero on the frame's own
gate row. -/
theorem op114_s7_production_first_gate_cell_happy (s k m : Nat) (h : 1 ≤ s + k) (hm : m % 3 = 2) :
    HappyCell
      (((GSTGraphV2Production.residualGateFrame s k m 0).residual.block.left).seven.carry)
      (((GSTGraphV2Production.residualGateFrame s k m 0).residual.block.left).seven.digit) := by
  have hd := op114_s7_cell_digit (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m)
    (GSTGraphV2Production.residualGateRow s k 0)
  have hc := op114_s7_cell_carry (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m)
    (GSTGraphV2Production.residualGateRow s k 0)
  have hl : (GSTGraphV2Production.residualGateFrame s k m 0).residual.block.left
      = GSTGraphV2Production.cell (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m) 0
          (GSTGraphV2Production.residualGateRow s k 0) :=
    op114_s7_gate_frame_residual_block_left s k m 0
  rw [hl, hd, hc]
  exact op114_s7_first_gate_row_happy s k m h hm

/-- **C7 — the full-energy cell of the frame's origin frame is the same cell** (the origin
frame's `fullEnergy` is the residual child energy). -/
theorem op114_s7_gate_frame_full_cell_eq_left (s k m j : Nat) :
    (GSTGraphV2Production.residualGateFrame s k m j).originFrame.full
      = (GSTGraphV2Production.residualGateFrame s k m j).residual.block.left := rfl

/-- **C8 — THE ORIGIN-TAIL GATE CELL (energy form).**  The production cell at horizontal stride 0
and gate row `j = 1` of the frame's tail energy `4^(3^(s+k+1) * originTail m)` is Happy whenever
the origin tail is ≡ 2 (mod 3) and `s + k ≥ 2`. -/
theorem op114_s7_production_tail_gate_cell_happy (s k m : Nat) (h : 2 ≤ s + k)
    (hm : GSTGraphV2HandwrittenOmegaUBlock.originTail m % 3 = 2) :
    HappyCell
      ((GSTGraphV2Production.cell
          (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m)) 0
          (GSTGraphV2Production.residualGateRow s k 1)).seven.carry)
      ((GSTGraphV2Production.cell
          (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m)) 0
          (GSTGraphV2Production.residualGateRow s k 1)).seven.digit) := by
  have hl := op114_s7_cell_carry
    (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m))
    (GSTGraphV2Production.residualGateRow s k 1)
  have hd := op114_s7_cell_digit
    (4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m))
    (GSTGraphV2Production.residualGateRow s k 1)
  rw [hl, hd]
  exact op114_s7_tail_gate_row_happy s k m h hm

/-- **C9 — THE SAME CELL ON THE FRAME'S OWN FIELDS.**  The gate frame `residualGateFrame s k m 1`
pins its row to `residualGateRow s k 1` and its residual frame's `nextTailEnergy` to the tail
energy of C8; the cell of that energy at that row is Happy whenever the origin tail is ≡ 2 (mod 3). -/
theorem op114_s7_production_frame_tail_gate_cell_happy (s k m : Nat) (h : 2 ≤ s + k)
    (hm : GSTGraphV2HandwrittenOmegaUBlock.originTail m % 3 = 2) :
    HappyCell
      ((GSTGraphV2Production.cell
          ((GSTGraphV2Production.residualGateFrame s k m 1).residual.nextTailEnergy) 0
          (GSTGraphV2Production.residualGateFrame s k m 1).row).seven.carry)
      ((GSTGraphV2Production.cell
          ((GSTGraphV2Production.residualGateFrame s k m 1).residual.nextTailEnergy) 0
          (GSTGraphV2Production.residualGateFrame s k m 1).row).seven.digit) := by
  have he : (GSTGraphV2Production.residualGateFrame s k m 1).residual.nextTailEnergy
      = 4^(3^(s+k+1) * GSTGraphV2HandwrittenOmegaUBlock.originTail m) := rfl
  have hr : (GSTGraphV2Production.residualGateFrame s k m 1).row
      = GSTGraphV2Production.residualGateRow s k 1 :=
    op114_s7_gate_frame_row s k m 1
  rw [he, hr]
  exact op114_s7_production_tail_gate_cell_happy s k m h hm

/-! ## D. (a) × (b): the gate row is the bottom of the mean-rotation window -/

/-- **D1 — the tower window of the residual child energy** is the mean rotation of sheet
`s + k` (window law A2 on the production energy). -/
theorem op114_s7_residual_window_prefix_nat (s k m K : Nat) (hK : K ≤ s + k + 1) :
    (GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m / 3^(s+k+1)) % 3^K
      = (omegaCutWord (s+k) 1 * m) % 3^K :=
  op114_s7_window_prefix_nat (s+k) m K hK

/-- **D2 — the window above a gate row.**  The `K ≤ s+k+j+1` digits of the `j`-th tail energy
at and above the gate row `residualGateRow s k j` are the base-3 digits of its mean rotation
`omegaCutWord (s+k+j) 1 * (m / 3^j)`; for `K = 1` this is the cut law B2. -/
theorem op114_s7_gate_row_window_prefix_nat (s k m j K : Nat) (hK : K ≤ s + k + j + 1) :
    (4^(3^(s+k+j) * (m / 3^j)) / 3^(GSTGraphV2Production.residualGateRow s k j)) % 3^K
      = (omegaCutWord (s+k+j) 1 * (m / 3^j)) % 3^K := by
  rw [op114_s7_gate_row_eq_succ]
  exact op114_s7_window_prefix_nat (s+k+j) (m / 3^j) K hK

/-! ## Axiom audit of every theorem above (expected: only the standard axioms propext, Classical.choice, Quot.sound) -/
#print axioms op114_s7_window_digit_eq_mean_rotation_digit
#print axioms op114_s7_window_prefix_nat
#print axioms op114_s7_tower_digits_sum_nat
#print axioms op114_s7_window_from_row_s_is_false
#print axioms op114_s7_row_s_digit_zero
#print axioms op114_s7_mean_rotation_mod3
#print axioms op114_s7_window_from_row_s_K1_iff
#print axioms op114_s7_gate_row_eq_succ
#print axioms op114_s7_gate_row_cut_digit
#print axioms op114_s7_gate_row_cut_carry_zero
#print axioms op114_s7_gate_row_happy
#print axioms op114_s7_gate_frame_row
#print axioms op114_s7_first_gate_row_cut_digit
#print axioms op114_s7_first_gate_row_cut_carry_zero
#print axioms op114_s7_first_gate_row_happy
#print axioms op114_s7_tail_gate_row_cut_digit
#print axioms op114_s7_tail_gate_row_cut_carry_zero
#print axioms op114_s7_tail_gate_row_happy
#print axioms op114_s7_frame_nextTailEnergy
#print axioms op114_s7_frame_childEnergy
#print axioms op114_s7_gate_frame_residual_block_left
#print axioms op114_s7_cell_digit
#print axioms op114_s7_cell_carry
#print axioms op114_s7_production_first_gate_cell_happy
#print axioms op114_s7_gate_frame_full_cell_eq_left
#print axioms op114_s7_production_tail_gate_cell_happy
#print axioms op114_s7_production_frame_tail_gate_cell_happy
#print axioms op114_s7_residual_window_prefix_nat
#print axioms op114_s7_gate_row_window_prefix_nat
