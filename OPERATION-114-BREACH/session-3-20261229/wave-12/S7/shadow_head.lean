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
