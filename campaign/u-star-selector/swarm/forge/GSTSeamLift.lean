import ErdosTernary2

/-!
# F14 — THE SEAM LIFT AS A FINITE OBJECT (statements only)

`gst_navigation_witness_all_of_residual` (ET2:6013) leaves exactly
`GSTResidualNavigationLift` (ET2:6004) on `GSTResidualBoundary` (ET2:5974).
This file is that lift as ONE FINITE OBJECT: an explicit table of residual
sheet-classes (σ, k, r), each entry carrying its Law-6-pinned window offset
`off(σ,k) = ⌊4·(c_σ mod 3^k)/3^k⌋` (the banked Ω∞ `delta` coordinate of
`gstOmega`, ET2:6870), plus the per-entry certificate — a well-founded
bad-pair Ω-descent graph whose edges are the banked green Ω∞ equations
(`gst_omega_universal_equation` ET2:6890; strict descent n → n/3 by
`gst_omega_descent_succ` :7076, conserved paradoxEnergy by
`gst_omega_paradoxEnergy_succ` :7092).  Master: table verified ⇒ the residual
lift ⇒ (banked :6013) ⇒ the full Navigation witness theorem.  HFTAIL is
bypassed structurally: the termination input is the exhibited finite graph,
never `omegaShadowTailF` (GSTGraphV2OmegaWaveLaw.lean:2998; the quarantined
ET2:7066 route — `gst_residual_navigation_lift_of_omega_termination` — is
not used).

## THE HONEST AUDIT — 31 ENTRIES, NOT I02's 30
I02's §statements table is INCOMPLETE.  The banked `GSTResidualBoundary`
(ET2:5974) compresses to exactly 31 cells; the missed cell is (σ=3, k=2, r=2)
— genuinely graph-residual: the row-2 origin cut fails
(`((c₃/9)%3 + 2)%3 = 0 ≠ 2`, since `c₃ mod 27 = 16`), the prefix rows 0,1 of
`c₃` are not green ((0,1), (1,2)), and its parents `Q₃(1+9m)`, `m ≡ 2 (mod 3)`,
fire only at m-dependent rows 4..28 (m ≤ 400) — no banked family closes it.
The table below is the repaired 31-entry form; `gst_residual_table_exact`
and `gst_residual_case_dispatch` certify exactness in both directions.
I02's CUT/TRANSPORT audit otherwise holds verbatim: the banked
`GSTOriginClosed` (ET2:5964) is exactly the cut/margin-complement of this
table (margins hold only at (1,k≥4), (3,4), (3,6), (3,7), (stable,4)).

## RECEIPTS
* I02's exhaustive scan (swarm/.work/i02_*.py, exact big-int): c₁ = 7,
  c₂ = 9709, c₃ = (4²⁷−1)/81, per-entry delay scans m ≤ 1200 with max
  delay 58 and every parent firing.
* A12's graph audits: the exhibited per-entry descent graphs with the honest
  state counts — at most 12·12·3^W states, window W ≤ 8, depth ≤ 40,
  green-absorbing; the counts are carried by the object, not pretended away.
* A27's depth-5 confirmation of the descent-termination shape.
* F14's own audit: swarm/forge/f14_table_audit.py (exact big-int): boundary
  census (31 compressed cells, I02's 30 ⊂ them), offsets, margins, and the
  missed-cell receipt; I31's cross-check swarm/i31_lift_engine.py §F.

Statements only (Operation 128 output contract); proofs = the minor
calculations and assemblies named in each docstring.
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTSeamLift

/-! ## §1 The sheet classes and the explicit residual table -/

/-- The four Law-6 sheet classes of the residual boundary. -/
inductive GSTSheetClass
  | one | two | three | stable
  deriving DecidableEq, Repr

/-- The Law-6 class condition (`stable`: every sheet `s ≥ 4`, `s ≠ 3`; the
window algebra mod 3^(k+window) is s-independent there by
`lteCoeff_step_mod` GSTNavigationUnitTail.lean:36 + `c_mod81_stable` /
`c_mod243_stable` ET2:3061/3086). -/
def GSTCaseMatches (sc : GSTSheetClass) (s : Nat) : Prop :=
  match sc with
  | one => s = 1
  | two => s = 2
  | three => s = 3
  | stable => 4 ≤ s ∧ s ≠ 3

/-- Class convention for the compressed `.one` row: the entry with table-k 4
denotes the whole class `k ≥ 4` (uniform off = 0 / margin by `c₁ = 7`,
`4·7 < 3^k` for every `k ≥ 4` — the same uniformity the banked
`gst_navigation_constant_s1_cut_b2_large` uses on the closed side). -/
def GSTEntryCovers (sc : GSTSheetClass) (tk k : Nat) : Prop :=
  match sc with
  | one => tk = k ∨ (tk = 4 ∧ 4 ≤ k)
  | _ => tk = k

/-- Representative sheet of each class (any `s ≥ 4` serves the stable class:
`c_s mod 3^k` is s-independent there for the only stable ks, `k ≤ 4`). -/
def gstClassRep (sc : GSTSheetClass) : Nat :=
  match sc with
  | one => 1 | two => 2 | three => 3 | stable => 5

/-- **THE EXPLICIT RESIDUAL TABLE** — 31 entries `(σ, k, r, off(σ,k))` with
the Law-6-pinned offsets `off = ⌊4·(c_σ mod 3^k)/3^k⌋` (the Ω∞ `delta`).
Verbatim I02 (six `.one` incl. the `k ≥ 4` margin class, seven `.two`, seven
`.stable`) plus THE REPAIRED CELL `(.three, 2, 2, 3)` — see the honest audit
above.  Margin entries are exactly the seven `off = 0` entries:
(1,4,1), (3,4,2), (3,6,1), (3,7,1), (3,7,2), (stable,4,1), (stable,4,2). -/
def gstResidualTable : List (GSTSheetClass × Nat × Nat × Nat) :=
  [(.one, 1, 1, 1), (.one, 2, 1, 3), (.one, 3, 1, 1), (.one, 4, 1, 0),
   (.one, 1, 2, 1), (.one, 3, 2, 1),
   (.two, 1, 1, 1), (.two, 3, 1, 2), (.two, 4, 1, 3),
   (.two, 1, 2, 1), (.two, 2, 2, 3), (.two, 3, 2, 2), (.two, 4, 2, 3),
   (.three, 1, 1, 1), (.three, 3, 1, 2), (.three, 5, 1, 1),
   (.three, 6, 1, 0), (.three, 7, 1, 0),
   (.three, 1, 2, 1), (.three, 2, 2, 3), (.three, 3, 2, 2),
   (.three, 4, 2, 0), (.three, 5, 2, 1), (.three, 7, 2, 0),
   (.stable, 1, 1, 1), (.stable, 3, 1, 2), (.stable, 4, 1, 0),
   (.stable, 1, 2, 1), (.stable, 2, 2, 3), (.stable, 3, 2, 2),
   (.stable, 4, 2, 0)]

theorem gstResidualTable_length : gstResidualTable.length = 31 := by sorry

/-- The offsets are the Law-6 pins: for every matching sheet `s` and every
covered `k`, the exhibited `off` IS `⌊4·(c_s mod 3^k)/3^k⌋` — the banked Ω∞
`delta` coordinate of `gstOmega` (ET2:6870).  (Minor calculation: the
recurrence pins `c 1 = 7`, `c 2 = 9709`, `c₃ = (4^27−1)/81`,
`c_s ≡ 178 (mod 243)` for `s ≥ 4`, plus `Nat.div` rewritings.) -/
theorem gstResidualTable_offset_law6 :
    ∀ e ∈ gstResidualTable, ∀ s k, GSTCaseMatches e.1 s →
      GSTEntryCovers e.1 e.2.1 k →
      e.2.2.2 = (4 * (c s % 3^k)) / 3^k := by sorry

/-- Offset profile: every `off` is a genuine carry value (`≤ 3`), `off = 0`
exactly at the margin entries (`4·(c_σ mod 3^k) < 3^k`, where the
prefix-slice iso GSTCanonicalTailStateIso.lean:22/31/58 transports ALL
rows), and there are exactly seven of them (I02's margin audit). -/
theorem gstResidualTable_margin_profile :
    (∀ e ∈ gstResidualTable, e.2.2.2 ≤ 3) ∧
    (∀ e ∈ gstResidualTable,
      e.2.2.2 = 0 ↔ 4 * (c (gstClassRep e.1) % 3^e.2.1) < 3^e.2.1) ∧
    (gstResidualTable.filter (fun e => e.2.2.2 = 0)).length = 7 := by sorry

/-- **THE MISSED-CELL RECEIPT** (why 31 entries, not I02's 30):
`(s, k, r) = (3, 2, 2)` is a genuine residual boundary cell that no banked
family closes: not `GSTOriginClosed`, on `GSTResidualBoundary`, the row-2
cut condition fails (`((c₃/9)%3 + 2)%3 ≠ 2` since `c₃ ≡ 16 (mod 27)`), and
its parents fire only at m-dependent rows (4..28 for m ≤ 400) — it must
carry its own descent graph (f14_table_audit.py §D). -/
theorem gst_residual_missed_cell_is_residual :
    ¬ GSTOriginClosed 3 2 2 ∧ GSTResidualBoundary 3 2 2 ∧
      ((c 3 / 3^2) % 3 + 2) % 3 ≠ 2 ∧
      (.three, 2, 2, 3) ∈ gstResidualTable := by sorry

/-- Converse audit: every table entry is a genuine boundary cell — no
smuggled non-residual entry (I02's CUT/TRANSPORT audit, now exact both
ways). -/
theorem gst_residual_table_exact :
    ∀ e ∈ gstResidualTable, ∃ s, GSTCaseMatches e.1 s ∧
      GSTResidualBoundary s e.2.1 e.2.2.1 ∧
      ¬ GSTOriginClosed s e.2.1 e.2.2.1 := by sorry

/-- **DISPATCH COMPLETENESS** (the case-split selector, repaired): every
residual triple lands in the table — with its offset pinned against the
actual sheet — under the `.one k ≥ 4` class convention.  The two side
clauses restate the boundary shape (`k = 2 ∧ r = 1` is banked-closed for
`s ≥ 2`; stable residuals have `k ≤ 4`).  Proof: `gst_origin_not_closed_boundary`
(ET2:5980) + a 31-branch case bash. -/
theorem gst_residual_case_dispatch (s k r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hr : r = 1 ∨ r = 2) (hnot : ¬ GSTOriginClosed s k r) :
    ∃ sc tk, (sc, tk, r, (4 * (c s % 3^k)) / 3^k) ∈ gstResidualTable ∧
      GSTCaseMatches sc s ∧ GSTEntryCovers sc tk k ∧
      (sc ≠ .one → (r = 1 → k ≠ 2)) ∧ (sc = .stable → (r = 2 → k ≤ 4)) := by
  sorry

/-! ## §2 The per-entry Ω-descent certificate (the A12-audited form) -/

/-- A stream vertex in banked coordinates: the pair `(carry, digit)`.  GREEN
is the Happy-Gate pair (digit two with carry 0 or 3) — exactly the negation
of `GSTBadPair` (ET2:4996) on the twelve reachable pairs
(`gstCarry < 4`, `gstDigit < 3`). -/
def GSTVertexGreen (v : Nat × Nat) : Prop := v.2 = 2 ∧ (v.1 = 0 ∨ v.1 = 3)

theorem gstVertexGreen_iff_not_badPair (v : Nat × Nat)
    (hC : v.1 < 4) (hd : v.2 < 3) :
    GSTVertexGreen v ↔ ¬ GSTBadPair v.1 v.2 := by sorry

/-- **THE PER-ENTRY Ω-DESCENT GRAPH** — the A12-audited certificate shape.
States: (parent vertex at row `k+j`, child vertex at row `j`, window class
mod `3^W`).  Edges: the banked Ω∞ step (`gst_omega_universal_equation`
ET2:6890) — strict descent `n → n/3` with conserved paradoxEnergy — all
green, monolith-resident, HFTAIL-free.  **HONEST STATE COUNTS** (A12's
audit, carried by the object): at most `12·12·3^W` states, window `W ≤ 8`,
depth ≤ 40; green parent vertices are absorbing.  No entry claims a bounded
fire row — the certificate is the termination object itself, so unbounded
delay is admissible (I02's scans: all parents fire, delays reach 58 at
m ≤ 1200; A27's depth-5 confirmation of the termination shape). -/
structure GSTOmegaDescentGraph where
  window : Nat
  states : Finset ((Nat × Nat) × (Nat × Nat) × Nat)
  edge : ((Nat × Nat) × (Nat × Nat) × Nat) →
    ((Nat × Nat) × (Nat × Nat) × Nat) → Prop
  depth : Nat
  hwindow : window ≤ 8
  hcard : states.card ≤ 12 * 12 * 3 ^ window
  hdepth : depth ≤ 40

/-- **CERTIFIED**: the bad-only subrelation (edges below parent-green
states) is well-founded — every orbit either absorbs at a parent-green
vertex or strictly descends; no all-bad orbit survives.  Equivalently (the
finite pumping/cycle check): the exhibited graph has no all-bad cycle. -/
def GSTGraphCertified (g : GSTOmegaDescentGraph) : Prop :=
  WellFounded (fun x y => g.edge y x ∧ ¬ GSTVertexGreen x.1) ∧
    ∀ x y, g.edge x y → GSTVertexGreen x.1 → x = y

/-- The stream state of an entry at depth `j`, in banked coordinates (the
Ω∞ parent projection ET2:6925): parent vertex = row `k+j` of the parent,
child vertex = row `j` of the child `Q_{s+k}(m)`, window class = the
additive low window of the blockword `X = c_s/3^k + 4^(3^s)·Q_{s+k}(m)`
(rows ≤ s are additive: `X ≡ c_s/3^k + m·c_{s+k} (mod 3^{s+1})`), taken
mod `3^W`. -/
def gstSeamWindowState (s k m j W : Nat) :
    ((Nat × Nat) × (Nat × Nat) × Nat) :=
  let T := gstNavigationConstant (s+k) m
  let X := c s / 3^k + 4^(3^s) * T
  ((gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) X j, gstDigit X j),
   (gstCarry T j, gstDigit T j),
   (c s / 3^k + m * c (s+k)) % 3^W)

/-- The window state's parent pair IS the parent's row-`(k+j)` vertex
(banked `gst_omega_parent_projection` ET2:6925 /
`gst_navigation_affine_product_state` ET2:5628). -/
theorem gstSeamWindowState_parent (s k m j W : Nat) (hs : 1 ≤ s) :
    (gstSeamWindowState s k m j W).1.1 =
        gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k+j) ∧
      (gstSeamWindowState s k m j W).1.2 =
        gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j) := by
  sorry

/-- The realized walk IS the banked Ω∞ orbit: parent and child pairs of the
window state are the `gstOmega s k m j` coordinates (ET2:6870). -/
theorem gstSeamWindowState_omega (s k m j W : Nat) (hs : 1 ≤ s) :
    (gstSeamWindowState s k m j W).1.1 = (gstOmega s k m j).parentCarry ∧
      (gstSeamWindowState s k m j W).1.2 = (gstOmega s k m j).parentDigit ∧
      (gstSeamWindowState s k m j W).2.1.1 = (gstOmega s k m j).childCarry ∧
      (gstSeamWindowState s k m j W).2.1.2 = (gstOmega s k m j).childDigit := by
  sorry

/-- **REALIZED**: for every matching sheet `s`, every child `m ≡ r (mod 3)`
and every covered `k`, the stream state at EVERY depth `j` is a state of
`g` and consecutive states are `g`-edges — the graph FOLLOWS the entry's
rows (the depth index `j` is unbounded; this is never a fixed-width
replay). -/
def GSTGraphRealizes (sc : GSTSheetClass) (tk r : Nat)
    (g : GSTOmegaDescentGraph) : Prop :=
  ∀ s m, GSTCaseMatches sc s → 1 ≤ m → m % 3 = r →
    ∀ k, GSTEntryCovers sc tk k →
      ∀ j, gstSeamWindowState s k m j g.window ∈ g.states ∧
        g.edge (gstSeamWindowState s k m j g.window)
               (gstSeamWindowState s k m (j+1) g.window)

/-- ROW TRANSPORT, ALL ROWS (I02's `gst_parent_blockword_stream`; the
banked unrestricted `gst_navigation_affine_product_state` ET2:5628 in seam
coordinates): the parent's rows `≥ k` ARE the blockword's rows, the carry
window reads through the pinned offset. -/
theorem gst_parent_blockword_stream (s k m j : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    let B := c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m
    gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j) = gstDigit B j ∧
      gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k+j) =
        ((4 * (c s % 3^k)) / 3^k + 4 * (B % 3^j)) / 3^j := by
  sorry

/-- ADDITIVE LOW WINDOW (I02's `gst_blockword_additive_window`): rows ≤ s of
the blockword are the pinned offset-word plus `m·c_{s+k}` —
`lte_identity` (ET2:371, `4^(3^s) ≡ 1 mod 3^{s+1}`) +
`cascade_universal` (ET2:461, child window) + mod closure. -/
theorem gst_blockword_additive_window (s k m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(s+1) =
      (c s / 3^k + m * c (s+k)) % 3^(s+1) := by
  sorry

/-- **PER-ENTRY SOUNDNESS** (the pumping/cycle check consumed): a certified,
realized graph discharges the entry — the parent is green.  Contrapositive
via the banked duality `gstNavigationWitness_iff_not_badTrace` (ET2:5127):
an all-bad parent would realize an infinite walk in the bad-only
subrelation of `g`, contradicting well-foundedness.  The child hypothesis
is the banked lift interface (ET2:6004) — the certificate, not the child,
does the work; the conclusion is exactly the lifted witness, no more. -/
theorem gst_residual_entry_lift (sc : GSTSheetClass) (tk r s k m : Nat)
    (hentry : (sc, tk, r, (4 * (c s % 3^k)) / 3^k) ∈ gstResidualTable)
    (hmatch : GSTCaseMatches sc s) (hcov : GSTEntryCovers sc tk k)
    (hm : 1 ≤ m) (hm3 : m % 3 = r)
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m))
    (hcert : ∃ g, GSTGraphCertified g ∧ GSTGraphRealizes sc tk r g) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m)) := by
  sorry

/-! ## §3 The assemblies -/

/-- **TABLE VERIFIED** (the predicate): every entry carries its certificate —
a finite, honestly-sized Ω-descent graph that is certified (well-founded
bad-only subrelation) and realized (it follows the entry's rows for every
matching `(s, k, m)`).  This is the finite computation the war reduces to. -/
def GSTTableVerified : Prop :=
  ∀ e ∈ gstResidualTable, ∃ g,
    GSTGraphCertified g ∧ GSTGraphRealizes e.1 e.2.1 e.2.2.1 g

/-- The audited certificate profile of a verified table (A12's honest
counts, restated): 31 graphs, each within the audited bounds. -/
theorem gst_table_certificate_bounds (htab : GSTTableVerified) :
    ∀ e ∈ gstResidualTable, ∃ g,
      GSTGraphCertified g ∧ GSTGraphRealizes e.1 e.2.1 e.2.2.1 g ∧
        g.window ≤ 8 ∧ g.states.card ≤ 12 * 12 * 3^g.window ∧ g.depth ≤ 40 := by
  sorry

/-- **MASTER — THE I02 ASSEMBLY**: the explicit verified table discharges the
whole residual lift.  Proof shape: dispatch (`gst_residual_case_dispatch`)
+ consume the entry certificate (`gst_residual_entry_lift`); the 31st cell
needs no special case — it is a table entry like the others. -/
theorem residual_lift_of_finite_table (htab : GSTTableVerified) :
    GSTResidualNavigationLift := by
  sorry

/-- **THE NAVIGATION WAR, CLOSED**: table-verified ⇒ every Navigation
Constant is green — through the banked `gst_navigation_witness_all_of_residual`
(ET2:6013), whose sole remaining interface is exactly
`GSTResidualNavigationLift`.  Proof:
`gst_navigation_witness_all_of_residual (residual_lift_of_finite_table htab)`
— the banked socket fits verbatim.  HFTAIL never enters. -/
theorem navigation_witness_all_of_finite_table (htab : GSTTableVerified) :
    ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) →
      GSTNavigationWitness (gstNavigationConstant s b) := by
  sorry

end GSTSeamLift
