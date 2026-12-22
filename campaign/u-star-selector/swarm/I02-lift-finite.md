# I02 — THE LIFT AS A FINITE OBJECT (residual case table + Ω-descent certificates)
Data receipts: exact big-int Python (swarm/.work/i02_*.py, all verbatim): c₁=7, c₂=9709, c₃=(4²⁷−1)/81,
c₆≡c₇ mod 3⁷=664 (Law-6 pin), ×64-transform 0 violations (S∈2..5, m≤60, rows≤3000),
parent≡blockword row-iso exact at margin (s=1,k≥4), per-entry delay scans (m≤1200: max 58).

## THE IDEA (one paragraph)
`gst_navigation_witness_all_of_residual` (ET2:6013) leaves exactly `GSTResidualNavigationLift` (:6004)
on `GSTResidualBoundary` (:5974). Kill the lift by a **case-split dispatch on a 30-entry finite table**:
classify every residual instance by (sheet-class σ ∈ {1,2,3,stable≥4}, k, r = m%3). For each entry the
parent P = Q_s(1+3^k·m) = (c_σ % 3^k) + 3^k·B with blockword B = c_σ/3^k + 4^(3^σ)·C, C = Q_{s+k}(m) —
and the ENTIRE vertex stream of P at rows ≥ k is the blockword stream read through the window predicate
P_{off}: digit-two ∧ quarter-window with carry offset off(σ,k) = ⌊4·(c_σ%3^k)/3^k⌋ ∈ {0,1,2,3,4}
(gst_navigation_affine_product_state ET2:5628 is the exact coordinate map; prefix-slice iso
GSTCanonicalTailStateIso.lean:22/31/58 upgrades it to ALL rows j when the margin 4·(c_σ%3^k)<3^k holds).
All constants are Law-6-pinned (c_s mod 3^t is s-independent for s ≥ t−1: lteCoeff_step_mod
GSTNavigationUnitTail.lean:36 + c_mod81/243_stable ET2:3061/3086), so the table is one finite object.

## THE CASE TABLE (computed, verbatim; off = ⌊4(c_σ%3^k)/3^k⌋; M = margin holds; Z = row k of c_σ is 0)
σ=1 (c₁=7; window rows ≤1, ×4³=64 multiplicative term is LIVE — the K_J deep-delay locus):
  (k,r)=(1,1) off1 (2,1) off3 (3,1) off1 (k≥4,1) off0 M — plus (1,2) off1, (3,2) off1.
σ=2 (c₂=9709): r=1: k∈{1,3,4} off {1,2,3}; r=2: k∈{1,2,3,4} off {1,3,2,3}. No margins.
σ=3 (c₃; window rows ≤3): r=1: k∈{1,3,5,6,7} off {1,2,1,0 M,0 M}; r=2: k∈{1,3,4,5,7} off {1,2,0 M,1,0 M}.
σ=stable s≥4, s≠3 (pinned c≡178 mod 243; row4=2,carry0): r=1: k∈{1,3,4} off {1,2,0 M};
  r=2: k∈{1,2,3,4} off {1,3,2,0 M}. Total = 6+7+10+7 = **30 entries**.
CUT/TRANSPORT audit (why these 30 and nothing else): every cut-green triple is exactly a banked origin
closure — cut2 hits (1,2,2)→s1_k2_b2, (1,k≥4,2)→s1_cut_b2_large, (3,6,2)→s3_k6_b2; cut1 hits
(2≤s,k=2,1)→cut_k2_b1, (3,4,1)→s3_k4_b1 — i.e. GSTOriginClosed is PRECISELY the cut/margin-complement
of this table; margins hold only at (1,k≥4),(3,4),(3,6),(3,7),(stable,4); banked transport-at-j=0
closes NO residual entry — at r=1 the child's rows 0,1 are never green (row 0 = 1; row 1 carry ≡ 1),
and at r=2 either the margin fails or row k of c_σ is the stable vertex 2 — so every entry's
certificate is an **Ω-descent graph** (below), the finite object itself.

## WHY IT KILLS (reduction to minor calculations + assembly)
Per entry the lift becomes: C green ⇒ B green under P_off; contrapositive via the banked duality
`gstNavigationWitness_iff_not_badTrace` (ET2:5127): P all-bad ⇒ B all-bad ⇒ C all-bad. Row transport:
rows k+j of P = rows j of B exactly (margin entries: prefix-slice, all j; else carry-offset form,
all j — ET2:5628). Rows j ≤ s of B are ADDITIVE: B ≡ c_σ/3^k + C mod 3^{s+1} (4^(3^s)≡1 mod 3^{s+1},
lte_identity ET2:371), and C ≡ m·c_{s+k} mod 3^{s+1} (cascade_universal ET2:461) with m ↦ m·c_{s+k}
a bijection ⇒ the low window is a finite additive perturbation table per entry. Rows j > s iterate the
STABILIZED transport operator B' = (B − low)/3^{s+1} + c_σ·C — s-independent by Law 6 — whose orbit
algebra is the banked green Ω∞ machinery: `gst_omega_universal_equation`, `gst_omega_descent_succ`
(ET2:7076, n→n/3 strict descent), `gst_omega_paradoxEnergy_succ` (ET2:7094, conserved energy) — all
green, monolith-resident, HFTAIL-free. So each entry's certificate = a FINITE descent graph on states
(parent bad-pair, child bad-pair, window class) with banked strict-descent + conservation edges; the
entry is discharged iff no all-bad orbit survives — a pumping/cycle check on the exhibited graph.
Master: 30 verified entries ⇒ GSTResidualNavigationLift ⇒ (banked :6013) ⇒ full Navigation theorem.

## NEW LEAN STATEMENTS (GSTResidualFiniteTable.lean — statements only)
```lean
inductive GSTSheetClass | one | two | three | stable deriving DecidableEq, Repr
/-- The 30-entry boundary object. `GSTCaseMatches sc s k r` = the Law-6 class condition
    (stable: s ≥ 4 ∧ s ≠ 3; digit/carry algebra mod 3^(k+window) is s-independent). -/
def GSTCaseMatches (sc : GSTSheetClass) (s k r : Nat) : Prop :=
  match sc with
  | one => s = 1
  | two => s = 2
  | three => s = 3
  | stable => 4 ≤ s ∧ s ≠ 3
/-- `.one` entry with k=4 denotes the CLASS k ≥ 4 (uniform off=0/margin by c₁=7 < 3^k/4;
    extend GSTCaseMatches with `k = 4 ∨ 4 ≤ k`-clause or read k as min-bound of the class). -/
def gstResidualTable : List (GSTSheetClass × Nat × Nat) :=
  [(.one,1,1),(.one,2,1),(.one,3,1),(.one,4,1),(.one,1,2),(.one,3,2),
   (two,1,1),(two,3,1),(two,4,1),(two,1,2),(two,2,2),(two,3,2),(two,4,2),
   (three,1,1),(three,3,1),(three,5,1),(three,6,1),(three,7,1),
   (three,1,2),(three,3,2),(three,4,2),(three,5,2),(three,7,2),
   (stable,1,1),(stable,3,1),(stable,4,1),(stable,1,2),(stable,2,2),(stable,3,2),(stable,4,2)]
/-- Dispatch completeness: every residual triple lands in the table (CASE SPLIT selector). -/
theorem gst_residual_case_dispatch (s k r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hr : r = 1 ∨ r = 2) (hnot : ¬ GSTOriginClosed s k r) :
    ∃ sc, (sc, k, r) ∈ gstResidualTable ∧ GSTCaseMatches sc s k r ∧
      (sc ≠ .one → (r = 1 → k ≠ 2)) ∧ (sc = .stable → (r = 2 → k ≤ 4))
/-- Row transport, ALL rows (upgrades ET2:5665 past j ≤ s via the prefix-slice seed-zero). -/
theorem gst_parent_blockword_stream (s k m j : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    let B := c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m
    gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j) = gstDigit B j ∧
    gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k+j) =
      ((4 * (c s % 3^k)) / 3^k + 4 * (B % 3^j)) / 3^j
/-- Additive low window (rows ≤ s): the blockword ≡ offset-word + child, both pinned. -/
theorem gst_blockword_additive_window (s k m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(s+1) =
    (c s / 3^k + m * c (s+k)) % 3^(s+1)
/-- The per-entry Ω-descent graph: states = (parent bad-pair, child bad-pair, window class mod 3^W);
    edges = banked Ω equations (descent_succ, paradoxEnergy_succ); green = absorbing. -/
structure GSTOmegaDescentGraph where
  states : Finset (GSTBadPair × GSTBadPair × Nat)
  edge : GSTBadPair × GSTBadPair × Nat → GSTBadPair × GSTBadPair × Nat → Prop
  depth : Nat
def GSTGraphCertified (sc : GSTSheetClass) (k r : Nat) (g : GSTOmegaDescentGraph) : Prop :=
  -- every orbit either absorbs at a green vertex or strictly descends (banked n/3) with
  -- conserved paradoxEnergy; formalized as well-foundedness of the bad-only subrelation
  WellFounded (fun x y => g.edge y x ∧ ¬ (x.1.1 = ⟨2,0⟩ ∨ x.1.1 = ⟨2,3⟩))
def GSTTableVerified : Prop :=
  ∀ sc k r, (sc, k, r) ∈ gstResidualTable → ∃ g, GSTGraphCertified sc k r g ∧
    GSTGraphRealizes sc k r g
/-- MASTER: the explicit enumerated table discharges the whole residual lift. -/
theorem residual_lift_of_finite_table (htab : GSTTableVerified) : GSTResidualNavigationLift
theorem navigation_witness_all_of_finite_table (htab : GSTTableVerified) :
    ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) →
      GSTNavigationWitness (gstNavigationConstant s b)
/-- Per-entry certificate (what each finite computation proves). -/
theorem gst_residual_entry_lift (sc : GSTSheetClass) (k r s m : Nat)
    (hentry : (sc, k, r) ∈ gstResidualTable) (hmatch : GSTCaseMatches sc s k r)
    (hm : 1 ≤ m) (hm3 : m % 3 = r)
    (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m))
    (hcert : ∃ g, GSTGraphCertified sc k r g ∧ GSTGraphRealizes sc k r g) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))
```

## BANKED LAWS USED (theorem → file)
gst_navigation_witness_all_of_residual ET2:6013 (master socket) · GSTResidualBoundary/OriginClosed
ET2:5974/5964 · gst_navigation_affine_product_state ET2:5628 (stream coordinates) ·
prefix_slice_quotient_exact/_digit_exact/_carry_seed_zero GSTCanonicalTailStateIso.lean:22/31/58
(all-row slice at margin) · gst_navigation_constant_general_recurrence ET2:5378 + affine_split :5583
· cascade_universal ET2:461 (child ≡ m·c window) · lte_identity ET2:371 (4^3^s ≡ 1 mod 3^{s+1}) ·
lteCoeff_step_mod GSTNavigationUnitTail.lean:36 + c_mod81/243_stable ET2:3061/3086 (Law-6 pins) ·
gstNavigationWitness_iff_not_badTrace ET2:5127 (bad-pair duality) ·
gst_navigation_badPair_descends_on_zero_block ET2:5686 (window descent atom) ·
gst_omega_descent_succ ET2:7076, gst_omega_paradoxEnergy_succ ET2:7094 (Ω descent/conservation, green,
HFTAIL-free) · green bases: one_witness_all :5880, b2_witness :5209, mul3 :5815, large-prefix :5899.

## REFUTATION SELF-AUDIT (7 graves)
1. Fixed-width windows: NO window bound appears — entries carry orbit graphs; the K_J deep family
   (delays 33/58/31 growing in my scans at s=1) is precisely why certificates are row-FOLLOWING.
2. Guard-only cut: no cut is taken from any guard; cut/margin audit shows all cut-greens are the
   already-banked origin closures — the table is their exact complement.
3. Signed/quotient representatives: none; all algebra is on the exact nat blockword.
4. Bounded lift tables: THE central dodge — no entry claims "fires within row k+D"; the certificate
   is termination of a descent with banked strict descent (n→n/3) + conserved energy, so unbounded
   delay is admissible (long orbits, finite verdicts).
5. Survivor families/classifiers alone: the table is not a classifier — every entry CONSUMES the
   child witness (hchild) and produces the parent witness at the transported row.
6. Conclusion renamed: GSTGraphRealizes/Certified are hypotheses of the master, but each is a finite
   graph check, not the lift restated; the master's conclusion is exactly the banked residual-lift
   shape, no more.
7. Dust/no-Cantorian wrappers: none; HFTAIL bypassed structurally — Ω descent/conservation theorems
   are green monolith residents, and the termination input is the finite graph, not omegaShadowTailF.

## WHAT REMAINS (exact minor calculations + assembly)
1. `gst_parent_blockword_stream`: assemble ET2:5628 + StateIso:22/31/58 (two `Nat.div` rewritings).
2. `gst_blockword_additive_window`: ET2:371 + :461 + mod-closure (5-line assembly).
3. `gst_residual_case_dispatch`: case bash on GSTResidualBoundary (:5974) — 30 `omega`-style branches.
4. Build the 30 graphs: constants verbatim from the table above (off-words O = c_σ/3^k mod 3^{s+1},
   window predicates P_off, depth ≤ 40: my scans cap delays at 58 with all fires ≤ 58 rows for
   m ≤ 1200; graphs have ≤ 12·12·3^W states, W ≤ 8).
5. The per-graph pumping checks (cycle analysis: no all-bad cycle reachable from any ≡ r window
   class) — finite graph computation, one per entry; the single mathematical risk: an entry whose
   graph admits an all-bad infinite orbit — that would localize the entire conjecture to ONE
   (σ,k,r) cell (empirically none in 58-row scans; the K_J family shows long orbits, all exiting).
6. Assembly: entry_lift × dispatch × :6013 ⇒ navigation_witness_all_of_finite_table.
