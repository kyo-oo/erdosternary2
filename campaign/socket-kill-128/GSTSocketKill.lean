/-
  GSTSocketKill.lean — Operation SK-128, Wave L (L01, the landing repair):
  the socket war's canonical STATEMENT layer: statements only, Mathlib-style.
  Every `sorry` below is a DECLARED core, labeled BANKED (proved at its K-receipt;
  here pending Lean assembly) or OPEN CORE (genuinely open). Zero `axiom`, zero
  `native_decide`, zero `admit`. HFTAIL stays BYPASSED: it appears nowhere in this
  module.
  Field discipline (grave 12): u* is 3-ADIC (residue tower), j is an ordinary integer;
  all arithmetic is ℕ/ℤ with explicit mod; the only ℝ is the surplus bookkeeping.
  L01 (D08's corrections, applied in place): C0 `depth` = clean-count — the receipts'
  convention, so the depth-71 champion returns 71; C1 the soul is imported as an opaque
  constant under three faces — `UstarSpecDigits` (digit tower), `UstarIrrational`
  (u* ∉ ℚ, the banked MahlerSharp receipt as a hypothesis), `UstarExp` (the defining
  all-level log-series congruence, which alone pins the tower and excludes the
  rational anchor-tower `u := 235352482 % 3^w`) — every theorem carries the faces its
  receipt needs (banked-import style); C2 the descent package composed (guarded step
  + primitive exclusion); C3 the final reduction downgraded to the proven faces; C4 the
  unit_two_lifts mislabel fixed; C5 the game def-assumption disclosed; C6 the K24
  reconciliation noted; C7 the carry encoding linked; C8 Door C voidness added; C10
  dead defs dropped.
-/

import Mathlib

namespace ErdosTernary2.SocketKill

/-! ## §1 THE OBJECTS (ustar faces, cantorClean, depth, champion m_w) -/

/-- The `i`-th ternary digit of `x`, LSB first. -/
def digit3 (i x : ℕ) : ℕ := (x / 3 ^ i) % 3

/-- Rationality of a 3-adic residue tower: `t = a/b` with `3 ∤ b` (the ℚ ∩ ℤ₃ face). -/
def TowerRational (t : ℕ → ℕ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 0 < b ∧ ¬ (3 ∣ b) ∧ ∀ w, (b : ℤ) * t w ≡ a [ZMOD (3 : ℤ) ^ w]

/-- DIGIT FACE of the 3-adic soul `u* = log(4)/3` (DOSSIER §1, banked ladder; anchors
re-verified by every K-seat and by D08 §A): `u w = u* mod 3^w`, `inv w = u*⁻¹ mod 3^w`.
L01/C1: this face ALONE under-determines `u*` — the rational anchor-tower
`u := fun w => 235352482 % 3^w` (with modular inverses) satisfies every field — so it
is now only ONE of the three import faces; see `UstarIrrational` and `UstarExp`. -/
structure UstarSpecDigits (u inv : ℕ → ℕ) : Prop where
  residue : ∀ w, u w < 3 ^ w
  coherent : ∀ w, u (w + 1) % 3 ^ w = u w
  mod3 : u 1 = 1                -- u* ≡ 1 [MOD 3]   (the census engine, K19)
  mod9 : u 2 = 7                -- u* ≡ 7 [MOD 9]   (M14 non-factorization engine)
  mod2187 : u 3 = 664           -- u* ≡ 664 [MOD 2187]
  mod3pow20 : u 20 = 235352482  -- DOSSIER §1 handy constant
  inv_residue : ∀ w, inv w < 3 ^ w
  inv_spec : ∀ w, u w * inv w % 3 ^ w = 1

/-- IRRATIONALITY FACE (L01/C1, banked-import style): the MahlerSharp receipt
(DOSSIER §3, the 1-form case of Theorem B) enters as a HYPOTHESIS — `u* ∉ ℚ ∩ ℤ₃`.
The bridge deriving this face from the defining `UstarExp` face is `ustar_not_mem_Q`
below; theorems whose receipts run on `u* ∉ ℚ` import THIS face instead of
re-deriving it. -/
structure UstarIrrational (u : ℕ → ℕ) : Prop where
  not_tower_rational : ¬ TowerRational u

/-- DEFINING FACE (L01/C1): `exp(3·u*) = 4`, stated on the log side (elementary — no
3-adic exp API): `u* = log(4)/3` is the value of the convergent series
`Σ_{k≥0} (−1)^k·3^k/(k+1)` (anchor-checked: ≡ 1 [MOD 3], ≡ 7 [MOD 9], ≡ 664 [MOD 2187]),
and at EVERY level `w` the height-`(2w+2)` truncation agrees with `u w` up to
valuation `≥ w` — the tail from `k = 2w+2` has `v₃ > w`, so the difference is `3^w`
times a rational with 3-free denominator. This all-level congruence PINS the tower;
the rational anchor-tower (all four digit anchors ✓) agrees with the series only
through level 20 and fails from level 21 on. -/
structure UstarExp (u : ℕ → ℕ) : Prop where
  log_spec : ∀ w : ℕ, ∃ (z : ℤ) (d : ℕ), ¬ 3 ∣ d ∧
    ((∑ k ∈ Finset.range (2 * w + 2), (-(1 : ℚ)) ^ k * (3 : ℚ) ^ k / (k + 1 : ℚ))
        - (u w : ℚ)) = (3 : ℚ) ^ w * (z : ℚ) / (d : ℚ)

/-- `j` is clean at level `w`: the low `w` ternary digits of `j·u*` lie in {0,1}. -/
def cleanAt (u : ℕ → ℕ) (j w : ℕ) : Prop := ∀ i < w, digit3 i (j * u w) ≤ 1

/-- `j·u*` is Cantor-clean: clean at every level (the eternal face, `j·u* ∈ E`). -/
def cantorClean (u : ℕ → ℕ) (j : ℕ) : Prop := ∀ w, cleanAt u j w

open Classical in
/-- `depth u j = D(j)`: the NUMBER OF CLEAN low ternary digits of `j·u*` — the
receipts' clean-count convention (L01/C0: the depth-71 champion `490246152316`
returns 71; the first dirty digit sits at position `D(j)`, so the first-failure
LEVEL is `D(j) + 1`, hence `Nat.find h − 1` counts the clean digits); `⊤` = eternally
clean. -/
noncomputable def depth (u : ℕ → ℕ) (j : ℕ) : ℕ∞ :=
  if h : ∃ w, ¬ cleanAt u j w then ((Nat.find h - 1 : ℕ) : ℕ∞) else ⊤

/-- The level-`w` clean class set `M_w ⊂ Z/3^w` (K19/K24; `|M_w| = 2^w`). -/
def Mset (u : ℕ → ℕ) (w : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ w)).filter (fun c => cleanAt u c w)

/-- THE SOCKET (C11b): no positive integer multiple of `u*` is Cantor-clean — the
emptiness of the integer socket set `M_∞ ∩ ℤ = {j ≥ 1 : j clean}` (the full `M_inf`
carries the IFS `M = 3M ⊔ (u*⁻¹ + 3M)`; this module tracks its integer lattice face);
equivalent to the eternal-shadow statement of the BRIEF. -/
def C11b (u : ℕ → ℕ) : Prop := ∀ j : ℕ, 0 < j → ¬ cantorClean u j

/-- The champion / record sequence `m_w = min{j ≥ 1 : D(j) ≥ w}` (K21; K24's `M_w`). -/
def champion (u : ℕ → ℕ) (w : ℕ) : ℕ := sInf {j : ℕ | 0 < j ∧ (w : ℕ∞) ≤ depth u j}

/-- The exact-depth champion `chD[w] = min{j ≥ 1 : D(j) = w}` (K17/K24's `B_w`). -/
def champExact (u : ℕ → ℕ) (w : ℕ) : ℕ :=
  sInf {j : ℕ | 0 < j ∧ depth u j = (w : ℕ∞)}

/-- The fresh primitive entry `X_w = min{j ≥ 1 : j ≡ 1 [MOD 3] ∧ D(j) = w}` (K17). -/
def freshEntry (u : ℕ → ℕ) (w : ℕ) : ℕ :=
  sInf {j : ℕ | 0 < j ∧ j % 3 = 1 ∧ depth u j = (w : ℕ∞)}

/-- The extinction ladder `D_max(X) = max{D(j) : 1 ≤ j ≤ X}` (K24). -/
def Dmax (u : ℕ → ℕ) (X : ℕ) : ℕ∞ := (Finset.Icc 1 X).sup (fun j => depth u j)

/-- THE ERDŐS TERNARY STAMP (D2, the campaign's target): every power `2^n` with
`n ≥ 9` has a ternary digit 2. Banked equivalent to the socket (K22 DOOR A, I29-T9). -/
def erdosTernaryStamp : Prop := ∀ n : ℕ, 9 ≤ n → ∃ i : ℕ, digit3 i (2 ^ n) = 2

/-- THE GAP LAW: `m_w → ∞` (K21 final form — the weakest unbounded minorant that kills). -/
def GapLaw (u : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∃ W : ℕ, ∀ w : ℕ, W ≤ w → B < champion u w

/-! ## §2 THE BANKED-NEW THEOREMS OF THE K-WAVE -/

/-- The separation `sep(Δ) = v_p(Δ) − log_p|Δ|` (M01 convention; negative = deficit). -/
noncomputable def sepP (p : ℕ) (Δ : ℤ) : ℝ :=
  (padicValInt p Δ : ℝ) - Real.log (Δ.natAbs : ℝ) / Real.log (p : ℝ)

/-- The IFS point with binary address `a` at width `w`: `x_a = t·Σ_{i<w} bitᵢ(a)·p^{s·i}`. -/
def ifsPoint (p s : ℕ) (t : ℤ) (w a : ℕ) : ℤ :=
  t * ∑ i ∈ Finset.range w, ((a / 2 ^ i) % 2 : ℤ) * (p : ℤ) ^ (s * i)

/-- The Vandermonde determinant of `n` integer points. -/
noncomputable def vand {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => x i ^ (j : ℕ))

/-- BANKED (MahlerSharp, GSTMahlerSixExclusions port; DOSSIER §3): `u* ∉ ℚ` — integer
linear forms in `log(−2)` with growth control (`log 4 = 2·log(−2)` in ℤ₃, so
`u* = (2/3)·log(−2)`); THE 1-FORM CASE of Theorem B. L01/C1 restatement: this is the
BRIDGE from the defining face `UstarExp` to the import face `UstarIrrational`
(downstream theorems take the latter as a hypothesis — banked-import style). -/
theorem ustar_not_mem_Q (u : ℕ → ℕ) (hexp : UstarExp u) : ¬ TowerRational u := by
  sorry -- BANKED: MahlerSharp (declared core of this module; self-containment: the
        -- series face ⟹ irrationality, via the 1-form bound on log(−2))

/-- BANKED (K12 #9): no nonzero integer multiple of `u*` is a finite-support Cantor
point (the 1-dimensional exclusion the K-wave grids generalize to the 2^w
multi-level grid). L01/C1: the receipt runs on `u* ∉ ℚ` — carried as the
`UstarIrrational` import (an eventually-0 stream is eventually periodic, and
`rational_of_eventually_periodic` closes the rationality division). -/
theorem eternal_finite_support_zero (u : ℕ → ℕ) (hirr : UstarIrrational u) :
    ¬ ∃ (j x : ℕ), 0 < j ∧ (∀ w, j * u w % 3 ^ w = x % 3 ^ w) ∧ ∀ i, digit3 i x ≤ 1 := by
  sorry -- BANKED: K12 #9 (MahlerSharp face via ustar_aperiodic; the port is the
        -- rationality division: eventually-0 ⟹ eventually-periodic ⟹ TowerRational)

/-- BANKED (K12, PROVED, field-universal — the Z₂ lab's purchase): THE IFS VANDERMONDE LAW.
For any prime `p`, scale `s ≥ 1`, unit `t`, and injective binary addresses `f i < 2^w`
(points `x_a = t·Σ bitᵢ(a)·p^{s·i}`), the grid valuation is
`v_p(Δ) = C(n,2)·v_p(t) + s·Σ_{i<k} v₂(f i ⊕ f k)` — INDEPENDENT of the refinement level
`w` and of the soul beyond `v_p(t)` (k-invariance). Pairwise core (K12):
`v_p(x_a − x_b) = v_p(t) + s·v₂(a ⊕ b)` for the separated digit set {0,1}. -/
theorem ifs_vandermonde_grid_law (p s : ℕ) (hp : 2 ≤ p) (t : ℤ) (ht : t ≠ 0) (w n : ℕ)
    (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ w) (hinj : Function.Injective f) :
    padicValInt p (vand (fun i => ifsPoint p s t w (f i))) =
      (n * (n - 1) / 2) * padicValInt p t +
        s * ∑ i ∈ Finset.univ, ∑ k ∈ Finset.univ,
          if i < k then padicValNat 2 (f i ^^^ f k) else 0 := by
  sorry -- BANKED: K12 (THE LAW; proof = pairwise lemma + refinement induction)

/-- BANKED (K12, verified in Z₃: v₃ = 2/16/88/416 at m = 2..5): the full level-`m` war grid
(all `2^m` binary addresses, `t = u*⁻¹`) has `v₃(Δ) = 2^{m−1}(2^m − 1 − m)`: the census
`2^w` is the tax; the war soul enters only through the unit shift. -/
theorem war_full_grid_valuation (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (m : ℕ) (hm : 2 ≤ m) :
    padicValInt 3 (vand (fun i : Fin (2 ^ m) => ifsPoint 3 1 ((inv m : ℤ)) m (i : ℕ))) =
      2 ^ (m - 1) * (2 ^ m - 1 - m) := by
  sorry -- BANKED: K12 (full-grid specialization of ifs_vandermonde_grid_law)

/-- BANKED (K12, PROVED no-go): the unit tax — pure Vandermonde NEVER separates, in ANY
field at ANY `n ≥ 3` (`sep < 0` strictly; equality would need every difference a pure
p-power, impossible for IFS grids). Theorem B MUST import a non-Vandermonde carrier. -/
theorem unit_tax_nongo (p s : ℕ) (hp : 2 ≤ p) (t : ℤ) (ht : t ≠ 0) (w n : ℕ)
    (f : Fin n → ℕ) (hf : ∀ i, f i < 2 ^ w) (hinj : Function.Injective f) (h3 : 3 ≤ n) :
    sepP p (vand (fun i => ifsPoint p s t w (f i))) < 0 := by
  sorry -- BANKED: K12 (unit-product bound; the census 2^w is the tax)

/-- BANKED (K09/K03, THEOREM ∀W ≥ 2, Bareiss-verified W = 2..12): the eternal rider VALUE
grid `ε_v = (3^v−1)/2`, `v = 1..W` (the all-1 stream −1/2, provably eternal:
`c = 1 + 3c ⇒ all digits 1`) has `v₃(Δ_W) = (W³−W)/6` EXACTLY — the forced cubic
divisibility; the size side rebates only log₃2 per pair (`sep(W) ≈ −W³/6 + 0.315·W² → −∞`),
so Hadamard NEVER closes on the best rigid carrier; the `~ +W³/6` Padé surplus (M12)
stays mandatory. -/
theorem rider_grid_cubic (W : ℕ) (hW : 2 ≤ W) :
    padicValInt 3 (vand (fun v : Fin W => ((3 ^ ((v : ℕ) + 1) - 1) / 2 : ℤ))) =
      (W ^ 3 - W) / 6 := by
  sorry -- BANKED: K09 (v₃(ε_j − ε_i) = min(i,j) exactly; sum = Σ i(W−i) = (W³−W)/6)

/-- BANKED (K09, refutation of the mandated literal grid): the M-side eternal stream
(points `r_v = x* mod 3^v`, `x* = −u*⁻¹/2` the all-1-address fixed point; `r_4 = r_5 = 43`)
COLLAPSES: `Δ_W = 0` for all `W ≥ 5` (two equal rows `r_4 = r_5`, pinned by the
level-6 anchors via coherence) — u*-conjugation imports digit zeros (M12's Collapse
Law is structural on the M-side); rigidity lives on the VALUE side. -/
theorem literal_grid_collapse (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (W : ℕ) (hW : 5 ≤ W) :
    vand (fun v : Fin W =>
      ((inv ((v : ℕ) + 1) * ((3 ^ ((v : ℕ) + 1) - 1) / 2)) % 3 ^ ((v : ℕ) + 1) : ℤ)) = 0 := by
  sorry -- BANKED: K09 (d_4(x*) = 0 ⟹ r_4 = r_5 = 43 ⟹ Δ = 0, Bareiss)

/-- BANKED (K13 §2, the arithmetic core, ~80-line port): an eventually-periodic digit
stream of `j·u*` telescopes — `x = x_lo + 3^w·y` with `y` purely `p`-periodic, so
`(3^p−1)·y = −D` and `3 ∤ (3^p−1)` forces `y ∈ ℚ`; hence `u* = (j·u*)/j ∈ ℚ`. -/
theorem rational_of_eventually_periodic (u : ℕ → ℕ) (j : ℕ) (hj : 0 < j)
    (hep : ∃ w p : ℕ, 0 < p ∧ ∀ i, w ≤ i →
      digit3 (i + p) (j * u (i + p + 1)) = digit3 i (j * u (i + 1))) :
    TowerRational u := by
  sorry -- BANKED: K13 §2 lines (2)–(4)

/-- BANKED (K13 §2 — the 5-line aperiodicity proof, WRITTEN): for every `j ≥ 1` the digit
stream of `j·u*` is NOT eventually periodic. Corollary A: the only eventually-periodic
clean multiple of `u*` is 0 (L_clean ∩ EP = {0^ω}). L01/C1: the import is the
`UstarIrrational` face (the MahlerSharp receipt; the bridge from `UstarExp` is
`ustar_not_mem_Q`). -/
theorem ustar_aperiodic (u : ℕ → ℕ) (hirr : UstarIrrational u) (j : ℕ) (hj : 0 < j)
    (hep : ∃ w p : ℕ, 0 < p ∧ ∀ i, w ≤ i →
      digit3 (i + p) (j * u (i + p + 1)) = digit3 i (j * u (i + 1))) : False :=
  hirr.not_tower_rational (rational_of_eventually_periodic u j hj hep)

/-- BANKED (K16 T3(a) + M14 T2 + M08; needs `u* ∉ ℚ` — hypothesis RESTORED, L01/C1,
and encoding linked, C7): the ×u*⁻¹ serial transducer's width-`w` carry set has EXACTLY
`3^w` elements — all carries distinct. Encoding link (C7): the map
`x ↦ (inv (2w)·x mod 3^{2w}) / 3^w` is the K16 transducer's width-`w` carry slice
(carry `c` ↔ the head of `−c·u*`'s output stream); injectivity ⟺ `u* ∉ ℚ` (K16, BOTH
directions — false for rational towers, hence the `UstarIrrational` import).
Consequently every DFA monitoring the zero-future needs ≥ 3^w states for EVERY `w`:
NO finite decider exists (THE AUTOMATON TRAP, grave 11, closed as a theorem; K16 T1's
distinguishing suffix is the first `v₃(c−c')+1` digits of `−c·u*`). -/
theorem carry_width_exact (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hirr : UstarIrrational u) (w : ℕ) :
    ((Finset.range (3 ^ w)).image
      (fun x => (inv (2 * w) * x % 3 ^ (2 * w)) / 3 ^ w)).card = 3 ^ w := by
  sorry -- BANKED: K16/M14/M08 (carry injectivity ⟺ u* ∉ ℚ, both directions)

/-- K15 §T4 + K16 §(3): THE DIGIT-CARRY SAFETY GAME, COLLAPSED VALUE — a
DEF-ASSUMPTION (L01/C5, disclosed): positions `(c, b) ∈ ℤ₃ × Bool` (carry, "nonzero
output emitted"); DIGIT (input player) plays ternary digits `d ∈ {0,1}`; CARRY
(output player) is FORCED — `o = (c + d·u*⁻¹) mod 3` (the arithmetic is the adversary,
`u* ∉ ℚ`); DIGIT wins iff outputs are eventually all 0 AND `b`. K16's 3-line collapse +
4-line direct limit (banked at the K16 seat) identify the start value with this
∃-form; the positions/moves/win formalization is deferred to the K16 seat — here the
collapse is ASSUMED BY DEF. -/
def digitWinsStart (u : ℕ → ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ cantorClean u j

/-- BANKED (K16 §(3), value collapse; term WRITTEN at the collapsed definition — a
definitional tautology BY DESIGN, C5 disclosed): THE SOCKET = CARRY WINS: DIGIT loses
from (0,0) ⟺ C11b, at the `digitWinsStart` def-assumption. -/
theorem socket_safety_game (u : ℕ → ℕ) :
    ¬ digitWinsStart u ↔ C11b u :=
  ⟨fun h j hj hc => h ⟨j, hj, hc⟩, fun h ⟨j, hj, hc⟩ => h j hj hc⟩

/-- BANKED (K17/M04, re-derived from digit mechanics; K19 chain receipt to 3.3M):
the div3-chain law — `digit₃ 0 (3j·u*) = 0` (as `u* ≡ 1 [MOD 3]`) and digits shift:
`D(3j) = D(j) + 1` (clean-count convention, L01/C0: one more clean digit). Explains
every champion plateau (towers are immortal). -/
theorem div3_chain_law (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (j : ℕ) :
    depth u (3 * j) = depth u j + 1 := by
  sorry -- BANKED: K17 (digit shift; u* ≡ 1 [MOD 3])

/-- BANKED (K17, verified w = 1..48; K24 to 71): THE CHAMPION MARKOV RECURSION
`chD[w] = min(3·chD[w−1], X_w)`. The tower child `3·j_{w−1}` always survives; `3j+2`
never (digit 0 fires); only fresh primitives (`j ≡ 1 [MOD 3]`) displace the champion.
L01/C1: the receipt is for the `UstarExp`-pinned tower (C1-inherit closed). -/
theorem champion_recursion (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) (w : ℕ) (hw : 2 ≤ w) :
    champExact u w = min (3 * champExact u (w - 1)) (freshEntry u w) := by
  sorry -- BANKED: K17 (mod-3 split + 2-of-3 lifts; exact at every measured level)

/-- BANKED (K19 §1; C4 mislabel fixed — proof NOT written here, core port pending):
of the three lifts of a clean class EXACTLY ONE is poisoned: since `u* ≡ 1 [MOD 3]`,
`3^w·u (w+1) ≡ 3^w [MOD 3^{w+1}]`, so
`digit₃ w ((c + t·3^w)·u (w+1)) = (digit₃ w (c·u (w+1)) + t) % 3`. -/
theorem unit_two_lifts (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (w c : ℕ)
    (hc : cleanAt u c w) :
    ((Finset.range 3).filter (fun t => cleanAt u (c + t * 3 ^ w) (w + 1))).card = 2 := by
  sorry -- BANKED: K19 §1 (the one-line arithmetic from hu.mod3; Lean port pending)

/-- BANKED (K19, image-counting core): `|M_{w+1}| = 2·|M_w|` — every class has exactly two
clean lifts and `M_{w+1}` is the lift image of `M_w` (level locality: clean at `w+1`
depends only on the class mod `3^w`). -/
theorem census_succ (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (w : ℕ)
    (ih : (Mset u w).card = 2 ^ w) : (Mset u (w + 1)).card = 2 ^ (w + 1) := by
  sorry -- BANKED: K19 §1 (unit_two_lifts + fiberwise image count)

/-- BANKED (K19 §1, THE EXACT CENSUS; proof WRITTEN as the induction): `|M_W| = 2^W`
for every `W` — the level-`W` clean class set has exactly `2^W` elements (tree-verified
`W ≤ 22`; `N(W;3^W) = 2^W` exact, `W ≤ 14`). -/
theorem census_classes (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (w : ℕ) :
    (Mset u w).card = 2 ^ w := by
  -- the one-line census proof, written: two clean lifts per class, by induction.
  induction w with
  | zero => simp [Mset, cleanAt]
  | succ w ih => exact census_succ u inv hu w ih

/-- BANKED (K21 Lemma A, 3 lines): an eternal `j₀` sits in the argmin set at every level:
`m_w ≤ j₀` for all `w`. -/
theorem champion_le_of_eternal (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (j : ℕ)
    (hj : 0 < j) (h : cantorClean u j) (w : ℕ) : champion u w ≤ j := by
  sorry -- BANKED: K21 Lemma A (j is a candidate at every level)

/-- BANKED (K21 Lemma B, 3 lines): no eternal `j` ⟹ every box `[1,B]` escapes: there is a
finite `W(B)` with `m_w > B` for all `w ≥ W(B)` (the escape bound). -/
theorem gap_of_socket (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (hsock : C11b u) : GapLaw u := by
  sorry -- BANKED: K21 Lemma B (W(B) := max_{1≤j≤B} D(j) is a finite max)

/-- (Proof WRITTEN, 2 lines): if the socket fails, an eternal integer exists. -/
theorem exists_eternal_of_not_socket (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (h : ¬ C11b u) : ∃ j₀ : ℕ, 0 < j₀ ∧ cantorClean u j₀ := by
  by_contra hcon
  exact h (fun j hj hc => hcon ⟨j, hj, hc⟩)

/-- BANKED (K21 §2 — THE EQUIVALENCE PACKAGE, the 6-line proof WRITTEN):
`C11b ⟺ m_w → ∞` (the gap law). Pure order arithmetic. -/
theorem champion_gap_equivalence (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) :
    C11b u ↔ GapLaw u := by
  -- K21 §2, the six lines:
  constructor
  · -- (1)–(3) every j ≤ B is mortal; W(B) is a finite max; w > W(B) excludes all j ≤ B.
    intro hsock B
    exact gap_of_socket u inv hu hsock B
  · -- (4)–(6) contrapositive: an eternal j₀ bounds m_w ≤ j₀ ∀w (Lemma A); a sequence
    --       bounded by j₀ cannot tend to ∞ (Lemma C: eternal ⟺ bounded). ∎
    intro hgap
    by_contra hsock
    obtain ⟨j₀, hj₀, heternal⟩ := exists_eternal_of_not_socket u inv hu hsock
    obtain ⟨W, hW⟩ := hgap j₀
    exact absurd (hW W (le_refl W))
      (Nat.not_lt.2 (champion_le_of_eternal u inv hu j₀ hj₀ heternal W))

/-- OPEN CORE (K23, measured ≤ 10^6; fails at exactly 4 j's — the primitives): THE
POPULATION DESCENT STEP — away from the primitives (`j ≢ 1 [MOD 3]`) every deep survivor
has a strictly smaller witness `j' ≤ ⌊2j/3⌋` with `D(j') ≥ D(j) − 1`. L01/C2: the
guards below are EXACTLY the hypothesis form consumed by `descent_induction_kill`. -/
theorem descent_step_pointwise (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv) (j : ℕ)
    (hprim : j % 3 ≠ 1) (hj : (8 : ℕ∞) ≤ depth u j) :
    ∃ j' : ℕ, 0 < j' ∧ j' ≤ 2 * j / 3 ∧ depth u j ≤ depth u j' + 1 := by
  sorry -- OPEN CORE: K23 (the descent hypothesis H; census-fold control is the import)

/-- BANKED (K23, the well-ordering induction, ~40 lines; COMPOSITION FIXED, L01/C2):
the descent package — the guarded step (row 21's exact form, now the hypothesis
`hstep`: no vacuity, the open core PLUGS IN) plus the primitive/eternal exclusion
`hprim` (no `j ≡ 1 [MOD 3]` is eternal; receipt: K23's measured primitive deaths)
kills every eternal: an eternal `j` reduces to its 3-free core `m` by
`div3_chain_law` tower-stripping (`D(3^k·m) = D(m) + k`); `m ≡ 2 [MOD 3]` spawns an
infinite descending chain `j > j₁ > j₂ > … ≥ 1` contra well-ordering; `m ≡ 1 [MOD 3]`
contradicts `hprim`. The quantitative refinement `D(j) ≤ D(1) + 2·log₂ j` holds on the
descent-covered class (`j ≢ 1 [MOD 3]`); fresh primitives — the champions — carry
unbounded depth, so no uniform primitive cap exists and the kill is the honest
conclusion. -/
theorem descent_induction_kill (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hstep : ∀ j : ℕ, 0 < j → j % 3 ≠ 1 → (8 : ℕ∞) ≤ depth u j →
      ∃ j' : ℕ, 0 < j' ∧ j' ≤ 2 * j / 3 ∧ depth u j ≤ depth u j' + 1)
    (hprim : ∀ j : ℕ, 0 < j → j % 3 = 1 → ∃ d : ℕ, depth u j = (d : ℕ∞))
    (j : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, depth u j = (d : ℕ∞) := by
  sorry -- BANKED: K23 (strong induction on j + well-ordering of ℕ; guards = row 21)

/-- BANKED (K24, decidable-computation statement; extinction sieve at U = 10^12, frontier
peak 3.4·10^7 ≪ 2^26, ALL survivors at w = 55/60/65/71 direct-verified): the extinction
ladder, CLEAN-COUNT convention (L01/C0+C6: `depth` counts clean digits, so these are
the receipts' values): `D_max(10^9) = 50`, `D_max(10^10) = 58`, `D_max(10^11) = 61`,
`D_max(10^12) = 71`. Reconciliation (C6): the BRIEF's 49/59/62 were the stale
pre-K24 measurements; K24's re-measured clean-counts are 50/58/61/71 (and M06's
`D_max(10^6) = 30` measures 31 by clean-count). -/
theorem k24_extinction_ladder (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) :
    Dmax u (10 ^ 9) = 50 ∧ Dmax u (10 ^ 10) = 58 ∧
      Dmax u (10 ^ 11) = 61 ∧ Dmax u (10 ^ 12) = 71 := by
  sorry -- BANKED: K24 (decidable finite check; each digit-limb step receipted)

/-- BANKED (K24): the depth-71 fresh champion `B_71 = 490,246,152,316` (3-free, c = 0.154)
attains CLEAN-COUNT depth 71 exactly (L01/C0: `depth u 490246152316 = 71` — the first
dirty digit sits at position 71), nothing smaller does, and no `j ≤ 10^12` has depth
in the gap {65,…,70} — the deep dips are M12's Collapse Law measured at depth: literal
champion grids get MORE degenerate, so Theorem B's grid must be tree-forced. -/
theorem k24_deep_champion (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) :
    depth u 490246152316 = (71 : ℕ∞) ∧ (∀ j < 490246152316, depth u j < (71 : ℕ∞)) ∧
      ∀ j ≤ 10 ^ 12, ∀ w, 65 ≤ w → w ≤ 70 → depth u j ≠ (w : ℕ∞) := by
  sorry -- BANKED: K24 (decidable finite check)

/-- BANKED (K24; grave-10 dual lane — evidence, never proof): `M_∞ ∩ ℤ ∩ [0,10^12] = {0}`:
every `j ∈ [1,10^12]` carries a machine certificate of death. -/
theorem k24_socket_cap (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) :
    ∀ j : ℕ, 0 < j → j ≤ 10 ^ 12 → ¬ cantorClean u j := by
  sorry -- BANKED: K24 (frontier emptiness above level 71)

/-- BANKED (K22 §4): THE FOUR-DOORS COLLAPSE — DOOR A (some `2^n`, n ≥ 9, ternary-clean:
the original conjecture face) ⟺ DOOR B (`m_w` bounded: the gap law) ⟺ the socket; DOOR D
(ancestor near-integer chains) FUNNELS into B quantitatively (an eternal `n` congruent to
`0 < m < CAP` mod `3^v` forces `v ≤ D_max(CAP)`); DOOR C (the eternal family `{3^k·n}`)
is VOID — L01/C8, now STATED: exact stream-shift redundancy `D(3^k·n) = D(n) + k`
(`div3_chain_law`), so eternity of `3^k·n` is eternity of `n`. The four doors are ONE
door. -/
theorem four_doors_collapse (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) :
    (¬ erdosTernaryStamp ↔ ¬ C11b u) ∧ (¬ GapLaw u ↔ ¬ C11b u) ∧
      (∀ n : ℕ, cantorClean u n → 0 < n → ∀ v m CAP : ℕ, 0 < m → m < CAP →
        (n : ℤ) ≡ (m : ℤ) [ZMOD (3 : ℤ) ^ v] → (v : ℕ∞) ≤ Dmax u CAP) ∧
      (∀ n k : ℕ, cantorClean u (3 ^ k * n) ↔ cantorClean u n) := by
  sorry -- BANKED: K22 (A ⟺ B ⟺ socket via I29-T9; the funnel is Λ(CAP) = D_max(CAP);
        -- Door C voidness: div3_chain_law tower-stripping)

/-! ## §3 THE DETERMINANT CONJECTURE (K27 canonical statement, the 0.4206 budget) -/

/-- BANKED (K06 Piece 3, IRON LAW, proved): the global optimum of the pure integer
4-resultant over ALL clusters is the pair {1,2} — `sep = −log₃4` exactly (`Δ = 12 = 3·4`);
every other cluster is worse (depth pays +1 valuation but costs ≥ 1.26·3^d in size). No
`(n, d, j_max)` regime reaches surplus ≥ 0 by the pure resultant: the exhaustive optimum
`c_n → (log₃4/3)·n³ = 0.4206·n³` (c_8 = 174.718) is the BUDGET Theorem B must match. -/
theorem iron_law_pair : ∀ a b : ℕ, 1 ≤ a → a < b →
    sepP 3 ((4 : ℤ) ^ b - (4 : ℤ) ^ a) ≤ -(Real.log 4 / Real.log 3) := by
  sorry -- BANKED: K06 (LTE-exact carrier table + exhaustive optimum search)

/-- THE DETERMINANT CONJECTURE (K27's canonical statement; budget K06 Piece 3, M12/K01/
K04/K05/K11 receipts; calibration: the rider 6×6 grid `v₃ = 6` k-invariant): there is an
integer clustered interpolation-determinant family — BDP-1996/Laurent/Nesterenko shape,
columns = integer polynomials of degree < n at carrier points — whose 3-adic separation
reaches the composite surplus `c_n − O(n²)` with `c_n ~ (log₃4/3)·n³ = 0.4206·n³`.
This is Theorem B's missing Padé surplus. -/
def determinantConjecture : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    ∃ (x : Fin n → ℤ) (P : Fin n → ℤ[X]),
      (∀ j, (P j).natDegree < n) ∧
      (Real.log 4 / Real.log 3 / 3) * (n : ℝ) ^ 3 - C * n ^ 2 ≤
        sepP 3 (Matrix.det (Matrix.of fun i j => (P j).eval (x i)))

/-! ## §4 THE FINAL REDUCTION (L01/C3+C9: downgraded to exactly what is proven) + THEOREM B -/

/-- OPEN CORE (K27/K06 CT-K06/K01/K04/K05/K02/K12 receipts — THEOREM B, the campaign's
declared core): the determinant conjecture kills the socket. Mechanism: if some `j*` has
`j*·u* ∈ E`, the K12 grid law forces `3^{cW} ∣ Δ` on the 2^w multi-level grid while the
conjectured surplus gives `|Δ| < 3^{cW}`; hence `Δ = 0`, contradicting banked unbounded
memory of `γ_w` (M14: no factorization, `u* ≡ 7 [MOD 9]`) — the BDP-1996
clustered-interpolation contradiction. L01/C1: runs on the pinned soul — all three
import faces. -/
theorem socket_of_detConj (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) (hirr : UstarIrrational u)
    (hconj : determinantConjecture) : C11b u := by
  sorry -- OPEN CORE: Theorem B (K27; the determinant face of the war)

/-- BANKED (the campaign spine: I29-T9 `shadow_iff_ustar_stream_clean` + Theorem A Tier-1
+ the 36 nodes, GSTUSTARSpine.lean): the socket gives the stamp. L01/C1: the spine
receipts run on the `UstarExp`-pinned tower. -/
theorem stamp_of_socket (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) (hsock : C11b u) : erdosTernaryStamp := by
  sorry -- BANKED: GSTUSTARSpine (assembly; restated core of this module)

/-- THE FINAL REDUCTION — L01/C3+C9, DOWNGRADED TO EXACTLY WHAT IS PROVEN: the package is
(socket ⟺ gap law) [K21, banked] ∧ (socket ⟺ game value) [K16, at the collapsed
def-assumption] ∧ (determinant conjecture ⟹ socket) [Theorem B, the declared OPEN
CORE]. The fourth face — socket ⟹ determinant conjecture — is NOT claimed: no receipt
exists (D08 C3). Proof WRITTEN over cores 20/11/29. -/
theorem UstarSocketStatement (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) (hirr : UstarIrrational u) :
    (C11b u ↔ GapLaw u) ∧ (C11b u ↔ ¬ digitWinsStart u) ∧
      (determinantConjecture → C11b u) :=
  ⟨champion_gap_equivalence u inv hu, (socket_safety_game u).symm,
    fun hconj => socket_of_detConj u inv hu hexp hirr hconj⟩

/-- THEOREM B, FINAL FORM: determinant conjecture + the banked K-wave structure ⟹ the
Erdős ternary stamp (proof WRITTEN; the two inputs are the labeled cores above). -/
theorem theoremB_final_form (u inv : ℕ → ℕ) (hu : UstarSpecDigits u inv)
    (hexp : UstarExp u) (hirr : UstarIrrational u)
    (hconj : determinantConjecture) : erdosTernaryStamp :=
  stamp_of_socket u inv hu hexp (socket_of_detConj u inv hu hexp hirr hconj)

end ErdosTernary2.SocketKill

/-!
## SUMMARY TABLE — statement → K-receipt → status

| # | statement | K-receipt | status |
|---|-----------|-----------|--------|
| 1 | ustar_not_mem_Q | MahlerSharp / DOSSIER §3 | BANKED (core; UstarExp → irrationality bridge, C1) |
| 2 | eternal_finite_support_zero | K12 #9 | BANKED (imports UstarIrrational, C1) |
| 3 | ifs_vandermonde_grid_law | K12 THE LAW | BANKED (proved, field-universal) |
| 4 | war_full_grid_valuation | K12 | BANKED (Z₃-verified 2/16/88/416) |
| 5 | unit_tax_nongo | K12 no-go | BANKED (proved) |
| 6 | rider_grid_cubic | K09/K03 | BANKED (W = 2..12) |
| 7 | literal_grid_collapse | K09 | BANKED (refutation) |
| 8 | rational_of_eventually_periodic | K13 §2 | BANKED (core; spec-free) |
| 9 | ustar_aperiodic | K13 §2 | BANKED (WRITTEN over 8 + UstarIrrational) |
| 10 | carry_width_exact | K16 T3(a)/M14/M08 | BANKED (digits + UstarIrrational, C1/C7) |
| 11 | socket_safety_game | K15 T4/K16 §(3) | BANKED (def-assumption C5; term WRITTEN) |
| 12 | div3_chain_law | K17/M04 | BANKED |
| 13 | champion_recursion | K17 | BANKED (THE-u* faces, C1) |
| 14 | unit_two_lifts | K19 §1 | BANKED (core; C4 mislabel fixed) |
| 15 | census_succ | K19 | BANKED (core) |
| 16 | census_classes | K19 §1 | BANKED (induction WRITTEN) |
| 17 | champion_le_of_eternal | K21 Lemma A | BANKED |
| 18 | gap_of_socket | K21 Lemma B | BANKED |
| 19 | exists_eternal_of_not_socket | K21 | WRITTEN (2 lines) |
| 20 | champion_gap_equivalence | K21 §2 | BANKED (6-line proof WRITTEN) |
| 21 | descent_step_pointwise | K23 | OPEN CORE |
| 22 | descent_induction_kill | K23 | BANKED (composition fixed, C2) |
| 23 | k24_extinction_ladder | K24 | BANKED (clean-counts 50/58/61/71, C0/C6) |
| 24 | k24_deep_champion | K24 | BANKED (clean-count D = 71, C0) |
| 25 | k24_socket_cap | K24 | BANKED (decidable check) |
| 26 | four_doors_collapse | K22 §4 | BANKED (Door C voidness added, C8) |
| 27 | iron_law_pair | K06 Piece 3 | BANKED (proved) |
| 28 | determinantConjecture (def) | K27/K06/M12/K01 | THE CONJECTURE (open) |
| 29 | socket_of_detConj | K27/Theorem B | OPEN CORE |
| 30 | stamp_of_socket | GSTUSTARSpine/I29-T9 | BANKED (core) |
| 31 | UstarSocketStatement | K21+K16+K27 | WRITTEN over cores 20/11/29 (C3/C9 downgrade) |
| 32 | theoremB_final_form | K27+spine | WRITTEN (over cores 29/30) |

Sorry census (L01): 24 = 22 BANKED + 2 OPEN CORE (rows 21, 29); 7 written proofs
(rows 9, 11, 16, 19, 20, 31, 32). Zero `axiom`/`native_decide`/`admit`; HFTAIL absent.
Supporting defs (21): digit3, TowerRational, UstarSpecDigits, UstarIrrational, UstarExp,
cleanAt, cantorClean, depth, Mset, C11b, champion, champExact, freshEntry, Dmax,
erdosTernaryStamp, GapLaw, digitWinsStart, sepP, ifsPoint, vand, determinantConjecture.
Dead defs dropped (D08 C10): Minf, trap.
-/
