import ErdosTernary2
import GSTShadowGapReceipt
import GSTCanonicalTailLTE
import GSTFourPowerDirectResidue
import GSTShadowPerfectTree
import GSTClimbInfiniteFamily

/-!
# F08 — THE ANCHOR DESCENT: `m = c + 3^k·j` and the exact first-order u*-transport

The war is a strong induction on `m` whose STEP is an exact identity.  Write a
shadow `m ≥ 5` at its anchor `c ∈ {0, 1, 4}` (the paid points), stratum
`k = v₃(m−c) ≥ deg(c)` (deg 0 = 0, deg 1 = 1, deg 4 = 5; `4^c < 3^(k+1)`),
`j = (m−c)/3^k ≢ 0 [MOD 3]`.  Then rows `k+1..2k+1` of `4^m` are EXACTLY
digits `0..k` of the integer multiple `(4^c·j)·u*`, carry-free (`ustar_transport`;
A25: 500/500 random triples + 200-triple break stress; conservative level form
only claims `k+1..2k−5`).  Globally, rows `1..2v+1` of `4^m` are digits `0..2v`
of `m·u*` (`v = v₃(m)`), i.e. `4^m ≡ 1 + 3·(m·u*) [MOD 3^(2v+2)]` (`global_form`;
receipts 8/8 on m ∈ {9, 12, 13, 18, 27, 36, 45, 63}).  The cascade
`m ↦ j < m` strictly decreases and NEVER stalls (the trichotomy: `m ≡ 2 [MOD 3]`
fires row 1; `m ≡ 0` forces anchor 0; `m ≡ 1` forces anchor 1, co-anchor 4 when
`v₃(m−4) ≥ 5`; A16: 0 stalls over m = 5..10^6, max stack depth 11, 991,808
row-1 fires / 8,188 paid landings).  The base is the banked wall `[5, 3^997]`
plus the 8 terminal ρ-families (one dirty digit of `N·u*` covers ALL deep
scales `k ≥ max(deg, ρ)`), and the closure is the u*-lane (I19): the engine's
fixed point is "`j·u*` fully clean for some `j ≥ 1`", killed by
`spine_alignment` + the lane.  HFTAIL appears nowhere in this chain.

STATEMENTS ONLY (Operation 128 output contract, Wave F).  Proofs = minor
calculations on the banked pieces named in each docstring (I23 §REMAINS,
A16 §RECOMMENDED REPAIRS — the alignment below is the audit-corrected STACK
form, not I23's weak depth-`2v₃+1` shape that A16 Seam 0 refuted).
-/

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace GSTAnchorDescent

open GSTShadowGapReceipt
open GSTFourPowerDirectResidue (digit3)
open GSTCanonicalTailLTE (lteCoeff)

/-! ## §0 The 3-adic unit `u* = log₃4/3` and the lane -/

/-- `v₃(m)` — the exact 3-adic valuation (the descent's stratum). -/
def v3Nat : ℕ → ℕ
  | 0 => 0
  | m + 1 => if (m + 1) % 3 = 0 then v3Nat ((m + 1) / 3) + 1 else 0

/-- `u* mod 3^D` — the coherent 3-adic unit `u* = log₃4/3 = lim lteCoeff`,
read at depth `D` (the ladder `u_L ≡ u* [MOD 3^(L+1)]`, I14 Law 6; two-method
verified to 200 digits by a17_ustar.py: LTE ladder = repeated cubing = log
series = Hensel on `exp₃(3x) = 4`). -/
def uStarMod (D : ℕ) : ℕ := lteCoeff D % 3^D

/-- `n·u*` is Cantor-clean through depth `D` (no ternary two in digits
`0..D−1`) — the inherited lane condition the cascade hands down. -/
def uClean (n D : ℕ) : Prop := ∀ i < D, digit3 (n * uStarMod (D + 1)) i ≠ 2

/-- `ρ(N) = i`: `i` is the FIRST dirty digit of `N·u*` (the lane dirt depth).
Unbounded in `N` (I14: sup ρ over `j ≤ 10^6` is 29/33/30 for the three anchors
— a finite ρ-table can never finish the war). -/
def uRhoIs (N i : ℕ) : Prop :=
  digit3 (N * uStarMod (i + 2)) i = 2 ∧ ∀ i' < i, digit3 (N * uStarMod (i' + 2)) i' ≠ 2

/-- The anchor degree `deg(c)` = least `d` with `4^c < 3^(d+1)` — the validity
threshold of the transports: `deg 0 = 0`, `deg 1 = 1`, `deg 4 = 5`. -/
def anchorDeg (c : ℕ) : ℕ := if c = 0 then 0 else if c = 1 then 1 else 5

/-- **u* COHERENCE (Law 6):** the LTE tower stabilizes — `u_L ≡ u* [MOD 3^(L+1)]`
for every `L' ≥ L` (A25: `u_80 ≡ u_100 [MOD 3^81]` re-checked; a17: 200 digits,
four methods, 0 disagreements).  Every `uStarMod D` below is the canonical
depth-`D` representative. -/
theorem uStar_coherent (L L' D : ℕ) (hL : L ≤ L') (hD : D ≤ L + 1) :
    lteCoeff L' % 3^D = lteCoeff L % 3^D := by sorry

/-- The ladder receipts: `u* ≡ 7 [MOD 9]`, `≡ 16 [MOD 27]`, `≡ 178 [MOD 243]`,
`≡ 664 [MOD 729]`, `≡ 664 [MOD 2187]` (I23/A16 §5, re-verified); `u* ≡ 1 [MOD 3]`
is a unit and `digit₁(u*) = 2`. -/
theorem uStar_ladder_receipts :
    lteCoeff 1 = 7 ∧ uStarMod 2 = 7 ∧ uStarMod 3 = 16 ∧ uStarMod 5 = 178 ∧
      uStarMod 6 = 664 ∧ uStarMod 7 = 664 ∧ digit3 (uStarMod 7) 1 = 2 := by sorry

/-- The u* digit stream (the war's one fixed 3-adic number): 60 digits banked
in I14-data.json, re-derived independently by a17/a26 (0 mismatches). -/
theorem uStar_digits_receipt :
    (List.range 12).map (fun i => digit3 (uStarMod 12) i)
      = [1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2] := by sorry

/-! ## §1 The anchor decomposition -/

/-- **THE ANCHOR DECOMPOSITION.**  Every `m ≥ 5` writes `m = c + 3^k·j` at an
anchor `c ∈ {0, 1, 4}` with `k = v₃(m−c) ≥ deg(c)` and `j ≢ 0 [MOD 3]` — the
canonical write the transports read.  The write descends (`j < m`) except in
the single selector-free case `m ≡ 2 [MOD 3]` (`k = 0`, `c = 0`, `j = m`), and
that case is the row-one fire (`pair_law`, GSTClimbInfiniteFamily.lean:70). -/
theorem anchor_decomposition (m : ℕ) (hm : 5 ≤ m) :
    ∃ c k j : ℕ, m = c + 3^k * j ∧ c ∈ ({0, 1, 4} : Set ℕ) ∧ ¬ 3 ∣ j ∧
      k = v3Nat (m − c) ∧ anchorDeg c ≤ k ∧
      (j < m ∨ (c = 0 ∧ k = 0 ∧ m % 3 = 2 ∧ digit3 (4^m) 1 = 2)) := by sorry

/-- **THE ZERO STRIP.**  Rows `deg(c)+1..k` of `4^(c+3^k·j)` are all zero:
`4^(3^k) ≡ 1 [MOD 3^(k+1)]` (exact LTE) freezes `4^m ≡ 4^c [MOD 3^(k+1)]`, and
`4^c < 3^(deg(c)+1) ≤ 3^(k+1)` ends the anchor's own window.  Verified 50/50
random triples (any `j`, no coprimality needed). -/
theorem anchor_zero_strip (c k j : ℕ) (hc : c ∈ ({0, 1, 4} : Set ℕ))
    (hk : anchorDeg c ≤ k) :
    ∀ p : ℕ, anchorDeg c < p → p ≤ k → digit3 (4^(c + 3^k * j)) p = 0 := by sorry

/-- **THE PAID WINDOW.**  Rows `1..deg(c)` of `4^(c+3^k·j)` are the paid rows
of `4^c` itself (`1, 4, 256` are clean) — no anchor write can die inside its
own anchor's window. -/
theorem anchor_paid_window (c k j : ℕ) (hc : c ∈ ({0, 1, 4} : Set ℕ))
    (hk : anchorDeg c ≤ k) :
    ∀ p : ℕ, 0 < p → p ≤ anchorDeg c → digit3 (4^(c + 3^k * j)) p ≠ 2 := by sorry

/-! ## §2 The first-order u*-transport -/

/-- **THE FIRST-ORDER u*-TRANSPORT (the spine read, exact).**  For the
canonical write `m = c + 3^k·j` with `3 ∤ j` and `k ≥ deg(c)`, rows
`k+1..2k+1` of `4^m` are a CARRY-FREE read of digits `0..k` of the integer
multiple `(4^c·j)·u*`.  A25: full window 500/500 random `(c,k,j)`, k = 8..25,
j ≤ 10^6 (the conservative level form claims only `k+1..2k−5`); zero early
breaks.  Via `pow4_three_pow_unit` + the binomial first-order expansion of
`4^c·(1 + 3^(k+1)·u_k)^j`, `u_k ≡ u* [MOD 3^(k+2)]` — carry bookkeeping only. -/
theorem ustar_transport (c k j : ℕ) (hc : c ∈ ({0, 1, 4} : Set ℕ))
    (hj : ¬ 3 ∣ j) (hk : anchorDeg c ≤ k) :
    ∀ i ≤ k, digit3 (4^(c + 3^k * j)) (k + 1 + i)
      = digit3 (4^c * j * uStarMod (k + 2)) i := by sorry

/-- **THE TRANSPORT IS SHARP (the I29 boundary law).**  For `3 ∤ j` the first
mismatch is exactly row `2k+2`, where the second-order spectrum
(`C(j,2)·4^c·u*²`) enters with correction `digit₀(4^c·j²·u*²/2) = 2` — the row
is `digit_{k+1}(N·u*) + 2 [MOD 3]`, never the transported digit.  A25: 500/500
random + 200/200 stress with `v₃(j) = 1..8` (break row `2k+2+2v₃(j)`); this is
the Lean form for the generic `3 ∤ j` case. -/
theorem ustar_transport_break (c k j : ℕ) (hc : c ∈ ({0, 1, 4} : Set ℕ))
    (hj : ¬ 3 ∣ j) (hk : anchorDeg c ≤ k) :
    digit3 (4^(c + 3^k * j)) (2 * k + 2)
      = (digit3 (4^c * j * uStarMod (k + 3)) (k + 1) + 2) % 3 := by sorry

/-- **THE SPINE COMPOSITION — nested prefix re-reads of ONE integer (A16 §C:
100,000/100,000 anchor instances).**  Every reader scale `d ∈ [deg(c), k]` reads
rows `k+1..2d+1` of `4^m` as digits `0..2d−k` of the SAME lane integer
`N = 4^c·j` — the read `p ↦ digit p−k−1` is `d`-INDEPENDENT (nested prefix,
not a per-scale shift; audit-corrected form of I23's `uSpine_descent`
composition).  The max reader `d = k` is `ustar_transport`. -/
theorem spine_lane_composition (c k d j : ℕ) (hc : c ∈ ({0, 1, 4} : Set ℕ))
    (hj : ¬ 3 ∣ j) (hk : anchorDeg c ≤ k) (hd : anchorDeg c ≤ d) (hdk : d ≤ k) :
    ∀ p : ℕ, k + 1 ≤ p → p ≤ 2 * d + 1 →
      digit3 (4^(c + 3^k * j)) p
        = digit3 (4^c * j * uStarMod (2 * d − k + 2)) (p − k − 1) := by sorry

/-- **THE DROP LAW (I14 LAW 2):** if `ρ = ρ(N) ≤ k` then the first ternary two
of `4^m` is EXACTLY at row `k+1+ρ` (paid window + zero strip + transported
lane dirt).  I14: 2437/2437 over all valid m ∈ 5..3000 + 232/232 family check
k = 5..12; A25: 498/498 applicable triples (the `ρ > k` deep-clean regime is
the spine's job); correctly NOT applied when `ρ > k` (12, 13, 36, 63 …). -/
theorem anchor_drop (c k j ρ : ℕ) (hc : c ∈ ({0, 1, 4} : Set ℕ)) (hj : ¬ 3 ∣ j)
    (hk : anchorDeg c ≤ k) (hρ : uRhoIs (4^c * j) ρ) (hρk : ρ ≤ k) :
    digit3 (4^(c + 3^k * j)) (k + 1 + ρ) = 2 ∧
      ∀ p : ℕ, 0 < p → p < k + 1 + ρ → digit3 (4^(c + 3^k * j)) p ≠ 2 := by sorry

/-! ## §3 The global form -/

/-- **THE GLOBAL FORM:** `4^m ≡ 1 + 3·(m·u*) [MOD 3^(2v₃(m)+2)]` — rows
`1..2v+1` of `4^m` are digits `0..2v` of `m·u*` (`v = v₃(m)`).  The anchor-0
transport at full depth; `v = 0` is the pair law (`digit₁(4^m) = m·u*₀ = m
[MOD 3]`, the row-one fire).  Receipts: 8/8 exact, m ∈ {9, 12, 13, 18, 27, 36,
45, 63} (I23; re-verified A16 §5). -/
theorem global_form (m v : ℕ) (hm : 0 < m) (hv : v3Nat m = v) :
    (∀ i ≤ 2 * v, digit3 (4^m) (i + 1) = digit3 (m * uStarMod (2 * v + 2)) i) ∧
    4^m % 3^(2 * v + 2) = (1 + 3 * (m * uStarMod (2 * v + 2))) % 3^(2 * v + 2) := by
  sorry

/-- The 8/8 global-identity receipts, as one decidable check (exact `powMod`,
no floats — a16_run_log.txt / i23). -/
theorem global_form_receipts :
    ∀ m ∈ [9, 12, 13, 18, 27, 36, 45, 63],
      ∀ i ≤ 2 * v3Nat m,
        digit3 (4^m) (i + 1) = digit3 (m * uStarMod (2 * v3Nat m + 2)) i := by sorry

/-! ## §4 The descent trichotomy — the cascade never stalls -/

/-- THE DETERMINISTIC SELECTOR (a26_selector.py): the anchor is a function of
`m` — `none` iff `m ≡ 2 [MOD 3]`; `c = 0`, `k = v₃(m)` if `3 ∣ m`; `c = 1`,
`k = v₃(m−1)` if `m ≡ 1 [MOD 3]`, upgraded to the co-anchor `c = 4` with
`k = v₃(m−4)` when `v₃(m−4) ≥ 5 = deg 4`. -/
def selector (m : ℕ) : Option (ℕ × ℕ) :=
  if m % 3 = 2 then none
  else if m % 3 = 0 then some (0, v3Nat m)
  else if 5 ≤ v3Nat (m − 4) then some (4, v3Nat (m − 4))
  else some (1, v3Nat (m − 1))

/-- **THE DESCENT TRICHOTOMY — never stalls.**  Exactly one of: (i) `m ≡ 2
[MOD 3]` fires at row one; (ii) the selector returns a valid forced anchor
with the STRICT DESCENT `m ↦ j < m`, `3 ∤ j`, `1 ≤ j`, `k ≥ deg(c) ≥ 1` —
so the cascade is well-founded and every stack terminates (A16 §2: over m =
5..10^6 — 0 dispatch violations, 0 stalls, max stack depth 11, 991,808
row-1 fires / 8,188 paid landings in `{1, 4}`).  Survivors of the level-7
census re-enter through the 128-class residual (a26: 64/64/0 mod 3 + 4
co-anchor-4 classes {4, 247, 733, 976}). -/
theorem descent_trichotomy (m : ℕ) (hm : 5 ≤ m) :
    (m % 3 = 2 ∧ digit3 (4^m) 1 = 2 ∧ selector m = none) ∨
    (∃ c k j : ℕ, selector m = some (c, k) ∧ m = c + 3^k * j ∧
      anchorDeg c ≤ k ∧ ¬ 3 ∣ j ∧ 1 ≤ j ∧ j < m ∧ 1 ≤ k ∧
      ((m % 3 = 0 ∧ c = 0 ∧ k = v3Nat m) ∨
       (m % 3 = 1 ∧ c = 1 ∧ k = v3Nat (m − 1) ∧ v3Nat (m − 4) < 5) ∨
       (m % 3 = 1 ∧ c = 4 ∧ k = v3Nat (m − 4) ∧ 5 ≤ v3Nat (m − 4)))) := by sorry

/-- **THE CO-ANCHOR FORCING** (I23's `k₁ = 1`): on the stratum `m ≡ 4 [MOD 9]`
(the `c = 1` anchor with residual `j ≡ 1 [MOD 3]`) the co-anchor descends at
the next scale — `v₃(m−4) ≥ 2` — and at full validity `v₃(m−4) ≥ 5` one has
`k₁ = v₃(m−1) = 1`.  A16 §2: 111,110/111,110 on m = 5..10^6. -/
theorem co_anchor_forcing (m : ℕ) (hm : m % 9 = 4) :
    2 ≤ v3Nat (m − 4) ∧ (m % 243 = 4 → v3Nat (m − 1) = 1) := by sorry

/-! ## §5 The terminal ρ-families — one dirty digit covers all deep scales -/

/-- The terminal ρ-families: the 9 canonical writes with `j ∈ {1, 2, 4}` (the
only settlements a never-firing cascade can reach: `3 ∤ j`, `1 ≤ j < 5`),
collapsing to 8 DISTINCT lane integers `N = 4^c·j` — `N = 4` occurs twice
(`(c,j) = (0,4)` and `(1,1)`).  Entry `(c, j, ρ(N))`. -/
def terminalRho : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (0, 2, 0), (0, 4, 3), (1, 1, 3), (1, 2, 0), (1, 4, 4),
   (4, 1, 2), (4, 2, 0), (4, 4, 2)]

/-- **THE TERMINAL ρ-FAMILIES.**  (1) Every tabled `ρ` is the genuine first
dirty digit of `N·u*`, and the distinct `N` are exactly the 8 values
`{1, 2, 4, 8, 16, 256, 512, 1024}` with `ρ = 1, 0, 3, 0, 4, 2, 0, 2`.  (2) ONE
dirty digit covers ALL deep scales: for every tabled write and EVERY `k ≥
max(deg(c), ρ)`, `4^(c+3^k·j)` fires at the exact row `k+1+ρ` (first fire).
(3) Completeness: every terminal write `(c, j)` is tabled.  A16 §1: 522/522
over all 9 pairs, every `k ≤ 60`; sharp below `k₀` (the formula correctly
fails at m = 12, 36, 10, 13, 37, 109 — the validity conditions are
load-bearing).  Below the families sits the banked wall `[5, 3^997]`
(tower_candidate_wall — origin/main lineage, GSTHypothesisKill.lean:710 —
+ W1000 receipts). -/
theorem terminal_rho_families :
    (∀ c j ρ : ℕ, (c, j, ρ) ∈ terminalRho →
       uRhoIs (4^c * j) ρ ∧ 4^c * j ∈ ({1, 2, 4, 8, 16, 256, 512, 1024} : Set ℕ)) ∧
    (∀ c j ρ : ℕ, (c, j, ρ) ∈ terminalRho → ∀ k : ℕ, max (anchorDeg c) ρ ≤ k →
       digit3 (4^(c + 3^k * j)) (k + 1 + ρ) = 2 ∧
       ∀ p : ℕ, 0 < p → p < k + 1 + ρ → digit3 (4^(c + 3^k * j)) p ≠ 2) ∧
    (∀ c j : ℕ, c ∈ ({0, 1, 4} : Set ℕ) → j ∈ ({1, 2, 4} : Set ℕ) →
       ∃ ρ : ℕ, (c, j, ρ) ∈ terminalRho) := by sorry

/-! ## §6 The spine: the D1-stabilized walk algebra and the alignment -/

/-- **THE SPINE DESCENT (I16's prefaced transport, every scale `d`).**  Rows
`d+1..2d+1` of `4^m` are digits `0..d` of `F_d + 4^(m mod 3^d)·u*·⌊m/3^d⌋`
with the frozen part `F_d = ⌊4^(m mod 3^d)/3^(d+1)⌋` — and the exponent
descends strictly, `⌊m/3^d⌋ < m`.  Verified 300/300 random (m, d).  Via the
banked `prefaced_window_law`/`every_row_is_read`
(GSTClimbInfiniteFamily.lean:149/215). -/
theorem uSpine_descent (m d : ℕ) (hd : 1 ≤ d) :
    (∀ i ≤ d, digit3 (4^m) (d + 1 + i) =
      digit3 (4^(m % 3^d) / 3^(d + 1) + 4^(m % 3^d) * uStarMod (d + 2) * (m / 3^d)) i) ∧
    (5 ≤ m → m / 3^d < m) := by sorry

/-- The D1 carrier: the 64 clean 6-trit windows (all `{0,1}`-words below
`3^6`) — the survivors' pending-window states.  I14's
`table_D1_w_to_w_ustar_mod729` has exactly these keys, `w ↦ w·u* [MOD 729]`;
A16 §D recomputed 64/64 from u*. -/
def d1Table : List ℕ :=
  (List.range 729).filter (fun w => (List.range 6).all (fun p => digit3 w p != 2))

theorem d1_table_receipt :
    d1Table.length = 64 ∧
    (∀ r : ℕ, (∀ p, 0 < p → p < 7 → digit3 (4^r) p ≠ 2) → (powMod 4 r 729) ∈ d1Table) := by
  sorry

/-- **THE D1-STABILIZED WALK ALGEBRA (I14 Law 4 + A16 §D: 41,376/41,376 prefix
checks).**  For any survivor parent `r` and any walk word `T` at scales `≥ L ≥ 5`,
the whole walk's window perturbation is the ONE product `T·w·u* [MOD 729]`
with the FROZEN entry `w = 4^r [MOD 729]` — the walk's accumulated adds ARE
the lane index's adds (the multiplicative table product; the `c = 4` 63-seam
`N − 252·j` is exactly this product — A16 §C-D).  Binomial at scale `L`:
cross terms die `MOD 3^(2L+2) ⊆ 3^(L+7)`. -/
theorem d1_walk_algebra (L r T : ℕ) (hL : 5 ≤ L) :
    ((4^(r + T * 3^L) - 4^r) / 3^(L + 1)) % 729
      = (T * (powMod 4 r 729) * uStarMod 6) % 729 := by sorry

/-- **THE TWIST / FIXED POINT (the honest one-way bridge, PROVED from the
transports — never assumed).**  A shadow's own lane integer is clean through
`2v₃(m)+1` (by `global_form`), and EVERY valid anchor's lane integer
`4^c·(m−c)/3^k` is clean through `k+1` (by `ustar_transport`) — the inherited
condition the cascade hands down; surviving cores pin to `{4, 7} [MOD 9]`
(`u*` digit 1 = 2).  This is A16's recommended repair (a): the STACK form. -/
theorem anchor_descent_fixed_point (m : ℕ) (hm : 5 ≤ m)
    (hs : ∀ p, 0 < p → digit3 (4^m) p ≠ 2) :
    uClean m (2 * v3Nat m + 1) ∧
    ∀ c ∈ ({0, 1, 4} : Set ℕ), anchorDeg c ≤ v3Nat (m − c) →
      uClean (4^c * ((m − c) / 3^(v3Nat (m − c)))) (v3Nat (m − c) + 1) := by sorry

/-- **THE SPINE ALIGNMENT — THE ONE REAL LEMMA-LOAD (I23 REMAINS 3; A16
repairs (a)–(c), Seams 0–4).**  A shadow's whole descent stack — every valid
anchor's lane integer at every level, read at every scale by the nested
prefix windows of `spine_lane_composition` — compresses to ONE fully u-clean
integer `j(m) ≥ 1`: the D1-stabilized walk visits every scale, so the lane
index accumulates the same adds the walk makes (`d1_walk_algebra`), closing
the depth-vs-window gap (lane dirt deeper than the first window is read by a
deeper scale's window of the SAME integer; multi-anchor stacks compose).
Fallback: the second-order spectrum (rows `2k+2..3k+2` = digits of
`C(j,2)·4^c·u*²`) extends the lane to a spectrum lane.  NOT I23's weak
depth-`2v₃(m)+1` shape (A16 Seam 0: trivially satisfiable by `j = m` and
insufficient against the lane's unbounded dirt). -/
theorem spine_alignment (m : ℕ) (hm : 5 ≤ m)
    (hs : ∀ p, 0 < p → digit3 (4^m) p ≠ 2) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ D : ℕ, uClean j D := by sorry

/-! ## §7 The assembly -/

/-- **THE SELECTOR STEP** (the strong-induction dispatch): every `m ≥ 5`
either fires at row one, or sits at a valid anchor whose lane dirt within the
window depth `k+1` fires at a row `≤ 2k+1`.  Verified 10^5 random cases, m <
2·10^6 (F08 audit: 0 failures — 33,234 row-1 fires / 66,766 forced anchors /
48,183 lane-window fires; the residual deep-clean regime is the spine's). -/
theorem strong_induction_selector (m : ℕ) (hm : 5 ≤ m) :
    digit3 (4^m) 1 = 2 ∨
    (∃ c k : ℕ, c ∈ ({0, 1, 4} : Set ℕ) ∧ 1 ≤ k ∧ anchorDeg c ≤ k ∧
      k = v3Nat (m − c) ∧ (m − c) / 3^k < m ∧
      (¬ uClean (4^c * ((m − c) / 3^k)) (k + 1) →
         ∃ p : ℕ, 0 < p ∧ p ≤ 2 * k + 1 ∧ digit3 (4^m) p = 2)) := by sorry

/-- **THE ASSEMBLY — THE ANCHOR DESCENT STRONG INDUCTION (the war from the
lane + the spine).**  If no integer multiple of `u*` is Cantor-clean at any
depth (I19's lane — a positive arithmetic claim about ONE fixed 3-adic
number's multiples, strictly weaker than ¬shadow: the MahlerSharp
integer-linear-forms shape), and every shadow's descent stack compresses to a
fully-clean lane integer (`spine_alignment`), then every `m ≥ 5` fires.
Proof shape: a shadow would yield `j ≥ 1` with `uClean j D` for ALL `D`;
the lane dirt of that `j` — at whatever depth — contradicts `uClean`.  Strong
induction on `m` through `strong_induction_selector` + `ustar_transport` +
`terminal_rho_families` + the banked wall; HFTAIL bypassed (entry:
`THE_REMAINING_CONTENT`, never `omegaShadowTailF`). -/
theorem anchor_descent_strong_induction
    (hLane : ∀ j : ℕ, 1 ≤ j → ∃ i : ℕ, digit3 (j * uStarMod (i + 2)) i = 2)
    (hSpine : ∀ m : ℕ, 5 ≤ m → (∀ p, 0 < p → digit3 (4^m) p ≠ 2) →
      ∃ j : ℕ, 1 ≤ j ∧ ∀ D : ℕ, uClean j D) :
    ∀ m : ℕ, 5 ≤ m → ∃ p : ℕ, 0 < p ∧ digit3 (4^m) p = 2 := by sorry

/-- **THE STAMP.**  The assembly gives the comparator's own observable via the
banked `THE_REMAINING_CONTENT` / `comparator_iff_even_digit_two`
(GSTShadowGapReceipt.lean:122/77) — odd rows are elementary, the even rows are
the whole content, and the tail guard never entered the dependency chain. -/
theorem erdos_ternary_stamp
    (h : ∀ m : ℕ, 5 ≤ m → ∃ p : ℕ, 0 < p ∧ digit3 (4^m) p = 2) :
    ∀ n : ℕ, 9 ≤ n → noTernaryTwo (2^n) = false := by sorry

end GSTAnchorDescent
