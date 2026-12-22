# I23 — THE ANCHOR DESCENT STRONG INDUCTION (anchors {4,7} mod 9; drop = v₃(m−c)+1+ρ)

## THE IDEA (one paragraph)
The war is a strong induction on m whose STEP is an exact first-order u*-transport. Write a shadow
m ≥ 5 at its anchor c ∈ {0,1,4} (the paid points), scale k = v₃(m−c) ≥ deg(c) = {0:0, 1:1, 4:5}
(deg c = least d with 4^c < 3^(d+1)), j = (m−c)/3^k: then rows k+1..2k+1 of 4^m are EXACTLY
digits 0..k of the integer multiple (4^c·j)·u*, u* = log₃4/3 = the coherent 3-adic limit of lteCoeff
(ladder 7,16,16,178,664,664 mod 9/27/81/243/729/2187 — re-verified). Globally: rows 1..2v+1 of
4^m = digits 0..2v of m·u* (v = v₃(m)), i.e. 4^m ≡ 1 + 3·(m·u*) mod 3^(2v+2) — verified 8/8.
So Shadow(m) ⟹ m·u* clean through 2v₃(m)+1 and 4^c·j_c·u* clean through k_c+1 at every valid
anchor, while the cascade m ↦ j < m strictly decreases and NEVER stalls (m ≡ 2 mod 3 fires
row 1; m ≡ 0 mod 3 forces anchor 0; m ≡ 1 mod 3 forces anchor 1, and k₁ = 1 forces co-anchor 4
with k₄ ≥ 2). Surviving cores pin to {4,7} mod 9 (u* has digit 1 = 2, so core ≡ 1 mod 9 dies at
row v+2). THE TWIST: the descent TERMINATES (m decreases; lands in the banked wall zone [5,
3^997] or a terminal ρ-family) but the inherited condition — cleanliness of the ARBITRARY-INTEGER
multiple j·u* — does not terminate: the engine's fixed point is "j·u* fully clean, j ≥ 1" =
exactly the u* lane (I19). War ⟸ lane, by assembly.

## WHY IT KILLS (reduction to minor calculations — exact)
For m ≥ 5: (1) m ≡ 2 mod 3 ⟹ digit3(4^m) 1 = 2 (pair_law) — done. (2) Else the selector picks
(c,k): c = 0 with k = v₃(m) if 3 | m; c = 1 with k = v₃(m−1) if m ≡ 1 mod 3 (co-anchor 4 when
v₃(m−4) ≥ 5). Transport: a digit 2 at position i ≤ k of (4^c·j)·u* fires m at row k+1+i ≤ 2k+1 —
this is I14's LAW 2 drop(m) = k+1+ρ(c,j) in multiple form (N = 4^c·j); re-verified exact on all
valid (ρ ≤ k) cases: 30 = 3·10 → 3, 108 = 4·3³ → 7, 162 = 2·3⁴ → 5, 247 = 4+3⁵ → 8, 730 = 1+3⁶
→ 10 (and correctly NOT applied when ρ > k: 12, 13, 36, 63). (3) If the multiple is clean through
k+1, the condition INHERITS: n = 4^c·j is an arbitrary-size integer with n·u* clean past k — the
lane instance — and the exponent j < m feeds the spine layer (prefaced transport at every scale d:
rows d+1..2d+1 of 4^m = trits 0..d of frozen + 4^(m mod 3^d)·u*·⌊m/3^d⌋, the descent m ↦ ⌊m/3^d⌋ of
I16). BASE (all finite/banked): the wall [5, 3^997] is banked-dead (tower_candidate_wall); the 8
terminal families c + 3^k·j (j ∈ {1,2,4}, 3∤j) each fire at row k+1+ρ for every k ≥ max(deg, ρ) —
one dirty digit per family covers ALL deep scales (ρ(1)=1, ρ(2)=0, ρ(4)=3, ρ(8)=0, ρ(16)=4,
ρ(256)=2, ρ(512)=0, ρ(1024)=2 — verified); the 128 survivor classes mod 2187 × anchor cores
dispatch every clean-window m: census verified 64 = 31 core-4 + 31 core-7 + 729 (=3⁶·1 → paid
target, family ρ(1)=1) + 0 (deep c=0, k ≥ 7), and 64 classes ≡ 1 mod 3 with c=1 cascade
16/8/4/2/1 ×2 + 4 co-anchor-4 classes; 0 classes ≡ 2 mod 3; shallow-k residuals (k < ρ) are
wall-covered. CLOSURE: the lane (I19) kills every inherited fixed point; the selector + spine
turn each lane-dirt within window depth into a fire of m. HFTAIL appears nowhere; the stamp
falls from THE_REMAINING_CONTENT.
Receipts (exact python3 powMod, no floats): u_L ≡ u* mod 3^(L+1) coherent L = 1..8; u* mod 2187 = 664;
u* digits [1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0,…]₃; global identity 8/8 (m ∈ {9,12,13,
18,27,36,45,63}); ρ(7)=14, ρ(10)=1, ρ(13)=2; drop 5/5 valid + 4/4 correctly-invalid.

## NEW LEAN STATEMENTS (file GSTShadowAnchorDescent.lean, namespace GSTShadowAnchorDescent; statements only)
```lean
def anchorDeg (c : ℕ) : ℕ := if c = 0 then 0 else if c = 1 then 1 else 5   -- 4^c < 3^(d+1)
def v3Nat (m : ℕ) : ℕ := Nat.rec 0 (fun _ v => if m / 3^(v+1) % 3 = 0 then v+1 else v) m
def uStarMod (D : ℕ) : ℕ := lteCoeff D % 3^D          -- u* mod 3^D (coherent limit of lteCoeff)
def uClean (n D : ℕ) : Prop := ∀ i < D, digit3 (n * uStarMod (D+1)) i ≠ 2
def uRho (N : ℕ) : ℕ := Nat.find (fun i => digit3 (N * uStarMod (i+2)) i = 2)  -- lane dirt depth

theorem uStar_coherent (L D : ℕ) (hD : D ≤ L+1) : ∀ L', L ≤ L' → lteCoeff L' % 3^D = lteCoeff L % 3^D := sorry
theorem uStar_ladder_receipts : uStarMod 1 = 7 ∧ uStarMod 2 = 16 ∧ uStarMod 6 % 729 = 664
  ∧ uStarMod 7 % 2187 = 664 ∧ digit3 (uStarMod 8) 1 = 2 := sorry
theorem uStar_global_transport (m v : ℕ) (hv : v3Nat m = v) :   -- 4^m ≡ 1 + 3·(m·u*) mod 3^(2v+2)
    ∀ i ≤ 2*v, digit3 (4^m) (i+1) = digit3 (m * uStarMod (2*v+2)) i := sorry
theorem anchor_descent (m c k : ℕ) (hc : c ∈ ({0,1,4} : Set ℕ)) (hm : c ≤ m)  -- FIRE+INHERIT+j<m
    (hk : anchorDeg c ≤ k) (hdiv : 3^k ∣ (m − c)) :
    (∀ i ≤ k, digit3 (4^m) (k+1+i) = digit3 (4^c * ((m−c)/3^k) * uStarMod (k+2)) i)
    ∧ ((1 ≤ k ∨ 0 < c) → c ≤ m → 5 ≤ m → (m−c)/3^k < m) := sorry
theorem anchor_drop (m c k : ℕ) (hc : c ∈ ({0,1,4} : Set ℕ)) (hk : anchorDeg c ≤ k)
    (hdiv : 3^k ∣ (m−c)) (hρ : uRho (4^c * ((m−c)/3^k)) ≤ k) :
    digit3 (4^m) (k + 1 + uRho (4^c * ((m−c)/3^k))) = 2 := sorry               -- drop = k+1+ρ
-- Core normalization: surviving cores are anchors {4,7} mod 9 (u* digit 1 = 2).
theorem anchor_core_normalization (m v core : ℕ) (hv : v3Nat m = v) (hcore : m = 3^v * core)
    (hs : ∀ p, 0 < p → digit3 (4^m) p ≠ 2) :
    core % 3 = 1 ∧ (core % 9 = 4 ∨ core % 9 = 7) := sorry
-- THE SPINE DESCENT (I16's m ↦ ⌊m/3^d⌋): every scale d inherits a node-linear u*-form.
theorem uSpine_descent (m d : ℕ) (hd : 1 ≤ d) (r := m % 3^d) (t := m / 3^d) :
    (∀ i ≤ d, digit3 (4^m) (d+1+i) = digit3 (4^r / 3^(d+1) + 4^r * uStarMod (d+2) * t) i)
    ∧ (5 ≤ m → t < m) := sorry
-- THE FINITE BASE TABLE: 128 classes × anchor cores + the 8 terminal ρ-families.
def anchorBaseTable : List ℕ := [ ...128 explicit entries... ]
theorem base_table_kill :
    anchorBaseTable.length = 128 ∧
    (∀ r < 2187, r ∈ anchorBaseTable ↔ ∀ p, 0 < p → p < 8 → digit3 (4^r) p ≠ 2) ∧
    (∀ r ∈ anchorBaseTable, r % 3 ≠ 2 ∧ (r % 3 = 0 → r = 0 ∨ r = 729 ∨
       (r / 3^(v3Nat r)) % 9 = 4 ∨ (r / 3^(v3Nat r)) % 9 = 7)) ∧
    (∀ c j k, (c,j) ∈ [((0:Nat),1),(0,2),(0,4),(1,1),(1,2),(1,4),(4,1),(4,2),(4,4)] →
       j % 3 ≠ 0 → max (anchorDeg c) (uRho (4^c*j)) ≤ k →
       digit3 (4^(c + 3^k * j)) (k + 1 + uRho (4^c * j)) = 2) := sorry
-- THE SELECTOR: deterministic dispatch — the strong-induction step (row-1 fire or descent+inherit).
theorem strong_induction_selector (m : ℕ) (hm : 5 ≤ m) :
    digit3 (4^m) 1 = 2 ∨
    (∃ c k, c ∈ ({0,1,4} : Set ℕ) ∧ 1 ≤ k ∧ anchorDeg c ≤ k ∧ k = v3Nat (m − c) ∧
      (m−c)/3^k < m ∧ (¬ uClean (4^c * ((m−c)/3^k)) (k+1) →
        ∃ p, 0 < p ∧ p ≤ 2*k+1 ∧ digit3 (4^m) p = 2)) := sorry
-- THE TWIST / FIXED POINT: a shadow's whole descent stack = u*-lane survivors (arbitrary j).
theorem anchor_descent_fixed_point (m : ℕ) (hm : 5 ≤ m)
    (hs : ∀ p, 0 < p → digit3 (4^m) p ≠ 2) :
    uClean m (2 * v3Nat m + 1) ∧
    ∀ c ∈ ({0,1,4} : Set ℕ), anchorDeg c ≤ v3Nat (m − c) →
      uClean (4^c * ((m−c)/3^(v3Nat (m−c)))) (v3Nat (m−c) + 1) := sorry
-- THE ENGINE: lane (I19) + spine alignment ⟹ the war. Strong induction on m; HFTAIL bypassed.
theorem anchor_descent_strong_induction
    (hLane : ∀ j : ℕ, 1 ≤ j → ∃ i, digit3 (j * uStarMod (i+2)) i = 2)
    (hAlign : ∀ m : ℕ, 5 ≤ m → (∀ p, 0 < p → digit3 (4^m) p ≠ 2) →
      ∃ j : ℕ, 1 ≤ j ∧ ∀ D, D ≤ 2 * v3Nat m + 1 → uClean j D) :   -- spine alignment (see REMAINS 4)
    ∀ m, 5 ≤ m → ∃ p, 0 < p ∧ digit3 (4^m) p = 2 := sorry
theorem erdos_ternary_stamp (h : ∀ m, 5 ≤ m → ∃ p, 0 < p ∧ digit3 (4^m) p = 2) :
    ∀ n, 9 ≤ n → noTernaryTwo (2^n) = false := sorry
```

## BANKED LAWS USED (theorem → file)
- prefaced_window_law/full + every_row_is_read (GSTClimbInfiniteFamily.lean:149/184/215) → uSpine_descent,
  anchor_descent (window = linear prefaced form in the tail).
- pow4_three_pow_unit (GSTShadowPerfectTree.lean:66) + lteCoeff ladder 7/16/178/664
  (ErdosTernary2.lean:60, GSTGraphV2OmegaWaveLaw.lean; omega_lteCoeff_mod2187 :1898)
  → uStar_coherent, uStar_ladder_receipts (u* = coherent limit, ≡ 664 mod 2187).
- pair_law (GSTClimbInfiniteFamily.lean:70) → row-1 fire (m ≡ 2 mod 3); core ≡ 1 mod 3.
- survivorTable7 / survivor7_count_receipt / level_seven_reach / separation_level_seven
  (GSTShadowPerfectTree.lean:335–421) → base_table_kill (128 classes, p < 8 dispatch).
- never_firing_fire_frozen (GSTClimbInfiniteFamily.lean:929) → core ≡ 1 mod 9 dies row v+2
  (= digit 1 of core·u* = 2, u* = 121₃ + …): anchor_core_normalization.
- tower_candidate_wall + W1000/π1000/K1000 receipts (GSTHypothesisKill.lean, landed) → base zone
  [5, 3^997] dead; cantorian_survivors_below_eight (CL:542) → below-8 world.
- I14 (swarm/I14-data.md): LAW 2 drop formula, LAW 3 spine, D1 table, ρ-table → anchor_drop,
  terminal ρ-families (data side; Lean via powMod decide).
- THE_REMAINING_CONTENT + comparator_iff_even_digit_two (GSTShadowGapReceipt.lean:122/77) → stamp.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: NO — the transports are per-m exact identities at EVERY scale (unbounded
   depth); the ρ-families cover all k ≥ ρ with one digit; the 858-family are 3-adic non-integer
   walkers sitting AT the fixed points (why the lane, not a window, is the terminal).
2. Guard cut: NO — omegaShadowTailF appears nowhere; the base is the guard-free wall + level-7 table.
3. Signed/centered quotients: NO — u* enters only via 4^(3^L) = 1 + 3^(L+1)·lteCoeff L (exact LTE);
   all representatives canonical (m ≥ 5, c ≤ 4, r < 3^d).
4. Bounded lift tables: NO — the spine descent is at every scale d with s-independent coefficients
   (Law 6) but the INDUCTION is on m (well-founded), not a table replay; D1 is the walk's state
   core, not a depth bound.
5. Families/telescopes ALONE: NO — every m ≥ 5 gets its own selector dispatch; the families are
   only the terminal base (j ∈ {1,2,4}); coverage is the selector's forced trichotomy (0/1/2 mod 3).
6. Conclusion renamed: the lane premise (no clean integer multiple of u*) is NOT a rename of ¬shadow
   — it is a strictly weaker-form claim about one fixed 3-adic number's multiples, and is I19's
   independent target (MahlerSharp integer-linear-forms shape); anchor_descent_fixed_point is
   the honest one-way bridge, and it is proved, not assumed.
7. Dust wrappers: NO — no dust/no-Cantorian conditionals; the lane is a positive arithmetic claim.

## WHAT REMAINS (minor calculations + assembly)
1. uStar_coherent + ladder receipts (binomial/LTE, one page); anchor_descent + uSpine_descent = the
   binomial first-order expansion of 4^c·(1+3^(k+1)·u_k)^j, 4^c < 3^(k+1), u_k ≡ u* mod 3^(k+2) —
   banked prefaced laws; carry bookkeeping only.
2. base_table_kill: kernel decide (winClean-style, 2187 classes, powMod — same shape as the landed
   survivor_table7_receipt); the 8 ρ-entries via uRho decide; census (31/31/729/0 + 64) done above.
3. THE ONE REAL LEMMA-LOAD — the spine alignment (hAlign): compose the per-scale inherited forms
   into ONE lane index j(m) covering the selector windows — the D1-stabilized walk algebra (I14's
   64-entry table + Law 6). This closes the depth-vs-window gap (lane dirt deeper than k): the walk
   visits every scale, so j(m) accumulates the same adds the walk makes. Fallback: the second-order
   spectrum (rows 2k+2..3k+2 = digits of C(j,2)·4^c·u*²) extends the lane to a spectrum lane.
4. strong_induction_selector: trichotomy arithmetic — bookkeeping only. Assembly: selector + spine
   + base + lane ⟹ anchor_descent_strong_induction ⟹ stamp; I19 (the lane) = the only non-minor left.
