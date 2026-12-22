# I17 — LYAPUNOV RANK FUSION v2: the drop ladder, the scan law, and the lane family

## THE IDEA (one paragraph)
I14's closed form drop(m) = k+1+ρ(c,j) is not just a formula — it is the first RUNG of an exact
LADDER that every exponent walks. Write any surviving m as m = c + 3^k·j with the best VALID
anchor (c ∈ {0,1,4}, k ≥ deg(c) = {0:0,1:1,4:5}, 3∤j — always available: c=0 if 3|m, else c=1).
Then 4^m = 4^c + 3^(k+1)·W with W = Σ_ℓ 4^c·C(j,ℓ)·3^((ℓ−1)(k+1))·(lteCoeff k)^ℓ (binomial on
4^(3^k) = 1+3^(k+1)·u_k), and rows of 4^m split into FREE rows 1..k (= 4^c's, clean) plus RUNG
WINDOWS: rung ℓ = rows [ℓ(k+1), ℓ(k+1)+k] reads digits 0..k of the explicit integer
rungRead ℓ = ⌊W/3^((ℓ−1)(k+1))⌋ mod 3^(k+1) — and rung 1 is PURE: rows k+1..2k+1 of 4^m are
EXACTLY digits 0..k of the u*-multiple 4^c·j·u* (no conditions; u_k ≡ u* mod 3^(k+1)). THE FUSION
DISCOVERY (certified 2220/2220): on the survivor tree, every node's pending digit inside its
band-1 window IS the corresponding digit of the u*-read — the kill rule t* = (2−d) mod 3 IS the
Cantor scan of 4^c·j·u*. So the rank R(node) := drop(node) = ℓ*(k+1)+ρ* (distance-to-death of the
node's integer continuation) decomposes into the fused coordinates: slack = drop−L (the banked
VERTICAL ÷3 descent countdown — one ÷3 per row scanned, hits 0 ⇒ forced deviation), the clean
prefix of the u*-read (strictly grows ≥1 per surviving level — the DUAL strict-decrease rank),
the deviation count (= base-4 digits of the reverse-×4 carry word — the banked HORIZONTAL ÷4
genuine-predecessor rank, whose well-foundedness IS the freeze/anchor-convergence), and the
U-charge cap 21 (the 7/8 GST+ density squeeze = the twist-delay budget between forced deviations).
A non-eventually-dying path must keep every rung window clean, so it either dies inside a rung
(bounded depth: ≤ 4(k+1) rows in the whole 2505-case census) or its reads converge to an
ALL-CLEAN LADDER — a u*-multiple anchor — and the war is EQUIVALENT to the LADDER LANE FAMILY
(∀ valid (c,k,j) ∃ℓ: rung ℓ fires), whose ℓ=1 slice is exactly I14's u*-lane and whose ℓ=2 slice
(the γ₂-lane, γ₂ = ⌊4^c·j·u_k/3^(k+1)⌋ + 4^c·C(j,2)·u_k² mod 3^(k+1)) is the new named residual.

## WHY IT KILLS (exact reduction)
1. EVERY surviving m ≥ 5 has a valid ladder: 3|m ⇒ (c=0, k=v₃(m)); m≡1 (3) ⇒ (c=1, k=v₃(m−1))
   [or c=4 when v₃(m−4) ≥ 5]; m≡2 (3) dies at row 1 (banked gate). No wall, no minimality needed.
2. LADDER DICHOTOMY (exact): drop(m) < ∞ ⟺ some rung window contains a dirty row; and
   drop(m) = ℓ*(k+1) + ρ* with ℓ* = first firing rung, ρ* = its dirt position ≤ k. A shadow is
   precisely an all-clean ladder. Rows are partitioned by rung windows, so this is bookkeeping,
   not analysis.
3. RUNG 1 IS THE u*-SCAN: rows k+1..2k+1 of 4^m = digits 0..k of 4^c·j·u*, and on the TREE the
   pending digit of node (L,n), L ∈ [k,2k], equals digit (L−k) of the read (SCAN LAW, 2220/2220).
   (i) Survival at level L ⟺ the read's clean prefix ≥ L−k+1 — the clean prefix strictly grows per
   level (the strict-decrease dual rank); (ii) an infinite path through the window forces the
   limit read 4^c·J·u* Cantor-clean — convergence to a u*-multiple anchor (3-adic J: a point of
   E, harmless; integer J = j(m): the I14/u* lane case). Above the window it restarts at rung 2, 3…
4. K IS FROZEN above level k (v₃(n_L−c') = v₃(c−c') ≤ 1 < k for c' ≠ c): one anchor, one ladder,
   per path — the ladder is the path's single global coordinate, never re-anchoring.
5. WAR ⟺ LANE FAMILY: ∀ valid (c,k,j) with c+3^k·j ∉ {0,1,4}: ∃ℓ ≥ 1, ∃i ≤ k:
   digit_i(rungRead c k j ℓ) = 2. (⇒) drop(m) < ∞, dirty row in some rung window; (⇐) the first
   firing rung of m's own (c,k,j) gives drop(m) < ∞. Each lane is kernel-decidable per case:
   ℓ=1 is I14's u*-lane (∀ 3-free N, N·u* has a dirty digit — ρ unbounded, NOT finitary — the
   honest primary residual); ℓ=2 is the NEW γ₂-lane, γ₂ = ⌊4^c·j·u_k/3^(k+1)⌋ + 4^c·C(j,2)·u_k²
   (mod 3^(k+1)) — a j-polynomial with universal k-correction; ℓ≥3 continue the binomial series.
6. ASSEMBLY: LaneFamily ⇒ ∀m ≥ 5 ∃ dirty row ⇒ ¬EternallyShadowed ∀ m ≥ 5 ⇒ THE_REMAINING_CONTENT
   ⇒ the stamp. HFTAIL/omegaShadowTailF never appears in the chain.

## NEW LEAN STATEMENTS (file GSTShadowLadderRank.lean, namespace GSTShadowLadderRank; statements only)
```lean
def uRead (N i : ℕ) : ℕ := digit3 (N * lteCoeff i) i          -- digit i of N·u* (u_i ≡ u* mod 3^(i+1))
def domAnchor (n : ℕ) : ℕ × ℕ                                  -- (c,k), k = max v₃(n−c), c ∈ {0,1,4}
def ladderW (c k j : ℕ) : ℕ := (4^(c + 3^k*j) - 4^c) / 3^(k+1)
def rungRead (c k j ℓ : ℕ) : ℕ := (ladderW c k j / 3^((ℓ-1)*(k+1))) % 3^(k+1)
theorem ladderW_binomial (c k j : ℕ) : ladderW c k j =
    ∑ ℓ ∈ range (j+1), (if ℓ = 0 then 0 else 4^c * Nat.choose j ℓ * 3^((ℓ-1)*(k+1)) * (lteCoeff k)^ℓ)
-- 1. RUNG-1 PURITY (unconditional window; I14 LAW 2 with conditions removed):
theorem ladder_rung_one_purity (c k j : ℕ) (hc : c ∈ ({0,1,4} : Set ℕ))
    (hk : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) (i : ℕ) (hi : i ≤ k) :
    digit3 (4^(c + 3^k*j)) (k+1+i) = uRead (4^c * j) i
-- 2. LADDER WINDOWS exact:
theorem ladder_rung_window_exact (c k j ℓ : ℕ) (hc : c ∈ ({0,1,4} : Set ℕ))
    (hk : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i ≤ k) :
    digit3 (4^(c + 3^k*j)) (ℓ*(k+1) + i) = digit3 (rungRead c k j ℓ) i
-- 3. THE SCAN LAW (the fusion: tree kill rule = u*-scan; 2220/2220 certified):
theorem tree_kill_is_ustar_scan (L r : ℕ) (hr : r ∈ survivorClasses L)
    {c k : ℕ} (hA : domAnchor r = (c,k)) (hk : 4^c < 3^(k+1)) (hwin : k ≤ L ∧ L ≤ 2*k) :
    digit3 (4^r) (L+1) = uRead (4^c * ((r - c)/3^k)) (L - k)
-- 4. STRICT DUAL RANK (clean prefix grows per surviving level through the window) + 5. K FROZEN:
theorem clean_prefix_strict_growth (L r : ℕ) (hr : r ∈ survivorClasses L)
    {c k : ℕ} (hA : domAnchor r = (c,k)) (hk : 4^c < 3^(k+1)) (hwin : k ≤ L ∧ L ≤ 2*k) :
    ∀ i ≤ L - k, uRead (4^c * ((r - c)/3^k)) i ≠ 2
theorem anchor_frozen (L r : ℕ) (hr : r ∈ survivorClasses L) {c k c' : ℕ}
    (hA : domAnchor r = (c,k)) (hk : 2 ≤ k) (hA' : domAnchor r = (c',k')) : c' = c ∧ k' = k
-- 6. LADDER DICHOTOMY (drop = rung position; shadow = all-clean ladder):
theorem ladder_dichotomy (m : ℕ) (hm : 5 ≤ m) {c k : ℕ} (hA : domAnchor m = (c,k))
    (hk : 4^c < 3^(k+1)) : (∃ ℓ ρ, 1 ≤ ℓ ∧ ρ ≤ k ∧ digit3 (rungRead c k ((m-c)/3^k) ℓ) ρ = 2 ∧
      firstDirtyRow (4^m) = ℓ*(k+1) + ρ) ∨ (EternallyShadowed m ∧ ∀ ℓ i, i ≤ k → digit3 (rungRead c k ((m-c)/3^k) ℓ) i ≠ 2)
-- 7. THE LANE FAMILY + war equivalence:
def LadderLaneFamily : Prop :=
  ∀ c k j, c ∈ ({0,1,4} : Set ℕ) → 4^c < 3^(k+1) → j % 3 ≠ 0 → c + 3^k*j ∉ ({0,1,4} : Set ℕ) →
    ∃ ℓ i, 1 ≤ ℓ ∧ i ≤ k ∧ digit3 (rungRead c k j ℓ) i = 2
theorem war_of_lanes (h : LadderLaneFamily) : ∀ m, 5 ≤ m → ¬ EternallyShadowed m
theorem lanes_of_war (h : ∀ m, 5 ≤ m → ¬ EternallyShadowed m) : LadderLaneFamily
-- 8. ℓ=1 slice = the I14/u* lane; ℓ=2 slice = the γ₂-lane (explicit second-order object):
theorem rung_one_slice_is_ustar_lane (c k j : ℕ) (hc : c ∈ ({0,1,4} : Set ℕ))
    (hk : 4^c < 3^(k+1)) (hj : j % 3 ≠ 0) (i₀ : ℕ) (hi₀ : i₀ ≤ k)
    (hρ : uRead (4^c * j) i₀ = 2) : digit3 (rungRead c k j 1) i₀ = 2
  -- (u*-lane dirt at position ≤ k IS the rung-1 fire; deep-clean j escape to rung 2 = γ₂-lane:)
def gamma2 (c k j : ℕ) : ℕ := ((4^c * j * lteCoeff k) / 3^(k+1)
    + 4^c * Nat.choose j 2 * (lteCoeff k)^2) % 3^(k+1)
theorem rung_two_read_exact (c k j : ℕ) : rungRead c k j 2 = gamma2 c k j
theorem gamma2_lane : ∀ c k j, c ∈ ({0,1,4} : Set ℕ) → 4^c < 3^(k+1) → j % 3 ≠ 0 →
    (∀ i ≤ k, uRead (4^c * j) i ≠ 2) → c + 3^k*j ∉ ({0,1,4} : Set ℕ) →
    ∃ i ≤ k, digit3 (gamma2 c k j) i = 2        -- NEW secondary residual (census 94.4%)
-- 9. STAMP (HFTAIL bypassed in the chain):
theorem erdos_stamp_of_lanes (h : LadderLaneFamily) : ∀ n, 9 ≤ n → noTernaryTwo (2^n) = false
```

## BANKED LAWS USED (theorem → file)
- lteCoeff/pow4_three_power_lte_exact, lteCoeff_mod3_one, pow4_scaled_mod_next
  (GSTCanonicalTailLTE.lean:16,44,58) → u* stabilization, ladderW binomial, rung-1 purity.
- digit3 + descent/nextDescent ÷3 (GSTCanonicalSevenAxisBridge.lean:22,48) → slack countdown;
  carryWord_eq_stripQuotient (GSTCanonicalBoundaryRigidity.lean:29) + stripQuotient_succ_div4
  (GSTFinalPurePowerResidueTransplant.lean:72) + canonical_child_residue_exact (:188) → the
  horizontal ÷4 deviation/carry-word coordinate (anchor convergence); gstHandwrittenUChargeS +
  bad-prefix telescope (Scratch:410–433; cap 21; 7/8 law gpt56_first_navigation_gate_u_control,
  FirstGateControl:42) → twist-delay budget.
- survivorClasses/shadow_child_top/shadow_two_children (GSTShadowPerfectTree.lean:105,115) →
  scan law plumbing. EternallyShadowed/THE_REMAINING_CONTENT (GSTShadowGapReceipt.lean:105,122)
  → stamp. I14 laws 1–6 (swarm/I14-data.md) → the ℓ=1 lane + all receipts.

## REFUTATION SELF-AUDIT (7 graves)
1. Fixed-width windows: rung windows have width k+1 where k = the NODE's own anchor depth —
   unbounded across the family; the census bound (rung ≤ 3) is reported, NEVER assumed; the
   K_J immortality (perfect binary tree) is exactly why lanes are stated ∀(c,k,j).
2. Copied-roof cut: no cut, no guard anywhere; the ladder is per-m exact row arithmetic.
3. Signed/centered exponent: u* enters only via 4^(3^L) = 1+3^(L+1)·lteCoeff L (exact, positive).
4. Bounded lift tables: the deep-lift family (858, 1101, 3288, 7662, 33906, K_J J=8..12) is ALL
   in the (0,k=1) basin, drops 6..10 — ladder-dead; no bounded table claimed sufficient.
5. Families/telescopes ALONE: the lanes OUTPUT the per-exponent exit (drop(m) = ℓ*(k+1)+ρ* per m);
   the universal ∀j content is named as LaneFamily, not hidden.
6. Conclusion renamed: LaneFamily is per-(c,k,j) firing, equivalent to the war both directions
   (statement 7); its ℓ=1 slice is I14's already-named u*-lane (MahlerSharp shape), not a smuggle.
7. Dust/no-Cantorian: none; terminal observable is digit3 (4^m) p = 2 itself.

## NUMERIC RECEIPTS (scripts: swarm/i17_verify.py, i17_verify2.py; cross-checked vs I14 JSON)
- RUNG-1 PURITY: 6682/6682 rows exact (c ∈ {0,1,4}, k ∈ [deg(c),12], 3-free j ≤ 39, all i ≤ k).
- SCAN LAW: 504/504 pending digits on I14's stored tree (L ≤ 12) + 1716/1716 fresh walk
  (L = 13..16) = 2220/2220.
- STABILIZED CENSUS (k ∈ 5..9, 3-free j ≤ 250, 2505 cases): rung 1 fires 2434 (97.2%);
  the 71 deep-clean escapees (ρ > k): rung 2 fires 67/71 with the γ₂ formula exact 67/67,
  ρ₂ ≤ 5 ≤ k; rung 3 fires 4/71; rung ≥ 4: zero. Max drop = 4k+3 (≤ 3 octaves).
- ρ₂ is NOT k-uniform as one 3-adic (14/31 fixed-(c,j) families vary) — the γ₂-lane is a
  two-parameter family (j-quadratic + universal k-correction), exact via gamma2.
- DEEP-LIFT FAMILY: all (0,1)-basin, drops 6–10; grave #4's shadows are shallow-basin.
  I14 cross-receipts: drop law 2437/2437 valid; ρ growth c=0: 29@822643, c=1: 33@682309.

## WHAT REMAINS (exact minor calculations + the named residual)
1. Minor Lean: statements 1–6, 8 (binomial + lteCoeff stabilization + window arithmetic; each
   ≤ ~60 lines; every object is an explicit ℕ — no Z₃ anywhere, uRead sidesteps 3-adics).
2. Minor Lean: statement 7 (war_of_lanes/lanes_of_war assembly; paid-point leftovers by kernel).
3. THE NAMED RESIDUAL (not minor, honestly): LadderLaneFamily. Primary slice = I14's u*-lane
   (∀ 3-free N, N·u* not Cantor-clean; ρ unbounded ⇒ not a finite table; MahlerSharp shape).
   Secondary slice = the NEW γ₂-lane: ∀ valid deep-clean (c,k,j), gamma2 has dirt ≤ k (census
   94.4%); residual rung-3 slice: 4/71. Census: first three slices cover 100% of the
   stabilized zone; each slice is an independent 3-adic avoidance statement.
4. Assembly: lanes → war → THE_REMAINING_CONTENT → stamp (HFTAIL bypassed throughout).
