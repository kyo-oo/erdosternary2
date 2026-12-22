# I24 — THE CONSECUTIVE-QUIET LAW AS UNIVERSAL AMMUNITION (Wave I ideator)
Repo /home/z/erdosternary2 @5dba1ba. [PAID] banked Lean; [NEW-minor] div/mod assembly;
[PY] i24_verify.py / i24_verify2.py. Frame: I08's "no three consecutive quiet powers"
is the ×4 mirror's fundamental asymmetry — deployed on the least shadow's sides.

## THE IDEA
On a quiet no-adjacent word W the ×4 mirror is the TILE MAP digit₃(4W) p = d_p + d_{p−1}
(each isolated 1 becomes a "11" block one position up — I08's {0,11}*↔no-11 inverse
transducers, tile for tile). A clean W ≡ 1 mod 3 has d₀ = 1 and no-adjacency forces d₁ = 0,
so the image 4W ALWAYS contains the block 11 at (0,1): the mirror of a no-adjacent clean
word is clean but NEVER no-adjacent, so the SECOND mirror always fires — 16W fires at
digit 1, exactly, depth-free [PY: 20000 random words, 0 failures]. THE WALL: Q_m ∧ Q_{m+1}
⟹ m ≡ 0 (mod 3), 4^{m+1} ≡ 4, 4^{m+2} ≡ 7 (mod 9). Deployed on the least shadow m ≥ 8:
predecessor fires (minimality + Bridge-B iff); successors split: (A) adjacent pair in 4^m
⟹ 4^{m+1} fires at the TOP of the FIRST pair, all digits below it clean (mirror death,
LSB-up); (B) 4^m no-adjacent ⟹ 4^{m+1} clean — a quiet PAIR — m ≡ 0 mod 3, 4^{m+2} fires
at digit 1, and m is pinned into a 21-class FIBONACCI subtree of the 128-class table [PY].
The Bridge-B death on 4^m itself (state 3 at p*, state 1 above, d_{p*} = 0, d_{p*+1} = 1,
even runs above, odd run into p*+1, topmost 2 of 4^{m−1} at p*−1 [PY: 2921 random quiet
words]; recurs at m + k·3^{p*−1}) completes the joint system; the product D₄ × run-parity
× 128-class over the exponent trits is the finite unsat object.

## WHY IT KILLS
1. no_three_consecutive_quiet NOW, two independent assemblies: (i) I08's S5+S7+S8a;
   (ii) the WALL route W3+W2+row-zero — no pumping; holds at m = 0 too (4² = 16 fires
   at digit 1 [PY]). quiet_pair_wall pins every quiet pair: m ≡ 0 mod 3, second
   successor firing localized at digit 1 — the PAIR is constrained for free.
2. THE DICHOTOMY (least_shadow_fire_interval): least shadow m ⟹ 8 ≤ m ∧ m−1 fires ∧
   ¬passAccepted(4^m) ∧ (A: m+1 fires at the first pair's top ∨ B: no-adjacent pair).
3. Case B quantified: the no-adjacent survivor tree has |T_k| = F_{k+1} (Fibonacci) [PY
   k ≤ 12: 1,2,3,5,8,13,21,34,55,89,144,233] vs |S_k| = 2^k — 21 of 128 classes at
   level 7, ALL ≡ 0 mod 3. Case B ⟺ repaired S9 — the pumping target on a 6×
   smaller, 0.44-dimensional object.
4. Case A: even runs above p* + odd run into p*+1 + first adjacent pair (positions exact)
   + 128-class — the product automaton reads the exponent trits (digit p of 4^m = digit
   p of 4^{m mod 3^{p−1}}), eventually-zero; the walk is I08's T* with W8/W9 start
   conditions.
5. REPAIRS TO I08 (swarm service, PY-caught): S8a literally FALSE at X = 1 (quiet,
   accepted, no-adj) — add h4 : X % 4 = 0; S9 literally FALSE at m = 2 (passAccepted 16
   holds; also m = 5) — add the Quiet hypothesis. Repaired S9 ⟺ no adjacent quiet pair
   beyond (0,1) ⟺ Case-B kill. Skeleton uses repaired forms throughout.

## NEW LEAN STATEMENTS (skeleton `I24ConsecutiveQuiet.lean`, statements only)
```lean
import GSTCanonicalSevenAxisBridge   -- digit3 carry4 digit3_mul_four_exact (PAID cells)
import GSTShadowExhibited            -- EternallyShadowed shadow_below_eight
import GSTShadowPerfectTree          -- survivor7 survivorTable7 level_seven_reach
namespace I24ConsecutiveQuiet
open GSTCanonicalSevenAxisBridge (digit3) GSTShadowExhibited (EternallyShadowed) GSTShadowPerfectTree (survivor7)
def Quiet (X : Nat) : Prop := ∀ p, digit3 X p ≤ 1
def NoAdjOnes (X : Nat) : Prop := ∀ p, ¬ (digit3 X p = 1 ∧ digit3 X (p+1) = 1)
def passState (X p : Nat) : Nat := (X / 3^p) % 4
def passAccepted (X : Nat) : Prop := ∀ p, passState X p ≤ 1
-- W1 THE MIRROR-TILE MAP [NEW-minor: 4X = Σ d_p(3^p + 3^{p+1}), disjoint supports]
theorem mirror_tile_digits (X : Nat) (hQ : Quiet X) (hN : NoAdjOnes X) : Quiet (4 * X) ∧
    ∀ p, digit3 (4 * X) p = digit3 X p + (if p = 0 then 0 else digit3 X (p - 1))
-- W2 THE MIRROR WALL: clean + no-adjacent + 1 mod 3 ⇒ the double mirror fires at digit 1
theorem mirror_wall (X : Nat) (hQ : Quiet X) (hN : NoAdjOnes X) (h1 : X % 3 = 1) :
    Quiet (4 * X) ∧ digit3 (4 * X) 0 = 1 ∧ digit3 (4 * X) 1 = 1 ∧ digit3 (16 * X) 1 = 2
-- W3 I08-S7: mirror law (banked toolkit; mirror cell = digit3_mul_four_exact)
theorem mirror_quiet_iff_no_adjacent (X : Nat) (hQ : Quiet X) :
    Quiet (4 * X) ↔ NoAdjOnes X
-- W4 THE CONSECUTIVE-QUIET LAW (I08-S8b; wall route: W3+W2+row-zero; also S5+S7+W6)
theorem no_three_consecutive_quiet (m : Nat) (h0 : Quiet (4^m)) (h1 : Quiet (4^(m+1))) :
    ¬ Quiet (4^(m+2))
-- W5 THE PAIR WALL: every quiet pair is pinned and its second successor localized
theorem quiet_pair_wall (m : Nat) (h0 : Quiet (4^m)) (h1 : Quiet (4^(m+1))) :
    (4^m) % 9 = 1 ∧ m % 3 = 0 ∧ digit3 (4^(m+2)) 1 = 2
-- W6 S8a REPAIRED (I08's literal form false at X = 1; needs the divisibility boundary)
theorem quiet_pass_intersection_zero (X : Nat) (h4 : X % 4 = 0)
    (hQ : Quiet X) (hA : passAccepted X) (hN : NoAdjOnes X) : X = 0
-- W7 S9 REPAIRED (I08's literal form false at m = 2, 5): no adjacent quiet pair beyond
--   (0,1). THE PUMPING TARGET = Case-B kill on the 21-class Fibonacci subtree.
theorem quiet_pass_no_eventually_zero_cycle :
    ∀ m : Nat, 2 ≤ m → Quiet (4^m) → ¬ passAccepted (4^m)
-- W8 DEATH STRUCTURE (I08-S12 sharpened: run language + topmost-2 localization)
theorem least_shadow_death_structure (m : Nat) (hm : 5 ≤ m) (hE : EternallyShadowed m)
    (hmin : ∀ k, 5 ≤ k → k < m → ¬ EternallyShadowed k) :
    ∃ p : Nat, 1 ≤ p ∧ passState (4^m) p = 3 ∧ (∀ q, p < q → passState (4^m) q ≤ 1)
      ∧ passState (4^m) (p+1) = 1 ∧ digit3 (4^m) p = 0 ∧ digit3 (4^m) (p+1) = 1
      ∧ (∀ i j, p + 2 ≤ i → i ≤ j ∧ digit3 (4^m) (i-1) = 0 ∧ digit3 (4^m) (j+1) = 0
            → (∀ r, i ≤ r → r ≤ j → digit3 (4^m) r = 1) → 2 ∣ (j - i + 1))
      ∧ (∃ j, p + 1 ≤ j ∧ (∀ r, p + 1 ≤ r → r ≤ j → digit3 (4^m) r = 1)
            ∧ digit3 (4^m) (j+1) = 0 ∧ ¬ 2 ∣ (j - p))
      ∧ digit3 (4^(m-1)) (p-1) = 2 ∧ (∀ q, p - 1 < q → digit3 (4^(m-1)) q ≤ 1)
-- W9 THE FIRE INTERVAL: the least shadow's full neighborhood, exactly localized
theorem least_shadow_fire_interval (m : Nat) (hm : 5 ≤ m) (hE : EternallyShadowed m)
    (hmin : ∀ k, 5 ≤ k → k < m → ¬ EternallyShadowed k) :
    8 ≤ m ∧ ¬ Quiet (4^(m-1)) ∧ ¬ passAccepted (4^m) ∧
      ( (∃ a, digit3 (4^m) a = 1 ∧ digit3 (4^m) (a+1) = 1
            ∧ digit3 (4^(m+1)) (a+1) = 2 ∧ ∀ q, q ≤ a → digit3 (4^(m+1)) q ≤ 1)
      ∨ (NoAdjOnes (4^m) ∧ Quiet (4^(m+1)) ∧ m % 3 = 0 ∧ digit3 (4^(m+2)) 1 = 2) )
-- W10 THE CASE-B CLASS CUT: 21-class Fibonacci subtree of the 128-class table [PY]
def pairClasses7 : List Nat :=
  [0, 12, 93, 120, 324, 522, 594, 729, 822, 837, 849, 927, 972, 1092, 1227,
   1251, 1656, 1782, 1899, 1956, 2052]
theorem pair_classes7_receipt : ∀ r : Nat, r < 2187 →
    (survivor7 r = true ∧
        ∀ p, p < 7 → ¬ (digit3 (4^r) p = 1 ∧ digit3 (4^r) (p+1) = 1)) ↔ r ∈ pairClasses7
theorem least_shadow_caseB_pin (m : Nat) (hm : 5 ≤ m) (hE : EternallyShadowed m)
    (hN : NoAdjOnes (4^m)) : m % 2187 ∈ pairClasses7
-- W11 THE PINCER TARGET: joint system unsat for m ≥ 5. Assembly: W9 + W10-pin + W7
--   (Case B) + the Case-A product walk (D₄ × run-parity × 128-class, eventually-zero,
--   start conditions W8/W9) ⇒ crown_of_shadow_set.
theorem least_shadow_pincer_unsat : ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m
end I24ConsecutiveQuiet
```

## BANKED LAWS USED
- digit3_mul_four_exact / carry4_forward_exact / canonical_cell_exact
  (GSTCanonicalSevenAxisBridge.lean:67/:52/:85) — the mirror cell: W1, W2, W3, W9-A.
- Bridge B (ASTRA_HFTAIL_BYPASS_PLAN.md §2): division cell, 0/11 tiling, even-run iff —
  W8, W9 division side; I08 S5 (pass_accept_iff_quiet_quotient), S12 as [NEW-minor].
- GSTShadowExhibited.lean: EternallyShadowed, shadow_below_eight (⇒ m ≥ 8),
  eternally_shadowed_iff_bounded_window (ES ↔ Quiet), shadow_survivor_seven (128 pin),
  crown_of_shadow_set (final assembly); GSTShadowPerfectTree.lean: survivor7 /
  survivorTable7 / level_seven_reach (W10 receipt).
- GSTShadowGap: pow4_mod_window_class + digit3_mod_window — window transport: W10-pin,
  the exponent-trit reading of the product walk.
- pow4_three_power_lte_exact (GSTCanonicalTailLTE.lean:16): ord_{3^p}(4) = 3^{p−1} — W5
  (m % 3 = 0) and the death-pumping period 3^{p*−1}.
- CarryWordScratch.lean toolkit (div/mod + 4×3 cell tables) — all [NEW-minor] proofs.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: the wall is a mod-9 identity (depth-free, whole-word); the 21-class
   cut is a PIN via the all-levels element law, not coverage; no kill claimed at width 7.
2. Copied-roof cut: no cut, no copy — mirror and division read the actual word of the
   actual power; the tile map is exact digit arithmetic at the true roof.
3. Signed/centered exponent: only literal 4^{m±1}, 4^{m±2}; no inversions, no quotients.
4. Bounded lift tables: the pair-kill fires at digit 1 — the 2-trap made mandatory and
   SHALLOW (depth 1), the opposite of a deep-lift delay; the walk depth is the stabilized
   zone, declared as target, not a bounded table.
5. Classification alone: the kills are rejections — no-triple, pair pinning, first-fire
   localization (all proved-assembly) + a computed receipt (128 → 21); the Fibonacci
   count measures the target, never claims coverage.
6. Conclusion renamed: W7 is strictly weaker than the conjecture (m = 4 is quiet with
   both neighbors firing — no pair, still a shadow); W11 is assembled from two declared
   finite checks, neither assumed. 7. Dust/no-Cantorian: none — every object is literal
   digit/carry arithmetic on 4^m.

## WHAT REMAINS
(i) Prove W1–W6, W8, W9, W10-pin by assembly (cell laws + mod-9 + window transport +
    paid tables; every clause [PY]-verified incl. the paid points 1, 4, 256).
(ii) W7 (repaired S9 = Case-B kill): the eventually-zero exponent walk on the 21-class
     Fibonacci subtree; same finite object as I08's T* zero-tail check, 6× smaller; kill
     each surviving cycle by W6 (S8a repaired) at the cycle period + bottom-third squeeze.
(iii) Case-A kill: the D₄ × run-parity × 128-class product walk over exponent trits with
      W8/W9 start conditions, at the stabilized depth (Seam Law 6). If a surviving cycle
      family is found, the route dies honestly; report the family.
(iv) W9 + (ii) + (iii) ⇒ W11 ⇒ crown_of_shadow_set ⇒ comparator; HFTAIL never enters.
