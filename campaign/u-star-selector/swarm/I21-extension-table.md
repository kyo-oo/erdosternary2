# I21 — THE STABILIZED EXTENSION TABLE AS THE SELECTOR (Wave I, relaunch)

## THE IDEA (one paragraph)
Every m ≥ 5 strips against a paid point: m = c + 3^k·j, c ∈ {0,1,4}, k = v₃(m−c) ≥ deg(c) =
{0:0, 1:1, 4:5} (⟺ 4^c < 3^{k+1}; every m ≥ 5 admits one — verified 5..20000). Carry-free strip:
4^m = 4^c + 3^{k+1}·T with 0 < 4^c < 3^{k+1}, so **every row ≥ k+1 of 4^m is a digit of
T = (4^m−4^c)/3^{k+1}** — m is an eternal shadow ⟺ T is a Cantor-clean integer. The verified
NEW LAW (**exp-tower identity, 1245/1245 exact**): T = 4^c·Σ_{r≥1} 3^{(r−1)(k+1)}·(j·u*)^r/r!
at every precision — 4^{3^L} = exp(3^{L+1}·u*), so ALL k-dependence sits in the powers
3^{(r−1)(k+1)}: **the tower coefficients 4^c·(ju*)^r/r! are k-INDEPENDENT 3-adics** — D1
promoted to a full coefficient tower. Block 1 (rows 0..k) is a CLEAN READ of j·V_c, V_c =
4^c·u* (sharp window k+1 — 1026/1026, row k+1 differs 1021/1026); blocks r ≥ 2 read
4^c(ju*)^r/r! on interlocking windows. THE SELECTOR: the war ⟺ "every tower (c,j,k) fires a
digit 2 inside some block window" — block 1 = the u*-lane (I19: no integer multiple of u* is
Cantor-clean); blocks ≥ 2 = the power-lane on ONE 3-adic W = ju*; the 2-adic sieve on j = the
transported clean tree (j mod 3^{k+1} ∈ V_c⁻¹·cleanList, exactly 2^{k+1} classes) + the
subset-sum overdetermination 2^{2m}−4^c = 3^{k+1}Σ_{i∈S}3^i.

## WHY IT KILLS (exact reduction)
1. KERNEL (banked, 3 lines): child_digit_shift — digit_{L+1}(4^{r+t·3^L}) = (d_L+t) mod 3 —
   exactly one t dies: t* = (2−d_L) mod 3. Re-proves shadow_count_exact structurally: the
   survivor tree is a perfect binary automaton; no window collapses it (I14 LAW 1).
2. STRIP (fresh 400/400): m = c+3^k·j valid ⟹ 4^m ≡ 4^c (mod 3^{k+1}) and 4^c < 3^{k+1} ⟹
   digit_{k+1+i}(4^m) = digit_i(T) for ALL i: **EternallyShadowed m ⟺ CantorClean T.**
3. BLOCK 1 (the D1 read): T ≡ j·V_c (mod 3^{k+1}) [exp-tower r=1; also I14's perturbation law
   (4^{r+3^L}−4^r)/3^{L+1} ≡ w·u* mod 729, w = 4^r mod 729 — 524,160+15,000 checks]: digit_i(j·V_c) =
   2 with i ≤ k exhibits digit_{k+1+i}(4^m) = 2, i.e. drop(m) = k+1+ρ(c,j) — verified
   2437/2437 (I14) + fresh 2730/2730 at k ≤ 59.
4. BLOCKS ≥ 2: the 2-term sum 4^c[ju* + 3^{k+1}j²u*²/2] is exact mod 3^{2k+2}; its first dirty
   digit ≤ 2k+1 kills m (224 of the 559 block-1 survivors die here; blocks ≤ 2 cover 2661/2996 of
   5..3000; max block index 14 at k=0, ≤ 4 for k ≥ 2, ≤ 2 for k ≥ 5). The full tower is an
   IDENTITY — it always predicts drop(m) exactly; the residual is the universal "some block
   fires", NOT a table: ρ is unbounded (I14: ρ ~ log_{3/2} J).
5. ASSEMBLY: shadow m ≥ 5 ⟹ (c,k,j) valid ∧ T ∈ Cantor set ⟹ the u*-multiple n = 4^c·j is
   Cantor-clean through row k (the v₃-budget) ∧ every tower block clean. U*-lane (I19) kills
   every (c,j,k) with k ≥ ρ(n); survivors (k < ρ(n)) die in blocks ≥ 2 (cores unit·(ju*)^r/r!,
   powers of ONE 3-adic W = ju*): **the war = "no u*-multiple has an all-clean power-trajectory
   exp-window"** — the MahlerSharp shape, same-core premise now CONCRETE (I19). ALTERNATIVE
   FINISHER (2-adic): j in the transported clean tree V_c⁻¹·cleanList(k+1) (2^{k+1} of 3^{k+1}
   classes — exact count verified) AND 2^{2m}−4^c = 3^{k+1}·Σ_{i∈S}3^i, |S| ≤ 1.262m−k−1.

## NEW LEAN STATEMENTS (file GSTExtensionSelector.lean, statements only)
```lean
namespace GSTExtensionSelector
open GSTShadowGap GSTShadowPerfectTree GSTFourPowerDirectResidue
def lteCoeffU (L : Nat) : Nat := (4^(3^L) - 1) / 3^(L+1)          -- = banked lteCoeff L
def uStar (s : Nat) : Nat := lteCoeffU (s-1) % 3^s                 -- u* to precision s (s ≥ 1)
def v3N (x : Nat) : Nat := if 3 ∣ x then 1 + v3N (x/3) else 0
def stripThrees (x : Nat) : Nat := if 3 ∣ x then stripThrees (x/3) else x
def modInv (x B : Nat) : Nat := ((x : ZMod (3^B))⁻¹ : ZMod (3^B)).val
def rho (c j s : Nat) : Nat := (List.range s).find? (fun i => digit3 (j * 4^c * uStar s) i = 2) |>.getD s
def towerCore (c j r B : Nat) : Nat :=                             -- unit core 4^c (j u*)^r / r!
  ((4^c * (j * uStar B)^r : ZMod (3^B)) * (stripThrees r ! : ZMod (3^B))⁻¹ : ZMod (3^B)).val
def towerSum (c k j R B : Nat) : Nat :=                            -- R-block truncated tower
  (List.range (R+1)).foldl (fun acc r => if r = 0 then acc else
    acc + 3^((r-1)*(k+1) - v3N r !) * towerCore c j r B) 0 % 3^B
-- §0 STABILIZED UNIT (I14 Law 6 / SEAM Law 6; u_L ≡ u* mod 3^{L+1})
theorem u_star_coherent (s L : Nat) (hs : 1 ≤ s) (hL : s - 1 ≤ L) : lteCoeffU L % 3^s = uStar s
/-- §1 THE BANKED 3-LINE KERNEL WIN: 4^(t·3^L) ≡ 1+t·3^(L+1) [MOD 3^(L+2)], 4^r ≡ 1 [MOD 3]; kill t* = (2−d_L)%3. -/
theorem child_digit_shift (L r t : Nat) (ht : t < 3) :
    digit3 (4^(r + t*3^L)) (L+1) = (digit3 (4^r) (L+1) + t) % 3
theorem child_kill_rule (L r : Nat) (hclean : ∀ p, p < L+1 → digit3 (4^r) p ≠ 2) (t : Nat) :
    (∀ p, p < L+2 → digit3 (4^(r + t*3^L)) p ≠ 2) ↔ t ≠ (2 - digit3 (4^r) (L+1)) % 3
theorem survivor_count_structural (L : Nat) :                       -- shadow_count_exact re-proof
    ∃ S : List Nat, S.length = 2^L ∧ S.Nodup ∧ (∀ r ∈ S, r < 3^L ∧ ∀ p < L+1, digit3 (4^r) p ≠ 2)
      ∧ (∀ r < 3^L, (∀ p < L+1, digit3 (4^r) p ≠ 2) → r ∈ S)
-- §2 CARRY-FREE STRIP (verified 400/400): rows ≥ k+1 of 4^m = digits of T
theorem strip_exact (c k j : Nat) (hc : c ∈ ({0,1,4} : Set Nat)) (hk : 4^c < 3^(k+1))
    (hm : 5 ≤ c + 3^k*j) (m := c + 3^k*j) (T := (4^m - 4^c)/3^(k+1)) :
    4^m = 4^c + 3^(k+1)*T ∧ ∀ i, digit3 (4^m) (k+1+i) = digit3 T i ∧
      (EternallyShadowed m ↔ (∀ p, digit3 T p ≠ 2))
/-- §3 CLOSED-FORM DROP; sharp window k+1 (block 2 starts at row k+1). -/
theorem drop_closed_form (c k j s : Nat) (hc : c ∈ ({0,1,4} : Set Nat)) (hk : 4^c < 3^(k+1))
    (hj : j % 3 ≠ 0) (hs : k + 2 ≤ s) (m := c + 3^k*j) (r := rho c j s) (hr : r ≤ k) :
    firstDirtyRowGT (4^m) k = k + 1 + r ∧ digit3 (4^m) (k+1+r) = 2   -- ¬EternallyShadowed, witness row
/-- §4 THE EXP-TOWER (NEW; verified 1245/1245): k-INDEPENDENT coefficients. -/
theorem exp_tower_exact (c k j R B : Nat) (hc : c ∈ ({0,1,4} : Set Nat)) (hk : 4^c < 3^(k+1))
    (hj : j % 3 ≠ 0) (hR : R*(k+1) ≤ B) (m := c + 3^k*j) :
    ((4^m - 4^c)/3^(k+1)) % 3^B = towerSum c k j R B
/-- §5 THE EXTENSION TABLE D1 (I14: 524,160 checks) + absorbing window. -/
theorem extension_table_D1 (L r t : Nat) (hL : 5 ≤ L) (ht : t < 3) :
    (4^(r + t*3^L) - 4^r)/3^(L+1) % 729 = (t * ((4^r % 729) * uStar 6)) % 729
theorem window_absorbing (L r t : Nat) (hL : 5 ≤ L) : 4^(r + t*3^L) % 729 = 4^r % 729
/-- §6 ASSEMBLY: shadow ⟺ tower-clean; the u*-condition on ONE integer j. -/
theorem shadow_iff_exp_tower (c k j : Nat) (hc : c ∈ ({0,1,4} : Set Nat)) (hk : 4^c < 3^(k+1))
    (hj : j % 3 ≠ 0) (m := c + 3^k*j) (hm : 5 ≤ m) :
    EternallyShadowed m ↔ ∀ B, ∀ i < B, digit3 (towerSum c k j ((B-1)/(k+1)+1) B) i ≠ 2
theorem shadow_iff_ustar_multiple (m : Nat) (hm : 5 ≤ m) (hshadow : EternallyShadowed m) :
    ∃ c j k, c ∈ ({0,1,4} : Set Nat) ∧ j % 3 ≠ 0 ∧ m = c + 3^k*j ∧ 4^c < 3^(k+1) ∧
      ∀ i ≤ k, digit3 (j * 4^c * uStar (k+2)) i ≠ 2 ∧               -- block-1: u*-budget window
      ∀ B, ∀ i < B, digit3 (((4^m - 4^c)/3^(k+1)) % 3^B) i ≠ 2       -- full tower = T clean
theorem ustar_sieve_tree (c K : Nat) (hK : 1 ≤ K) :   -- §7 SIEVE: j in the transported clean tree; census 2^K
    (List.range (3^K)).filter (fun n => ∀ i < K, digit3 (n * 4^c * uStar K) i ≠ 2) |>.length = 2^K
theorem shadow_j_sieve (m c k j : Nat) (hshadow : EternallyShadowed m) (hm : m = c + 3^k*j)
    (hvalid : 4^c < 3^(k+1)) :
    ∃ z ∈ cleanList (k+1), j % 3^(k+1) = (z * modInv (4^c * uStar (k+1)) (k+1)) % 3^(k+1)
theorem clean_subset_sum (m c k j : Nat) (hshadow : EternallyShadowed m) (hm : m = c + 3^k*j)
    (hvalid : 4^c < 3^(k+1)) (T := (4^m - 4^c)/3^(k+1)) :
    ∃ S : List Nat, S.Sublist (List.range (Nat.log 3 T + 1)) ∧
      2^(2*m) - 4^c = 3^(k+1) * (S.map (3^·)).sum
/-- §8 SELECTOR: squeeze (shadow ⟹ a u*-multiple clean through row ⌊log₃ m⌋) + socket (every tower fires ⟹ the war; no HFTAIL). -/
theorem shadow_needs_long_clean_ustar_multiple (m : Nat) (hm : 5 ≤ m)
    (hshadow : EternallyShadowed m) :
    ∃ n : Nat, 1 ≤ n ∧ n ≤ 256*m ∧ ∀ i ≤ Nat.log 3 m, digit3 (n * uStar (Nat.log 3 m + 2)) i ≠ 2
theorem extension_selector_assembly
    (hfire : ∀ c j k, c ∈ ({0,1,4} : Set Nat) → 4^c < 3^(k+1) → j % 3 ≠ 0 → 5 ≤ c + 3^k*j →
      ∃ R i, 0 < R ∧ R*(k+1) ≤ 2*(c + 3^k*j) + 2 ∧ i < R*(k+1) ∧
        digit3 (towerSum c k j R (R*(k+1))) i = 2) :
    ∀ m, 5 ≤ m → ¬ EternallyShadowed m
```

## BANKED LAWS USED (theorem → file)
- pow4_exponent_trit_lift_digit / shadow_child_top (GSTShadowPerfectTree.lean:105) → §1;
  shadow_child_rows (:92), shadow_two_children (:115), level_seven_reach (:421).
- pow4_mod_window_class + digit3_mod_window + shadow_count_exact (GSTShadowGap.lean:105/:80/:512)
  → strip_exact, survivor_count_structural, sieve transport; cleanList → sieve tree;
  GSTShadowExhibited (paid 0,1,4 clean) → strip base.
- lteCoeff (GSTCanonicalTailLTE.lean:16) + lteCoeff_step_mod (GSTNavigationUnitTail.lean:36) +
  c_mod243_stable (ErdosTernary2.lean:3086) → u_star_coherent (Law 6, I14-verified L ≤ 50).
- EternallyShadowed + THE_REMAINING_CONTENT (GSTShadowGapReceipt.lean:105/:122) → the socket
  (extension_selector_assembly ⟹ comparator stamp; HFTAIL never assumed). I14 (swarm/
  I14-data.md LAWS 1–4 + JSON): D1, spine tail 285/285, ρ-growth, drop-law 2437/2437 —
  two-method verified; I16 lane-4 subset-sum margin → clean_subset_sum.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: NO table is claimed as the kill — the tower is an identity with
   k-INDEPENDENT coefficients and the selector is per-(c,j,k) with UNBOUNDED block count (max
   index 14 in 5..3000, at k=0); the K_J-family survives every FIXED block count exactly as it
   survives every fixed window. The universal is honestly residual (§8 hfire).
2–3. Copied-roof cut / guard; signed exponent: omegaShadowTailF and HFTAIL appear nowhere; the assembly is a direct per-m equivalence (strip_exact), no guard cut; u* enters only via 4^(3^L) = 1 + 3^(L+1)·lteCoeff L — exact integers, no negative representatives.
4. Bounded lift tables: D1 is used ONLY as the r=1 face of the exact identity; no bounded Navigation lift is assumed; block count in the selector is unbounded.
5. Infinite families/telescopes ALONE: the tower classifies every m individually (drop_closed_form outputs the witness row per m); no survivor family = coverage.
6. Conclusion renamed: the residual IS named — "every u*-multiple power-trajectory exp-window fires" (hfire): block-1 = I19's no-u*-multiple-in-C, blocks ≥ 2 = power lane. Socket hypotheses, never assumed.
7. Dust/no-Cantorian wrappers: none; the Cantor set enters only as the digit condition on T.

## WHAT REMAINS (exact minor calculations + assembly)
1. LAND NOW (minor): u_star_coherent (lteCoeff ladder induction; I14 verified L ≤ 50),
   child_kill_rule + survivor_count_structural (3 lines + list plumbing), strip_exact, and
   window_absorbing (4^(3^L) ≡ 1 mod 729 for L ≥ 5) — all one-division digit shifts.
2. LAND NOW (one real lemma): exp_tower_exact — the 3-adic exp identity: the 3-line binomial
   u_{L+1} = u_L + 3^{L+1}u_L² + 3^{2L+1}u_L³, then term induction (u_k = Σ_r 3^{(r−1)(k+1)}
   u*^r/r!; verified δ_k = u*²/2 + 3^k·u*³/2 + O(3^{k+1})); or cite MahlerSharp log/exp. ~1 page.
3. drop_closed_form: strip + block-1 read + sharpness (verified 2437+2730; the carry-free
   addition 4^c + 3^{k+1}T is the whole proof).
4. THE RESIDUAL WAR (named, two routes): (a) u*-lane (I19): ∀n ≥ 1, n·u* ∉ Cantor set, with a
   growth bound ρ(n) ≤ (1−ε)·log₃ n sufficing (n ≤ 256m, budget k ≤ log₃ m — the squeeze);
   kills all (c,j,k) with k ≥ ρ(4^c·j); blocks ≥ 2 then fire for k < ρ (224/559 die in block 2
   in 5..3000; iterate lanes). (b) 2-adic: shadow_j_sieve × subset-sum overdetermination on
   2^{2m}−4^c = 3^{k+1}Σ_S 3^i. Extend the block-index histogram to 5..10⁶ (≤2 covers 88.8%).
   Assembly: extension_selector_assembly ⟹ THE_REMAINING_CONTENT ⟹ comparator stamp.
