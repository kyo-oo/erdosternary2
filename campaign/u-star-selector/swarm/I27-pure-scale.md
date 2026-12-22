# I27 — THE PURE-SCALE BASE LEMMA: lteCoeff ≡ 7 (mod 9) AND THE NEAR-CUT BAND = DIGITS OF log(4)/3

## THE IDEA
Every pure-scale landing sheet of the genealogy descent is non-quiet FOR FREE, and the reason is
spectral: by LTE, 4^(3^S) = 1 + 3^(S+1)·u_S with u_S = lteCoeff S, so the ternary rows S+1, S+2, S+3, …
of 4^(3^S) are LITERALLY the digits of u_S (the 1 sits at row 0, rows 1..S are 0 — no carries). The
cube-lift recursion u_{S+1} = u_S + 3^(S+1)·u_S² + 3^(2S+1)·u_S³ freezes u_S mod 9 at u_1 = 7
(= 1 + 3·2): row S+1 = 1 (clean), row S+2 = 2 (FIRES). Square sheet: 4^(2·3^S) = 1 + 3^(S+1)(2u_S +
3^(S+1)u_S²), so row S+1 = 2u_S mod 3 = 2 (FIRES one row lower). Deeper: u_S converges 3-adically
(v₃(u_{S+1}−u_S) = S+1) to the 3-adic number log(4)/3 = log(64)/9, whose digit word is
[1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0,0,…] (≡ 178 mod 243 — banked as lteCoeff_mod243):
so every S ≥ 4 carries a SECOND pinned 2 at row S+5 (digits [1,2,1,0,2] = rows S+1..S+5), and the
whole near-cut band of the pure-scale family is ONE fixed 3-adic word — Seam Law 6 incarnate, with
the word explicitly = digits of log(4)/3. The base lemma I13 proposed is not merely true: it is
ALREADY PAID (GSTTowerFire.three_pow_fires / two_mul_three_pow_fires prove the fire rows;
omega_lteCoeff_mod9 / c_mod9 prove the mod-9 pin), and its two-sided exact-first form is a 3-line
corollary of GSTCanonicalTailLTE alone. THE TERMINAL ANCHOR OF THE GENEALOGY COSTS ZERO.

## THE 3-LINE PROOF (exact)
Line 1 (LTE, banked pow4_three_power_lte_exact): 4^(3^S) = 1 + 3^(S+1)·u_S, u_S = lteCoeff S.
Hence digit 0 = 1, rows 1..S = 0, and for ALL k: row(S+1+k) of 4^(3^S) = digit k of u_S.
Line 2 (cube lift, banked shape lteCoeff_step_eq/lteCoeff_mod3_one): u_{S+1} = u_S + 3^(S+1)u_S² +
3^(2S+1)u_S³; for S ≥ 1, 9 | 3^(S+1) and 9 | 3^(2S+1), so u_S ≡ u_1 = (4³−1)/9 = 7 (mod 9) ∀S ≥ 1.
Line 3 (digit read): 7 = 1 + 3·2 ⇒ row S+1 = u_S mod 3 = 1 (clean), row S+2 = (u_S/3) mod 3 = 2 —
FIRST 2 at exactly row S+2. Square: row S+1 of 4^(2·3^S) = (2u_S + 3^(S+1)u_S²) mod 3 = 2·1+0 = 2 —
FIRST 2 at exactly row S+1. ∎ (Lean: each line ≤10 lines on GSTCanonicalTailLTE; fire rows already
literally proven: GSTTowerFire.three_pow_fires, two_mul_three_pow_fires — the latter ∀n incl. n=0:
16 = 121₃, so unit-2 sheets fire even at S = 0; the only clean pure scale is m = 1: 4 = 11₃.)

## WHY IT KILLS — THE FULL CASE-SPLIT COVERAGE TABLE (m ≥ 5; s = v₃(m), u = m/3^s, 3 ∤ u)
| # | class | mechanism (witnessed 2 at) | banked? |
|---|-------|------------------------------|---------|
| 1 | m mod 9 ∈ {2,5,6,7,8} | mod-27 audit: 4^m mod 27 ∈ {16,25,19,22,7} (ord(4)≡9), a 2 in rows 0..2 | trivial + digit3_mod_window |
| 2 | s ≥ 1, u = 1 | PURE SCALE: first 2 at row s+2 | GSTTowerFire + 3-line proof |
| 3 | s ≥ 1, u = 2 | PURE SCALE: first 2 at row s+1 | two_mul_three_pow_fires |
| 4 | s ≥ 1, u ≡ 1 (mod 9), u > 1 | tower-axis level one: 2 at row s+2 | tower_axis_level_one |
| 5 | s ≥ 1, u ≡ 5 (mod 9) | omega level two (7u ≡ 8 mod 9): 2 at row s+2 | omega_level2_digit_two |
| 6 | s ≥ 1, u ≡ 2,4,7,8 (mod 9) | DESCENT: r = u mod 3 ∈ {1,2}, m′ = m − r·3^s; 3 | m′, 3 ≤ m′ < m; re-classify | Bridge-B five-of-nine (LOAD-BEARING, = I13 #3) |
| 7 | s = 0, m ≡ 1 (mod 9), m ≥ 10 | root descent (r = 1): m′ = m−1 ≡ 0 (mod 9), scale jumps s′ ≥ 2 | same cells |
| 8 | s = 0, m ≡ 4 (mod 9), m ≥ 13 | root descent (r = 1): m′ = m−1 ≡ 3 (mod 9) | same; m = 4 = the PAID shadow whose only child (m′ = 3, unit 1, non-head) is correctly UNCERTIFIED — the 256/64 trap is the escape, exactly as I13 said |
Backstop: guard normalization (s ≥ 1, non-head u ⇒ non-quiet) — redundant given #4–#6 but banked.
Receipts (exact big-int/modular python, i27_verify.py, ALL PASSED): (B1) u_S mod 9 = 7, S = 1..40;
(B2/B3) first-2 rows exactly S+2 / S+1 with clean-below, S = 1..40 (modular-exact) + FULL digit
arrays S = 0..10; (B4) band = digits of u_S, w_S = 2u_S + 3^(S+1)u_S²; (B5) v₃(u_{S+1}−u_S) = S+1,
u_S mod 3^j constant for S ≥ j−1, u_S ≡ 178 (mod 243) for S ≥ 4 ⇒ second pin row S+5 = 2;
(B6) u_S ≡ log(4)/3 (mod 3^25) for S ≥ 24 — the stabilized band word identified; (B7) mod-27 kill
set {2,5,6,7,8} / compatible {0,1,3,4} = {1,4,10,13} all clean; (B8) m = 5..200000: EVERY chain
terminates at a kill node, max length 11, children never in {0,1,2,4,5} (all divisible by 3, ≥ 3);
landing census mod27: 111110, tower_axis_L1: 40228, omega_L2: 38208, pure_scale_1: 4496,
pure_scale_2: 5954 — zero guard-fail landings, zero paid landings. CALIBRATION vs grave #1: the
fixed-window family K_J = 858+Σ_{j≤J}3^j (J = 7..12, ≡ 3 mod 9) dies in ONE descent step: s = 1,
u ≡ 7 (mod 9) head, r = 1 ⇒ m′ = 3·(u−1) with unit ≡ 5 (mod 9) at scale 2 ⇒ banked omega level-2
kill at row 4. The family that survives every fixed window is caught by ONE descent edge.

## NEW LEAN STATEMENTS (file skeleton `I27PureScale.lean`, statements only)
```lean
-- imports: Mathlib; GSTCanonicalTailLTE (lteCoeff, pow4_three_power_lte_exact, lteCoeff_mod3_one);
--          GSTCanonicalTailStateIso (digit3); GSTShadowGapReceipt (EternallyShadowed)
namespace I27PureScale
theorem pow2sq_lte_exact (S : Nat) :
    4^(2 * 3^S) = 1 + 3^(S+1) * (2 * lteCoeff S + 3^(S+1) * (lteCoeff S)^2)
theorem pure_scale_band_read (S k : Nat) :
    digit3 (4^(3^S)) (S+1+k) = digit3 (lteCoeff S) k ∧
    digit3 (4^(2*3^S)) (S+1+k) = digit3 (2 * lteCoeff S + 3^(S+1) * (lteCoeff S)^2) k
theorem lte_coeff_mod_nine (S : Nat) (hS : 1 ≤ S) : lteCoeff S % 9 = 7
theorem pure_scale_sheets_carry_a_two (S : Nat) (hS : 1 ≤ S) :
    digit3 (4^(3^S)) 0 = 1 ∧ (∀ r, 1 ≤ r → r ≤ S → digit3 (4^(3^S)) r = 0) ∧
    digit3 (4^(3^S)) (S+1) = 1 ∧ digit3 (4^(3^S)) (S+2) = 2 ∧
    (∀ r, r < S+2 → digit3 (4^(3^S)) r ≤ 1) ∧
    (∀ r, r < S+1 → digit3 (4^(2*3^S)) r ≤ 1) ∧ digit3 (4^(2*3^S)) (S+1) = 2
theorem pure_scale_second_pin (S : Nat) (hS : 4 ≤ S) :
    digit3 (4^(3^S)) (S+3) ≤ 1 ∧ digit3 (4^(3^S)) (S+4) ≤ 1 ∧ digit3 (4^(3^S)) (S+5) = 2
theorem pure_scale_band_stabilized (j S S' : Nat) (hj : 1 ≤ j) (hS : j-1 ≤ S) (hS' : j-1 ≤ S') :
    ∀ i < j, digit3 (4^(3^S)) (S+1+i) = digit3 (lteCoeff (j-1)) i ∧
             digit3 (4^(3^S)) (S+1+i) = digit3 (4^(3^S')) (S'+1+i)
theorem no_pure_scale_shadow (S u : Nat) (hS : 1 ≤ S) (hu : u = 1 ∨ u = 2) :
    ¬ EternallyShadowed (3^S * u)
theorem genealogy_verdict_classifier (m : Nat) (hm : 5 ≤ m) :
    m % 9 ∈ ({2,5,6,7,8} : List Nat) ∨
    (∃ s u : Nat, m = 3^s * u ∧ ¬ 3 ∣ u ∧ 1 ≤ s ∧ (u = 1 ∨ u = 2 ∨ u % 9 = 1 ∨ u % 9 = 5)) ∨
    (∃ s u r : Nat, m = 3^s * u ∧ ¬ 3 ∣ u ∧ (r = 1 ∨ r = 2) ∧ r ≡ u [MOD 3] ∧
       3 ∣ (m - r * 3^s) ∧ 3 ≤ m - r * 3^s ∧ m - r * 3^s < m)
theorem genealogy_terminal_birth_forcing (m : Nat) (hm : 5 ≤ m)
    (hstep : ∀ s u : Nat, 1 ≤ s → ¬ 3 ∣ u → (u % 9 = 4 ∨ u % 9 = 7) →
      EternallyShadowed (3^s * u) → EternallyShadowed (3^s * u - (u % 3) * 3^s)) :
    ¬ EternallyShadowed m        -- induction on the classifier + no_pure_scale_shadow
theorem crown_genealogy (m : Nat) (hstep : ∀ s u : Nat, 1 ≤ s → ¬ 3 ∣ u →
      (u % 9 = 4 ∨ u % 9 = 7) → EternallyShadowed (3^s * u) →
      EternallyShadowed (3^s * u - (u % 3) * 3^s)) :
    EternallyShadowed m → m ∈ ({0, 1, 4} : List Nat)
end I27PureScale
```

## BANKED LAWS USED (theorem names → files)
- pow4_three_power_lte_exact, lteCoeff (def), lteCoeff_mod3_one, pow4_scaled_mod_next — GSTCanonicalTailLTE.lean [Lean source, proven].
- lteCoeff_step_eq, lteCoeff_step_mod, lteCoeff_mod243 (≡178, s≥4), lteCoeff_happy_four_ge, navigation_unit_tail (LAW 1) — GSTNavigationUnitTail.lean [Lean source, proven].
- c (def = (4^(3^n)−1)/3^(n+1) = lteCoeff n), c_mod3, c_mod9, c_mod81, tower_digit_read (band read, k ≤ n), three_pow_fires, two_mul_three_pow_fires, three_pow_plus_one_fires — GSTTowerFire.lean + Main.lean wires [Lean source, proven].
- omega_lteCoeff_mod9 (line 240), omega_level2_digit_two (line 335), omega cut-word machinery — GSTGraphV2OmegaWaveLaw.lean [Lean source; used as arithmetic only — HFTAIL guard NOT in the dependency chain].
- tower_axis_level_one/two/three — GSTTowerAxis.lean + Main.lean [Lean source, proven].
- digit3, digit3_mod_window, pow4_mod_window_class — GSTCanonicalTailStateIso.lean, GSTShadowGap.lean [Lean source].
- EternallyShadowed, eternally_shadowed_iff_no_digit_two — GSTShadowGapReceipt.lean [Lean source].
- Guard normalization (heads u mod 9 ∈ {4,7}; five-of-nine), Bridge A/B, Seam Laws 1–6 (STABILIZATION), crown_of_shadow_set, depth-1000 pins — banked per BRIEF.
- Receipts: i27_verify.py (this session, exact, ALL PASSED): B1–B8 + K_J calibration above.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: nothing bounded anywhere — the base lemma is all-S, all-rows (band read
   exact at EVERY k); the descent samples unboundedly deep; the calibration shows the K_J family
   that survives every fixed window dies in ONE descent edge. 2. Copied-roof cut from the guard:
   no cut-from-guard; the base lemma is a banked LTE identity; descent is the genuine ÷4
   predecessor with Bridge-B carry-word certification, and the one uncertified cell (m = 4 → 3)
   is exactly the paid-shadow escape — the trap is respected, not assumed. 3. Signed/quotient
   representatives: u_S is the canonical LTE quotient (0 < δ-canonical, no centered rep); the
   256/64 trap child (unit 1, non-head) is never certified. 4. Bounded lift tables: no tables;
   pure_scale_band_stabilized is all-depths (mod 3^j for every j, S ≥ j−1), the banked Seam-Law-6
   shape — not a bounded replay; the K_J kill is a genuine descent step, not a window. 5. Packet
   tests alone: the base lemma is a PRETERMINAL SOURCE (a pinned CREATE at a true row of a true
   sheet of every pure-scale exponent), and the classifier gives every m ≥ 5 a definite exit
   class — no classification-without-exit. 6. Conclusion renamed: hypotheses are LTE + elementary
   mod-9/mod-27 arithmetic + honestly-named hstep (Bridge-B certification, the unpaid item);
   HFTAIL (omegaShadowTailF) never assumed and not in the dependency chain (crown ← forcing ←
   classifier + no_pure_scale_shadow + hstep ← GSTCanonicalTailLTE). 7. Dust/no-Cantorian
   wrappers: none; the log(4)/3 identification is a receipt-verified interpretation, never a
   hypothesis; the landing set is the exact paid classification + the pure-scale base lemma.

## WHAT REMAINS (exact minor calculations + assembly)
1. Prove statements 1–7 of the skeleton (each ≤ 10 Lean lines on GSTCanonicalTailLTE; #3 already
   banked twice as omega_lteCoeff_mod9 / c_mod9; the fire halves of #4 banked as three_pow_fires /
   two_mul_three_pow_fires — only the clean-below sides are new, both immediate from the identity).
2. THE LOAD-BEARING ITEM (shared, unchanged from I13 #3): discharge hstep = the five-of-nine
   Bridge-B certification table + the quiet-transport lemma (ledger A-affine child bank, LED:112;
   12-state carry automaton per certified class; Law-6 compression = the shared T* transducer).
   Consistency receipts already in hand: K_J one-step kill; m = 4's cell uncertified (else the
   paid shadow 4 would contradict 64 = 2101₃).
3. Assembly: Nat induction via the classifier (m′ < m strictly, m′ ≥ 3, children never in
   {0,1,2,4,5}); wire crown_of_shadow_set; axiom-audit ([propext, Classical.choice, Quot.sound]).

VERDICT (one line): THE BASE LEMMA IS FREE — banked in triplicate (c_mod9 / omega_lteCoeff_mod9 /
tower fires), 3-line-provable from GSTCanonicalTailLTE alone, receipt-verified S ≤ 40 with the
band identified as the fixed 3-adic word log(4)/3 (second pin row S+5); the war is exactly I13's
unpaid item hstep (five-of-nine certification + transport), with the coverage table now closed
everywhere else by banked direct kills.
