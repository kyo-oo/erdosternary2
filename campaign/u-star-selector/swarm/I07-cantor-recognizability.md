# I07 — 3-ADIC CANTOR SET RECOGNIZABILITY (the address machine over the survivor tree)

## THE IDEA
E := {x ∈ Z₃ : exp₃(x·log₃4) ternary-clean} IS the projective limit E = lim← survivorClasses L
(banked bijection: `shadow_class_iff` + `shadowLog_inj` + `shadow_count_exact` + `survivors_are_lived_in`
= exactly 2^L nodes/level, all lived in) — a 3-adic Cantor set with address homeomorphism α from the
infinite clean words (lim← cleanList = the digit-Cantor set K, IFS maps z ↦ 3z+j, j∈{0,1}, INTEGER
affine). The dlog conjugacy β = α⁻¹ = x ↦ (4^x−1)/3 maps E-j cylinders onto K-j cylinders, so E's IFS
split is E = Φ₀E ⊔ Φ₁E with inverse branches Ψ_j(x) = log₄((4^x+2−3j)/3) — EXACTLY Bridge B's reverse-
×4-carry genuine predecessors, now as a GLOBAL self-similarity, not a per-family cut. RECOGNIZABILITY:
addresses of naturals are the eventually-zero clean streams z with 1+3z = 4^n (decision = one power-of-4
test); the address formula α⁻¹(n) = digit stream of cleanQuot n = (4^n−1)/3 turns the shadow set into the
CLEAN-CANONICAL-TAIL SET: m = 3^s·b survives ⟺ canonicalTail s b is clean (exact identity
cleanQuot(3^s·b) = 3^s·canonicalTail(s,b)); the descent (Law 5) walks b's digits into the seam
two-zone transport (Law 2, holds from s=0, u₀=1: 85 = 1+12·7 is the laundering of dirty base 7=21₃ —
THE PAID POINT 4), which stabilizes (Law 6) into a finite object: on window j the zone transport is
×u_∞ with a single stabilized point (z_∞,u_∞) (mod 3^j: u≡7 from s=1, 16 from s=2, 178 from s=4).
Every descent terminates at the unit/origin bases — both DIRTY with provable shallow pins — so an
eternal shadow m ≥ 5 would be an infinite LAUNDERING: a composition of stabilized transports washing a
dirty base clean. The pumping lemma kills all launderings but the paid one.

## WHY IT KILLS
Ladder, each rung minor or banked (verified in swarm/i07_verify.py, i07_verify2.py):
1. NESTING `shadowLog_trunc` (3 lines: `pow4_mod_window_class` + `shadowLog_eq`) ⟹ α well-defined
   bijection K ≅ E; exactly 2 clean lifts per survivor at every level (verified L≤6); E ⊂ {x ≡ 0,1 mod 3}.
2. ADDRESS FORMULA `shadowLog_cleanquot` (3 lines: `pow4_eq_succ_three_mul_cleanQuot` +
   `pow4_mod_window_class` + `shadowLog_eq`): word of n at scale L = cleanQuot n mod 3^L — the naturals
   are straight lines in address coordinates (verified all L≤6, all n).
3. INTEGER SPINE `ifs_integer_spine` (elementary 4-adic size split on 4^x = 3·4^y+3j−2; verified
   x,y≤120): the ONLY integer→integer IFS edges are 0→0 (j=0) and 1→0 (j=1). Every integer point ≥ 4
   has non-integer genuine predecessors AND non-integer children — e.g. Ψ₁(4) = log₄(85) ∈ Z₃ with
   INTEGER word 28 = 1001₃ (verified all levels ≤ 8). ℤ closes under NO branch of the Cantor IFS
   above the root: the shadow descent must leave ℤ at step one — the "smaller genuine world" is 3-adic.
4. ZERO-TAIL NORMALIZATION `cleanquot_shift` (one line from `canonical_tail_decomposition`): shadow
   set = {0} ∪ {3^s·b : 3∤b, canonicalTail(s,b) clean} (identity verified n ≤ 4000; census: only
   (s,b) = (0,1)→1, (0,4)→4 clean for 3^s·b ≤ 4000).
5. BASE PINS (banked-shaped, Lean-provable): row-0 mirror tail(s,b) ≡ b mod 3 (`lteCoeff_mod3_one`
   style) kills every b ≡ 2 mod 3 at row 0; unit pin `tail_unit_dirty`: digit₁(lteCoeff s) = 2 for
   s ≥ 1 (u_s ≡ 7 mod 9, s ≥ 1 — Law 6 at j=2, cube-lift elementary); lteCoeff 0 = 1 is the clean
   base (= paid 1); origin pin `tail_origin_dirty`: digit₀(tail(s,2)) = 2 via tail(s,2) =
   lteCoeff s·(4^{3^s}+1) ≡ 1·2 (mod 3). (All verified s ≤ 11.)
6. PUMPING RESIDUE: the s ≥ 1 seam REFLECTS dirt upward — census over 750 seam steps (s ∈ 0..4,
   n ∈ 1..150): child-dirty ⟹ parent-dirty 600/600 at s ≥ 1, kill-row offset bounded (|Δ| ≤ 17);
   the ONLY laundering in the whole census is the s=0 step 7 ↦ 85 (= paid 4). Window census (E9):
   at j = 3,4,5, ×u_∞-orbits of all 2^j clean windows die (digit-2) except the two quiet states
   {0, 3^{j−2}} — Bridge B's quiet-pass (0/11-tiling) grammar as a finite automaton.
7. ASSEMBLY: pumping + pins + normalization + `shadow_below_eight` ⟹ E ∩ ℕ = {0,1,4} ⟹
   `crown_of_shadow_set` stamps the comparator. HFTAIL never enters the chain.

## NEW LEAN STATEMENTS (skeleton GSTCantorRecognizability.lean; statements only)
```lean
theorem shadowLog_trunc (L z : Nat) (hz : z < 3^(L+1)) :
    shadowLog (L+1) z % 3^L = shadowLog L (z % 3^L)

theorem shadowLog_cleanquot (L n : Nat) :
    shadowLog L (((4^n - 1) / 3) % 3^L) = n % 3^L                       -- ADDRESS FORMULA

theorem nat_shadow_iff_all_levels (m : Nat) :
    EternallyShadowed m ↔ ∀ L : Nat, m % 3^L ∈ survivorClasses L        -- E = lim← survivors

theorem ifs_integer_spine (x y j : Nat) (hj : j ≤ 1) (h : 4^x = 3 * 4^y + 3*j - 2) :
    (x = 0 ∧ y = 0 ∧ j = 0) ∨ (x = 1 ∧ y = 0 ∧ j = 1)                   -- ℤ-spine = root chain

theorem ifs_pred_four_nonintegral : ∀ L : Nat, ∃ c < 3^L,
    4^c % 3^(L+1) = 85 % 3^(L+1) ∧ (∀ p, p ≤ L → digit3 (4^c) p ≠ 2)   -- Ψ₁(4)=log₄85 ∈ E\ℤ

theorem cleanquot_shift (s b : Nat) :
    (4^(3^s * b) - 1) / 3 = 3^s * canonicalTail s b                     -- ZERO-TAIL NORM

theorem shadow_iff_tail_clean (s b : Nat) :
    EternallyShadowed (3^s * b) ↔ ∀ q : Nat, digit3 (canonicalTail s b) q ≠ 2

theorem tail_row0_mirror (s b : Nat) : canonicalTail s b % 3 = b % 3
theorem tail_unit_dirty (s : Nat) (hs : 1 ≤ s) : digit3 (lteCoeff s) 1 = 2
theorem tail_origin_dirty (s : Nat) : digit3 (canonicalTail s 2) 0 = 2

theorem zero_tail_pumping (s b : Nat) (h5 : 5 ≤ 3^s * b) (h3 : b % 3 ≠ 0) :
    ∃ q : Nat, digit3 (canonicalTail s b) q = 2                         -- ★ THE RESIDUE

theorem cantor_integer_points (h : ∀ s b, 5 ≤ 3^s*b → b % 3 ≠ 0 →
    ∃ q, digit3 (canonicalTail s b) q = 2) :
    ∀ m : Nat, EternallyShadowed m → m = 0 ∨ m = 1 ∨ m = 4              -- E ∩ ℕ = {0,1,4}

theorem crown_of_cantor_enum (h : ∀ m, EternallyShadowed m → m = 0 ∨ m = 1 ∨ m = 4) :
    ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false                       -- comparator stamp
```

## BANKED LAWS USED
`shadow_class_iff`, `shadowLog_inj`, `shadowLog_eq`, `shadow_count_exact`, `cleanList_complete`,
`survivors_are_lived_in`, `pow4_mod_window_class`, `digit3_mod_window`, `pow4_generator_surj`
(GSTShadowGap.lean) · `EternallyShadowed`, `THE_REMAINING_CONTENT` (GSTShadowGapReceipt.lean) ·
`cleanQuot`, `pow4_eq_succ_three_mul_cleanQuot`, `survivorClasses_complete`,
`killed_class_early_digit_two`, `eternally_shadowed_iff_clean_quotient` (GSTShadowSeparationAttack.lean)
· `eternally_shadowed_iff_bounded_window`, `shadow_zero/one/four`, `shadow_below_eight`,
`crown_of_shadow_set`, `shadow_class_all_levels` (GSTShadowExhibited.lean) · `canonicalTail`,
`canonical_tail_decomposition` (GSTPerfectPowerTailNavigation.lean) · `lteCoeff`,
`pow4_three_power_lte_exact`, `lteCoeff_mod3_one` (GSTCanonicalTailLTE.lean / GSTShadowGap proof
engine) · Seam Laws 2/5/6 (two-zone identity incl. s=0 with u₀=1, descent termination, (z_s,u_s)
stabilization: SEAM_DISSECTION.md D-D, cube-lift Lean-provable) · Bridge B (reverse-×4-carry genuine
predecessor, quiet-pass 0/11 tiling) for the pumping grammar.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: the pumping is NOT a window — it is the full two-zone composition along the
   descent (unbounded depth) compressed by Law-6 stabilization into ×u_∞ on a window; the K_J family
   survives every fixed window but each member dies at its own depth — our census kill rows are
   shallow (≤ 14 for n < 300) precisely because offsets are bounded per seam step.
2. Copied-roof cut from the guard alone: no guard used; the descent is the seam grammar (Laws 2/5),
   and the genuine predecessors are the IFS branches — proper descent exists (ℤ-spine lemma says it
   leaves ℤ into Z₃, which is the fix for this grave, not a repeat of it).
3. Signed/centered exponents or quotients of quiet powers: no new exponent coordinate; the only
   quotient used is the banked cleanQuot/canonicalTail with exact integer identities; negative-x
   classification is a corollary lane, never load-bearing.
4. Bounded lift tables: the transport is used at the STABILIZED zone with unbounded iteration
   (×u_∞-orbits, cycle analysis); deep lift delay shows up as the bounded-offset law, not as a table
   with a depth ceiling.
5. Survivor families/packet tests alone: the census is not the certificate — the certificate is the
   dirt-reflection lemma on the stabilized transport; the census only calibrates it.
6. Assumed-conclusion renames: `zero_tail_pumping` is stated as the residue to PROVE, with its
   mechanism (two-zone + quiet passes) named — never smuggled as a hypothesis of itself.
7. Dust/no-Cantorian wrappers: E is used as a HOMEOMORPHIC COPY of the banked survivor tree; no
   dust/no-Cantorian conditional enters the chain; HFTAIL/omegaShadowTailF absent from all
   dependencies.

## WHAT REMAINS
(a) Leanify rungs 1–5 (all ≤ 20 lines each; every one machine-verified in Python at the stated
ranges: i07_verify.py E1–E8, i07_verify2.py E5'–E10). (b) Lean the two-zone identity from s=0 up and
the Law-6 cube-lift (`lteCoeff (s+1) ≡ lteCoeff s mod 3^{s+1}`) — SEAM_DISSECTION already flags both
as elementary/Lean-provable. (c) THE RESIDUE = `zero_tail_pumping`: the s ≥ 1 dirt-reflection lemma —
prove the two-zone carry grammar never launders at sheets s ≥ 1 (quiet-pass census: the ×u_∞ window
automaton's accepting set is exactly {0, 3^{j−2}}; the Th-carry term is the Bridge-B 0/11-tiling,
already paid) with bounded kill-row offset (empirically |Δ|≤17, 600/600) — then strong induction on b
with Law-5 termination at the dirty bases yields the enumeration `cantor_integer_points` and the
comparator via `crown_of_shadow_set`. One lemma family + one finite table + assembly.
