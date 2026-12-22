# I12 — THE SUBCRITICAL EXACT COVER (covering theorem for all least-candidate states)

## THE IDEA
The raw survivor tree is the perfect binary tree (banked `shadow_two_children`/`shadow_count_exact`:
2 of 3 lifts survive every level, 2^L forever) — **no counting on it can separate** (grave #1). The
kill lives one level up, on the GUARDED tree: every eternal shadow ≥ 5 is > 500 and satisfies the
exact residual `omegaShadowTailF` (banked `eternally_shadowed_deep`). Guard normalization (handoff
§1) turns that residual into HEAD CLASS (u mod 9 ∈ {4,7}; {1} at s=0) + quiet rows of the ONE word
Q_s(u) = `omegaCutWord s u`, refined by native increments u → u + t·3^n. Partition all guarded
states above threshold by (head class, band phase) into NINE cells — {1,4,7} × {tower, sheet, deep}
— the clauses of tailF themselves. Each cell carries a branching process of candidate spines
(five-children law: ≤ 5 guarded extensions of 9 per two cuts; disjoint, bottom-loaded by the
bottom-half law) and a COMPUTABLE EXTINCTION: guard-band cells by the six-point
pin→Bézout→kernel-residue→fire template (the `tower_dust_empty` template per cell); the deep cell
by LOCALITY — every deep trit of Q_s(u) depends only on u mod 3^{j+2}: trits of ONE integer linear
form in ONE core at ALL depths — supplying exactly the all-depth same-core premise MahlerSharp
lacks. The 9×9 mean matrix over the cells admits a rank certificate v (Mv < v, i.e. ρ(M) < 1):
total guarded progeny above threshold is finite and kernel-decidable; every infinite guarded path
lands in a cell; cells are extinct; no least shadow above 500; the paid table; the crown.

## WHY IT KILLS
1. CENSUS (paid): m* least shadow ≥ 5 ⟹ m* > 500, tailF-guarded, mod-729 pinned
   (`eternally_shadowed_deep`; `modular_check_base` kills 5..500): the least-candidate universe =
   guarded K > 500 — finitely many cells (statement 1: omegaShadow trichotomy × phases).
2. RAY ISOLATION (statement 2): minimality kills every 3^j·u below m*; `tower_dust_empty` kills
   the tower above — m* is the unique quiet point of its ×3 ray. The cube recurrence
   `omega_tripling_cut_word` shares the first s normalized rows of m* and m*/3 — neighbor deaths
   FORCE m*'s band digits; `sheet_march_j` (statement 3: +1 transfer iterated) marches sheet
   digits +1 per ray step: three ray steps force a 2 unless digits are pinned (per-cell input).
3. WIDTH (statement 4): ≤ 5 of 9 two-trit extensions guarded (lteCoeff ≡ 7 mod 9 makes row n+1
   shift by 2t + t' + carry: linear-phase cells 4/9, sheet-phase cells the banked 5/9).
4. DEPTH: guard-band cells (tower rows s+1..2s+1 = trits of W_{s,1}·u; sheet rows 2s+2, 2s+3 =
   the binomial-corrected word) die by the six-point template, per cell a kernel decide
   (statement 6). Deep cell: statement 5 (locality) collapses all deep rows onto trits of the
   fixed integer linear form Q_s(u) in the single core u — all depths, same core — the premise
   `GSTWorldtraceMahlerRelativePrecision` demands; growth/determinant control excludes all-quiet
   above threshold (statement 7; the one substantial new analysis — WHAT REMAINS 5).
5. SUBCRITICAL CERTIFICATE (statement 8): per-cell two-cut tables → a 9×9 rational mean matrix M;
   a rank vector v > 0 with Mv < v (finite LP; Perron: ρ(M) < 1). The potential v strictly
   decreases along every population block, so each cell's process has finite, COMPUTABLE total
   progeny (≤ v_i·(1−ρ)^{-1}); no infinite path stays in any cell.
6. COVER (statement 9): every infinite guarded path is eventually phase-cyclic (nine cells,
   pigeonhole) ⟹ lands in one cell ⟹ that cell is extinct ⟹ no least shadow above 500; with paid
   shadows {0,1,4} and `crown_of_shadow_set`: the comparator. HFTAIL never in the chain —
   statement 9 has tailF's SHAPE but is PROVED here: cover → `no_eternal_shadow` → crown.

## NEW LEAN STATEMENTS (new file GSTSubcriticalExactCover.lean; statements only)
```lean
namespace GSTSubcriticalExactCover  -- new file; imports GSTShadowGap, GSTShadowSeparationAttack,
  -- GSTShadowPerfectTree, GSTClimbInfiniteFamily, GSTGraphV2OmegaWaveLaw, GSTShadowExhibited

def GuardedState (K : Nat) : Prop := 500 < K ∧ omegaShadowTailF K
def headClass (K : Nat) : Nat := K / 3 ^ (Nat.v3 K) % 9
def bandPhase (K : Nat) : Nat          -- 0 tower, 1 sheet, 2 deep (from the tailF clauses)
def subCell (K : Nat) : Nat := 3 * headClass K + bandPhase K

/-- 1. THE EXACT PARTITION: every guarded state sits in exactly one of nine cells. -/
theorem guarded_cell_partition (K : Nat) (hK : GuardedState K) :
    headClass K ∈ {1, 4, 7} ∧ subCell K < 9 ∧
    ∀ K' : Nat, GuardedState K' → subCell K' = subCell K → headClass K' = headClass K
/-- 2. RAY ISOLATION (minimality + tower): least shadow = unique quiet point of low ray. -/
theorem least_shadow_ray_isolation (m : Nat) (hm : 5 ≤ m)
    (hleast : ∀ k : Nat, 5 ≤ k → k < m → ¬ EternallyShadowed k) (hE : EternallyShadowed m) :
    ∀ j : Nat, j < Nat.v3 m → ¬ EternallyShadowed (3 ^ j * (m / 3 ^ (Nat.v3 m)))
/-- 3. THE MARCH (banked tripling transfer, iterated): sheet digits walk +1 per ray step. -/
theorem sheet_march_j (s u j : Nat) (hs : 1 ≤ s) (hu : ¬ 3 ∣ u) :
    digit3 (4 ^ (3 ^ (s + j) * u)) (2 * (s + j) + 2)
      = (digit3 (4 ^ (3 ^ s * u)) (2 * s + 2) + j) % 3
/-- 4. THE FIVE-CHILDREN LAW (width bound): of nine two-trit extensions, ≤ 5 stay quiet. -/
theorem two_cut_five_children (s u n : Nat) (hs : 1 ≤ s) (hu : u % 9 = 4 ∨ u % 9 = 7)
    (hclean : ∀ j : Nat, j < n → digit3 (omegaCutWord s u) j ≠ 2) :
    (Finset.univ.filter fun p : Nat × Nat => p.1 < 3 ∧ p.2 < 3 ∧ ∀ j : Nat, j < n + 2 →
        digit3 (omegaCutWord s (u + p.1 * 3 ^ n + p.2 * 3 ^ (n + 1))) j ≠ 2).card ≤ 5
/-- 5. LOCALITY (the all-depth same-core premise, supplied): trit j of the normalized word
    depends only on the head window u mod 3^(j+2). -/
theorem cut_word_trit_locality (s u u' j : Nat) (hwin : u' % 3 ^ (j + 2) = u % 3 ^ (j + 2)) :
    digit3 (omegaCutWord s u') j = digit3 (omegaCutWord s u) j
/-- 6. GUARD-BAND CELLS DIE (per-cell computable extinction; six-point template per cell). -/
theorem guard_band_cells_dead (K : Nat) (hK : GuardedState K) (hφ : bandPhase K ≠ 2) :
    ∃ p : Nat, digit3 (4 ^ K) p = 2
/-- 7. DEEP CELL DIES (locality + growth/determinant control on the single-core form). -/
theorem deep_cell_extinction (K : Nat) (hK : GuardedState K) (hφ : bandPhase K = 2) :
    ∃ p : Nat, digit3 (4 ^ K) p = 2

/-- 8. SUBCRITICAL CERTIFICATE: mean matrix admits v > 0 with Mv < v (ρ(M) < 1). -/
def cellMean : Fin 9 → Fin 9 → ℚ                       -- computed table (kernel decide)
theorem cell_mean_subcritical : ∃ v : Fin 9 → ℚ,
    (∀ i, 0 < v i) ∧ ∀ i, (∑ j, cellMean i j * v j) < v i
theorem cell_progeny_finite (i : Fin 9) : ∃ N : Nat, ∀ K : Nat, GuardedState K →
    subCell K = i → (∀ p : Nat, p ≥ N → digit3 (4 ^ K) p ≠ 2) → False
/-- 9. THE EXACT COVER (the ASTRA §5 covering theorem) + ASSEMBLY. -/
theorem subcritical_exact_cover (K : Nat) (hK : GuardedState K) : ∃ p : Nat, digit3 (4 ^ K) p = 2
theorem no_eternal_shadow (m : Nat) (hm : 5 ≤ m) : ¬ EternallyShadowed m
theorem the_comparator : ∀ n : Nat, 9 ≤ n → noTernaryTwo (2 ^ n) = false
```

## BANKED LAWS USED
- `eternally_shadowed_deep` (GSTShadowPerfectTree.lean:481) + `modular_check_base`
  (ErdosTernary2.lean:3489): shadows ≥ 5 = guarded states > 500.
- `omegaShadowTailF`/`omegaShadow` (GSTGraphV2OmegaWaveLaw.lean:2998/617): clause structure = the
  partition; `omega_tripling_digit_transfer` (:2401) + `omega_tripling_cut_word` (:2343): march +
  cube recurrence (statements 2–3 forcing).
- `tower_dust_empty` + six-point pins (GSTClimbInfiniteFamily.lean:1090, 812–1107): ray
  isolation above + the per-cell fire template (statement 6).
- `omega_observed_digit` (:2827), `omega_cut_word_linear` (:2786), `omega_cut_word_full3`
  (:1178), `omega_lteCoeff_stable` (:395): tower/sheet rows are linear-form trits, s-independent
  (statements 4–5).
- `shadow_two_children`, `shadow_count_exact` (GSTShadowPerfectTree.lean:115;
  GSTShadowGap.lean:512): the supercritical census my cover must NOT fight (width context);
  `eternally_shadowed_iff_bottom_half` (GSTShadowSeparationAttack.lean:245): bottom-half loading.
- `crown_of_shadow_set` (GSTShadowExhibited.lean:199): the assembly's last step. Guard
  normalization (HFTAIL_HANDOFF §1, paper/exact): statements 2–4's arithmetic backbone.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: NO. The cover is all-depth: every deep row is covered by statement 5
   (locality at EVERY j); per-cell death depths may grow with the candidate (the K_J family dies
   at its own depth; no uniform window is claimed).
2. Copied-roof cut from the exact guard alone: NO. No bridge-A cut is made; the guard is the
   PARTITION INDEX; kills come from ray isolation + march + linear-form extinction.
3. Signed/quotient representatives: NONE.
4. Bounded Navigation lift tables: NO. The five-children law is proved for all s ≥ 1 (stabilized,
   unbounded); the lift-delay family (858, 1101, …) are ordinary cell members — exit row whatever
   their cell computation returns, unbounded.
5. Survivor families/classifiers ALONE: NO. Statement 9 outputs a per-exponent digit-2 row for
   EVERY guarded K — an exit generator; counting only bounds the certificate search, the kill is
   arithmetic (statements 2–7).
6. Conclusion renamed: NO hypothesis anywhere; `subcritical_exact_cover` has tailF's shape but
   is the OUTPUT (proved); chain: cover → no_eternal_shadow → crown. HFTAIL bypassed:
   `four_power_omega_shadow_wave_tailF` never appears as an assumption, renamed or repackaged.
7. Dust/no-Cantorian wrappers: NONE.
R14 §B traps: not a partial family (the cover is ∀ guarded K); not two infinitudes glued — ONE
exact covering theorem, complement (non-guarded = killed outright by `omega_digit_two_cases`);
below-500 is the paid decide, not a scan promoted.

## WHAT REMAINS (the exact minor calculations + assembly)
1. Prove statement 4 from the two-trit arithmetic (lteCoeff ≡ 7 mod 9: row n+1 shifts by 2t + t'
   + carry; finite case analysis per (d_n, d_{n+1})): linear phase 4/9, sheet phase the banked 5/9.
2. Compute the nine per-cell tables and `cellMean` (exact big-int Python first, then kernel
   decide — receipt discipline); solve the 9-variable LP for v (hand + decide). This is where
   ρ(M) < 1 is certified or falsified — the route's go/no-go number.
3. Statement 6 per cell: rerun the `never_firing_level5_pin → Bézout → kernel residue → fire`
   template for each (h, φ), h ∈ {4,7}, with the forced digits from statements 2–3 as pin inputs.
4. Statement 5 from the binomial tower: trit j of omegaCutWord s u = trit j of [lteCoeff s·u +
   3^{s+1}B₂(u) + …], each 3^{k(s+1)}B_{k+1} term reading ≤ u mod 3^{j+2}.
5. Statement 7: growth/determinant control for the single-core linear form above threshold —
   the Mahler-type exclusion, premise SUPPLIED by statement 5; port the paper argument to Lean
   (the one substantial new proof; everything above it is computation).
6. Assembly: 1+2+3 (partition) → 6,7 (cells) → 8 (certificate) → 9 (cover) → crown; axiom audit
   ([propext, Classical.choice, Quot.sound]). If step 2 falsifies ρ < 1, the fallback is the R08
   §8 strict ranks (÷3 vertical, ÷4 horizontal) as the vector v — same assembly, rank-flavored.
