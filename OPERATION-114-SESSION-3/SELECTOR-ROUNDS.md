# Selector rounds — core-only Lean lane (sessions of 2026-12-31)

Lane: `.github/workflows/selector-core-lean.yml`, branch `astra/selector-lane` (round branches
`astra/selector-rounds/*`). Every file of `OPERATION-114-SESSION-3/lean/` is compiled with
`leanprover/lean4:v4.33.0-rc2` core, built as a module (alphabetical order, so later files import earlier
ones), and audited: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide` in comment-stripped source; every
axiom line is `does not depend on any axioms`, `[propext, Classical.choice, Quot.sound]`, `[propext, Quot.sound]`
or `[propext]`.

Digit convention of the lane: `d p x = x / 3 ^ p % 3`, `quiet x := ∀ p, d p x ≠ 2`.

## Files of the rounds

| module | namespace | content |
|---|---|---|
| `r1a_roof.lean` | `R1A` | roof congruence, bridge A (roof-cut descent), paid set {0, 1, 4}, loud 2 and 3, proper cuts, a least counterexample has no proper cut, selector certificates |
| `r1b_runs.lean` | `R1B` | multiplication law of 4 on quiet numbers (`d (i+1) (4*y) = d (i+1) y + d i y`), `quiet (4*y) ↔ no adjacent digits 1`, the division law `div_four_iff` (y quiet ↔ every alternating state of x = 4*y is 0 or 1), loudness at the first state outside {0, 1} |
| `r1c_tree_gate.lean` | `R1C` | finite determination `quiet (4 ^ K) ↔ quietN (2 * K) K`, periodicity, `quiet (4 ^ K) ↔ K ∈ surv (2 * K)`, the gate in tree form, block bound, density law |
| `r1d_statement.lean` | `R1D` | the monolith's `noTernaryTwo` / `hasTernaryTwo` in core, digit bridge, odd exponents loud, even exponents are powers of 4, `ErdosTernary2` from `Gate` and from the two faces, the exceptions 0, 2, 8 |
| `r2a_guarded.lean` | `R2A` | paid roofs, block law (Theorem I on a paid roof), block descent, copied-roof kill at column L + 1, the guarded family `858 + Σ 3 ^ j` has no proper cut |
| `r2b_least.lean` | `R2B` | portrait of a least counterexample (`6 ≤ m`, `m % 3 ∈ {0, 1}`, in every survivor level, no proper cut), `ErdosTernary2 ↔ TreeGate`, sparsity below 3 ^ (n + 1) |
| `r3a_descent.lean` | `R3A` | descent column of a least counterexample (the loud column of 4 ^ (m − 1) is the index of the last alternating state of 4 ^ m inside {0, 1}), the state-selector certificate, the low-digit law of the exponent (the lowest nonzero ternary digit a of K, sitting in column j, is the digit j + 1 of 4 ^ K), every exponent whose lowest nonzero digit is 2 is loud |

## Files of round 4

| module | namespace | content |
|---|---|---|
| `r4a_kill.lean` | `R4A` | the kill column as a Lean object (`firstTwoFrom`, `killColumn`), the window law (`digits_below_mod`), the ternary digit count `D`, the gate from any sub-linear window, `KillBound` (`c(K) ≤ 3 D(K) + 3`) implies the gate, kernel receipts for all K < 501, the tight case K = 567, a table of 19 residue classes mod 27 killed at column ≤ 6 |
| `r4b_phi.lean` | `R4B` | the bijection `phi` between binary strings of length n and `surv (n + 1)`; `pow4_phi_mod : 4 ^ phi n s % 3 ^ (n + 1) = 1 + 3 * bval s`; the depth-4 survivor table; the exact criterion for two consecutive survivors |
| `r4c_transducers.lean` | `R4C` | multiplication by 16 and 64 as carry transducers; `quiet (16 * y) ↔ y = 0` for quiet y; no two shadows at distance 2; `K ≡ 0 [3] → ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 3)))`; no three consecutive survivors |
| `r4d_element.lean` | `R4D` | the monolith's element laws in core: a shadow is a survivor at every level, the level-7 table `surv 8 = level8` (128 classes, kernel-evaluated), the 2059 other classes mod 2187 are loud, the shadows below 2187 are exactly 0, 1, 4 |

```lean
-- R4A
theorem digits_below_mod (n K : Nat) (hn : 1 ≤ n) (q : Nat) (hq : q < n) : d q (4 ^ K) = d q (4 ^ (K % 3 ^ (n - 1)))
theorem gate_of_sublinear_window (f : Nat → Nat) (hf : ∀ K, 5 ≤ K → f K ≤ K)
    (h : ∀ K, 5 ≤ K → ∃ p, p ≤ f K ∧ d p (4 ^ K) = 2) : R1D.Gate
def KillBound : Prop := ∀ K, 1 ≤ K → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2
theorem kill_bound_refuted : ¬ KillBound          -- R7C: false at K = 1 and K = 4 (the paid shadows)
def KillBound5 : Prop := ∀ K, 5 ≤ K → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2   -- R7C, the corrected form
theorem gate_of_kill_bound5 (h : KillBound5) : R1D.Gate
theorem kill_bound_501 : ∀ K, K < 501 → 1 ≤ K → K ≠ 1 → K ≠ 4 → ∃ p, p ≤ 3 * D K + 3 ∧ d p (4 ^ K) = 2 := by decide
-- R4B
theorem phi_digits (n : Nat) : ∀ s q, q < n → d (q + 1) (4 ^ phi n s) = bit (s.getD q false)
theorem surv_bijection (n r : Nat) (hr : r < 3 ^ n) : r ∈ surv (n + 1) ↔ r = phi n (digitsOf r n)
theorem pow4_phi_mod (n : Nat) (s : List Bool) (hs : s.length = n) : 4 ^ phi n s % 3 ^ (n + 1) = 1 + 3 * bval s
-- R4C
theorem sixteen_quiet_iff_zero (y : Nat) (hy : quiet y) : quiet (16 * y) ↔ y = 0
theorem no_gap_two_powers (K : Nat) : ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 2)))
theorem loud_succ_three (K : Nat) (hK : K % 3 = 0) (hq : quiet (4 ^ K)) : ¬ quiet (4 ^ (K + 3))
-- R4D
theorem shadow_iff_levels (m : Nat) : Shadow m ↔ ∀ L, m % 3 ^ L ∈ surv (L + 1)
theorem surv8_eq : surv 8 = level8 := by rfl
theorem loud_of_residue (r : Nat) (hr : r < 2187) (h : r ∉ level8) (t : Nat) : ¬ Shadow (r + 2187 * t)
theorem shadow_below_three_pow : ∀ m, m < 2187 → (Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4)
```

Facts established in round 4 beyond the statements: the kill column satisfies `c(K) ≤ 3 D(K) + 3` for all K < 501 in the
kernel (`R4A.KillBound` itself is refuted at K = 1; the hypothesis that implies the gate is `R7C.KillBound5`, verified
by the kernel for 5 ≤ K < 501 and by exact arithmetic below 3 ^ 22) (and for K < 20000 plus samples by exact arithmetic), and the sharper `c(K) ≤ 3 D(K) + 2` is false (K = 567, kill
column 21); among quiet y only y = 0 has a quiet 16 y, so no two shadows sit at distance 2; the survivor classes at level 7
are 128 of the 2187 residue classes modulo 2187. Options: `r4a_kill.lean` sets `exponentiation.threshold 1000`;
`r4d_element.lean` used `exponentiation.threshold 1000000` for its kernel evaluation `surv 8 = level8`; since round 8
(`r4c2_modpow.lean`, seat r8b) the table is evaluated through the modular mirror of the survivor tree and the lane's
round files set no threshold above 1000 (the base-lane file `residue_kills.lean` of the earlier campaign is unchanged).
(exponents up to 2186), as `residue_kills.lean` of the base lane does.

## Files of rounds 5 and 6 (first part)

| module | namespace | content |
|---|---|---|
| `r5a_tiling.lean` | `R5A` | the division law in run and tiling form (`quiet y ↔ Tiling (bits x k)` for a quiet x = 4 y), the Fibonacci count of tilings, and at every level n + 1 (n ≥ 1) exactly fib (n + 1) survivor classes with a predecessor in the level and exactly fib (n + 1) with a successor |
| `r5b_order.lean` | `R5B` | the exact period of 4 modulo 3 ^ (n + 1) (`four_pow_congr_iff`), `v3 (4 ^ n − 1) = v3 n + 1`, the cascade unit's residues (`e s % 9 = 7` for 1 ≤ s, `e s % 27 = 16` for 2 ≤ s), the exact lift identity `lift_low` |
| `r5c_small.lean` | `R5C` | small integers deep in the quiet tree: existence at every depth (`small_deep_exist`), the kill column and the low digits of the exponent (`kill_of_lowest_two`, `second_digit`, `kill_of_second_digit`), the shift law for the kill column, the all-ones family `phi D (replicate D true) = (3 ^ D − 1) / 2` |
| `r6a_selector.lean` | `R6A` | the monolith's four-case selector in core Lean: the covered anchor, the partition `selector_exactly_one`, the kernel case dead with its exact fire row, `selector_dispatch`, `no_shadow_of_dispatch` under three named lane hypotheses, `ustar_socket_iff` |

```lean
-- R5A
theorem div_four_tiling_iff (x y k : Nat) (hq : quiet x) (hx : x = 4 * y) (hk : x < 3 ^ k) :
    quiet y ↔ Tiling (R4B.bits x k)
theorem count_pred_survivors_level (n : Nat) (hn : 1 ≤ n) :
    ((surv (n + 1)).filter (fun r => decide (0 < r ∧ r - 1 ∈ surv (n + 1)))).length = fib (n + 1)
theorem count_succ_survivors (n : Nat) :
    ((surv (n + 2)).filter (fun r => decide (r + 1 ∈ surv (n + 2)))).length = fib (n + 2)
-- R5B
theorem four_pow_congr_iff (n a b : Nat) : 4 ^ a % 3 ^ (n + 1) = 4 ^ b % 3 ^ (n + 1) ↔ a % 3 ^ n = b % 3 ^ n
theorem v3_four_pow_sub_one (n : Nat) (hn : 1 ≤ n) : v3 (4 ^ n - 1) = v3 n + 1
theorem e_mod_nine (s : Nat) (hs : 1 ≤ s) : e s % 9 = 7
theorem lift_low (r n : Nat) : 4 ^ (r + 3 ^ n) = 4 ^ r + 3 ^ (n + 1) * (4 ^ r * e n)
-- R5C
theorem small_deep_exist : ∀ n : Nat, 4 ≤ n → ∃ K, 5 ≤ K ∧ K < 3 ^ n ∧ ∀ p < n, d p (4 ^ K) ≠ 2
theorem kill_of_lowest_two (K j : Nat) (h : K % 3 ^ (j + 1) = 2 * 3 ^ j) : R4A.killColumn K = some (j + 1)
theorem second_digit (j b t : Nat) (hj : 1 ≤ j) :
    d (j + 2) (4 ^ (3 ^ j + 3 ^ (j + 1) * b + 3 ^ (j + 2) * t)) = (b + 2) % 3
-- R6A (the three lane hypotheses are the only unproved inputs)
theorem selector_exactly_one (m : Nat) (hm : 5 ≤ m) :
    (ClassKernelCase m ∨ SixExclusionCase m ∨ ParityStaircaseCase m ∨ UstarStratumCase m) ∧
      ¬ (ClassKernelCase m ∧ SixExclusionCase m) ∧ ¬ (ClassKernelCase m ∧ ParityStaircaseCase m) ∧
      ¬ (ClassKernelCase m ∧ UstarStratumCase m) ∧ ¬ (SixExclusionCase m ∧ ParityStaircaseCase m) ∧
      ¬ (SixExclusionCase m ∧ UstarStratumCase m) ∧ ¬ (ParityStaircaseCase m ∧ UstarStratumCase m)
theorem kernel_fire_row (m : Nat) (hcase : ClassKernelCase m) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ 7 ∧ (∀ q : Nat, q < p → d q (4 ^ m) ≠ 2) ∧ d p (4 ^ m) = 2
theorem no_shadow_of_dispatch (Hsix : SixExclusionLane) (Hstair : ParityStaircaseLane)
    (Hsocket : UstarLane) : ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m
theorem ustar_socket_iff : ustar_socket ↔ ∀ m : Nat, 5 ≤ m → ¬ R4D.Shadow m
def SixExclusionLane : Prop :=
  ∀ m c k j : Nat, CoveredAnchor m c k j → ∀ s m' : Nat, SixRider s m' → Thin s m' (j * 4 ^ c) →
    ¬ R4D.Shadow m
def ParityStaircaseLane : Prop :=
  ∀ m c k j : Nat, CoveredAnchor m c k j → ∀ s m' : Nat, PinnedRider s m' → Thin s m' (j * 4 ^ c) →
    ¬ R4D.Shadow m
def UstarLane : Prop := ∀ m : Nat, 5 ≤ m → UstarStratumCase m → ¬ R4D.Shadow m
```

Facts established in these rounds: the monolith's socket hypothesis `ustar_socket` is equivalent to the universal
non-shadow statement (`R6A.ustar_socket_iff`), so the selector's residual stratum carries the whole open problem;
the two citation lanes (six exclusion, parity staircase) have no instance below 20000 (no covered core satisfies a
rider congruence to depth 24). The kill column satisfies `c(K) ≤ 3 D(K) + 3` through D = 16 with equality only at
K = 567 (21) and K = 124984 (36); the record holders are K = 2, 3, 13, 36, 166, 567, 12729, 124984, 4538457 (42);
the 24 exponents below 3 ^ 16 with `c(K) ≥ 2.5 D(K)` share no structure beyond the lane's laws (exact arithmetic).

## Files of rounds 6 and 7 (second part)

| module | namespace | content |
|---|---|---|
| `r6b_distances.lean` | `R6B` | multiplication by 4 ^ d as a carry transducer for every d; the deadness criterion `Half` (a multiplier in the upper half of a ternary window kills every quiet y > 0); the dead distances 2, 6, 10, 13, 17, 21; the exact criterion for quiet (64 * y); forced digits of a quiet number with a quiet cube |
| `r7a_generator.lean` | `R7A` | the monolith's generator law and shadow logarithm in core: `pow4_generator_surj`, a computable `shadowLog`, its identification with the lane's `phi` on clean words, `shadow_class_iff`, `shadow_count_exact`, `survivors_are_lived_in` |
| `r7b_modpow.lean` | `R7B` | kernel-checked modular exponentiation (`modPow_eq`), digits of 4 ^ K at arbitrary exponents (`digitMod_eq`), `quietMod_iff`, the record receipts K = 124984 (36) and K = 4538457 (42), and the level-7 table through modular arithmetic with the default threshold |

```lean
-- R6B
theorem dead_of_half (m j : Nat) (h : Half m j) (y : Nat) (hy : quiet y) : quiet (m * y) ↔ y = 0
theorem dead_distance (dd : Nat) (h : DeadDist dd) (y : Nat) (hy : quiet y) : quiet (4 ^ dd * y) ↔ y = 0
theorem no_shadow_pair (dd : Nat) (h : DeadDist dd) (K : Nat) : ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + dd)))
theorem cube_shadow_nine (t : Nat) : ¬ (quiet (4 ^ (1 + 9 * t)) ∧ quiet (4 ^ (3 * (1 + 9 * t))))
theorem cube_force (y : Nat) (hy : quiet y) (h3 : quiet (y ^ 3)) (h0 : d 0 y = 1) (h1 : d 1 y = 1) : d 2 y = 1
-- R7A
theorem pow4_generator_surj : ∀ (L z : Nat), z < 3 ^ L →
    ∃ r : Nat, r < 3 ^ L ∧ 4 ^ r % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1)
theorem shadowLog_residue : ∀ (L z : Nat), 4 ^ shadowLog L z % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1)
theorem shadowLog_eq_phi (L z : Nat) (hz : z ∈ cleanList L) : shadowLog L z = R4B.phi L (R4B.bits z L)
theorem shadow_class_iff (L r : Nat) : quietN (L + 1) r ↔ ∃ z, z ∈ cleanList L ∧ 4 ^ r % 3 ^ (L + 1) = 1 + 3 * z
theorem survivors_are_lived_in (L r : Nat) (hr : r < 3 ^ L) (hsurv : quietN (L + 1) r) :
    ∀ m, m % 3 ^ L = r → ∀ p, p < L + 1 → d p (4 ^ m) ≠ 2
-- R7B
theorem modPow_eq (a b m : Nat) (hm : 0 < m) : modPow a b m = a ^ b % m
theorem digitMod_eq (K p : Nat) : digitMod K p = d p (4 ^ K)
theorem record_4538457 : (∀ p, p < 42 → digitMod 4538457 p ≠ 2) ∧ digitMod 4538457 42 = 2 ∧ R4A.D 4538457 = 14
theorem shadow_survivor_seven (m : Nat) (h : R4D.Shadow m) : m % 2187 ∈ R4D.level8
```

Facts: no two shadows sit at distance 2, 6, 10, 13, 17 or 21; no shadow K ≡ 1 (mod 9) has 3 K as a shadow;
the record holder of the kill column among K < 3 ^ 16 is 4538457 (kill column 42, 14 ternary digits), and the
candidate bound `c(K) ≤ 3 D(K) + 3` is attained at K = 567 and K = 124984 only.

## Files of rounds 6c, 7c, 8 and 9

| module | namespace | content |
|---|---|---|
| `r6c_cube.lean` | `R6C` | the cube faces of the gate: repunits (`repunit_cube`, the digit blocks), the odd core family `nk` (nine-power expansion, quiet cube, digit 2 at column 2k + 1 after the factor 4), the carry law of the cube (`cube_digit`, `cube_digit_four`), the mod-3 column law (`col_mod`, `col_three`), Corollary C1 (low-digit conditions of a core) |
| `r7c_records.lean` | `R7C` | the corrected kill-bound hypothesis `KillBound5` (the original `KillBound` is refuted at K = 1), level laws of the survivor tree (`surv_mono`, `kill_ge_of_surv`, `surv_below`, `kill_max_surv`), kernel receipts for every record holder of the kill column |
| `r8a_twoadic.lean` | `R8A` | the 2-adic valuation of quiet numbers: `v2_spec`, `shadow_twoadic`, `four_pow_lt`, `four_pow_gt`, the run valuation law (`rho_odd`, `rho_even`), `quiet_v2_ge`, `shadow_cancellation`, two sufficient 2-adic conditions for the gate |
| `r8c_omegatail.lean` | `R8C` | the monolith's residual input in core: `lteCoeff = e`, the cut word, `OmegaTail` (the monolith's `omegaShadowTailF`), `TailF`, `shadow_imp_tail`, `tailF_iff_gate`, the computed base |
| `r9a_crown.lean` | `R9A` | the crown: `equivalent_forms`, `sufficient_conditions`, `shadow_portrait`, `least_counterexample_portrait`, `loud_majority` |
| `r4c2_modpow.lean` | `R4C2` | the modular mirror `survM` of the survivor tree (`survM_eq`), the modular level-7 table; since this module `r4d_element.lean` needs no threshold option |
| `r9c_separation.lean` | `R9C` | the separation attack and the perfect tree in core: the clean quotient (`eternally_shadowed_iff_clean_quotient`, `crown_of_clean_word_equation`, `gate_iff_clean_word_equation`), the window laws (`clean_window_bottom_half`, `dirty_digit_top_escape`, `eternally_shadowed_iff_bottom_half`, `separated_of_dirty_digit`), `shadow_two_children`, `shadow_perfect_binary_tree`, the level 5, 6, 7 tables identified with the lane's survivor lists |

```lean
-- R6C
theorem cube_digit (y n : Nat) : d n (y ^ 3) = (col y n + kappa y n) % 3
theorem col_mod (y n : Nat) (hn : ¬ 3 ∣ n) : col y n % 3 = 0
theorem repunit_cube (t : Nat) (_ht : 1 ≤ t) : 4 * rep t ^ 3 = rep (3 * t) - 3 ^ (t + 1) * rep t
theorem nk_not_mem_F1 (k : Nat) (hk : 3 ≤ k) : ¬ F1 (nk k)
-- R7C
theorem kill_bound_refuted : ¬ R4A.KillBound
theorem gate_of_kill_bound5 (h : KillBound5) : R1D.Gate
theorem surv_below (K D : Nat) (hK : K < 3 ^ D) : K ∈ surv (D + 1) ↔ ∀ c, R4A.killColumn K = some c → D + 1 ≤ c
-- R8A
theorem shadow_twoadic (K : Nat) (hq : quiet (4 ^ K)) (hK : 1 ≤ K) : v2 (4 ^ K) = 2 * K ∧ 4 ^ K < 3 ^ (2 * K)
theorem gate_of_twoadic_ratio (h : TwoadicRatio) : R1D.Gate      -- TwoadicRatio : ∀ x, quiet x → 1 ≤ x → 3 * v2 x ≤ 4 * D x
-- R8C
theorem tailF_iff_gate : TailF ↔ R1D.Gate
theorem shadow_imp_tail : ∀ K : Nat, 500 < K → R4D.Shadow K → OmegaTail K
-- R9C
theorem gate_iff_clean_word_equation : R1D.Gate ↔ ∀ m, 5 ≤ m → ∃ q, d q (cleanQuot m) = 2
theorem eternally_shadowed_iff_bottom_half (m : Nat) : EternallyShadowed m ↔ ∀ k, 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2
-- R9A
theorem shadow_portrait (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : …   -- every necessary condition in one conjunction
```

Facts: the candidate kill bound `c(K) ≤ 3 D(K) + 3` holds through D = 22 (maximisers 45031339 → 49, 150948939 → 55,
5932892100 → 56, 28235272252 → 62) and the quiet exponents below 3 ^ 22 are exactly 0, 1, 4; over the survivors at
level D + 1 the excess `c − D` is geometric with ratio 2 / 3 (the random model); no 2-adic obstruction was found (the
largest valuation of a quiet core with n' digits is 8 at 256 for n' = 6 and stays below 0.9 n' from n' = 11 on, while a
shadow needs 1.585 n'); the monolith's `four_power_omega_shadow_wave_tailF` is the gate in core Lean.

## Files of rounds 9b to 12 (the monolith's named objects in core Lean, the audit)

| module | namespace | content |
|---|---|---|
| `r9b_automaton.lean` | `R9B` | the user's quiet automaton ported verbatim (26 theorems): the division-by-4 pass transducer, the mirror transducer of multiplication by 4, the dihedral monoid of the pass steps, the tiling language, `interface_identity`; identifications with R1B (`alt_eq_pass`) and R5A (`tiling_iff`) |
| `rA10a_climb.lean` | `R10A` | the monolith's climb primitive in core: `carry4`, `HappyCell`, `Climb`, the exact carry law `digit_mul_four_carry`, `happy_iff_shared_digit` (a Happy cell is a column where `4 ^ K` and `4 ^ (K + 1)` both have digit 2), `gate_of_climb`, `tailF_of_climb`; `ClimbOfEven` is the open implication |
| `r10b_rider.lean`, `r9z_r10b_rider_lanes.lean` | `R10B` | the rider cores of the selector's two citation lanes as 3-adic Lean objects: `riderCore` (unique per level, coherent, linear), `thin_iff_all_levels`, the lanes restated as "no natural covered core agrees with a rider core at every level" |
| `rA11a_ustar.lean` | `R11A` | the u* spine ported with full proofs: `e_step_mod`, `lteCoeff_digits_stabilize`, `uStarMod_coherent`, `covered_anchor_unique`, the strata `MsetList`, the bridge `shadow_core_in_strata` |
| `rA11b_tables.lean` | `R11B` | kernel-evaluated survivor tables at levels 12, 13, 14 (4096, 8192, 16384 classes of 3 ^ L): `shadow_survivor_twelve/thirteen/fourteen`, `loud_of_residue_*`, `fire_row_twelve`, the counts of killed classes |
| `rA12b_audit.lean` | `R12B` | the vacuity audit: `TwoadicLaw` refuted, the selectors, the lanes and the two faces proved equivalent to the gate, consistency receipts for every live hypothesis |

```lean
-- R9B
theorem mirror_quiet_iff_no_adjacent (X : Nat) (hQ : Quiet X) : Quiet (4 * X) ↔ NoAdjOnes X
theorem interface_identity (X p : Nat) : passState (4 * X) p = carry4 X p
-- R10A
theorem digit_mul_four_carry (N p : Nat) : d p (4 * N) = (carry4 N p + d p N) % 3
theorem happy_iff_shared_digit (N p : Nat) : HappyCell (carry4 N p) (d p N) ↔ d p N = 2 ∧ d p (4 * N) = 2
theorem gate_of_climb (h : Climb) : R1D.Gate
-- R10B
theorem thin_iff_all_levels (s m' u : Nat) (hs : s = 0 ∨ s = 1) : R6A.Thin s m' u ↔ ∀ n, u % 3 ^ n = riderCore s m' n
-- R11A
theorem e_step_mod (s : Nat) : e (s + 1) % 3 ^ (s + 1) = e s % 3 ^ (s + 1)
theorem covered_anchor_unique (m : Nat) (hm : 5 ≤ m) : ∃ c, IsDeepestCovered m c ∧ ∀ c', IsDeepestCovered m c' → c' = c
-- R11B
theorem shadow_survivor_fourteen (m : Nat) (hm : R4D.Shadow m) : m % 3 ^ 14 ∈ levelUp 14
theorem loud_of_residue_fourteen (r : Nat) (hr : r < 3 ^ 14) (h : r ∉ levelUp 14) (t : Nat) : ¬ R4D.Shadow (r + 3 ^ 14 * t)
-- R12B
theorem twoadic_law_refuted : ¬ R8A.TwoadicLaw
theorem cut_selector_iff_gate : (∀ m, 5 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) → ∃ L, R1A.ProperCut m L) ↔ R1D.Gate
theorem lanes_iff_gate : (R6A.SixExclusionLane ∧ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ↔ R1D.Gate
theorem faces_iff_gate : ((∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1))) ∧ (∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v)))) ↔ R1D.Gate
```

Audit (seat r12b): all 22 check scripts of the lane pass (180,215,529 matches, 0 mismatches, exit 0 each). Two
hypotheses that implied the gate were false and are now refuted in Lean: `R4A.KillBound` (at K = 1) and
`R8A.TwoadicLaw` (quiet x = 711830699769856 with 32 ternary digits and 2-adic valuation 35); the live sufficient
conditions are `KillBound5`, the sub-linear window, `TwoadicRatio`, `Climb`, the three lanes (conjunction equivalent
to the gate), the selectors (each equivalent to the gate), the two faces (equivalent), `TailF` (equivalent), the socket
(equivalent) and the clean-word equation (equivalent). Natural covered cores agree with a rider core at most through
level 14 (deepest: the pin −7 with 187168 = 46792 · 4). Every 8 ≤ K < 3 ^ 12 owns a Happy column (largest first one:
81, at K = 181406); the first digit-2 column is Happy in 33 % of the cases.

## Files of rounds 12a to 15 (the final ledger, the remaining monolith ports, the deeper data)

| module | namespace | content |
|---|---|---|
| `rA12a_happy.lean` | `R12A` | the obstruction language of the climb (`no_happy_window_iff`, `climb_fail_iff_lang`), universal families with a Happy column (`climb_of_shared_two`, `climb_of_adjacent_twos`, `climb_of_zero_below`, `climb_of_residue`, `climb_of_three_ones`), the linked-pair laws, kernel receipts; `ClimbOfEven` stays open |
| `rA13a_stream.lean` | `R13A` | the spine window read and the u*-stream: `spine_window_read`, `spine_break_law` (with the sharper `spine_break_row`), `shadow_iff_ustar_stream_clean` for every m, the socket's static laws `multiple_ifs`, `strata_descent`, `decimation_recursion` |
| `rA14a_tailiso.lean` | `R14A` | `GSTCanonicalTailStateIso.lean` and `GSTFourPowerDirectResidue.lean` ported verbatim (the canonical tail-state isomorphism, the residue laws, `row_two_overlap_iff_mod9_five_or_six`), with the dictionary to the lane's carry and mirror transducers |
| `rA14b_climbfamily.lean` | `R14B` | `GSTShadowGapReceipt.lean` (8 declarations) and `GSTClimbInfiniteFamily.lean` (62 declarations) ported without a corrected statement: `eternally_shadowed_iff_cantorian`, `cantorian_set_iff_erdos`, `the_act_iff_no_cantorian`, `THE_REMAINING_CONTENT` |
| `rA14c_crown2.lean` | `R14C` | the final ledger: 13 equivalences of the gate, the stronger hypotheses (`KillBound5`, sub-linear window, `TwoadicRatio`, `Climb`), the refuted ones, `ClimbOfEven ∨ Gate`, the full portrait `shadow_portrait_full` |
| `rA15a_tower.lean` | `R15A` | 78 tower and row laws of `GSTTailFFourthDimension.lean` ported without a corrected statement (93 theorems): the cycle laws, the observation laws, 15 diagonal classes and 4 tower bands, the dead dodge, the two primitives `tailF_row_primitive` / `tailF_tower_primitive` and `tailF_of_row_and_tower` |
| `rA15b_deep24.lean` | `R15B` | the kill bound through D = 24 (maximisers 83500028338 → 65, 100814614518 → 67) with kernel receipts, the monotonicity laws `kill_lift_mono`, `kill_descendants`, `tail_length_mono` |

```lean
-- R13A
theorem spine_window_read (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (_hj : j % 3 ≠ 0) (i : Nat) (hi : i ≤ k) :
    d (k + 1 + i) (4 ^ (c + 3 ^ k * j)) = R11A.uStarMulDigit (j * 4 ^ c) i
theorem shadow_iff_ustar_stream_clean (m : Nat) : R4D.Shadow m ↔ uStarStream m
-- R14B
theorem eternally_shadowed_iff_cantorian (m : Nat) : EternallyShadowed m ↔ CantorianPower m
theorem cantorian_set_iff_erdos : (∀ m, CantorianPower m ↔ m = 0 ∨ m = 1 ∨ m = 4) ↔ R1D.ErdosTernary2
-- R14C
theorem ledger_equivalent : …   -- thirteen statements, each proved equivalent to R1D.Gate
theorem climb_of_even_or_gate : R10A.ClimbOfEven ∨ R1D.Gate
-- R15A
theorem tailF_of_row_and_tower (hRow : tailF_row_primitive) (hTower : tailF_tower_primitive) : R8C.TailF
-- R15B
theorem kill_lift_mono (D : Nat) (r : Nat) (hr : r ∈ surv (D + 1)) (c : Nat) (hc : R4A.killColumn r = some c) :
    ∃ r', r' ∈ surv (D + 2) ∧ r' % 3 ^ D = r % 3 ^ D ∧ ∀ c', R4A.killColumn r' = some c' → c ≤ c'
theorem tail_length_mono (D E M : Nat) (hDE : D ≤ E) : (tail D M).length ≤ (tail E M).length
```

Infrastructure: since round 16 the lane workflow builds with `OPERATION-114-SESSION-3/lean/lane_build.py`
(topological import order, per-module olean reuse through the Actions cache, the ledger's cap on
`exponentiation.threshold` audited in the source scan). The lane index is generated by
`OPERATION-114-SESSION-3/scripts/lane_index.py` into `LANE-INDEX.md`; `ROUNDS-SUMMARY.md` is the cold start.

## Files of rounds 15d to 20 (adjacent shadows, the monolith ports, the exact lattice, the two halves of the gate, the kernel base, the audits, the final crown)

| module | namespace | content |
|---|---|---|
| `rA15d_adjacent.lean` | `R15D` | the adjacent shadows: `NoAdjacentShadows` (no exponent K ≥ 1 with `quiet (4 ^ K)` and `quiet (4 ^ (K + 1))`), its forms through adjacent ones (`no_adjacent_iff_adjacent_ones`) and through the automaton (`no_adjacent_iff_cycle_rejection`), `no_adjacent_of_gate`, the pair tree (`count_pairs_level`, `pair_lift_iff`, `pair_children`, `pair_parent`, `pair_portrait`), the kernel receipts `no_adjacent_below_501`, `no_adjacent_below_three_pow_twelve`, `pairs_thirteen`, `record_pair_sixteen` (K = 10905609: quiet below column 28, digit 2 at columns 28 and 36) |
| `rA16a_sixexclusions.lean` | `R16A` | `GSTSixExclusions.lean` ported: `six_exclusion_lane : R6A.SixExclusionLane` (no hypothesis), `gate_iff_stair_ustar : R1D.Gate ↔ R6A.ParityStaircaseLane ∧ R6A.UstarLane`, `ghost_lock_thin`, the fire rows for the riders `+1, +7, −5, +5` at every scale and for `−1, −7` at scales ≤ 3 (kernel receipts), the hypotheses `RiderWindow`, `Head4Fire`, `Head4FirstTwo`, `Head1Fire`, `Head1FirstTwo`, `ResidualGhostCompression`, `full_erdos_of_six_exclusions` |
| `rA16b_parity.lean` | `R16B` | the parity staircase (`Lam`, `wssSurvivor`, `GenerationClean`, `allGenSurvivor`, `FirstFireAt`, `stairRow`, `c4Row`, `c7Row`), `collapse_level5_slice` (the two pinned classes mod 243 are 58 and 43, the rider cores), `no_third_class` (the census is a theorem), the hypotheses `StaircaseLaw`, `PositionThird`, `SurvivorCount`, `NoNaturalPin` |
| `rA16c_socket.lean` | `R16C` | `GSTUSTARSocket.lean` ported (46 declarations restated, 45 proved or reduced to named clauses): `socket_iff_gap` (corrected: the monolith's right side without `1 ≤ w` is witnessed by `w = 0`), `death_law`, `decimation_receipt` (j < 501), `surv_census` (`2 ^ L` survivor classes at every level L), `strata_ride_iff_shadow`, `ustar_socket_iff_gate`, `gate_of_socket_of_bridge`; hypotheses `UstarSocket`, `UstarIrrational`, `ExpWindowLaw`, `BankedWalls`, `ShadowCoreRides` |
| `rA17a_neglane.lean` | `R17A` | `GSTNegativeLane.lean` ported (16 of 17 bodies proved): `negExp` as `(3 ^ L − n) % 3 ^ L` (valid for n ≤ 3 ^ L, `negExp_mirror_mod`), `clean_unit_kill_row`, `gate_kill_pos`, `gate_kill_neg`, `lane_gates_antisymmetric`, `offset_one_law`, `shadow_mirror_prefix`, `shared_death_law`, `lambda_L_rider`, `mirror_quota_trichotomy`, `all_integer_lane_classification` (from the gate and `NegativeLaneEmpty`); the hypothesis `NegativeLaneEmpty : ∀ m, 0 < m → ∃ p, digit3Inv m p = 2` (independent of the gate by anything the lane proves) |
| `rA17b_rowlattice.lean` | `R17B` | the exact row lattice: `dead118 : c % 243 = 118 → d 5 (4 ^ c) = 2` and `dead_extra` (118, 361, 604, 1819, 2062), `rowSurv n` with `mem_rowSurv` (`c ∈ rowSurv n ↔ hard c ∧ quietN (n + 1) c` for every n ≥ 5) and `length_rowSurv : (rowSurv n).length = 2 ^ (n - 1)`, `fire243`, the comparison with the monolith's lists (`monoSurv243_iff`, `monoSurv729_iff`, `monoSurv2187_iff`: each is the exact list plus the dead classes), `mono_118_facts`, `row_two_children`, the hypotheses `RowExact n` with `rowExact_of_gate`, `rowExact_succ`, `mono243_of_exact5`, `mono729_of_exact6`, `mono2187_of_exact7`, `exact_row_tower` |
| `rA17c_audit2.lean` | `R17C` | the second vacuity audit: sixteen hypotheses classified; `PositionThird` and `SurvivorCount` are theorems (`position_third`, `survivor_count`), `NoAdjacentShadows`, `ResidualGhostCompression` and the row primitives are consequences of the gate, `StaircaseLaw`, `NoNaturalPin`, the four firing hypotheses, `RiderWindow`, the tower primitive and `NoThinCore` are open with their strongest proved relations (`staircase_law_gives_head_hypotheses`, `erdos_of_staircase_and_rgc`, `no_natural_pin_vacates`, `gate_of_rgc_and_no_natural_pin`, `thin_pin_of_shadow`, `head4_first_two_iff_zone`); `scripts/run_all_checks.py` runs every check script |
| `rA17d_dust.lean` | `R17D` | `GSTTailFInfiniteRead.lean` ported (`DustAt`, `dust_child_anatomy`, `dust_firing_child`, `dust_child_inherits`, `dust_surviving_child`, `dust_base_three`, `dust_immortal`, `dust_blade_eats_one_of_three`, `the_infinite_read`), the dictionary `dust_at_iff_digits` (inside the window `m ≤ s + 1`), `floor_identity : R1D.Gate ↔ ∀ K, 8 ≤ K → noTernaryTwo (4 ^ K) = false`, the tower survivor tree (`TowerSurv`, `tower_classes_count : 2 ^ (n - 1)` classes, `tower_two_children`), the one-lane dichotomy `one_lane` and `gate_of_one_lane` (the gate as: no exponent above the kernel base rides the dust) |
| `rA19a_quietarith.lean` | `R19A` | the arithmetic of quiet numbers: `quiet_two_mul` (`quiet (2 * x) ↔ x = 0`), `add_digit` (the sum of two quiet numbers never carries), `quiet_add_iff`, `quiet_square_iff` (`quiet (x * x) ↔ x = 0 ∨ x = 3 ^ a`), `odd_even_exponents`, `quiet_square_root`, `erdos_iff_not_quiet`, `no_two_consecutive_quiet_powers`, the exact product digit law `mul_digit`, `quiet_mul_of_distinct_sums`, `two_pairs_kill`, `least_double_digit`, `quiet_four_mul_iff`, `quiet_shift_add_iff`, `quiet_below_count`, `quiet_iff_cantorSet`, `quiet_iff_bval`; the cube law refuted (`refuted_cube_law`, x = 10) |
| `rA18d_mahler.lean` | `R18D` | `GSTWorldtraceMahlerRelativePrecision.lean` ported (the two named slots `MahlerSharp`, `ScaledCompression`; `worldtraceWitness_factor`, `worldtraceWitness_baseline`, `ghost_implies_relative_lock`, `scaled_compression_of_residual_ghost`, `worldtraceHead_admissible`, `mahler_excludes_relative_lock`, `worldtrace_mahler_fracture_ge_two`, `worldtrace_mahler_no_cantorian`, `gate_of_mahler_and_compression`, the structure `MahlerCrown` with `mahler_crown`), the new rigidity law `lock_rigid` (two cores with a relative lock and the same head are equal; `lock_unique_per_head`, `no_three_free_lock`), and the pair-read laws of `GSTWorldtraceArithmetic.lean` (`pair_read_formula`, `pair_residue_mod27`, `pair_read_fire_general`, `pair_read_fire`, `top_split`, `window_congr`, `window_row_two`, the receipts) |
| `rA18c_ghostray.lean` | `R18C` | `GSTGhostRayExclusion.lean` and `GSTDiagonalRead.lean` ported (the ghost congruence, residue shape, tower lock, witness, convergence, head unit, three-free decomposition; the window law, the frozen diagonal, the fire families of levels 1–3, the triage, the dust socket); new laws: `ghost_iff_linear` and `ghost_iff_congr` (the ghost ray is one linear congruence), `ghost_rigid`, `ghost_unique_mod_nine` (at most one natural ghost ray per head), `ghost_window_dodge`, `ghost_iff_dust_and_dodge`, `ghost_iff_thin`, the 27-structure laws, `gate_of_no_natural_ghost`, `gate_of_no_free_ghost`, `every_exponent_fires` |
| `rA19b_towerhalf.lean` | `R19B` | the tower half of the gate in its exact form: `TowerHalf` (every tower-family power fires), `gate_iff_row_and_tower_half : R1D.Gate ↔ R17B.RowExact 5 ∧ TowerHalf`, the corrected primitive `TowerPrimitiveExact` (fire at depth `s + 1`, not `s + 2`; equivalent to `TowerHalf`; implied by the verbatim monolith primitive), `gate_of_verbatim_and_row`, `depth_law` (the first fire is a diagonal fire beyond the sheet or the sheet row of a core in the level-`s + 1` dust), `sheet_word_stable`, `sheet_digit_iff_diagonal_fire`, `window_dodge_iff_dustAt`, `tower_half_below_2187`; refuted: the dust is not the tower half (`refuted_dust_gives_quiet_sheet`: core 7 is in the dust through level 14 and its sheet-1 power `4 ^ 21` fires at position 4) |
| `rA20b_census.lean` | `R20B` | the survivor tree by families: `survivor_split` (every survivor class is hard or a multiple of 3), `half_census` / `half_census_all` / `hard_census_all` (each half has `2 ^ (n - 1)` classes at every level n ≥ 2; levels 2–4 by kernel receipts), `rowSurv_nodup`, the sheet-one identity `sheet_one_iff : quietN (n + 1) (3 * u) ↔ ∀ i, i + 2 ≤ n → d i (omegaCutWord 1 u) ≠ 2`, `sheet_one_census`, `sheet_two_children`, `gate_two_families`, `quiet_below_count_two_pow`; refuted: the sheet-one half is not three times the previous level (`refuted_scaled_level`) |
| `rA18b_kernel12.lean` | `R18B` | the kernel base raised from `3 ^ 7` to `3 ^ 12` and `3 ^ 13`: `quiet_below_three_pow_L : ∀ K, K < 3 ^ L → (quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4)`, `gate_below_three_pow_L`, `shadow_below_three_pow_L`, `cantorian_below_three_pow_L`, `erdos_receipt_L`, `surv_below_three_pow_L`, `kill_bound5_below_three_pow_L` (the kill bound `c (K) ≤ 3 * D K + 3` for every K below the base), `kill_column_max_thirteen : … → c ≤ 36` with the unique maximiser `maximiser_thirteen_unique` (K = 124984), `no_adjacent_below_three_pow_thirteen` (377 pairs, each with a member dead by column 23); the kernel receipts `quiet_twelve_mod`, the kill tables `kills_twelve`, `kills_thirteen`; level 14 withdrawn (the kernel table did not compile within the module budget) |
| `rA19c_audit3.lean` | `R19C` | the third vacuity audit (fifteen hypotheses of rounds 16c to 19 classified; `UstarIrrational → MahlerSharp → NoThinCore → NoNaturalPin`; `ScaledCompression ↔ ResidualGhostCompression`; `RelativeLock u ↔ GhostRay u`; `BankedWalls`, `ShadowCoreRides`, `ScaledCompression` are consequences of the gate; `UstarSocket`, `ExpWindowLaw`, `NegativeLaneEmpty`, `NoTowerDust` have no proved relation to the gate), the implication graph `hypothesis_graph` (47 conjuncts), the fourteen sufficient pairs `sufficient_pairs`, `gate_iff_positive_face`; `run_all_checks.py`: 45 scripts, 0 mismatches |
| `rA20a_crown3.lean` | `R20A` | the final crown: `ledger_equivalent_3` (26 forms equivalent to the gate), `ledger_stronger_3` and `ledger_audit3` (the stronger statements and the sufficient pairs), `ledger_refuted_3` (33 negated forms), `ledger_open_consequences_3`, `kernel_base_thirteen`, `shadow_ge_three_pow_thirteen`, `shadow_portrait_3` (22 conditions of a shadow), `the_remaining_proposition : R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf`, the comment block THE FINAL LEDGER (round 20) |
| `rA20b_census.lean` | `R20B` | (see above: the survivor tree by families) |
| `rA20c_towerdata.lean` | `R20C` | exact data of the tower family and the dust tree with kernel receipts: the level-26 dust (50 331 648 cores; the deepest core 2055224300626 is in the dust through level 75 and leaves at 76: `dust_deepest_one`), the first fires of the tower powers (sheet 1, core 53539: quiet through column 31, digit 2 at column 32: `fire_max_sheet_one`), `tower_half_below_three_pow_twelve`, `kill_bound_family_maximisers`; the note `scripts/ternary/RESEARCH_TOWER_FAMILY.md` |

```lean
-- R15D
def NoAdjacentShadows : Prop :=
  ∀ K : Nat, 1 ≤ K → ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1)))
theorem no_adjacent_iff_adjacent_ones : NoAdjacentShadows ↔ ∀ K, 1 ≤ K → R1D.quiet (4 ^ K) →
    ∃ i, d i (4 ^ K) = 1 ∧ d (i + 1) (4 ^ K) = 1
theorem no_adjacent_of_gate (h : R1D.Gate) : NoAdjacentShadows
theorem count_pairs_level (n) (hn : 1 ≤ n) :
    ((surv (n + 1)).filter (fun r => decide (r + 1 ∈ surv (n + 1)))).length = R5A.fib (n + 1)
theorem pair_children (n r) (hr) (hr1) :
    ((List.range 3).filter (fun t => decide (lift n r t ∈ surv (n + 2) ∧ lift n r t + 1 ∈ surv (n + 2)))).length
      = if d n (4 ^ r) = 0 then 2 else 1
theorem no_adjacent_below_three_pow_twelve : ∀ K, 1 ≤ K → K < 3 ^ 12 →
    ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 1)))
-- R16A
theorem six_exclusion_lane : R6A.SixExclusionLane
theorem gate_iff_stair_ustar : R1D.Gate ↔ R6A.ParityStaircaseLane ∧ R6A.UstarLane
theorem full_erdos_of_six_exclusions (H4 : Head4Fire) (H7 : Head1Fire) (HC : ResidualGhostCompression) :
    R1D.ErdosTernary2
def ResidualGhostCompression : Prop :=
  ∀ K σ u : Nat, 500 < K → K = 3 ^ σ * u → ¬ 3 ∣ u → R4D.Shadow K → GhostRay u
-- R16C
theorem surv_census (L : Nat) :
    ((List.range (3 ^ L)).filter (fun r => decide (SurvL L r))).length = 2 ^ L
theorem strata_ride_iff_shadow (m : Nat) : (∀ L, SurvL L (m % 3 ^ L)) ↔ R14B.EternallyShadowed m
theorem ustar_socket_iff_gate : ustar_socket ↔ R1D.Gate
theorem gate_of_socket_of_bridge (Hride : ShadowCoreRides) (Hsocket : UstarSocket) : R1D.Gate
-- R17A
def NegativeLaneEmpty : Prop := ∀ m : Nat, 0 < m → ∃ p : Nat, digit3Inv m p = 2
theorem all_integer_lane_classification (hpos : ∀ m, 5 ≤ m → ∃ p, d p (4 ^ m) = 2) (hneg : NegativeLaneEmpty) :
    ∀ s m, intShadowed s m ↔ ((s = 0 ∨ s = 1) ∧ m = 0) ∨ (s = 0 ∧ (m = 1 ∨ m = 4))
-- R17B
theorem dead118 (c : Nat) (h : c % 243 = 118) : d 5 (4 ^ c) = 2
theorem mem_rowSurv (n : Nat) (hn : 5 ≤ n) (c : Nat) (hc : c < 3 ^ n) :
    c ∈ rowSurv n ↔ (hard c ∧ quietN (n + 1) c)
theorem length_rowSurv (n : Nat) (hn : 5 ≤ n) : (rowSurv n).length = 2 ^ (n - 1)
theorem monoSurv729_iff (c : Nat) :
    monoSurv729 c ↔ (c % 729 ∈ rowSurv 6 ∨ c % 729 = 361 ∨ c % 729 = 604)
def RowExact (n : Nat) : Prop :=
  ∀ c : Nat, 5 ≤ c → hard c → c % 3 ^ n ∈ rowSurv n → ∃ j, n + 1 ≤ j ∧ d j (4 ^ c) = 2
theorem exact_row_tower (hTower : R15A.tailF_tower_primitive) (hRow : RowExact 5) : R1D.Gate
theorem row_two_children (n c : Nat) (_hn : 2 ≤ n) (_hc : c < 3 ^ n) (_hhard : hard c) (hq : quietN (n + 1) c) :
    ∃ u, u < 3 ∧ ¬ quietN (n + 2) (lift n c u) ∧ ∀ t, t < 3 → ¬ quietN (n + 2) (lift n c t) → t = u
-- R17C
theorem position_third (k : Nat) (hk : 2 ≤ k) : …          -- R16B.PositionThird k
theorem survivor_count (s : Nat) (hs : 1 ≤ s) : …           -- R16B.SurvivorCount s
theorem erdos_of_staircase_and_rgc (HS : R16B.StaircaseLaw) (HC : R16A.ResidualGhostCompression) :
    R1D.ErdosTernary2
theorem gate_of_rgc_and_no_natural_pin (HC : R16A.ResidualGhostCompression) (H : R16B.NoNaturalPin) :
    R1D.Gate
-- R17D
def DustCertificate (K : Nat) : Prop :=
  ∃ s core : Nat, K = 3 ^ s * core ∧ ¬ 3 ∣ core ∧
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧ …
theorem one_lane (K : Nat) (hK : 1 ≤ K) : (∃ p : Nat, d p (4 ^ K) = 2) ∨ DustCertificate K
theorem dust_certificate_iff (K : Nat) : DustCertificate K ↔ 1 ≤ K ∧ R1D.quiet (4 ^ K)
theorem gate_of_one_lane : R1D.Gate ↔ ¬ ∃ K : Nat, 5 ≤ K ∧ DustCertificate K
theorem floor_identity : R1D.Gate ↔ ∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false
theorem dust_immortal : ∀ m : Nat, 3 ≤ m → ∃ c : Nat, 0 < c ∧ DustAt m c
-- R19A
theorem quiet_two_mul (x : Nat) (hx : quiet x) : quiet (2 * x) ↔ x = 0
theorem quiet_add_iff (x y : Nat) (hx : quiet x) (hy : quiet y) :
    quiet (x + y) ↔ ∀ p, ¬ (d p x = 1 ∧ d p y = 1)
theorem quiet_square_iff (x : Nat) (hx : quiet x) : quiet (x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a)
theorem odd_even_exponents : ∀ n, 1 ≤ n → quiet (2 ^ n) → ¬ quiet (4 ^ n)
theorem quiet_square_root : ∀ K, quiet (4 ^ K) → K = 0 ∨ ¬ quiet (2 ^ K)
theorem erdos_iff_not_quiet : R1D.ErdosTernary2 ↔ ∀ n, 9 ≤ n → ¬ quiet (2 ^ n)
theorem no_two_consecutive_quiet_powers : ∀ n, 1 ≤ n → ¬ (quiet (2 ^ n) ∧ quiet (2 ^ (n + 1)))
theorem two_pairs_kill (x y : Nat) (hx : quiet x) (hy : quiet y) (p : Nat) (h : ∀ q < p, pairs x y q ≤ 1)
    (hp : pairs x y p = 2) : d p (x * y) = 2
theorem quiet_four_mul_iff (x : Nat) (hx : quiet x) : quiet (4 * x) ↔ ∀ p, ¬ (d p x = 1 ∧ d (p + 1) x = 1)
theorem quiet_iff_bval (x : Nat) : quiet x ↔ ∃ s, x = R4B.bval s
-- R18D
def RelativeLock (u : Nat) : Prop := ∀ q, ∃ S, ∀ s, S ≤ s → (3 : Int) ^ (s + q) ∣ worldtraceWitness u s
def MahlerSharp : Prop :=
  ¬ ∃ a u, a < 9 ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ u ∧
    (∀ q, ∃ S, ∀ s, S ≤ s → (3 : Int) ^ (s + q) ∣ (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1) - (6 * (a : Int) - 27) * (3 : Int) ^ s))
def ScaledCompression : Prop :=
  ∀ K σ u, 500 < K → K = 3 ^ σ * u → ¬ 3 ∣ u → R4D.Shadow K → RelativeLock u
theorem gate_of_mahler_and_compression (H : MahlerSharp) (HC : ScaledCompression) : R1D.Gate
theorem lock_rigid (u v : Nat) (hu : RelativeLock u) (hv : RelativeLock v) (h : worldtraceHead u = worldtraceHead v) :
    u = v
theorem pair_read_fire_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4 ^ T < 3 ^ (j + 2))
    (hkill : 18 ≤ (4 ^ T * u * 16) % 27) : d (j + 4) (4 ^ (T + 3 ^ (j + 1) * u)) = 2
-- R18C
def GhostRay (u : Nat) : Prop :=            -- R16A
  ∀ k : Nat, 3 ≤ k → 3 ^ (k - 1) ≤ (e (k - 1) * u) % 3 ^ k ∧ (e (k - 1) * u) % 3 ^ k < 2 * 3 ^ (k - 1)
theorem ghost_iff_linear (u : Nat) :
    R16A.GhostRay u ↔ ∀ n : Nat, 3 ≤ n → (2 * (e (n - 1) * u) + 9) % 3 ^ n = (2 * ((e 1 * u) % 9)) % 3 ^ n
theorem ghost_rigid {u v : Nat} (hu : R16A.GhostRay u) (hv : R16A.GhostRay v)
    (h : (e 1 * u) % 9 = (e 1 * v) % 9) : u = v
theorem ghost_unique_mod_nine {u t : Nat} (hu : R16A.GhostRay u) (ht : t ≠ 0) : ¬ R16A.GhostRay (u + 9 * t)
theorem ghost_iff_dust_and_dodge (u : Nat) (hfree : u % 3 = 1 ∨ u % 3 = 2) :
    R16A.GhostRay u ↔ R15A.omega_diagonal_survivor_dust u ∧ WindowDodge u
theorem gate_of_no_natural_ghost (HC : R16A.ResidualGhostCompression)
    (H : ∀ u : Nat, ¬ 3 ∣ u → 5 ≤ u → R16A.GhostRay u → ¬ WindowDodge u) : R1D.Gate
theorem every_exponent_fires (K : Nat) (hK : 0 < K) : (∃ p, d p (4 ^ K) = 2) ∨ WindowCleanDust K
-- R19B
def TowerHalf : Prop :=
  ∀ s core : Nat, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) →
    ∃ p : Nat, d p (4 ^ (3 ^ s * core)) = 2
theorem gate_iff_row_and_tower_half : R1D.Gate ↔ R17B.RowExact 5 ∧ TowerHalf
theorem tower_primitive_exact_iff : TowerPrimitiveExact ↔ TowerHalf
theorem tower_primitive_exact_of_verbatim (h : R15A.tailF_tower_primitive) : TowerPrimitiveExact
theorem dust_seven_fourteen : DustAt 14 7 ∧ ¬ DustAt 15 7
-- R20B
theorem survivor_split (n : Nat) (hn : 2 ≤ n) (c : Nat) (_hc : c < 3 ^ n) :
    ((R17B.hard c ∧ quietN (n + 1) c) ∨ (3 ∣ c ∧ quietN (n + 1) c)) ↔ quietN (n + 1) c
theorem half_census (n : Nat) (hn : 5 ≤ n) :
    ((List.range (3 ^ n)).filter (fun c => decide (3 ∣ c) && quietB (n + 1) c)).length = 2 ^ (n - 1)
theorem sheet_one_iff (n u : Nat) : quietN (n + 1) (3 * u) ↔ ∀ i, i + 2 ≤ n → d i (R8C.omegaCutWord 1 u) ≠ 2
theorem gate_two_families :
    R1D.Gate ↔ (∀ c, 5 ≤ c → R17B.hard c → ∃ p, d p (4 ^ c) = 2) ∧ (∀ u, 1 ≤ u → ∃ p, d p (4 ^ (3 * u)) = 2)
-- R18B (L = 12 or 13)
theorem quiet_below_three_pow_L : ∀ K, K < 3 ^ L → (R1D.quiet (4 ^ K) ↔ K = 0 ∨ K = 1 ∨ K = 4)
theorem gate_below_three_pow_L : ∀ K, 5 ≤ K → K < 3 ^ L → ∃ p, d p (4 ^ K) = 2
theorem kill_bound5_below_three_pow_L : ∀ K, 5 ≤ K → K < 3 ^ L → ∃ p, p ≤ 3 * R4A.D K + 3 ∧ d p (4 ^ K) = 2
theorem maximiser_thirteen_unique : ∀ K, K < 3 ^ 13 → R4A.killColumn K = some 36 → K = 124984
theorem no_adjacent_below_three_pow_thirteen : ∀ K, 1 ≤ K → K < 3 ^ 13 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1)))
-- R19C
def PositiveFace : Prop :=
  ∀ a t : Nat, t % 3 = 1 → 3 ^ a * t ≠ 1 → 3 ^ a * t ≠ 4 → ∃ p : Nat, d p (4 ^ (3 ^ a * t)) = 2
theorem sufficient_pairs :
    ((R18D.MahlerSharp ∧ R18D.ScaledCompression) → R1D.Gate) ∧
    ((R18D.MahlerSharp ∧ R16A.ResidualGhostCompression) → R1D.Gate) ∧
    ((R16A.ResidualGhostCompression ∧ R16B.NoNaturalPin) → R1D.Gate) ∧ …   -- fourteen pairs
-- R20A
theorem kernel_base_thirteen : ∀ K : Nat, 5 ≤ K → K < 3 ^ 13 → ∃ p : Nat, d p (4 ^ K) = 2
theorem shadow_ge_three_pow_thirteen (m : Nat) (hm : 5 ≤ m) (h : R4D.Shadow m) : 3 ^ 13 ≤ m
theorem ledger_equivalent_3 : (R1D.ErdosTernary2 ↔ R1D.Gate) ∧ (R2B.TreeGate ↔ R1D.Gate) ∧ (R8C.TailF ↔ R1D.Gate) ∧ …
theorem ledger_refuted_3 : ¬ R8A.TwoadicLaw ∧ ¬ (∀ x, R8A.quiet x → 1 ≤ x → R8A.v2 x ≤ R4A.D x + 8) ∧ ¬ R4A.KillBound ∧ …
theorem ledger_open_consequences_3 :
    (R1D.Gate → R15D.NoAdjacentShadows) ∧ (R1D.Gate → ∀ n : Nat, 5 ≤ n → R17B.RowExact n) ∧ …
theorem the_remaining_proposition : R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf
-- R20C
theorem dust_deepest_one :
    R17D.DustAt 75 2055224300626 ∧ ¬ R17D.DustAt 76 2055224300626 ∧ 3 ^ 25 ≤ 2055224300626 ∧ 2055224300626 < 3 ^ 26
theorem tower_half_below_three_pow_twelve : ∀ s u : Nat, 1 ≤ s → 3 ^ s * u < 3 ^ 12 →
    ¬ 3 ∣ u → (u % 9 = 4 ∨ u % 9 = 7) → ∃ p : Nat, d p (4 ^ (3 ^ s * u)) = 2
-- R16B
theorem collapse_level5_slice :
    2 * Lam 5 % 243 = 113 ∧
    (∀ core : Nat, (2 * Lam 5 * core + 7) % 243 = 0 → core % 243 = 58) ∧
    (∀ core : Nat, (2 * Lam 5 * core + 1) % 243 = 0 → core % 243 = 43)
def StaircaseLaw : Prop :=
  ∀ s core : Nat, 3 ≤ s →
    ((2 * Lam (2 * s + 3) * core + 7) % 3 ^ (2 * s + 3) = 0 ∨
     (2 * Lam (2 * s + 3) * core + 1) % 3 ^ (2 * s + 3) = 0) →
    FirstFireAt (4 ^ (3 ^ s * core)) (stairRow s)
def NoNaturalPin : Prop := ¬ ∃ u m' : Nat, (m' = 7 ∨ m' = 1) ∧ R6A.Thin 1 m' u
```

Data of the adjacent-shadow seat (exact arithmetic, `scripts/r15d_research.py`, `scripts/r15d_check.py`): 1597
pairs (K, K+1) with both quiet below column 16 (fib 17), every pair has K ≡ 0 [MOD 3] and K ≡ 0 or 3
[MOD 9]; the deepest pair K = 10905609 is killed at columns 28 and 36; no finite-depth law of the lane
separates the pairs (all 1597 satisfy the kill bound `c ≤ 3 * D + 3` and the forced-loud-neighbour laws), so
`NoAdjacentShadows` is an open consequence of the gate, not a route to it.

The exact row lattice (found in round 17; the Lean module is the seat `r17b`): the hard family
(`K ≡ 1 or 4 [MOD 9]`) has exactly `2 ^ (n − 1)` classes below `3 ^ n` whose powers are quiet through digit n
(16 below 243, 32 below 729, 64 below 2187, 128 below 6561). The monolith's lists
(`tailF_row_survivor_class`, `…_mod729`, `…_mod2187`, 17 / 34 / 68 classes) carry dead classes: 118
(digit 5 of `4 ^ 118` is 2) and its lifts 361, 604, 1819, 2062. Its fire lists are missing the class
`K ≡ 118 [MOD 243]`.

## Corrections to the monolith found by the lane (each one a Lean theorem)

1. The row-survivor lists of `GSTTailFFourthDimension.lean` (17 classes modulo 243, 34 modulo 729, 68 modulo 2187)
   carry dead classes: 118 and its lifts 361, 604, 1819, 2062 have the digit 2 at position 5
   (`R17B.dead118`, `R17B.dead_extra`, `R17B.mono_118_facts`); the exact lists have 16, 32, 64, 128 classes
   (`R17B.mem_rowSurv`, `R17B.length_rowSurv`), and the fire list modulo 243 is missing the class 118.
2. `socket_iff_gap` of `GSTUSTARSocket.lean` is a tautology as stated (its right side is witnessed by `w = 0`);
   the corrected form carries `1 ≤ w` (`R16C.socket_iff_gap`, `R16C.socket_iff_gap_monolith`).
3. The tower primitive's fire bound `s + 2` is not a consequence of the gate; the exact form fires at depth
   `s + 1` and is equivalent to the tower half of the gate (`R19B.TowerPrimitiveExact`,
   `R19B.tower_primitive_exact_iff`, `R19B.receipt_sheet_row_22`); the verbatim primitive implies it.
4. The survivor dust is not the tower half: a core can sit in the dust through level 14 while its sheet-1 power
   fires (`R19B.refuted_dust_gives_quiet_sheet`, core 7, position 4 of `4 ^ 21`).
5. `negExp n L = (3 ^ L − n) % 3 ^ L` holds for `n ≤ 3 ^ L` only (`R17A.negExp_mirror_mod`).
6. The rider window's natural quotient form is false (smallest counterexample `(a, σ, u) = (7, 0, 20)`); the
   residue form is ported (`R16A`).
7. The earlier rounds: `KillBound` for every `K ≥ 1` is false at K = 1 (`R7C.kill_bound_refuted`), `TwoadicLaw`
   is false at x = 711830699769856 (`R12B.twoadic_law_refuted`), the climb from five is false at K = 7
   (`R12B.climb_from_five_refuted`).

## State at the end of round 20

64 modules, 3260 theorems, 2753 audited declarations, every module green in the lane's workflow with only the
standard axioms; 45 exact-arithmetic check scripts with 0 mismatches (`scripts/run_all_checks.py`). The gate
`R1D.Gate` is not proved and not refuted. Its smallest proved form is
`R20A.the_remaining_proposition : R1D.Gate ↔ R17B.RowExact 5 ∧ R19B.TowerHalf`; both halves hold below the
kernel base `3 ^ 13` (`R20A.kernel_base_thirteen`, `R20C.tower_half_below_three_pow_twelve`). Every other
statement of the lane is either proved without hypothesis, proved equivalent to the gate, proved to imply the
gate, refuted, or listed as an open consequence of the gate in the final ledger of `rA20a_crown3.lean`.

## Closed statements (no unproved hypothesis)

```lean
-- R1A
theorem roof_descent (r t L : Nat) (h : 4 ^ r < 3 ^ (L + 1)) (hq : quiet (4 ^ (r + 3 ^ L * t))) : quiet (4 ^ r)
theorem least_counterexample_no_cut (m : Nat) (hm : 5 ≤ m) (hq : quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) (L : Nat) : ¬ ProperCut m L
-- R1B
theorem digit_mul_four (y : Nat) (hy : quiet y) (i : Nat) : d (i + 1) (4 * y) = d (i + 1) y + d i y
theorem quiet_mul_four_iff (y : Nat) (hy : quiet y) : quiet (4 * y) ↔ ∀ i, ¬ (d i y = 1 ∧ d (i + 1) y = 1)
theorem div_four_iff (x y : Nat) (hx : x = 4 * y) : quiet y ↔ ∀ k, alt x k = 0 ∨ alt x k = 1
theorem alt_bad_loud (x y : Nat) (hx : x = 4 * y) (k : Nat) (h : ∀ j ≤ k, alt x j = 0 ∨ alt x j = 1)
    (h0 : alt x (k + 1) ≠ 0) (h1 : alt x (k + 1) ≠ 1) : d k y = 2
-- R1C
theorem quiet_iff_finite (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ quietN (2 * K) K
theorem quiet_iff_surv (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ K ∈ surv (2 * K)
theorem quiet_block_bound (n N : Nat) :
    ((List.range N).filter (fun K => quietB (n + 1) K)).length ≤ 2 ^ n * (N / 3 ^ n + 1)
theorem quiet_exponents_bound (n N : Nat) (l : List Nat) (hl : l.Nodup)
    (h : ∀ K ∈ l, K < N ∧ quiet (4 ^ K)) : l.length ≤ 2 ^ n * (N / 3 ^ n + 1)
-- R1D
theorem odd_loud (n : Nat) (hn : n % 2 = 1) : noTernaryTwo (2 ^ n) = false
theorem quiet_iff_no_two (x : Nat) : quiet x ↔ noTernaryTwo x = true
theorem loud_below_nine : ∀ n, n < 9 → n ≠ 0 → n ≠ 2 → n ≠ 8 → noTernaryTwo (2 ^ n) = false
-- R2A
theorem block_digits (r t L i : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) (hi : i ≤ L) :
    d (L + 1 + i) (4 ^ (r + 3 ^ L * t)) = d i ((4 ^ r * t * e L) % 3 ^ (L + 1))
theorem copied_roof_two (r t L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) (ht : t % 3 = 2) :
    d (L + 1) (4 ^ (r + 3 ^ L * t)) = 2
theorem guarded_no_cut (n L : Nat) : ¬ ProperCut (guarded n) L
-- R2B
theorem least_portrait (m : Nat) (hm : 5 ≤ m) (hq : quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) :
    6 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ m ∈ surv (2 * m) ∧ (∀ n, m % 3 ^ n ∈ surv (n + 1)) ∧
    ∀ L, ¬ ProperCut m L
theorem quiet_below_three_pow (n : Nat) (l : List Nat) (hl : l.Nodup)
    (h : ∀ K ∈ l, K < 3 ^ (n + 1) ∧ quiet (4 ^ K)) : l.length ≤ 2 ^ (n + 2)
-- R3A
theorem low_digit_lift (K j a : Nat) (ha : a = 1 ∨ a = 2) (h : K % 3 ^ (j + 1) = a * 3 ^ j) : d (j + 1) (4 ^ K) = a
theorem loud_of_lowest_two (K j : Nat) (h : K % 3 ^ (j + 1) = 2 * 3 ^ j) : ¬ R1A.quiet (4 ^ K)
theorem least_descent_column (m : Nat) (hm : 6 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) :
    ∃ k, (∀ j ≤ k, R1B.alt (4 ^ m) j = 0 ∨ R1B.alt (4 ^ m) j = 1) ∧ d k (4 ^ (m - 1)) = 2
```

## The remaining proposition

Everything above is unconditional. The following implications have an unproved hypothesis; the three forms of
that hypothesis are equivalent, and none of them is proved in this repository:

```lean
def Gate : Prop := ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)                       -- R1D
def TreeGate : Prop := ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K)                 -- R2B
def ErdosTernary2 : Prop := ∀ n, 9 ≤ n → noTernaryTwo (2 ^ n) = false   -- R1D (the monolith's statement)

theorem erdos_ternary_2_of_gate (hgate : Gate) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2 ^ n) = false   -- R1D
theorem erdos_ternary_2_iff_tree_gate : ErdosTernary2 ↔ TreeGate                                         -- R2B
theorem erdos_ternary_2_of_faces (h1 : ∀ v, 2 ≤ v → v ≠ 4 → ¬ quiet (4 ^ (3 * v + 1)))
    (h0 : ∀ v, 1 ≤ v → ¬ quiet (4 ^ (3 * v))) : ErdosTernary2                                             -- R1D
-- selector certificates (R1A, R3A): hypotheses not proved here
theorem gate_of_cut_selector
    (hsel : ∀ m, 5 ≤ m → quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) → ∃ L, ProperCut m L) :
    ∀ K, 5 ≤ K → ¬ quiet (4 ^ K)
theorem gate_of_state_selector
    (hsel : ∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
      ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) : ∀ K, 5 ≤ K → ¬ R1A.quiet (4 ^ K)   -- R3A
```

Why the two bridges of the bypass plan do not discharge it:

* Bridge A (a proper cut for the least counterexample) cannot be a universal selector: `R2A.guarded_no_cut`
  proves that no exponent `858 + Σ_{j=7}^{7+n} 3 ^ j` has a proper cut, for every n. The cut selector is
  therefore an additional hypothesis, not a theorem.
* Bridge B as written in the plan ("X / 4 is quiet iff every maximal run of 1s in X has even length") is
  false. The exact law is `R1B.div_four_iff`: for X = 4 * Y, Y is quiet iff every alternating state
  `alt X k` (`alt X 0 = 0`, `alt X (k+1) = d k X - alt X k`) is 0 or 1. The run form of this condition is:
  every maximal block of nonzero digits of X contains an even number of 1s, and every 2 in the block is
  preceded inside the block by an odd number of 1s (checked on all Y < 20000; not formalised).

## Data seat (exact arithmetic, not Lean)

`scripts/ternary/research/RESEARCH_KILL_COLUMNS.md` (session workspace): the survivor tree to depth 16, the
kill column c(K) (first column with digit 2) for every K < 3 ^ 12 and for the depth-12 nodes, and the proper
cuts of the exponents below 10 ^ 6. Facts: only 0, 1, 4 are quiet below 3 ^ 16 = 43046721; 15.0148 % of the
exponents below 10 ^ 6 have a proper cut, and the cut descent never kills above column 7; the kill gaps
c(K) − 13 of the depth-12 nodes fit a geometric law with no detectable dependence on K. Candidate universal
statement with zero violations below 3 ^ 16: `c(K) ≤ 3 * D(K) + 3`, where D(K) is the number of ternary
digits of K. It implies `Gate` because `3 * D(K) + 3 ≤ 2 * K` for K ≥ 5. It is a conjecture.

## Audit

Independent exact-arithmetic audits (session workspace, `scripts/ternary/audit/`) translated the theorems of
`r1a_roof`, `r1c_tree_gate`, `r1d_statement` (83), `r1b_runs`, `r2a_guarded`, `r2b_least` (67) and `r3a_descent`
(9) to Python and tested them on large samples: 158 MATCH, 0 MISMATCH, 1 UNTESTED on real instances
(`R3A.gate_of_state_selector`, an implication whose hypothesis has no real instance). Defects found and fixed: the
cut selector of `r1a_roof.lean` first ranged over all m ≥ 5 without a smaller quiet exponent, which made its
hypothesis unsatisfiable (it now ranges over the quiet ones); four comment errors.
