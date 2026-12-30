# GSTFourPowerHappyProvider.lean (238 lines) PASS | imports: GSTFourPowerDirectExistence, GSTFourPowerDirectHappyBridge, GSTFourPowerDirectResidue, GSTFourPowerDirectResidue27, GSTFourPowerDirectResidue81, GSTFourPowerExponentTritObstruction, GSTFourPowerAffineTwoTritClassifier, GSTFourPowerAffinePeelClassifier, GSTFourPowerDirectFailedRelocationState, GSTFourPowerDirectChat2Application | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- def CommonTwoGeThree (K : Nat) : Prop := ∃ p : Nat, 3 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2 [L21]
- def PrefixHitGeThree (K : Nat) : Prop := ∃ p : Nat, 2 ≤ p ∧ digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) ∧ exponentTrit K p = 2 - digit3 (4^(exponentPrefix K p)) (p+1) [L29]
- theorem commonTwoAt_ge_three_to_physical_happy (K p : Nat) (hp : 3 ≤ p) (hs : digit3 (4^K) p = 2) (ht : digit3 (4^(K+1)) p = 2) : HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L42]
- theorem commonTwoGeThree_to_physical_happy_ge_three (K) (h : CommonTwoGeThree K) : ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L79]
- theorem row_three_commonTwoGeThree_of_mod27_classes (K) (hres : K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) : CommonTwoGeThree K [L89] (witness p = 3)
- theorem row_four_commonTwoGeThree_of_mod81_classes (K) (hres : RowFourClass (K % 81)) : CommonTwoGeThree K [L97] (witness p = 4)
- theorem commonTwoGeThree_of_prefix_killing_trit (K p : Nat) (hp : 2 ≤ p) (heq : digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1)) (hkill : exponentTrit K p = 2 - digit3 (4^(exponentPrefix K p)) (p+1)) : CommonTwoGeThree K [L105]
- theorem commonTwoGeThree_of_prefixHitGeThree (K) (hHit : PrefixHitGeThree K) : CommonTwoGeThree K [L123]
- theorem no_commonTwoGeThree_exponent_trit_obstruction (K p : Nat) (hp : 2 ≤ p) (hNo : ¬ CommonTwoGeThree K) (heq : prefix pair equal) : exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1) [L132]
- theorem happy_ge_three_of_mod27_row_three (K) (hres : mod-27 class) : ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L147]
- theorem happy_ge_three_of_mod81_row_four (K) (hres : RowFourClass (K % 81)) : ∃ p, 3 ≤ p ∧ HappyCell .. [L158]
- theorem happy_ge_three_of_prefixHitGeThree (K) (hHit : PrefixHitGeThree K) : ∃ p, 3 ≤ p ∧ HappyCell .. [L168]
- theorem four_power_happy_ge_three_from_commonTwoGeThree (hProvider : ∀ K : Nat, 8 ≤ K → CommonTwoGeThree K) (K : Nat) (hK : 8 ≤ K) : ∃ p, 3 ≤ p ∧ HappyCell .. [L180]
- theorem four_power_happy_ge_three_from_prefixHitGeThree (hProvider : ∀ K : Nat, 8 ≤ K → PrefixHitGeThree K) (K) (hK : 8 ≤ K) : ∃ p, 3 ≤ p ∧ HappyCell .. [L192]
- def FourPowerHappyGeThreeFromMonolith : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L203]   <-- OPEN (named target)
Purpose: row-controlled transport (row ≥ 3) from CommonTwo to HappyCell; three sufficient routes for the Happy provider: mod-27 classes, mod-81 classes, prefix-hit engine.

# GSTFourPowerMultiscaleRenormalization.lean (107 lines) FAIL — line 72:4: error: Type mismatch: After simplification, term | imports: GSTFourPowerDirectResidue | same opts | namespace same | sorry 0 native_decide 0
- def scaleOrbit (m : Nat) : Nat → Nat | 0 => 0 | q+1 => 4^(3^m) * scaleOrbit m q + lteCoeff m [L15]
- theorem scaleOrbit_exact (m : Nat) : ∀ q : Nat, 4^(3^m * q) = 1 + 3^(m+1) * scaleOrbit m q [L20]
- theorem scaleOrbit_mod_three (m : Nat) : ∀ q : Nat, scaleOrbit m q % 3 = q % 3 [L40]
- theorem scaleOrbit_three_mul (m q : Nat) : scaleOrbit m (3*q) = 3 * scaleOrbit (m+1) q [L51]   <-- FAILS at L72 inside this proof
- theorem scaleOrbit_zero_succ (q : Nat) : scaleOrbit 0 (q+1) = 4 * scaleOrbit 0 q + 1 [L77]
- theorem scaleOrbit_one_succ (q : Nat) : scaleOrbit 1 (q+1) = 64 * scaleOrbit 1 q + 7 [L83]
- theorem scaleOrbit_one_point (m : Nat) : scaleOrbit m 1 = lteCoeff m [L88]
- theorem coarse_power_factorization (m q : Nat) : 4^(3^m*q) = 1 + 3^(m+1) * scaleOrbit m q [L94]
FAIL analysis (L69-73): after `hmul : 3^(m+1) * scaleOrbit m (3*q) = 3^((m+1)+1) * scaleOrbit (m+1) q` the step `simpa [Nat.pow_succ, Nat.mul_assoc] using hmul` must match the goal `3^(m+1) * scaleOrbit m (3*q) = 3^(m+1) * (3 * scaleOrbit (m+1) q)`; the simp set rewrites `3^((m+1)+1)` and `3^(m+1)` into products of `3^m` and associates them, but the two sides end in different normal forms (simp's `Nat.pow_succ` is `a^(b+1) = a^b * a`, so hmul's RHS becomes `3^m * 3 * (3 * s)` while the goal's RHS becomes `3^m * 3 * (3 * s)` only up to a commutation simp does not perform). One-line repair plausible (UNVERIFIED, no Mathlib locally): `rw [hmul]; rw [Nat.pow_succ]; ring` — ring cannot see powers, so `Nat.pow_succ` must be applied first.

# GSTFourPowerNo22Magnitude.lean (108 lines) PASS | imports: GSTFourPowerDirectResidue | same opts | namespace same | sorry 0 native_decide 0
- def No22Ternary (X : Nat) : Prop := ∀ j : Nat, ¬ (digit3 X j = 2 ∧ digit3 X (j+1) = 2) [L11]
- theorem digit3_div_three_pow_shift (X q j : Nat) : digit3 (X / 3^q) j = digit3 X (q+j) [L16]
- theorem no22_div_three_pow (X q : Nat) (hno : No22Ternary X) : No22Ternary (X / 3^q) [L21]
- theorem no22_low_pair_le_seven (X : Nat) (hno : No22Ternary X) : X % 9 ≤ 7 [L34]
- theorem no22_nine_power_bound (X m : Nat) (hX : X < 9^m) (hno : No22Ternary X) : 8 * X ≤ 7 * (9^m - 1) [L66]
Purpose: the archimedean density constant 7/8 for the no-22 language (alternating word 21 21 ... is extremal).
