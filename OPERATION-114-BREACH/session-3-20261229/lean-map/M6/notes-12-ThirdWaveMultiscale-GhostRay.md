# GSTFourPowerThirdWaveMultiscaleBridge.lean (342 lines) UNRESOLVED (imports GSTFourPowerMultiscaleRenormalization which FAILS at L72) | imports: GSTFourPowerMultiscaleRenormalization, GSTFourPowerAffineRenormalizedOrbit | set_option maxRecDepth 1000000, maxHeartbeats 100000000 (10x the usual) | namespace same | sorry 0 native_decide 0
- theorem scaleOrbit_zero_eq_affineOrbit (q : Nat) : scaleOrbit 0 q = affineOrbit q [L17]
- theorem scaleOrbit_one_eq_renormOrbit (q : Nat) : scaleOrbit 1 q = renormOrbit q [L26]
- theorem affineOrbit_three_mul_multiscale (q : Nat) : affineOrbit (3*q) = 3 * scaleOrbit 1 q [L37]  (uses scaleOrbit_three_mul — the FAILING theorem of the import)
- theorem affineOrbit_three_mul_add_one_multiscale (q : Nat) : affineOrbit (3*q+1) = 1 + 12 * scaleOrbit 1 q [L43]
- theorem affineOrbit_three_mul_add_two_multiscale (q : Nat) : affineOrbit (3*q+2) = 5 + 48 * scaleOrbit 1 q [L50]
- theorem tail3_affineOrbit_three_mul_multiscale (q) : tail3 (affineOrbit (3*q)) = scaleOrbit 1 q [L57]
- theorem tail3_affineOrbit_three_mul_add_one_multiscale (q) : tail3 (affineOrbit (3*q+1)) = 4 * scaleOrbit 1 q [L64]
- theorem tail3_affineOrbit_three_mul_add_two_multiscale (q) : tail3 (affineOrbit (3*q+2)) = 16 * scaleOrbit 1 q + 1 [L72]
- theorem noCommonTwo_three_mul_scale_iff (q) : (¬ CommonTwo (3*q)) ↔ BadChannel 0 (scaleOrbit 1 q) [L79]
- theorem noCommonTwo_three_mul_add_one_scale_iff (q) : (¬ CommonTwo (3*q+1)) ↔ BadChannel 1 (4 * scaleOrbit 1 q) [L85]
- theorem noCommonTwo_three_mul_add_two_scale_iff (q) : (¬ CommonTwo (3*q+2)) ↔ BadChannel 3 (16 * scaleOrbit 1 q + 1) [L91]
- def ThirdWaveNoCommonDescent : Prop := (∀ q, ¬ CommonTwo (3*q) → ¬ CommonTwo q) ∧ (∀ q, ¬ CommonTwo (3*q+1) → ¬ CommonTwo q) ∧ (∀ q, ¬ CommonTwo (3*q+2) → ¬ CommonTwo q) [L97]
- def MultiscaleBranchBadDescent : Prop := (∀ q, BadChannel 0 (scaleOrbit 1 q) → BadChannel 1 (scaleOrbit 0 q)) ∧ (∀ q, BadChannel 1 (4 * scaleOrbit 1 q) → BadChannel 1 (scaleOrbit 0 q)) ∧ (∀ q, BadChannel 3 (16 * scaleOrbit 1 q + 1) → BadChannel 1 (scaleOrbit 0 q)) [L103]
- theorem thirdWaveNoCommonDescent_iff_multiscale : ThirdWaveNoCommonDescent ↔ MultiscaleBranchBadDescent [L116]
- theorem cubic_reference_transport (n h p e a : Nat) (hp : 1 ≤ p) (H : 4^n % 3^(p+1) = (4^h + e * 3^p) % 3^(p+1)) : 4^(3*n+a) % 3^(p+2) = (4^(3*h+a) + e * 3^(p+1)) % 3^(p+2) [L177]
- theorem cubic_cone_commonTwo (s b r : Nat) (hs : 1 ≤ s) (hb : b % 3 = 2) (hsmall : 4^(r+1) < 3^(s+1)) : CommonTwo (3^s * b + r) [L303]   (UNCONDITIONAL: a scale-s exponent with trit 2 and small reference powers is common-two at row s+1)
Purpose: identify the affine/renormalized orbits with the multiscale scaleOrbit at scales 0 and 1; restate the descent hypothesis in bad-channel coordinates; cubing transport of a reference; the cubic-cone kill.

# GSTFourPowerThirdWaveMultiscaleClosure.lean (107 lines) UNRESOLVED (imports the bridge) | imports: GSTFourPowerThirdWaveMultiscaleBridge | set_option maxRecDepth 1000000, maxHeartbeats 100000000 | namespace same | sorry 0 native_decide 0
- private commonTwo_5 (row 2), _6 (row 2), _8 (row 4), _9 (row 7), _10 (row 10), _11 (row 10), _12 (row 10), _13 (row 14), _14 (row 2), _21 (row 5), _22 (row 6), _23 (row 2) [L12-46]
- private theorem commonTwo_small (K : Nat) (hK5 : 5 ≤ K) (hK15 : K < 15) (hK7 : K ≠ 7) : CommonTwo K [L48]
- theorem fourPowerDirectExistence_of_thirdWaveNoCommonDescent (hDesc : ThirdWaveNoCommonDescent) : FourPowerDirectExistence [L67]   <-- OPEN HYPOTHESIS hDesc (descent of a counterexample to its ternary parent)
Purpose: strong induction on K/3: if a no-common-two exponent descends to its ternary parent, only the finite base cases remain (discharged by witnesses).

# GSTGhostRayExclusion.lean (263 lines) PASS | imports: Mathlib, GSTTowerFire, GSTDiagonalRead, GSTTheAct, GSTClimbInfiniteFamily | set_option maxHeartbeats 20000000 | namespace GSTGhostRay | sorry 0 native_decide 0
- def GhostRay (u : Nat) : Prop := ∀ k : Nat, 3 ≤ k → 3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1) [L46]  (c s = (4^(3^s)-1)/3^(s+1))
- theorem c_eq_lteCoeff (n : Nat) : GSTTowerFire.c n = GSTCanonicalTailLTE.lteCoeff n [L56]
- theorem c_stable (v w : Nat) (hw : v ≤ w) : GSTTowerFire.c w % 3^(v+1) = GSTTowerFire.c v % 3^(v+1) [L67]
- theorem ghost_residue_shape (u : Nat) (hg : GhostRay u) : ∀ k : Nat, 3 ≤ k → 2 * ((GSTTowerFire.c (k-1) * u) % 3^k) + 9 = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^k [L83]
- theorem ghost_congruence (u) (hg : GhostRay u) (k : Nat) (hk : 3 ≤ k) : ∃ m : Nat, 2 * (GSTTowerFire.c (k-1) * u) + 9 = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^k * m [L143]
- theorem ghost_tower_lock (u) (hg) (s : Nat) (hs : 2 ≤ s) : ∃ m : ℤ, (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1) - (2*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9) * (3:ℤ)^(s+1)) = (3:ℤ)^(2*s+2) * m [L157]
- theorem ghost_witness (u) (hg) (s) (hs : 2 ≤ s) : ∃ m : ℤ, (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1) - ((6*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27) * (3:ℤ)^s)) = (3:ℤ)^(2*s+2) * m [L182]
- theorem ghost_convergence (u) (hg : GhostRay u) : ∀ (k : Nat), ∃ S : Nat, ∀ s : Nat, S ≤ s → (3:ℤ)^k ∣ (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1) - ((6*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27) * (3:ℤ)^s)) [L196]
- theorem ghost_head_unit (u : Nat) (h3 : ¬ 3 ∣ u) : ¬ 3 ∣ (GSTTowerFire.c 1 * u) % 9 [L210]
- theorem exists_three_free_decomp : ∀ (fuel K : Nat), 1 ≤ K → K ≤ fuel → ∃ s u : Nat, K = 3^s * u ∧ ¬ 3 ∣ u [L230]
Purpose: Worldtrace ghost ray → all-ones tail shape → finite congruence → tower lock → a witness integer divisible by every power of 3. NOTE: the header invokes an external input (Mahler) but NO hypothesis of that kind is stated in this file; the "obsolete fixed-precision/two-input terminal socket has been removed" (L251). Within the repository vocabulary the chain stops at `ghost_convergence`.
