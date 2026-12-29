# M3 notes 03 — GSTInfinite* (5 files)  all PASS, namespace GSTV2 unless noted

## GSTInfiniteCollision.lean (268) PASS  imports: GSTV2InfiniteCore
Purpose: production transport layer between the finite natural child word and the parent affine information word; state iterated on every K, exact shared-state equation preserved.
- def affineCarry (D X k) := (D + 4 * (X % 3^k)) / 3^k
- def naturalCarry (Y k) := (4 * (Y % 3^k)) / 3^k
- affineCarry_forward (D X k) : affineCarry D X (k+1) = cellNextCarry (affineCarry D X k) (digit X k)
- naturalCarry_forward (Y k) : naturalCarry Y (k+1) = cellNextCarry (naturalCarry Y k) (digit Y k)
- digit_shift (Y q j) : digit Y (q+j) = digit (Y / 3^q) j
- structure CoupledState (parentSeed parentOffset childResidue childCarry childTail : Nat)
- def CoupledState.parentWord (A) (st) := st.parentOffset + A * st.childTail
- def CoupledInvariant (A) (st) : Prop := st.parentSeed + 4*st.parentOffset = st.childResidue + A*st.childCarry ∧ st.childResidue < A
- def coupledStep (A) (st) : one step (parentSeed := cellNextCarry st.parentSeed e, parentOffset := (st.parentOffset + A*r)/3, childResidue := (st.childResidue + A*u)/3, childCarry := cellNextCarry st.childCarry r, childTail := st.childTail/3; r = childTail % 3, e = (parentOffset + A*r) % 3, u = cellOutput childCarry r)
- coupled_low_regenerates (A D Z r) : (D + 4*Z + 4*A*r) / 3 = cellNextCarry D ((Z + A*r) % 3) + 4*((Z + A*r)/3)
- coupled_high_regenerates (A W C r) : (W + A*C + 4*A*r)/3 = (W + A*cellOutput C r)/3 + A * cellNextCarry C r
- coupled_high_residue_lt (A W C r) (hA : 0 < A) (hW : W < A) : (W + A*cellOutput C r)/3 < A
- coupledStep_preserves_invariant (A) (st) (hA) (hInv) : CoupledInvariant A (coupledStep A st)
- coupledStep_parentWord_div_three (A) (st) : (coupledStep A st).parentWord A = st.parentWord A / 3
- def coupledOrbit (A) (initial) : Nat → CoupledState (orbit of coupledStep)
- coupledOrbit_invariant_all (A) (initial) (hA) (h0) : ∀ K, CoupledInvariant A (coupledOrbit A initial K)
- coupledOrbit_childTail_exact (A) (initial) : ∀ K, (orbit K).childTail = initial.childTail / 3^K
- coupledOrbit_parentWord_exact (A) (initial) : ∀ K, (orbit K).parentWord A = initial.parentWord A / 3^K
- coupledOrbit_childCarry_exact (A) (initial) (hC0 : initial.childCarry = 0) : ∀ K, (orbit K).childCarry = naturalCarry initial.childTail K
- coupledOrbit_childDigit_exact (A) (initial) : ∀ K, (orbit K).childTail % 3 = digit initial.childTail K
- structure InfiniteCoupledControl (A) (initial) : Prop (multiplierPositive, initialInvariant, invariantAll, childTailExact, parentWordExact)
- infinite_coupled_control (A) (initial) (hA) (h0) : InfiniteCoupledControl A initial

## GSTInfiniteBadTransport.lean (160) PASS  imports: GSTInfiniteCollision
Purpose: connect the coupled information controller to the exact seeded parent bad language; one all-Nat bad trace reindexed through the coupled orbit.
- def Happy (carry d) : Prop := d = 2 ∧ (carry = 0 ∨ carry = 3)
- def SeededBadTrace (D X) : Prop := ∀ k, ¬ Happy (affineCarry D X k) (digit X k)
- affineCarry_semigroup (D X q j) : affineCarry D X (q+j) = affineCarry (affineCarry D X q) (X / 3^q) j
- seededBadTrace_suffix (D X q) (hbad : SeededBadTrace D X) : SeededBadTrace (affineCarry D X q) (X / 3^q)
- coupled_parent_emitted_exact (A) (st) : (st.parentOffset + A * (st.childTail % 3)) % 3 = st.parentWord A % 3
- coupledOrbit_parentSeed_exact (A) (initial) : ∀ K, (orbit K).parentSeed = affineCarry initial.parentSeed (initial.parentWord A) K
- coupledOrbit_parentDigit_exact (A) (initial) : ∀ K, emitted parent digit = digit (initial.parentWord A) K
- coupledOrbit_parent_bad_current (A) (initial) (hbad) : ∀ K, ¬ Happy (orbit K).parentSeed (emitted digit)
- coupledOrbit_parent_bad_suffix (A) (initial) (hbad) : ∀ K, SeededBadTrace (orbit K).parentSeed ((orbit K).parentWord A)
- structure InfiniteBadCoupledControl (A) (initial) : Prop (coupled, childCarryZero, parentBad, parentBadSuffix, childCarryExact)
- infinite_bad_coupled_control (A) (initial) (hA) (hInv) (hC0) (hbad) : InfiniteBadCoupledControl A initial

## GSTInfiniteCoupledLedger.lean (195) PASS  imports: GSTInfiniteBadTransport
Purpose: add the emitted Past so a support horizon is never mistaken for destruction of information; Past(K) + 3^K*Future(K) conservation.
- def seededPast (D X K) := (D + 4 * (X % 3^K)) % 3^K
- seeded_mass_past_future (D X K) : D + 4*X = seededPast D X K + 3^K * (affineCarry D X K + 4*(X / 3^K))
- coupledOrbit_childCarry_affine_exact (A) (initial) : ∀ K, (orbit K).childCarry = affineCarry initial.childCarry initial.childTail K
- coupled_state_full_future_equation (A) (st) (hInv) : st.parentSeed + 4*(st.parentWord A) = st.childResidue + A*(st.childCarry + 4*st.childTail)
- def CoupledState.parentPast (A) (st) (K) := seededPast st.parentSeed (st.parentWord A) K ; def CoupledState.childPast (st) (K) := seededPast st.childCarry st.childTail K
- coupledOrbit_past_synchronization (A) (initial) (hA) (h0) : ∀ K, initial.parentPast A K + 3^K * (orbit K).childResidue = initial.childResidue + A * initial.childPast K
- structure InfiniteCoupledLedger (A) (initial) : Prop (coupled, pastSynchronized)
- infinite_coupled_ledger (A) (initial) (hA) (h0) : InfiniteCoupledLedger A initial

## GSTInfiniteGateTransport.lean (105) PASS  imports: GSTInfiniteBadTransport
Purpose: a Happy gate is not an information endpoint; its digit-two is re-encoded into the next carry.
- happy_output_two (carry d) (h : Happy carry d) : cellOutput carry d = 2
- happy_next_carry_two_or_three (carry d) (h) : cellNextCarry carry d = 2 ∨ cellNextCarry carry d = 3
- happy_next_carry_ne_zero (carry d) (h) : cellNextCarry carry d ≠ 0
- happy_mass_reencoded (carry d) (h) : cellMass carry d = 2 + 3 * cellNextCarry carry d
- structure LatentGateTransfer (A) (initial) (j) : Prop (childHappy, visibleOutputTwo, nextCarryTwoOrThree, nextCarryNonzero, nextInvariant, nextParentBadSuffix)
- coupled_happy_transports_information (A) (initial) (j) (hcontrol : InfiniteBadCoupledControl A initial) (hHappy : Happy (orbit j).childCarry (orbit j).childTail % 3) : LatentGateTransfer A initial j

## GSTInfiniteFourPowerNavigation.lean (209) PASS  imports: GSTTactic, GSTGraphV2PerfectPowerBlockProbe, GSTGraphV2UnifiedVerticalTelescope, GSTGraphV2SixAdicSynchronizedShadows, GSTFinalPurePowerResidueTransplant, GSTFourPowerOntologicalAdapter
namespace GSTInfiniteFourPowerNavigation. macro four_power_collision_arith.
- four_power_six_adic_skew_bridge (k t) (x y : Int) : (6:ℤ)^k ∣ (4:ℤ)^t*(x-y) ↔ (3:ℤ)^k ∣ x-y ∧ (2:ℤ)^(k-2t) ∣ x-y
- four_power_dyadic_shadow_bridge (k t) (x y) : DyadicShadowAt k (4^t*x) (4^t*y) ↔ DyadicShadowAt (k-2t) x y
- four_power_triadic_shadow_bridge (k t) (x y) : TriadicShadowAt k (4^t*x) (4^t*y) ↔ TriadicShadowAt k x y
- power_width_three_exact_conservation (K q) : 64 * (graph (4^K) 0 (3+q)).seven.digit + wideCarry 64 (4^K) (3+q) = (graph (4^K) 3 (3+q)).seven.digit + 3 * wideCarry 64 (4^K) ((3+q)+1)
- gst_u_jump_negative_of_happy_local (C d) (h : HappyCell C d) : gstUJumpExact C d < 0
- gst_u_jump_nonnegative_of_not_happy_local (C d) (hC : C < 4) (hd : d < 3) (hbad : ¬ HappyCell C d) : 0 ≤ gstUJumpExact C d
- power_width_three_u_derivative_positive (K q) (hChild : HappyCell at (0,3+q)) (hRight : ¬ HappyCell at (3,3+q)) : 0 < 3 * potentialWith gstUChargeExact (4^3) (unifiedState (4^K) 3 ((3+q)+1)).core - potentialWith gstUChargeExact (4^3) (unifiedState (4^K) 3 (3+q)).core
- def four_power_happy_climb : Prop := ∀ K, 8 ≤ K → ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)   [THE open seam; empirical at N=1500]
- four_power_happy_ge_three (hClimb) (k) (hk : 8 ≤ k) : ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4^k) p) (digit3 (4^k) p)
- happy_to_creation_certificate (R p) (hp : 1 ≤ p) (hHappy : HappyCell (carry4 R p) (digit3 R p)) : R / 3^p % 3 = 2 ∧ (carry % 3 = 0 ∨ (carry % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))  [carry = (4*(R % 3^p))/3^p]
- gst_four_power_navigation_universal (hClimb) (k) (hk5 : 5 ≤ k) (hk7 : k ≠ 7) : ∃ p, 1 ≤ p ∧ (4^k)/3^p % 3 = 2 ∧ (...)
- (outside namespace) gst_four_power_creation_certificate_inline_infinite_route (hClimb) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : GSTFourPowerOntologicalAdapter.CreationCertificate (4^K)
