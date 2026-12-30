# notes 19-21 — GSTGraphV2SixAdicSynchronizedShadows.lean (228), GSTGraphV2SixAdicUnitIsometry.lean (80), GSTGraphV2TransparentWidthThree.lean (90) — all compile
## 19 SixAdicSynchronizedShadows (imports GSTGraphV2SixAdicOntologicalGeometryLaws; NO set_option; namespace GSTGraphV2SixAdicSynchronizedShadows)
Purpose: "Synchronized Dyadic–Triadic Characterization": six-adic resolution = simultaneous dyadic and triadic resolution at the same depth ("CRT-style synchronization theorem behind the composite-base geometry"); exact skew action of the physical x4 chart.
- theorem dyadic_triadic_to_six {k : Nat} {x y : Int} (h2 : DyadicShadowAt k x y) (h3 : TriadicShadowAt k x y) : SixAdicIsoAt k x y   (uses IsCoprime 2 3, IsCoprime.mul_dvd)
- theorem six_iso_iff_synchronized_shadows {k : Nat} {x y : Int} : SixAdicIsoAt k x y ↔ DyadicShadowAt k x y ∧ TriadicShadowAt k x y
- theorem six_ball_membership_iff_shadows {k : Nat} {c x : Int} : x ∈ SixAdicBall k c ↔ DyadicShadowAt k x c ∧ TriadicShadowAt k x c
- theorem triadic_shadow_mul_four_pow_iff (k t : Nat) (x y : Int) : TriadicShadowAt k ((4 : Int)^t * x) ((4 : Int)^t * y) ↔ TriadicShadowAt k x y   (4 is a unit modulo every power of three — genuine isometry)
- theorem dyadic_shadow_mul_four_pow_iff (k t : Nat) (hkt : 2*t ≤ k) (x y : Int) : DyadicShadowAt k ((4 : Int)^t * x) ((4 : Int)^t * y) ↔ DyadicShadowAt (k-2*t) x y
- theorem six_iso_mul_four_pow_iff_skew_shadows (k t : Nat) (hkt : 2*t ≤ k) (x y : Int) : SixAdicIsoAt k ((4 : Int)^t * x) ((4 : Int)^t * y) ↔ DyadicShadowAt (k-2*t) x y ∧ TriadicShadowAt k x y
- theorem dyadic_shadow_zero (x y : Int) : DyadicShadowAt 0 x y
- theorem dyadic_shadow_mul_four_pow_of_saturated (k t : Nat) (hkt : k ≤ 2*t) (x y : Int) : DyadicShadowAt k ((4 : Int)^t * x) ((4 : Int)^t * y)
- theorem dyadic_shadow_mul_four_pow_iff_truncated (k t : Nat) (x y : Int) : DyadicShadowAt k ((4 : Int)^t * x) ((4 : Int)^t * y) ↔ DyadicShadowAt (k-2*t) x y   (truncated Nat sub)
- theorem six_iso_mul_four_pow_iff_truncated_skew_shadows (k t : Nat) (x y : Int) : SixAdicIsoAt k ((4 : Int)^t * x) ((4 : Int)^t * y) ↔ DyadicShadowAt (k-2*t) x y ∧ TriadicShadowAt k x y   (EXACT SKEW LAW at every exponent)
- theorem six_pow_dvd_four_pow_mul_sub_iff_truncated (k t : Nat) (x y : Int) : (6 : Int)^k ∣ (4 : Int)^t * (x-y) ↔ (3 : Int)^k ∣ x-y ∧ (2 : Int)^(k-2*t) ∣ x-y   (divisibility form)
## 20 SixAdicUnitIsometry (imports the Laws file; set_options 1e6 / maxHeartbeats 20000000; namespace GSTGraphV2SixAdicUnitIsometry)
- theorem six_iso_translate_iff (k : Nat) (a x y : Int) : SixAdicIsoAt k (a + x) (a + y) ↔ SixAdicIsoAt k x y
- theorem six_iso_mul_reflect_of_mod_inverse {k : Nat} {a b c x y : Int} (hinv : b * a = 1 + (6 : Int)^k * c) (h : SixAdicIsoAt k (a*x) (a*y)) : SixAdicIsoAt k x y   (certificate b*a = 1 + 6^k*c = unit in the six-adic quotient at level k)
- theorem six_iso_mul_iff_of_mod_inverse {k : Nat} {a b c x y : Int} (hinv : b * a = 1 + (6 : Int)^k * c) : SixAdicIsoAt k (a*x) (a*y) ↔ SixAdicIsoAt k x y   (true six-adic isometry at resolution k)
- theorem six_scale_exact_iff {k : Nat} {x y : Int} : SixAdicIsoAt (k+1) (6*x) (6*y) ↔ SixAdicIsoAt k x y   (multiplication by six = exact similarity of the resolution tree)
## 21 TransparentWidthThree (imports GSTGraphV2PerfectPowerBlockProbe, GSTGraphV2UnifiedVerticalTelescope, GSTFinalPurePowerResidueTransplant; set_options 1e6/1e7; namespace GSTGraphV2TransparentWidthThree)
- theorem power_width_three_exact_conservation_at_cut (K b q : Nat) : 64 * (graph (4^K) 0 (b+q)).seven.digit + wideCarry 64 (4^K) (b+q) = (graph (4^K) 3 (b+q)).seven.digit + 3 * wideCarry 64 (4^K) ((b+q)+1)   (literal B = 64 instance of stripConservation_exact; no historical exactPowerRectangle_conservation dependency)
- theorem u_jump_negative_of_happy (C d : Nat) (h : HappyCell C d) : gstUJumpExact C d < 0
- theorem u_jump_nonnegative_of_not_happy (C d : Nat) (hC : C < 4) (hd : d < 3) (hbad : ¬ HappyCell C d) : 0 ≤ gstUJumpExact C d
- theorem power_width_three_u_derivative_positive_at_cut (K b q : Nat) (hChild : HappyCell (graph (4^K) 0 (b+q))) (hRight : ¬ HappyCell (graph (4^K) 3 (b+q))) : 0 < 3 * potentialWith gstUChargeExact (4^3) (unifiedState (4^K) 3 ((b+q)+1)).core - potentialWith gstUChargeExact (4^3) (unifiedState (4^K) 3 (b+q)).core   ("If a Happy cell disappears three x4 columns later, Equation III produces strictly positive vertical U derivative at that row")
