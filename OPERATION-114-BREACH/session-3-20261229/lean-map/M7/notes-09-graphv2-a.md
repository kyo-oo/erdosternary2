# notes 09 — GSTGraphV2PerfectPowerBlockProbe.lean (302 lines, compile; namespace GSTGraphV2PerfectPowerBlock)
imports: GSTGraphV2PerfectPowerAncestry, GSTU2DCanonicalPhaseDensity, GSTGraphV2UnifiedPowerRectangle, GSTGraphV2UnifiedVerticalTelescope. set_options 1e6/1e7. opens GSTCanonicalSevenAxisBridge, GST2DMixedEmergence, GSTU2DEventTransport, GSTGraphV2InfiniteControl, GSTU2DCanonicalPhaseDensity, GSTGraphV2UnifiedPowerRectangle, GSTGraphV2UnifiedVerticalTelescope.
Purpose: phase-pressure (SURVIVE-aware phaseDensity of GSTU2DCanonicalPhaseDensity) certificates on the main Graph-V2 sheet; exact ternary-prefix reconstruction; shifted production window starting at the canonical cut b = s+2.
- def canonicalEnergy (s n : Nat) : Nat := 4^(3^(s+1) * n)
- def canonicalWidth (s : Nat) : Nat := 3^s
- theorem graph_phase_prefix_positive_of_happy (E t q : Nat) (hHappy : HappyCell (graph E t q)) : 0 < weightedPhaseColumnPrefix (fun p => (graph E t p).seven.carry) (fun p => (graph E t p).seven.digit) (q+1)
- theorem graph_phase_prefix_nonpositive_of_bad (E t K : Nat) (hBad : ∀ p, p < K → ¬ HappyCell (graph E t p)) : weightedPhaseColumnPrefix (…) K ≤ 0   (K arbitrary observation height, no support/terminal hypothesis)
- theorem weightedPhaseColumnPrefix_eq_sum (C d : Nat → Nat) (K : Nat) : weightedPhaseColumnPrefix C d K = Finset.sum (Finset.range K) (fun p => ((3^p : Nat) : Int) * phaseDensity (C p) (d p))
- theorem digit3_weighted_prefix_nat (R K : Nat) : Finset.sum (Finset.range K) (fun p => 3^p * digit3 R p) = R % 3^K
- theorem digit3_weighted_prefix_int (R K : Nat) : Finset.sum (Finset.range K) (fun p => ((3^p : Nat) : Int) * ((digit3 R p : Nat) : Int)) = ((R % 3^K : Nat) : Int)
- theorem graph_digit_weighted_prefix_exact (E t K : Nat) : Σ_{p<K} 3^p * (graph E t p).seven.digit = ((4^t * E) % 3^K : Nat)
- theorem graph_phase_column_exact (E t K : Nat) : weightedPhaseColumnPrefix (graph column t) K = Σ 3^p * (phaseDigitPotential (graph E (t+1) p).digit - phaseDigitPotential (graph E t p).digit) + phaseCarryPotential (graph E t 0).carry - 3^K * phaseCarryPotential (graph E t K).carry + Σ 3^p * surviveI (graph E t p)   ("conservation equation used by the perfect-power regeneration step")
- theorem canonical_power_origin_happy_iff (s n t p : Nat) : HappyCell (graph (canonicalEnergy s n) t p) ↔ HappyCell (graph 1 (3^(s+1) * n + t) p)
- def graphPhaseWindow (E t b K : Nat) : Int := weightedPhaseColumnPrefix (fun j => (graph E t (b+j)).seven.carry) (fun j => (graph E t (b+j)).seven.digit) K
- theorem graph_phase_window_positive_of_happy (E t b q : Nat) (hHappy : HappyCell (graph E t (b+q))) : 0 < graphPhaseWindow E t b (q+1)
- theorem graph_phase_window_nonpositive_of_bad (E t b K : Nat) (hBad : ∀ j, j < K → ¬ HappyCell (graph E t (b+j))) : graphPhaseWindow E t b K ≤ 0
- theorem digit3_add_shift (R b q : Nat) : digit3 R (b+q) = digit3 (R / 3^b) q
- theorem graph_digit_window_exact (E t b K : Nat) : Σ_{j<K} 3^j * (graph E t (b+j)).seven.digit = (((4^t * E) / 3^b) % 3^K : Nat)
- theorem graph_phase_window_exact (E t b K : Nat) : graphPhaseWindow E t b K = Σ 3^j * (phaseDigitPotential diff) + phaseCarryPotential (graph E t b).carry - 3^K * phaseCarryPotential (graph E t (b+K)).carry + Σ 3^j * surviveI (graph E t (b+j))
- theorem graph_phase_digit_window_boundary_exact (E t b K : Nat) : Σ_{j<K} 3^j * (phaseDigitPotential (graph E (t+1) (b+j)).digit - phaseDigitPotential (graph E t (b+j)).digit) = ((4^(t+1) * E) / 3^b % 3^K) - ((4^t * E) / 3^b % 3^K)   (as Int)
