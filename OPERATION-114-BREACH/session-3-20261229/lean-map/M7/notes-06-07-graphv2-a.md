# notes 06/07 — GSTGraphV2Ontological.lean (384 lines, compile), GSTGraphV2PerfectPowerAncestry.lean (61 lines, compile)
## 06 Ontological (imports GSTGraphV2InfiniteControl; set_options 1e6/1e7; namespace GSTGraphV2Ontological; opens GST2DMixedEmergence, GSTU2DEventTransport, GSTGraphV2InfiniteControl)
Purpose: "GST Graph V2 — ontological current": a finite-state certificate from the exact twelve physical x4/base3 cells; uses a reverse-base-seven horizontal current (7 = smallest tested pure-divergence scale separating Happy from bad cells with no-erasure margin). No terminal-height/support-horizon/master theorem/monolith dependency.
- def ontDigitPotential (d : Nat) : Int := if d = 0 then 9 else if d = 1 then -35 else -91
- def ontCarryPotential (C : Nat) : Int := if C = 0 then 0 else if C = 1 then 77 else if C = 2 then 154 else 252
- def ontDensity (C d : Nat) : Int := ontDigitPotential (outDigit C d) - 7 * ontDigitPotential d + ontCarryPotential C - 3 * ontCarryPotential (nextCarry C d)   (pure x7/base3 divergence, no interior SURVIVE source)
- theorem ontDensity_physical_table : ontDensity 0 0 = -54 ∧ 0 1 = -21 ∧ 0 2 = 84 ∧ 1 0 = -21 ∧ 1 1 = 0 ∧ 1 2 = -33 ∧ 2 0 = 0 ∧ 2 1 = -54 ∧ 2 2 = 0 ∧ 3 0 = -33 ∧ 3 1 = 0 ∧ 3 2 = 42   (decide; floor -54; exactly the two Happy cells positive)
- theorem ontDensity_ge_42_of_happy (C d : Nat) (h : HappyCell C d) : (42 : Int) ≤ ontDensity C d
- theorem ontDensity_ge_neg54 (C d : Nat) (hC : C < 4) (hd : d < 3) : (-54 : Int) ≤ ontDensity C d
- theorem ontDensity_nonpositive_of_not_happy (C d : Nat) (hC : C < 4) (hd : d < 3) (hbad : ¬ HappyCell C d) : ontDensity C d ≤ 0
- theorem happy_iff_ontDensity_positive (C d : Nat) (hC : C < 4) (hd : d < 3) : HappyCell C d ↔ 0 < ontDensity C d
- def reverseOntCode (C d : Nat → Nat) : Nat → Int | 0 => 0 | N+1 => 7 * reverseOntCode C d N + ontDensity (C N) (d N)
- def reverseOntCarryCode (C : Nat → Nat) : Nat → Int | 0 => 0 | N+1 => 7 * reverseOntCarryCode C N + ontCarryPotential (C N)
- theorem reverseOntCode_exact (C Cnext d : Nat → Nat) : ∀ N : Nat, (∀ t, t < N → outDigit (C t) (d t) = d (t+1)) → (∀ t, t < N → nextCarry (C t) (d t) = Cnext t) → reverseOntCode C d N = ontDigitPotential (d N) - ((7^N : Nat) : Int) * ontDigitPotential (d 0) + reverseOntCarryCode C N - 3 * reverseOntCarryCode Cnext N
- theorem reverseOntCode_ge_global_floor (C d : Nat → Nat) : ∀ N : Nat, (∀ t, t < N → C t < 4) → (∀ t, t < N → d t < 3) → 9 - 9 * ((7^N : Nat) : Int) ≤ reverseOntCode C d N
- theorem reverseOntCode_ge_scaled_of_leading_happy (C d : Nat → Nat) (hfirst : HappyCell (C 0) (d 0)) : ∀ N : Nat, 1 ≤ N → (∀ t, t < N → C t < 4) → (∀ t, t < N → d t < 3) → 33 * ((7^N : Nat) : Int) + 63 ≤ 7 * reverseOntCode C d N   (PURE HORIZONTAL NO-ERASURE)
- def weightedOntPrefix (C d : Nat → Nat → Nat) (N : Nat) : Nat → Int | 0 => 0 | K+1 => weightedOntPrefix C d N K + ((3^K : Nat) : Int) * reverseOntCode (fun t => C t K) (fun t => d t K) N
- theorem weightedOntPrefix_ge_global_floor (C d : Nat → Nat → Nat) (N : Nat) : ∀ K : Nat, (∀ t p, t < N → p < K → C t p < 4) → (∀ t p, t < N → p < K → d t p < 3) → (9 - 9 * ((7^N : Nat) : Int)) * (((3^K : Nat) : Int) - 1) ≤ 2 * weightedOntPrefix C d N K
- theorem weightedOntPrefix_positive_of_top_leading_happy (C d : Nat → Nat → Nat) (N q : Nat) (hN : 1 ≤ N) (hC : ∀ t p, t < N → p ≤ q → C t p < 4) (hd : ∀ t p, t < N → p ≤ q → d t p < 3) (hHappy : HappyCell (C 0 q) (d 0 q)) : 0 < weightedOntPrefix C d N (q+1)   (ONTOLOGICAL HIGHEST-HAPPY-ROW DOMINATION)
- theorem ternaryWeightedOntDiff_telescope (g : Nat → Int) (K : Nat) : Finset.sum (Finset.range K) (fun p => ((3^p : Nat) : Int) * (g p - 3 * g (p+1))) = g 0 - ((3^K : Nat) : Int) * g K
- def graphOntWindow (E N b K : Nat) : Int := weightedOntPrefix (fun t j => (graph E t (b+j)).seven.carry) (fun t j => (graph E t (b+j)).seven.digit) N K
- theorem graphOntWindow_positive_of_happy (E N b q : Nat) (hN : 1 ≤ N) (hHappy : HappyCell (graph E 0 (b+q)).seven.carry (graph E 0 (b+q)).seven.digit) : 0 < graphOntWindow E N b (q+1)
- theorem weightedOntPrefix_eq_sum (C d : Nat → Nat → Nat) (N : Nat) : ∀ K : Nat, weightedOntPrefix C d N K = Finset.sum (Finset.range K) (fun p => ((3^p : Nat) : Int) * reverseOntCode (fun t => C t p) (fun t => d t p) N)
- #print axioms weightedOntPrefix_positive_of_top_leading_happy
## 07 PerfectPowerAncestry (imports GSTGraphV2InfiniteControl; set_options 1e6/1e7; namespace GSTGraphV2PerfectPowerAncestry; opens GSTCanonicalSevenAxisBridge, GSTGraphV2InfiniteControl, GSTU2DEventTransport)
Purpose: a graph whose base energy is 4^K is the absolute perfect-power sheet started from energy 1, shifted horizontally by K, at every arithmetic observable (bookkeeping `horizontal` field excluded).
- theorem power_origin_observables_exact (K t p : Nat) : (graph (4^K) t p).seven.carry = (graph 1 (K+t) p).seven.carry ∧ (digit) ∧ (eventCode) ∧ (uCharge) ∧ (mixedCharge) ∧ (crossingCharge) ∧ (survive) equalities
- theorem power_origin_happy_iff (K t p : Nat) : HappyCell (graph (4^K) t p).seven.carry (graph (4^K) t p).seven.digit ↔ HappyCell (graph 1 (K+t) p).seven.carry (graph 1 (K+t) p).seven.digit
- theorem power_origin_event_eight_iff (K t p : Nat) : (graph (4^K) t p).eventCode = 8 ↔ (graph 1 (K+t) p).eventCode = 8
