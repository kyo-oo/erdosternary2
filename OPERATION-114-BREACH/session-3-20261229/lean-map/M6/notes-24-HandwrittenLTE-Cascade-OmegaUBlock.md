# GSTGraphV2HandwrittenExponentialLTE.lean (185 lines) PASS | imports: GSTGraphV2HandwrittenExponentialCascade | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- def lteCoeff : Nat → Nat | 0 => 1 | r+1 => let c := lteCoeff r; c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3 [L24]  (same recursion as GSTFourPowerDirectResidue.lteCoeff and GSTCanonicalTailLTE.lteCoeff)
- theorem pow4_three_power_lte_exact : ∀ r : Nat, 4^(3^r) = 1 + 3^(r+1) * lteCoeff r [L31]
- theorem lteCoeff_mod3_one : ∀ r : Nat, lteCoeff r % 3 = 1 [L60]
- theorem pow4_scaled_mod_next (r u : Nat) : 4^(3^r * u) % 3^(r+1) = 1 [L74]
- theorem pow4_scaled_mod_current (r u : Nat) (hr : 1 ≤ r) : 4^(3^r * u) % 3^r = 1 [L88]
- theorem pow4_scaled_cut_carry_zero (r u : Nat) (hr : 2 ≤ r) : carry4 (4^(3^r * u)) r = 0 [L106]
- theorem pow4_scaled_cut_digit_zero (r u : Nat) (hr : 2 ≤ r) : digit3 (4^(3^r * u)) r = 0 [L119]
- theorem uTailEnergy_cut_neutral (t n K : Nat) (hcut : 2 ≤ t+K) : (graph (uTailEnergy t n K) 0 (t+K)).seven.carry = 0 ∧ ..digit = 0 ∧ ..space = .null [L146]
- theorem canonical_child_u_cut_neutral (s n q : Nat) (hs : 1 ≤ s) : (graph (uTailEnergy (s+1) n (q+1)) 0 (s+2+q)).seven.carry = 0 ∧ ..digit = 0 ∧ ..space = .null [L166]
Purpose: at its own cut the unconsumed U tail is the neutral NULL vertex (carry 0, digit 0), so the consumed prefix is the only source of the physical state after the horizontal phase translation.

# GSTGraphV2HandwrittenExponentialCascade.lean (187 lines) PASS | imports: GSTGraphV2HandwrittenOmegaUBlock | same opts | namespace same | sorry 0 native_decide 0 (the word "axiom" occurs only in a comment, L154)
- def originPrefix (n K : Nat) : Nat := n % 3^K [L28]
- def originSuffix (n K : Nat) : Nat := n / 3^K [L30]
- def uPhaseShift (t n K : Nat) : Nat := 3^t * originPrefix n K [L32]
- def uTailExponent (t n K : Nat) : Nat := 3^(t+K) * originSuffix n K [L34]
- def uTailEnergy (t n K : Nat) : Nat := 4^(uTailExponent t n K) [L36]
- theorem origin_block_split_exact (n K : Nat) : n = originPrefix n K + 3^K * originSuffix n K [L39]
- theorem u_exponent_block_split_exact (t n K : Nat) : 3^t * n = uPhaseShift t n K + uTailExponent t n K [L46]
- theorem perfect_power_u_block_exact (t n K : Nat) : 4^(3^t * n) = 4^(uPhaseShift t n K) * uTailEnergy t n K [L62]
- theorem u_absolute_energy_exact (t n K x : Nat) : 4^x * 4^(3^t * n) = 4^(uPhaseShift t n K + x) * uTailEnergy t n K [L69]
- theorem graph_u_block_observables_exact (t n K x p : Nat) : all ten observables of (graph (4^(3^t*n)) x p) equal those of (graph (uTailEnergy t n K) (uPhaseShift t n K + x) p) [L82]
- theorem graph_u_block_horizontal_axes_exact (t n K x p : Nat) : horizontal, horizontalNext translated by uPhaseShift; vertical unchanged [L109]
- def navigationNullspace (R p : Nat) : Nat := (4 * (R % 3^p)) % 3^p [L120]
- theorem graph_navigation_nullspace_flux_exact (E x p : Nat) : 4 * ((4^x * E) % 3^p) = navigationNullspace (4^x * E) p + 3^p * (graph E x p).seven.carry [L125]  ("Equation I")
- theorem handwritten_exponential_navigation_flux_exact (t n K x p : Nat) : 4 * ((4^(uPhaseShift t n K + x) * uTailEnergy t n K) % 3^p) = navigationNullspace (same) p + 3^p * (graph (4^(3^t*n)) x p).seven.carry [L141]
- theorem nat_lt_three_pow_succ : ∀ n : Nat, n < 3^(n+1) [L155]
- theorem originSuffix_eventually_zero (n : Nat) : originSuffix n (n+1) = 0 [L164]
- theorem uTailEnergy_eventually_one (t n : Nat) : uTailEnergy t n (n+1) = 1 [L171]
Purpose: the repeated U operator as a finite family: depth K consumes the low K origin trits into a horizontal phase 3^t * (n mod 3^K); the exponent 3^t n splits exactly; by depth n+1 the tail is one.

# GSTGraphV2HandwrittenOmegaUBlock.lean (157 lines) PASS | imports: GSTGraphV2PerfectPowerBlockProbe | same opts | namespace same | sorry 0 native_decide 0
- def originTrit (n : Nat) : Nat := n % 3 [L23]
- def originTail (n : Nat) : Nat := n / 3 [L25]
- theorem origin_split_exact (n : Nat) : n = originTrit n + 3 * originTail n [L28]
- theorem perfect_power_u_mul_div_exact (t n : Nat) : 4^(3^t * n) = 4^(3^t * originTrit n) * 4^(3^(t+1) * originTail n) [L37]
- def residualEnergy (s k m : Nat) : Nat := 4^(3^(s+k) * m) [L54]
- def residualWidth (s : Nat) : Nat := 3^s [L58]
- def residualChildExponent (s k m : Nat) : Nat := 3^(s+k) * m [L61]
- def residualParentExponent (s k m : Nat) : Nat := 3^s * (1 + 3^k * m) [L64]
- theorem residual_energy_u_mul_div_exact (s k m : Nat) : residualEnergy s k m = 4^(3^(s+k) * originTrit m) * 4^(3^(s+k+1) * originTail m) [L68]
- theorem residual_parent_energy_exact (s k m : Nat) : 4^(residualWidth s) * residualEnergy s k m = 4^(residualParentExponent s k m) [L76]
- theorem residual_parent_u_mul_div_exact (s k m : Nat) : 4^(residualParentExponent s k m) = (4^(3^s) * 4^(3^(s+k) * originTrit m)) * 4^(3^(s+k+1) * originTail m) [L88]
- theorem residual_parent_observables_exact (s k m p : Nat) : all seven observables of (graph (residualEnergy s k m) (residualWidth s) p) equal those of (graph 1 (residualParentExponent s k m) p) [L107]
- theorem residual_parent_happy_iff (s k m p : Nat) : HappyCell at the residual parent boundary ↔ HappyCell on the unit sheet at the parent exponent [L135]
Purpose: one-trit U split (x/div) and the residual-child/parent perfect-power block identities.
