# S7 notes — exact ingredient statements (copied from the clone with grep -n / sed; file:line)

## Definitions
- GSTCanonicalSevenAxisBridge.lean:22  `def digit3 (R p : Nat) : Nat := R / 3^p % 3`
- GSTCanonicalSevenAxisBridge.lean:25  `def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p`
- GSTCanonicalSevenAxisBridge.lean:41  `def vertex (E t p : Nat) : Vertex where … carry := carry4 (4^t * E) p … digit := digit3 (4^t * E) p`
- GSTU2DEventTransport.lean:11         `def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)`
- GSTFourPowerDirectResidue.lean:14    `def lteCoeff : Nat → Nat | 0 => 1 | r+1 => let c := lteCoeff r; c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3`
- GSTGraphV2OmegaWaveLaw.lean:133      `def omegaGeoSum (a core : Nat) : Nat := Finset.sum (Finset.range core) (fun j => (4^(3^a))^j)`
- GSTGraphV2OmegaWaveLaw.lean:138      `def omegaCutWord (a core : Nat) : Nat := lteCoeff a * omegaGeoSum a core`
- GSTGraphV2InfiniteControl.lean:51    `def graph (E : Nat) : Nat → Nat → InfiniteCell := fun t p => cell E t p` (cell: `seven := vertex E t p`)
- GSTGraphV2HandwrittenOmegaUBlock.lean:23 `def originTrit (n : Nat) : Nat := n % 3`
- GSTGraphV2HandwrittenOmegaUBlock.lean:25 `def originTail (n : Nat) : Nat := n / 3`
- GSTGraphV2HandwrittenOmegaUBlock.lean:54 `def residualEnergy (s k m : Nat) : Nat := 4^(3^(s+k) * m)`
- GSTGraphV2Production.lean:69   `def cell (E t p) : Cell := let g := GSTGraphV2InfiniteControl.graph E t p; { …, seven := g.seven, … }`
- GSTGraphV2Production.lean:159  `def rectangle (E N p) : Rectangle := { …, left := cell E 0 p, right := cell E N p, … }`
- GSTGraphV2Production.lean:204  `def originFrame (t n K x p) : OriginFrame := … fullEnergy := 4^(3^t * n), full := cell (4^(3^t * n)) x p`
- GSTGraphV2Production.lean:236  `def residualRectangle (s k m p) : Rectangle := rectangle (residualEnergy s k m) (residualWidth s) p`
- GSTGraphV2Production.lean:255  `def residualFrame (s k m p) : ResidualFrame := { …, childEnergy := residualEnergy s k m, originTail := originTail m, nextTailEnergy := 4^(3^(s+k+1) * originTail m), block := residualRectangle s k m p }`
- GSTGraphV2Production.lean:273  `def residualGateRow (s k j : Nat) : Nat := s + k + 1 + j`
- GSTGraphV2Production.lean:277  `structure ResidualGateFrame where s k origin gateDepth row : Nat; residual : ResidualFrame; originFrame : OriginFrame`
- GSTGraphV2Production.lean:287  `def residualGateFrame (s k m j) : ResidualGateFrame := let p := residualGateRow s k j; { row := p, residual := residualFrame s k m p, originFrame := originFrame (s+k) m (j+1) 0 p, … }`

## Ingredient theorems (law a)
- GSTGraphV2OmegaWaveLaw.lean:145  `theorem omega_cut_factor (a core : Nat) : 4^(3^a * core) = 1 + 3^(a+1) * omegaCutWord a core`
- GSTGraphV2OmegaWaveLaw.lean:901  `theorem digit3_window (X j : Nat) : (X / 3^j) % 3 = (X % 3^(j+1)) / 3^j`
- GSTGraphV2OmegaWaveLaw.lean:2786 `theorem omega_cut_word_linear (s core : Nat) : ∃ t, omegaCutWord s core = omegaCutWord s 1 * core + 3^(s+1) * t`
- GSTGraphV2OmegaWaveLaw.lean:2827 `theorem omega_observed_digit (s core k : Nat) (hk : 1 ≤ k) (hks : k ≤ s+1) : digit3 (4^(3^s * core)) (s + k) = ((omegaCutWord s 1 * core) % 3^k) / 3^(k-1)`
- GSTGraphV2PerfectPowerBlockProbe.lean:84  `theorem digit3_weighted_prefix_nat (R K : Nat) : Finset.sum (Finset.range K) (fun p => 3^p * digit3 R p) = R % 3^K`
- GSTGraphV2PerfectPowerBlockProbe.lean:210 `theorem digit3_add_shift (R b q : Nat) : digit3 R (b+q) = digit3 (R / 3^b) q`

## Ingredient theorems (law b)
- GSTGraphV2OmegaWaveLaw.lean:187  `theorem omega_cut_digit (a core : Nat) : digit3 (4^(3^a * core)) (a+1) = core % 3`
- GSTGraphV2OmegaWaveLaw.lean:211  `theorem omega_cut_carry_zero (a core : Nat) (ha : 1 ≤ a) : carry4 (4^(3^a * core)) (a+1) = 0`
- GSTGraphV2OmegaWaveLaw.lean:228  `theorem omega_cut_happy_gate (a core : Nat) (ha : 1 ≤ a) (hcore : core % 3 = 2) : HappyCell (carry4 (4^(3^a * core)) (a+1)) (digit3 (4^(3^a * core)) (a+1))`
- GSTGraphV2OmegaWaveLaw.lean:2514 `theorem graph_column_digit_exact (E t p : Nat) : (graph E t p).seven.digit = digit3 (4^t * E) p := rfl`
- GSTGraphV2OmegaWaveLaw.lean:2519 `theorem graph_column_carry_exact (E t p : Nat) : (graph E t p).seven.carry = carry4 (4^t * E) p := rfl`
- GSTGraphV2HandwrittenOmegaUBlock.lean:68 `theorem residual_energy_u_mul_div_exact (s k m) : residualEnergy s k m = 4^(3^(s+k) * originTrit m) * 4^(3^(s+k+1) * originTail m)` (read; not used in the proofs)

## Name resolution (checked in the sources)
- `digit3`/`carry4` in GSTGraphV2OmegaWaveLaw and GSTGraphV2PerfectPowerBlockProbe are GSTCanonicalSevenAxisBridge's
  (OmegaWaveLaw opens GSTFourPowerDirectResidue only for lteCoeff, lteCoeff_mod3_one, pow4_three_power_lte_exact, pow4_mod3_one, pow4_scaled_mod_next).
- `HappyCell` in GSTGraphV2OmegaWaveLaw is GSTU2DEventTransport's (that namespace is opened; GSTCanonicalTailStateIso's is not).
- The import closure of the three modules (37 repository files) contains no `axiom` and no `sorry` line (script in this directory).

## Index corrections to the proposed statements (see report)
- (a) literal `(4^(3^s*core) / 3^s) % 3^K = …` is FALSE (A4, A7): the window of the observer law starts at row s+1.
- (b) gate row j is the LTE cut row of the j-th tail energy `4^(3^(s+k+j) * (m / 3^j))`: j = 0 ↔ origin trit (`m % 3`), j = 1 ↔ origin tail (`(m/3) % 3 = 2`), the frame's `nextTailEnergy`.

## Files
- gst-new/PROBES7.lean, gst-new/S7OmegaObservedDigitLaw.lean (deliverables)
- wave-12/S7/check_s7.py (exact-integer checks), shadow_head.lean + law_body.lean + shadow.lean / shadow_full.lean (core-only shadow compile, logs shadow.log / shadow_full.log)
