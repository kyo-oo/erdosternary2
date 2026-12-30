# GSTGraphV2CanonicalSheetTranslation.lean (116 lines) PASS | imports: GSTGraphV2CanonicalPhaseSteering | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- theorem graph_energy_shift_physical (E k t p : Nat) : (graph (4^k * E) t p).seven.{carry,space,digit,descent,nextDescent} = (graph E (k+t) p).seven.{same} [L20]
- theorem graph_energy_shift_happy_iff (E k t p : Nat) : HappyCell (graph (4^k * E) t p) .. ↔ HappyCell (graph E (k+t) p) .. [L41]
- theorem canonicalEnergy_three_adic_translate (s a m : Nat) : canonicalEnergy s (a + 3*m) = 4^(a * 3^(s+1)) * canonicalEnergy (s+1) m [L54]
- theorem canonical_graph_three_adic_physical (s a m t p : Nat) : (graph (canonicalEnergy s (a+3*m)) t p).seven.{5 fields} = (graph (canonicalEnergy (s+1) m) (a*3^(s+1)+t) p).seven.{same} [L68]
- theorem canonical_graph_three_adic_happy_iff (s a m t p : Nat) : HappyCell on canonicalEnergy s (a+3*m) at t ↔ HappyCell on canonicalEnergy (s+1) m at a*3^(s+1)+t [L85]
- theorem canonical_graph_three_adic_bad_trace_iff (s a m t b : Nat) : all-depth bad trace at (s, a+3m, t) ↔ all-depth bad trace at (s+1, m, a*3^(s+1)+t) [L98]
Purpose: multiplying the sheet energy by 4^k is a horizontal translation; stripping one origin trit translates the canonical energy into the next scale.

# GSTGraphV2CanonicalSignedPrefixBridge.lean (93 lines) PASS | imports: GSTGraphV2CanonicalEscape, GSTGraphV2CanonicalTerminalExtinctionProbe | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem canonical_seeded_u_gap_positive (s n q : Nat) (hChild : SeedHappy 0 0 (canonicalChildTail s n) q) (hRightBad : ∀ j, ¬ SeedHappy 1 1 (canonicalParentTail s n) j) : 0 < Σ_{j<q+1} 3^j * (gstUJumpExact (affineCarry 1 (parent tail) j) (digit (parent tail) j) - 4^(3^s) * gstUJumpExact (affineCarry 0 (child tail) j) (digit (child tail) j)) [L22]
- theorem canonical_graph_u_gap_positive (s n q : Nat) (hs : 1 ≤ s) (hChild) (hRightBad) : 0 < Σ_{j<q+1} 3^j * (gstUJumpExact (right graph cell (s+2+j)) - 4^(canonicalWidth s) * gstUJumpExact (left graph cell (s+2+j))) [L49]
- theorem canonical_graph_u_potential_growth_positive (s n q : Nat) (hs : 1 ≤ s) (hChild) (hRightBad) : 0 < 3^(q+1) * graphUPotential (canonicalEnergy s n) 0 (canonicalWidth s) (s+2+(q+1)) - graphUPotential (canonicalEnergy s n) 0 (canonicalWidth s) (s+2) [L70]
Purpose: the signed U-gap certificate: Happy child + all-bad parent forces a strictly positive weighted U-jump gap and positive U-potential growth across the canonical block.

# GSTGraphV2CanonicalTransparentBridgeProbe.lean (25 lines) PASS | imports: GSTGraphV2TransparentWidthThree | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem canonicalWidth_eq_three_mul (s : Nat) (hs : 1 ≤ s) : ∃ r : Nat, canonicalWidth s = 3 * 3^r [L15]
Purpose: bridge probe to the transparent width-three block module (outside this batch).
