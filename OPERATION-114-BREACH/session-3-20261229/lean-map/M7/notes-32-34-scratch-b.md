# notes 32-34 — GSTPrefixOneU2DCollisionProof.lean (218, compile), PhaseCycleInformationScratch.lean (154, compile), PurePowerCarrierScratch.lean (73, compile)
## 32 GSTPrefixOneU2DCollisionProof (imports GSTGraphV2InfiniteControl, GSTGraphV2HandwrittenExponentialLTE, GSTGraphV2PerfectPowerBlockCollision; set_options 1e6/1e7; namespace GSTPrefixOneU2DCollisionProof; opens GSTCanonicalSevenAxisBridge, GSTU2DEventTransport, GSTGraphV2InfiniteControl, GSTGraphV2HandwrittenExponentialLTE, GSTGraphV2PerfectPowerBlock)
Purpose: prefix-one descent seam adapters into the certified terminal n-wave packet; NO collision or contradiction asserted.
- def childEnergy (s n : Nat) : Nat := 4^(3^(s+1) * n)
- def childTail (s n : Nat) : Nat := childEnergy s n / 3^(s+2)   (tail exposed at the production cut s+2)
- theorem child_energy_decomposition (s n : Nat) : childEnergy s n = 1 + 3^(s+2) * childTail s n
- theorem child_tail_happy_to_graph (s n q : Nat) (hs : 1 ≤ s) (hHappy : HappyCell (carry4 (childTail s n) q) (digit3 (childTail s n) q)) : HappyCell (graph (childEnergy s n) 0 (s+2+q))   (via graph_prefix_slice_happy_iff)
- theorem child_base_carry_zero (s n : Nat) (hs : 1 ≤ s) : (graph (childEnergy s n) 0 (s+2)).seven.carry = 0
- theorem seeded_one_bad_to_graph_right_bad (E t b P tail : Nat) (hE : 4^t * E = P + 3^b * tail) (hP : P < 3^b) (hseed : (4 * P) / 3^b = 1) (hBad : ∀ q, ¬ HappyCell (seededCarry 1 tail q) (digit3 tail q)) : ∀ q, ¬ HappyCell (graph E t (b+q))   (abstract parent adapter)
- def rightPrefix (s : Nat) : Nat := 1 + 3^(s+1)
- def rightTail (s n z : Nat) : Nat := z + 4^(3^s) * childTail s n
- theorem right_energy_decomposition (s n c z : Nat) (hLTE : 4^(3^s) = 1 + 3^(s+1) * c) (hc : c = 1 + 3*z) : 4^(3^s) * childEnergy s n = rightPrefix s + 3^(s+2) * rightTail s n z
- theorem rightPrefix_lt_cut (s : Nat) (hs : 1 ≤ s) : rightPrefix s < 3^(s+2)
- theorem rightPrefix_seed_one (s : Nat) (hs : 1 ≤ s) : (4 * rightPrefix s) / 3^(s+2) = 1
- theorem canonical_right_bad_to_graph_right_bad (s n c z : Nat) (hs : 1 ≤ s) (hLTE) (hc) (hBad : ∀ q, ¬ HappyCell (seededCarry 1 (rightTail s n z) q) (digit3 (rightTail s n z) q)) : ∀ q, ¬ HappyCell (graph (childEnergy s n) (3^s) (s+2+q))
- theorem canonical_prefix_one_u2d_terminal_packet (s n c z q : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hLTE) (hc) (hChild : HappyCell (carry4 (childTail s n) q) (digit3 (childTail s n) q)) (hBad : ∀ j, ¬ HappyCell (seededCarry 1 (rightTail s n z) j) (digit3 (rightTail s n z) j)) : HappyCell (graph 1 (nWaveShift s n (n+1)) (s+2+q)) ∧ ∀ j, ¬ HappyCell (graph 1 (nWaveShift s n (n+1) + canonicalWidth s) (s+2+j))   := canonical_perfect_power_block_terminal_packet
## 33 PhaseCycleInformationScratch (imports InformationDescentScratch, OriginTransducerScratch, GSTResidueSpacetimeScratch, GSTGraphV2BlockScratch; set_options 1e6/1e7; NO namespace; label #0469/1132, 5 commits 2026-08-15/16)
Purpose: cyclic shared-information algebra for the corrected infinite-wave GST picture; phase transitions are three exact realisations of one conserved affine information law with incoming GST seeds cycling 0 -> 1 -> 2 -> 0 (no terminal reductions).
- theorem gst_seeded_shared_information_equationS (A B C C' z T q : Nat) (hcommute : B + A*(C + 4*T) = C' + 4*(z + A*T)) : gstAffineMulCarryS A B (C + 4*T) q + A * gstAffineMulCarryS 4 C T q = gstAffineMulCarryS 4 C' (z + A*T) q + 4 * gstAffineMulCarryS A z T q   (GENERIC SEEDED COMMUTING-SQUARE LAW: beta_q + A*h_q = p'_q + 4*a_q at every ternary cut q)
- theorem gst_phase01_shared_informationS (A z T q : Nat) : gstAffineMulCarryS A (1 + 4*z) (4*T) q + A * gstAffineMulCarryS 4 0 T q = gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q   (seed 0 -> 1)
- theorem gst_phase12_shared_informationS (N c z T q : Nat) (hc : c = 1 + 3*z) : let A := 1 + 3*N*c; let z12 := z + N*c; let B12 := 1 + 4*z + N*c; gstAffineMulCarryS A B12 (1 + 4*T) q + A * gstAffineMulCarryS 4 1 T q = gstAffineMulCarryS 4 2 (z12 + A*T) q + 4 * gstAffineMulCarryS A z12 T q   (seed 1 -> 2)
- theorem gst_phase20_shared_informationS (N c z T q : Nat) (hc : c = 1 + 3*z) : let A := 1 + 3*N*c; let z20 := z + 1 + 2*N*c; let B20 := 2 + 4*z + 2*N*c; gstAffineMulCarryS A B20 (2 + 4*T) q + A * gstAffineMulCarryS 4 2 T q = gstAffineMulCarryS 4 0 (z20 + A*T) q + 4 * gstAffineMulCarryS A z20 T q   (seed 2 -> 0; "the seed does not die")
- theorem gst_phase_cycle_offsets_insideS (N c z : Nat) (hN : 3 ≤ N) (hc : c = 1 + 3*z) : let A := 1 + 3*N*c; z < A ∧ z + N*c < A ∧ z + 1 + 2*N*c < A ∧ 1 + 4*z < A ∧ 1 + 4*z + N*c < A ∧ 2 + 4*z + 2*N*c < A   (all companion offsets inside the same horizontal multiplier interval — one shared information carrier)
## 34 PurePowerCarrierScratch (imports OriginTransducerScratch; set_options 1e6/1e7; NO namespace; label #0304/1132, 3 commits 2026-08-15)
- def GSTCanonicalOriginEnergyS (Q : Nat → Nat → Nat) : Prop := ∀ t n, 1 ≤ t → 4^(3^t*n) = 1 + 3^(t+1) * Q t n   (abstract certificate that Q is the canonical perfect-power Navigation map)
- theorem gst_pure_power_origin_splitS (t n : Nat) : 4^(3^t*n) = 4^(3^t*(n%3)) * 4^(3^(t+1)*(n/3))   (origin splits into current trit and deeper origin; energy-side regeneration law)
- theorem gst_canonical_origin_energy_regeneratesS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : 1 + 3^(t+1) * Q t n = 4^(3^t*(n%3)) * (1 + 3^(t+2) * Q (t+1) (n/3))
- theorem gst_canonical_origin_energy_zeroS (Q) (hQ) (t : Nat) (ht : 1 ≤ t) : 1 + 3^(t+1) * Q t 0 = 1
- theorem gst_canonical_origin_strict_descentS (n : Nat) (hn : 0 < n) : n/3 < n
