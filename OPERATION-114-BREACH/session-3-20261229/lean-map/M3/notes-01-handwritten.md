# M3 notes 01 — GSTHandwritten* (6 files, 855 lines)

All `open GSTInfiniteV2`. All end with `#check`/`#print axioms` receipts.

## GSTHandwrittenPhysicalNoBig1.lean (133 lines) PASS
imports: GSTGraphV2InfiniteBigNDichotomyScratch, GSTGraphV2PhysicalSignedKernelTelescopeScratch
- gpt56_binary_row_path (R p) : GSTInfiniteBridgePathS (fun r => binaryColumnCarry R p r) (fun r => binaryColumnDigit R p r)
  meaning: every literal binary row (x2 carry / ternary digit columns of R at row p) is an infinite handwritten bridge path.
- gpt56_binary_residue_gap_doubles (R p r) (ha : binaryColumnCarry R p r = 1) :
    3^p - ((2^(r+1) * R) % 3^p) = 2 * (3^p - ((2^r * R) % 3^p))
  meaning: when the x2 carry is 1, the positive gap between the low residue and the row modulus 3^p doubles.
- gpt56_succ_le_two_pow : ∀ n, n + 1 ≤ 2^n
- gpt56_physical_noBig1_impossible (R p) (hclear : GSTBig1ClearInfinitePathS carry digit) (h0 : binaryColumnDigit R p 0 ≠ 0) : False
  meaning: no finite natural R can stay in the I≠BIG1 / SURVIVE fixed state on every binary column (gap doubles, 2^r ≤ gap, contradiction at r = M = 3^p).
- gpt56_physical_path_forces_first_big1 (R p) (h0 : binaryColumnDigit R p 0 ≠ 0) : ∃ N, GSTFirstBig1AtS (digit path) N
  meaning: every physical child gate's binary-column path hits BIG1 at a finite first column (uses gst_infinite_two_case_controlS dichotomy).

## GSTHandwrittenChildFirstBig1.lean (72) PASS
imports: GSTHandwrittenPhysicalNoBig1, InformationDescentScratch
- gpt56_child_digit_two_forces_first_big1 (T q) (hd2 : gstDigitS T q = 2) : ∃ N, 1 ≤ N ∧ GSTFirstBig1AtS (binaryColumnDigit T q ·) N
- gpt56_child_digit_two_forces_destroy_boundary (T q) (hd2) : ∃ N, 1 ≤ N ∧ GSTFirstBig1AtS .. N ∧
    let j := N-1; carry j = 0 ∧ digit j = 2 ∧ gstBinaryBridgeMassS (carry j) (digit j) = 4 ∧ gstBinaryBridgeEventS (carry j) (digit j) = 5
  meaning: first physical BIG1 is preceded by the exact DESTROY boundary (incoming bit 0, information BIG2, mass 4, event 5).

## GSTHandwrittenHorizontalParentBridge.lean (99) PASS
imports: GSTHandwrittenChildFirstBig1
- gpt56_parent_multiplier_is_binary_bridge (s) : 4^(3^s) = 2^(2 * 3^s)
- gpt56_parent_binary_column_exact (s T) : 2^(2 * 3^s) * T = 4^(3^s) * T
- gpt56_parent_binary_endpoint_digit (s T q) : binaryColumnDigit T q (2 * 3^s) = gstDigitS (4^(3^s) * T) q
- gpt56_parent_binary_endpoint_carry (s T q) : binaryColumnCarry T q (2 * 3^s) = (2 * ((4^(3^s) * T) % 3^q)) / 3^q
- gpt56_no_big1_before_parent_endpoint_forces_big2 (s T q) (hd2 : gstDigitS T q = 2) (hno : ∀ r ≤ 2*3^s, binaryColumnDigit T q r ≠ 1) :
    binaryColumnDigit T q (2 * 3^s) = 2
- gpt56_no_big1_before_parent_endpoint_digit_two (same hyps) : gstDigitS (4^(3^s) * T) q = 2
  meaning: the canonical prefix-one horizontal multiplier 4^(3^s) is an even-length binary bridge; if no BIG1 before its end, the endpoint digit is 2.

## GSTHandwrittenPrefixOneLivePackage.lean (89) FAIL line 14:14 "Function expected at"  (hypothesis `GSTNavigationWitness (gstNavigationConstant (s+1) n)`)
imports: GSTHandwrittenHorizontalParentBridge
- gpt56_prefix_one_live_handwritten_package (s n) (hs : 1 ≤ s) (hn : 1 ≤ n) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n))
    (hBad : GSTOmegaInfiniteBadTrace s 1 n) : let T := gstNavigationConstant (s+1) n; let A := 4^(3^s); let X := c s / 3 + A*T;
    ∃ q N, gstDigit T q = 2 ∧ (gstCarry T q = 0 ∨ gstCarry T q = 3) ∧ 1 ≤ N ∧ GSTFirstBig1AtS (binaryColumnDigit T q ·) N ∧ GSTSeededAffineBadTrace 1 X
  meaning: child Navigation witness -> digit/carry gate -> physical binary first-BIG1 boundary; assumed parent failure kept as seed-one affine bad trace on c(s)/3 + 4^(3^s) T.
- gpt56_prefix_one_live_destroy_boundary (same hyps): same packet plus the DESTROY boundary (carry j = 0, digit j = 2, mass 4, event 5, j = N-1).
uses: gstGoodSpace_carry_mod3_zero, gstCarry_lt_four, gst_omega_infiniteBadTrace_iff_seededAffine, c_mod3.

## GSTHandwrittenBigNThreeWorldFactors.lean (339) UNRESOLVED (imports the FAIL file above)
imports: GSTHandwrittenPrefixOneLivePackage
- def GSTInformationEqualsBigNS (d : Nat → Nat) (N : Nat) : Prop := GSTFirstBig1AtS d N
- def gstBinaryWorldFactorS j := 2^j ; gstTernaryWorldFactorS j := 3^j ; gstMixedWorldFactorS j := 6^j
- structure GSTThreeWorldExponentialPacketS where binary, ternary, mixed : Nat
- def gstThreeWorldExponentialPacketS j := ⟨2^j, 3^j, 6^j⟩
- gst_information_eq_bigN_iffS (d N) : GSTInformationEqualsBigNS d N ↔ d N = 1 ∧ ∀ j < N, d j ≠ 1
- gst_three_world_factor_rawS (j) : 6^j = 2^j * 3^j
- gst_three_world_mixed_factor_exactS (j) : gstMixedWorldFactorS j = gstBinaryWorldFactorS j * gstTernaryWorldFactorS j
- gst_three_world_factor_addS (j k) : factor (j+k) = factor j * factor k for all three worlds
- gst_information_eq_bigN_exact_path_shapeS (a d) (hpath : GSTInfiniteBridgePathS a d) (h0 : d 0 ≠ 0) (N) (hN : 1 ≤ N) (hbig) : d N = 1 ∧ ∀ j < N, d j = 2
- gst_information_eq_bigN_exact_three_world_codeS (same) : gstBig1ProjectedPathCodeS a d N = 5 * (2^(N-1) * 3^(N-1)) - 1
- def gstHandwrittenThreeWorldJoinedPrefixS K := 5 * ∑_{j<K} (2^j * 3^j)
- gst_handwritten_three_world_joined_prefix_closedS (K) : gstHandwrittenThreeWorldJoinedPrefixS K = 6^K - 1
- gst_information_eq_bigN_exact_joined_equationS (same) : code = gstHandwrittenThreeWorldJoinedPrefixS (N-1) + 4 * (2^(N-1) * 3^(N-1))
- gst_information_eq_bigN_exact_sum_equationS (same) : code = 5 * ∑_{j<N-1} 2^j 3^j + 4 * 2^(N-1) 3^(N-1)
- gpt56_parent_segment_three_world_factorS (s) : 4^(3^s) * 3^(2 * 3^s) = 6^(2 * 3^s)
- gpt56_information_bigN_vs_parent_segmentS (s T q N) (hd2 : gstDigit T q = 2) (hbig : GSTInformationEqualsBigNS digit-path N) :
    N ≤ 2 * 3^s ∨ (2 * 3^s < N ∧ gstDigitS (4^(3^s) * T) q = 2)
- gpt56_prefix_one_live_information_bigN_three_world / ..._sum_equation / gpt56_prefix_one_live_bigN_parent_segment_split:
  live packets (same hyps as the live package) adding the code equalities and the segment split (N ≤ 2*3^s ∨ (2*3^s < N ∧ gstDigitS (A*T) q = 2)).

## GSTHandwrittenBigNSignedKernel.lean (123) UNRESOLVED (imports the chain through the FAIL file)
imports: GSTHandwrittenBigNThreeWorldFactors
- gpt56_information_bigN_signed_kernel_exact (R p N) (hd2 : gstDigit R p = 2) (hN : 1 ≤ N) (hbig : GSTInformationEqualsBigNS (binaryColumnDigit R p ·) N) :
    ∑_{r<N} GSTPhysicalKernel.signedKernelTwice (binaryColumnCarry R p r) (binaryColumnDigit R p r) = 7 * ((N : Int) - 3)
  meaning: at literal I = BIG-N the handwritten signed seven-kernel has closed physical value 7(N-3) (edges before the boundary are BIG2→BIG2 SURVIVE, last edge BIG2→BIG1 DESTROY).
- gpt56_prefix_one_live_bigN_full_equation_packet: live packet adding the code equality and the kernel value 7(N-3).
uses: gpt56_binary_row_path, gst_information_eq_bigN_exact_path_shapeS, GSTPhysicalKernel.signedKernelTwice_physical_telescope, twoIndicator.
