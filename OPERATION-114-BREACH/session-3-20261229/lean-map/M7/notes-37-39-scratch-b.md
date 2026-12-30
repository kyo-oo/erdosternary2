# notes 37-39 — PurePowerTailReductionScratch.lean (132), StripConservationScratch.lean (128), PurePowerResidueGraphScratch.lean (277) — all compile
## 37 PurePowerTailReductionScratch (imports PurePowerBadAxisScratch, InformationRegenerationScratch, BadLanguageMagnitudeScratch; set_options 1e6/1e7; NO namespace; label #0439/1132, 5 commits 2026-08-15/16)
Purpose: arithmetic reduction of the prefix-one information-descent seam; no new forcing principle; removes Omega/event language and exposes the exact remaining pure-power tail implication.
- def GSTHighBadTraceS (R cut : Nat) : Prop := ∀ q, GSTBadPairS (gstCarryS R (cut+q)) (gstDigitS R (cut+q))
- theorem gst_child_bad_iff_energy_high_badS (s T : Nat) (hs : 1 ≤ s) : GSTSeededBadTraceS 0 T ↔ GSTHighBadTraceS (1 + 3^(s+2) * T) (s+2)
- theorem gst_parent_bad_iff_energy_high_badS (s X : Nat) (hs : 1 ≤ s) : GSTSeededBadTraceS 1 X ↔ GSTHighBadTraceS ((1 + 3^(s+1)) + 3^(s+2) * X) (s+2)
- theorem gst_information_descent_iff_high_tail_transferS (s T X : Nat) (hs : 1 ≤ s) : (GSTSeededBadTraceS 1 X → GSTSeededBadTraceS 0 T) ↔ (GSTHighBadTraceS ((1 + 3^(s+1)) + 3^(s+2) * X) (s+2) → GSTHighBadTraceS (1 + 3^(s+2) * T) (s+2))   (EXACT LOGICAL REDUCTION of seed-one -> seed-zero descent to high-tail badness transfer)
- theorem gst_pure_power_strip_input_residueS (D T E K q : Nat) (hD : 1 ≤ D) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : 4^K % (3*D*3^q) = 1 + 3*D*(T % 3^q)
## 38 StripConservationScratch (imports Mathlib ONLY; set_options 1e6/1e7; NO namespace; label #0199/1132, 4 commits 2026-08-15)
Purpose: generalized GST strip conservation — for arbitrary multiplier B, the entire horizontal block R -> B*R has one exact ternary carry law; no canonical-power or Erdős assumption.
- def gstWideCarryS (B R p : Nat) : Nat := (B * (R % 3^p)) / 3^p
- def gstWideDigitS (R p : Nat) : Nat := R / 3^p % 3
- theorem gst_wide_carry_forward_exactS (B R p : Nat) : gstWideCarryS B R (p+1) = (gstWideCarryS B R p + B * gstWideDigitS R p) / 3
- theorem gst_wide_quotient_decompositionS (B R p : Nat) : (B*R) / 3^p = gstWideCarryS B R p + B * (R / 3^p)
- theorem gst_wide_output_digit_exactS (B R p : Nat) : gstWideDigitS (B*R) p = (gstWideCarryS B R p + B * gstWideDigitS R p) % 3
- theorem gst_strip_conservation_exactS (B R p : Nat) : B * gstWideDigitS R p + gstWideCarryS B R p = gstWideDigitS (B*R) p + 3 * gstWideCarryS B R (p+1)   (EXACT FINITE STRIP CONSERVATION at one ternary row)
- theorem gst_power_four_strip_conservationS (N R p : Nat) : 4^(N+1) * gstWideDigitS R p + gstWideCarryS (4^(N+1)) R p = gstWideDigitS (4^(N+1) * R) p + 3 * gstWideCarryS (4^(N+1)) R (p+1)
- theorem gst_wide_carry_is_carry_wordS (N R p : Nat) : gstWideCarryS (4^(N+1)) R p = (4^(N+1) * (R % 3^p)) / 3^p   (rfl)
## 39 PurePowerResidueGraphScratch (imports GSTGraphV2Scratch, GSTExponentLiftScratch, InformationCarryWordBridgeScratch, PurePowerTailReductionScratch, StripConservationScratch, GSTGraphV2BlockScratch; set_options 1e6/1e7; NO namespace; label #0499/1132, 9 commits 2026-08-16)
Purpose: pure-power residue tower view of GST Graph V2 — canonical child represented only through residues of the exact power of four; no finite cutoff or terminal NULL interpretation.
- def gstResidueTowerModulusS (D q : Nat) : Nat := 3*D*3^q
- theorem gst_residue_tower_stepS (D T q : Nat) : 1 + 3*D*(T % 3^(q+1)) = (1 + 3*D*(T % 3^q)) + gstResidueTowerModulusS D q * gstDigitS T q   (tower grows by one child ternary digit)
- theorem gst_pure_power_residue_tower_exactS (D T E K q : Nat) (hD : 1 ≤ D) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : 4^K % gstResidueTowerModulusS D q = 1 + 3*D*(T % 3^q)
- theorem gst_residue_tower_modulus_canonicalS (s q : Nat) : gstResidueTowerModulusS (3^(s+1)) q = 3^(s+2+q)
- theorem gst_residue_strip_carry_is_exact_power_carryS (s K q i : Nat) : gstStripCarryS (4^K % gstResidueTowerModulusS (3^(s+1)) q) (gstResidueTowerModulusS (3^(s+1)) q) i = gstCarryS (4^(K+i)) (s+2+q)   (V2 power-grid bridge)
- theorem gst_residue_strip_quotient_is_exact_power_wide_carryS (s K q width : Nat) : gstStripQuotientS (…) width = (4^width * (4^K % 3^(s+2+q))) / 3^(s+2+q)
- theorem gst_shared_state_is_pure_power_residue_stripS (N D c z T E K q : Nat) (hD3 : 3 ≤ D) (hD1 : 1 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : gstStripQuotientS (4^K % gstResidueTowerModulusS D q) (gstResidueTowerModulusS D q) (N+1) = gstAffineMulCarryS 4 1 (z + 4^N*T) q + 4 * gstAffineMulCarryS (4^N) z T q   (whole shared GST information carrier = horizontal carry quotient of the residue tower)
- theorem gst_shared_state_is_exact_power_rectangleS (s N c z T E K q : Nat) (hs : 1 ≤ s) (hA : 4^N = 1 + 3^(s+1)*c) (hc) (hE : E = 1 + 3*3^(s+1)*T) (hPow : E = 4^K) : gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstAffineMulCarryS 4 1 (z + 4^N*T) q + 4 * gstAffineMulCarryS (4^N) z T q   (CANONICAL RECTANGLE IDENTIFICATION)
- theorem gst_exact_power_rectangle_is_shared_carrierS (same hyps) : gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstAffineMulCarryS (4*(4^N)) (1 + 4*z) T q
- theorem gst_exact_power_block_channel_echoS (same hyps) : let U := (T / 3^q) % 3^(s+1); gstWideCarryS (4^(N+1)) (4^K) (s+2+(q+(s+1))) = 4*c*U + (gstWideCarryS (4^(N+1)) (4^K) (s+2+q) + 4*U) / 3^(s+1)   (nonlinear block echo; sample every k = s+1 rows)
- theorem gst_exact_power_rectangle_conservationS (s N K q : Nat) : 4^(N+1) * gstDigitS (4^K) (s+2+q) + gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstDigitS (4^(K+N+1)) (s+2+q) + 3 * gstWideCarryS (4^(N+1)) (4^K) ((s+2+q)+1)
- theorem gst_pure_power_parent_bad_forbids_residue_sectorS (N D c z T E K q : Nat) (…) (hbad : GSTBadPairS (gstAffineMulCarryS 4 1 (z + 4^N*T) q) ((gstAffineMulCarryS (4^N) z T q + gstDigitS T q) % 3)) : let S := gstStripQuotientS (4^K % gstResidueTowerModulusS D q) (gstResidueTowerModulusS D q) (N+1); ¬ GSTParentHappyResidue12S S (gstDigitS T q)   (parent badness = forbidden-sector statement about one quotient of an exact power-of-four residue)
