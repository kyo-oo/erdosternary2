-- Operation 114, seat S3 (GST-only law builder). Probe file: the compile lane returns the exact
-- signatures. Import convention of seats S1 and S2: lakefile.toml declares lean_lib "ErdosTernary2".
import ErdosTernary2

-- Definitions (ErdosTernary2.lean line numbers; exact statements in operation-114/reports/S3.md)
#check @gstNavigationConstant                       -- L5102  Nav s b = 4^(3^s*b) / 3^(s+1)
#check @GSTNavigationWitness                        -- L5108
#check @gstCarry                                    -- L4766
#check @gstDigit                                    -- L4769
#check @gstSpaceAt                                  -- L4778
#check @GSTSpace                                    -- L4759
#check @c                                           -- L255
#check @GSTCanonicalOriginEnergyS                   -- L8861
#check @gstCanonicalPrefixOffsetS                   -- L10360
#check @gstCarryS                                   -- L8991
#check @gstDigitS                                   -- L8993

-- Theorems used by S3ResidueNavigationLaw.lean
#check @lte_identity                                -- L371
#check @gst_navigation_decomposition                -- L5220
#check @gst_navigation_constant_mul3                -- L5815
#check @gstNavigationConstant_one                   -- L5845
#check @gst_navigation_constant_unit_prefixS        -- L10363
#check @gst_canonical_prefix_offset_mod3S           -- L10373
#check @c_mod9                                      -- L424
#check @c_mod3                                      -- L435
#check @c_mod81_stable                              -- L3061
#check @gst_navigation_constant_origin_energyS      -- L10354
#check @gst_canonical_prefix_residueS               -- L8973
#check @gst_canonical_prefix_recurrenceS            -- L8919
#check @gstNavigationConstant_mod3                  -- L5203
#check @gst_navigation_constant_mod3_allS           -- L11017
#check @gst_canonical_mod27_13_residueS             -- L10789
#check @gst_residue19_is_null_gate2S                -- L10805
#check @gst_navigation_prefix_four_next_one_mod27S  -- L10855
#check @gst_navigation_constant_four_mod27S         -- L10838
#check @gst_canonical_block_unit_mod9S              -- L10694
#check @gst_canonical_block_unit_mod3S              -- L10710
#check @gstSpaceAt_of_carry_zero                    -- L4845
#check @gstSpaceAt_of_carry_one_or_two              -- L4853
#check @gstSpaceAt_of_carry_three                   -- L4849
#check @gstCarryS_forward_exact_all                 -- L9001
#check @gstNavigationWitness_of_digit_carry_zero    -- L5155
#check @gstNavigationWitness_mul_three              -- L5146
#check @gst_navigation_constant_mul3_witness        -- L5839
#check @gst_navigation_constant_one_witness_all     -- L5880
#check @gst_navigation_constant_b2_witness          -- L5209
#check @gstDigit_mul_three_shift                    -- L4896
#check @gstCarry_mul_three_shift                    -- L4904
#check @gstSpace_mul_three_shift                    -- L4912

-- Referenced in the report only (classification of the carry-1 digit two)
#check @gst_duality                                  -- L3880
#check @hasTernaryTwo
#check @gstCellMassV2S                               -- L13005
#check @gstCellOutputV2S                             -- L13007
#check @gst_cell_destroy_iff_massV2S                 -- L13042
#check @gst_cell_create_iff_massV2S                  -- L13031

theorem op114_s3_probe_smoke : gstNavigationConstant 2 3 % 27 = 21 := by decide
#print axioms op114_s3_probe_smoke
