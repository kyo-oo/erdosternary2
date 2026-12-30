import ErdosTernary2

-- Operation 114 / seat S2: probes for the mirror law (cardinal mirror x SURVIVE/CREATE/DESTROY).
-- Every name below is copied from grep -n on ErdosTernary2.lean (line numbers in comments).

-- Event enumeration and classification
#check @GSTOmegaEvent                                            -- L8023
#check @gstOmegaParentOutputDigit                                 -- L8029
#check @gstOmegaEventOfState                                      -- L8034
#check @gstOmegaEvent                                             -- L8041
#check @gst_omega_event_survive_iff_raw                           -- L8044
#check @GSTOmegaEvent.mirror                                      -- L8066
#check @GSTOmegaEvent.Active                                      -- L8074
#check @gst_omega_event_mirror_involutive                         -- L8078
#check @gst_omega_active_mirror_fixed_iff_survive                -- L8083
#check @gst_omega_active_nonfixed_iff_create_or_destroy           -- L8087

-- Paradox-component mirror (the other cardinal mirror of the repository)
#check @GSTParadoxComponent.mirror                                -- L8293
#check @gst_paradox_component_mirror_involutive                   -- L8298
#check @gst_paradox_component_fixed_iff_origin                    -- L8302

-- Cell mass / output (V2S) laws
#check @gstCellMassV2S                                            -- L13005
#check @gstCellOutputV2S                                          -- L13007
#check @gst_cell_mass_conservationV2S                             -- L13012
#check @gst_cell_survive_iff_massV2S                              -- L13020
#check @gst_cell_create_iff_massV2S                               -- L13031
#check @gst_cell_destroy_iff_massV2S                              -- L13042

-- Microscopic binary bridge
#check @gstBinaryBridgeOutputS                                    -- L14266
#check @gstBinaryBridgeEventS                                     -- L14278
#check @gst_binary_bridge_create_iff_event7S                      -- L14333
#check @gst_binary_bridge_destroy_iff_event5S                     -- L14345
#check @gst_binary_bridge_survive_iff_event8S                     -- L14357

-- Physical micro pair and the NULL realization
#check @gstMicroHighBitS                                          -- L14612
#check @gstMicroLowBitS                                           -- L14613
#check @gstFirstMicroOutputS                                      -- L14619
#check @gstPhysicalMicroPairS                                     -- L14665
#check @gst_micro_pair_happy_iffS                                 -- L14689
#check @gst_physical_micro_pair_happy_iffS                        -- L14703
#check @GSTPhysicalTwoDigitBig1ClearS                             -- L14990
#check @gst_happy_big2_two_digit_clear_iff_plusS                  -- L15074
#check @gst_happy_big2_two_digit_not_clear_is_nullS               -- L15090
#check @gstHandwrittenUJumpS                                      -- L9414
