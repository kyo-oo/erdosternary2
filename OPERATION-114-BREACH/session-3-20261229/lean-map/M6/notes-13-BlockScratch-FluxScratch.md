# GSTGraphV2BlockScratch.lean (91 lines) PASS | imports: GSTGraphV2FluxScratch | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | no namespace | sorry 0 native_decide 0
- theorem gst_affine_block_step_exactV2S (B z T q k : Nat) : gstAffineMulCarryS B z T (q+k) = (gstAffineMulCarryS B z T q + B * ((T / 3^q) % 3^k)) / 3^k [L30]
- theorem gst_shared_information_block_echoV2S (A c D z T q k : Nat) (hD : D = 3^k) (hA : A = 1 + D*c) : let S := gstAffineMulCarryS (4*A) (1 + 4*z) T q; let U := (T / 3^q) % D; gstAffineMulCarryS (4*A) (1 + 4*z) T (q+k) = 4*c*U + (S + 4*U) / D [L60]
Purpose: block-scale law of the affine carry: one k-trit block advance = explicit shifted information echo 4*c*U + retained residual carrier.

# GSTGraphV2FluxScratch.lean (176 lines) PASS | imports: GSTGraphV2Scratch | same opts | no namespace | sorry 0 native_decide 0
- def gstCellMassV2S (C d : Nat) : Nat := C + 4*d [L28]
- def gstCellOutputV2S (C d : Nat) : Nat := (C + 4*d) % 3 [L30]
- def gstCellNextCarryV2S (C d : Nat) : Nat := (C + 4*d) / 3 [L32]
- theorem gst_cell_mass_conservationV2S (C d : Nat) : gstCellMassV2S C d = gstCellOutputV2S C d + 3 * gstCellNextCarryV2S C d [L35]
- theorem gst_cell_survive_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) : (d = 2 ∧ gstCellOutputV2S C d = 2) ↔ (gstCellMassV2S C d = 8 ∨ gstCellMassV2S C d = 11) [L43]
- theorem gst_cell_create_iff_massV2S (C d) (hC) (hd) : (d ≠ 2 ∧ gstCellOutputV2S C d = 2) ↔ (mass = 2 ∨ mass = 5) [L54]
- theorem gst_cell_destroy_iff_massV2S (C d) (hC) (hd) : (d = 2 ∧ gstCellOutputV2S C d ≠ 2) ↔ (mass = 9 ∨ mass = 10) [L65]
- theorem gst_parent_cell_mass_from_sharedV2S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : gstCellMassV2S D ((Z+r)%3) = (S + 4*r) % 12 [L77]
- theorem gst_parent_survive_iff_shared_mass_sectorV2S (S D Z r) (hD) (hr) (hS) : (((Z+r)%3 = 2) ∧ gstCellOutputV2S D ((Z+r)%3) = 2) ↔ ((S + 4*r) % 12 = 8 ∨ (S + 4*r) % 12 = 11) [L100]
- theorem gst_local_rotate_mass_mod11V2S (C d : Nat) (hC : C < 4) (hd : d < 3) : let y := gstLocalRotateS (C,d); gstCellMassV2S y.1 y.2 % 11 = (4 * gstCellMassV2S C d) % 11 [L120]
- def GSTBig2MassSpeciesV2S (M : Nat) : Prop := M = 2 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 10 ∨ M = 11 [L133]
- theorem gst_child_happy_has_big2_mass_speciesV2S (C : Nat) (hC : C = 0 ∨ C = 3) : GSTBig2MassSpeciesV2S (gstCellMassV2S C 2) [L137]
- theorem gst_big2_species_rotate_closedV2S (C d) (hC) (hd) (hbig : GSTBig2MassSpeciesV2S (gstCellMassV2S C d)) : let y := gstLocalRotateS (C,d); GSTBig2MassSpeciesV2S (gstCellMassV2S y.1 y.2) [L144]
- theorem gst_big2_species_hits_survive_within_fourV2S (C d) (hC) (hd) (hbig) : among x0..x4 (five iterates of gstLocalRotateS) some one has mass 8 or 11 [L158]
Purpose: local information flux: mass C+4d in {0..11}; SURVIVE = masses {8,11}, CREATE = {2,5}, DESTROY = {9,10}; mod-11 BIG2 species invariant under the local rotation.
