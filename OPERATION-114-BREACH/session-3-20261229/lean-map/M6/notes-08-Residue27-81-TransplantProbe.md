# GSTFourPowerDirectResidue27.lean (120 lines) PASS | imports: GSTFourPowerDirectResidue | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem row_three_overlap_of_mod27_classes (K : Nat) (hres : K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) : digit3 (4^K) 3 = 2 ∧ digit3 (4^(K+1)) 3 = 2 [L14]
- theorem no_common_two_forbids_mod27_classes (K : Nat) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 (4^K) q = 2 ∧ digit3 (4^(K+1)) q = 2) : K % 27 ≠ 14 ∧ K % 27 ≠ 18 ∧ K % 27 ≠ 19 ∧ K % 27 ≠ 25 [L90]
Purpose: row-3 overlap classifier (one direction only): four residue classes mod 27 force a common two at row 3.

# GSTFourPowerDirectResidue81.lean (84 lines) PASS | imports: GSTFourPowerDirectResidue | same opts | namespace same | sorry 0 native_decide 0
- def RowFourClass (r : Nat) : Prop := r = 8 ∨ r = 20 ∨ r = 41 ∨ r = 42 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨ r = 54 ∨ r = 55 ∨ r = 56 ∨ r = 57 ∨ r = 58 ∨ r = 66 ∨ r = 76 [L13]  (14 classes)
- theorem row_four_overlap_of_mod81_residue (K r : Nat) (hr : K % 81 = r) (h0 : digit3 (4^r) 4 = 2) (h1 : digit3 (4^(r+1)) 4 = 2) : digit3 (4^K) 4 = 2 ∧ digit3 (4^(K+1)) 4 = 2 [L19]
- theorem row_four_overlap_of_mod81_classes (K : Nat) (hres : RowFourClass (K % 81)) : digit3 (4^K) 4 = 2 ∧ digit3 (4^(K+1)) 4 = 2 [L45]
- theorem no_common_two_forbids_mod81_classes (K) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 (4^K) q = 2 ∧ digit3 (4^(K+1)) q = 2) : ¬ RowFourClass (K % 81) [L66]
Purpose: row-4 overlap classifier (one direction): 14 residue classes mod 81 force a common two at row 4.

# GSTFourPowerDirectTransplantProbe.lean (66 lines) FAIL — line 37:4: error: Unknown identifier `GSTFourPowerDirectExistenceNoAxiom` | imports: GSTFourPowerDirectExistenceNoAxiom, GSTFourPowerDirectCreationMaster | same opts | namespace same | sorry 0 native_decide 0
- abbrev HappyGeThreeProvider : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L26]   <-- OPEN HYPOTHESIS (provider)
- theorem directExistence_from_isolated_noaxiom (happy_ge_three : HappyGeThreeProvider) : FourPowerDirectExistence [L33]
- theorem creationMaster_from_isolated_noaxiom (happy_ge_three) : FourPowerCreationMaster [L43]
- theorem creationCertificate_from_isolated_noaxiom (happy_ge_three) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : CreationCertificate (4^K) [L52]
FAIL analysis (L36-39): the reference is written as `GSTFourPowerDirectExistenceNoAxiom` on one line and `.fourPowerDirectExistence_from_physical_happy_ge_three` on the next line; a line break before the dot makes Lean read the leading name as a TERM for field notation, and a namespace is not a term, so the identifier is unknown. One-line repair plausible: YES — put the full dotted name on one line (or `open GSTFourPowerDirectExistenceNoAxiom`); the ProviderPipeline file uses the same theorem through an `open` and passes.
