# GSTFourPowerDirectHappyBridge.lean (156 lines) PASS | imports: GSTFourPowerDirectExistence, GSTFourPowerDirectAdditionCarry, GSTCanonicalTailStateIso, GSTFourPowerAffineTwoTritClassifier | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem commonTwo_to_physical_happy_row (K : Nat) (h : CommonTwo K) : ∃ q : Nat, 1 ≤ q ∧ HappyCell (carry4 (4^K) q) (digit3 (4^K) q) [L20]  (inverse direction of NoAxiom.happyCell_to_commonTwo, row ≥ 1)
- theorem affine_zero_two_to_physical_happy (u : Nat) (hu : u % 3 = 2) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(3*u)) q) (digit3 (4^(3*u)) q) [L45]
- theorem affine_two_one_to_physical_happy (u : Nat) (hu : u % 3 = 1) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(3*u+2)) q) (digit3 (4^(3*u+2)) q) [L56]
- theorem affine_zero_two_forces_relocated_physical_happy (K u : Nat) (hExp : K+1 = 3*u) (hu : u % 3 = 2) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) (digit3 (4^(K+1)) q) [L68]
- theorem affine_two_one_forces_relocated_physical_happy (K u) (hExp : K+1 = 3*u+2) (hu : u % 3 = 1) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) .. [L80]
- theorem directExistence_to_physical_happy_forcing (hDirect : FourPowerDirectExistence) : ∀ K, 5 ≤ K → K ≠ 7 → ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^K) q) (digit3 (4^K) q) [L92]
- theorem directExistence_forces_relocated_physical_happy (hDirect) : ∀ K p, 8 ≤ K → 1 ≤ p → HappyCell (carry4 (4^K) p) .. → ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) .. [L108]
- theorem four_power_happy_propagates (hDirect) (K p) (hK : 8 ≤ K) (hp : 1 ≤ p) (hHappy : HappyCell (carry4 (4^K) p) ..) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) .. [L126]
Purpose: CommonTwo and HappyCell are inter-derivable at the same row (p≥1); the affine two-trit classifier gives unconditional Happy rows for exponents 3u (u≡2 mod 3) and 3u+2 (u≡1 mod 3); DirectExistence gives relocation of Happy rows.
