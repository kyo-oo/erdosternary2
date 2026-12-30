# GSTFourPowerDirectExistenceNoAxiom.lean (92 lines) PASS | imports: GSTFourPowerDirectExistence, GSTFourPowerDirectAdditionCarry, GSTCanonicalTailStateIso | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0 | NOT wired into monolith (header)
- theorem happyCell_to_commonTwo (K p : Nat) (hp : 1 ≤ p) (hHappy : HappyCell (carry4 (4^K) p) (digit3 (4^K) p)) : CommonTwo K [L33]
- theorem commonTwo_five : CommonTwo 5 [L57] (witness row 2)
- theorem commonTwo_six : CommonTwo 6 [L62] (witness row 2)
- theorem fourPowerDirectExistence_from_physical_happy_ge_three (happy_ge_three : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)) : FourPowerDirectExistence [L69]   <-- OPEN HYPOTHESIS happy_ge_three
Purpose: clean bridge: a Happy row (digit 2, carry 0 or 3) at row p≥1 on 4^K is a same-row CommonTwo witness; base cases K=5,6 at row two; so a K≥8 Happy-row provider closes FourPowerDirectExistence.
