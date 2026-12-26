-- (2) the FALSE stall lemma: omega must REFUSE it (K=13 is the stall)
example (K : Nat) (hK : K % 3 = 1) (hK5 : 5 ≤ K) : 13 ≤ K → 5 ≤ (K - 1) / 3 := by omega
