example (p : Nat) : 0 < 3 ^ p := by
  induction p with
  | zero => decide
  | succ n ih => simp [Nat.pow_succ]; omega
