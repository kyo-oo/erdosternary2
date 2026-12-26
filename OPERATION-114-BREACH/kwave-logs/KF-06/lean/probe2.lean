example (x : Nat) : x / 3 % 3 < 3 := by omega
example (p : Nat) : 0 < 3 ^ p := Nat.pos_pow_of_pos (by decide : 0 < 3) p
