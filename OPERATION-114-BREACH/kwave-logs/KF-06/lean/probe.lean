-- probe 1: ring availability
example (a : ℕ) : (1 + a) ^ 3 = 1 + 3*a + 3*a*a + a*a*a := by ring

-- probe 2: omega with literal div/mod
example (x : ℕ) : x / 3 % 3 < 3 := by omega

-- probe 3: pow positivity
example (p : ℕ) : 0 < 3 ^ p := by positivity

-- probe 4: core lemmas
example (p x : ℕ) : x / 3 ^ p % 3 < 3 := Nat.mod_lt _ (Nat.pos_pow_of_pos (by omega) p)

-- probe 5: obtain/rcases in core?
example (h : ∃ n : ℕ, n = 3) : True := by
  obtain ⟨n, hn⟩ := h
  trivial
