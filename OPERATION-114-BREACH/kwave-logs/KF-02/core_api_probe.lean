/- KF-02 CORE-API PROBE — Lean 4.37.1 core facts confirmed BEFORE writing the
   proofs (all examples below COMPILE; the two elaboration failures we hit
   are kept as comments as documentation of the anticipated tactic issues).

   ISSUE 1 (elaboration postponement): `Nat.pow_le_pow_right (by omega) h`
   with expected type `9 ≤ 3^j` FAILS — the implicit base ?n is still a
   metavariable when `by omega` runs. FIX (used in mod8_lemma.lean): stage
   the bound as `have h2 : 3^2 ≤ 3^j := Nat.pow_le_pow_right (by omega) h`
   (LHS pins ?n := 3, ?i := 2 immediately), then `exact h2` (3^2 ≡ 9).

   ISSUE 2: `omega` treats pow-terms (2^e, 3^j) as opaque atoms — fine and
   LOAD-BEARING for the final contradictions — but it will not evaluate even
   `2^2`; all closed powers are discharged by `decide` instead. -/
example (e : Nat) (h1 : 10 ≤ 2^e) (h2 : 2^e ≤ 4) : False := by omega
example (e : Nat) (h : e ≤ 2) : 2^e ≤ 4 := Nat.pow_le_pow_right (by omega) h
example (j : Nat) (h : 2 ≤ j) : 9 ≤ 3^j := by
  have h2 : (3:Nat) ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) h
  exact h2
example (e : Nat) (h : 3 ≤ e) : 8 ≤ 2^e := by
  have h2 : (2:Nat) ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) h
  exact h2
example (n : Nat) : 3^(n+1) = 3^n * 3 := by rw [Nat.pow_succ]
example (t : Nat) : (8 * t) % 8 = 0 := Nat.mul_mod_right 8 t
example (e : Nat) : 6*0+e = e := by omega
example (x : Nat) : (x % 9) % 3 = x % 3 := by omega
example (x : Nat) : (x % 9) % 9 = x % 9 := Nat.mod_mod x 9
example : (3 % 8 * 1) % 8 = 1 ∨ (3 % 8 * 1) % 8 = 3 := by decide
example : (1 % 8 + 1 % 8) % 8 = 2 ∨ (1 % 8 + 1 % 8) % 8 = 4 := by decide
example : (2 * (2^2 % 3)) % 3 = 2 := by decide
example : 4 = 2^2 := by decide
example (j : Nat) (h : j < 2) : j = 0 ∨ j = 1 := by omega
example (e : Nat) : e < 3 ∨ 3 ≤ e := by omega
example (u : Nat) : u % 3 < 3 := Nat.mod_lt u (by omega)
