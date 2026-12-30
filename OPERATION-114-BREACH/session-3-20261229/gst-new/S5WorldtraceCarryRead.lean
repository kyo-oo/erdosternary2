-- Operation 114, seat S5: auxiliary laws (the exact carry read of every Worldtrace row, and the
-- ceiling under ternary cuts).  Kept apart from S5WorldtraceTailLaw.lean so that the three target
-- laws compile independently.  Repository mathematics only.  No sorry / admit / axiom /
-- native_decide / set_option.
import S5WorldtraceTailLaw

/-- Row `q` of `28 * H` is row `q` of `H` plus the carry `⌊28 (H % 3^q) / 3^q⌋`, modulo 3. -/
theorem op114_s5_mul28_div_read (H p : Nat) (hp : 0 < p) :
    28 * H / p % 3 = ((H / p % 3 + 28 * (H % p) / p) % 3) % 3 := by
  -- `H = p * (H / p) + H % p` (core states `Nat.div_add_mod` as `n * (m / n) + m % n = m`), hence
  -- `28 * H = 28 * (H % p) + p * (28 * (H / p))`: the exact shape `(x + y * z) / y` that
  -- `Nat.add_mul_div_left` rewrites (core states it as `(x + y * z) / y = x / y + z`).
  have hdm : p * (H / p) + H % p = H := Nat.div_add_mod H p
  have hsplit : 28 * H = 28 * (H % p) + p * (28 * (H / p)) := by
    have h1 : 28 * H = 28 * (p * (H / p) + H % p) := by rw [hdm]
    rw [h1, Nat.mul_add, Nat.mul_left_comm, Nat.add_comm]
  rw [hsplit, Nat.add_mul_div_left (28 * (H % p)) (28 * (H / p)) hp]
  -- `28 * (H / p) = H / p + 27 * (H / p)`: the perturbation is a multiple of 3.
  have hz : 28 * (H / p) = H / p + 3 * (9 * (H / p)) := by omega
  rw [hz]
  omega

#print axioms op114_s5_mul28_div_read

/-- **THE CARRY READ OF EVERY WORLDTRACE ROW.**  Row `q + 2` of the dust power is the jump digit
of its residue tower (row `q` of the Worldtrace tail) plus the carry
`⌊28 (H % 3^q) / 3^q⌋`, modulo 3.  The carry vanishes exactly for `q ≤ 2`. -/
theorem op114_s5_dust_row_carry_read (m q : Nat) :
    gstDigitS (4 ^ (1 + 3 * m)) (q + 2)
      = ((gstDigitS (op114_s5_wtTail m) q + (28 * (op114_s5_wtTail m % 3 ^ q)) / 3 ^ q) % 3) % 3 := by
  rw [op114_s5_dust_row_shift m q]
  unfold gstDigitS
  exact op114_s5_mul28_div_read (op114_s5_wtTail m) (3 ^ q) (Nat.pow_pos (by decide))

#print axioms op114_s5_dust_row_carry_read

/-- **THE CEILING UNDER CUTS.**  A 22-free dust prefix of length `2n` keeps the ceiling after every
even ternary cut: `8 (X / 3^(2k)) ≤ 7 (9^(n-k) - 1)` for `k ≤ n`
(ErdosTernary2.lean L12682 + L12734). -/
theorem op114_s5_prefix_cut_ceiling (E n k : Nat) (hk : k ≤ n)
    (hno : GSTNo22S (E % 3 ^ (2 * n))) :
    8 * (E % 3 ^ (2 * n) / 3 ^ (2 * k)) ≤ 7 * (9 ^ (n - k) - 1) := by
  have hcut := gst_no22_div_three_powS (E % 3 ^ (2 * n)) (2 * k) hno
  have hX : E % 3 ^ (2 * n) < 9 ^ n := op114_s5_prefix_mod_lt E n
  have h32 : (3:Nat) ^ 2 = 9 := by decide
  have hprod : 9 ^ (n - k) * 3 ^ (2 * k) = 9 ^ n := by
    rw [← h32, ← Nat.pow_mul 3 2 (n - k), ← Nat.pow_add 3 (2 * (n - k)) (2 * k),
      show 2 * (n - k) + 2 * k = 2 * n by omega, Nat.pow_mul 3 2 n]
  have hlt : E % 3 ^ (2 * n) / 3 ^ (2 * k) < 9 ^ (n - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < (3:Nat))), hprod]
    exact hX
  exact gst_no22_nine_power_boundS _ (n - k) hlt hcut

#print axioms op114_s5_prefix_cut_ceiling
