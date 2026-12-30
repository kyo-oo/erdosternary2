# GSTGraphV2CanonicalRenormalization.lean (263 lines) PASS | imports: GSTGraphV2SeededPrefix, GSTPrefixOneSeedCore | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- def phaseOffset (r a : Nat) : Nat := canonicalTail r a / 3 [L13]
- theorem canonicalTail_block_recurrence (r a m : Nat) : canonicalTail r (a + 3*m) = canonicalTail r a + 3 * 4^(a * 3^r) * canonicalTail (r+1) m [L17]
- theorem canonicalTail_power_block_recurrence (r a m K : Nat) : canonicalTail r (a + 3^K * m) = canonicalTail r a + 3^K * 4^(a * 3^r) * canonicalTail (r+K) m [L86]
- theorem canonicalTail_zero_power_strip (r m K : Nat) : canonicalTail r (3^K * m) = 3^K * canonicalTail (r+K) m [L152]
- theorem canonicalTail_two_exact (r : Nat) : canonicalTail r 2 = 2 * canonicalTail r 1 + 3^(r+1) * canonicalTail r 1 * canonicalTail r 1 [L164]
- theorem canonicalTail_mod_three (r a : Nat) (ha : a < 3) : canonicalTail r a % 3 = a [L203]
- theorem canonicalTail_three_adic_strip (r a m : Nat) (ha : a < 3) : canonicalTail r (a + 3*m) = a + 3 * (phaseOffset r a + 4^(a * 3^r) * canonicalTail (r+1) m) [L220]
- theorem canonicalTail_zero_strip (r m : Nat) : canonicalTail r (3*m) = 3 * canonicalTail (r+1) m [L234]
- theorem canonicalTail_one_strip (r m : Nat) : canonicalTail r (1 + 3*m) = 1 + 3 * (prefixOffset r + 4^(3^r) * canonicalTail (r+1) m) [L246]  (= prefix_one_tail_shape r m)
Purpose: the canonical tail (quotient of 4^(3^r n) after its prefix 1) renormalizes exactly when the origin trits are stripped: the leading origin trit a is the tail's residue mod 3; the rest passes to scale r+1 (or r+K).
