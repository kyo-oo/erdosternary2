# S6 notes (Operation 114, wave 12)
Report: operation-114/reports/S6.md.  Harness: harness/ (core-Lean mock; `python3 build_mock.py; lean S6Mock.lean` -> 0 errors, 0 sorryAx).
Law file: erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/S6GhostRayLockLaw.lean; probes: PROBES6.lean.

## Ingredient statements (exact, with lines)
- GSTGhostRayExclusion.lean L46 `GhostRay u := ∀ k, 3 ≤ k → 3^(k-1) ≤ (c (k-1) * u) % 3^k ∧ (c (k-1) * u) % 3^k < 2 * 3^(k-1)`
- L56 `c_eq_lteCoeff (n) : GSTTowerFire.c n = GSTCanonicalTailLTE.lteCoeff n`
- L143 `ghost_congruence (u) (hg : GhostRay u) (k) (hk : 3 ≤ k) : ∃ m : ℕ, 2 * (c (k-1) * u) + 9 = 2 * ((c 1 * u) % 9) + 3^k * m`
- L157 `ghost_tower_lock (u) (hg) (s) (hs : 2 ≤ s) : ∃ m : ℤ, 2u(4^(3^s) - 1) - (2a - 9)·3^(s+1) = 3^(2s+2)·m`
- L182 `ghost_witness`, L196 `ghost_convergence`, L210 `ghost_head_unit`
- GSTCanonicalTailLTE.lean L9 `lteCoeff`, L16 `pow4_three_power_lte_exact : 4^(3^r) = 1 + 3^(r+1) * lteCoeff r`
- GSTFourPowerDirectResidue.lean L9 `digit3`, L14 `lteCoeff`, L21 `pow4_three_power_lte_exact`, L177 `row_two_overlap_of_mod9_five_or_six`
- GSTFourPowerDirectResidue27.lean L14 `row_three_overlap_of_mod27_classes`; GSTFourPowerDirectResidue81.lean L13 `RowFourClass`, L45 `row_four_overlap_of_mod81_classes`
- GSTPrefixOneSeedCore.lean L18 `unitTail`, L21 `prefixOffset`, L24 `unitTail_eq_lteCoeff`, L39 `unitTail_prefix_one`
- GSTFourPowerHappyProvider.lean L42 `commonTwoAt_ge_three_to_physical_happy`; GSTFourPowerDirectHappyBridge.lean L20 `commonTwo_to_physical_happy_row`
- GSTFourPowerDirectExistence.lean L19 `CommonTwo`, L26 `FourPowerDirectExistence`
- GSTGraphV2FourPowerRelocation.lean L77 `four_power_happy_iff_consecutive_digit_two`
- GSTGraphV2CoupledUFlux.lean L133 `gstUJumpExact`, L136 `gst_u_jump_exact_table`
- GSTGraphV2InfiniteControl.lean L39 `cell`, L51 `graph`; GSTCanonicalSevenAxisBridge.lean L22 `digit3`, L25 `carry4`, L41 `vertex`
- GSTU2DEventTransport.lean L11 / GSTCanonicalTailStateIso.lean L15 `HappyCell`
- GSTGraphV2CanonicalTerminalExtinctionProbe.lean L18 `physical_happy_forces_negative_u_jump`, L31 `physical_bad_forces_nonnegative_u_jump`
- ErdosTernary2.lean L255 `c`, L371 `lte_identity`

## Exact-integer check of law (c) (python3 -I; K < 324, i.e. every class mod 81)
row 4: 56 exponents with K % 81 in RowFourClass, all with digit 2 at row 4 in 4^K and 4^(K+1) and U-jump in {-8, -6}.
row 3: 48 exponents; row 2: 72 exponents (same conclusion).
Negative U-jump OUTSIDE the classes (the residue classes are sufficient, not necessary): row 4 0/81, row 3 0/27, row 2 0/9.
Identities used in (a)/(b): lteCoeff 1 = 7 and lteCoeff s = 1 + 3·(lteCoeff s / 3) for s ≤ 6: True (exact).

## Unproved / left out
Laws (a), (b) need `GhostRay u` (explicit argument); law (d) needs `FourPowerDirectExistence`. M6 laws 3, 4 and the mod-27 compositions not stated.
The law file is not yet compiled against the real modules (GitHub lane pending).
