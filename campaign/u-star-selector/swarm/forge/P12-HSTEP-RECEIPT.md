# P12-HSTEP-RECEIPT — Wave P quick seat (A08's compact close-out)

**Seat:** P12 · **Check:** hstep coverage quick verify — chain termination under I27's classifier,
random spot-check at 10⁶ scale. **Engine:** `forge/p12_hstep_check.py` (0.04 s, exit 0).

## Method
I27's classifier VERBATIM (`verdict()` of i27_verify.py B8, same re-implementation as A22/A08):
mod-27 kill (m%9 ∈ {2,5,6,7,8}), pure_scale_1/2 (u ∈ {1,2}, rows s+2/s+1), tower_axis_L1 (u≡1 mod 9,
row s+2), omega_L2 (u≡5 mod 9, row s+2), descent m′ = m − r·3^s (r = u mod 3; classes 6/7/8).
5000 **distinct** random starts m ∈ [5, 10⁶] (`random.Random(12812).sample`, no replacement).
Stall = any chain not ending at a banked kill: PAID landing {0,1,4} (the 256/64 trap escape),
unknown cell, child-bound violation (child not %3==0, <3, ≥parent), or length cap 500.
Bonus integrity: the class's claimed fire row of 4^m verified **modularly (exact)** at EVERY terminal
landing (as in A22).

## Results — ALL CHECKS PASSED
- **Kills reached: 5000/5000 · stalls: 0** (accounting exact; no PAID landings, no cycles).
- **Max chain length: 11 nodes** (10 descent edges), attained at m = 786064:
  786064 → 786063 → 786060 → 786051 → 786024 → 785862 → 785133 → 780759 → 767637 → 708588
  → 531441 = 3¹², pure_scale_1 kill (row 14).
- Length histogram {1:3097, 2:621, 3:420, 4:303, 5:196, 6:158, 7:110, 8:54, 9:31, 10:7, 11:3}.
- Kill census: mod27 2709 · omega_L2 1088 · tower_axis_L1 1056 · pure_scale_1 80 · pure_scale_2 67.
- Descent integrity: 5323 edges, 4400 distinct children, all %3==0, ≥3, <parent, none in {0,1,2,4,5}.
- Terminal fire rows of 4^m: verified exact at all 5000 landings — every class's claimed row fires.

## Context
Agrees with I27 B8 (exhaustive 5..200000: all terminate, max 11), A22 re-audit (400000), A08's sim
(2×10⁶): the randomized 10⁶ spot-check reproduces max chain length 11, the same five-kill census
profile, zero guard-fail/PAID landings — m = 4's uncertified cell is never touched by any child.

**VERDICT: PASS — hstep coverage holds at 10⁶ scale; every chain descends to a banked kill, zero
stalls, max chain length 11.**
