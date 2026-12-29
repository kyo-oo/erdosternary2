#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 4 — Ladder kills: exact ternary strings and digit-2 counts.
#   4^3  = 2101_3                (has a 2)
#   4^12 = 1011120101000101_3    (count the 2s)
#   4^13 = 11200021111001111_3   (count the 2s)
# Methods: (A) base-3 digit loop, (B) base-9 chunk count, (C) modular digit
# extraction d_p(4^m) = (pow(4,m,3^(p+1)) // 3^p) % 3. All must agree.
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import (trits_str, quiet_A, quiet_B, count2s_A, count2s_B,
                      span, first2, selftest)

LADDER = [
    (3,  "2101",             64),
    (12, "1011120101000101",  16777216),
    (13, "11200021111001111", 67108864),
]

def main():
    t0 = time.time()
    selftest()
    print("\nKC-08 CLAIM 4: ladder kills — exact strings, 2-counts, three methods\n")
    allok = True
    for m, s_claim, v_claim in LADDER:
        X = 4**m
        s = trits_str(X)
        cA, cB = count2s_A(X), count2s_B(X)
        cC = 0
        for p in range(span(X)):
            if (pow(4, m, 3**(p + 1)) // 3**p) % 3 == 2:
                cC += 1
        ok_str = (s == s_claim)
        ok_val = (X == v_claim)
        ok_cnt = (cA == cB == cC)
        ok_kill = ((not quiet_A(X)) and (not quiet_B(X)) and cA >= 1)
        print(f"  4^{m} = {X}")
        print(f"    ternary string = '{s}'")
        print(f"    claimed string = '{s_claim}'   -> "
              f"{'OK' if ok_str else 'MISMATCH'}")
        print(f"    value check 4^{m} == {v_claim}: "
              f"{'OK' if ok_val else 'MISMATCH'}")
        print(f"    number of digit-2s: A={cA}, B={cB}, C(modular)={cC} -> "
              f"{'OK' if ok_cnt else 'MISMATCH'}")
        print(f"    ladder KILL confirmed (not quiet): "
              f"{'OK' if ok_kill else 'MISMATCH'}; first 2 at position {first2(X)}; "
              f"span = {span(X)}")
        allok = allok and ok_str and ok_val and ok_cnt and ok_kill
        print()
    print(f"CLAIM 4 VERDICT: {'PASS (all strings exact, all kills real)' if allok else 'MISMATCH FOUND'}")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
