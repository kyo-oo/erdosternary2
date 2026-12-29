#!/usr/bin/env python3 -I
"""Task 1: carry formula for the binomial chart 4^K = sum_i C(K,i) 3^i.
d_p = (C(K,p) + c_p) % 3, c_0 = 0, c_{p+1} = (c_p + C(K,p)) // 3.
Compare against oracle pow(4,K,3^(p+1)) // 3^p % 3."""
import sys
from math import comb

def carry_digits(K, P):
    d = []
    c = 0
    for p in range(P + 1):
        b = comb(K, p) if p <= K else 0
        d.append((b + c) % 3)
        c = (c + b) // 3
    return d, c

def oracle_digits(K, P):
    return [pow(4, K, 3 ** (p + 1)) // 3 ** p % 3 for p in range(P + 1)]

if __name__ == "__main__":
    K1, K2, P = (int(x) for x in sys.argv[1:4])
    bad = 0; n = 0
    for K in range(K1, K2 + 1):
        d, _ = carry_digits(K, P)
        o = oracle_digits(K, P)
        for p in range(P + 1):
            n += 1
            if d[p] != o[p]:
                bad += 1
    print(f"K={K1}..{K2} P={P}: comparisons={n} mismatches={bad}")
