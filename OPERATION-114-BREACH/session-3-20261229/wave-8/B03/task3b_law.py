#!/usr/bin/env python3 -I
"""Task 3b: exact law W_n(K) = n+1+v_3(R_n), R_n = (4^K - T_n(K))/3^(n+1), for n=1..NMAX, K in [K1,K2].
Report: #K with W_n == n+1+v_3(C(K,n+1)) (lead), W_n > lead (cancellation), W_n < lead (later term earlier).
Also record the set of n in [1,NMAX] for which a tie/lower term is structurally possible:
   tie possible  <=> exists j>=2 with s3(n+1)-s3(n+j) >= j-1
   earlier term  <=> exists j>=2 with s3(n+1)-s3(n+j) >= j+1
and count, over K in range, the number of K for which min_j f(j) < lead."""
import sys
from math import comb

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

def s3(x):
    s = 0
    while x:
        s += x % 3; x //= 3
    return s

def T(K, n):
    return sum(comb(K, i) * 3 ** i for i in range(n + 1))

if __name__ == "__main__":
    K1, K2, NMAX = (int(x) for x in sys.argv[1:4])
    tie = []; early = []
    for n in range(1, NMAX + 1):
        jt = [j for j in range(2, 60) if s3(n + 1) - s3(n + j) >= j - 1]
        je = [j for j in range(2, 60) if s3(n + 1) - s3(n + j) >= j + 1]
        if jt: tie.append((n, jt[:3]))
        if je: early.append((n, je[:3]))
    print("n with structurally possible tie:", tie)
    print("n with structurally possible earlier-term:", early)
    from collections import Counter
    for n in range(1, NMAX + 1):
        c = Counter()
        for K in range(max(K1, n + 1), K2 + 1):
            R, rem = divmod(4 ** K - T(K, n), 3 ** (n + 1))
            assert rem == 0
            w = n + 1 + v3(R); lead = n + 1 + v3(comb(K, n + 1))
            c["eq" if w == lead else ("gt" if w > lead else "lt")] += 1
        print(f"n={n:2d} K={max(K1, n+1)}..{K2}: eq={c['eq']} gt(cancel)={c['gt']} lt(earlier)={c['lt']}")
