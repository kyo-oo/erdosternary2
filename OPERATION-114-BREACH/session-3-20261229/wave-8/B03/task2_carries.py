#!/usr/bin/env python3 -I
"""Task 2: carry structure. For each K compute, for p<=P:
  first p with c_p != 0            (kappa)
  first p with c_p % 3 != 0        (mu)   -- carry that actually moves a digit
  first p with C(K,p) % 3 == 0     (lam)  -- first Lucas-zero position (pure carry digit)
Record ternary digits of K to test hypotheses."""
import sys
from math import comb

def tern(x):
    d = []
    while x:
        d.append(x % 3); x //= 3
    return d

def stats(K, P):
    c = 0; kappa = mu = lam = None
    for p in range(P + 1):
        b = comb(K, p) if p <= K else 0
        if kappa is None and c != 0: kappa = p
        if mu is None and c % 3 != 0: mu = p
        if lam is None and (b % 3 == 0 or p > K): lam = p
        c = (c + b) // 3
    return kappa, mu, lam

if __name__ == "__main__":
    K1, K2, P = (int(x) for x in sys.argv[1:4])
    rows = []
    for K in range(K1, K2 + 1):
        kappa, mu, lam = stats(K, P)
        rows.append((K, kappa, mu, lam))
    with open("task2_rows.txt", "w") as f:
        for K, kappa, mu, lam in rows:
            f.write(f"{K} {kappa} {mu} {lam} {''.join(map(str, tern(K)))}\n")
    from collections import Counter
    print("kappa (first c_p!=0) dist:", sorted(Counter(r[1] for r in rows).items())[:10])
    print("mu (first c_p%3!=0) dist:", sorted(Counter(r[2] for r in rows).items())[:15])
    print("lam (first C%3==0) dist:", sorted(Counter(r[3] for r in rows).items())[:15])
