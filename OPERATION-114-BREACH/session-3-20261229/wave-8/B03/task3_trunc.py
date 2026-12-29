#!/usr/bin/env python3 -I
"""Task 3: truncated sums T_n(K) = sum_{i<=n} C(K,i) 3^i, n = 1,2,3.
W_n(K) := first position p where digit p of T_n(K) != d_p(4^K)  (= v_3(4^K - T_n(K))).
Compare with n+1+v_3(C(K,n+1)) (leading-term prediction) and n+1+min_j(v_3(C(K,n+j))+j-1)."""
import sys
from math import comb

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

def T(K, n):
    return sum(comb(K, i) * 3 ** i for i in range(n + 1))

def W(K, n):
    return v3(4 ** K - T(K, n))

def R(K, n):
    # R_n = sum_{j>=1} C(K,n+j) 3^(j-1) ; only j with n+j <= K
    return sum(comb(K, n + j) * 3 ** (j - 1) for j in range(1, K - n + 1))

if __name__ == "__main__":
    K1, K2 = (int(x) for x in sys.argv[1:3])
    from collections import Counter
    for n in (1, 2, 3):
        distW = Counter(); distLead = Counter(); distMin = Counter()
        eqLead = 0; eqMin = 0; lessMin = 0; gtLead = 0; ltLead = 0; N = 0
        rows = []
        for K in range(K1, K2 + 1):
            w = W(K, n); N += 1
            distW[w] += 1
            lead = v3(comb(K, n + 1)) if n + 1 <= K else None
            mn = min(v3(comb(K, n + j)) + j - 1 for j in range(1, K - n + 1)) if K > n else None
            if lead is not None: distLead[n + 1 + lead] += 1
            if mn is not None: distMin[n + 1 + mn] += 1
            # consistency: W == n+1+v3(R_n)
            assert w == n + 1 + v3(R(K, n)), (K, n)
            if lead is not None:
                if w == n + 1 + lead: eqLead += 1
                elif w > n + 1 + lead: gtLead += 1
                else: ltLead += 1
            if mn is not None:
                if w == n + 1 + mn: eqMin += 1
                elif w > n + 1 + mn: lessMin += 1
            rows.append((K, w, lead, mn))
        print(f"n={n}: N={N}  W_n dist: {sorted(distW.items())}")
        print(f"      lead-pred dist: {sorted(distLead.items())}")
        print(f"      min-pred  dist: {sorted(distMin.items())}")
        print(f"      W==n+1+v3(C(K,n+1)): {eqLead}; W>lead: {gtLead}; W<lead: {ltLead}")
        print(f"      W==n+1+min_j: {eqMin}; W>min_j: {lessMin}")
        with open(f"task3_rows_n{n}.txt", "w") as f:
            for K, w, lead, mn in rows:
                f.write(f"{K} {w} {lead} {mn}\n")
