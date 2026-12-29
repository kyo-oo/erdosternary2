#!/usr/bin/env python3 -I
"""Remaining verifications.
 V1: carry formula (Task 1) on extended range.
 V2: locality: T_n(K+3^q) ≡ T_n(K) mod 3^(q+1) for all n < 3^q, K, q in range  (binomial-chart proof of
     'd_p depends only on K mod 3^p').
 V3: oracle: d_p(4^K) depends only on K mod 3^p (sampled): 4^K ≡ 4^(K mod 3^p) mod 3^(p+1).
 V4: low-digit law: nu = min{s>=1:k_s!=0}; for nu>=2: d_(nu+1)(4^K) == k_nu (oracle); digits 3..nu are 0.
 V5: entry position of term i alone: v3(C(K,i) 3^i) = i + v3(C(K,i)) = i + #carries(i + (K-i)) [Kummer] check."""
import sys
from math import comb

def tern(x):
    d = []
    while x:
        d.append(x % 3); x //= 3
    return d

def v3(x):
    v = 0
    while x and x % 3 == 0:
        x //= 3; v += 1
    return v

def carries(a, b):
    c = 0; carry = 0
    while a or b or carry:
        t = a % 3 + b % 3 + carry
        carry = 1 if t >= 3 else 0
        c += carry
        a //= 3; b //= 3
    return c

def T(K, n):
    return sum(comb(K, i) * 3 ** i for i in range(n + 1))

if __name__ == "__main__":
    # V1
    bad = 0; n = 0
    for K in range(5, 1001):
        c = 0
        for p in range(61):
            b = comb(K, p) if p <= K else 0
            n += 1
            if (b + c) % 3 != pow(4, K, 3 ** (p + 1)) // 3 ** p % 3: bad += 1
            c = (c + b) // 3
    print(f"V1 carry formula K=5..1000 p<=60: comparisons={n} mismatches={bad}")
    # V2
    bad = 0; n = 0
    for K in range(1, 200):
        for q in range(1, 5):
            for m in range(0, 3 ** q):
                n += 1
                if (T(K + 3 ** q, m) - T(K, m)) % 3 ** (q + 1) != 0: bad += 1
    print(f"V2 locality T_m(K+3^q)=T_m(K) mod 3^(q+1): tests={n} failures={bad}")
    # V3
    bad = 0; n = 0
    for K in range(5, 400):
        for p in range(1, 9):
            n += 1
            if pow(4, K, 3 ** (p + 1)) != pow(4, K % 3 ** p, 3 ** (p + 1)): bad += 1
    print(f"V3 oracle locality 4^K = 4^(K mod 3^p) mod 3^(p+1): tests={n} failures={bad}")
    # V4
    bad = 0; n = 0
    for K in range(5, 3001):
        td = tern(K)
        if len(td) < 2: continue
        nu = next(s for s in range(1, len(td)) if td[s] != 0)
        x = pow(4, K, 3 ** (nu + 2))
        if any(x // 3 ** p % 3 for p in range(3, nu + 1)): bad += 1
        if nu >= 2:
            n += 1
            if x // 3 ** (nu + 1) % 3 != td[nu]: bad += 1
    print(f"V4 low-digit law (digits 3..nu zero; d_(nu+1)=k_nu for nu>=2): nu>=2 tests={n} failures={bad}")
    # V5
    bad = 0; n = 0
    for K in range(5, 300):
        for i in range(1, min(K, 40) + 1):
            n += 1
            if v3(comb(K, i)) != carries(i, K - i): bad += 1
    print(f"V5 Kummer v3(C(K,i)) = #carries(i+(K-i)): tests={n} failures={bad}")
