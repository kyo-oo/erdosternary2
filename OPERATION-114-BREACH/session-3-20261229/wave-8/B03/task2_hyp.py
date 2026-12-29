#!/usr/bin/env python3 -I
"""Task 2 hypothesis tests. For K in [K1,K2]:
 H_mu : first p with c_p % 3 != 0 is  nu+1,  nu = min{s>=1 : k_s != 0}
 H_one: first p with c_p % 3 != 0 is at position of first digit 1 of K  (task's guess)
 H_cnu: c_{nu+1} % 3 == k_nu
 H_lam : first p with C(K,p)%3==0 is (k_t+1)*3^t, t = min{s : k_s < 2}
 H_zero: oracle digits d_p(4^K) == 0 for 3 <= p <= nu
 H_low : d_1 == k_0, d_2 == ([k_0==2] + k_1) % 3   (oracle digits)"""
import sys
from math import comb

def tern(x):
    d = []
    while x:
        d.append(x % 3); x //= 3
    return d

def check(K):
    td = tern(K)
    k = lambda t: td[t] if t < len(td) else 0
    nu = next(s for s in range(1, len(td)) if k(s) != 0) if len(td) > 1 else None
    pos1 = next((s for s in range(len(td)) if k(s) == 1), None)
    t0 = next((s for s in range(len(td)) if k(s) < 2), None)
    res = []
    c = 0; mu = None; lam = None; P = 60
    for p in range(P + 1):
        b = comb(K, p) if p <= K else 0
        if mu is None and c % 3 != 0: mu = p
        if lam is None and (b % 3 == 0 or p > K): lam = p
        c = (c + b) // 3
    if nu is not None:
        res.append(("H_mu", mu == nu + 1))
        res.append(("H_cnu", (mu is not None)))
    res.append(("H_one", pos1 is not None and mu == pos1))
    if t0 is not None:
        res.append(("H_lam", lam == (k(t0) + 1) * 3 ** t0))
    # oracle checks
    if nu is not None:
        ok = all(pow(4, K, 3 ** (p + 1)) // 3 ** p % 3 == 0 for p in range(3, nu + 1))
        res.append(("H_zero", ok))
    d1 = pow(4, K, 9) // 3 % 3
    d2 = pow(4, K, 27) // 9 % 3
    res.append(("H_low", d1 == k(0) and d2 == ((1 if k(0) == 2 else 0) + k(1)) % 3))
    # c_nu check directly
    if nu is not None:
        c = 0
        for p in range(nu + 1):
            c = (c + comb(K, p)) // 3
        res.append(("H_cnu2", c % 3 == k(nu)))
    return res

if __name__ == "__main__":
    K1, K2 = (int(x) for x in sys.argv[1:3])
    from collections import Counter
    tot = Counter(); bad = Counter(); badex = {}
    for K in range(K1, K2 + 1):
        for name, ok in check(K):
            tot[name] += 1
            if not ok:
                bad[name] += 1
                badex.setdefault(name, []).append(K)
    for name in sorted(tot):
        print(f"{name:7s} tested={tot[name]} failures={bad[name]} ex={badex.get(name, [])[:6]}")
