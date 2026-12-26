#!/usr/bin/env python3
# KB-03 recon2: direct census p=3,4 (plain enumeration, no tree) + death-column histograms.
import time
from collections import Counter

def T(t): return 3**t
def dig(X, p): return (X // T(p)) % 3
def quiet_mod(X, t):
    for i in range(t):
        if X % 3 == 2: return False
        X //= 3
    return True

def census_direct(p, V):
    MA, MB = T(p+1), T(3*p+3)
    cnt, cls = 0, []
    dd = Counter()
    for v in range(V):
        n = pow(4, v, MA)
        if not (quiet_mod(n, p) and dig(n, p) == 2):
            continue
        e = pow(4, 3*v+1, MB)
        c = next((i for i in range(3*p+3) if dig(e, i) == 2), None)
        dd[c] += 1
        if c is None:
            cnt += 1
            cls.append(v)
    return cnt, cls, dd

for p in (3, 4):
    t0 = time.time()
    V = T(3*p+1)
    c1, cls1, dd = census_direct(p, V)
    c2, _, _ = census_direct(p, T(3*p+2))
    hist = dict(sorted(dd.items(), key=lambda kv: (kv[0] is None, kv[0])))
    print(f"[p={p}] A-passing classes mod 3^{3*p+1} (={V}): {sum(dd.values())}; "
          f"survivors (quiet mod 3^{3*p+3}): {c1}; extended [0,3^{3*p+2}): {c2} (x3 receipt: {c2==3*c1})")
    print(f"       B-death-column histogram: {hist}")
    print(f"       min death column = {min(k for k in dd if k is not None)}; p+1 = {p+1}")
    print(f"       time: {time.time()-t0:.1f}s")
