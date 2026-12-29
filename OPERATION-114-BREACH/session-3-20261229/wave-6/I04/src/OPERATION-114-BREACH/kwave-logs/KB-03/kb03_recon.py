#!/usr/bin/env python3
# KB-03 recon: environment receipts + direct small censuses (p=0,1,2) + period receipts.
import sys, time
from collections import Counter

def T(t): return 3**t
def dig(X, p): return (X // T(p)) % 3
def quiet_mod(X, t):
    """digits 0..t-1 of X all in {0,1}"""
    for i in range(t):
        if X % 3 == 2: return False
        X //= 3
    return True
def quiet_full(X):
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True
def first2(X):
    c = 0
    while dig(X, c) != 2: c += 1
    return c

log = print
log("### KB-03 RECON ###")
t0 = time.time()

# --- ord receipts: ord(4) mod 3^t = 3^(t-1) exactly, t = 2..30
for t in range(2, 31):
    M = T(t)
    assert pow(4, T(t-1), M) == 1
    assert pow(4, T(t-2), M) != 1
log("[R-ORD] ord(4) mod 3^t == 3^(t-1) EXACTLY for t=2..30: OK  (LTE: v3(4^n-1)=1+v3(n))")

# --- quiet powers of 4
qs = [m for m in range(0, 61) if quiet_full(4**m)]
log(f"[R-QUIET] 4^m quiet iff m in {qs}  (m<=61 checked; brief banks m<=30)")

# --- p=0: vacuous
assert all(pow(4, v, 3) == 1 for v in range(1000))
log("[R-P0] 4^v == 1 mod 3 for all v (sample 1000) => first2(4^v)=0 impossible;")
log("       indeed ANY n==2 mod 3 gives 4*n^3 == 2 mod 3 (forced death at column 0 for all n, not just powers)")

# --- direct census: plain enumeration on v (independent of any tree)
def census_direct(p, V):
    """count v in [0,V) with (A) first2(4^v)=p  and  (B) 4^(3v+1) quiet mod 3^(3p+3)"""
    MA, MB = T(p+1), T(3*p+3)
    cnt, cls = 0, []
    for v in range(V):
        n = pow(4, v, MA)                     # 4^v mod 3^(p+1)
        if not (quiet_mod(n, p) and dig(n, p) == 2):
            continue
        e = pow(4, 3*v+1, MB)                 # 4^(3v+1) mod 3^(3p+3)
        if quiet_mod(e, 3*p+3):
            cnt += 1
            cls.append(v)
    return cnt, cls

for p in (1, 2):
    c1, cls1 = census_direct(p, T(3*p+1))
    c2, _ = census_direct(p, T(3*p+2))
    c3, _ = census_direct(p, T(3*p+3))
    ok = (c2 == 3*c1 and c3 == 9*c1)
    log(f"[R-CEN p={p}] survivors in [0,3^{3*p+1}) = {c1}; in [0,3^{3*p+2}) = {c2}; in [0,3^{3*p+3}) = {c3}; "
        f"period receipt x3,x9: {ok}")
    log(f"        survivor classes: {cls1}")
    # where do the A-passing classes die? (B death column distribution)
    MA, MB = T(p+1), T(3*p+3)
    dd = Counter()
    for v in range(T(3*p+1)):
        n = pow(4, v, MA)
        if not (quiet_mod(n, p) and dig(n, p) == 2):
            continue
        e = pow(4, 3*v+1, MB)
        c = next((i for i in range(3*p+3) if dig(e, i) == 2), None)
        dd[c] += 1
    log(f"        A-passing classes: {sum(dd.values())}; B-death-column histogram: {dict(sorted(dd.items(), key=lambda kv: (kv[0] is None, kv[0])))}")

# --- first2(4^v) for v <= 60 (finite for all v not in {0,1,4})
f2 = {}
for v in range(0, 61):
    f2[v] = None if quiet_full(4**v) else first2(4**v)
log("[R-F2] first2(4^v) for v=0..60 (None=quiet):")
log("       " + ", ".join(f"{v}:{f2[v]}" for v in range(0, 61)))
log("[R-F2] distribution: " + str(dict(sorted(Counter(x for x in f2.values() if x is not None).items()))))

log(f"### recon done in {time.time()-t0:.1f}s ###")
