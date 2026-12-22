#!/usr/bin/env python3
# M15 — receipts 4: corrected war m-tree indexing (test children at 3^{t+1}) + twin tower c'_s
from collections import Counter

# war m-tree: classes mod 3^{t-1}; children a + j*3^{t-1} mod 3^t are tested at level t+1
# (they are indistinguishable mod 3^t since ord_{3^t}(4) = 3^{t-1}).
print("[war m-tree CORRECT] t (test level): per-class surviving children (of 3 lifts)")
E = {0}
for t in range(2, 12):
    q = 3**(t+1)                    # test at level t+1
    Et = {0}
    for i in range(t+1): Et |= {e + 3**i for e in Et}
    hist = Counter(); total = 0
    # enumerate classes mod 3^{t-1} that passed level t, then test their 3 children at t+1
    prevt = {m for m in range(3**(t-1)) if pow(4, m, 3**t) in ({e for e in Et})}
    # careful: Et is level t+1; build level-t set separately
    Et1 = {0}
    for i in range(t): Et1 |= {e + 3**i for e in Et1}
    prevt = {m for m in range(3**(t-1)) if pow(4, m, 3**t) in Et1}
    for a in prevt:
        c = sum(1 for j in range(3) if pow(4, a + j*3**(t-1), q) in Et)
        hist[c] += 1; total += 1
    print("   test level %2d: classes=%d hist=%s" % (t+1, total, dict(hist)))

# twin tower c'_s = (3^{2^s}-1)/2^{s+2} -> u2
def v2i(x): return (x & -x).bit_length() - 1
def inv(a, m): return pow(a, -1, m)
P = 130; M2 = 1 << P
def logp(vpx, P):
    M = 1 << P; S = 0; k = 1
    while True:
        vk = v2i(k); k2 = k >> vk; val = vpx * k - vk
        if val >= P: break
        term = pow(2, val, M) * inv(k2, M) % M
        S = (S + term) % M if k % 2 == 1 else (S - term) % M
        k += 1
    return S
u2 = logp(3, P) >> 3
print("[twin tower] c'_s = (3^(2^s)-1)/2^(s+2): odd?, agrees with u2 to v2 = ?")
for s in range(1, 13):
    cs = (3**(2**s) - 1) >> (s + 2)
    agree = v2i(cs - u2)
    print("   s=%2d c'_s odd=%s  v2(c'_s - u2) = %s (expect ~ s+4)" % (s, cs % 2 == 1, agree))
