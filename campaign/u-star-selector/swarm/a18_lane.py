#!/usr/bin/env python3
# A18 (1b) LANE ATTRIBUTION: are the death rows 3-adic (u*-lane drop formula, I29 LAW 2)
#        or 2-adic? Sample check: r(m) ?= k+1+rho(c,j), m = c + 3^k j.
import numpy as np
d = np.load("a18_death_rows.npz"); r = d["r"].astype(int); LO, HI = 5, 10**6
C = 3**46
u40 = (pow(4, 3**40, 3**87) - 1) // 3**41   # lteCoeff 40 mod 3^46
V = {c: (pow(4, c, C) * u40) % C for c in (0, 1, 4)}
def rho(c, j):
    w = (j * V[c]) % C; i = 0
    while w:
        if w % 3 == 2: return i
        w //= 3; i += 1
    return 10**9
def anchor(m):
    best = (-1, None)
    for c, deg in ((0, 0), (1, 1), (4, 5)):
        n = m - c
        if n <= 0: continue
        k = 0
        while n % 3 == 0: n //= 3; k += 1
        if k >= deg and (k, deg) > best: best = (k, deg); bc = c
    return bc, best[0]
rng = np.random.default_rng(1)
sample = rng.integers(LO, HI + 1, 4000)
spine = bound = deep = 0; explained = 0
for m in sample:
    m = int(m); rr = r[m - LO]
    c, k = anchor(m); j = (m - c) // 3**k
    p = rho(c, j)
    if p <= k:
        spine += 1
        if rr == k + 1 + p: explained += 1
    elif k + 1 + p == rr:  # boundary-ish catch
        bound += 1
    else:
        deep += 1
print(f"sample 4000 random m in [5,10^6]: first-order spine deaths {spine} "
      f"({100*explained/max(1,spine):.1f}% exact drop-formula match r=k+1+rho)")
print(f"  residual (boundary/deep-zone, second-order exp3 corrections): {deep+bound-spine//1 if False else 4000-spine}")
print(f"  => deaths attributed to the 3-adic u*-lane: {spine}/4000; unattributed (correction rows): {4000-spine}")
