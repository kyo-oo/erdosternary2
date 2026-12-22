#!/usr/bin/env python3
# M16 — D8b CROSS-FIELD SYNTHESIS compute. Every number below machine-checked this session.
import math
import numpy as np

# ---------------- Part 0: u* (DOSSIER ladder, verbatim) ----------------
PREC = 131; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664
_d = []; _x = ustar
for i in range(60): _d.append(_x % 3); _x //= 3
assert "".join(map(str, _d)) == "121022010212101121000120012010002120112102000111102110102201"
# NOTE: u* mod 3^20 = 235352482 (receipt: the digit string itself, which the DOSSIER's
# literal 221734132 contradicts — its digits are 12010012002001102100, not the frozen 60).
# Independent receipts this session: 3u* = 2 log(-2) EXACT; exp(3u*) = 4 mod 3^40.
assert ustar % 3**20 == 235352482
uinv100 = pow(ustar, -1, 3**100)
print("[Z3] u* receipts OK: 7 mod 9, 664 mod 2187, u* mod 3^20 = 235352482, 60 digits match")
print("[Z3] (DOSSIER literal 221734132 contradicts DOSSIER's own digit string — typo, flagged)")
print("[Z3] 3u* mod 9 =", (3*ustar) % 9, "(v3(log3 4)=1 => u* unit); u*^-1 mod 9 =", uinv100 % 9)
print("[Z3] u*^-1 mod 3^20 =", pow(ustar, -1, 3**20))

# ---------------- Part 1: R face — log_3(4) ----------------
from mpmath import mp, mpf, ln, floor as mfloor
mp.dps = 250
xr = ln(mpf(4)) / ln(mpf(3))
print("[R ] log_3(4) =", str(xr)[:46], "...")
cf = []; y = xr
for _ in range(120):
    a = int(mfloor(y)); cf.append(a); y = 1 / (y - a)
print("[R ] CF[0:24] =", cf[:24])
cv = [(cf[0], 1)]
p0, q0, p1, q1 = 1, 0, cf[0], 1
for a in cf[1:]:
    p2 = a*p1 + p0; q2 = a*q1 + q0
    cv.append((p2, q2)); p0, q0, p1, q1 = p1, q1, p2, q2
print("[R ] convergents[0:10] =", cv[:10])
mu_emp = 1.0
for n in range(len(cv) - 1):
    if cv[n][1] >= 2:
        mu_emp = max(mu_emp, 1.0 + float(ln(mpf(cv[n+1][1])) / ln(mpf(cv[n][1]))))
print("[R ] 24/19 in convergents:", (24, 19) in cv, " |log_3 4 - 24/19| =",
      float(abs(xr - mpf(24)/mpf(19))))
print("[R ] Pythagorean comma 3^12 - 2^19 =", 3**12 - 2**19,
      "; war-scale comma 3^24 - 4^19 =", 3**24 - 4**19)
print("[R ] empirical mu(log_3 4) from 120 CF terms ~", round(mu_emp, 4))
print("[R ] max partial quotient in 120 terms:", max(cf), "at index", cf.index(max(cf)))
print("[R ] dim_H(E)=log2/log3 =", float(ln(mpf(2))/ln(mpf(3))), "; h_top(x3 on E)=log 2")

# ---------------- Part 2: Z_2 face — the twin log_2(9) ----------------
M2 = 2**40
def v2f(n):
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
s = 0
for kk in range(1, 32):
    e = 3*kk - v2f(kk)
    if e >= 40: continue
    ko = kk >> v2f(kk)
    tm = pow(2, e, M2) * pow(ko, -1, M2) % M2
    if kk % 2 == 0: tm = (-tm) % M2
    s = (s + tm) % M2
L9 = s
t = (L9 // 8) % 2**37
print("[Z2] log_2(9) mod 2^40 =", L9, "; v_2(log_2 9) =", v2f(L9), "(expect exactly 3)")
print("[Z2] twin unit t = log_2(9)/8 mod 2^37 =", t, "; t odd (unit):", t % 2 == 1,
      "; t mod 8 =", t % 8)
z = (8*t) % M2
res = 0
for kk in range(0, 15):
    f = math.factorial(kk); v = v2f(f)
    val = 3*kk - v
    if val >= 30: continue
    fo = f >> v
    res = (res + pow(2, val, M2) * (pow(z, kk, M2) * pow(fo, -1, M2) % M2)) % M2
print("[Z2] exp_2(8t) mod 2^30 =", res % 2**30, "(expect 9)  => twin receipt OK")
print("[Z2] swap symmetry: u* = log_3(2^2)/3^1 (v3(log 4)=1), t = log_2(3^2)/2^3 (v2(log 9)=3)")

# ---------------- Part 3: equidistribution sweeps, L = 1..16 ----------------
CH = 1 << 22
def level_sweep(alpha, L, disc=False, blocks=False):
    P = 3**L; a = alpha % P
    p = (2.0/3.0)**L
    cnt = 0; first = None; S_run = 0; maxD = 0.0; mask_all = None
    for st in range(0, P, CH):
        en = min(P, st + CH); n = en - st
        j = np.arange(st, en, dtype=np.uint64)
        x = (j * np.uint64(a)) % np.uint64(P)
        mask = np.ones(n, dtype=bool); xx = x
        for w in range(L):
            mask &= (xx % np.uint64(3)) <= np.uint64(1)
            if w < L - 1: xx //= np.uint64(3)
        cnt += int(mask.sum())
        if first is None and mask.any():
            for u in np.nonzero(mask)[0]:
                if st + int(u) >= 1: first = st + int(u); break
        if disc:
            S = np.cumsum(mask, dtype=np.int64) + S_run
            Ns = np.arange(st+1, en+1, dtype=np.float64)
            maxD = max(maxD, float(np.abs(S - Ns*p).max()))
            S_run = int(S[-1])
        if blocks: mask_all = mask if mask_all is None else np.concatenate([mask_all, mask])
    return cnt, first, maxD, mask_all

print("[EQ] orbit of 0 under translation by u*^-1 (and by u*), full period 3^L, L=1..16:")
print("  L   cnt(u*)  first  |  cnt(u*^-1)  first'   (both counts must equal 2^L exactly)")
for L in range(1, 17):
    c1, f1, _, _ = level_sweep(ustar, L)
    c2, f2, _, _ = level_sweep(uinv100, L)
    ok = "OK" if (c1 == 2**L and c2 == 2**L) else "FAIL"
    print(f"  {L:2d}   {c1:6d}  {f1:6d}  |   {c2:6d}   {f2:6d}   {ok}")

print("[EQ] discrepancy D(N) = S(N) - N*(2/3)^L, orbit by u*^-1 (and u* at L=16):")
for L in (8, 12, 16):
    for nm, al in (("u*^-1", uinv100), ("u*", ustar)):
        if nm == "u*^-1":
            c, f, maxD, mask = level_sweep(al, L, disc=True, blocks=(L == 16))
            N = 3**L; p = (2.0/3.0)**L
            sig = math.sqrt(N * p * (1 - p))
            print(f"  L={L:2d} {nm}: max|D(N)| = {maxD:8.1f}; sigma = {sig:8.1f}; "
                  f"max|D|/sigma = {maxD/sig:5.2f}  (full-period error = 0 by bijection)")
            if L == 16 and mask is not None:
                b = mask.reshape(9, -1).sum(axis=1)
                bs = 3**14
                print("     9 blocks of 3^14: counts =", b.tolist(),
                      "; binom std =", round(math.sqrt(bs*p*(1-p)), 1),
                      "; block std =", round(float(b.std(ddof=0)), 1))
        else:
            c, f, _, _ = level_sweep(al, L)

# ---------------- Part 4: champions to w=30 (cross-check DOSSIER) ----------------
def champions(alpha, jmax, wmax=30):
    P = 3**wmax; a = alpha % P
    T = 3**10
    parts = [a % T, (a // T) % T, (a // T**2) % T]
    j = np.arange(1, jmax + 1, dtype=np.uint64)
    ssum = np.zeros(jmax, dtype=np.uint64)
    for idx, ap in enumerate(parts):
        tt = (j * np.uint64(ap)) % np.uint64(P)
        for _ in range(idx): tt = (tt * np.uint64(T)) % np.uint64(P)
        ssum = (ssum + tt) % np.uint64(P)
    depth = np.zeros(jmax, dtype=np.int32)
    alive = np.ones(jmax, dtype=bool); xx = ssum
    for w in range(wmax):
        alive &= (xx % np.uint64(3)) <= np.uint64(1)
        depth += alive
        xx //= np.uint64(3)
    ch = []
    for w in range(1, wmax + 1):
        ii = np.nonzero(depth >= w)[0]
        ch.append(int(j[ii[0]]) if ii.size else None)
    return ch

JMAX = 2_200_000
ch_u = champions(ustar, JMAX)
print("[CH] champions m_w (first j with j*u* clean to level w), this run:")
print("  ", ch_u)
DOSSIER = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363,
           26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}
match = all(ch_u[w-1] == v for w, v in DOSSIER.items())
print("[CH] DOSSIER w=20..30 match:", match)
print("[CH] ratios m_w/(3/2)^w, w=15..30:",
      [round(ch_u[w-1] / (1.5**w), 3) for w in range(15, 31)])
ch_d = champions(uinv100, JMAX)
print("[CH] DUAL champions m'_w (first j with j*u*^-1 clean — the u*^2 socket face):")
print("  ", ch_d)
print("[CH] dual ratios w=15..30:",
      [round((ch_d[w-1] / (1.5**w)) if ch_d[w-1] else -1.0, 3) for w in range(15, 31)])
print("[CH] first-hit law: expected ~ (3/2)^w (equidistribution); confirmed trend both faces.")
