#!/usr/bin/env python3
# M04 (D2b orbit avoidance): stage A — u* receipts, census L<=14, gap structure,
# gamma_L lift-thirds, x3-saturation, alpha=1 control, champion-convention lock.
import sys
from math import log, ceil
from bisect import bisect_left
from scipy import stats as SP

# ---------------- u* independent ladder (DOSSIER 1) ----------------
PREC = 131
M131 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M131) * pow(k2, -1, M131) % M131
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M131
    k += 1
ustar = L4 // 3
def digs(x, n):
    r = []
    for _ in range(n):
        r.append(x % 3); x //= 3
    return r
assert ''.join(map(str, digs(ustar, 60))) == \
    "121022010212101121000120012010002120112102000111102110102201"
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
# NOTE: DOSSIER's "u* mod 3^20 = 221734132" is WRONG (221734132 % 2187 = 763 != 664);
# true value 235352482 (verified: 3u* = 2log(-2) mod 3^40, exp(3u*) = 4 mod 3^40).
neg = 0; k = 1
while k < 50:
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    neg = (neg - pow(3, k - v, M131) * pow(k2, -1, M131)) % M131
    k += 1
assert (3*ustar - 2*neg) % 3**40 == 0
# exp(3u*) = 4 mod 3^40  (term_k = 3^(k-v3(k!)) * u*^k * inv(3-free k!))
def v3fact(k):
    s = 0; p = 3
    while p <= k:
        s += k // p; p *= 3
    return s
M40 = 3**40
e = 1
for k in range(1, 120):
    a = v3fact(k)
    if k - a >= 40:
        break
    kf3 = 1
    for i in range(2, k + 1):
        ii = i
        while ii % 3 == 0:
            ii //= 3
        kf3 = kf3 * ii % M40
    term = pow(ustar, k, M40) * pow(3, k - a, M40) % M40 * pow(kf3, -1, M40) % M40
    e = (e + term) % M40
assert e % M40 == 4 % M40
print("[A1] u*: digits60, 7 mod 9, 664 mod 2187, 235352482 mod 3^20,")
print("     3u*=2log(-2) mod 3^40, exp(3u*)=4 mod 3^40  ALL OK")

M62 = 3**62
U62 = ustar % M62
def D(x):                       # clean depth of j*u* (cap 61)
    p = x * U62 % M62
    w = 0
    while p % 3 < 2:
        p //= 3; w += 1
        if w >= 61: break
    return w

# ---------------- champion-convention lock (banked table) ----------------
BANKED = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363,
          26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}
first_eq = {}
for x in range(1, 200001):
    w = D(x)
    if w not in first_eq:
        first_eq[w] = x
ok = all(first_eq.get(w) == v for w, v in BANKED.items())
print("[A2] champion convention = EXACT-DEPTH first hit, banked w=20..30 match:", ok)
assert ok

# ---------------- census R_L = u*^-1 E_L mod 3^L, L = 1..14 ----------------
print("[A3] census  L  |R_L|(=2^L)  direct-scan  R_12-head-match")
Rprev = None
census = {}
for L in range(1, 15):
    m = 3**L
    uinv = pow(ustar, -1, m)
    E = [0]
    for i in range(0, L):
        E += [e + 3**i for e in E]
    R = sorted((e * uinv) % m for e in E)
    assert len(set(R)) == len(R) == 2**L
    if L <= 12:                                # direct scan cross-check
        A = []
        u = ustar % m
        for n in range(3**L):
            p = n * u % m
            good = True
            while p:
                if p % 3 == 2: good = False; break
                p //= 3
            if good: A.append(n)
        assert A == R, (L, len(A), len(R))
    if Rprev is not None:                      # nesting + 2 live lifts
        m3 = m // 3
        red = [r % m3 for r in R]
        assert sorted(set(red)) == Rprev and \
            all(red.count(r) == 2 for r in Rprev)
        S = set(R)
        live = sum(1 for r in Rprev for t in range(3) if (r + t * m3) % m in S)
        assert live == 2 * len(Rprev)
    census[L] = R
    Rprev = R
    print("     %2d   %6d      %s" % (L, len(R), "yes" if L <= 12 else "-"))
R12 = census[12]
assert R12[:8] == [0, 7, 21, 63, 97, 189, 265, 291]
print("     R_12 head = [0,7,21,63,97,189,265,291,...] matches DOSSIER")

# ---------------- gap structure of A_L (cyclic) + geometric chi^2 ----------------
print("[A4] gaps  L  mean(=(3/2)^L)  maxgap G_L  G_L/(mean*L*ln2)  chi2(10 bins)  p")
for L in range(10, 15):
    R = census[L]; m = 3**L
    g = [R[i+1] - R[i] for i in range(len(R)-1)] + [R[0] + m - R[-1]]
    n = len(g); N = m
    mean = sum(g) / n
    p = n / N
    # 10 equiprobability bins of Geom(p) on {1,2,...}
    edges = [ceil(log(1 - q) / log(1 - p)) for q in
             (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9)]
    edges = sorted(set(edges))
    # geometric pmf masses for the bins
    def mass(a, b):    # P(a <= X <= b)
        return (1 - p)**(a - 1) - (1 - p)**b
    bounds = [1] + [e + 1 for e in edges]
    bounds.append(10**9)
    obs = [0] * (len(bounds) - 1)
    for x in g:
        for bi in range(len(bounds) - 1):
            if bounds[bi] <= x < bounds[bi+1]:
                obs[bi] += 1; break
    exp_ = [n * mass(bounds[bi], bounds[bi+1] - 1) for bi in range(len(bounds)-1)]
    # merge tail bins with expected < 5
    while exp_ and exp_[-1] < 5:
        exp_[-2] += exp_[-1]; obs[-2] += obs[-1]; exp_.pop(); obs.pop()
    chi2 = sum((o - ee)**2 / ee for o, ee in zip(obs, exp_))
    dof = len(exp_) - 1
    pv = SP.chi2.sf(chi2, dof)
    G = max(g)
    ratio = G / ((N / n) * (log(n) + 0.5772))
    print("     %2d  %10.2f  %9d  %10.3f  %8.1f(dof %d)  %.3f"
          % (L, mean, G, ratio, chi2, dof, pv))
Glist = []
for L in range(1, 15):
    R = census[L]; m = 3**L
    g = [R[i+1] - R[i] for i in range(len(R)-1)] + [R[0] + m - R[-1]]
    Glist.append(max(g))
print("     G_L L=1..14:", Glist)
mono = all(Glist[i+1] >= Glist[i] for i in range(len(Glist)-1))
print("     G_L monotone nondecreasing:", mono,
      " G_L/(3/2)^L:", [round(Glist[i] / (1.5**(i+1)), 1) for i in range(14)])

# ---------------- gamma_L: doomed-lift thirds, L = 8..20 ----------------
def RL(L):
    m = 3**L
    uinv = pow(ustar, -1, m)
    E = [0]
    for i in range(0, L):
        E += [e + 3**i for e in E]
    return sorted((e * uinv) % m for e in E)
print("[A5] gamma_L doomed-lift thirds (sum = 2^L)")
for L in range(8, 21):
    m2 = 3**(L+1)
    uinv2 = pow(ustar, -1, m2)
    E = [0]
    for i in range(0, L + 1):
        E += [e + 3**i for e in E]
    R2 = sorted((e * uinv2) % m2 for e in E)
    c = [0, 0, 0]
    for r in RL(L):
        for t in range(3):
            if not bisect_left(R2, r + t * 3**L) < len(R2) or \
               R2[bisect_left(R2, r + t * 3**L)] != r + t * 3**L:
                c[t] += 1
    print("     L=%2d  %8d %8d %8d   (max dev from 2^L/3: %.1f)"
          % (L, c[0], c[1], c[2], max(abs(x - 2**L / 3) for x in c)))

# ---------------- x3-saturation receipt (M_inf completely x3-invariant) ----
m13 = 3**13
S13 = set(census[13])
lhs = {(3 * r) % m13 for r in census[13]}
rhs = {y for y in census[13] if y % 3 == 0}
print("[A6] {3r mod 3^13: r in R_13} == {y in R_13: 3|y}:", lhs == rhs,
      " (sizes %d/%d)" % (len(lhs), len(rhs)))
# div3-chain: D(3j) = D(j)+1 receipt
ok3 = all(D(3*j) == D(j) + 1 for j in range(1, 5000) if D(j) < 60)
print("     D(3j) = D(j)+1 for j <= 5000:", ok3)

# ---------------- alpha = 1 control (grave-8 exhibit) ----------------
ctrl = [x for x in range(1, 100) if all(d < 2 for d in digs(x, 5))]
print("[A7] control alpha=1: M_inf(1)=E, E cap Z+ starts", ctrl[:9], "NONEMPTY")

# champion chD via R-construction cross-check (w <= 20)
for w in (18, 20):
    m = 3**(w+1)
    uinv = pow(ustar, -1, m)
    E = [0]
    for i in range(0, w + 1):
        E += [e + 3**i for e in E]
    mn = min(x for x in ((e * uinv) % m for e in E) if x > 0)
    print("[A8] min(R_%d\\{0}) = %d  (record champion chR[%d])" % (w+1, mn, w+1))
print("stage A done")
