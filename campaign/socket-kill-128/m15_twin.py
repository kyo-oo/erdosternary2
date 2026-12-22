#!/usr/bin/env python3
# M15 / D8a — TWIN SIDE: u2 = log_2(9)/8, dual census, Lambda sieve, M2 socket, cross-face
import time
from collections import Counter

def v2i(x): return (x & -x).bit_length() - 1
def inv(a, m): return pow(a, -1, m)

# ---------- u2 = log_2(9)/8 = log_2(3)/4 in Z_2 ----------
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
log9 = logp(3, P); log3 = logp(1, P)
assert v2i(log9) == 3 and v2i(log3) == 2, (v2i(log9), v2i(log3))
u2 = log9 >> 3
assert u2 % 2 == 1
assert (log3 >> 2) % (1 << (P - 8)) == u2 % (1 << (P - 8))
db = []; t = u2
for _ in range(64): db.append(t & 1); t >>= 1
d4 = []; t = u2
for _ in range(32): d4.append(t & 3); t >>= 2
print("[u2] unit; log2(3)/4 == log2(9)/8 OK; u2 mod 16 =", u2 % 16)
print("[u2] base-2 digits LSB[0..63]:", "".join(map(str, db)))
print("[u2] base-4 digits LSB[0..31]:", "".join(map(str, d4)))
u2inv = inv(u2, M2)
d4i = []; t = u2inv
for _ in range(24): d4i.append(t & 3); t >>= 2
print("[u2^-1] base-4 digits LSB[0..23]:", "".join(map(str, d4i)))

# ---------- the real identity (field discipline receipt) ----------
from mpmath import mp, log as mlog
mp.dps = 50
print("[R] log_3(4)*log_2(9) =", mlog(4)/mlog(3)*mlog(9)/mlog(2))
print("[R] u*~2log2/3, u2~log3/4: product = log2*log3/6 =",
      mlog(2)*mlog(3)/6, " (no p-adic field holds both: Z3 owns log4, Z2 owns log3,9; log2 nowhere)")

# ---------- dual census: base-4 digits of 3^m, m <= 250 ----------
cleans = []; badc = Counter(); fb = Counter(); firstbad = []
for m in range(0, 251):
    n = 3**m; ds = []; t = n
    while t: ds.append(t & 3); t >>= 2
    b = ds.count(2) + ds.count(3)
    badc[b] += 1
    if b == 0: cleans.append(m)
    else: firstbad.append(next(i for i, d in enumerate(ds) if d > 1))
print("[census] 3^m base-4-clean (digits in {0,1}) for m<=250:", cleans)
print("[census] bad-digit count histogram (first 10):", sorted(badc.items())[:10])
print("[census] mean bad digits ~ digits/2; first-bad-digit pos, min/median/max (m>=1):",
      min(firstbad), sorted(firstbad)[len(firstbad)//2], max(firstbad))
# literal mandate item: base-2 digit-2 count of 3^m
print("[vacuity] base-2 digits of 3^m in {0,1} by definition; count of 2s == 0 for all m<=250 (trivial)")

# ---------- SS count faces ----------
s2 = [bin(3**m).count('1') for m in range(0, 201)]
def s3(n):
    c = 0
    while n:
        if n % 3: c += 1
        n //= 3
    return c
s3p2 = [s3(2**n) for n in range(0, 201)]
print("[SS] s2(3^m): windowed minima m in [0,50],[51,100],[101,150],[151,200]:",
      [min(s2[a:b]) for a, b in ((0,50),(50,100),(100,150),(150,200))])
print("[SS] s2(3^m) last 10:", s2[191:201], "expected mean ~ m*log2(3)/2 ~", 200*1.585/2)
print("[SS] s3(2^n): windowed minima n in [0,50],[51,100],[101,150],[151,200]:",
      [min(s3p2[a:b]) for a, b in ((0,50),(50,100),(100,150),(150,200))])
print("[SS] s3(2^n) last 10:", s3p2[191:201], "(both -> infty by Senge-Straus: 1 nonzero digit in other base)")

# ---------- twin exponent sieve Lambda: m mod 2^t with 3^m mod 4^k in E4(k), 2k-2<=t ----------
Esets = {0: {0}}
for kk in range(1, 18):
    Esets[kk] = Esets[kk-1] | {e + 4**(kk-1) for e in Esets[kk-1]}
A = {0}
print("[Lambda] t |A_t| minpos branching(even t)")
branch_seq = []
for t in range(2, 31):
    if t % 2 == 0:
        kk = t // 2 + 1; mod = 2**t; q = 4**kk; Ek = Esets[kk]
        newA = set(); br = Counter()
        for a in A:
            c = 0
            for b in (0, 1):
                if pow(3, (a + b * 2**(t-1)) % mod, q) in Ek:
                    newA.add(a + b * 2**(t-1)); c += 1
            br[c] += 1
        A = newA
        branch_seq.append((t, dict(br)))
        mp_ = min((x for x in A if x > 0), default=None)
        print("%3d %7d %8s %s" % (t, len(A), mp_, dict(br)))
    else:
        A = {a + b * 2**(t-1) for a in A for b in (0, 1)}
        print("%3d %7d %8s  (lift x2)" % (t, len(A), min((x for x in A if x > 0), default=None)))
print("[Lambda] branching sequence (t, hist):", branch_seq)
print("[Lambda] 4-admissible forever (real): 3^4=81=1101_4 clean; min positive class = 4 for t>=3?",
      all(min((x for x in A2 if x > 0), default=None) == 4 for A2 in [A]))

# ---------- war exponent tree (mirror receipt) ----------
print("[war m-tree] t |A^3_t| minpos  (m mod 3^(t-1), 4^m mod 3^t in E3(t))")
for t in range(2, 11):
    mod = 3**(t-1); q = 3**t
    E3 = {0}
    for i in range(t): E3 |= {e + 3**i for e in E3}
    A3 = {m for m in range(mod) if pow(4, m, q) in E3}
    print("%3d %7d %8s" % (t, len(A3), min((x for x in A3 if x > 0), default=None)))

# ---------- twin M2 socket: census, champions, extinction ----------
for d in range(1, 13):
    q = 4**d
    U = inv(u2 % q, q)
    M2d = {U * e % q for e in Esets[d]}
    assert len(M2d) == 2**d
print("[M2] census |M2,d| == 2^d verified d=1..12 (IFS M2 = 4*M2 + u2^-1 + 4*M2)")
D = 24; Q = 1 << (2 * D); uc2 = u2 % Q
def clean4(j):
    t = (j * uc2) % Q; l = 0
    while t:
        if t & 3 > 1: return l
        t >>= 2; l += 1
    return l
ch2 = {}; maxlev = 0; best = []
t0 = time.time()
for j in range(1, 1000001):
    l = clean4(j)
    if l > maxlev: maxlev = l; best = [j]
    elif l == maxlev: best.append(j)
    if l:
        for d in range(l, 0, -1):
            if d in ch2: break
            ch2[d] = j
print("[M2] scan %.1fs; survival champions d, j_d, j_d/2^d:" % (time.time()-t0))
for d in range(1, max(ch2) + 1):
    print("   %2d %8d %8.3f" % (d, ch2[d], ch2[d] / 2.0**d))
print("[M2] extinction level for j<=10^6:", maxlev, "best j:", best[:6])
# deep re-check of best at 120-bit
Q2 = 1 << 120; ucb = u2 % Q2
for j in best[:6]:
    t = (j * ucb) % Q2; l = 0
    while t:
        if t & 3 > 1: break
        t >>= 2; l += 1
    print("   deep level of", j, "=", l)

# ---------- cross-face independence receipt ----------
PREC = 41; M3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
MC = 3**32; uc = ustar % MC
def clean3(j):
    t = (j * uc) % MC; l = 0
    while t:
        if t % 3 > 1: return l
        t //= 3; l += 1
    return l
print("[cross] twin level of war champions (2037,6111,4111,12333,36999,10363,31089,5215):",
      [(j, clean4(j)) for j in (2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215)])
print("[cross] war level of twin champions (deeper d):",
      [(d, ch2[d], clean3(ch2[d])) for d in sorted(ch2) if d >= 10])
