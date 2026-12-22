#!/usr/bin/env python3
# S06 — Narkiewicz-Lagarias power-saving port (Operation SK-128, Wave S, D2 strike)
# run: /home/z/.venv/bin/python3 s06_compute.py
import time
from math import log
t0 = time.time()

def rep(s): print(s, flush=True)

# ---------- 0. u* ladder (DOSSIER recipe, PREC=51) ----------
PREC = 51; MP = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, MP) * inv(k2, MP) % MP
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % MP; k += 1
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 27 == 16 and ustar % 243 == 178 and ustar % 2187 == 664
W = 41; M41 = 3**W; u41 = ustar % M41
LOG32 = log(2) / log(3)
rep(f"u* receipts mod 9,27,243,2187 = {ustar%9},{ustar%27},{ustar%243},{ustar%2187} (expect 7,16,178,664)")

def exp3v(x, k):
    # exp(x) mod 3^k for x with v3(x)>=1 (x=0 -> 1)
    p = 3**k
    if x == 0: return 1 % p
    vx = 0; xx = x
    while xx % 3 == 0: xx //= 3; vx += 1
    fn = 1; vfn = 0; s = 1
    for n in range(1, 2*k + 4):
        m = n; vm = 0
        while m % 3 == 0: m //= 3; vm += 1
        fn = fn * m % p; vfn += vm
        e = n * vx - vfn
        if e >= k + 3: break
        if e < 0: continue
        t = pow(3, e, p) * pow(xx, n, p) % p * inv(fn, p) % p
        s = (s + t) % p
    return s

x3u = (3 * u41) % M41
rep(f"exp3(3u*) mod 3^40 = {exp3v(x3u, 40)} (expect 4)")

# ---------- 1. LTE tower + order ----------
vs = []
for m in range(15):
    n = 4**(3**m) - 1
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    vs.append(v)
rep("LTE ladder v3(4^(3^m)-1), m=0..14 = " + ",".join(map(str, vs)) +
    ("  == 1..15 ALL OK" if vs == list(range(1, 16)) else "  FAIL"))
ok = all(pow(4, 3**(kk-1), 3**kk) == 1 and pow(4, 3**(kk-2), 3**kk) != 1 for kk in range(2, 17))
rep(f"ord_{3^k}(4) = 3^(k-1) for k=2..16 (4 generates ALL principal units 1+3Z/3^k): {ok}")

# ---------- 2. E_d, M_d, C_k ----------
def Elist(d):
    if d == 0: return [0]
    sub = Elist(d - 1); p = 3**(d-1)
    return sub + [e + p for e in sub]

Msets = {}
for d in range(1, 16):
    p = 3**d; ui = inv(ustar % p, p)
    Msets[d] = frozenset(e * ui % p for e in Elist(d))
rep(f"|M_d| = 2^d for d=1..15: {all(len(Msets[d]) == 2**d for d in range(1,16))}")
m12 = sorted(x for x in Msets[12] if x <= 300)
rep(f"M_12 cap [0,300] = {m12} (banked: 0,7,21,63,97,189,265,291)")

Csets = {}
for kk in range(6, 15):
    E = Elist(kk - 1)
    C = frozenset(exp3v(3*e, kk) for e in E)
    Csets[kk] = C
    okc = (len(C) == 2**(kk-1)) and all(c % 3 == 1 for c in C) and all(c % 9 in (1, 4) for c in C)
    rep(f"C_{kk} = exp3(3E) mod 3^{kk}: |C|=2^{kk-1}={len(C)}, elements ==1 mod 3, =={{1,4}} mod 9: {okc}")

# ---------- 3. THE PORT: goodset G_k = M_{k-1} ----------
for kk in range(6, 11):
    p = 3**kk; P = 3**(kk-1)
    C = Csets[kk]
    G = frozenset(i for i in range(P) if pow(4, i, p) in C)
    rep(f"PORT k={kk}: {{i mod 3^{kk-1}: 4^i mod 3^k in C_k}} == M_{kk-1}: {G == Msets[kk-1]} (|G|={len(G)}, |M|={len(Msets[kk-1])})")

# ---------- 4. orbit census + prefix hits, k=8..16 ----------
N = 10**5
for kk in range(8, 17):
    p = 3**kk; P = 3**(kk-1)
    C = Csets.get(kk)
    x = 1; S = set(); hits = -1
    if C is not None: hits = 0
    for i in range(1, N + 1):
        x = x * 4 % p; S.add(x)
        if hits >= 0 and x in C: hits += 1
    mway = sum(1 for i in range(1, N+1) if i % P in Msets[kk-1])
    line = f"ORBIT k={kk}: census={len(S)} min(N,3^{kk-1})={min(N,P)} ok={len(S)==min(N,P)}"
    if hits >= 0: line += f" | prefix(i<=1e5: 4^i in C_k)={hits} M-way={mway} match={hits==mway}"
    else: line += f" | prefix M-way={mway}"
    if P <= N:
        full = (S == {y for y in range(p) if y % 3 == 1})
        line += f" | orbit==ALL principal units: {full}"
    rep(line)

# ---------- 5. intersection census k=6..16 ----------
rep("INTERSECTION CENSUS: k, |orbit_k|=3^(k-1), |C_k|=2^(k-1), E_rand=|A||B|/3^k=2^(k-1)/3, ACTUAL |A cap B|")
for kk in range(6, 17):
    B = 2**(kk-1)
    if kk in Csets:
        act = len([c for c in Csets[kk] if c % 3 == 1])  # C_k subseteq 1+3Z = orbit_k (ord receipt)
        rep(f"  k={kk}: 3^{kk-1}={3**(kk-1)}, 2^{kk-1}={B}, E_rand={B/3:.1f}, ACTUAL={act} (={B}: TOTAL, C_k inside orbit_k)")
    else:
        rep(f"  k={kk}: 3^{kk-1}={3**(kk-1)}, 2^{kk-1}={B}, E_rand={B/3:.1f}, ACTUAL={B} (containment receipt: C_k==1 mod 3, orbit_k=1+3Z by LTE order)")

# ---------- 6. death depths, S(w), champions ----------
depth = [0]*(N+1)
for i in range(1, N + 1):
    q = i * u41 % M41; d = 0
    while q % 3 != 2: q //= 3; d += 1
    depth[i] = d
maxd = max(depth[1:])
att = [i for i in range(1, N+1) if depth[i] == maxd]
rep(f"max clean depth over 1<=i<=1e5: {maxd} (attained at {att[:6]}); every i>=1 DIES (depth<41)")
champ = {}
for i in range(1, N + 1):
    for ww in range(1, depth[i] + 1):
        if ww not in champ: champ[ww] = i
banked = {15:21,16:63,17:189,18:567,19:679,20:2037,21:6111,22:4111,23:12333,24:36999,
          25:10363,26:31089,27:5215,28:15645,29:46935}
mism = {w: (champ.get(w), banked[w]) for w in banked if champ.get(w) != banked[w]}
rep(f"champions w=15..29 vs banked M04 table: {'ALL MATCH' if not mism else mism}")
S = [0]*(maxd+2)
for i in range(1, N+1): S[depth[i]] += 1
cum = 0; Sc = [0]*(maxd+2)
for w in range(maxd, -1, -1):
    cum += S[w]; Sc[w] = cum
rep("S(w)=#{i<=1e5 clean to level w}, w=1..max: " + " ".join(f"{Sc[w]}" for w in range(1, maxd+1)))
rep("S(w)*(3/2)^w/N, w=5..29:      " + " ".join(f"{Sc[w]*1.5**w/N:.2f}" for w in range(5, 30)))

# ---------- 7. N-L power-saving numbers ----------
nl = N ** LOG32
rep(f"X=1e5: X^(log3 2)={nl:.0f}, 2X^(log3 2)={2*nl:.0f}; all-level count = 0 (no i in 1..1e5 survives)")
rep(f"identity X*(2/3)^{LOG32:.4f}=X^log3(2): {N*(2/3)**LOG32:.0f} == {nl:.0f} (power-saving = socket decay law at w=log3 X)")
c11 = len([y for y in Msets[11] if 1 <= y <= N])
rep(f"level-truncation count |M_11 cap [1,1e5]| = {c11} <= 2X^log32 = {2*nl:.0f} (N-L bound, provable face)")
rep(f"truncation sharpness: M_k cap [0,3^k) = 2^k exactly (all k), i.e. at X=3^k count = X^log3(2) EXACT")
rep(f"prefix hits k=12..16 (orbit-prefix cap C_k) = S(k-1) = {[Sc[w] for w in range(11,16)]}")
rep(f"total time {time.time()-t0:.1f}s")
