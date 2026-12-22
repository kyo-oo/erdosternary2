#!/usr/bin/env python3
# D03 adversarial audit — SK-128 Wave D. Independent rebuild: u* ladder, x-a transducer.
import random, time
from math import gcd
random.seed(314159)
t0 = time.time()
def log(*a): print(*a, flush=True)

# ---------------- u* (DOSSIER ladder) ----------------
PREC = 80; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0
for k in range(1, PREC + 5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
def digs(x, L):
    x %= 3**L; out = []
    for _ in range(L):
        out.append(x % 3); x //= 3
    return out
ref = "121022010212101121000120012010002120112102000111102110102201"
log("[u*] 7 mod 9:", ustar % 9 == 7, "| 664 mod 2187:", ustar % 2187 == 664,
    "| 235352482 mod 3^20:", ustar % 3**20 == 235352482, "| digits[0:60]==DOSSIER:",
    ''.join(map(str, digs(ustar, 60))) == ref)
PP = 60; MP = 3**PP
alpha = inv(ustar % MP, MP)
log("[u*] alpha=u*^-1 == 1 mod 3:", alpha % 3 == 1, "| alpha*u*==1 mod 3^60:", (alpha*ustar) % MP == 1)

def first2(x, L):
    for i, d in enumerate(digs(x, L)):
        if d == 2: return i
    return L
def cdepth(j, L=45): return first2((j % 3**L) * ustar % 3**L, L)

# ---------------- (1) K13 aperiodicity ----------------
log("\n### (1) K13 aperiodicity proof")
bad = 0
for _ in range(300):
    w = random.randint(0, 6); p = random.randint(1, 6)
    pre = [random.randint(0, 2) for _ in range(w)]
    tail = [random.randint(0, 2) for _ in range(p)]
    D = sum(tail[i]*3**i for i in range(p)); xlo = sum(pre[i]*3**i for i in range(w))
    L = w + 7*p + 7
    num = xlo*(3**p - 1) - 3**w * D
    x = (num % 3**L) * inv(3**p - 1, 3**L) % 3**L
    if digs(x, L) != pre + [tail[i % p] for i in range(L - w)]: bad += 1
log("[K13] EP=>Q telescoping identity (300 random EP streams):", "PASS" if bad == 0 else f"FAIL {bad}")
def ld_digits(a, b, L):
    r = a % b; out = []
    for _ in range(L):
        t = 3*r; out.append(t // b); r = t % b
    return out
okr = True
for (a, b) in [(1,2),(-1,2),(-7,2),(5,2),(22,7),(-335,31)]:
    x = (a % MP) * inv(b, MP) % MP
    if digs(x, 50) != ld_digits(a % b, b, 50): okr = False
log("[K13] Q=>EP long-division digit match:", "PASS" if okr else "FAIL")

# ---------------- transducer core ----------------
def run_out(c, sdigits, prec):
    m3 = 3**prec; a = alpha % m3; cc = c % m3; outs = []
    for d in sdigits:
        t = (cc + d*a) % m3
        outs.append(t % 3); cc = (t - (t % 3)) // 3
    return outs
def v3(x, cap=PP):
    x %= 3**cap
    if x == 0: return cap
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def t1(c, c2):
    dlt = (c - c2) % MP
    if dlt == 0: return "EQ"
    v = v3(dlt)
    if v >= PP - 8: return "DEEP"
    ell = v + 1
    x = (-c * ustar) % 3**ell
    s = digs(x, ell)
    o1 = run_out(c, s, ell + 6); o2 = run_out(c2, s, ell + 6)
    return "PASS" if (o1 == [0]*ell and o2[:v] == [0]*v and o2[v] != 0) else "FAIL"
def carry_w(x, w):
    cc = 0
    for i in range(w):
        t = (cc + ((x // 3**i) % 3) * alpha) % MP
        cc = (t - (t % 3)) // 3
    return cc

# ---------------- (2) K16 ----------------
log("\n### (2) K16 suffix construction + 3^w bound")
ok = True
for w in range(1, 9):
    if len(set(carry_w(x, w) for x in range(3**w))) != 3**w: ok = False
log("[K16] |C_w| = 3^w (full inputs, w=1..8):", "PASS" if ok else "FAIL")
C4 = [carry_w(x, 4) for x in range(81)]
cnt = {"PASS": 0, "FAIL": 0}
for i in range(81):
    for j in range(i+1, 81):
        r = t1(C4[i], C4[j]); cnt[r] = cnt.get(r, 0) + 1
log("[K16] T1 suffix on ALL 3240 width-4 carry pairs:", cnt)
C8 = [carry_w(x, 8) for x in range(3**8)]
FR = {}   # clean frontier, depth w
def frontier(w):
    if w in FR: return FR[w]
    out = []
    for e in range(2**w):
        ew = 0; x = e
        for i in range(w): ew += (x & 1) * 3**i; x >>= 1
        t = alpha * ew % MP
        O = t % 3**w
        out.append((ew, (t - O) // 3**w, O))
    FR[w] = out; return out
CYC = []
def exact_period(word):
    p = len(word)
    return not any(p % d == 0 and word == word[:d]*(p//d) for d in range(1, p))
for p in range(1, 9):
    for m in range(2**p):
        word = [(m >> i) & 1 for i in range(p)]
        if exact_period(word):
            CYC.append((p, m, alpha * m % MP * inv(3**p - 1, MP) % MP))
cyc_set = [c for _, _, c in CYC]
fam = {"width8-full": C8, "clean-frontier(d10)": [c for _, c, _ in frontier(10)],
       "cycle-carries": cyc_set, "random-Z3": [random.randrange(MP) for _ in range(400)]}
for name, S in fam.items():
    cnt2 = {"PASS": 0, "FAIL": 0}
    for _ in range(300):
        a, b = random.sample(range(len(S)), 2)
        r = t1(S[a], S[b]); cnt2[r] = cnt2.get(r, 0) + 1
    log(f"[K16] T1 on 300 random pairs from {name}:", cnt2)
sl = [len(set(carry_w(x, W) % 3**W for x in range(3**W))) for W in range(1, 10)]
log("[K16] width-W slice counts:", sl, "(K16: 3,6,20,48,219,280,1969,5817,17171)")
for W in range(1, 7):
    u = set()
    for w in range(0, 11):
        for x in range(3**w): u.add(carry_w(x, w) % 3**W)
    log(f"[K16] union index W={W}: {len(u)} (expect {3**W})")
okT2 = True
for _ in range(60):
    W = random.randint(1, 6)
    c = random.randrange(MP); c2 = (c + 3**W * random.randrange(MP // 3**W)) % MP
    for _ in range(10):
        s = [random.randint(0, 2) for _ in range(W)]
        if run_out(c, s, W + 6) != run_out(c2, s, W + 6): okT2 = False
log("[K16] T2(<=) c=c' mod 3^W => same outputs (60 pairs x 10 suffixes):", "PASS" if okT2 else "FAIL")
log("[K16] champion collision v3(274*alpha-7):", v3((274*alpha - 7) % MP, 20), "(receipt >=12)")

# ---------------- (3) K15 ----------------
log("\n### (3) K15 cycles + reachability (independent)")
okf = all(len(set(c for _, c, _ in frontier(w))) == 2**w for w in range(0, 13))
log("[K15] |clean frontier| = 2^w for w=0..12 (w=10:1024, w=12:4096):", "PASS" if okf else "FAIL")
log("[K15] exact-period clean words p<=8:", len(CYC), "(K15: 472)")
UN48 = set()
for w in range(0, 13):
    for _, c, _ in frontier(w): UN48.add(c % 3**48)
hits = [(p, m) for (p, m, c) in CYC if c % 3**48 in UN48]
log("[K15] cycle carries hitting reachable set (mod 3^48, depths 0..12):", hits, "(K15: only (1,0))")
c = alpha * inv(2, MP) % MP
t = (c + alpha) % MP
log("[K15] fixed point alpha/2: out=", t % 3, "(expect 0) | fixed:", ((t - t % 3)//3 - c) % 3**58 == 0,
    "| c=2 mod 3:", c % 3 == 2)
def mobius(n):
    if n == 1: return 1
    mu = 1; x = n; d = 2
    while d*d <= x:
        if x % d == 0:
            x //= d
            if x % d == 0: return 0
            mu = -mu
        d += 1
    return (-mu if x > 1 else mu)
def divs(n): return [d for d in range(1, n+1) if n % d == 0]
cl = sum(sum(mobius(p//d)*2**d for d in divs(p))//p for p in range(1, 21))
fu = sum(sum(mobius(p//d)*3**d for d in divs(p))//p for p in range(1, 21))
log("[K15] census p<=20: clean =", cl, "(111013) | full =", fu, "(268807044) | with-2 =", fu-cl, "(268696031)")
badt = []
for (ew, cc, O) in random.sample(frontier(8), 60):
    Ls = first2((MP - cc) * ustar % 3**45, 45)
    if Ls != cdepth(O, 45) - 8: badt.append((ew, Ls, cdepth(O, 45)))
log("[K15] T3 L*(c_w)=D(O_w)-w (60 spot checks @ w=8):", "PASS" if not badt else badt[:3])

# ---------------- (4) K25 ----------------
log("\n### (4) K25 census + riders")
cnt3 = 0; cands = []
for b in range(1, 201):
    if b % 3 == 0: continue
    for a in range(-400, 401):
        if a != 0 and gcd(abs(a), b) == 1:
            cnt3 += 1; cands.append((a, b))
log("[K25] candidate count |a|<=400, b<=200, 3!|b, gcd=1, a!=0:", cnt3, "(K25: 73606)")
def rdepth(a, b, L=40):
    return first2((a % 3**L) * inv(b, 3**L) % 3**L * ustar % 3**L, L)
sample = random.sample(cands, 200) + [(-335, 31), (243, 85), (-256, 65), (81, 85)]
dd = sorted(((rdepth(a, b), a, b) for (a, b) in sample), reverse=True)
log("[K25] 200 random + 4 champions: survivors to depth 40:", [t for t in dd if t[0] == 40])
log("[K25] top:", dd[:4], "(expect 34/-335/31, 24/243/85, 24/-256/65, 23/81/85)")
log("[K25] integer face:", [(j, cdepth(j)) for j in (291, 189, 97, 63, 21, 7)], "(expect 17,17,16,16,15,14)")
log("[K25] rider ADDRESS streams digits(m/2):")
for m in (-7, -5, -1, 1, 5, 7):
    ds = digs((m % MP) * inv(2, MP) % MP, 60)
    f2 = next((i for i, d in enumerate(ds) if d == 2), None)
    log(f"   m={m:+d}: head={ds[:6]} first2={f2}" + ("  ETERNAL-CLEAN" if f2 is None else ""))
log("[K25] rider INTEGER faces digits(m*u*) clean depth:",
    [(m, cdepth(m)) for m in (-7, -5, -1, 1, 5, 7)])
for m in (-1, -7):
    pin = (m % 243) * inv(2, 243) % 243 * inv(ustar % 243, 243) % 243
    log(f"[K25] pin: m/(2u*) mod 243, m={m}: {pin}", "(expect", 43 if m == -1 else 58, ")")
log("[K25] face-1 coefficients as POINTS: depth(-u*/2) =", cdepth((-inv(2, MP)) % MP),
    "(K25: 2), depth(-7u*/2) =", cdepth((-7*inv(2, MP)) % MP), "(K25: 1)")
for (dd_, mm) in [(2,1),(8,1),(8,3),(13,2),(13,5),(13,6),(20,1),(26,9),(80,39),(91,45)]:
    ds = digs((-mm % MP) * inv(dd_, MP) % MP, 45)
    p = next((q for q in range(1, 13) if ds[:q] == ds[q:2*q]), None)
    log(f"[K25] delta-table r=-{mm}/{dd_}: clean={all(d!=2 for d in ds)}, period={p}")

# ---------------- K13 sec3 minDFA spot ----------------
log("\n### K13 sec3 minDFA spot (w=1..5)")
tbl = {1: 5, 2: 8, 3: 12, 4: 19, 5: 28}
for w in range(1, 6):
    W1 = w + 1
    Lw = set(j for j in range(3**W1) if first2(j * ustar % 3**W1, W1) == W1)
    classes = set()
    for k in range(0, W1 + 1):
        for v in range(3**k):
            r = frozenset(tuple(digs(u, W1 - k)) for u in range(3**(W1 - k))
                          if (v + 3**k * u) % 3**W1 in Lw)
            classes.add(r)
    log(f"   w={w}: |L_w|={len(Lw)} (2^{W1}={2**W1}) minDFA={len(classes)} (K13: {tbl[w]})")
log(f"\n[time] {time.time()-t0:.1f}s")
