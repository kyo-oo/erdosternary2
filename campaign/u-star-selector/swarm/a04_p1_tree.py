#!/usr/bin/env python3
"""A04 (audit of I17 SCAN LAW) — PART 1: full survivor-tree walk to level 20
(2^20 = 1,048,576 nodes at L=20), scan-law census digit_{L+1}(4^r) = digit_{L-k}(4^c*j*u*)
for every node with dominant anchor (c,k), k>=deg(c), k <= L <= 2k, levels 1..20 fresh.
Also: strict-clean-prefix check (I17 statement 4) incl. pending-digit-2 violators,
node-count integrity (2^L per level, 128 classes at L=7), independent membership check.
Kill rule: pending digit d = digit_{L+1}(4^r); dead child t* = (2-d) mod 3 (u* = 1 mod 3).
"""
import time, random
from collections import defaultdict

t0 = time.time()
P = [3**i for i in range(64)]
M = P[22]                                  # carry 4^r mod 3^22 (digits 0..21)
DEG = {0: 0, 1: 1, 4: 5}

# u* = log(4)/3 mod 3^60 via lambda series (I14/I17 method)
P60 = P[60]
lam = 0
for n in range(1, 80):
    s, m2 = 0, n
    while m2 % 3 == 0: m2 //= 3; s += 1
    e = n - 1 - s
    if e >= 60: break
    if e < 0: continue
    term = P[e] * pow(m2, -1, P60) % P60
    lam = (lam + (term if n % 2 == 1 else -term)) % P60
u_star = lam
Vc = {c: (pow(4, c, P60) * u_star) % P60 for c in (0, 1, 4)}
# independent cross-check of u*: lteCoeff k = u_k must satisfy u_k = (4^u3^k - 1)/3^(k+1)
def lte(k):
    c = 1
    for r in range(k):
        c = c + P[r+1]*c*c + P[2*r+1]*c**3
    return c
for kk in (0, 1, 2, 5):
    assert lte(kk) % P[kk+1] == u_star % P[kk+1], kk          # exact recurrence (small k)
for kk in range(0, 26):                                        # modular check (fast)
    uk = (pow(4, P[kk], P[2*kk+3]) - 1) // P[kk+1]            # u_k mod 3^(k+2)
    assert uk % P[kk+1] == u_star % P[kk+1], kk                # banked: u_k = u* mod 3^(k+1)
print(f"[setup] u* mod 3^60 ok; lteCoeff==u* mod 3^(k+1) verified k=0..25; "
      f"u* mod 27 = {u_star % 27} (digit_1={ (u_star//3)%3 })", flush=True)

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def anchor(r):
    bc, bk = 0, -1
    for c in (0, 1, 4):
        k = 10**9 if r == c else v3(r - c)
        if k > bk: bc, bk = c, k
    return bc, bk

g = [pow(4, P[L], M) for L in range(20)]
g2 = [x * x % M for x in g]

cur_r, cur_w = [0], [1]
rows = []                                   # (Lv, nodes, ok, tot, per-c, sok4, stot4, pend2)
bad, stmt4_bad, strict_bad = [], [], []
snap = {}
for L in range(20):
    step, div = P[L], P[L+1]
    gl, gl2 = g[L], g2[L]
    nr, nw = [], []
    ar, aw = nr.append, nw.append
    for i in range(len(cur_r)):
        r = cur_r[i]; W = cur_w[i]
        d = (W // div) % 3
        dead = (2 - d) % 3
        if dead: ar(r); aw(W)
        if dead != 1: ar(r + step); aw(W * gl % M)
        if dead != 2: ar(r + 2*step); aw(W * gl2 % M)
    cur_r, cur_w = nr, nw
    Lv = L + 1
    assert len(nr) == 2**Lv
    if Lv in (7, 15): snap[Lv] = set(nr)
    ok = tot = sok = stot = pend2 = 0
    cc = defaultdict(int)
    half = P[(Lv + 1)//2]                   # k >= ceil(Lv/2) filter
    for i in range(len(nr)):
        r = nr[i]
        if r % half not in (0, 1, 4): continue
        c, k = anchor(r)
        if k >= 10**8 or k < DEG[c] or not (k <= Lv <= 2*k): continue
        W = nw[i]
        d = (W // P[Lv+1]) % 3
        j = (r - c) // P[k]
        read = (j * Vc[c]) % P60
        pred = (read // P[Lv - k]) % 3
        tot += 1; cc[c] += 1
        if pred == d: ok += 1
        else: bad.append((Lv, r, c, k, d, pred))
        if d == 2: pend2 += 1               # pending digit dirty -> stmt-4-as-written fails here
        # repaired strict prefix: digits 0..L-k-1 of read (rows k+1..L) must be clean
        x = read; clean = True
        for q in range(Lv - k):
            if x % 3 == 2: clean = False; break
            x //= 3
        stot += 1
        if clean: sok += 1
        else: strict_bad.append((Lv, r, c, k))
    rows.append((Lv, len(nr), ok, tot, dict(sorted(cc.items())), sok, stot, pend2))

print("\n=== A04 P1: fresh survivor-tree census, scan law (k<=L<=2k) ===")
print(" L  nodes      scanlaw   per-c{0,1,4}          strict(0..L-k-1)  pend=2")
for (Lv, n, ok, tot, cc, sok, stot, p2) in rows:
    print(f"{Lv:2d} 2^{Lv:<2d}={n:7d}  {ok:5d}/{tot:<5d}  {str(cc):<20s} {sok:5d}/{stot:<5d}   {p2}")
T = [x for x in rows if x[0] >= 17]
print(f"LEVELS 17..20: scan law {sum(x[2] for x in T)}/{sum(x[3] for x in T)}"
      f"  nodes-in-window {sum(x[3] for x in T)}  bad={bad[:3]}")
T13 = [x for x in rows if 13 <= x[0] <= 20]
print(f"LEVELS 13..20: scan law {sum(x[2] for x in T13)}/{sum(x[3] for x in T13)}")
print(f"ALL LEVELS 1..20: {sum(x[2] for x in rows)}/{sum(x[3] for x in rows)}")
print(f"statement-4 (as written, prefix 0..L-k incl pending): violators(pending=2) = "
      f"{sum(x[7] for x in T13)} of {sum(x[3] for x in T13)} window nodes")
print(f"repaired strict prefix 0..L-k-1 clean: {sum(x[5] for x in T13)}/{sum(x[6] for x in T13)}"
      f"  bad={strict_bad[:3]}")
print(f"integrity: |L7|={len(snap[7])} (==128: {len(snap[7])==128}); "
      f"|L15|={len(snap[15])} (==32768: {len(snap[15])==2**15})")

# independent membership check at L=15: r in tree  <=>  rows 0..15 of 4^r clean
random.seed(406)
s15 = snap[15]; mm_ok = mm_tot = 0; mism = []
for _ in range(400):
    r = random.randrange(3**15)
    W = pow(4, r, P[16])
    clean = True
    for q in range(16):
        if (W // P[q]) % 3 == 2: clean = False; break
    it = r in s15
    mm_tot += 1
    if clean == it: mm_ok += 1
    else: mism.append((r, clean, it))
print(f"independent membership sample L=15: {mm_ok}/{mm_tot}  mismatches={mism[:3]}")
print(f"[time {time.time()-t0:.1f}s]")
