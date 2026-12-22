import time
t0 = time.time()
def log(*a):
    print(" ".join(map(str, a)), flush=True)

# ============ SOULS ============
PREC = 50
M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)

L4 = 0
for k in range(1, PREC + 6):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k - v, M3) * inv(k2, M3)) % M3
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
log("SOUL u*: 7 mod 9, 664 mod 2187, 235352482 mod 3^20 -- OK")

P2 = 52; M2 = 1 << P2
u2 = 0
for k in range(1, 45):
    v = 0; k2 = k
    while k2 % 2 == 0: k2 //= 2; v += 1
    e = 2*(k-1) - v
    if e < P2:
        u2 = (u2 - pow(2, e, M2) * inv(k2, M2)) % M2
assert u2 % 16 == 13
u2inv = pow(u2, -1, M2)
log("SOUL u2: 13 mod 16 -- OK (u2 = -sum 4^(k-1)/k = log2(9)/8)")

def depth3(n, cap=50):
    x = (n*ustar) % M3; w = 0
    while w < cap and x % 3 <= 1:
        x //= 3; w += 1
    return w
def depth2a(n, cap=26):
    x = (n*u2) % M2; w = 0
    while w < cap and x % 4 <= 1:
        x //= 4; w += 1
    return w
def depth2b(n, cap=26):
    x = (n*u2inv) % M2; w = 0
    while w < cap and x % 4 <= 1:
        x //= 4; w += 1
    return w

pre = [(a, depth2a(a), depth2b(a)) for a in (10916, 43664, 121685, 486740, 22775145)]
log("twin convention probe (n, d2(n*u2), d2(n*u2inv)):", pre)
CONV_A = depth2a(22775145) == 24
CONV_B = depth2b(22775145) == 24
log("convention A (multiplier u2) matches K30 champion 24:", CONV_A, "| B:", CONV_B)

# ============ ATTACK 1 ============
log("\n=== ATTACK 1: doubly (x3,x4)-invariant subsets of Z/3^k ===")
def attack1(k):
    mod = 3**k
    seen = [False]*mod
    classes = []
    for x in range(mod):
        if seen[x]: continue
        o = []; y = x
        while True:
            o.append(y); seen[y] = True
            y = (4*y) % mod
            if y == x: break
        classes.append(o)
    ncl = len(classes)
    cid = [0]*mod
    for i, o in enumerate(classes):
        for z in o: cid[z] = i
    need = [frozenset(cid[(3*z) % mod] for z in o) for o in classes]
    cnt = 0; nonray = 0; forms = set()
    for mask in range(1 << ncl):
        ok = True
        for i in range(ncl):
            if (mask >> i) & 1:
                for j in need[i]:
                    if not (mask >> j) & 1:
                        ok = False; break
                if not ok: break
        if not ok: continue
        cnt += 1
        present = set(); has0 = False
        for i, o in enumerate(classes):
            if (mask >> i) & 1:
                if o == [0]:
                    has0 = True
                else:
                    z = o[0]; v = 0
                    while z % 3 == 0: z //= 3; v += 1
                    present.add((v, z % 3))
        good = True
        if present and not has0: good = False
        for (v, e) in present:
            if v+1 <= k-1 and (v+1, e) not in present: good = False
        if good:
            a1 = min([v for (v,e) in present if e == 1], default=-1)
            a2 = min([v for (v,e) in present if e == 2], default=-1)
            forms.add((a1, a2, has0))
        else:
            nonray += 1
    return ncl, cnt, nonray, len(forms)

for k in (4, 5, 6, 7):
    ncl, cnt, nonray, nforms = attack1(k)
    exp = (k+1)**2 + 1
    log(f"k={k}: #x4-orbits={ncl} (claim {2*k+1}) | doubly-inv subsets={cnt} (claim {exp}) | non-ray-form={nonray} | distinct ray forms={nforms}")

ok_lte = True
for n in range(1, 60):
    t = 4**n - 1; v = 0
    while t % 3 == 0: t //= 3; v += 1
    n2 = n; vv = 0
    while n2 % 3 == 0: n2 //= 3; vv += 1
    if v != 1 + vv: ok_lte = False
ok_ord = True
for k in range(1, 11):
    o = 3**(k-1)
    if pow(4, o, 3**k) != 1: ok_ord = False
    if k >= 2 and pow(4, o//3, 3**k) == 1: ok_ord = False
log(f"T1 receipts: LTE v3(4^n-1)=1+v3(n) n<60: {ok_lte} | ord(4 mod 3^k)=3^(k-1) k<=10: {ok_ord}")

# ============ ATTACK 2 ============
log("\n=== ATTACK 2: |4*E_d n E_d| = F_{d+2} + M-side + carry automaton ===")
def fib(n):
    a, b = 1, 1
    for _ in range(n-1): a, b = b, a+b
    return a
def genE(d):
    E = [0]
    for i in range(1, d+1):
        E = E + [x + 3**(i-1) for x in E]
    return E

resA = []
for d in range(1, 17):
    E = genE(d); m = 3**d; Es = set(E)
    A = sum(1 for x in E if (4*x) % m in Es)
    resA.append((d, A, fib(d+2), A == fib(d+2)))
log("E-side (d, |4Ed^Ed|, F_{d+2}, ok):", resA)

resB = []
for d in range(1, 14):
    m = 3**d
    Es = set(genE(d))
    Md = [j for j in range(m) if (j*ustar) % m in Es]
    Mdset = set(Md)
    B = sum(1 for j in Md if (4*j) % m in Mdset)
    resB.append((d, len(Md), len(Md) == 2**d, B, fib(d+2), B == fib(d+2)))
    if d == 12:
        log("M_12 first 8 (claim [0,7,21,63,97,189,265,291]):", sorted(Md)[:8])
log("M-side (d, |M_d|, =2^d, |4Md^Md|, F_{d+2}, ok):", resB)

E12 = genE(12); m12 = 3**12; Es12 = set(E12)
walk = []
for a in range(1, 6):
    mult = pow(4, a, m12)
    walk.append(sum(1 for x in E12 if (mult*x) % m12 in Es12))
log("x4-walk d=12 |4^a M_12 n M_12|, a=1..5:", walk, "(claim [377, 49, 119, 107, 37])")

def auto_count(d):
    v = {0: 1, 1: 0}
    for _ in range(d):
        nv = {0: 0, 1: 0}
        for c, w in v.items():
            for x in (0, 1):
                t = 4*x + c
                if t % 3 <= 1:
                    nv[t//3] += w
        v = nv
    return v[0] + v[1]
auto_ok = all(auto_count(d) == fib(d+2) for d in range(1, 17))
log("carry automaton (states {0,1}; 4x_i+c -> digit mod 3, carry div 3; 1->DEAD on digit 1):")
log("  matrix [[1,1],[1,0]] path-counts d=1..12:", [auto_count(d) for d in range(1, 13)], "all = F_{d+2} (d<=16):", auto_ok)

# ============ ATTACK 3 ============
log("\n=== ATTACK 3: S17 n-socket ===")
def census(n, d):
    cur = {0: 1}
    for _ in range(d):
        nxt = {}
        for c, w in cur.items():
            for x in (0, 1):
                t = n*x + c
                if t % 3 <= 1:
                    nxt[t//3] = nxt.get(t//3, 0) + w
        cur = nxt
    return sum(cur.values())
def bruteN(n, d):
    m = 3**d; Es = set(genE(d))
    return sum(1 for x in Es if (n*x) % m in Es)

mism = 0
for n in (2, 4, 5, 7, 10, 13, 16, 22, 25, 28, 43, 49):
    for d in (4, 6, 8):
        if census(n, d) != bruteN(n, d):
            mism += 1; log("  MISMATCH", n, d, census(n, d), bruteN(n, d))
log("independent carry-DP vs brute E_d-enumeration: mismatches =", mism)

dead = all(census(n, 24) == 1 for n in range(2, 50) if n % 3 == 2)
log("mod-3 barrier machine-check: n=2 mod 3 in [2,50): census(n,24)==1 (only x=0) for all:", dead)

claim = {4:[8,13,21,34,55,89,144,233,377], 7:[8,13,21,34,55,89,144,233,377],
 10:[9,15,25,40,64,104,169,273,441], 13:[6,9,13,19,28,41,60,88,129],
 16:[5,7,9,12,16,21,28,37,49], 19:[9,14,21,31,46,68,100,147,216],
 22:[5,6,8,10,13,18,24,32,43], 25:[6,9,13,19,28,41,60,88,129],
 28:[12,18,27,45,75,125,200,320,512], 31:[7,10,15,23,35,52,77,115,173],
 34:[7,9,11,13,16,21,29,41,57], 37:[8,11,16,24,36,53,77,112,164],
 40:[5,7,10,14,19,26,36,50,69], 43:[6,8,11,14,18,22,27,32,38],
 46:[8,11,14,17,20,23,27,32,38], 49:[6,9,13,18,24,31,39,48,58]}
tabok = True
for n, vals in claim.items():
    for i, V in enumerate(vals):
        if census(n, 4+i) != V:
            tabok = False; log("  TABLE MISMATCH n=%d k=%d: got %d claim %d" % (n, 4+i, census(n, 4+i), V))
log("S17 N_k table (16 n's x k=4..12):", "ALL MATCH" if tabok else "MISMATCHES ABOVE")

def freepart(n):
    while n % 3 == 0: n //= 3
    return n
canon = [n for n in range(2, 401) if freepart(n) % 3 == 1]
log("canonical n in [2,400] (3-free part = 1 mod 3): count =", len(canon), "(claim 201)")
frees = sorted(set(freepart(n) for n in canon))
surv12 = [m for m in frees if census(m, 12) >= 2]
surv20 = [m for m in frees if census(m, 20) >= 2]
log("distinct 3-free parts:", len(frees), "| survive depth 12:", len(surv12), "| survive depth 20:", len(surv20))
spot = [4, 13, 16, 22, 25, 43, 46, 49, 52, 58, 91, 100, 118, 241, 397]
log("15 spot-checks (n, N_20):", [(n, census(n, 20)) for n in spot])
log("strip-3: N8(12)==N8(4):", census(12,8) == census(4,8), "| N8(21)==N8(7):", census(21,8) == census(7,8), "| N10(48)==N10(16):", census(48,10) == census(16,10))
for n in (43, 46, 49, 16):
    Ns = [census(n, kk) for kk in (12, 16, 20, 24, 28)]
    rho = (Ns[4]/Ns[2])**(1/8) if Ns[2] else 0.0
    log(f"rho probe n={n}: N_12,16,20,24,28 = {Ns}, late slope (N28/N20)^(1/8) = {rho:.4f} (S17 claims {1.0076 if n==43 else 1.1129 if n==46 else 1.0076 if n==49 else 1.3247})")

# ============ ATTACK 4 ============
log("\n=== ATTACK 4: K30 joint, n <= 10^6 re-run ===")
U2 = u2 if (CONV_A or not CONV_B) else u2inv
N = 10**6
d3 = [0]*(N+1); d2 = [0]*(N+1)
ust = ustar; M3l = M3; M2l = M2
for n in range(1, N+1):
    x = (n*ust) % M3l; w = 0
    while w < 40 and x % 3 <= 1:
        x //= 3; w += 1
    d3[n] = w
    y = (n*U2) % M2l; w2 = 0
    while w2 < 26 and y % 4 <= 1:
        y //= 4; w2 += 1
    d2[n] = w2
mx3 = max(d3); i3 = d3.index(mx3)
mx2 = max(d2); i2 = d2.index(mx2)
mins = [0]*(N+1)
for n in range(1, N+1):
    mins[n] = d3[n] if d3[n] < d2[n] else d2[n]
mxm = max(mins); im = mins.index(mxm)
log("maxd3 = %d @ %d | maxd2 = %d @ %d | maxmin = %d @ %d" % (mx3, i3, mx2, i2, mxm, im))
log("claims @1e6: maxd3 31 @ 422415, maxd2 19, maxmin 12 @ 296553")
champ = []
for w in range(20, 32):
    champ.append(next(i for i in range(1, N+1) if d3[i] >= w))
log("war champions w=20..31:", champ)
log("claim: [2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215, 15645, 46935, 140805, 422415]")
jch = []
for L in range(1, 13):
    jch.append(next(i for i in range(1, N+1) if mins[i] >= L))
log("joint champions L=1..12:", jch)
log("claim: [1, 4, 16, 21, 336, 336, 1344, 6997, 75433, 108709, 296553, 296553]")
sx = sum(d3[1:]); sy = sum(d2[1:])
sxy = sxx = syy = 0
for n in range(1, N+1):
    a = d3[n]; b = d2[n]
    sxy += a*b; sxx += a*a; syy += b*b
r = (N*sxy - sx*sy) / ((N*sxx - sx*sx)**0.5 * (N*syy - sy*sy)**0.5)
log("Pearson r(d3,d2) over 10^6: %.6f (K30 claim ~0; null width +-%.5f)" % (r, N**-0.5))
cm = []
for k in range(0, 13):
    sel = [d2[n] for n in range(1, N+1) if d3[n] == k]
    cm.append((k, len(sel), round(sum(sel)/len(sel), 4)))
log("E[d2 | d3=k] (k, count, mean):", cm)
jr = []
for L in range(1, 13):
    SJ = sum(1 for n in range(1, N+1) if mins[n] >= L)
    jr.append((L, SJ, round(SJ * 3**L / N, 3)))
log("joint survivors (L, S_J(L), S_J*3^L/N):", jr)
deep = [(n, d3[n], d2[n]) for n in range(1, N+1) if d3[n] >= 30]
log("deep war set d3>=30 (n, d3, d2):", deep)
f2 = depth2a if (CONV_A or not CONV_B) else depth2b
amps = [422415, 1267245, 2729236, 3495775, 10487325, 22775145, 16292857, 17685097, 24198757, 6538837]
log("grand champions (n, d3, d2):", [(n, depth3(n), f2(n)) for n in amps])
log("claims: 422415(31,0) 1267245(_,1) 2729236(_,3) 3495775(45,0) 10487325(46,_) 22775145(_,24) 16292857(17,16) 17685097(14,16) 24198757(15,15) 6538837 min>=13")
log("min(6538837) =", min(depth3(6538837), f2(6538837)))
log("twin anchors (n, d2):", [(a, f2(a)) for a in (10916, 43664, 121685, 486740)], "(claim d = 15..19)")
log("\nTOTAL TIME: %.1f s" % (time.time() - t0))
