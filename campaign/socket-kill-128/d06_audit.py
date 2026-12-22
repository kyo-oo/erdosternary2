#!/usr/bin/env python3
# D06 audit — genericity lane (Operation SK-128, Wave D). READ-ONLY inputs; all numbers re-derived.
import math, random, statistics, time, cmath
T0 = time.time(); random.seed(200613)

# ---------------- u* ladder (PREC=72, DOSSIER recipe) ----------------
PREC = 72; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
L4 = 0
for k in range(1, PREC + 12):
    k2 = k; v = 0
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k - v, M3) * inv(k2, M3)) % M3
ustar = L4 // 3
def digs(x, n):
    ds = []; y = x
    for _ in range(n): y, d = divmod(y, 3); ds.append(d)
    return ds
print("[L0] digits60:", ''.join(map(str, digs(ustar, 60))) ==
      "121022010212101121000120012010002120112102000111102110102201",
      "| mod2187:", ustar % 2187, "| mod9:", ustar % 9)
def depth(n, u=None, cap=71):
    u = ustar if u is None else u
    x = (n * u) % M3; w = 0
    while x % 3 != 2:
        x //= 3; w += 1
        if w >= cap: return cap
    return w

# ---------------- [1] K21 genericity lane ----------------
print("\n[1] K21")
print("depth(1) =", depth(1), "(claim 1: u* digit_1 = 2)")
CH = {7:14,21:15,63:16,97:16,189:17,291:17,265:13,679:19,2037:20,4111:22,6111:21,
      12333:23,36999:24,10363:25,31089:26,5215:27,15645:28,46935:29,140805:30,
      422415:31,1267245:32,3495775:45,10487325:46,1515312610:57,68728276381:61}
bad = [(j, d, depth(j)) for j, d in CH.items() if depth(j) != d]
print("banked champion depths 25/25 reproduced:", not bad, bad if bad else "")
for w in [6, 12]:
    j0 = inv(ustar % 3**w, 3**w)
    print(f"m_w <= u*^-1 mod 3^w (w={w}): depth({j0}) = {depth(j0)} >= {w}:", depth(j0) >= w)
def census_counts(u, wmax):
    M = [0]; out = []
    for w in range(wmax):
        pw = 3**w; m3w = 3**(w+1); Mn = []
        for c in M:
            dg = ((c*u) % m3w // pw) % 3; po = (2 - dg) % 3
            for t in range(3):
                if t != po: Mn.append(c + t*pw)
        M = Mn; out.append(len(M))
    return out
alpha = (1 + sum(3**(2**e) for e in range(0, 7))) % M3   # digit 1 at {0,1,2,4,8,16,32,64}
print("census u* = 2^w (w<=12):", census_counts(ustar, 12) == [2**w for w in range(1, 13)],
      "| census ALPHA:", census_counts(alpha, 12) == [2**w for w in range(1, 13)])
print("alpha unit:", alpha % 3 == 1, "| digits in {0,1}:", all(d < 2 for d in digs(alpha, 71)),
      "| depth_alpha(1) =", depth(1, alpha, 71), "(=71 cap => m_w(alpha)=1 forever)")

# ---------------- [3]+[5] MAIN PASS to N=3^13 ----------------
print("\n[3/5] main pass N=3^13=1594323")
M46 = 3**46; u46 = ustar % M46
L13 = 3**13
firstex = [10**9]*46; firstfree = [10**9]*46
Srun = 0.0; msn = {100:0.0,1000:0.0,10**4:0.0,10**5:0.0,10**6:0.0}
cnt = [0]*46; cnt12 = None; hist300 = []; sumd = 0; sumdf = 0.0; ndf = 0; maxd = 0
for n0 in range(1, L13 + 1):
    x = (n0 * u46) % M46; w = 0
    while x % 3 != 2:
        x //= 3; w += 1
    if w > maxd: maxd = w
    Srun += (2.0/3.0)**w
    if n0 in msn: msn[n0] = Srun
    if n0 < firstex[w]: firstex[w] = n0
    cnt[w] += 1; sumd += w
    if n0 % 3:
        if n0 < firstfree[w]: firstfree[w] = n0
        sumdf += w; ndf += 1
    if n0 <= 300: hist300.append(w)
    if n0 == 531441: cnt12 = cnt[:]
print("S(N)/N:", {k: round(v/k, 5) for k, v in sorted(msn.items())},
      "\n   (S13 quotes: .60108 @1e2, .60002 @1e3, .60001 @1e4, .60000 @1e5-1e7)")
print("mean depth @3^13:", round(sumd/L13, 4), "| E[W|3-free]:", round(sumdf/ndf, 4),
      "| maxd:", maxd, "(expect 32 = m_32)")
mw = [0]*46; Xw = [0]*46
for w in range(1, 46):
    mw[w] = min(firstex[w:]); Xw[w] = min(firstfree[w:])
K21 = [1,3,4]+[7]*11+[21,63,189,567,679,2037,4111,4111]+[5215]*5+[15645,46935,140805,422415,1267245]
print("m_w w=1..32 == K21 table:", mw[1:33] == K21)
DOS = [2037,6111,4111,12333,36999,10363,31089,5215,15645,46935,140805]  # DOSSIER w=20..30
print("first j with D(j)=w EXACTLY, w=20..30 == DOSSIER table:", firstex[20:31] == DOS, firstex[20:31])
rawok = all(mw[w] == min(3*mw[w-1], Xw[w]) for w in range(1, 33))
print("K17 raw recursion m_w = min(3*m_{w-1}, X_w) holds w=1..32:", rawok)
cprev = [mw[w]/(1.5**w) for w in range(46)]
perpok = all(abs(cprev[w] - min(2*cprev[w-1], Xw[w]/1.5**w)) < 1e-9*max(1, cprev[w]) for w in range(1, 33))
print("S19 normalized perpetuity c_w = min(2c_{w-1}, x_w) holds:", perpok)
# Yaglom exact
yok12 = all(sum(cnt12[w:]) == 2**w * 3**(12-w) for w in range(0, 13))
yok13 = all(sum(cnt[w:]) == 2**w * 3**(13-w) for w in range(0, 14))
print("Yaglom #{n<=3^L: depth>=w} = 2^w 3^(L-w), L=12:", yok12, "L=13:", yok13)
hd = {}
for w in hist300: hd[w] = hd.get(w, 0) + 1
print("depth hist n<=300:", dict(sorted(hd.items())), "\n   (S13: {0:100,1:67,2:45,3:30,4:20,5:12,6:11,7:5,8:3,13:1,14:1,15:1,16:2,17:2})")

# ---------------- S13 cousin lemma: FULL + independent 10% sample ----------------
print("\n[3b] S13 cousin lemma")
P9 = 3**9; M31 = 3**31; u31 = ustar % M31
dep = [0]*P9
for n0 in range(1, P9):
    x = (n0 * u31) % M31; w = 0
    while x % 3 != 2: x //= 3; w += 1
    dep[n0] = w
dep[0] = 99
blocks = [(r, k) for k in range(8) for r in range(3**8) if dep[r] >= k]
tot = okb = surv = 0
for r, k in blocks:
    pw = 3**k
    c = sum(1 for t in range(3) if dep[r + t*pw] >= k + 1)
    surv += c; tot += 1
    if c == 2: okb += 1
print(f"blocks total = {tot} (claim 18915 = sum_0^7 2^k 3^(8-k) = {sum(2**k*3**(8-k) for k in range(8))})")
print(f"exactly-2-of-3: {okb}/{tot}; child survivors {surv} (= 2 x {tot//2}?)", surv == 2*tot)
def d31(n0):
    x = (n0 * u31) % M31; w = 0
    while x % 3 != 2: x //= 3; w += 1
    return w
samp = random.sample(blocks, len(blocks)//10); sok = 0
for r, k in samp:
    pw = 3**k
    if sum(1 for t in range(3) if d31(r + t*pw) >= k + 1) == 2: sok += 1
print(f"independent 10% sample ({len(samp)} blocks): exactly-2 = {sok}/{len(samp)}")
# node-Markov
nmok = True
for r in [0, 7, 97, 189, 2037, 5215]:
    k = 0 if r == 0 else depth(r)
    for s in range(1, 5):
        c = sum(1 for t in range(3**s) if depth(r + t*3**k) >= k + s)
        if c != 2**s: nmok = False; print("  node-Markov FAIL", r, k, s, c)
print("node-Markov 2^s-branching (6 roots, s<=4):", nmok)
# margin identity brute
E10 = [e for e in range(3**10) if all(d < 2 for d in digs(e, 10))]
M30 = 3**30
def v3(x):
    if x % M30 == 0: return 30
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
aiok = True
for n0 in range(1, 13):
    nu30 = (n0 * ustar) % M30; dsn = digs(nu30, 30); dn = depth(n0)
    for k in range(11):
        A = max(v3((nu30 - e) % M30) for e in E10 if e < 3**k)
        if k >= dn: cf = dn
        else:
            j2 = k
            while j2 < 30 and dsn[j2] == 0: j2 += 1
            cf = min(j2, dn)
        if A != cf: aiok = False; print("  margin FAIL", n0, k, A, cf)
print("margin identity A(n,k) closed form (n<=12, k<=10, brute all e):", aiok)

# ---------------- [2] S02 criticality + carry ----------------
print("\n[2] S02/K18")
lc = math.log(3)/math.log(1.5)
print("theta_c = ln3/ln(3/2) =", round(lc, 5), "| (2/3)^{log_{3/2} j} = 1/j exact:",
      all(abs((2/3)**(math.log(j)/math.log(1.5)) - 1/j) < 1e-12 for j in [2,3,7,100,12345,999983]))
try:
    import mpmath
    zf = lambda s: float(mpmath.zeta(s))
except Exception:
    def zf(s):
        N = 2000000
        t = sum(j**(-s) for j in range(1, N))
        return t + N**(1-s)/(s-1) + 0.5*N**(-s)
for dlt, claim in [(0.05, "25"), (0.2, "17.9")]:
    print(f"  zeta(1+0.36907*{dlt}) = {zf(1+0.36907*dlt):.1f}   (S02 quotes {claim})")
for mode in ['real', 'ceil', 'floor', 'round']:
    for N in [10**5, 10**6]:
        s = 0.0
        for j in range(1, N+1):
            L = lc*math.log(j)/math.log(3)
            if mode == 'ceil': s += (2/3)**math.ceil(L)
            elif mode == 'floor': s += (2/3)**math.floor(L)
            elif mode == 'round': s += (2/3)**round(L)
            else: s += 1.0/j
        if N == 10**6 or mode == 'real':
            print(f"  K18-style sum @N={N} ({mode}) = {s:.2f}", end='')
    print("   (K18 quotes 11.09 @1e5, 13.39 @1e6)")
q = 0.632
print("  theta_c(0.632) =", round(1/(-math.log(q,3)), 3), "| margin =", round(lc - 1/(-math.log(q,3)), 2),
      "| exponent j^-x, x =", round(-lc*math.log(q,3), 3), "| delta_eq =", round((-lc*math.log(q,3)-1)/0.36907, 3))
okc = True
for j in range(1, 25):
    for a in range(3):
        for c1 in range(3*j):
            for c2 in range(3*j):
                if abs((j*a+c1)//3 - (j*a+c2)//3) > math.ceil(abs(c1-c2)/3): okc = False
print("carry contraction |c'-c~'| <= ceil(|c-c~|/3), exhaustive j<25:", okc)
def lam2(j, iters=800):
    # carry chain c -> floor((j*a+c)/3), a fair in {0,1,2}; reachable from 0
    st = {0}; trans = {}
    frontier = [0]
    while frontier:
        c = frontier.pop()
        if c in trans: continue
        nxt = {}
        for a in range(3):
            t = (j*a+c)//3
            nxt[t] = nxt.get(t, 0) + 1
        trans[c] = nxt
        for t in nxt:
            if t not in trans: frontier.append(t)
    states = sorted(trans)
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    pi = [0.0]*n; pi[0] = 1.0
    for _ in range(400):
        nx = [0.0]*n
        for i, s in enumerate(states):
            for t, c3 in trans[s].items(): nx[idx[t]] += pi[i]*c3/3
        pi = nx
    u = [random.random() for _ in range(n)]
    ip = sum(pi[i]*u[i] for i in range(n))
    u = [x - ip for x in u]
    for _ in range(60):
        un = [0.0]*n
        for i, s in enumerate(states):
            acc = 0.0
            for t, c3 in trans[s].items(): acc += c3/3*u[idx[t]]
            un[idx[s]] = acc
        u = un
    prev = None
    for _ in range(iters):
        un = [0.0]*n
        for i, s in enumerate(states):
            acc = 0.0
            for t, c3 in trans[s].items(): acc += c3/3*u[idx[t]]
            un[idx[s]] = acc
        nrm = math.sqrt(sum(x*x for x in un)); nrm0 = math.sqrt(sum(x*x for x in u))
        if nrm0 < 1e-300: return 0.0
        prev = nrm/nrm0
        u = un
    return prev
for j in [2, 4, 5, 7, 8, 10, 13, 16, 21, 63, 100, 679, 2037]:
    print(f"  |lambda_2| (carry chain, j={j}) = {lam2(j):.4f}")
for j in [3, 9, 27]:
    print(f"  |lambda_2| (3|j, j={j}) = {lam2(j):.4f}")

# ---------------- [4] S12 spectral ----------------
print("\n[4] S12")
for L in range(1, 9):
    m3 = 3**L; v = inv(ustar % m3, m3)
    tot = sum(2 + 2*math.cos(2*math.pi*((m*v) % m3)/m3) for m in range(m3))
    print(f"  L={L}: sum|R_L|^2 = {tot/4:.6f} | 3^L/2 = {3**L/2} | (3/2)^L = {1.5**L:.4f}",
          f"| ratio to 3^L/2 = {(tot/4)/(3**L/2):.9f}")
levels = [[0]]; M = [0]
for w in range(20):
    pw = 3**w; m3w = 3**(w+1); Mn = []
    for c in M:
        dg = ((c*ustar) % m3w // pw) % 3; po = (2 - dg) % 3
        for t in range(3):
            if t != po: Mn.append(c + t*pw)
    M = Mn; levels.append(M)
print("  2-lift census w=1..20 = 2^w:", [len(levels[w]) for w in range(1, 21)] == [2**w for w in range(1, 21)])
for W in [4, 7, 10]:
    vW = inv(ustar % 3**W, 3**W)
    EW = [e for e in range(3**W) if all(d < 2 for d in digs(e, W))]
    print(f"  M_{W} == v*E_{W} mod 3^{W}:", sorted(levels[W]) == sorted((vW*e) % 3**W for e in EW))
DW = {}
for W in range(8, 21):
    xs = sorted(levels[W]); n = len(xs); N3 = 3**W; Dst = 0.0
    for i in range(n):
        xi = xs[i]/N3
        if xi - i/n > Dst: Dst = xi - i/n
        if (i+1)/n - xi > Dst: Dst = (i+1)/n - xi
    DW[W] = 2**W*Dst
print("  D_W w=8..20:", [round(DW[W], 1) for W in range(8, 21)])
print("  S12 table  : [5.4, 4.1, 7.2, 9.1, 12.1, 16.2, 29.3, 41.0, 46.8, 47.3, 64.2, 87.7, 122.3]")
print("  D_W/2^(W/2):", [round(DW[W]/2**(W/2), 3) for W in range(8, 21)], "(claim <= 0.34)")
v27 = inv(ustar % 27, 27); cc = True
for m in range(27):
    h = 27*m
    mu = abs(sum(cmath.exp(-2j*math.pi*h*c/3**6) for c in levels[6]))/64
    R = abs(0.5*(1 + cmath.exp(2j*math.pi*((m*v27) % 27)/27)))
    if abs(mu - R) > 1e-9: cc = False
print("  cascade |mu_6(27m)| = |R_3(m)| for all m mod 27:", cc)

# ---------------- [5b] S19 perpetuity ----------------
print("\n[5b] S19")
import sympy as sp
m = sp.symbols('m', positive=True)
print("  invariant: 1/m = 1/(2m)+1/6 => m =", sp.solve(sp.Eq(1/m, 1/(2*m) + sp.Rational(1, 6)), m))
c = 1.0; vals = []
for i in range(300000):
    c = min(2*c, random.expovariate(1/6.0))
    if i >= 20000: vals.append(c)
print("  MC perpetuity mean (min(2c,x), x~Exp(6)):", round(statistics.mean(vals), 3), "(claim 2.995, ~3)")
print("  raw<->normalized: 3*chD/(3/2)^w = 2*chD/(3/2)^(w-1) i.e. factor 3 raw = factor 2 normalized")
print("TOTAL TIME:", round(time.time()-T0, 1), "s")
