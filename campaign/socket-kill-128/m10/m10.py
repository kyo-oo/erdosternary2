# M10 (D5b): geometric measure theory of the u*-socket — gaps, porosity, dimension,
# census, champion drift, BRW nulls.  Run: /home/z/.venv/bin/python3 m10.py A|B|C
import sys, time, math, random, json
from collections import Counter, defaultdict

PREC = 75
M = 3 ** PREC

def inv(a, m): return pow(a, -1, m)

def build_ustar(prec):
    """u* = log(4)/3 = log(1+3)/3 mod 3^prec, exact DOSSIER ladder."""
    mod = 3 ** prec
    def term3(k, sign):
        v = 0; k2 = k
        while k2 % 3 == 0: k2 //= 3; v += 1
        return sign * pow(3, k - v, mod) * inv(k2, mod) % mod
    L4 = 0; k = 1
    while k < prec + 5:
        L4 = (L4 + term3(k, 1 if k % 2 else -1)) % mod
        k += 1
    assert L4 % 3 == 0
    return L4 // 3

USTAR = build_ustar(PREC)
ALPHA  = inv(USTAR, M)          # u*^{-1} mod 3^60 (unit)

def digits3(x, n):
    d = []
    for _ in range(n):
        d.append(x % 3); x //= 3
    return d

def is_clean(x, n):
    for _ in range(n):
        if x % 3 == 2: return False
        x //= 3
    return True

def D(j, cap=PREC - 3):
    """clean depth: max w such that digits of j*u* mod 3^w all in {0,1}."""
    x = (j * USTAR) % M
    w = 0
    while w < cap and x % 3 != 2:
        x //= 3; w += 1
    return w

def ols(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs); sxy = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    b = sxy/sxx; a = my - b*mx
    ssr = sum((y - a - b*x)**2 for x, y in zip(xs, ys))
    sst = sum((y-my)**2 for y in ys)
    se = math.sqrt(ssr/(n-2)/sxx) if n > 2 and sxx > 0 else float('nan')
    return b, a, (1 - ssr/sst) if sst > 0 else 1.0, se

def L32(x):  # 3-adic valuation
    v = 0
    while x % 3 == 0 and x > 0: x //= 3; v += 1
    return v

# ---------------- constructions of M_d ----------------
def M_alpha(d, a=ALPHA):
    Mod = 3**d
    E = [0]; p = 1
    for i in range(d):
        E += [e + p for e in E]; p *= 3
    return sorted(set((a % Mod) * e % Mod for e in E))

def M_ifs(d, a=ALPHA):
    cur = [0]
    for lvl in range(1, d + 1):
        Modl = 3**lvl; al = a % Modl
        nxt = set()
        for j in cur:
            nxt.add((3*j) % Modl); nxt.add((3*j + al) % Modl)
        cur = nxt
    return sorted(cur)

def M_sieve(d):
    Mod = 3**d; U = USTAR % Mod
    return sorted(j for j in range(Mod) if is_clean((j*U) % Mod, d))

def circ_gaps(pts, Mod):
    g = [b - a for a, b in zip(pts, pts[1:])]
    g.append(pts[0] + Mod - pts[-1])
    return g

# ================= STAGE A: geometry =================
def stage_A():
    print("=== A: foundation ===")
    ds = ''.join(map(str, digits3(USTAR, 60)))
    ref = "121022010212101121000120012010002120112102000111102110102201"
    print("PASS u* digits[0..59] match DOSSIER" if ds == ref else "FAIL digits")
    assert ds == ref
    assert USTAR % 9 == 7 and USTAR % 2187 == 664
    print("PASS u* = 7 mod 9, 664 mod 2187")
    assert (ALPHA * USTAR) % 3**55 == 1
    print("PASS alpha = u*^-1 mod 3^55")
    print("alpha digits[0..20]:", ''.join(map(str, digits3(ALPHA, 21))))

    print("\n=== A1: three constructions of M_d agree, census 2^d ===")
    for d in range(1, 12):
        a1, a2, a3 = M_alpha(d), M_ifs(d), M_sieve(d)
        assert a1 == a2 == a3 and len(a1) == 2**d, d
    for d in (12, 13, 14):
        a1, a2 = M_alpha(d), M_ifs(d)
        assert a1 == a2 and len(a1) == 2**d, d
    print("PASS M_d = alpha*E_d = IFS-children = direct sieve, |M_d| = 2^d, d = 1..14")
    print("PASS M_12 head:", M_alpha(12)[:8], "(DOSSIER: [0,7,21,63,97,189,265,291])")

    print("\n=== A2: perfect binary tree (children 3j, 3j+alpha_d) ===")
    for d in (8, 10, 12):
        Mod = 3**d; al = ALPHA % Mod
        parents = M_alpha(d - 1); kids = set()
        for j in parents:
            kids.add((3*j) % Mod); kids.add((3*j + al) % Mod)
        Md = set(M_alpha(d))
        assert kids == Md and len(kids) == 2 * len(parents)
    print("PASS every parent spawns exactly 2 distinct children; M_d = 3M_{d-1} u (3M_{d-1}+alpha_d), d=8,10,12")

    print("\n=== A3: circular gap structure of M_d, d = 1..14 ===")
    print("d | 2^d pts | min/max gap | mean=(3/2)^d | top gap values | v3 histogram")
    for d in range(1, 15):
        pts = M_alpha(d); Mod = 3**d
        g = circ_gaps(pts, Mod)
        assert sum(g) == Mod and len(g) == 2**d
        cg = Counter(g); v3 = Counter(L32(x) for x in g)
        print("%2d | %5d | %7d/%9d | %9.1f | %s | %s" %
              (d, len(g), min(g), max(g), Mod/2**d,
               sorted(cg.items(), key=lambda t: -t[1])[:5],
               dict(sorted(v3.items()))))
    print("\n-- E_d (alpha = 1) for contrast, d = 10:")
    pts = M_alpha(10, a=1); g = circ_gaps(pts, 3**10)
    print("   E_10 gap values:", sorted(Counter(g).items()))
    print("   all v3(E-gaps) ==", sorted(set(L32(x) for x in g)),
          " i.e. every E-gap is a 3-adic unit; values are (3^k+1)/2 family")

    print("\n=== A4: sibling adjacency + dead-offset (porosity) structure ===")
    for d in (10, 12, 14):
        Mod = 3**d; al = ALPHA % Mod
        pts = M_alpha(d); pos = {v: i for i, v in enumerate(pts)}; n = len(pts)
        sibdist = min(al, Mod - al); adj = 0
        for j in M_alpha(d - 1):
            c1, c2 = (3*j) % Mod, (3*j + al) % Mod
            i1, i2 = pos[c1], pos[c2]
            if (i2 - i1) % n == 1 or (i1 - i2) % n == 1: adj += 1
        print("d=%2d: sibling circ-dist = min(alpha_d,3^d-alpha_d) = %d (3^d=%d); adjacent sibling pairs: %d/%d"
              % (d, sibdist, Mod, adj, n // 2))
    for name, a in (("E", 1), ("M", ALPHA)):
        for d in (8, 12):
            pts = M_alpha(d, a=a)
            dead = Counter(); tot = 0; ok = True
            for k in range(d):
                occ = defaultdict(set)
                for x in pts: occ[x % 3**k].add((x // 3**k) % 3)
                for base, offs in occ.items():
                    dl = [s for s in (0, 1, 2) if s not in offs]
                    if not dl: ok = False
                    for s in dl: dead[s] += 1
                    tot += 1
            print("%s (d=%2d): every occupied 3^k-ball has an empty sub-ball: %s; dead-offset histogram %s / %d"
                  % (name, d, ok, dict(dead), tot))

    print("\n=== A5: box-counting / covering ===")
    print("d : cover#(3^-d) : log(cover)/log(3^d)   (log2/log3 = %.6f)" % (math.log(2)/math.log(3)))
    for d in (8, 10, 12, 14):
        c = len(M_alpha(d))
        print("%2d : %5d : %.6f" % (d, c, math.log(c)/math.log(3**d)))

    print("\n=== A6: discrepancy of M_L in [0,3^L) vs uniform density (2/3)^L ===")
    print("L : max_N |A(N) - N(2/3)^L| : Kolmogorov-normalized (÷2^{L/2}) : N*")
    for L in range(4, 15):
        pts = M_alpha(L); Mod = 3**L; p = 2**L / Mod
        Dmax, argN = 0, 0
        prev = 0
        for i, x in enumerate(pts):
            for N in {prev, x - 1}:
                if 0 <= N <= Mod - 1:
                    dv = abs(i - N * p)
                    if dv > Dmax: Dmax, argN = dv, N
            prev = x
        for N in {prev, Mod - 1}:
            dv = abs(len(pts) - N * p)
            if dv > Dmax: Dmax, argN = dv, N
        print("%2d : %9.2f : %7.3f : %d" % (L, Dmax, Dmax / 2**(L/2), argN))
    # order statistics linearity at L=14
    pts = M_alpha(14)
    ks = list(range(1, 2**14 + 1))
    b, a0, r2, se = ols(ks, pts)
    print("\nL=14 order stats: k-th point ~ %.1f*k + %.0f, R^2 = %.5f (slope vs (3/2)^14 = %.1f)"
          % (b, a0, r2, 3**14 / 2**14))

# ================= STAGE B: champions =================
def stage_B():
    print("=== B: champion scan (independent recompute) ===")
    LCAP = 50; MOD = 3**LCAP; U = USTAR % MOD
    N1 = 10**6
    import array
    dep = array.array('B', bytes(N1 + 1))
    t0 = time.time()
    for j in range(1, N1 + 1):
        x = j * U % MOD
        w = 0
        while x % 3 != 2:
            x //= 3; w += 1
            if w == LCAP: break
        dep[j] = w
    print("sieve 1e6 in %.1fs" % (time.time() - t0))
    first_at = {}
    for j in range(1, N1 + 1):
        w = dep[j]
        if w not in first_at: first_at[w] = j
    dmax1 = max(dep)
    print("Dmax(1e6) = %d   [counting prediction log_{3/2}(1e6) = %.1f]"
          % (dmax1, math.log(10**6) / math.log(1.5)))

    print("\n-- survivor decay: #{j<=1e6 : D(j)>=w} vs 1e6*(2/3)^w --")
    for w in range(1, 26):
        c = sum(1 for j in range(1, N1 + 1) if dep[j] >= w)
        print("w=%2d : %8d : predicted %8.1f : ratio %.3f"
              % (w, c, 10**6 * (2/3)**w, c / (10**6 * (2/3)**w)))

    print("\n-- extinction: Dmax over prefixes --")
    for N in (10**3, 10**4, 10**5, 10**6):
        print("N=%7d : Dmax = %2d : log_{3/2}N = %5.1f"
              % (N, max(dep[1:N+1]), math.log(N) / math.log(1.5)))
    print("banked: Dmax(1e11) = 61 (extinction level 62) : log_{3/2}(1e11) = %.1f"
          % (math.log(10**11) / math.log(1.5)))

    print("\n-- big scan for exactly-level champions chD[w] = min{j : D(j)=w} --")
    NB = 30_000_000
    t0 = time.time(); done = 0
    for base in range(1, NB + 1, 2_000_000):
        top = min(base + 2_000_000 - 1, NB)
        for j in range(base, top + 1):
            x = j * U % MOD
            w = 0
            while x % 3 != 2:
                x //= 3; w += 1
                if w == LCAP: break
            if w not in first_at: first_at[w] = j
        done = top
        if time.time() - t0 > 240:
            print("(time guard at j=%d, %.0fs)" % (done, time.time() - t0)); break
    print("scanned j <= %d in %.0fs" % (done, time.time() - t0))
    ws = sorted(first_at)
    print("chD table (w : min{j: D(j)=w} : c_w = j/(3/2)^w : tower?):")
    prim = []
    for w in ws:
        if w < 15: continue
        j = first_at[w]; c = j / 1.5**w
        tag = "3^%d-tower" % L32(j) if j % 3 == 0 else "primitive"
        if j % 3: prim.append((w, j, c))
        print("  w=%2d : %10d : c=%8.4f : %s" % (w, j, c, tag))
    print("primitive champions (w, j, j/(3/2)^w):", prim)
    chD = dict(first_at)
    mL = {}
    run = None
    for w in range(max(ws), -1, -1):
        f = chD.get(w)
        if f is not None and (run is None or f < run): run = f
        mL[w] = run
    print("\nrecord m_L = min{j : clean at L} (min positive point of M_L), L=1..45:")
    print([mL[w] for w in range(1, 46)])
    print("c_L = m_L/(3/2)^L, L=20..45:")
    print(["%.3f" % (mL[w] / 1.5**w) for w in range(20, 46)])
    b, a0, r2, se = ols(list(range(20, 46)), [math.log(mL[w]) for w in range(20, 46)])
    print("record fit: slope = %.4f ± %.4f  (ln(3/2) = %.4f), R^2 = %.4f" % (b, se, math.log(1.5), r2))
    if len(prim) >= 4:
        xs = [w for w, _, _ in prim]; ys = [math.log(c) for _, _, c in prim]
        b2, a2, r22, se2 = ols(xs, ys)
        print("primitive log-c drift: slope = %.5f ± %.5f (0 <=> exponent ln(3/2) exact)" % (b2, se2))
    dossier = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363,
               26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}
    okd = all(chD.get(w) == j for w, j in dossier.items())
    print("PASS DOSSIER champion table 20..30 reproduced" if okd else "FAIL DOSSIER mismatch")
    for j, w in [(3495775, 45), (94385925, 48), (1515312610, 57), (68728276381, 61)]:
        print("  banked champion j=%d claimed D=%d : measured D=%d" % (j, w, D(j, 70)))
    json.dump({"chD": {str(k): v for k, v in chD.items()},
               "mL": {str(k): v for k, v in mL.items()}},
              open("m10_champions.json", "w"))

# ================= STAGE C: random-unit null =================
def null_run(J, LCAP, wmin, wmax, trials, seed):
    """simulate chD champions for random units beta=1 mod 3; return (fa list, pooled primitive c, slopes)."""
    random.seed(seed)
    MOD = 3**LCAP
    c_prim = []; slopes = []; fas = []
    for tr in range(trials):
        b = 1 + sum(random.randrange(3) * 3**i for i in range(1, LCAP))
        fa = {}
        for j in range(1, J + 1):
            x = j * b % MOD
            w = 0
            while x % 3 != 2:
                x //= 3; w += 1
                if w == LCAP: break
            if w not in fa: fa[w] = j
        fas.append(fa)
        ws = [w for w in range(wmin, wmax + 1) if w in fa]
        for w in ws:
            j = fa[w]
            if j % 3: c_prim.append((w, j / 1.5**w))
        if len(ws) >= 8:
            sb, _, _, _ = ols(ws, [math.log(fa[w]) for w in ws])
            slopes.append(sb)
    return c_prim, slopes, fas

def stage_C():
    print("=== C: random-unit BRW null (beta = 1 mod 3, iid digits) ===")
    t0 = time.time()
    c_prim, slopes, _ = null_run(45000, 34, 15, 24, 240, 20240918)
    print("null window 1: 240 trials, J=45000, w in [15,24]  (%.0fs)" % (time.time() - t0))
    c_prim2, slopes2, _ = null_run(500000, 36, 25, 31, 24, 777)
    print("null window 2: 24 trials, J=500000, w in [25,31]  (%.0fs)" % (time.time() - t0))
    mn = sum(slopes)/len(slopes)
    sd = math.sqrt(sum((s - mn)**2 for s in slopes)/(len(slopes)-1))
    print("null chD slope (window 15..24): mean = %.4f, sd = %.4f  (ln(3/2) = %.4f)"
          % (mn, sd, math.log(1.5)))
    # u* slope over the same window
    LCAP = 34; MODu = 3**LCAP; U = USTAR % MODu; J = 45000
    fa = {}
    for j in range(1, J + 1):
        x = j * U % MODu
        w = 0
        while x % 3 != 2:
            x //= 3; w += 1
            if w == LCAP: break
        if w not in fa: fa[w] = j
    ws = [w for w in range(15, 25) if w in fa]
    sb, _, _, _ = ols(ws, [math.log(fa[w]) for w in ws])
    pct = 100 * sum(1 for s in slopes if s < sb) // len(slopes)
    print("u* chD slope over w=15..24: %.4f  -> null percentile %d%%" % (sb, pct))
    print("u* chD c_w vs null percentiles (window 1):")
    c_null = defaultdict(list)
    for w, c in c_prim:
        if 15 <= w <= 24: c_null[w].append(c)
    for w in range(15, 25):
        if w in fa:
            v = sorted(c_null[w]); c = fa[w] / 1.5**w
            pc = 100 * sum(1 for t in v if t < c) // max(1, len(v))
            print("  w=%2d : u* c=%.4f : null 10%%=%.3f 50%%=%.3f 90%%=%.3f : pct~%d%%"
                  % (w, c, v[len(v)//10], v[len(v)//2], v[9*len(v)//10], pc))
    # pooled primitive-c typicality for u*'s 9 primitives (w=19..45)
    pooled = sorted(c for _, c in c_prim) + sorted(c for _, c in c_prim2)
    uprim = [(19, 0.3063), (22, 0.5495), (25, 0.4104), (27, 0.0918), (33, 4.2173),
             (34, 6.8936), (36, 9.1056), (37, 2.1931), (45, 0.0416)]
    print("pooled null primitive c: n=%d, 10%%=%.3f 25%%=%.3f 50%%=%.3f 75%%=%.3f 90%%=%.3f"
          % (len(pooled), pooled[len(pooled)//10], pooled[len(pooled)//4],
             pooled[len(pooled)//2], pooled[3*len(pooled)//4], pooled[9*len(pooled)//10]))
    for w, c in uprim:
        pc = 100 * sum(1 for t in pooled if t < c) // len(pooled)
        print("  u* primitive w=%2d c=%.4f -> pooled null pct %d%%" % (w, c, pc))
    # gap-v3 histogram null at d=12 vs u*
    def gap_v3_hist(a, d=12):
        pts = M_alpha(d, a=a); g = circ_gaps(pts, 3**d)
        h = Counter(L32(x) for x in g); n = len(g)
        return {k: h.get(k, 0)/n for k in range(6)}
    hu = gap_v3_hist(ALPHA)
    hnull = defaultdict(list)
    for tr in range(40):
        b = 1 + sum(random.randrange(3) * 3**i for i in range(1, 15))
        for k, v in gap_v3_hist(b).items(): hnull[k].append(v)
    print("gap v3 histogram d=12: u* vs random-unit null (mean):")
    for k in range(6):
        m = sum(hnull[k])/len(hnull[k])
        sd = math.sqrt(sum((t - m)**2 for t in hnull[k])/len(hnull[k]))
        print("  v3=%d : u*=%.4f : null=%.4f±%.4f" % (k, hu.get(k, 0), m, sd))

if __name__ == "__main__":
    st = sys.argv[1] if len(sys.argv) > 1 else "A"
    if st == "A": stage_A()
    elif st == "B": stage_B()
    elif st == "C": stage_C()
    else: stage_A(); stage_B(); stage_C()
