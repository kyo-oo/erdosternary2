"""I05 part A (sections A1-A4): H01's chain-object avatar / true valuation, universal chain tax. -> a_h01_A1A4.out
(A5, A6 are in a_h01_A5A6.py / a5b.py)"""
import sys, time, math, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L

out = open(L.pad("a_h01_A1A4.out"), "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    out.write(s + "\n"); out.flush()
    print(s, flush=True)


def cols_of(n):
    return [(i, j) for i in range(n + 1) for j in range(n + 1 - i)]


def R_of(n):
    """K04's factorial rebate R(n) = sum over columns of (log3(i! j!) - v3(i! j!))."""
    R = 0.0
    for (i, j) in cols_of(n):
        R += math.log(math.factorial(i), 3) + math.log(math.factorial(j), 3) - L.v3(math.factorial(i)) - L.v3(math.factorial(j))
    return R


def k04_avatar(n, W):
    """K04 B2: nodes 4^t (t=1..N), log-entries u**t, Laurent columns i+j<=n, entries mod 3^W."""
    N = (n + 1) * (n + 2) // 2
    M = 3 ** W
    U = L.U(W)
    e = [pow(4, t, M) for t in range(1, N + 1)]
    l = [U * t % M for t in range(1, N + 1)]
    mat = [[pow(e[v], i, M) * pow(l[v], j, M) % M for (i, j) in cols_of(n)] for v in range(N)]
    return L.bareiss(mat), N


P("== A1. K04 B2 avatar (entries mod 3^8), independent recomputation ==")
P("n  N   v3    log3|det|   sep     sepN    (H01: n=3/5/8 v3=35/113/293 sep=-32.6/-44.7/-66.6; n=6/7/8 sepN=-5.6/+18.5/+57.8)")
for n in (3, 5, 6, 7, 8):
    D, N = k04_avatar(n, 8)
    v = L.v3(D); lg = L.log3(D)
    P(f"n={n} N={N:2d} v3={v:4d} log3={lg:8.2f} sep={v - lg:8.2f} sepN={v - lg + R_of(n):+8.2f}")

# ------------------------------------------------------------------ 2. n = 7 at growing W (H01: +18.5, -27.8, -91.1, -163.5)
P("== A2. same object, n=7 (N=36), growing modulus 3^W ==")
for W in (8, 12, 16, 20):
    D, N = k04_avatar(7, W)
    v = L.v3(D); lg = L.log3(D)
    P(f"W={W:2d}: v3={v:4d} log3={lg:8.2f} sep={v - lg:8.2f} sepN={v - lg + R_of(7):+8.2f}   (N*W={N * W}, Hadamard N*W+(N/2)log3N={N * W + N / 2 * math.log(N, 3):.1f})")
P("== A2b. does sepN>0 persist at larger W for larger n?  (K04's crossover n*(W) ~ 2 sqrt(W)+3) ==")
for W, ns in ((12, (9, 10)), (16, (10, 12)), (20, (12, 14))):
    for n in ns:
        t0 = time.time()
        D, N = k04_avatar(n, W)
        v = L.v3(D); lg = L.log3(D)
        P(f"W={W:2d} n={n:2d} N={N:3d}: v3={v:4d} log3={lg:8.2f} sep={v - lg:9.2f} sepN={v - lg + R_of(n):+9.2f}   n*(W)~{2 * math.sqrt(W) + 3:.1f}  [{time.time() - t0:.0f}s]")

# ------------------------------------------------------------------ 3. true 3-adic valuations (H01 p7c: 40/102/213 at n=3/4/5)
P("== A3. true 3-adic valuation of det[4^(it)(u*t)^j], i+j<=n (avatar at modulus 3^K with K > v3) ==")
for n, Ks in ((3, (60, 300)), (4, (120, 300)), (5, (250, 400)), (6, (300, )), (7, (400, ))):
    N = (n + 1) * (n + 2) // 2
    vd = sum(1 + L.v3(b - a) for a in range(1, N + 1) for b in range(a + 1, N + 1))
    row = []
    for K in Ks:
        t0 = time.time()
        D, _ = k04_avatar(n, K)
        v = L.v3(D)
        row.append(f"K={K}: v3={v} (det=0? {D == 0}) [{time.time() - t0:.0f}s]")
        if v >= K:
            row[-1] += " <-- NOT certified (v3 >= K)"
    P(f"n={n} N={N:2d} | v3(VdM(4^t))={vd:4d} | " + " | ".join(row))

# ------------------------------------------------------------------ 4. K01 chain: ln vs log_3
P("== A4. K01 chain of truncations of rider -1/2: x_d=(3^d-1)/2, d=1..N; V = prod(x_b-x_a) ==")
for N in (4, 6, 8, 10):
    xs = [(3 ** d - 1) // 2 for d in range(1, N + 1)]
    V = 1
    for a in range(N):
        for b in range(a + 1, N):
            V *= xs[b] - xs[a]
    v = L.v3(V); l3 = L.log3(V); ln = l3 * math.log(3)
    C = math.comb(N + 1, 3)
    P(f"N={N:2d}: v3={v:4d} (C(N+1,3)={C}) ln|V|={ln:8.1f} log3|V|={l3:8.2f} | ln-based net={v - ln:8.2f} ({(v - ln) / C:+.3f} C) | true log3 net={v - l3:8.2f} ({(v - l3) / C:+.3f} C)")
P("   (K01 table: 'log3|D|' 170-186 and surplus -73..-91.5 at N=8 are ln-based; H01: true log3 155-169, net -(0.67..0.90)C)")

out.close()
