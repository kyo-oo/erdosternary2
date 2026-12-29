"""I05 part A (sections A5, A6): H01's chain-object avatar / true valuation, universal chain tax. -> a_h01_A5A6.out
(A1-A4 are in a_h01_A1A4.out, produced by the same functions in the first run.)"""
import sys, time, math, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L

out = open(L.pad("a_h01_A5A6.out"), "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    out.write(s + "\n"); out.flush()
    print(s, flush=True)


def cols_of(n):
    return [(i, j) for i in range(n + 1) for j in range(n + 1 - i)]

# ------------------------------------------------------------------ 5. H01's p8 chain-object avatar and its TRUE 3-adic valuation
def iwasawa_log(u, K):
    """Iwasawa log on 1+3Z_3, mod 3^K (u given mod >= 3^K)."""
    M = 3 ** K
    x = (u - 1) % M
    if x == 0:
        return 0
    vx = L.v3(x)
    xu = x // 3 ** vx
    s = 0
    t = 1
    while t * vx - L.v3(t) < K:
        tp = t // 3 ** L.v3(t)
        term = pow(3, t * vx - L.v3(t), M) * pow(xu, t, M) % M * pow(tp, -1, M) % M
        s = (s + (term if t % 2 else -term)) % M
        t += 1
    return s


def chain_object_det(n, K):
    """H01 p8 object: points x_d = c mod 3^d (c = -1/2), d=1..N, entries x^i (log x / 3)^j mod 3^K."""
    N = (n + 1) * (n + 2) // 2
    M = 3 ** K
    pts = [(3 ** d - 1) // 2 for d in range(1, N + 1)]
    logs = [(iwasawa_log(x, K + 1) // 3) % M for x in pts]
    mat = [[pow(pts[v], i, M) * pow(logs[v], j, M) % M for (i, j) in cols_of(n)] for v in range(N)]
    return L.bareiss(mat), N


P("== A5. H01 p8 chain object (rider -1/2, entries x^i (log x/3)^j mod 3^K): avatar and true valuation ==")
for n, Ks in ((2, (10, 20, 40, 80)), (3, (40, 150, 250)), (4, (40, 200, 300))):
    N = (n + 1) * (n + 2) // 2
    bound = sum(min(a, b) - 1 for a in range(1, N + 1) for b in range(a + 1, N + 1))
    row = []
    for K in Ks:
        t0 = time.time()
        D, _ = chain_object_det(n, K)
        v = L.v3(D) if D != 0 else None
        row.append(f"K={K}: v3={v} l3={L.log3(D) if D else float('nan'):.1f} [{time.time() - t0:.0f}s]" + (" (det=0)" if D == 0 else ("  <-- avatar value only (>=K)" if v >= K else "  TRUE")))
    P(f"n={n} N={N:2d} | integer row-congruence lower bound sum(min-1)={bound} | " + " | ".join(row))

# ------------------------------------------------------------------ 6. universal chain tax (exact identity + lower bound C(N-1,3))
P("== A6. chain Vandermonde of N distinct truncations of arbitrary xi: surplus = -sum log3(3-free part of window) <= -C(N-1,3) ==")
random.seed(114)
checked = viol = 0
worst = None
cases = []
# quiet xi's: random digits in {0,1}; tree paths; rider -1/2; rider -7/2; and non-quiet random digits {0,1,2}
digits_sets = [[random.choice([0, 1]) for _ in range(40)] for _ in range(30)] + [[1] * 40, [1, 0] + [1] * 38] + [[random.randrange(3) for _ in range(40)] for _ in range(30)]
for dg in digits_sets:
    xi = sum(dg[q] * 3 ** q for q in range(40))
    levels = []
    prev = None
    for Lv in range(1, 25):
        y = xi % 3 ** Lv
        if y != prev:
            levels.append(Lv)
            prev = y
    levels = levels[:12]
    Nn = len(levels)
    if Nn < 4:
        continue
    V = 1; vsum = 0; cost = 0.0
    for i in range(Nn):
        for j in range(i + 1, Nn):
            a, b = levels[i], levels[j]
            w = (xi // 3 ** a) % 3 ** (b - a)      # ternary shift
            diff = 3 ** a * w
            V *= diff; vsum += a + L.v3(w); cost += math.log(w // 3 ** L.v3(w), 3)
    assert L.v3(V) == vsum
    sur = vsum - L.log3(V)
    assert abs(sur + cost) < 1e-6 * max(1, abs(cost))
    lb = math.comb(Nn, 3)          # span(window_ij) >= j-i-1 ; sum_{i<j}(j-i-1) = C(N,3)
    checked += 1
    if sur > -lb + 1e-9:
        viol += 1
    cases.append((Nn, -sur, lb))
    if worst is None or (-sur) / lb < worst:
        worst = (-sur) / lb
P(f"identity v3(V)=sum(a+v3(window)), surplus=-sum log3(fp(window)): exact on {checked} chains; chains violating surplus <= -C(N,3): {viol}; min ratio (-surplus)/C(N,3) = {worst:.3f}")
for (Nn, d, lb) in cases[:3] + cases[30:33]:
    P(f"   example N={Nn:2d}: -surplus={d:8.2f}  C(N,3)={lb}")
out.close()
