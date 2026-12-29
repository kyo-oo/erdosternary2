"""INFINITY seat: coupling analysis between low-end survival first2(K) and top-digit depth D_top(K).
low.bin : first2(K) capped at 32 (inf_low.py).  top.bin : (leading quiet top digits) - 1, cap 20 (inf_top_fast.py).
D_top(K) = min(stored+1, 20) so that D_top >= m  <=>  top m digits of 4^K quiet  (m <= 20)."""
import sys, array
from mpmath import mp

def delta(m):
    mp.prec = 100
    tot = mp.mpf(0)
    for N in range(3 ** (m - 1), 2 * 3 ** (m - 1)):
        v = N; ok = True
        for _ in range(m):
            if v % 3 == 2: ok = False; break
            v //= 3
        if ok: tot += mp.log(mp.mpf(N + 1) / N)
    return float(tot / mp.log(3))

def main():
    low = array.array('B'); low.frombytes(open(sys.argv[1], 'rb').read())
    top = array.array('B'); top.frombytes(open(sys.argv[2], 'rb').read())
    N = len(low) - 1; assert len(top) == len(low)
    D = list(top)   # D_top directly
    dl = [None] + [delta(m) for m in range(1, 21)]
    print("N=%d ; overall: #D_top>=m vs (N+1)*delta_m" % N)
    for m in (1, 2, 5, 10, 15, 20):
        c = sum(1 for v in D if v >= m)
        print("  m=%2d: %8d   expected %10.1f   emp %.6f  delta %.6f" % (m, c, (N + 1) * dl[m], c / (N + 1), dl[m]))
    print("\nStrata by first2(K) >= P: n_P, then for m=1,5,10,15,20: count D_top>=m, expected n*delta_m, ratio")
    print(" P      n_P   | m=1            | m=5            | m=10           | m=15           | m=20")
    for P in list(range(2, 33, 2)) + [31, 32]:
        idx = [K for K in range(N + 1) if low[K] >= P and K not in (0, 1, 4)]
        n = len(idx)
        if n == 0: continue
        cells = []
        for m in (1, 5, 10, 15, 20):
            c = sum(1 for K in idx if D[K] >= m); e = n * dl[m]
            cells.append("%5d/%7.1f=%.2f" % (c, e, c / e))
        print(" %2d  %7d | %s" % (P, n, " | ".join(cells)))
    # chi-square-like statistic for the mid strata: distribution of D_top values
    print("\nDistribution of D_top (exact values 0..20) in strata: observed vs expected (n * (delta_m - delta_{m+1}), delta_21=0)")
    for P in (5, 10, 15, 20):
        idx = [K for K in range(N + 1) if low[K] >= P and K not in (0, 1, 4)]; n = len(idx)
        obs = [sum(1 for K in idx if D[K] == m) for m in range(0, 21)]
        exp = [n * ((1 - dl[1]) if m == 0 else (dl[m] - (dl[m + 1] if m < 20 else 0.0))) for m in range(0, 21)]
        chi = sum((o - e) ** 2 / e for o, e in zip(obs, exp) if e >= 5)
        print("  P=%2d n=%6d  chi2(bins with e>=5)=%.1f ; D_top=0: %d vs %.1f ; D_top=1: %d vs %.1f ; D_top=20: %d vs %.1f" % (
            P, n, chi, obs[0], exp[0], obs[1], exp[1], obs[20], exp[20]))
    # the deepest survivors
    print("\nDeepest low-end survivors (first2 >= 31), excluding K in {0,1,4}: K, exact first2, D_top, low digits of 4^K beyond 31 (exact)")
    for K in range(N + 1):
        if low[K] >= 31 and K not in (0, 1, 4):
            v = pow(4, K, 3 ** 41); d = []
            for p in range(41):
                d.append(v % 3); v //= 3
            f2 = next((p for p in range(41) if d[p] == 2), 41)
            print("  K=%7d  first2=%2d  D_top=%2d  low digits(0..40)=%s" % (K, f2, D[K], ''.join(map(str, d))))
    # sample Pearson correlation between first2 and D_top over all K (independence check)
    sel = [K for K in range(N + 1) if K not in (0, 1, 4)]
    xs = [low[K] for K in sel]; ys = [D[K] for K in sel]
    n = N + 1; mx = sum(xs) / n; my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys)); sxx = sum((x - mx) ** 2 for x in xs); syy = sum((y - my) ** 2 for y in ys)
    print("\nPearson r(first2, D_top) over K=0..%d = %.5f  (sd under independence ~ %.5f)" % (N, sxy / (sxx * syy) ** 0.5, 1 / n ** 0.5))

if __name__ == "__main__":
    main()
