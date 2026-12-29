"""INFINITY seat: archimedean (top-digit) quiet depth T(K) for 4^K.
alpha = log_3(4).  x_K = 3^{frac(K alpha)} = 4^K / 3^{floor(K alpha)} in [1,3).
T(K) >= m  <=>  top m ternary digits of 4^K (equivalently of floor(x_K * 3^(m-1))) all lie in {0,1}.
T is computed capped at M=24 by t = floor(x_K * 3^M) (M+1 digits). High precision: mpmath, 220 bits.
Also: exact cross-check by big integers, and the Lebesgue measures delta_m of B_m."""
import sys, time, array
from mpmath import mp

M = 24

def setup(prec=220):
    mp.prec = prec
    alpha = mp.log(4) / mp.log(3)
    return alpha

def top_depth(K, alpha, M=M):
    f = mp.frac(K * alpha)
    y = mp.power(3, f) * mp.mpf(3) ** M
    fl = mp.floor(y)
    gap = min(y - fl, fl + 1 - y)
    t = int(fl)
    digs = []
    for _ in range(M + 1):
        digs.append(t % 3); t //= 3
    digs.reverse()                      # MSB first
    T = 0
    while T < M and digs[T + 1] != 2:   # digs[0] is the leading digit
        T += 1
    if digs[0] == 2: T = 0
    return T, gap

def top_depth_exact(K, alpha, M=M):
    """Exact: top M+1 digits of 4^K by big integers."""
    x = 4 ** K
    # floor(K alpha) exactly: float estimate, then adjust with exact comparisons
    n = int(K * float(alpha)); p = pow(3, n)
    while p > x: n -= 1; p //= 3
    while p * 3 <= x: n += 1; p *= 3
    t = x * (3 ** M) // p               # floor(x_K * 3^M)
    digs = []
    for _ in range(M + 1):
        digs.append(t % 3); t //= 3
    digs.reverse()
    T = 0
    while T < M and digs[T + 1] != 2:
        T += 1
    if digs[0] == 2: T = 0
    return T

def delta(m):
    """Lebesgue measure (in f) of B_m = {f in [0,1): top m digits of 3^f quiet}."""
    tot = mp.mpf(0)
    for N in range(3 ** (m - 1), 2 * 3 ** (m - 1)):
        s = []
        v = N
        ok = True
        for _ in range(m):
            if v % 3 == 2: ok = False; break
            v //= 3
        if ok:
            tot += mp.log(mp.mpf(N + 1) / N)
    return tot / mp.log(3)

def main():
    mode = sys.argv[1]
    alpha = setup()
    if mode == "check":
        Kmax = int(sys.argv[2]); bad = 0; mingap = mp.mpf(1)
        for K in range(1, Kmax + 1):
            T, gap = top_depth(K, alpha)
            Te = top_depth_exact(K, alpha)
            mingap = min(mingap, gap)
            if T != Te:
                bad += 1; print("MISMATCH K=%d mp=%d exact=%d" % (K, T, Te))
        print("check K=1..%d: mismatches=%d, min gap to integer boundary (2^%s)" % (Kmax, bad, mp.nstr(mp.log(mingap, 2), 5)))
    elif mode == "delta":
        for m in range(1, int(sys.argv[2]) + 1):
            print("m=%2d delta_m=%s   (2/3)^(m-1)=%.6f" % (m, mp.nstr(delta(m), 12), (2 / 3) ** (m - 1)), flush=True)
    elif mode == "top":
        N = int(sys.argv[2]); out = sys.argv[3]
        a = array.array('B'); flags = 0; t0 = time.time()
        for K in range(N + 1):
            T, gap = top_depth(K, alpha)
            if gap < mp.mpf(2) ** -80: flags += 1; print("FLAG K=%d" % K)
            a.append(T)
        with open(out, 'wb') as f: a.tofile(f)
        print("top depths T (cap %d) for K=0..%d written, flags=%d (%.1fs)" % (M, N, flags, time.time() - t0))
        for m in range(1, M + 1):
            c = sum(1 for v in a if v >= m)
            print("  #K<=N with T>=%2d : %8d   empirical=%.6f  delta_m=%.6f" % (m, c, c / (N + 1), float(delta(m))))

if __name__ == "__main__":
    main()
