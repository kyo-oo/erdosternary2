"""INFINITY seat: fast exact-integer archimedean kernel.
j(K) = floor(x_K * 3^19), x_K = 3^{frac(K alpha)} = 4^K/3^{floor(K alpha)}.
j has 20 digits; the top-m digits of 4^K are quiet iff floor(j / 3^(19-(m-1))) is quiet (m <= 20).
Fixed point: S = 2^160.  A = round(alpha*S), L = round(ln3*S) from mpmath (300 bits).
f = (K*A mod S)/S ; g = f*ln3 ; E = round(exp(g)*S) by Taylor at fixed point S;  j = (E*3^19) >> 160.
Error: f error <= K*2^-160 (+2^-160) ; E relative error < 2^-150 ; so y = x*3^19 has error < 2^-120.
A K is FLAGGED if y is within 2^-80 of an integer; flagged cases must be resolved by higher precision."""
import sys, time, array
from mpmath import mp

S = 1 << 160
M = 20            # top digits examined
P3 = 3 ** (M - 1)

def setup():
    mp.prec = 300
    alpha = mp.log(4) / mp.log(3)
    A = int(mp.floor(alpha * S + mp.mpf(1) / 2))
    L = int(mp.floor(mp.log(3) * S + mp.mpf(1) / 2))
    return A, L

def exp_fixed(gn):
    E = S; term = S; k = 0
    while term:
        k += 1
        term = term * gn // (k * S)
        E += term
    return E

def j_of(K, A, L):
    fn = (K * A) % S
    gn = (fn * L) >> 160
    E = exp_fixed(gn)
    y = E * P3                      # y / S = x_K * 3^19 (approx)
    r = y % S
    flag = (r < (1 << 80)) or (S - r < (1 << 80))
    return y >> 160, flag

def D_top_from_j(j):
    """D_top = number of leading ternary digits of j (= top digits of 4^K) in {0,1}, capped at M.
    D_top >= m  <=>  top m digits of 4^K quiet, for m <= M."""
    digs = []
    t = j
    for _ in range(M):
        digs.append(t % 3); t //= 3
    digs.reverse()
    D = 0
    while D < M and digs[D] != 2:
        D += 1
    return D

def j_exact(K, al):
    """exact j = floor(4^K * 3^(M-1) / 3^n), n = floor(K alpha), by big integers (use for flagged K)."""
    x = 1 << (2 * K)
    n = int(K * float(al)); p3 = pow(3, n)
    while p3 > x: n -= 1; p3 //= 3
    while p3 * 3 <= x: n += 1; p3 *= 3
    return x * P3 // p3

def main():
    mode = sys.argv[1]
    A, L = setup()
    if mode == "check":
        # cross-check against exact big-integer top-20 digits
        Kmax = int(sys.argv[2]); bad = 0; flags = 0
        mp.prec = 120
        al = mp.log(4) / mp.log(3)
        print("small-K exact check:", [(K, D_top_from_j(j_exact(K, al))) for K in range(1, 6)])
        def T_exact(K):
            x = 4 ** K
            n = int(K * float(al)); p3 = pow(3, n)
            while p3 > x: n -= 1; p3 //= 3
            while p3 * 3 <= x: n += 1; p3 *= 3
            t = x * P3 // p3
            return D_top_from_j(t)
        for K in range(1, Kmax + 1):
            j, fl = j_of(K, A, L); flags += fl
            if fl: j = j_exact(K, al)
            Te = T_exact(K)
            T = D_top_from_j(j)
            if T != Te:
                bad += 1; print("MISMATCH K=%d fast=%d exact=%d" % (K, T, Te))
        print("fast-kernel check K=1..%d: mismatches=%d flags=%d" % (Kmax, bad, flags))
    elif mode == "top":
        N = int(sys.argv[2]); out = sys.argv[3]
        mp.prec = 120; al = mp.log(4) / mp.log(3)
        a = array.array('B'); flags = []; t0 = time.time()
        for K in range(N + 1):
            j, fl = j_of(K, A, L)
            if fl:
                flags.append(K); j = j_exact(K, al)
            a.append(D_top_from_j(j))
        with open(out, 'wb') as f: a.tofile(f)
        print("top depths D_top (cap %d) for K=0..%d written, flags=%d (%.1fs)" % (M, N, len(flags), time.time() - t0))
        if flags: print("flagged K:", flags[:50])
        tot = N + 1
        for m in range(1, M + 1):
            c = sum(1 for v in a if v >= m)
            print("  #K<=N with D_top>=%2d : %8d   empirical=%.6f" % (m, c, c / tot))

if __name__ == "__main__":
    main()
