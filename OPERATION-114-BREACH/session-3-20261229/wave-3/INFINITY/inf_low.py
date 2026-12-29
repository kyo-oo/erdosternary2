"""INFINITY seat: exact low-end data for 4^K (LSB-indexed digits d_p(x) = (x // 3**p) % 3).
first2(K) = number of low ternary digits of 4^K before the first digit 2 (capped at CAP).
All decisions use exact integer arithmetic."""
import sys, array, time

def digits_low(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3); x //= 3
    return out

def first2_of(x, cap):
    """x exact integer: number of leading low digits in {0,1} before first 2 (cap)."""
    c = 0
    while c < cap:
        if x % 3 == 2: return c
        x //= 3; c += 1
    return cap

def survivors(P):
    """R_P = {r mod 3^(P-1) : low P digits of 4^r quiet}. Returns list. Exact."""
    q = 3 ** (P - 1); M = 3 ** P
    return [r for r in range(q) if first2_of(pow(4, r, M), P) >= P]

def main():
    mode = sys.argv[1]
    if mode == "survivors":
        Pmax = int(sys.argv[2])
        for P in range(1, Pmax + 1):
            t0 = time.time(); R = survivors(P)
            print("P=%d |R_P|=%d 2^(P-1)=%d equal=%s  (%.1fs)" % (P, len(R), 2 ** (P - 1), len(R) == 2 ** (P - 1), time.time() - t0), flush=True)
    elif mode == "low":
        N = int(sys.argv[2]); CAP = int(sys.argv[3]); out = sys.argv[4]
        M = 3 ** (CAP + 1)
        a = array.array('B')
        t0 = time.time()
        for K in range(N + 1):
            a.append(first2_of(pow(4, K, M), CAP))
        with open(out, 'wb') as f: a.tofile(f)
        print("low depths K=0..%d CAP=%d written (%.1fs)" % (N, CAP, time.time() - t0))
        # summary: counts of first2 >= P
        for P in range(1, CAP + 1):
            c = sum(1 for v in a if v >= P)
            if c == 0: break
            print("  #K<=N with first2>=%2d : %8d   predicted N*(2/3)^(P-1)=%.1f" % (P, c, N * (2 / 3) ** (P - 1)))

if __name__ == "__main__":
    main()
