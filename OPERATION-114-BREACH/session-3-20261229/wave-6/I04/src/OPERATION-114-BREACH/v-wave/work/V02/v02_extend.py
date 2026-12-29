#!/usr/bin/env python3
"""
V02 EXTENSION — corridor geometry completion (all exact big-int / Fraction).
(5) residue census of the bipartite matching: dimers bridge F0->F1 exactly;
    isolated vertices split (2^(m-1)-F_(m+1), 2^(m-1)-F_(m+1), 0) over r mod 3;
    reverse-corridor count (pairs (K-1,K) both quiet) = F_(m+1).
(6) total-order identity: sum over ALL lags L of the cyclic pair count c_L(m)
    = |Q_m|(|Q_m|-1) = 2^m(2^m-1) (every ordered pair of distinct quiet classes sits
    at exactly one lag) — plus the lag histogram: where the pair mass sits, m<=10.
(7) dependence table with EXACT Fractions: unit-lag ratio diverges like
    (3*phi/4)^m*phi/sqrt(5) (3phi/4>1); lag-L>=2 ratios decay (table + exact).
"""
from fractions import Fraction
import time

F = [0, 1, 1]
while len(F) < 40:
    F.append(F[-1] + F[-2])

def quiet_flags(m, P3):
    flags = bytearray([1])
    for mm in range(1, m + 1):
        new = bytearray(P3[mm])
        for K in range(P3[mm]):
            d = pow(4, K, P3[mm + 1]) // P3[mm] % 3
            if d <= 1 and flags[K % P3[mm - 1]]:
                new[K] = 1
        flags = new
    return flags

def main():
    t0 = time.time()
    M = 14
    P3 = [1] * (M + 2)
    for i in range(1, M + 2):
        P3[i] = 3 * P3[i - 1]

    print("=== (5) bipartite matching structure m=1..%d ===" % M)
    ok5 = 0
    for m in range(1, M + 1):
        flags = quiet_flags(m, P3)
        n = P3[m]
        dimers = iso0 = iso1 = iso2 = rev = 0
        for K in range(n):
            if flags[K] and flags[(K + 1) % n]:
                dimers += 1
                assert K % 3 == 0 and (K + 1) % 3 == 1
            if flags[K] and flags[(K - 1) % n]:
                rev += 1
        for K in range(n):
            if flags[K] and not flags[(K - 1) % n] and not flags[(K + 1) % n]:
                if K % 3 == 0: iso0 += 1
                elif K % 3 == 1: iso1 += 1
                else: iso2 += 1
        pred0 = 2 ** (m - 1) - F[m + 1]
        assert dimers == F[m + 1] and rev == F[m + 1]
        assert (iso0, iso1, iso2) == (pred0, pred0, 0), (m, iso0, iso1, iso2, pred0)
        ok5 += 1
        print(f"m={m:2d} dimers={dimers:5d}=F  reverse={rev:5d}=F  isolated(r=0,1,2)="
              f"({iso0},{iso1},{iso2}) = (2^(m-1)-F, 2^(m-1)-F, 0) OK")
    print(f"(5): {ok5}/{M} levels exact")

    print("=== (6) total-order identity: sum_L c_L(m) = 2^m(2^m-1), histogram m<=10 ===")
    for m in range(1, 11):
        flags = quiet_flags(m, P3)
        n = P3[m]
        q = [K for K in range(n) if flags[K]]
        cnt = 0
        h = {}
        for L in range(1, n):
            c = sum(1 for K in range(n) if flags[K] and flags[(K + L) % n])
            cnt += c
            if c:
                h[L] = c
        assert cnt == len(q) * (len(q) - 1)
        share1 = Fraction(2 * F[m + 1], cnt) if cnt else Fraction(0)
        mx = max(h.values())
        top = sorted([L for L in h if h[L] == mx])[:5]
        print(f"m={m:2d} |Q|={len(q):5d} sum_L c_L={cnt:8d}=2^m(2^m-1)  "
              f"unit-lag-pair share={share1} ({float(share1):.5f})  "
              f"top lags {top} (c={mx})")

    print("=== (7) dependence ratios, EXACT Fractions (cyclic counts) ===")
    print("  unit lag: ratio(m) = F_(m+1)*3^m/4^m  (actual/independent)")
    for m in (1, 2, 3, 4, 5, 8, 10, 12):
        r = Fraction(F[m + 1] * 3 ** m, 4 ** m)
        print(f"  m={m:2d} ratio = {r} = {float(r):.6f}")
    print("  lag-L ratios r_L(m) = c_L(m)*3^m/4^m  (m=12):")
    m = 12
    flags = quiet_flags(m, P3)
    n = P3[m]
    for L in range(1, 7):
        c = sum(1 for K in range(n) if flags[K] and flags[(K + L) % n])
        r = Fraction(c * 3 ** m, 4 ** m)
        print(f"  L={L}: c_12={c:5d} ratio={float(r):.6f} "
              f"{'DIVERGES' if float(r) > 1 else 'decays vs 1'}")
    # growth check: is r_L(m) increasing (L=1) and decreasing (L>=2)? m=6..12 table
    print("  trend table c_L(m)*3^m/4^m (exact Fractions, float display only):")
    print("  m      L=1        L=2        L=3        L=4        L=5        L=6")
    for m in range(6, 13):
        flags = quiet_flags(m, P3)
        n = P3[m]
        row = []
        for L in range(1, 7):
            c = sum(1 for K in range(n) if flags[K] and flags[(K + L) % n])
            row.append(float(Fraction(c * 3 ** m, 4 ** m)))
        print("  " + f"{m:2d} " + " ".join(f"{v:10.6f}" for v in row))
    print(f"NOTE: L=1 ratio grows ~ (3*phi/4)^m*phi/sqrt5 (3phi/4=1.2135>1 -> infty);")
    print(f"      L>=2 ratios: growth factor c_L(m+1)/c_L(m) ~ lambda_L < 4/3 (see V04) -> 0.")
    print("total", time.time() - t0)

if __name__ == "__main__":
    main()
