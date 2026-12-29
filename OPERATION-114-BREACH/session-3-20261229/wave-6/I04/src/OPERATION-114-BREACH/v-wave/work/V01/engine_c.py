#!/usr/bin/env python3
"""
V01 ENGINE C — PURE BRUTE-FORCE PAIR ORACLE (third, independent method).
NO level-DP, NO tree descent, NO word theorem: for every K in [0, 3^m) compute
4^K mod 3^(m+1) and 4^(K+1) mod 3^(m+1) directly (one pow per K; K+1 via *4)
and count corridors straight from the definition:
   corridor(K) := digits d_1..d_m of 4^K all in {0,1} AND same for 4^(K+1).
Cross-check nb(m) = F_{m+1} for m = 1..13.
"""
import time

def fib_table(n):
    F = [0, 1, 1]
    while len(F) <= n + 2:
        F.append(F[-1] + F[-2])
    return F

def main():
    M_MAX = 13
    F = fib_table(M_MAX + 2)
    t0 = time.time()
    results = []
    for m in range(1, M_MAX + 1):
        P3 = [1] * (m + 2)
        for i in range(1, m + 2):
            P3[i] = 3 * P3[i - 1]
        mod = P3[m + 1]
        nb = 0
        nb_cyc = 0
        for K in range(P3[m]):
            r1 = pow(4, K, mod)
            r2 = r1 * 4 % mod          # 4^(K+1) mod 3^(m+1)
            q = True
            for p in range(1, m + 1):
                if r1 // P3[p] % 3 > 1:
                    q = False
                    break
            if q:
                q2 = True
                for p in range(1, m + 1):
                    if r2 // P3[p] % 3 > 1:
                        q2 = False
                        break
                if q2:
                    nb += 1
            # cyclic variant (wrap pair K = 3^m - 1)
        # wrap pair separately: (3^m - 1, 0)
        r1 = pow(4, P3[m] - 1, mod)
        wrap = (all(r1 // P3[p] % 3 <= 1 for p in range(1, m + 1)))
        # class 0 is always quiet (4^0 = 1)
        if wrap:
            nb_cyc = nb + 1
        else:
            nb_cyc = nb
        results.append((m, nb, nb_cyc, F[m + 1]))
        print(f"m={m:2d} nb_lin={nb} nb_cyc={nb_cyc} F_(m+1)={F[m+1]} "
              f"match={nb == F[m+1] == nb_cyc} [{time.time() - t0:6.1f}s]", flush=True)
    ok = all(nb == f == nb_cyc for (_, nb, nb_cyc, f) in results)
    print(f"ENGINE C VERDICT: all m=1..{M_MAX}: nb(m)=F_(m+1) (linear=cyclic): {ok}")
    with open("/home/z/my-project/operation-114/v-wave/work/V01/engine_c_receipt.txt", "w") as fh:
        fh.write("V01 ENGINE C (pure brute-force pair oracle) receipt\n")
        fh.write("for each m: all K in [0,3^m) checked straight from the definition\n\n")
        for (m, nb, nb_cyc, f) in results:
            fh.write(f"m={m:2d} nb_lin={nb} nb_cyc={nb_cyc} F_(m+1)={f} match={nb == f == nb_cyc}\n")
        fh.write(f"ALL MATCH: {ok}\n")
    assert ok

if __name__ == "__main__":
    main()
