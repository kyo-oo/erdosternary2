#!/usr/bin/env python3
"""
V01 ENGINE D — CARRY-LEMMA CHECKER (verifies the DERIVATION itself, not just counts).

The proof of nb(m) = F_{m+1} rests on the multiplication-by-4 digit law:
  4^(K+1) = 4 * 4^K; with x_p = d_p(4^K), y_p = d_p(4^(K+1)), x_{-1} := 0, c_1 := 0:
      t_p = x_p + x_{p-1} + c_p ;  y_p = t_p mod 3 ;  c_{p+1} = t_p div 3.
Engine D verifies, for EVERY K in [0, 3^m) (m <= M_MAX), digit positions 1..m:
  (1) the carry recursion reproduces the oracle digits of 4^(K+1) exactly;
  (2) if x is quiet (x_1..x_m in {0,1}): corridor(K) <==> x_0..x_m has NO adjacent 1s
      (x_0 = d_0(4^K) = 1 always), i.e. x_1 = 0 and no x_{p-1}=x_p=1 in 1..m;
  (3) if x is quiet and NOT corridor: y has a 2, and the FIRST 2 in y sits exactly at
      the first position p with x_{p-1} = x_p = 1;
  (4) corridor(K) ==> y_1 = 1 (right endpoints start with 1) ==> K+1 not a corridor
      left endpoint (needs d_1 = 0): no two consecutive corridors (no dimers chain);
  (5) all corridor left endpoints satisfy K = 0 (mod 3).
"""
import time

def main():
    M_MAX = 12
    P3 = [1] * (M_MAX + 2)
    for i in range(1, M_MAX + 2):
        P3[i] = 3 * P3[i - 1]

    n_checks = n_corr = n_quiet = n_kill_at_first_11 = 0
    fails = []
    t0 = time.time()
    for m in range(1, M_MAX + 1):
        mod = P3[m + 1]
        for K in range(P3[m]):
            r1 = pow(4, K, mod)
            r2 = pow(4, K + 1, mod)
            x = [r1 // P3[p] % 3 for p in range(0, m + 1)]   # x[0] = d_0, ..., x[m]
            y = [r2 // P3[p] % 3 for p in range(0, m + 1)]    # y[0] = d_0, ...
            # (1) carry recursion for y = 4x
            c = 0
            yy = [0] * (m + 1)
            for p in range(0, m + 1):
                xp = x[p] if p >= 0 else 0
                xm1 = x[p - 1] if p - 1 >= 0 else 0
                t = xp + xm1 + c
                yy[p] = t % 3
                c = t // 3
            if yy != y:
                fails.append((m, K, "carry-recursion", x, y, yy))
            n_checks += 1
            xq = all(x[p] <= 1 for p in range(1, m + 1))
            yq = all(y[p] <= 1 for p in range(1, m + 1))
            corridor = xq and yq
            # (2) equivalence: corridor <==> x quiet and no adjacent 1s in x[0..m]
            no11 = all(not (x[p - 1] == 1 and x[p] == 1) for p in range(1, m + 1))
            if xq != (not no11 and xq) and not xq:
                pass
            pred_corridor = xq and no11
            if pred_corridor != corridor:
                fails.append((m, K, "equivalence", x, y))
            if corridor:
                n_corr += 1
                # (4) y_1 = 1
                if y[1] != 1:
                    fails.append((m, K, "y1!=1", x, y))
                # (5) K = 0 mod 3
                if K % 3 != 0:
                    fails.append((m, K, "K mod 3 != 0", x, y))
            if xq:
                n_quiet += 1
                if not corridor:
                    # (3) first 2 in y at first '11' in x
                    p11 = next((p for p in range(1, m + 1) if x[p - 1] == 1 and x[p] == 1), None)
                    p2y = next((p for p in range(1, m + 1) if y[p] == 2), None)
                    if p2y is None or p11 is None or p2y != p11:
                        fails.append((m, K, "kill-position", x, y, p11, p2y))
                    else:
                        n_kill_at_first_11 += 1
        print(f"m={m:2d} checked [{time.time() - t0:6.1f}s] cumulative fails={len(fails)}", flush=True)
    print(f"carry-lemma checks: {n_checks} classes (all K, m<=12), fails={len(fails)}")
    print(f"corridors seen: {n_corr}; quiet x seen: {n_quiet}; "
          f"non-corridor quiet x killed exactly at first '11': {n_kill_at_first_11}")
    if fails:
        for f in fails[:10]:
            print("FAIL:", f)
    with open("/home/z/my-project/operation-114/v-wave/work/V01/engine_d_receipt.txt", "w") as fh:
        fh.write("V01 ENGINE D (carry-lemma checker) receipt\n\n")
        fh.write(f"(1) mult-by-4 carry recursion reproduces oracle digits: {n_checks} classes, fails={sum(1 for f in fails if f[2]=='carry-recursion')}\n")
        fh.write(f"(2) corridor <==> (x quiet AND no adjacent 1s in x_0..x_m): fails={sum(1 for f in fails if f[2]=='equivalence')}\n")
        fh.write(f"(3) quiet non-corridor killed at first '11': {n_kill_at_first_11}/{n_quiet - n_corr} cases OK, fails={sum(1 for f in fails if f[2]=='kill-position')}\n")
        fh.write(f"(4) corridor => y_1=1: fails={sum(1 for f in fails if f[2]=='y1!=1')}\n")
        fh.write(f"(5) corridor => K=0 mod 3: fails={sum(1 for f in fails if f[2]=='K mod 3 != 0')}\n")
        fh.write(f"TOTAL checks {n_checks}, TOTAL fails {len(fails)}\n")
    assert not fails

if __name__ == "__main__":
    main()
