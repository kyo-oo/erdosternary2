#!/usr/bin/env python3
"""
V01 ENGINE B v2 — S-TREE DESCENT (inverse-bijection engine), independent of Engine A.
The corridor-word theorem (independently machine-verified by Engine A, m<=12
exhaustive, and PROVED by the carry lemma in report V01) says
corridor K's <-> words S_m = {w in {0,1}^m : w_1=0, no '11'}.
Engine B does NOT assume the theorem for SOUNDNESS: it walks the Fibonacci
word-tree (S-tree), recovers the unique exponent class K with w(K)=w using ONLY
the digit oracle + odometer law (banked), then DIRECTLY verifies with the
oracle that 4^K and 4^(K+1) are quiet mod 3^(m+1) (no word reasoning).

v2 (perf): one pow per node per level (child values via multiplication by the
per-level group step g = 4^(3^(m-1)) mod 3^(m+1)); leaf verification by a
single pow + divmod digit chain. Distinctness of classes checked per level.

S-tree: nodes are S-words; children of w (level p): w+0 always; w+1 iff w ends in 0.
Levels m = 1..30 (mandate: extend to m <= 30).
"""
import time

M_MAX = 30
VERIFY_LEVELS = {20, 25, 30}   # full direct-oracle soundness at these levels

def fib_table(n):
    F = [0, 1, 1]
    while len(F) <= n + 2:
        F.append(F[-1] + F[-2])
    return F

def digits_of(r, m, P3):
    """digits d_1..d_m of r (r = x mod 3^(m+1))"""
    out = []
    for p in range(1, m + 1):
        out.append(r // P3[p] % 3)
    return out

def main():
    F = fib_table(M_MAX + 3)
    P3 = [1] * (M_MAX + 3)
    for i in range(1, M_MAX + 3):
        P3[i] = 3 * P3[i - 1]
    t0 = time.time()

    # node representation: (K mod 3^m, last digit of word)   [word itself not needed]
    nodes = [(0, 0)]           # level 0: K=0, empty word (last digit treated as 0)
    counts = {0: 1}
    sets_by_level = {}
    odo_checks = 0
    odo_fail = 0
    distinct_fail = 0

    for m in range(1, M_MAX + 1):
        mod_next = P3[m + 1]
        g = pow(4, P3[m - 1], mod_next)      # group step: 4^(3^(m-1)) mod 3^(m+1)
        g2 = g * g % mod_next
        new = []
        for (K, last) in nodes:
            r = pow(4, K, mod_next)
            D = r // P3[m] % 3               # d_m(4^K)
            # children words: append 0 always; append 1 iff last digit 0
            for c in (0, 1):
                # S-tree rule: w_1 = 0 forced; for m>=2: append 1 only if last digit 0
                if c == 1 and (m == 1 or last == 1):
                    continue
                a = (c - D) % 3
                Kc = K + a * P3[m - 1]
                # odometer self-check: d_m(4^Kc) == c, with 4^Kc = 4^K * g^a
                if a == 0:
                    rv = r
                elif a == 1:
                    rv = r * g % mod_next
                else:
                    rv = r * g2 % mod_next
                odo_checks += 1
                if rv // P3[m] % 3 != c:
                    odo_fail += 1
                new.append((Kc, c))
        nodes = new
        counts[m] = len(nodes)
        if m <= 13:
            sets_by_level[m] = sorted(K for (K, last) in nodes)
        # distinctness of classes mod 3^m
        if len(set(K for (K, last) in nodes)) != len(nodes):
            distinct_fail += 1
        print(f"m={m:2d} corridor-candidate classes={len(nodes):9d} "
              f"F_(m+1)={F[m + 1]:9d} match={len(nodes) == F[m + 1]} "
              f"[{time.time() - t0:6.1f}s]", flush=True)
    t1 = time.time()
    print(f"[S-tree descent done in {t1 - t0:.1f}s; odometer self-checks={odo_checks}, "
          f"failures={odo_fail}; distinctness failures={distinct_fail}]")
    assert odo_fail == 0 and distinct_fail == 0

    # -------- direct oracle soundness at selected levels (full, all nodes) ----
    sound = {}
    for m in sorted(VERIFY_LEVELS):
        # descend fresh to level m (cheap: reuse the same machinery)
        nd = [(0, 0)]
        for mm in range(1, m + 1):
            mod_next = P3[mm + 1]
            g = pow(4, P3[mm - 1], mod_next); g2 = g * g % mod_next
            new = []
            for (K, last) in nd:
                r = pow(4, K, mod_next)
                D = r // P3[mm] % 3
                for c in (0, 1):
                    if c == 1 and (mm == 1 or last == 1):
                        continue
                    a = (c - D) % 3
                    Kc = K + a * P3[mm - 1]
                    new.append((Kc, c))
            nd = new
        ok = 0
        mod_next = P3[m + 1]
        for (K, last) in nd:
            r = pow(4, K, mod_next)
            rx = digits_of(r, m, P3)
            r2 = pow(4, K + 1, mod_next)
            ry = digits_of(r2, m, P3)
            if all(d <= 1 for d in rx) and all(d <= 1 for d in ry):
                ok += 1
        sound[m] = (ok, len(nd))
        print(f"[soundness m={m}: {ok}/{len(nd)} nodes are TRUE corridors "
              f"(4^K and 4^(K+1) quiet mod 3^{m + 1}, direct oracle)]", flush=True)
        assert ok == len(nd)
    t2 = time.time()

    # -------- cross-check with Engine A (m <= 13): set equality --------
    with open("/home/z/my-project/operation-114/v-wave/work/V01/corridor_sets.txt") as f:
        xfail = 0
        for line in f:
            parts = line.split()
            m = int(parts[0])
            A = [int(x) for x in parts[1:]]
            B = sets_by_level[m]
            same = (A == B)
            print(f"[cross-engine m={m}: |A|={len(A)} |B|={len(B)} set-equal={same}]")
            if not same:
                xfail += 1
        assert xfail == 0
    print(f"[cross-checks done in {t2 - t1:.1f}s]")

    with open("/home/z/my-project/operation-114/v-wave/work/V01/engine_b_receipt.txt", "w") as f:
        f.write("V01 ENGINE B v2 (S-tree descent, oracle-only) receipt\n")
        f.write("levels m=1..30: corridor class counts (S-tree by construction = Fibonacci)\n\n")
        for m in range(1, M_MAX + 1):
            f.write(f"m={m:2d} nb={counts[m]} F_(m+1)={F[m + 1]} match={counts[m] == F[m + 1]}\n")
        f.write(f"\nodometer self-checks: {odo_checks}, failures: {odo_fail}\n")
        f.write(f"distinctness failures: {distinct_fail}\n")
        for m in sorted(sound):
            ok, tot = sound[m]
            f.write(f"soundness m={m}: {ok}/{tot} nodes direct-oracle-verified corridors (failures={tot - ok})\n")
        f.write("set equality with Engine A: VERIFIED m=1..13\n")
        f.write("NOTE: every S_m node is a prefix of a verified m=30 leaf, so soundness "
                "at m=30 covers all m<=30.\n")
    print("receipt written")
    print("TOTAL TIME", time.time() - t0)

if __name__ == "__main__":
    main()
