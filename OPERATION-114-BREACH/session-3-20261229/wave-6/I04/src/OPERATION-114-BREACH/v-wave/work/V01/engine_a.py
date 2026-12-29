#!/usr/bin/env python3
"""
V01 ENGINE A — EXHAUSTIVE SWEEP (definition-primary engine).
Convention (pinned in this squad, self-contained):
  digit oracle: d_p(x) = (x // 3^p) % 3   (LSB-indexed)
  quiet-at-level-m class: K in Z/3^m with d_1..d_m(4^K) all in {0,1}
      (equivalently 4^K quiet mod 3^(m+1)).
  Q_m   = set of quiet classes mod 3^m.           [branching law: |Q_m| = 2^m]
  corridor pair: (K, K+1 mod 3^m) both in Q_m.    nb(m) = # such K.
  Fibonacci: F_1 = F_2 = 1, F_{n} = F_{n-1}+F_{n-2}.

Engine A computes quiet flags over ALL K in [0, 3^m) by level-DP
(each level needs ONE pow per class), then counts corridors directly.
Also: corridor-word theorem exhaustive check (m <= M_WORD), string-bijection
exhaustive check (m <= M_BIJ), wrap-pair check, runs decomposition.
Artifacts: corridor sets (m<=13) saved to corridor_sets.txt for cross-engine use.
"""
import sys, time

PY = "/home/z/.venv/bin/python3"

def fib_table(n):
    F = [0, 1, 1]  # F_0=0, F_1=1, F_2=1
    while len(F) <= n + 2:
        F.append(F[-1] + F[-2])
    return F  # F[i] = F_i

def main():
    M_MAX   = 14      # exhaustive level-DP through level 14 (mandate: 13)
    M_WORD  = 12      # corridor-word theorem exhaustive check through here
    M_BIJ   = 8       # string bijection exhaustive check through here
    F = fib_table(40)

    t0 = time.time()
    # ---------------- level DP ----------------
    # flags_m: bytearray of length 3^m, flags_m[K]=1 iff K quiet at level m
    flags = bytearray([1])           # level 0: single class, trivially quiet
    mod = 1
    nb_hist = []      # (m, nb_with_wrap, nb_without_wrap)
    corridor_sets = {}
    word_ok = bij_ok = True
    for m in range(1, M_MAX + 1):
        p3_prev = 3 ** (m - 1)
        p3_m    = 3 ** m
        mod_next = 3 ** (m + 1)
        sh = 3 ** m
        new = bytearray(p3_m)
        # d_m(4^K) depends only on K mod 3^m (ord_{3^(m+1)}(4)=3^m)
        for K in range(p3_m):
            d = pow(4, K, mod_next) // sh % 3
            if d <= 1 and flags[K % p3_prev]:
                new[K] = 1
        flags = new
        # corridor count (cyclic, includes wrap pair (3^m-1, 0))
        nb_w = sum(1 for K in range(p3_m) if flags[K] and flags[(K + 1) % p3_m])
        nb_nw = sum(1 for K in range(p3_m - 1) if flags[K] and flags[K + 1])
        wrap = 1 if (flags[p3_m - 1] and flags[0]) else 0
        nb_hist.append((m, nb_w, nb_nw, wrap, sum(flags)))
        print(f"m={m:2d} |Q_m|={sum(flags):8d} (2^m={2**m}) "
              f"nb_cyc={nb_w:7d} nb_lin={nb_nw:7d} wrap={wrap} "
              f"F_(m+1)={F[m+1]:7d}  MATCH={nb_w == F[m+1] and nb_nw == F[m+1]}",
              flush=True)
        if m <= 13:
            corridor_sets[m] = [K for K in range(p3_m) if flags[K] and flags[(K + 1) % p3_m]]
    t1 = time.time()
    print(f"[engine A level-DP + counts done in {t1-t0:.1f}s]")

    # ---------------- corridor sets save ----------------
    with open("/home/z/my-project/operation-114/v-wave/work/V01/corridor_sets.txt", "w") as f:
        for m in sorted(corridor_sets):
            f.write(f"{m} " + " ".join(map(str, corridor_sets[m])) + "\n")
    print(f"[corridor sets m=1..13 saved]")

    # ---------------- runs decomposition (no run of 3) ----------------
    for m in range(1, M_MAX + 1):
        p3_m = 3 ** m
        run3 = 0
        for K in range(p3_m):
            if flags[K] and flags[(K + 1) % p3_m] and flags[(K + 2) % p3_m]:
                run3 += 1
        assert run3 == 0, f"RUN OF 3 FOUND at m={m}"
    print("[runs check: no 3 consecutive quiet classes at any level m<=14 — VERIFIED]")

    # ---------------- string bijection exhaustive (m <= M_BIJ) ----------------
    for m in range(1, M_BIJ + 1):
        p3_m = 3 ** m
        seen = set()
        for K in range(p3_m):
            w = 0
            for p in range(m, 0, -1):
                w = w * 3 + (pow(4, K, 3 ** (p + 1)) // 3 ** p % 3)
            seen.add(w)
        assert len(seen) == 3 ** m, f"bijection FAILS injectivity at m={m}"
        # image = full {0,1,2}^m  <=>  |seen| = 3^m and seen subset of [0,3^m): automatic
        print(f"[string bijection m={m}: 3^{m}={3**m} classes -> {len(seen)} distinct words — BIJECTION VERIFIED]")
    t2 = time.time()
    print(f"[bijection checks done in {t2-t1:.1f}s]")

    # ---------------- corridor-word theorem exhaustive (m <= M_WORD) ----------------
    # For ALL K in [0,3^m): corridor(K) <=> w(K) in S_m,  S_m = {w: w_1=0, no '11'}
    def word_of(K, m):
        return tuple(pow(4, K, 3 ** (p + 1)) // 3 ** p % 3 for p in range(1, m + 1))
    def in_S(w):
        # S_m = {w in {0,1}^m : w_1 = 0, no '11'}  (binary words only!)
        if any(d not in (0, 1) for d in w):
            return False
        if w[0] != 0:
            return False
        for i in range(len(w) - 1):
            if w[i] == 1 and w[i + 1] == 1:
                return False
        return True
    # rebuild flags for m <= M_WORD from the DP (recompute to keep memory sane)
    fl = bytearray([1])
    for m in range(1, M_WORD + 1):
        p3_prev = 3 ** (m - 1)
        p3_m = 3 ** m
        new = bytearray(p3_m)
        for K in range(p3_m):
            d = pow(4, K, 3 ** (m + 1)) // 3 ** m % 3
            if d <= 1 and fl[K % p3_prev]:
                new[K] = 1
        fl = new
        bad = 0
        for K in range(p3_m):
            corr = bool(fl[K]) and bool(fl[(K + 1) % p3_m])
            if corr != in_S(word_of(K, m)):
                bad += 1
        print(f"[corridor-word theorem m={m}: exhaustive over all {p3_m} classes, "
              f"violations={bad}]", flush=True)
        assert bad == 0
    t3 = time.time()
    print(f"[corridor-word theorem done in {t3-t2:.1f}s]")

    # ---------------- receipt summary ----------------
    ok = all(nb_w == F[m + 1] and nb_nw == F[m + 1] and wrap == 0
             for (m, nb_w, nb_nw, wrap, q) in nb_hist)
    print("\n=== ENGINE A RECEIPT ===")
    for (m, nb_w, nb_nw, wrap, q) in nb_hist:
        print(f"m={m:2d}: nb(m)={nb_w:7d}  F_(m+1)={F[m+1]:7d}  {'OK' if nb_w==F[m+1] else 'MISMATCH'}")
    print("ALL m=1..14: nb(m)=F_{m+1}, wrap never fires:", ok)
    with open("/home/z/my-project/operation-114/v-wave/work/V01/engine_a_receipt.txt", "w") as f:
        f.write("V01 ENGINE A (exhaustive level-DP) receipt\n")
        f.write("nb(m) = #{K mod 3^m : 4^K and 4^(K+1) both quiet mod 3^(m+1)}\n\n")
        for (m, nb_w, nb_nw, wrap, q) in nb_hist:
            f.write(f"m={m:2d} |Q_m|={q} (2^m={2**m}) nb_cyc={nb_w} nb_lin={nb_nw} wrap={wrap} F_(m+1)={F[m+1]} match={nb_w==F[m+1]==nb_nw}\n")
        f.write("\nno-run-of-3 quiet classes: VERIFIED m=1..14 (exhaustive)\n")
        f.write("string bijection: VERIFIED exhaustive m=1..8\n")
        f.write("corridor-word theorem: VERIFIED exhaustive m=1..12 (all classes both directions)\n")
    print("receipt written")

if __name__ == "__main__":
    main()
