#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 6 — |S1_t| = 3*2^(t-2) for t = 2..22 (recounted independently).
#   S1_t := {r mod 3^t : 3 does not divide r, 4r^3 quiet mod 3^t}.
# INDEPENDENT TREE BUILDER: for EVERY child r' = r + a*3^t (a in {0,1,2}) of a
# level-t survivor, the value 4*r'^3 mod 3^(t+1) is recomputed FROM SCRATCH and
# ALL its digits are scanned. No KA-01 digit-recurrence shortcuts, no inheritance
# assumptions — the tree law and the per-parent child statistics are re-derived.
# SECOND METHOD: exhaustive enumeration of ALL units mod 3^t (t <= 14), with
# SET equality against the tree (not just counts).
# BONUS: S0_t (r^3 quiet) tree to t=18 and brute to t=12; per-parent surviving
# child statistics (Theorem A cross-check: expect exactly 2 of 3 survive).
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import selftest

def quiet_scan(X):
    """X < 3^k: True iff every ternary digit of X is <= 1."""
    while X:
        X, d = divmod(X, 3)
        if d == 2:
            return False
    return True

def tree(mult, tmax, keep_upto=None):
    """Grow the survivor tree for the map r -> mult*r^3 (mult=4: S1, mult=1: S0).
    Returns (counts, kept sets, per-level parent stats, #children, #checks)."""
    # level-2 seed: brute over units mod 9
    S = [r for r in range(1, 9) if r % 3 and quiet_scan(mult * r**3 % 9)]
    counts = {2: len(S)}
    sets = ({2: set(S)} if (keep_upto is not None and keep_upto >= 2) else {})
    stats = []
    n_children = 0
    lev = 2
    while lev < tmax:
        mod = 3 ** (lev + 1)
        step = 3 ** lev
        nxt = []
        smin, smax = 10, 0
        for r in S:
            surv = 0
            for a in (0, 1, 2):
                rc = r + a * step
                if quiet_scan(mult * rc * rc * rc % mod):
                    nxt.append(rc)
                    surv += 1
                n_children += 1
            if surv < smin:
                smin = surv
            if surv > smax:
                smax = surv
        stats.append((lev + 1, smin, smax))
        S = nxt
        lev += 1
        counts[lev] = len(S)
        if keep_upto is not None and lev <= keep_upto:
            sets[lev] = set(S)
    return counts, sets, stats, n_children

def brute(mult, t):
    """Exhaustive: all units r mod 3^t with mult*r^3 quiet mod 3^t."""
    mod = 3 ** t
    S = set()
    for r in range(1, mod):
        if r % 3 == 0:
            continue
        if quiet_scan(mult * r * r * r % mod):
            S.add(r)
    return S

def main():
    t0 = time.time()
    selftest()
    print("\nKC-08 CLAIM 6: |S1_t| = 3*2^(t-2), t = 2..22 — independent recount")
    print("tree builder: full from-scratch recomputation of 4r^3 mod 3^(t+1) "
          "for every child\n")
    counts, sets, stats, nch = tree(4, 22, keep_upto=14)
    ok_all = True
    for t in range(2, 23):
        exp = 3 * 2 ** (t - 2)
        ok = (counts[t] == exp)
        ok_all &= ok
        print(f"  t={t:2d}: |S1_t| = {counts[t]:>10,d}   3*2^(t-2) = {exp:>10,d}   "
              f"{'OK' if ok else 'MISMATCH'}")
    print(f"\nchildren generated & fully checked in the tree: {nch:,}")
    print("per-parent surviving children (level, min over parents, max over parents):")
    bad_stats = [row for row in stats if row[1] != 2 or row[2] != 2]
    for lev, smin, smax in stats:
        print(f"   level {lev:2d}: min={smin} max={smax}"
              f"{'   (Theorem A: exactly one child dies — confirmed)' if (smin, smax) == (2, 2) else '   <-- DEVIATES FROM THEOREM A'}")
    if bad_stats:
        print(f"  !! {len(bad_stats)} level(s) deviate from the 2-of-3 law")
    print("\nsecond method: exhaustive enumeration of ALL units mod 3^t (t <= 14),"
          "\nSET equality against the tree (not just counts):")
    for t in range(2, 15):
        B = brute(4, t)
        T = sets[t]
        same = (B == T)
        all1 = all(r % 3 == 1 for r in B)
        ok_all &= same and all1
        print(f"  t={t:2d}: |brute| = {len(B):>7,d}  tree==brute (set equality): "
              f"{same}  all elements == 1 mod 3: {all1}")
    print(f"\nCLAIM 6 VERDICT (S1): {'PASS' if ok_all else 'MISMATCH'}")

    print("\n" + "=" * 78)
    print("BONUS: S0_t := {r mod 3^t : 3!r, r^3 quiet mod 3^t}, law |S0_t| = "
          "3*2^(t-2), tree to t=18, brute to t=12:")
    counts0, sets0, stats0, nch0 = tree(1, 18, keep_upto=12)
    ok0 = True
    for t in range(2, 19):
        exp = 3 * 2 ** (t - 2)
        ok = (counts0[t] == exp)
        ok0 &= ok
        if t <= 12 or not ok:
            print(f"  t={t:2d}: |S0_t| = {counts0[t]:>7,d}  expected {exp:>7,d}  "
                  f"{'OK' if ok else 'MISMATCH'}")
    for t in range(2, 13):
        B = brute(1, t)
        if B != sets0[t]:
            ok0 = False
            print(f"  t={t}: SET MISMATCH between S0 tree and brute")
    print(f"  (t=13..18 counts all {'match' if ok0 else 'see MISMATCH above'}; "
          f"S0 set-equality brute t<=12: {'OK' if ok0 else 'MISMATCH'})")
    print(f"  S0 tree children checked: {nch0:,}")
    print(f"BONUS S0 VERDICT: {'PASS' if ok0 else 'MISMATCH'}")
    print(f"\nwall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
