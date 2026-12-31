#!/usr/bin/env python3
"""r15d_research.py — research for selector seat r15d: adjacent shadows beyond the paid pair.

Statement under attack (weaker than the gate, equivalent to the monolith's unconditional cycle
rejection R9B):   NoAdjacentShadows := forall K >= 1, not (quiet (4^K) and quiet (4^(K+1))).

Exact integer arithmetic only (run with `python3 -I`).  Digit convention of the lane:
d p x = x // 3^p % 3; quiet x := no digit 2; level L of the quiet tree = the classes
r < 3^L with 4^r quiet in columns 0..L (the lane's surv (L + 1)).  The digit of column p of
4^K is read from the residue 4^K mod 3^(p+1) (binary modular exponentiation), so exponents
up to 3^16 are reachable without forming 4^K.

Sections.
  (1) the adjacent pairs at level 16 (K < 3^16): count, kill column of each member, the
      deepest pair, the record holders of the pair depth at every level.
  (2) the digit strings of the pairs (column 1 is 0, no two adjacent 1s): which strings
      survive deepest; the string of K + 1 is the pairwise sums of the string of K.
  (3) the pair tree: fib (n + 1) pairs at level n; the lift law (the same lift digit t for
      both members; one or two children according to the last digit of the string); the
      carry of the multiplication by 4 at the new column.
  (4) no contradiction at finite depth: the deepest pairs against the laws of the lane
      (dead distances, the residues mod 9, the kill window 3 D + 3, the shared digit 2).
"""
import sys
from collections import Counter

sys.setrecursionlimit(10000)


def dig(K, p):
    """Digit p of 4 ^ K (exact, through the residue modulo 3 ^ (p + 1))."""
    m = 3 ** (p + 1)
    return pow(4, K, m) // 3 ** p % 3


def digits(K, n):
    """Digits of 4 ^ K in columns 0..n-1."""
    v = pow(4, K, 3 ** n)
    out = []
    for _ in range(n):
        out.append(v % 3)
        v //= 3
    return out


def quiet_below(K, n):
    return all(c != 2 for c in digits(K, n))


def surv_level(L):
    """Ascending list of the classes r < 3^L with 4^r quiet in columns 0..L (surv (L + 1)),
    built by the odometer law (a lift r + t * 3^(L-1) advances column L by t mod 3)."""
    cur = [0]
    for n in range(1, L + 1):
        P = 3 ** (n - 1)
        nxt = []
        for r in cur:
            for t in range(3):
                r2 = r + t * P
                if dig(r2, n) != 2:
                    nxt.append(r2)
        nxt.sort()
        cur = nxt
    return cur


def kill(K, start=0, cap=400):
    """First column >= start with digit 2 in 4^K, or None below the cap."""
    p = start
    while p < cap:
        if dig(K, p) == 2:
            return p
        p += 1
    return None


def D(K):
    """Number of ternary digits of K >= 1 (0 for K = 0)."""
    n = 0
    while K > 0:
        K //= 3
        n += 1
    return n


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def pairs_of(S):
    SS = set(S)
    return [r for r in S if r + 1 in SS]


def string(K, n):
    """Digits of 4^K in columns 1..n as a string of 0/1 (2 rendered as 2)."""
    return ''.join(str(dig(K, p)) for p in range(1, n + 1))


def carry4(X, p):
    """Carry of 4 * X into column p: floor(4 * (X mod 3^p) / 3^p)."""
    return 4 * (X % 3 ** p) // 3 ** p


def main():
    print("=== (1) adjacent pairs at level 16 (classes K < 3^16, 4^K quiet in columns 0..16)")
    L = 16
    S = surv_level(L)
    SS = set(S)
    pairs = pairs_of(S)
    print(f"classes at level 16: {len(S)} (= 2^16 = {2 ** 16})")
    print(f"pairs (K, K+1): {len(pairs)} = fib(17) = {fib(17)}  (paid pair (0, 1) included)")
    rows = []
    for r in pairs:
        if r == 0:
            continue
        a, b = kill(r, L + 1), kill(r + 1, L + 1)
        rows.append((r, a, b, min(a, b)))
    print(f"pairs with K >= 1: {len(rows)}; every one dies below column 400: "
          f"{all(a is not None and b is not None for _, a, b, _ in rows)}")
    print("kill column of 4^K   : " + ', '.join(f"{k}:{v}" for k, v in sorted(Counter(a for _, a, _, _ in rows).items())))
    print("kill column of 4^(K+1): " + ', '.join(f"{k}:{v}" for k, v in sorted(Counter(b for _, _, b, _ in rows).items())))
    print("pair depth min(c(K), c(K+1)): " + ', '.join(f"{k}:{v}" for k, v in sorted(Counter(d for *_, d in rows).items())))
    same = sum(1 for _, a, b, _ in rows if a == b)
    print(f"both members die at the same column: {same}; K first: {sum(1 for _, a, b, _ in rows if a < b)}; "
          f"K+1 first: {sum(1 for _, a, b, _ in rows if b < a)}")
    print("K mod 9 among the pairs: " + ', '.join(f"{k}:{v}" for k, v in sorted(Counter(r % 9 for r, *_ in rows).items())))
    print("K mod 27 among the pairs: " + ', '.join(f"{k}:{v}" for k, v in sorted(Counter(r % 27 for r, *_ in rows).items())))
    best = max(rows, key=lambda t: t[3])
    print(f"DEEPEST PAIR below 3^16: K = {best[0]}, kill columns ({best[1]}, {best[2]}), "
          f"the pair survives through column {best[3] - 1} (depth {best[3] - 1}); K mod 9 = {best[0] % 9}")
    print("record holders of the pair depth at each level L (classes below 3^L); the paid shadow 4^4 makes the")
    print("pair (3, 4) immortal at the levels 2 and 3 (kill column of 4^4: none)")
    print("  L   pairs(K>=1)  deepest K   kills        depth")
    INF = 10 ** 6
    for L in range(2, 17):
        S_L = surv_level(L)
        pr = [(r, kill(r, L + 1), kill(r + 1, L + 1)) for r in pairs_of(S_L) if r >= 1]
        if not pr:
            print(f"  {L:2d}  {0:12d}  -")
            continue
        pr = [(r, INF if a is None else a, INF if b is None else b) for r, a, b in pr]
        b = max(pr, key=lambda t: min(t[1], t[2]))
        fa = "none" if b[1] == INF else b[1]
        fb = "none" if b[2] == INF else b[2]
        fd = "none" if min(b[1], b[2]) == INF else min(b[1], b[2]) - 1
        print(f"  {L:2d}  {len(pr):12d}  {b[0]:9d}   ({fa}, {fb})   {fd}")

    print()
    print("=== (2) the digit strings of the pairs (columns 1..16 of 4^K)")
    strs = {r: string(r, 16) for r, *_ in rows}
    assert all(s[0] == '0' and '11' not in s and '2' not in s for s in strs.values())
    print("every string starts with 0 and carries no two adjacent 1s (R4B): True")
    wt = Counter()
    wsum = Counter()
    for r, a, b, dpt in rows:
        w = strs[r].count('1')
        wt[w] += 1
        wsum[w] += dpt
    print("weight (number of 1s) : pairs, mean pair depth, max pair depth")
    md = {}
    for r, a, b, dpt in rows:
        w = strs[r].count('1')
        md[w] = max(md.get(w, 0), dpt)
    for w in sorted(wt):
        print(f"  {w:2d} : {wt[w]:5d}  {wsum[w] / wt[w]:6.2f}  {md[w]:2d}")
    zr = Counter()
    zsum = Counter()
    mz = {}
    for r, a, b, dpt in rows:
        z = max(len(run) for run in strs[r].split('1'))
        zr[z] += 1
        zsum[z] += dpt
        mz[z] = max(mz.get(z, 0), dpt)
    print("longest run of zeros : pairs, mean pair depth, max pair depth")
    for z in sorted(zr):
        print(f"  {z:2d} : {zr[z]:5d}  {zsum[z] / zr[z]:6.2f}  {mz[z]:2d}")
    print("the ten deepest pairs with their strings (columns 1..16 of 4^K):")
    for r, a, b, dpt in sorted(rows, key=lambda t: -t[3])[:10]:
        print(f"  K = {r:9d}  depth {dpt - 1:2d}  kills ({a}, {b})  {strs[r]}")
    # the string of K + 1 is the pairwise sums of the string of K
    ok = True
    for r, *_ in rows[:200]:
        y = digits(r, 17)
        x = digits(r + 1, 17)
        ok = ok and all(x[j] == (y[j] + y[j - 1]) % 3 for j in range(1, 17)) and x[0] == 1
    print(f"for the first 200 pairs: d (j+1) (4^(K+1)) = d (j+1) (4^K) + d j (4^K) in columns <= 16: {ok}")
    # even runs of 1s in 4^(K+1) below the level
    ok = True
    for r, *_ in rows:
        x = digits(r + 1, 17)
        runs = []
        c = 0
        for dg in x:
            if dg == 1:
                c += 1
            elif c:
                runs.append(c)
                c = 0
        if c:
            runs.append(c)
        ok = ok and all(run % 2 == 0 for run in runs[:-1])  # the last run may continue above the level
    print(f"for every pair the runs of 1s of 4^(K+1) below column 16 are even (the 0/11 tiling of R9B): {ok}")
    # sparse strings survive slightly deeper; the depth is mildly inherited from the parent pair
    import statistics
    deep = sorted(rows, key=lambda t: -t[3])[:50]
    zrun = lambda r: max(len(x) for x in strs[r].split('1'))
    print(f"mean weight of the string: deepest 50 pairs {statistics.mean(strs[r].count('1') for r, *_ in deep):.2f}, "
          f"all pairs {statistics.mean(strs[r].count('1') for r, *_ in rows):.2f}")
    print(f"mean longest run of zeros: deepest 50 pairs {statistics.mean(zrun(r) for r, *_ in deep):.2f}, "
          f"all pairs {statistics.mean(zrun(r) for r, *_ in rows):.2f}")
    par_child = []
    for n in (12, 13, 14, 15):
        for r in pairs_of(surv_level(n + 1)):
            par = r % 3 ** n
            if par == 0:
                continue
            a1, b1 = kill(par, n + 1), kill(par + 1, n + 1)
            a2, b2 = kill(r, n + 2), kill(r + 1, n + 2)
            if None in (a1, b1, a2, b2):
                continue
            par_child.append((min(a1, b1) - n, min(a2, b2) - n - 1))
    mx = statistics.mean(x for x, _ in par_child)
    my = statistics.mean(y for _, y in par_child)
    cov = sum((x - mx) * (y - my) for x, y in par_child) / len(par_child)
    corr = cov / (statistics.pstdev([x for x, _ in par_child]) * statistics.pstdev([y for _, y in par_child]))
    print(f"depth excess over the level, child against parent ({len(par_child)} pairs of levels 13..16): "
          f"correlation {corr:.2f}; no string feature separates the deepest pairs")

    print()
    print("=== (3) the pair tree")
    print("  n   pairs at level n   fib(n+1)   last digit 0   last digit 1   children   level n+1")
    Sprev = None
    for n in range(1, 15):
        Sn = surv_level(n)
        Pn = pairs_of(Sn)
        Sn1 = surv_level(n + 1)
        Pn1 = pairs_of(Sn1)
        Pn1set = set(Pn1)
        last0 = sum(1 for r in Pn if dig(r, n) == 0)
        last1 = sum(1 for r in Pn if dig(r, n) == 1)
        assert last0 + last1 == len(Pn)
        # the lift law: the children of a pair are the lifts by the t with both new digits <> 2
        ok_lift = True
        children = 0
        for r in Pn:
            a = dig(r, n + 1)
            dl = dig(r, n)
            good = [t for t in range(3) if (a + t) % 3 != 2 and (a + t + dl) % 3 != 2]
            real = [t for t in range(3) if r + t * 3 ** n in Pn1set]
            ok_lift = ok_lift and good == real
            ok_lift = ok_lift and len(good) == (2 if dl == 0 else 1)
            # the carry of the multiplication by 4 at the new column is the last digit
            for t in range(3):
                X = r + t * 3 ** n
                ok_lift = ok_lift and carry4(pow(4, X, 3 ** (n + 2)), n + 1) == dig(r, n)
                ok_lift = ok_lift and dig(X + 1, n + 1) == (dig(X, n + 1) + dig(r, n)) % 3
            children += len(good)
        # every pair of level n+1 has a parent pair at level n
        ok_parent = all((r % 3 ** n) in set(Pn) for r in Pn1)
        print(f"  {n:2d}   {len(Pn):15d}   {fib(n + 1):8d}   {last0:12d}   {last1:12d}   {children:8d}   {len(Pn1):9d}"
              f"   lift law {ok_lift}, parents {ok_parent}, count {'OK' if len(Pn) == fib(n + 1) else 'MISMATCH'}")
    print("  (the carry at the new column is computed on the residue 4^(r + t 3^n) mod 3^(n+2), "
          "which determines it: carry4 X (n+1) = floor(4 (X mod 3^(n+1)) / 3^(n+1))")

    print()
    print("=== (4) the deepest pairs against the laws of the lane")
    dead = [6, 10, 13, 17, 21]
    print("  K          depth  D(K) 3D+3  c(K) c(K+1)  kill columns of 4^(K+j), j = -1, 2, 3, 6, 10, 13, 17, 21 | K+1+j")
    for r, a, b, dpt in sorted(rows, key=lambda t: -t[3])[:8]:
        ks = [kill(r + j) for j in [-1, 2, 3] + dead]
        ks1 = [kill(r + 1 + j) for j in [2] + dead]
        print(f"  {r:10d}  {dpt - 1:5d}  {D(r):4d}  {3 * D(r) + 3:4d}  {a:3d}  {b:4d}   "
              f"{ks} | {ks1}")
    print("  laws: K mod 3 = 0; 4^(K-1), 4^(K+2), 4^(K+3) loud (R4C); 4^(K+dd), 4^(K+1+dd) loud for the dead "
          "distances dd (R6B);")
    print("        K mod 9 in {0, 3} (R14A: no shared digit 2 in row two); the kill window c <= 3 D + 3 holds "
          "for both members (R7C form).")
    ok = True
    for r, a, b, dpt in rows:
        d = D(r)
        ok = ok and r % 3 == 0 and r % 9 in (0, 3) and a <= 3 * d + 3 and b <= 3 * d + 3
    print(f"  all {len(rows)} pairs: K mod 3 = 0, K mod 9 in {{0, 3}}, c(K) <= 3 D(K) + 3, c(K+1) <= 3 D(K) + 3: {ok}")
    ok = True
    for r, a, b, dpt in rows[:300]:
        ok = ok and all(kill(r + j) is not None for j in [-1, 2, 3] + dead)
        ok = ok and all(kill(r + 1 + j) is not None for j in [2] + dead)
    print(f"  the first 300 pairs: every forced loud power 4^(K+j), 4^(K+1+j) has a digit 2 below column 400: {ok}")
    # the shared digit 2 (Happy cell of R10A): does the first 2 of 4^K also kill 4^(K+1)?
    sh = sum(1 for r, a, b, dpt in rows if a == b)
    print(f"  the first digit 2 of 4^K is shared with 4^(K+1) (same kill column) for {sh} of {len(rows)} pairs "
          f"({100 * sh / len(rows):.1f} %)")
    # the random model: each new column of a survivor is 2 with probability 1/3, independently
    import math
    print(f"  random model (a new column kills with probability 1/3, both members independent): the depth "
          f"excess over 16 of the deepest of {len(rows)} pairs is about log({len(rows)}) / log(9/4) = "
          f"{math.log(len(rows)) / math.log(9 / 4):.1f}; observed {best[3] - 1 - 16}")
    print("  conclusion: the pair tree does not die out at any finite depth (fib (n + 1) pairs at level n); "
          "every proved law of the lane")
    print("  holds on the deepest pairs, so no law proved in the lane kills the pairs; the additional law "
          "that would kill")
    print("  them all is the open statement itself (a quiet 4^K, K >= 1, has two adjacent digits 1), or any "
          "sufficient")
    print("  condition for the gate (KillBound5 does not: its window 3 D + 3 is far above the pair depths).")


if __name__ == '__main__':
    main()
