# KC-04 TASK 4 — the multiplicity + the shared absorption signature of ALL FOUR primitive cores.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-04')
from kc04_lib import *
from sympy import factorint, isprime

n = N
CORES = [(562, 1), (7489, 1), (61933, 1), (n, 4)]   # (core, cube multiplier: F0 -> c^3, F1 -> 4n^3)

print("=" * 78)
print("TASK 4 — FOUR PRIMITIVE CORES: THE SHARED ABSORPTION SIGNATURE (deliverable for KB-07)")
print("=" * 78)

for (c, mult) in CORES:
    kind = "F1" if mult == 4 else "F0"
    tgt = mult * c ** 3
    p = first2(c)
    S = supp2(c)
    print()
    print("-" * 78)
    print("CORE c = %d  [%s primitive core; target = %s ]" % (c, kind, "4c^3" if mult == 4 else "c^3"))
    print("-" * 78)
    print("ternary: %s_3 ; span %d ; supp2 = %s (#2s = %d) ; first2 p = %d" % (be_str(c), span1(c), S, len(S), p))
    print("c mod 3 = %d ; c mod 9 = %d (survivor mod 9: {1,4}) ; target quiet: %s (both extractors)" %
          (c % 3, c % 9, quiet1(tgt) and quiet2(tgt)))
    assert c % 3 == 1 and c % 9 in (1, 4) and quiet1(tgt) and quiet2(tgt)
    # primitive: no shift factor
    prim = not any(c % (POW3[j] + 1) == 0 for j in range(1, span1(c) + 2))
    print("primitive (no (3^j+1) divisor, j <= span+1): %s" % prim)
    assert prim
    # window machine
    wm = window_machine(c, mult, 3 * p + 4)
    c0, w, A = wm['c0'], wm['w'], wm['A']
    print("n0 = c mod 3^p = %d = %s_3 : quiet %s, n0 mod 3 = %d ; w mod 3 = %d" %
          (c0, be_str(c0), quiet1(c0), c0 % 3, w % 3))
    assert quiet1(c0) and c0 % 3 == 1 and w % 3 == 2
    seed = digit(A, p + 1)
    print("A = mult*n0^3 = %d = %s_3 ; A's own 2s at cols %s" % (A, be_str(A), supp2(A)))
    print("SEED at col p+1 = %d: a_(p+1) = %d (NONZERO ground: in {1,2}) + forced 2 -> sum %d: digit %d, carry 1 injected" %
          (p + 1, seed, seed + 2, (seed + 2) % 3))
    assert seed in (1, 2)
    # absorption table (compact): only rows with a 2-contribution or carry activity
    print("absorption rows (col, a, b, c, d, cin, sum, dig, cout) for cols %d..%d with activity:" % (p + 1, 3 * p + 2))
    rows = wm['rows']
    assert [r[7] for r in rows] == ter_le(tgt)[:len(rows)]
    for r in rows[p + 1:3 * p + 3]:
        (col, a, b, c3, d, cin, s, dg, cout) = r
        if 2 in (a, b, c3, d) or cin or cout:
            tag = []
            if col == p + 1: tag.append("SEED")
            print("   %3d: %d %d %d %d | cin %d | sum %d -> dig %d, cout %d %s" %
                  (col, a, b, c3, d, cin, s, dg, cout, " ".join(tag)))
            assert dg <= 1
    # A's 2s annihilated by collision
    for q in supp2(A):
        r = rows[q]
        print("   A's 2 at col %d: partners (b,c,d,cin) = (%d,%d,%d,%d) -> sum %d -> digit %d : ANNIHILATED" %
              (q, r[2], r[3], r[4], r[5], r[6], r[7]))
        assert r[7] <= 1
    # carry chain life
    carries = [r[0] for r in rows if r[8] >= 1]
    print("carry-active columns in [0, %d]: %s" % (3 * p + 4, carries))
    # threshold + boundary + family receipts
    M = span1(tgt)
    T = M + 1
    mb = c * (POW3[T - 1] + 1)
    Xb = mult * mb ** 3
    s2b = supp2(Xb)
    print("target span M = %d ; threshold T = M+1 = %d" % (M, T))
    print("boundary j = T-1 = %d: %s of c(3^j+1) has EXACTLY ONE 2 at column 3j = %d : %s" %
          (T - 1, "4*" if mult == 4 else "", 3 * (T - 1), s2b == [3 * (T - 1)]))
    assert s2b == [3 * (T - 1)]
    mc = c * (POW3[T] + 1)
    Xc = mult * mc ** 3
    print("clean j = T = %d: cube quiet: %s ; c(3^T+1) has %d twos = 2x#2s (supp2 = S U (T+S): %s)" %
          (T, quiet1(Xc) and quiet2(Xc), len(supp2(mc)), supp2(mc) == sorted(S + [T + s for s in S])))
    assert quiet1(Xc) and quiet2(Xc) and supp2(mc) == sorted(S + [T + s for s in S])
    print("=> the base has %d twos, its cube-block is quiet, family members carry 2x#2s twos with QUIET cubes" % len(S))

# ---- survivor density: what kills typical numbers -------------------------------
print()
print("--- |S1_t| census (survivors mod 3^t: 3-!r, 4r^3 quiet mod 3^t) vs law 3*2^(t-2) ---")
okall = True
for t in range(2, 14):
    P = POW3[t]
    cnt = 0
    for r in range(P):
        if r % 3:
            X = 4 * r ** 3
            if all((X // POW3[q]) % 3 <= 1 for q in range(t)):
                cnt += 1
    law = 3 * 2 ** (t - 2)
    print("  t = %2d: |S1_t| = %7d ; law 3*2^(t-2) = %7d ; match %s ; density %.2e" %
          (t, cnt, law, cnt == law, cnt / P))
    okall = okall and cnt == law
print("law |S1_t| = 3*2^(t-2) verified t = 2..13: %s  (density -> 0: typical numbers die)" % okall)
assert okall

# ---- odd-prime carriers (Theorem PP anchor) -------------------------------------
print()
print("--- odd-prime carrier of each primitive core (power-of-2 exclusion anchor) ---")
for (c, mult) in CORES:
    f = factorint(c)
    odd = [p for p in f if p % 2 == 1]
    print("  c = %-13d factors %s ; odd prime(s) %s (carried by every forest member)" % (c, f, odd))
    assert odd
print()
print("ALL TASK-4 CHECKS: PASS")
