# KC-04 TASK 2 — the family n*(3^j+1), j = 1..85: F1-membership, second method at the boundary.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-04')
from kc04_lib import *

n = N
S = supp2(n)                       # [5, 6, 9, 10, 19, 21]
block = ter_le(4 * n ** 3)         # 77 quiet trits of 4n^3
assert len(block) == 77 and all(d <= 1 for d in block)

print("=" * 78)
print("TASK 2 — FAMILY n*(3^j+1): WHICH j GIVE F1-MEMBERS (4*(n(3^j+1))^3 QUIET)?")
print("=" * 78)
print("block = 4n^3: 77 trits, quiet, bottom digit %d, top digit %d" % (block[0], block[76]))

verdict = {}
print(" j |  quiet(4m^3) (x2 methods) | #2s in 4m^3 | first2(4m^3) | m quiet? | v2(m) | span(4m^3)")
for j in range(1, 86):
    m = n * (POW3[j] + 1)
    X = 4 * m ** 3
    q1, q2 = quiet1(X), quiet2(X)
    assert q1 == q2
    verdict[j] = q1
    s2 = supp2(X)
    f2 = s2[0] if s2 else None
    v2m = (m & -m).bit_length() - 1
    print(" %2d |  %-22s | %11d | %12s | %8s | %5d | %5d" %
          (j, str(q1), len(s2), str(f2), quiet1(m), v2m, span1(X)))

clean = [j for j in range(1, 86) if verdict[j]]
dirty = [j for j in range(1, 86) if not verdict[j]]
print()
print("F1-members (clean): %s" % clean)
print("dirty: j = 1..%d (%d values) -> transition EXACTLY at j = 78: %s" % (max(dirty), len(dirty), min(clean) == 78 and max(dirty) == 77))
assert dirty == list(range(1, 78)) and clean == list(range(78, 86))
print("m = n(3^j+1) non-quiet for ALL j = 1..85: %s" % (all(not quiet1(n * (POW3[j] + 1)) for j in range(1, 86))))

# ---- span law: span(4m^3) = 3j + 77 (top copy ends 3j+76, never carries past) ----
ok = all(span1(4 * (n * (POW3[j] + 1)) ** 3) == 3 * j + 77 for j in range(74, 86))
print("span(4m^3) == 3j+77 for j = 74..85: %s (12/12)" % ok)
assert ok

# ---- j = 77: exactly one 2, at column 231 = 3*77 ----
X77 = 4 * (n * (POW3[77] + 1)) ** 3
print()
print("j = 77 (= T0-1): supp2(4m^3) = %s ; exactly one 2 at column 3*77 = 231: %s" %
      (supp2(X77), supp2(X77) == [231]))
assert supp2(X77) == [231]

# ---- SECOND METHOD, j = 74..80 -------------------------------------------------
print()
print("--- second method for j = 74..80 (identity + independent tile construction + overlap analysis) ---")
for j in range(74, 81):
    m = n * (POW3[j] + 1)
    X = 4 * m ** 3
    # (a) algebraic identity: 4m^3 = 4n^3 * (3^j+1)^3, (3^j+1)^3 = 3^3j+3^(2j+1)+3^(j+1)+1
    ident = (X == (4 * n ** 3) * (POW3[3 * j] + POW3[2 * j + 1] + POW3[j + 1] + 1))
    # (b) independent digit construction: place the 77-trit block at the 4 offsets, ripple
    offs = [0, j + 1, 2 * j + 1, 3 * j]
    tiled = tile(block, offs)
    eq = (tiled == ter_le(X))
    q_tile = all(d <= 1 for d in tiled)
    # (c) overlap analysis (consecutive copy-pair overlaps)
    ovl = []
    for (a, b) in zip(offs, offs[1:]):
        lo, hi = b, a + 76
        if lo <= hi:
            ovl.append((b - a, list(range(lo, hi + 1))))  # (gap, overlapping columns)
    print("j = %2d: identity %s ; tile==direct digits %s ; quiet(tile) = %-5s ; quiet(direct) = %-5s ; overlaps %s" %
          (j, ident, eq, q_tile, quiet1(X), [(g, c) for g, c in ovl]))
    assert ident and eq and (q_tile == quiet1(X) == verdict[j])

# predicted collision columns for the boundary cases (structural explanation)
print()
print("boundary receipts (four copies at 0, j+1, 2j+1, 3j; block width 77 trits, cols 0..76):")
print("  clean iff every consecutive gap (j+1, j, j-1) >= 77, i.e. slack = gap-77 >= 0 for all;")
print("  binding constraint: j-1 >= 77, i.e. j >= 78")
for j in (75, 76, 77, 78):
    offs = [0, j + 1, 2 * j + 1, 3 * j]
    gaps = [offs[1] - offs[0], offs[2] - offs[1], offs[3] - offs[2]]
    slack = [g - 77 for g in gaps]
    X = 4 * (n * (POW3[j] + 1)) ** 3
    print("  j = %2d: gaps %s ; slack %s ; supp2(4m^3) = %s" % (j, gaps, slack, supp2(X) if supp2(X) else "[] (clean)"))

# ---- the multiplicity: 12 twos in m for clean j; v2 pattern --------------------
print()
print("--- m = n(3^j+1) itself: 12 TWOS (two disjoint copies of n's 6 twos) for j = 78..85 ---")
for j in range(78, 86):
    m = n * (POW3[j] + 1)
    exp = sorted(S + [j + s for s in S])
    v2m = (m & -m).bit_length() - 1
    print("  j = %2d: supp2(m) == S U (j+S) : %s ; #2s = %d ; v2(m) = %d (3^j+1: j %s -> LTE v2 = %s)" %
          (j, supp2(m) == exp, len(supp2(m)), v2m, "even" if j % 2 == 0 else "odd", 1 if j % 2 == 0 else 2))
    assert supp2(m) == exp and len(supp2(m)) == 12 and v2m == (1 if j % 2 == 0 else 2)
print("=> m has TWELVE 2-digits in base 3, yet 4m^3 is quiet (verified above for j = 78..85).")
print()
print("ALL TASK-2 CHECKS: PASS")
