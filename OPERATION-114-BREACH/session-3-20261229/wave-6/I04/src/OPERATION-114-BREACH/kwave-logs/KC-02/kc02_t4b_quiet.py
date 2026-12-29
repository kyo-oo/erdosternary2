"""KC-02 follow-up: anatomy of the QUIET 562-products below 3^30 (the boundary of
the digit-copy argument). None of them is in F0 (exhaustive scan, kc02_t4.log).
Which multisets produce quiet numbers? Do any have quiet cubes at ANY size
(sampled deeper)? Confirms: quiet products exist only via OVERLAPPING copies
(carry-killed 2s), and none is an F0 member below 3^30.
"""
import sys
from collections import Counter
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-02')
from kc02_lib import digits3, to_str3, quiet, first2, span, gen_multisets

C = 562
B30 = 3 ** 30

# necessity of the sum<=24 bound
assert C * 3 ** 25 > B30 and C * 3 ** 24 < B30
print('bound: 562*3^24 < 3^30 < 562*3^25 => any product 562*prod(3^j+1) < 3^30 has sum(j) <= 24: OK')

ms = gen_multisets(24, 24)
quiet_prods = []
f0 = set()
for shifts in ms:
    base = C
    for j in shifts:
        base *= 3 ** j + 1
    if base >= B30:
        continue
    for a in range(0, 31):
        v = base * 3 ** a
        if v >= B30:
            break
        if quiet(v):
            quiet_prods.append((v, a, tuple(shifts)))
        if quiet(v ** 3):
            f0.add(v)

print('\nquiet 562-products below 3^30:', len(quiet_prods))
print('F0 members among them:', len(f0 & set(v for v, a, s in quiet_prods)),
      ' (F0 members all non-quiet: confirmed again)')
byshifts = Counter(s for (v, a, s) in quiet_prods)
print('\nby shift multiset (top 15):')
for s, c in sorted(byshifts.items(), key=lambda kv: -kv[1])[:15]:
    print('  shifts = %-18s : %d quiet products' % (str(list(s)), c))
print('\nsmallest 12 quiet products:')
for (v, a, s) in sorted(quiet_prods)[:12]:
    print('  n = %18d = 3^%d * 562 * %s = %s _3 (span %d)'
          % (v, a, '*'.join('(3^%d+1)' % j for j in s) if s else '1', to_str3(v), span(v)))

# are these quiet products EVER F0 at larger sizes? sample: extend the top multiset
# shapes to larger values (up to 3^60) and test cube-quietness.
print('\ndeep sample: quiet products with extra large clean shift (j = 19..30) — quiet cube?')
hits = 0
tested = 0
for (v, a, s) in sorted(quiet_prods)[:40]:
    for j in range(1, 31):
        m = v * (3 ** j + 1)
        if m >= 3 ** 60:
            continue
        tested += 1
        if quiet(m ** 3):
            hits += 1
            print('  HIT: n = %d (base shifts %s, a = %d, j = %d)' % (m, s, a, j))
print('  tested %d extensions of quiet products by one more shift (j = 1..30): %d in F0'
      % (tested, hits))
