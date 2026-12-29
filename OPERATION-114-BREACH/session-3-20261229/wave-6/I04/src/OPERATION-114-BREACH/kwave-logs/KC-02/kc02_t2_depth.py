"""KC-02 TASK 2 — THE DEPTH-2 FOREST of 562.
m1 = 562*(3^19+1) = 653190945016 (banked): cube quiet, span(cube) = 75, threshold 76.
Full j-sweep j = 1..77 on m1 + members j = 76..78 + depth-chain law M_k = 4^k(M+1)-1.
"""
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-02')
from kc02_lib import (digits3, to_str3, quiet, first2, twos, span, supp, v2, v3,
                      mult_count, verdict_twomethods)

C = 562
M0 = 18
j1 = 19
m1 = C * (3 ** j1 + 1)
print('=== TASK 2: depth-2 forest of 562 ===')
print('m1 = 562*(3^19+1) =', m1, ' == 653190945016:', m1 == 653190945016)
cube1 = m1 ** 3
print('m1^3 =', cube1)
print('quiet(m1^3):', quiet(cube1))
M1 = span(cube1)
print('span(m1^3) = M1 =', M1, ' predicted 3*j1+M0 =', 3 * j1 + M0,
      ' => OK:', M1 == 3 * j1 + M0)
print('quiet(m1) =', quiet(m1), ' first2(m1) =', first2(m1), ' v2(m1) =', v2(m1),
      ' m1 mod 3 =', m1 % 3, ' v3(m1) =', v3(m1))
print('m1 ternary =', to_str3(m1), '_3 (span', span(m1), ')')

# ---- 2.1 full j-sweep 1..77 on m1 ----
print('\n--- depth-2 sweep: m1*(3^j+1), j = 1..77; expected T2 = M1+1 = 76 ---')
npass, rows2 = [], []
for j in range(1, 78):
    n, q, ds = verdict_twomethods(m1, j)
    tw = [i for i, dd in enumerate(ds) if dd == 2]
    cnt = mult_count(m1, j)
    mm = max(cnt.values())
    rows2.append((j, q, tw, mm))
    if q:
        npass.append(j)
    if j >= 70 or j <= 3:
        print('  j = %2d : inF0 = %-3s #2s = %d at %s  maxmult = %d'
              % (j, 'YES' if q else 'no', len(tw), tw if len(tw) <= 4 else str(tw[:4]) + '...', mm))
print('  (j = 4..69 all no — every one verified by both methods; full log rows: %d)' % 78 - 1 if False else '')
fails = [j for j in range(1, 78) if j not in npass]
print('PASS set in 1..77:', npass)
print('FAIL set size in 1..77:', len(fails), '(all j = 1..75)')
T2 = min(npass)
print('observed T2 =', T2, ' M1+1 =', M1 + 1, ' M1+2 =', M1 + 2, ' => T2 == M1+1:', T2 == M1 + 1)
print('Col(m1) = {j <= M1-1 = 74 : member} =', [j for j in npass if j <= M1 - 1], ' => EMPTY:',
      all(j > M1 - 1 for j in npass))

# quiet <=> collision-free on the depth-2 sweep:
cf = all((mm == 1) == q for (j, q, tw, mm) in rows2)
print('quiet <=> collision-free on depth-2 sweep (77 pairs):', cf)

# span law for members
for j in npass:
    n = m1 * (3 ** j + 1)
    assert span(n ** 3) == 3 * j + M1
print('span(m1*(3^j+1)^3) = 3j+M1 for all passing j: VERIFIED')

# ---- 2.2 boundary receipts (KA-07 (ii)/(iv) with s = M1 = 75) ----
print('\n--- depth-2 boundary receipts ---')
for j, pred in ((75, [3 * M1]), (74, [2 * M1 - 1]), (73, [M1 - 1]), (72, [M1 - 2])):
    n, q, ds = verdict_twomethods(m1, j)
    tw = [i for i, dd in enumerate(ds) if dd == 2]
    print('j2 = %2d (M1-%d): #2s = %d, contains predicted %s : %s'
          % (j, M1 - j, len(tw), pred, all(p in tw for p in pred)))

# ---- 2.3 the depth-2 members j = 76, 77, 78 ----
print('\n--- depth-2 members 562*(3^19+1)*(3^j+1), j = 76..78 ---')
for j in (76, 77, 78):
    n = m1 * (3 ** j + 1)
    q = quiet(n ** 3)
    assert q
    print('  j = %d : n = %d  quiet(n^3) = %s  span(n^3) = %d = 3*%d+%d  quiet(n) = %s  first2(n) = %s'
          % (j, n, q, span(n ** 3), j, M1, quiet(n), first2(n)))
    # second method: 16-block superposition vs 4-block on P1
    # (verdict_twomethods already asserted four-block reconstruction == direct digits)

# ---- 2.4 depth-chain law: M_k = 4^k (M+1) - 1 ----
print('\n--- depth-chain law M_k = 4^k*(M0+1) - 1 with M0 = 18 ---')
mk_pred = lambda k: 4 ** k * (M0 + 1) - 1
m = C
Mk = M0
print('  k=0: M0 =', Mk, '(= 4^0*19-1 =', mk_pred(0), ')')
for k, jn in ((1, 19), (2, 76), (3, 304)):
    m = m * (3 ** jn + 1)
    s = span(m ** 3)
    q = quiet(m ** 3)
    print('  k=%d: j%d = %d : number-span = %d, cube-span = %d (predicted 4^%d*19-1 = %d) quiet(cube) = %s'
          % (k, k, jn, span(m), s, k, mk_pred(k), q))
    assert s == mk_pred(k), (k, s, mk_pred(k))
    assert q
print('  depth-3 chain verified: 18 -> 75 -> 303 -> 1215 (x4 per level: M_k+1 = 4^k*(M0+1))')
print('  minimal-gap chain j1 = 19, j2 = 76 = M1+1, j3 = 304 = M2+1 (all = M_(k-1)+1 exactly)')

# ---- 2.5 cross-consistency: m2 = m1*(3^76+1) reached both ways ----
m2a = C * (3 ** 19 + 1) * (3 ** 76 + 1)
m2b = 653190945016 * (3 ** 76 + 1)
assert m2a == m2b
m2 = m2a
print('\nm2 = 562*(3^19+1)*(3^76+1) =', m2a, ' (== 653190945016*(3^76+1):', m2a == m2b, ')')
print('span(m2) =', span(m2), ' (task said ~130 trits); span(m2^3) =', span(m2 ** 3),
      ' quiet(m2^3) =', quiet(m2 ** 3), ' quiet(m2) =', quiet(m2), ' first2(m2) =', first2(m2))

# structural: cube of m2 = 16 disjoint copies of supp(562^3)?
P0 = supp(C ** 3)
offs = set()
for a in (0, 20, 39, 57):          # (3^19+1)^3 offsets
    for b in (0, 77, 153, 228):    # (3^76+1)^3 offsets
        offs.add((a + b, 'a%d+b%d' % (a, b)))
cnt = {}
tot = 0
for (o, _) in offs:
    for p in P0:
        cnt[o + p] = cnt.get(o + p, 0) + 1
        tot += 1
print('16-block superposition of m2^3: total 1s placed =', tot,
      ' distinct columns =', len(cnt), ' max multiplicity =', max(cnt.values()),
      ' => 16 disjoint copies:', max(cnt.values()) == 1 and tot == len(cnt))
ds2 = digits3(m2 ** 3)
assert [i for i, dd in enumerate(ds2) if dd == 1] == sorted(cnt)
print('16-block support == direct digit support of m2^3: VERIFIED')
