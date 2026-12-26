"""KC-02 TASK 1 — FULL ANATOMY OF THE CORE 562.
562, its ternary digits, 562^3, span, first2, threshold T=19, and the full
j-sweep j = 1..24 of 562*(3^j+1) in F0 — every verdict twice (direct cube
digit extraction vs four-block column addition), with receipts.
"""
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-02')
from kc02_lib import (digits3, to_str3, quiet, first2, twos, span, supp, v2, v3,
                      mult_count, verdict_twomethods, SIGMA)

C = 562
print('=== TASK 1: the core 562 — complete anatomy ===')

# ---- 1.1 the number ----
print('562 = 2*281:', 562 == 2 * 281)
print('562 decimal =', C, ' ternary =', to_str3(C), '_3')
d = digits3(C)
print('digits (LE):', d, ' span(562) =', span(C), ' top =', span(C) - 1)
print('positions of 2s (LE):', twos(C), ' first2(562) =', first2(C))
print('562 < 3^7 = 2187:', C < 3 ** 7, '; 562 < 3^6 = 729:', C < 3 ** 6,
      ' => span = 6 exactly (3^5 = 243 <= 562 < 729)')
print('562 mod 3 =', C % 3, '(core: 3-free, == 1 mod 3)')
print('562 mod 9 =', C % 9, '; 562 mod 27 =', C % 27, '; 562 mod 81 =', C % 81)

# ---- 1.2 the cube ----
cube = C ** 3
print('\n562^3 =', cube)
print('ternary of 562^3 =', to_str3(cube), '_3')
print('quiet(562^3):', quiet(cube))
M = span(cube)
print('span(562^3) = M =', M, ' (3^%d = %d <= %d < 3^%d = %d)'
      % (M - 1, 3 ** (M - 1), cube, M, 3 ** M))
P = supp(cube)
print('supp(562^3) =', P, ' |P| =', len(P))
print('maxP - minP = D =', max(P) - min(P), ' (minP =', min(P), 'maxP =', max(P), ')')
print('bottom digits (d0,d1) =', (cube % 3, (cube // 3) % 3),
      ' (F0 core law: (1,0) per KA-07 (iii))')

# ---- 1.3 the threshold + full j-sweep ----
print('\n--- j-sweep: n_j = 562*(3^j+1), j = 1..24; expected T = M+1 = 19 ---')
print('%3s %22s %8s %6s %6s %5s  %s' % ('j', 'n_j', 'inF0', 'quiet', '#2s', 'first2', 'collision profile (max multiplicity / columns)'))
rows = []
npass = []
for j in range(1, 25):
    n, q, ds = verdict_twomethods(C, j)
    tw = [i for i, dd in enumerate(ds) if dd == 2]
    cnt = mult_count(C, j)
    maxmult = max(cnt.values())
    coll_cols = sorted(i for i, m in cnt.items() if m >= 2)
    rows.append((j, n, q, len(tw), tw[0] if tw else None, maxmult, coll_cols))
    if q:
        npass.append(j)
    print('%3d %22d %8s %6s %6d %5s  maxmult=%d coll=%s'
          % (j, n, 'YES' if q else 'no', quiet(n), len(tw), tw[0] if tw else '-',
             maxmult, coll_cols if coll_cols else '{}'))

print('\nPASS j-set:', npass)
print('FAIL j-set:', [j for j in range(1, 25) if j not in npass])
T = min(npass)
print('observed threshold T =', T, ' M+1 =', M + 1, ' M+2 =', M + 2,
      ' => T == M+1:', T == M + 1)
print('Col(562) = {j in [1, M-1] : member} =', [j for j in npass if j <= M - 1],
      ' (KA-06 claim: empty)  => EMPTY:', all(j > M - 1 for j in npass))
print('j = M = 18 is in FAIL set:', 18 not in npass)

# ---- 1.4 receipts at the boundary (KA-07 (ii)/(iv), KA-02 (ii)) ----
print('\n--- boundary receipts ---')
for j, pred_cols in ((18, [3 * M]), (17, [2 * M - 1]), (16, [M - 1]), (15, [M - 2])):
    n, q, ds = verdict_twomethods(C, j)
    tw = [i for i, dd in enumerate(ds) if dd == 2]
    print('j = %2d (s-%d): #2s = %d at columns %s   predicted contains %s : %s'
          % (j, M - j, len(tw), tw, pred_cols, all(p in tw for p in pred_cols)))

# ---- 1.5 D(A) criterion (KA-07 (v), valid for j >= ceil((s+1)/2) = 10) ----
Aset = set(P)
DA = set(a - b for a in Aset for b in Aset if a > b)
print('\nD(supp(562^3)) =', sorted(DA), ' |D| =', len(DA))
agree = 0
for (j, n, q, n2, f2, mm, cc) in rows:
    if j >= 10:
        hit = any(dd in DA for dd in (j - 1, j, j + 1, 2 * j - 1, 2 * j + 1, 3 * j))
        pred = not hit
        assert pred == q, ('D(A)-criterion disagreement', j)
        agree += 1
print('D(A)-criterion agreement for j = 10..24: %d/15 (criterion says member iff '
      'none of {j-1,j,j+1,2j-1,2j+1,3j} in D(A))' % agree)

# ---- 1.6 quiet <=> collision-free on the whole sweep ----
cf_eq_q = 0
for (j, n, q, n2, f2, mm, cc) in rows:
    cf = (mm == 1)
    assert cf == q, ('quiet <=> collision-free violated', j)
    cf_eq_q += 1
print('quiet <=> collision-free: %d/24 (no masked collisions for 562 anywhere in 1..24)' % cf_eq_q)

# ---- 1.7 span law for members: span(n_j^3) = 3j + M ----
for j in npass:
    n, q, ds = verdict_twomethods(C, j)
    assert len(ds) == 3 * j + M, ('span law', j)
    assert span(n ** 3) == 3 * j + M
print('span(n_j^3) = 3j+M for all %d passing j: VERIFIED' % len(npass))

# ---- 1.8 brief identities ----
print('\n562*(3^19+1) =', C * (3 ** 19 + 1), '== 653190945016:',
      C * (3 ** 19 + 1) == 653190945016)
print('562*(3^20+1) =', C * (3 ** 20 + 1), '== 1959572833924:',
      C * (3 ** 20 + 1) == 1959572833924)

# ---- 1.9 non-quietness of the products n_j themselves (all j = 1..24) ----
print('\nnon-quietness of n_j = 562*(3^j+1) for j = 1..24:')
print('  j : quiet(n_j)? first2(n_j)')
allnq = True
for j in range(1, 25):
    n, q, ds = verdict_twomethods(C, j)
    qn = quiet(n)
    allnq = allnq and (not qn)
    print('  %2d : %5s %5s' % (j, qn, first2(n)))
print('all 24 products non-quiet:', allnq)
print('(copies of 562 at 0 and j in n_j; disjoint iff j >= span(562) = 6; '
      'j = 1..5 checked directly above)')
