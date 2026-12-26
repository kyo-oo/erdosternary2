#!/usr/bin/env python3
# KE-08 Task 2: THE COMPARISON CLASS — falsifier absorption accounts.
# The four primitive non-quiet cores, their clean shift-product families
# (c*(3^j+1), j = T..T+5), the boundary j = T-1 receipt, two depth-2 members.
# For every entry: p = first2(m), n0, A = mult*n0^3, g = d_{p+1}(A), delta_A,
# survival (= None/quiet cube => infinity), the certified column-by-column
# source table over the interaction zone, window A-2/partner statistics,
# four-term identity + full digit-match receipts.
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KE-08')
from ke08_lib import *

CORES = [  # (c, sigma, M=span(cube), T=M+1 clean threshold)  [KC-04 section 3.6]
    (562, 0, 18, 19),
    (7489, 0, 25, 26),
    (61933, 0, 31, 32),
    (871070230939, 1, 77, 78),
]

def account(m, sigma, label, zone_extra=3, expect_quiet=True):
    """Full absorption account of member m on face sigma."""
    mult = 1 << (2 * sigma)
    p = first2_scan(m)
    assert p is not None and p >= 1
    n0 = m % POW3[p]
    w = (m - n0) // POW3[p]
    assert n0 % 3 == 1 and w % 3 == 2
    A = mult * n0 ** 3
    g = digit(A, p + 1)
    dA = first2_scan(A)
    cube = mult * m ** 3
    sp = span_le(cube)
    q = first2_scan(cube)          # None <=> fully absorbed (quiet cube)
    # certified ripple over the whole cube (small numbers)
    R = ripple(mult, n0, p, w, sp)
    # receipts:
    assert A + R['B'] * POW3[p + 1] + R['C'] * POW3[2 * p + 1] + R['D'] * POW3[3 * p] == cube, label
    assert n0 + w * POW3[p] == m
    digs = [r[7] for r in R['rows']]
    dc = digits_le(cube)
    assert digs[:len(dc)] == dc and all(t == 0 for t in digs[len(dc):]), label
    assert R['final_carry'] == 0, label
    assert dc == digits_le2(cube), label
    assert (not expect_quiet) or quiet_scan(cube)
    assert (not expect_quiet) or all(d <= 1 for d in dc)
    # window statistics
    A2win = [c for c in range(p + 1, 2 * p + 2) if digit(A, c) == 2]
    A2all = [c for c in range(len(digits_le(A))) if digit(A, c) == 2]
    rows = {r[0]: r for r in R['rows']}
    mech = {}
    strict = []
    for c in A2win:
        r = rows[c]
        partners = [r[2]] + ([r[3]] if c == 2 * p + 1 else []) + ([r[4]] if c == 3 * p else [])
        if 2 in partners:
            strict.append(c)
        mech[c] = dict(a=r[1], b=r[2], t=r[3], u=r[4], cin=r[5], S=r[6],
                       dig=r[7], cout=r[8],
                       partners=[x for x in partners if x],
                       verdict='annihilated' if r[7] != 2 else 'LETHAL')
        assert r[7] != 2, (label, c, 'window A-2 not annihilated')
    # delta_A inside window [p+1, 2p+1] (signature D containment)
    sigD = all(p + 1 <= c <= 2 * p + 1 for c in A2all)
    # certified table over the interaction zone [p+1, 3p+zone_extra]
    zmax = max(3 * p + zone_extra, 2 * p + 1)
    table = [R['rows'][k] for k in range(p + 1, min(zmax, sp - 1) + 1)]
    fulltable = [R['rows'][k] for k in range(0, sp)]
    return dict(label=label, m=m, sigma=sigma, p=p, n0=n0, g=g, dA=dA, q=q,
                survival='INF' if q is None else q - p - 1, span_cube=sp,
                A2win=A2win, A2all=A2all, strict=strict, mech=mech,
                sigD_containment=sigD, table=table, fulltable=fulltable, quiet=True,
                final_carry=R['final_carry'])

results = []
tables = {}
fulltables = {}
for (c, sigma, M, T) in CORES:
    r = account(c, sigma, 'core-%d-s%d' % (c, sigma))
    results.append(r)
    tables[r['label']] = r['table']
    fulltables[r['label']] = r['fulltable']
    print("CORE %d (sigma=%d): p=%d n0=%d g=%d dA=%s q=%s survival=%s span=%d A2win=%s strict=%s A2all=%s sigD=%s" %
          (c, sigma, r['p'], r['n0'], r['g'], r['dA'], r['q'], r['survival'], r['span_cube'],
           r['A2win'], r['strict'], r['A2all'], r['sigD_containment']))
    for cc in r['A2win']:
        mm = r['mech'][cc]
        print("   A-2 at col %d: a=%d b=%d t=%d u=%d cin=%d S=%d -> dig=%d cout=%d partners=%s [%s]" %
              (cc, mm['a'], mm['b'], mm['t'], mm['u'], mm['cin'], mm['S'], mm['dig'], mm['cout'],
               mm['partners'], mm['verdict']))
    # families j = T-1 (boundary receipt) and T..T+5
    for j in list(range(T, T + 6)) + [T - 1]:
        m2 = c * (POW3[j] + 1)
        r2 = account(m2, sigma, 'fam-%d-j%d-s%d' % (c, j, sigma),
                     expect_quiet=(j != T - 1))
        results.append(r2)
        tables[r2['label']] = r2['table']
        if j == T - 1:
            # boundary: dirty with exactly one 2 at column 3*(T-1) [KC-04 law F]
            assert r2['q'] == 3 * (T - 1), (r2['label'], r2['q'])
            # exactly one 2 in the whole cube:
            cube2 = (1 << (2 * sigma)) * m2 ** 3
            s2 = [k for k, t in enumerate(digits_le(cube2)) if t == 2]
            assert s2 == [3 * (T - 1)], (r2['label'], s2)
            print("  BOUNDARY j=%d: dirty, single 2 at col %d (law F: 3(T-1)) VERIFIED" % (j, r2['q']))
        else:
            assert r2['q'] is None
            # window rows identical to the core's (tiling inheritance)
            same = all(tables['core-%d-s%d' % (c, sigma)][i] == r2['table'][i]
                       for i in range(len(tables['core-%d-s%d' % (c, sigma)])))
            assert same, (r2['label'], 'window rows differ from core')
            assert r2['n0'] == r['n0'] and r2['g'] == r['g'] and r2['p'] == r['p']
            print("  fam j=%d: quiet cube (survival INF), window account identical to core, p/n0/g identical" % j)

# depth-2 members
for (c, sigma, T, j2, lab) in [(562, 0, 19, 76, 'd2-562'), (871070230939, 1, 78, 312, 'd2-871')]:
    m3 = c * (POW3[T] + 1) * (POW3[j2] + 1)
    r3 = account(m3, sigma, lab)
    results.append(r3)
    tables[lab] = r3['table']
    assert r3['q'] is None
    print("DEPTH-2 %s: quiet cube, span=%d, p=%d g=%d, window rows identical to core: %s" %
          (lab, r3['span_cube'], r3['p'], r3['g'],
           all(tables['core-%d-s%d' % (c, sigma)][i] == r3['table'][i]
               for i in range(len(tables['core-%d-s%d' % (c, sigma)])))))

# ---- the contrast statistics ----
alw = [r for r in results if r['q'] is None]      # clean (fully absorbed) members only
print("\n=== FALSIFIER CLASS SUMMARY (clean members only) ===")
tot2 = sum(len(r['A2win']) for r in alw)
strict2 = sum(len(r['strict']) for r in alw)
print("entries: %d | window A-2 columns: %d | strict b/t/u-2 partners: %d | annihilated: %d (100%%)" %
      (len(alw), tot2, strict2, tot2))
print("g values:", sorted(set(r['g'] for r in alw)), " (all nonzero: signature B)")
print("survivals:", sorted(set(str(r['survival']) for r in alw)))
print("sigD containment (all A-2s of prefix-cube inside [p+1,2p+1]):",
      all(r['sigD_containment'] for r in alw))
print("total entries processed (incl. 4 boundary receipts):", len(results))

# print one complete certified core account (562): every column of the cube
print("\n=== COMPLETE CERTIFIED ACCOUNT: 562^3 (F0 core, p=2, all 18 columns) ===")
print("  col |  a  b  t  u | cin |  S | dig cout | event")
ft = fulltables['core-562-s0']
for r in ft:
    k, a, b, t, u, cin, S, dig, cout = r
    ev = []
    if k == 3:
        ev.append('SEED on ground g=2: 2+2 -> (1,1)')
    elif k == 5:
        ev.append('C-term enters')
    elif k == 6:
        ev.append('D-term enters')
    if k in (4, 5) and b == 2:
        ev.append('seed-side 2 absorbed by carry')
    if dig == 2:
        ev.append('*** DEATH ***')
    print("  %4d |  %d  %d  %d  %d |  %d  | %2d |  %d   %d  | %s"
          % (k, a, b, t, u, cin, S, dig, cout, '; '.join(ev)))
print("(cube quiet, 0/18 columns in death cells)")

with open('ke08_fals.json', 'w') as f:
    json.dump(dict(results=[{k: v for k, v in r.items() if k not in ('mech', 'fulltable')}
                           for r in results],
                   mech={r['label']: r['mech'] for r in results},
                   tables={k: v for k, v in tables.items()},
                   fulltables={k: v for k, v in fulltables.items()}), f)
print("ALL CHECKS: PASS")
