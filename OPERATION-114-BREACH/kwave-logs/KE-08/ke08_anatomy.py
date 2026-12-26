#!/usr/bin/env python3
# KE-08 anatomy: full certified ripple tables for the deepest surviving powers.
# For the top C3 entries (by survival, plus selected interesting ones): the exact
# four-term ripple from column p+1 past the death column, with the big-int
# identity receipt A + B*3^{p+1} + C*3^{2p+1} + D*3^{3p} == mult*n^3 and the
# digit-match receipt against the actual cube digits (two extraction methods),
# plus cross-check against the light modular ripple used in the census.
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KE-08')
from ke08_lib import *

C = json.load(open('ke08_census.json'))
E = C['entries']
c3 = [e for e in E if e['channel'] == 'C3-postseed']
c3.sort(key=lambda e: (-e['survival'], e['v'], e['sigma']))
# selection: 12 deepest + the deepest sigma=0 + the deepest q + a 2+2-carry-death
# instance + an A-fully-quiet instance + a window-A2-rich instance + 6 spread samples
pick = []
def add(e):
    if e not in pick:
        pick.append(e)
for e in c3[:12]:
    add(e)
add(max(c3, key=lambda e: e['q']))
add(max((e for e in c3 if e['drow'] and e['drow'][1] == 2 and e['drow'][2] == 2),
        key=lambda e: e['survival']))
add(max((e for e in c3 if e['dA'] is None), key=lambda e: e['survival']))
add(max(c3, key=lambda e: len(e['A2win'])))
for e in c3[::len(c3) // 6][:6]:
    add(e)

out = {}
tables = {}
print("=== POWER FULL ANATOMY (certified four-term ripples) ===")
for e in pick:
    v, sigma, p = e['v'], e['sigma'], e['p']
    n = 1 << (2 * v)
    mult = 1 << (2 * sigma)
    n0 = n % POW3[p]
    w = (n - n0) // POW3[p]
    cube = mult * n ** 3
    q = e['q']
    L = max(q + 4, 3 * p + 6)
    R = ripple(mult, n0, p, w, L)
    # identity receipt
    assert R['A'] + R['B'] * POW3[p + 1] + R['C'] * POW3[2 * p + 1] + \
           R['D'] * POW3[3 * p] == cube
    # digit-match receipt (cube digits, two methods)
    dc = digits_le(cube)
    for r in R['rows']:
        if r[0] < len(dc):
            assert r[7] == dc[r[0]]
    assert dc == digits_le2(cube)
    # cross-check vs the light modular ripple of the census
    light = window_ripple_mod4(v, sigma, p, n0, L)
    assert [tuple(x) for x in light] == [tuple(r) for r in R['rows'] if r[0] >= p + 1]
    # death row receipt
    if q is not None and q <= L:
        dr = R['rows'][q - 0] if q <= L else None
        assert dr[7] == 2
    tables['v%d-s%d' % (v, sigma)] = [list(r) for r in R['rows'] if r[0] >= p + 1]
    out['v%d-s%d' % (v, sigma)] = dict(v=v, sigma=sigma, p=p, g=e['g'], dA=e['dA'],
                                      q=q, survival=e['survival'],
                                      A2win=e['A2win'], strict=e['strict'],
                                      span=e['span_cube'])
    print("\n--- v=%d sigma=%d: p=%d g=%d delta_A=%s q=%s survival=%s span(cube)=%d ---"
          % (v, sigma, p, e['g'], e['dA'], q, e['survival'], e['span_cube']))
    print("  col |  a  b  t  u | cin |  S | dig cout | event")
    for r in R['rows']:
        if r[0] < p + 1:
            continue
        k, a, b, t, u, cin, S, dig, cout = r
        ev = []
        if k == p + 1:
            ev.append('SEED (b enters, ground g=%d)' % e['g'])
        if a == 2:
            ev.append('A-2 ground')
            if b == 2:
                ev.append('2+2 pair')
        if b == 2 and a != 2:
            ev.append('seed-side 2')
        if t and k == 2 * p + 1:
            ev.append('C-term enters')
        if u and k == 3 * p:
            ev.append('D-term enters')
        if dig == 2:
            ev.append('*** DEATH ***')
        if cin == 2:
            ev.append('double carry')
        print("  %4d |  %d  %d  %d  %d |  %d  | %2d |  %d   %d  | %s"
              % (k, a, b, t, u, cin, S, dig, cout, '; '.join(ev)))
        if q is not None and k >= q + 2:
            break

with open('ke08_anatomy.json', 'w') as f:
    json.dump(dict(entries=out, tables=tables), f)
print("\nentries certified: %d ; ALL CHECKS: PASS" % len(tables))
