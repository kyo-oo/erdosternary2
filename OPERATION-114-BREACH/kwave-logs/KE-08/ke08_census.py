#!/usr/bin/env python3
# KE-08 Task 1: THE POWER CENSUS — v = 2..2000, both faces (sigma in {0,1}).
# For n = 4^v: p = first2(n), n0 = 4^v mod 3^p, ground g = d_{p+1}(4^sigma * n0^3),
# delta_A = first2(A) (prefix-cube's own first 2), q = first2(4^{3v+sigma}) (cube's
# death column; None = quiet cube), channels:
#   C0 root-quiet (v=4), C1 pre-seed death (delta_A <= p), C2 seed death (g=0),
#   C3 post-seed survival (g != 0, delta_A > p) with survival = q - p - 1, C4 quiet cube.
# Plus the window [p+1,2p+1] A-2 / strict-partner / annihilation statistics and the
# C3 death-column source decomposition.  Every load-bearing number verified by a
# second method (modular digit receipts).
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KE-08')
from ke08_lib import *

VMAX = 2000
entries = []
receipts = dict(gtl=0, digitagree=0, pmod=0, qmod=0, wseed=0, n0unit=0)

for v in range(2, VMAX + 1):
    n = 1 << (2 * v)
    # root p, method 1 (big-int early scan)
    p = first2_scan(n)
    if p is not None:
        # method 2: modular digits 0..p of 4^v must match method 1's scan and show 2 at p
        dg = []
        X = n
        while len(dg) <= p:
            dg.append(X % 3)
            X //= 3
        assert verify_digits_pow(4, v, dg), (v, 'root digit receipt failed')
        assert dg[p] == 2 and all(t <= 1 for t in dg[:p])
        receipts['pmod'] += 1
    for sigma in (0, 1):
        mult = 1 << (2 * sigma)
        cube = 1 << (6 * v + 2 * sigma)
        # cube death column q, method 1
        q = first2_scan(cube)
        if p is None:
            # root quiet (expect only v = 4): no seed; record the cube verdict
            entries.append(dict(v=v, sigma=sigma, channel='C0-rootquiet', p=None,
                                q=q, survival=None))
            continue
        n0 = n % POW3[p]
        assert n0 % 3 == 1 and (n // POW3[p]) % 3 == 2
        receipts['n0unit'] += 1
        A = mult * n0 ** 3
        g = digit(A, p + 1)
        dA = first2_scan(A)
        # GTL receipts: digits 0..p agree cube/A; E = (g+2) mod 3 exactly
        assert cube % POW3[p + 1] == A % POW3[p + 1]
        receipts['digitagree'] += 1
        E = digit(cube, p + 1)
        assert E == (g + 2) % 3
        receipts['gtl'] += 1
        # second-method receipt for the cube's digits 0..min(q, 80)
        dq = []
        X = cube
        while len(dq) <= min(q if q is not None else 80, 80):
            dq.append(X % 3)
            X //= 3
        assert verify_digits_pow(4, 3 * v + sigma, dq)
        receipts['qmod'] += 1

        if dA is not None and dA <= p:
            channel = 'C1-preseed'
            assert q == dA
            survival = None
        elif g == 0:
            channel = 'C2-seed'
            assert q == p + 1
            survival = None
        else:
            channel = 'C3-postseed'
            assert q is None or q >= p + 2
            survival = None if q is None else q - p - 1

        # ---- window analysis (structural, independent of the death column) ----
        A2win = [c for c in range(p + 1, 2 * p + 2) if digit(A, c) == 2]
        A2below = [c for c in range(0, p) if digit(A, c) == 2]
        A2above = [c for c in range(2 * p + 2, span_le(A)) if digit(A, c) == 2]
        # ripple through the window (exact cube digits, whether or not dead before)
        wrows = window_ripple_mod4(v, sigma, p, n0, 2 * p + 1)
        # structural b-digits at the A-2 columns
        strict = []
        annihilated = []
        for c in A2win:
            row = next(r for r in wrows if r[0] == c)
            partners = [row[2]] + ([row[3]] if c == 2 * p + 1 else []) \
                       + ([row[4]] if c == 3 * p else [])
            if 2 in partners:
                strict.append(c)
            if row[7] != 2:
                annihilated.append(c)
        # death row decomposition for C3 (and the death column if in window)
        drow = None
        if channel == 'C3-postseed' and q is not None:
            drows = window_ripple_mod4(v, sigma, p, n0, q)
            drow = drows[-1]
            assert drow[7] == 2 and drow[6] % 3 == 2
        entries.append(dict(v=v, sigma=sigma, channel=channel, p=p, n0=n0,
                            g=g, dA=dA, q=q, survival=survival, span_cube=span_pow2(6 * v + 2 * sigma),
                            A2win=A2win, A2below=A2below, A2above=A2above,
                            strict=strict, annihilated=annihilated,
                            drow=list(drow) if drow else None))

# ---------------- statistics ----------------
def sel(f):
    return [e for e in entries if f(e)]

out = dict(VMAX=VMAX, receipts=receipts)
tot = len(entries)
for name, sub in [('all', entries),
                  ('s0', sel(lambda e: e['sigma'] == 0)),
                  ('s1', sel(lambda e: e['sigma'] == 1))]:
    ch = {}
    for e in sub:
        ch[e['channel']] = ch.get(e['channel'], 0) + 1
    gne0 = len([e for e in sub if e['channel'] != 'C0-rootquiet' and e['g'] != 0])
    defined = len([e for e in sub if e['channel'] != 'C0-rootquiet'])
    near = [e for e in sub if e['channel'] == 'C3-postseed']
    out[name] = dict(n=len(sub), channels=ch, P_g_neq0=[gne0, defined],
                     P_g_neq0_frac="near-miss set = g!=0 AND delta_A>p",
                     n_near=len(near))
# survival distribution given C3
c3 = sel(lambda e: e['channel'] == 'C3-postseed')
survs = sorted([e['survival'] for e in c3])
hist = {}
for s in survs:
    hist[s] = hist.get(s, 0) + 1
out['survival_hist'] = hist
out['survival_max'] = max(survs) if survs else None
# v mod 3 breakdown of g
gm = {}
for e in sel(lambda e: e['channel'] != 'C0-rootquiet'):
    k = (e['v'] % 3, e['g'])
    gm[k] = gm.get(k, 0) + 1
out['g_by_vmod3'] = {str(k): c for k, c in sorted(gm.items())}
# window statistics (structural): powers
allw = sel(lambda e: e['channel'] != 'C0-rootquiet')
A2tot = sum(len(e['A2win']) for e in allw)
stricttot = sum(len(e['strict']) for e in allw)
anntot = sum(len(e['annihilated']) for e in allw)
out['window_powers_all'] = dict(entries=len(allw), A2_total=A2tot,
                                strict_b2_total=stricttot, annihilated_total=anntot,
                                entries_with_A2=len([e for e in allw if e['A2win']]),
                                entries_with_strict=len([e for e in allw if e['strict']]))
c3w = c3
out['window_powers_C3'] = dict(entries=len(c3w),
    A2_total=sum(len(e['A2win']) for e in c3w),
    strict_b2_total=sum(len(e['strict']) for e in c3w),
    annihilated_total=sum(len(e['annihilated']) for e in c3w))
# deaths inside vs beyond the interaction window
inwin = [e for e in c3 if e['q'] is not None and e['q'] <= 2 * e['p'] + 1]
beyond = [e for e in c3 if e['q'] is not None and e['q'] > 2 * e['p'] + 1]
out['window_clear_C3'] = dict(died_in_window=len(inwin), cleared_window=len(beyond),
                               margins={str(e['v']) + '/' + str(e['sigma']):
                                        2 * e['p'] + 1 - e['q'] for e in beyond})
# death-cell taxonomy for C3 (Sigma, cin, a, b, t, u)
tax = {}
for e in c3:
    if e['drow']:
        k = death_cell(tuple(e['drow']))
        tax[str(k)] = tax.get(str(k), 0) + 1
out['death_taxonomy_C3'] = tax
# seed channel taxonomy (uniform): (0 + 2 + 0), and preseed (a=2 lone)
out['death_cell_C2'] = 'Sigma=2,cin=0 (a=0,b=2): seed lands on dead ground'
out['death_cell_C1'] = 'Sigma=2,cin=0 (a=2,lone): prefix-cube own 2 at delta_A<=p'
# A 2-position census of the prefix cube A
pos = dict(below=sum(len(e['A2below']) for e in allw),
           inwin=A2tot,
           above=sum(len(e['A2above']) for e in allw))
out['A2_position_powers'] = pos
# p distribution
pdist = {}
for e in allw:
    pdist[e['p']] = pdist.get(e['p'], 0) + 1
out['p_dist'] = pdist

with open('/home/z/breach-reports/K-work/KE-08/ke08_census.json', 'w') as f:
    json.dump(dict(stats=out, entries=entries), f)

print("=== KE-08 POWER CENSUS v=2..%d, both faces ===" % VMAX)
print("entries:", tot, " receipts:", receipts)
for name in ('all', 's0', 's1'):
    print(name, out[name])
print("survival hist (C3):", hist)
print("survival max:", out['survival_max'])
print("g by v mod 3:", out['g_by_vmod3'])
print("window powers (all):", out['window_powers_all'])
print("window powers (C3):", out['window_powers_C3'])
print("window clear (C3):", out['window_clear_C3'])
print("death taxonomy C3:", tax)
print("A2 positions (powers):", pos)
print("p dist:", pdist)
top = sorted(c3, key=lambda e: -e['survival'])[:12]
print("deepest C3 entries:")
for e in top:
    print("  v=%d sigma=%d p=%d g=%d dA=%s q=%s surv=%s A2win=%s strict=%s annih=%s" %
          (e['v'], e['sigma'], e['p'], e['g'], e['dA'], e['q'], e['survival'],
           e['A2win'], e['strict'], e['annihilated']))
print("ALL CHECKS: PASS")
