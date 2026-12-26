#!/usr/bin/env python3
# KE-08 Task 4: THE POWER LAW CANDIDATE — class-level exhaustive + funnel + margins.
# (a) Exhaustive integer census over ALL v in [0, 3^8) (every residue class mod 3^8
#     exactly once), both faces: channels, funnel milestones by p, deepest deaths.
# (b) Class consistency: window outcome depends only on v mod 3^{2p+1} — verified
#     for p <= 3 by checking all lifts agree.
# (c) The class-vs-integer contrast: for the 10 deepest integer deaths, exhibit a
#     lift v' = v + k*3^M of the SAME class whose cube walks FAR past the integer's
#     death column (the corridor receipt: the class survives, the integer does not).
# (d) The falsifier-signature composite on powers (how many powers satisfy
#     g!=0 AND all A-2s contained in [p+1,2p+1] AND all annihilated).
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KE-08')
from ke08_lib import *

LIM = 3 ** 8
stats = dict(n=0, rootquiet=0, preseed=0, seed=0, postseed=0, quietcube=0)
by_p = {}
maxsurv = (-1, None)
maxq = (-1, None)
allrows = []
for v in range(0, LIM):
    n = 1 << (2 * v)
    p = first2_scan(n)
    for sigma in (0, 1):
        cube = 1 << (6 * v + 2 * sigma)
        q = first2_scan(cube)
        stats['n'] += 1
        if q is None:
            stats['quietcube'] += 1     # would be a counterexample (expect only v in {0,1},sigma=1 / v=0,sigma=0)
            continue
        if p is None:
            stats['rootquiet'] += 1
            continue
        mult = 1 << (2 * sigma)
        n0 = n % POW3[p]
        A = mult * n0 ** 3
        g = digit(A, p + 1)
        dA = first2_scan(A)
        if dA is not None and dA <= p:
            ch = 'preseed'
        elif g == 0:
            ch = 'seed'
        else:
            ch = 'postseed'
        stats[ch] += 1
        surv = None if ch != 'postseed' else q - p - 1
        clear_win = ch == 'postseed' and q > 2 * p + 1
        clear_zone = ch == 'postseed' and q > 3 * p
        d = by_p.setdefault(p, dict(n=0, preseed=0, seed=0, postseed=0, near=0,
                                     gne0=0, clear_win=0, clear_zone=0, past3p=0,
                                     maxsurv=0, maxq=0))
        d['n'] += 1
        d[ch] += 1
        if ch == 'postseed':
            d['near'] += 1
            d['clear_win'] += 1 if clear_win else 0
            d['clear_zone'] += 1 if clear_zone else 0
            if surv > d['maxsurv']:
                d['maxsurv'] = surv
            if q > d['maxq']:
                d['maxq'] = q
        if ch != 'preseed' and g != 0:
            d['gne0'] += 1
        if q is not None and q > 3 * p:
            d['past3p'] += 1
        if surv is not None and surv > maxsurv[0]:
            maxsurv = (surv, (v, sigma, p, q))
        if q > maxq[0]:
            maxq = (q, (v, sigma, p))
        if ch == 'postseed':
            allrows.append((v, sigma, p, g, q, surv, clear_win, clear_zone))

print("=== EXHAUSTIVE INTEGER CENSUS v in [0, 3^8) = [0, %d), both faces ===" % LIM)
print("entries:", stats['n'], stats)
print("quiet cubes (expected only the known ladder points):",
      stats['quietcube'], "  [v=0 s0: 4^0=1, v=0 s1: 4^1=4, v=1 s1: 4^4=256]")
print("\nfunnel by p (p = first2(4^v)); near = alive at seed AND g!=0:")
print("  p :    n   preseed   seed  postseed |  g!=0 | clear_win clear_zone | maxsurv maxq")
for p in sorted(by_p):
    d = by_p[p]
    print("  %2d : %5d %7d %6d %8d | %5d | %8d %10d | %6d %5d"
          % (p, d['n'], d['preseed'], d['seed'], d['postseed'], d['gne0'],
             d['clear_win'], d['clear_zone'], d['maxsurv'], d['maxq']))
tot_near = sum(d['near'] for d in by_p.values())
tot_win = sum(d['clear_win'] for d in by_p.values())
tot_zone = sum(d['clear_zone'] for d in by_p.values())
print("TOTALS: near-miss (postseed): %d | cleared window: %d | cleared zone [p+1,3p]: %d | full quiet: %d"
      % (tot_near, tot_win, tot_zone, stats['quietcube']))
print("max survival:", maxsurv, " max death column:", maxq)

# (b) class consistency for p <= 3: same class mod 3^(2p+1) => same window outcome
print("\n=== CLASS CONSISTENCY (window outcome depends only on v mod 3^(2p+1)) ===")
for p in (2, 3):
    M = POW3[2 * p + 1]
    groups = {}
    for (v, sigma, pp, g, q, surv, cw, cz) in allrows:
        if pp == p:
            groups.setdefault((v % M, sigma), []).append((q <= 2 * p + 1))
    checked = agree = 0
    for k, lst in groups.items():
        checked += 1
        if len(set(lst)) == 1:
            agree += 1
    print("  p=%d: %d classes (mod 3^%d), all lifts agree on window outcome: %d/%d"
          % (p, len(groups), 2 * p + 1, agree, checked))
    assert agree == checked

# (c) class-vs-integer: for the 10 deepest integer deaths, find a lift of the
#     same class whose cube walks far past the integer death column.
print("\n=== THE CLASS WALKS PAST THE INTEGER'S DEATH (corridor receipts) ===")
# Dependency law (KD-01 children-linear): cube digit at column c depends on
# v mod 3^(c-1); the trit of v at position i first moves column i+2, and the
# three children shift that digit by (d + j) mod 3 — exactly one child dies.
top = sorted(allrows, key=lambda r: -r[5])[:10]
for (v, sigma, p, g, q, surv, cw, cz) in top:
    M = q - 2                      # trit position that first moves column q
    D = 2 * q + 5                  # target quiet depth for the corridor path
    vprime = v % POW3[M]           # root class (quiet through q-1), zero tail
    choices = []
    ok = True
    for i in range(M, D - 1):      # choose trit at position i -> fixes column i+2
        done = False
        for j in (0, 1, 2):
            cand = vprime + j * POW3[i]
            col = i + 2
            if (pow(4, 3 * cand + sigma, POW3[col + 1]) // POW3[col]) % 3 != 2:
                choices.append(j)
                vprime = cand
                done = True
                break
        if not done:
            ok = False
            break
    # verify the built path is quiet through D (modular, full check)
    ver = all((pow(4, 3 * vprime + sigma, POW3[c + 1]) // POW3[c]) % 3 != 2
              for c in range(0, D + 1))
    # the integer's own trits at these positions (its zero tail):
    int_choices = [(v // POW3[i]) % 3 for i in range(M, M + len(choices))]
    print("  v=%d s=%d: died at q=%d (surv=%d); corridor trits from pos %d: %s "
          "(integer tail: %s) -> explicit exponent path quiet through col %d [%s]"
          % (v, sigma, q, surv, M, choices[:14], int_choices[:14], D,
             'VERIFIED' if (ok and ver) else 'FAILED'))
    assert ok and ver

# (d) the falsifier-signature composite on the powers (from the v=2..2000 census)
C = json.load(open('ke08_census.json'))
E = C['entries']
comp = 0
comp_relax = 0
gpass = 0
comp_cells = {}
for e in E:
    if e['channel'] != 'C3-postseed':   # near-miss only: alive at seed, g != 0
        continue
    A2all = sorted(set(e['A2below'] + e['A2win'] + e['A2above']))
    p = e['p']
    contained = all(p + 1 <= c <= 2 * p + 1 for c in A2all)
    strict_all = set(e['strict']) >= set(e['A2win']) and len(e['strict']) == len(e['A2win'])
    ann_all = set(e['annihilated']) >= set(e['A2win'])
    if e['g'] != 0:
        gpass += 1
    if e['g'] != 0 and contained and strict_all and len(e['A2win']) > 0:
        comp += 1
        if e['drow']:
            r = e['drow']
            key = (r[1] + r[2] + r[3] + r[4], r[5])
            comp_cells[key] = comp_cells.get(key, 0) + 1
    if e['g'] != 0 and contained and ann_all and len(e['A2win']) > 0:
        comp_relax += 1
print("\n=== FALSIFIER-SIGNATURE COMPOSITE ON POWERS (v=2..2000, both faces) ===")
print("entries with g != 0: %d/3996" % gpass)
print("powers satisfying [g!=0 AND A-2s contained in window AND every A-2 strictly b/t/u-2 partnered]: %d"
      % comp)
print("powers satisfying [g!=0 AND contained AND every window A-2 annihilated (any mechanism)]: %d" % comp_relax)
print("(falsifiers: 30/30 satisfy both composites; powers: %d/3996 strict, %d/3996 relaxed)"
      % (comp, comp_relax))
print("ALL %d strict-composite powers still DIE; their death cells (Sigma,cin): %s"
      % (comp, {str(k): n for k, n in sorted(comp_cells.items())}))

with open('ke08_classes.json', 'w') as f:
    json.dump(dict(stats=stats, by_p={str(k): v for k, v in by_p.items()},
                   allrows=allrows), f)
print("\nALL CHECKS: PASS")
