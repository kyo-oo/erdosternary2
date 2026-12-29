# v25_anatomy.py — full absorption anatomy of the four non-quiet cores (signature items A-G data).
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V21')
from v21_core import *
from sympy import factorint

t0 = time.time()

def full_walk(X, eps):
    """Walk the entire face 4^eps*X^3 column by column. Return events + table."""
    s = m2_split(X, eps)
    p = s['p']
    dA = digits3(s['A']); dB = digits3(s['B']); dC = digits3(s['C']); dD = digits3(s['D'])
    lenA, lenB, lenC, lenD = len(dA), len(dB), len(dC), len(dD)
    top = max(lenA, p + 1 + lenB, 2 * p + 1 + lenC, 3 * p + lenD)
    rows = []
    kappa = 0
    for j in range(top + 3):
        g = dA[j] if j < lenA else 0
        if j >= p + 1:
            i = j - (p + 1)
            g += dB[i] if i < lenB else 0
        if j >= 2 * p + 1:
            i = j - (2 * p + 1)
            g += dC[i] if i < lenC else 0
        if j >= 3 * p:
            i = j - 3 * p
            g += dD[i] if i < lenD else 0
        t = g + kappa
        o = t % 3; kap_next = t // 3
        rows.append(dict(j=j, g=g, kin=kappa, t=t, o=o, kout=kap_next,
                         dA=dA[j] if j < lenA else 0,
                         dB=dB[j-p-1] if p+1 <= j < p+1+lenB else 0,
                         dC=dC[j-2*p-1] if 2*p+1 <= j < 2*p+1+lenC else 0,
                         dD=dD[j-3*p] if 3*p <= j < 3*p+lenD else 0))
        kappa = kap_next
    return s, rows

def events_summary(rows, p):
    launches, terminations, coll22, coll_big, exits = [], [], [], [], []
    quiet_all = all(r['o'] in (0, 1) for r in rows)
    for i in range(len(rows) - 1):
        r, r2 = rows[i], rows[i + 1]
        if r['kin'] == 0 and r['kout'] >= 1: launches.append(r['j'])
        if r['kin'] >= 1 and r['kout'] == 0: terminations.append(r['j'])
        if r['g'] == 2 and r['kin'] == 1 and r['t'] == 3: coll22.append(r['j'])
        if r['g'] + r['kin'] >= 4 and r['kout'] >= 2: coll_big.append((r['j'], r['g'], r['kin']))
    return dict(quiet_all=quiet_all, launches=launches, terminations=terminations,
                coll22=coll22, coll_big=coll_big)

print("=== CORE ANATOMY (the absorption signature, items A-G) ===")
for (c, eps) in CORES:
    s, rows = full_walk(c, eps)
    p, q, a, n = s['p'], s['q'], s['a'], s['n']
    mu = sum(1 for dg in digits3(c) if dg == 2)
    ones_c = sum(1 for dg in digits3(c) if dg == 1)
    face = (4 ** eps) * c ** 3
    ones_f = sum(1 for dg in digits3(face) if dg == 1)
    ev = events_summary(rows, p)
    fac = factorint(c)
    print(f"\n--- core c={c} eps={eps} ---")
    print(f"factorization: {fac}")
    print(f"p={p} q={q}={digits3(q)}_3 a={a} n={n} (n mod 3 = {n%3})")
    print(f"mu=#2digits(c)={mu}  #1digits(c)={ones_c}  #1digits(face)={ones_f}  parity invariant #1(f)===#1(c) mod 2: {ones_f%2==ones_c%2}")
    print(f"face quiet (full): {ev['quiet_all']}  span(face)={span3(face)}")
    print(f"item (A): q quiet unit: {quiet(q) and q%3==1}; odd prime: {any(pr!=2 for pr in fac)}")
    gA1 = [r for r in rows if r['j'] == p + 1][0]
    print(f"item (B): ground at p+1: d_(p+1)(A)={gA1['dA']} (need !=0), t={gA1['t']} -> o={gA1['o']} kout={gA1['kout']}")
    g3p = [r for r in rows if r['j'] == 3 * p]
    g3p1 = [r for r in rows if r['j'] == 3 * p + 1]
    if g3p: print(f"anchor 3p: G={g3p[0]['g']} (B:{g3p[0]['dB']} C:{g3p[0]['dC']} D:{g3p[0]['dD']}) kappa_in={g3p[0]['kin']} -> o={g3p[0]['o']}")
    if g3p1: print(f"anchor 3p+1: G={g3p1[0]['g']} (B:{g3p1[0]['dB']} C:{g3p1[0]['dC']} D:{g3p1[0]['dD']}) kappa_in={g3p1[0]['kin']} -> o={g3p1[0]['o']}")
    print(f"item (C/D): launches at {ev['launches'][:12]}{'...' if len(ev['launches'])>12 else ''} (total {len(ev['launches'])})")
    print(f"   terminations at {ev['terminations'][:12]} (total {len(ev['terminations'])})")
    print(f"   2+2 annihilations (G=2,k=1,t=3) at {ev['coll22']} in-window[p+1,2p+1]: {[j for j in ev['coll22'] if p+1<=j<=2*p+1]}")
    print(f"   big collisions (kout>=2): {ev['coll_big'][:8]} (total {len(ev['coll_big'])})")
    # parity of launches vs terminations
    print(f"   #launches={len(ev['launches'])} #terminations={len(ev['terminations'])} #coll22={len(ev['coll22'])} mu={mu}")
print(f"\n[{time.time()-t0:.1f}s]")
