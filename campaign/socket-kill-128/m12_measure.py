# M12 — interpolation determinant measurement (D6b v2, Operation SK-128) — v2
import math
from fractions import Fraction
from math import comb, factorial

PREC = 40; M3 = 3**PREC
def inv(a, m=M3): return pow(a, -1, m)

# ---- u* ladder (DOSSIER §1) ----
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * inv(k2) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 3**20 == 235352482, "u* receipt FAILED"

# exp receipt: exp(3u*) = 4 mod 3^40 (needs v3i -> below)


def v3i(x):
    if x == 0: return 10**9
    x = abs(x); v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def log3(x):
    if isinstance(x, Fraction):
        return (math.log(abs(x.numerator)) - math.log(x.denominator)) / math.log(3)
    return math.log(abs(x)) / math.log(3)
def digits3(x, w): return [(x // 3**i) % 3 for i in range(w)]
def is_clean(x, w): return all(d in (0, 1) for d in digits3(x, w))

s = 1 % M3
for kk in range(1, 160):
    e = v3i(factorial(kk)); q = factorial(kk) // 3**e   # k! = 3^e q
    t = pow(ustar, kk, M3) * pow(3, kk - e, M3) % M3 * inv(q) % M3  # 3^{k-e} u*^k / q
    s = (s + t) % M3
print("receipt exp(3u*) mod 3^40 == 4:", s == 4 % M3)

def det_int(M):
    M = [row[:] for row in M]; n = len(M)
    if n == 0: return 1
    sign = 1; prev = 1
    for i in range(n-1):
        if M[i][i] == 0:
            for r in range(i+1, n):
                if M[r][i] != 0: M[i], M[r] = M[r], M[i]; sign = -sign; break
            else: return 0
        for r in range(i+1, n):
            for c in range(i+1, n):
                M[r][c] = (M[r][c]*M[i][i] - M[r][i]*M[i][c]) // prev
        prev = M[i][i]
    return sign * M[n-1][n-1]

def legpolys(n):
    return [[((-1)**(m-kk)) * comb(m, kk) * comb(m+kk, kk) for kk in range(m+1)] for m in range(n)]
def peval(cs, x):
    s = 0; p = 1
    for c in cs: s += c*p; p *= x
    return s

def measure(pts):
    """distinct integer points; VdM / integer-shifted-Legendre / Nesterenko-normalized."""
    n = len(pts); assert len(set(pts)) == n
    Lp = legpolys(n)
    DV = det_int([[pts[v]**m for m in range(n)] for v in range(n)])
    DL = det_int([[peval(Lp[m], pts[v]) for m in range(n)] for v in range(n)])
    pl = 1
    for m in range(n): pl *= comb(2*m, m)
    assert DL == DV * pl
    den = 1
    for m in range(n): den *= factorial(m)
    v3den = sum(v3i(factorial(m)) for m in range(n))
    r = {}
    r['n'] = n
    r['v3V'] = v3i(DV); r['logV'] = log3(DV); r['sepV'] = r['v3V']-r['logV']
    r['v3L'] = v3i(DL); r['logL'] = log3(DL); r['sepL'] = r['v3L']-r['logL']
    r['v3N'] = v3i(DL)-v3den; r['logN'] = log3(Fraction(DL, den)); r['sepN'] = r['v3N']-r['logN']
    # Nesterenko directly on VdM: Delta_V / prod m!  (rational; honest iff Padé surplus restores divisibility)
    r['v3NF'] = r['v3V']-v3den; r['logNF'] = log3(Fraction(DV, den)); r['sepNF'] = r['v3NF']-r['logNF']
    return r

def conf_det(levels):
    """confluent (Hermite) Vandermonde for nested truncations with repeats.
       det[(d/dx)^t x^m |_{x_i}] = prod_{i<j}(x_j-x_i)^{mu_i mu_j} * prod_i prod_{t<mu_i} t!"""
    order = []; mu = {}
    for x in levels:
        if x not in mu: mu[x] = 0; order.append(x)
        mu[x] += 1
    D = 1
    for i in range(len(order)):
        for j in range(i+1, len(order)):
            D *= (order[j]-order[i])**(mu[order[i]]*mu[order[j]])
    for x in order:
        for t in range(mu[x]): D *= factorial(t)
    return D, order, mu

def conf_matrix(levels):
    seen = {}; rows = []; n = len(levels)
    for x in levels:
        t = seen.get(x, 0); seen[x] = t+1
        rows.append([(0 if m < t else math.prod(m-s for s in range(t)) * x**(m-t)) for m in range(n)])
    return rows

# receipt for confluent formula
import random
random.seed(1)
for trial in [[2,2,5],[1,1,1,7],[0,3,3,10,10,10,2]]:
    assert det_int(conf_matrix(trial)) == conf_det(trial)[0], trial
print("receipt confluent formula (3 cases incl. mu=3): OK")

def row(tag, r):
    print(f"  {tag:14s} n={r['n']} | VdM: v3={r['v3V']:4d} log3={r['logV']:8.2f} sep={r['sepV']:8.2f} | "
          f"NestVdM: v3={r['v3NF']:4d} log3={r['logNF']:8.2f} sep={r['sepNF']:8.2f} | "
          f"Leg: v3={r['v3L']:4d} log3={r['logL']:8.2f} sep={r['sepL']:8.2f} | "
          f"NestLeg: v3={r['v3N']:4d} log3={r['logN']:8.2f} sep={r['sepN']:8.2f}")

CHAMPS = [2037, 5215]
store = {}
for j in CHAMPS:
    cw = 0
    while cw < 30 and is_clean((j*ustar) % 3**(cw+1), cw+1): cw += 1
    dg = digits3((j*ustar) % 3**30, 30)
    print(f"\n### champion j={j}: clean to level {cw}; digits[0..9] = {''.join(map(str, dg[:10]))}")
    print(f"    zero digits at levels (0-based pos) {[i for i in range(10) if dg[i]==0]}  -> literal grid collapses there")
    print(f"    w | literal collapses? | CONFLUENT v3/log3/sep | DISTINCT grid (VdM|Leg|Nest)")
    for w in range(2, 9):
        levels = [(j*ustar) % 3**v for v in range(1, w+1)]
        Dc, order, mu = conf_det(levels)
        sc = v3i(Dc) - log3(Dc)
        pts = order
        r = measure(pts)
        store[(j,'pade',w)] = (r, sc, len(levels)-len(pts))
        print(f"  w={w} n_lit={len(levels)} n_dist={len(pts)} mu={sorted(mu.values(),reverse=True)} | "
              f"CONF v3={v3i(Dc):3d} log3={log3(Dc):8.2f} sep={sc:7.2f}")
        row("    distinct", r)

for j in CHAMPS:
    print(f"\n### EXP FACE j={j}: points 4^j mod 3^v; v3(4^j-1)={v3i(pow(4,j,3**30)-1)} (=2+v3(j)={2+v3i(j)})")
    for w in range(2, 9):
        levels = [pow(4, j, 3**v) for v in range(1, w+1)]
        Dc, order, mu = conf_det(levels)
        sc = v3i(Dc) - log3(Dc)
        r = measure(order)
        store[(j,'exp',w)] = (r, sc, len(levels)-len(order))
        print(f"  w={w} n_lit={len(levels)} n_dist={len(order)} mu={sorted(mu.values(),reverse=True)} | "
              f"CONF v3={v3i(Dc):3d} log3={log3(Dc):8.2f} sep={sc:7.2f}")
        row("    distinct", r)

# ---- riders ----
ms = [1, -1, 5, -5, 7, -7]
inv2u = inv((2*ustar) % M3)
pi = {m: (m*inv2u) % M3 for m in ms}
print("\n### RIDERS pi_a = m/(2u*): digits[0..11] and clean check")
for m in ms:
    d = digits3(pi[m], 12)
    print(f"  m={m:3d}: {''.join(map(str,d))}  clean? {all(x in (0,1) for x in d)}")
S = 0
print("pairwise v3(pi_a-pi_b) = v3(m_a-m_b) receipts:")
for a in range(6):
    for b in range(a+1, 6):
        va = v3i((pi[ms[a]]-pi[ms[b]]) % M3); vm = v3i(ms[a]-ms[b]); S += vm
        assert va == vm
print("  ALL 15 OK; sum =", S, "(= predicted k-invariant v3(Delta_VdM))")
print("  per-pair log3|x_a-x_b| at k=10:", [round(log3((pi[ms[b]]-pi[ms[a]]) % 3**10),2) for a in range(6) for b in range(a+1,6)])
rider = {}
for kk in range(4, 11):
    pts = [pi[m] % 3**kk for m in ms]
    r = measure(pts)
    rider[kk] = r
    row(f"k={kk}", r)

# ---- fits ----
def polyfit(xs, ys, deg):
    A = [[x**p for p in range(deg+1)] for x in xs]; n = deg+1
    N = [[sum(A[i][r]*A[i][c] for i in range(len(A))) for c in range(n)] for r in range(n)]
    b = [sum(A[i][r]*ys[i] for i in range(len(A))) for r in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda rr: abs(N[rr][i])); N[i], N[p] = N[p], N[i]; b[i], b[p] = b[p], b[i]
        for rr in range(i+1, n):
            f = N[rr][i]/N[i][i]
            for c in range(i, n): N[rr][c] -= f*N[i][c]
            b[rr] -= f*b[i]
    coef = [0]*n
    for i in reversed(range(n)):
        coef[i] = (b[i] - sum(N[i][c]*coef[c] for c in range(i+1, n)))/N[i][i]
    return coef

print("\n### FITS (clean constants)")
print("rider flat grid: sepV(k) linear fit:")
c = polyfit(list(range(4,11)), [rider[kk]['sepV'] for kk in range(4,11)], 1)
print(f"  sepV(k) = {c[1]:.3f}*k {c[0]:+.3f}   -> per-pair-per-level slope = {-c[1]/15:.3f} (15 pairs)")
c = polyfit(list(range(4,11)), [rider[kk]['sepNF'] for kk in range(4,11)], 1)
print(f"  sepNestVdM(k) = {c[1]:.3f}*k {c[0]:+.3f}")
print("champion exp j=5215 (only config with n=2..7 distinct at w=8), sepV by n:")
ns = [store[('5215' if False else 5215,'exp',w)][0]['n'] for w in range(2,9)]
sVs = [store[(5215,'exp',w)][0]['sepV'] for w in range(2,9)]
print("  n:", ns, " sepV:", [round(x,2) for x in sVs])
print(f"  deficit constant kappa_c = -sepV(n)/n^2 at n=7: {-sVs[-1]/49:.3f}")
print("champion pade j=2037 sepV by w:", [round(store[(2037,'pade',w)][0]['sepV'],2) for w in range(2,9)])
print("champion confluent sep by w: 2037pade", [round(store[(2037,'pade',w)][1],2) for w in range(2,9)],
      "| 5215exp", [round(store[(5215,'exp',w)][1],2) for w in range(2,9)])
print("\n### Nesterenko rebate R(n) = sum_{m<n}[log3 m! - v3 m!]")
for n in range(2, 9):
    R = sum(log3(factorial(m)) - v3i(factorial(m)) for m in range(n))
    print(f"  n={n}: R={R:7.3f}  lam(n)=log3 n - 2R/n^2 = {log3(n)-2*R/n/n:.3f}")
print("\n### w=2 microscopic receipt: r_2 - r_1 = 3^1 * digit_1 (pure power of 3 -> sep=0 exact)")
for j in CHAMPS:
    r1 = (j*ustar) % 3; r2 = (j*ustar) % 9
    print(f"  j={j}: r1={r1} r2={r2} diff={r2-r1} v3={v3i(r2-r1)} unit={(r2-r1)//3}")

print("\n### zero-run bonus, distinct grid j=2037 (pairs: v3(x_j-x_i) - level_i)")
for j in CHAMPS[:1]:
    for w in [8]:
        levels = [(j*ustar) % 3**v for v in range(1, w+1)]
        order = []; mu = {}; firstlvl = {}
        for idx, x in enumerate(levels, 1):
            if x not in mu: mu[x] = 0; order.append(x); firstlvl[x] = idx
            mu[x] += 1
        tot = 0; cnt = 0
        for i in range(len(order)):
            for jj in range(i+1, len(order)):
                b = v3i(order[jj]-order[i]) - firstlvl[order[i]]; tot += b; cnt += 1
        print(f"  j={j} w={w}: bonus sum={tot} over {cnt} distinct pairs (avg {tot/max(cnt,1):.2f})")
print("\nDONE")
