# D09 — THE DUAL SEAT (counterexample hunt): census agreement + extremal-address riders
# All arithmetic in Z_3. u* via exact valuation-aware ladder (DOSSIER recipe), PREC 62.
import json, time
from math import log10

t0 = time.time(); R = {}

# ---------- 0. u* dual-engine ----------
PREC = 62; M3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * pow(k2, -1, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 3 == 1 and ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
Lm2 = 0; k = 1
while k < PREC + 5:
    Lm2 = (Lm2 - term3(k, 1)) % M3; k += 1     # log(1-3) = -sum 3^k/k
assert (2*Lm2 - 3*ustar) % M3 == 0            # 3u* = 2 log(-2) exact
E40 = 3**40; s = 1; v = 0; F = 1; x = 3*ustar  # exp(3u*) = 4 mod 3^40
for kk in range(1, 90):
    i2 = kk
    while i2 % 3 == 0: i2 //= 3; v += 1
    F *= i2                                   # F = kk!/3^v, 3-free
    X = pow(x, kk, 3**(40 + v))                # x^kk mod 3^(40+v); v3(x^kk)=kk
    s = (s + (X // 3**v) * pow(F, -1, E40)) % E40
assert s == 4
print('[0] u* dual-engine PASS (mod3^20 ok, 7 mod 9, 664 mod 2187, 3u*=2log(-2), exp(3u*)=4) %.1fs' % (time.time()-t0))

# ---------- 1. IFS level sets M_w via the banked kill/lift rule ----------
DEPTH = 50; MODC = 3**(DEPTH+1); uC = ustar % MODC
levels = {0: [0]}; cur = [0]; minpos = {0: 0}
for w in range(15):
    p = 3**w; mod1 = 3**(w+1); nxt = []
    for r in cur:
        d = ((r*ustar) % mod1) // p            # digit_w(r*u*)
        for b in range(3):                      # lift: digit_w(j*u*) = d + b (u* = 1 mod 3)
            if (d + b) % 3 != 2:                # survive iff != 2 (kill rule)
                nxt.append(r + b*p)
    cur = nxt; levels[w+1] = sorted(cur); minpos[w+1] = min(t for t in cur if t > 0)
    assert len(cur) == 2**(w+1)
assert levels[12][:8] == [0, 7, 21, 63, 97, 189, 265, 291]
print('[1] lift OK |M_15|=%d, M_12 head matches dossier %.1fs' % (len(levels[15]), time.time()-t0))

# ---------- 2. positive integer census [1,10^7], depth 50 ----------
N = 10**7
S15 = sorted(r for r in levels[15] if 1 <= r <= N)   # complete: j<3^15 clean15 <=> j in M_15
D = {}
for j in S15:
    t = (j*uC) % MODC; d = 0
    while t % 3 < 2 and d <= DEPTH: t //= 3; d += 1
    D[j] = d                                   # #clean digits; 51 => clean thru depth 50
Dmax = max(D.values()); Dmax_j = min(j for j in D if D[j] == Dmax)
champ = dict(minpos); best = {}                # m_w = min positive element of M_w
for j in S15:                                  # ascending -> first hit = champion
    for w in range(16, D[j]+1):
        if w not in best: best[w] = j
champ.update(best)
dossier = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
champE = {}                                     # dossier convention: min{j : D(j) = w EXACTLY}
for j in S15:
    if D[j] not in champE: champE[D[j]] = j
assert all(champE.get(w) == v for w, v in dossier.items()), {w:(champE.get(w),v) for w,v in dossier.items()}
assert all(D[dossier[w]] == w for w in dossier)
print('[2b] DOSSIER/M04 AGREEMENT: D(champion)=w exact for all w=20..30; table = first-DYING-at-w convention')
print('[2] census+ |S15|=%d  Dmax(1e7)=%d at j=%d  champions w=20..30 MATCH dossier %.1fs' % (len(S15), Dmax, Dmax_j, time.time()-t0))
print('    new champions w=31..%d: %s' % (Dmax, [champ[w] for w in range(31, Dmax+1)]))
print('    top10 deepest: %s' % sorted(D.items(), key=lambda kv: (-kv[1], kv[0]))[:10])

# extinction ratios S(w)*(3/2)^w/N (M06/K24 law agreement) + champion-law fit
Srat = {}
for w in range(20, min(Dmax, 45)+1):
    Srat[w] = sum(1 for j in S15 if D[j] >= w) * 1.5**w / N
ws = [w for w in sorted(champ) if 20 <= w <= Dmax]
xs = ws; ys = [log10(champ[w]) for w in ws]
n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
b1 = sum((a-mx)*(bb-my) for a, bb in zip(xs, ys)) / sum((a-mx)**2 for a in xs); a1 = my - b1*mx
cs = [champ[w]/1.5**w for w in ws]
D400 = max(w for w in champ if champ[w] <= 400)
print('[3] champ fit slope=%.5f (log10(3/2)=%.5f)  pred depth at 1e12: %.1f  (K24: 71)' % (b1, log10(1.5), (12-a1)/b1))
print('    fit m_71=%.2e m_72=%.2e (K24: m_71<=1e12<m_72)  c_w in [%.3f, %.3f]  Dmax(|j|<=400)=%d (K25 depth-40 slice)' % (10**(a1+71*b1), 10**(a1+72*b1), min(cs), max(cs), D400))
print('    extinction ratios S(w)*1.5^w/1e7: %s' % {w: round(Srat[w], 2) for w in sorted(Srat)})

# ---------- 4. negative lane M_inf cap Z^- ----------
N15 = sorted({(-r) % 3**15 for r in levels[15]})
S15n = [r for r in N15 if 1 <= r <= N]
Dneg = {}
for j in S15n:
    t = (MODC - (j*uC) % MODC) % MODC; d = 0   # (-j)*u* mod 3^51
    while t % 3 < 2 and d <= DEPTH: t //= 3; d += 1
    Dneg[j] = d
Dnegmax = max(Dneg.values()); Dnegmax_j = min(j for j in Dneg if Dneg[j] == Dnegmax)
Dneg_1e6 = max(d for j, d in Dneg.items() if j <= 10**6)
negchamp = {w: min((-r) % 3**w for r in levels[w] if r != 0) for w in range(1, 16)}
bestn = {}
for j in S15n:
    for w in range(16, Dneg[j]+1):
        if w not in bestn: bestn[w] = j
negchamp.update(bestn)
print('[4] neg lane |S-|=%d  Dmax^-(1e7)=%d at j=-%d  Dmax^-(1e6)=%d (banked: dead by 34)' % (len(S15n), Dnegmax, Dnegmax_j, Dneg_1e6))
print('    neg champions w=20..%d: %s' % (Dnegmax, [negchamp[w] for w in range(20, Dnegmax+1)]))

# ---------- 5. structured hunt: identity + forced riders on extremal addresses ----------
uinv = pow(ustar % 3**61, -1, 3**61)
def digits3(z):
    if z == 0: return 1
    d = 0
    while z: z //= 3; d += 1
    return d
# IDENTITY: max near-integrality over E-addresses at depth L = L - digits3(m_L)
ident = {L: L - digits3(champ[L]) for L in range(16, Dmax+1)}
xs2 = sorted(ident); ys2 = [ident[L] for L in xs2]
n2 = len(xs2); mx2 = sum(xs2)/n2; my2 = sum(ys2)/n2
b2 = sum((a-mx2)*(bb-my2) for a, bb in zip(xs2, ys2)) / sum((a-mx2)**2 for a in xs2)
print('[5] identity nu_max(L)=L-digits3(m_L): slope %.4f vs log_3(2)=0.6309 ; nu/L: %s' % (b2, {L: round(ident[L]/L, 3) for L in xs2 if L % 5 == 0 or L == Dmax}))

def forced_ride(m, Lmax=60):
    """Exact maximal-nu E-extension: at each level the zeroing digit sigma=(-dL) mod 3
    is unique; nu(L+1)=[digit_L=0]+nu(L) so this rider attains max nu at EVERY L."""
    w = D[m]; e = (m*ustar) % 3**w; run = 0
    for L in range(w, Lmax):
        dL = ((e*uinv) % 3**(L+1)) // 3**L
        sig = (-dL) % 3
        if sig <= 1: e += sig*3**L; run += 1
        else: break
    return w, run
top10 = sorted(D.items(), key=lambda kv: (-kv[1], kv[0]))[:10]
rides = {}
for m, dd in top10:
    w, run = forced_ride(m)
    assert run < 60 - w, 'SHADOW: full ride from %d' % m   # cliff theorem
    rides[m] = (dd, w - digits3(m), run, 60 - w - 1)
allr = [(w, m, forced_ride(m)[1]) for w in range(20, Dmax+1) for m in [champ[w]]]
for w, m, run in allr: assert run < 60 - D[m]
e = 1; rrun = 0                                 # root rider (sigma_0 = 1)
for L in range(1, 60):
    dL = ((e*uinv) % 3**(L+1)) // 3**L
    sig = (-dL) % 3
    if sig <= 1: e += sig*3**L; rrun += 1
    else: break

def beam_nu(m, Lmax=60, K=8):                   # heuristic post-cliff floor
    w = D[m]; beam = [(m*ustar) % 3**w]; best = w - digits3(m)
    for L in range(w, Lmax):
        nb = []
        for ee in beam:
            for sg in (0, 1):
                e2 = ee + sg*3**L; xx = (e2*uinv) % 3**(L+1)
                nu = 0; p = 3**L
                while p and (xx // p) % 3 == 0: nu += 1; p //= 3
                nb.append((nu, e2))
        nb.sort(key=lambda z: -z[0]); beam = [q[1] for q in nb[:K]]; best = max(best, nb[0][0])
    return best
beams = {m: beam_nu(m) for m, _ in top10}
print('[6] top10 rides (D, nu0, forced-run, cap):', rides)
print('    post-cliff beam-8 max nu at 60:', beams)
print('    all-champ runs w=20..%d: max=%d values=%s ; root rider dies at L=%d (run %d)' % (Dmax, max(r for _,_,r in allr), sorted(r for _,_,r in allr), 1+rrun, rrun))

R.update(dict(Dmax=Dmax, Dmax_j=Dmax_j, Dnegmax=Dnegmax, Dnegmax_j=Dnegmax_j, Dneg_1e6=Dneg_1e6,
             D400=D400, champ={str(w): champ[w] for w in range(16, Dmax+1)},
             negchamp={str(w): negchamp[w] for w in range(16, Dnegmax+1)},
             fit=dict(a=a1, b=b1, pred12=(12-a1)/b1, m71=10**(a1+71*b1), m72=10**(a1+72*b1),
                      cmin=min(cs), cmax=max(cs)),
             ident={str(L): ident[L] for L in ident}, identslope=b2,
             rides={str(m): rides[m] for m in rides}, beams={str(m): beams[m] for m in beams},
             allruns=[list(r) for r in allr], root_run=rrun,
             Srat={str(w): Srat[w] for w in Srat}, Dmax_51=bool(Dmax == 51)))
json.dump(R, open('/home/z/my-project/socketwar/d09_results.json', 'w'), indent=1)
print('[done] %.1fs  Dmax_51 flag (eternal-in-range): %s' % (time.time()-t0, Dmax == 51))
