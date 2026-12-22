#!/usr/bin/env python3
# S22: Browkin 3-adic continued fraction of u* = log(4)/3, convergents, champion overlap, clean-point fingerprint
import math, random
from fractions import Fraction
import numpy as np

P = 239
M3 = 3**P
L3 = math.log(3)
def inv(a, m): return pow(a, -1, m)
def v3int(n):
    n = abs(n); v = 0
    while n and n % 3 == 0: n //= 3; v += 1
    return v

# ---------------- u* = log(4)/3, exact ladder, mod 3^239 ----------------
L4 = 0
for k in range(1, 320):
    v = v3int(k); k2 = k // 3**v
    e = k - v
    if e >= P: continue
    term = pow(3, e, M3) * inv(k2, M3) % M3
    L4 = (L4 + (term if k & 1 else -term)) % M3
assert L4 % 3 == 0
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
uinv = inv(ustar, M3)
print("u* ladder OK (mod 3^239); u* mod 3^20 =", ustar % 3**20)

# ---------------- Browkin CF (s: truncate digits v..0, top digit balanced) ----------------
# state x_n = a/3^t (a unit mod 3^P); b_n = c_n/3^{t_n}; t_{n+1} = v3(x_n-b_n) - t_n >= 1
def browkin2(x, NQ=120):
    a = x % M3; t = 0
    bs = []; ts = []; Ps = []; Qs = []
    Pm2, Qm2 = 1, 0
    c0 = a % 3
    if c0 == 2: c0 -= 3
    Pm1, Qm1 = c0, 1
    bs.append((c0, 0)); ts.append(0); Ps.append(c0); Qs.append(1)
    # advance state to x_1 = 1/(x_0 - b_0)
    num = (a - c0) % M3
    m = v3int(num)
    a = inv(num // 3**m, M3); t = m
    for n in range(1, NQ+1):
        if t + 2 > P: break
        c = a % 3**(t+1)
        if (c // 3**t) % 3 == 2: c -= 3**(t+1)
        mult = 3**(t + ts[n-1])
        Pn_ = c * Pm1 + mult * Pm2
        Qn_ = c * Qm1 + mult * Qm2
        bs.append((c, t)); ts.append(t); Ps.append(Pn_); Qs.append(Qn_)
        Pm2, Qm2, Pm1, Qm1 = Pm1, Qm1, Pn_, Qn_
        num = (a - c) % M3
        m = v3int(num)
        assert m >= t + 1
        a = inv(num // 3**m, M3)
        t = m - t   # t_{n+1}
    return bs, ts, Ps, Qs

bs, ts, Ps, Qs = browkin2(ustar, 120)
N = len(bs) - 1
print("quotients computed: b_0..b_%d (N=%d)" % (N, N))

# ---------------- validation: quality identity v3(u*-p_n/q_n) = 2K_n + t_{n+1} ----------------
K = 0; ok = 0; bad = []
for n in range(0, N):
    K += ts[n]
    if n+1 > N: break
    wpred = 2*K + ts[n+1]
    if wpred > P - 4: break
    Qn_ = Qs[n] % M3; Pn_ = Ps[n] % M3
    d = (ustar * Qn_ - Pn_) % M3
    w1 = v3int(d) if d else P
    wact = w1 - v3int(Qs[n])
    if wact == wpred: ok += 1
    else: bad.append((n, wpred, wact))
print("quality identity v3(u*-p_n/q_n)=2K_n+t_{n+1}: %d/%d exact matches; mismatches: %s" % (ok, ok+len(bad), bad[:5]))

# ---------------- statistics of partial quotients ----------------
from collections import Counter
th = Counter(ts[1:])
tmean = sum(ts[1:])/N
logb = [math.log(abs(c))/L3 - t for (c, t) in bs[1:] if c != 0]
gm = math.exp(sum(math.log(3**lb) for lb in logb)/len(logb)) if logb else 0
print("t_n (=k_n, denominator exponent) histogram:", dict(sorted(th.items())), " mean=%.3f (geom(2/3) pred 1.5)" % tmean)
print("|b_n|: min=%.4f gm=%.4f max=%.4f  (bound |b|<2)" % (3**min(logb), gm, 3**max(logb)))
bins = {"|b|<1/3":0, "1/3<=|b|<1":0, "1<=|b|<3/2":0, "3/2<=|b|<2":0}
for lb in logb:
    if lb < -1: bins["|b|<1/3"] += 1
    elif lb < 0: bins["1/3<=|b|<1"] += 1
    elif lb < math.log(1.5,3): bins["1<=|b|<3/2"] += 1
    else: bins["3/2<=|b|<2"] += 1
print("|b_n| size distribution:", bins)
hb = [max(abs(c), 3**t) for (c,t) in bs[1:]]
# growth fit log3 height(b_n) vs n
ns = list(range(1, N+1))
lhb = [math.log(h)/L3 for h in hb]
sl = np.polyfit(ns, lhb, 1)[0]
print("height(b_n)=max(|c_n|,3^t_n) growth: log_3 h ~ %.3f n  (i.e. h ~ 3^{%.2f n})" % (sl, sl))
print("sample b_n (n:c/t):", [(n, "%d/3^%d" % (bs[n][0], bs[n][1])) for n in range(0, 14)])
# periodicity check of b sequence
per = None
seq = bs[1:]
for p in range(1, 40):
    tail = seq[-2*p:]
    if len(tail) == 2*p and tail[:p] == tail[p:] and seq[-3*p:-p] == seq[-2*p:]:
        per = p; break
print("CF(u*) eventually periodic with period<=40 in 120 terms?", per)

# ---------------- convergents: two-face profile ----------------
print("\n n   w_n  log3|P_n| log3|Q_n|  delta_den  delta_H")
rows = []
Kacc = 0
for n in range(N):
    Kacc += ts[n]
wn = None
prof = []
for n in range(1, N):
    K_n = sum(ts[:n+1])
    w_n = 2*K_n + (ts[n+1] if n+1 <= N else 0)
    g = math.gcd(abs(Ps[n]), abs(Qs[n]))
    Hp = max(abs(Ps[n]), abs(Qs[n])) // g
    Hq = abs(Qs[n]) // g
    prof.append((n, w_n, math.log(max(abs(Ps[n]),2))/L3, math.log(max(abs(Qs[n]),2))/L3,
                 w_n/(math.log(max(abs(Qs[n]),2))/L3), w_n/(math.log(max(Hp,2))/L3)))
for n in [10,20,30,40,50,60,70,80,90,100,110,119]:
    if n < len(prof):
        r = prof[n]
        print("%4d %5d %8.2f %8.2f %9.3f %9.3f" % r)
dd = np.mean([r[4] for r in prof[60:]]); dH = np.mean([r[5] for r in prof[60:]])
sld = np.polyfit([r[3] for r in prof[40:]], [r[1] for r in prof[40:]], 1)[0]
print("steady-state (n>60): delta_den = w_n/log3|Q_n| = %.3f ; delta_H = w_n/log3 H_n = %.3f" % (dd, dH))
print("OLS slope w vs log3|Q|: %.3f" % sld)
print("champion benchmark (M11): w/log3 j = log_{1.5}3 = %.4f ; Dirichlet-per-height = 2" % math.log(3, 1.5))

# ---------------- champions w<=40 (numpy scan) ----------------
u40 = ustar % 3**40
A20 = u40 % 3**20; B20 = u40 // 3**20
assert A20 == 235352482
W = 40; JMAX = 25_000_000; CH = 5_000_000
m20 = np.uint64(3**20); m40 = np.uint64(3**40); u3 = np.uint64(3)
A20u = np.uint64(A20); B20u = np.uint64(B20)
champ = [None]*(W+1)
for c0 in range(1, JMAX+1, CH):
    lo, hi = c0, min(c0+CH-1, JMAX)
    js = np.arange(lo, hi+1, dtype=np.uint64)
    x = (js*A20u + m20*((js*B20u) % m20)) % m40
    idx = np.arange(js.size, dtype=np.int64)
    D = np.zeros(js.size, dtype=np.uint8)
    cur = x; curi = idx
    for d in range(W):
        if curi.size == 0: break
        keep = (cur % u3) <= np.uint64(1)
        curi = curi[keep]; cur = cur[keep] // u3
        if curi.size: D[curi] = d+1
    for w in range(1, W+1):
        if champ[w] is None:
            m = D >= w
            if m.any(): champ[w] = lo + int(np.argmax(m))
found = max(w for w in range(1, W+1) if champ[w])
print("\nchampions 18..%d (first j reaching level w):" % found)
for w in range(18, found+1):
    print("w=%d:%d" % (w, champ[w]), end=" ")
    if (w-17) % 6 == 0: print()
print()
dossier = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
match = all(champ[w] == dossier[w] for w in dossier)
print("\ndossier champion cross-check w=20..30:", "ALL MATCH" if match else {w:(champ[w],dossier[w]) for w in dossier if champ[w]!=dossier[w]})
print("champions 31..40:", [(w, champ[w]) for w in range(31, found+1)])
import math as _m
lj = [_m.log(champ[w], 1.5) for w in range(20, found+1)]
print("log_{1.5}(j_w) mean=%.2f (law: ~w)" % (sum(lj)/len(lj)))

# ---------------- overlap: champions vs convergent denominators ----------------
Qabs = [abs(q) for q in Qs]
cset = set(v for v in champ if v)
ov = [(n, Qabs[n]) for n in range(len(Qabs)) if Qabs[n] in cset]
print("\nEXACT overlap {champions w<=40} ∩ {|Q_n|, n<=120}:", ov if ov else "EMPTY")
# near-convergents: |Q_n| within 5% of a champion of similar size
near = []
for w in range(1, found+1):
    C = champ[w]
    for n in range(len(Qabs)):
        if Qabs[n] and abs(Qabs[n]-C)/C < 0.05:
            near.append((w, C, n, Qabs[n]))
print("near-matches (|Q_n - j_w|/j_w < 5%):", near if near else "NONE")
# how clean are convergent denominators/numerators?
def dlevel(j, wmax=60):
    x = (j % 3**wmax) * (ustar % 3**wmax) % 3**wmax
    d = 0
    while d < wmax and x % 3 <= 1: x //= 3; d += 1
    return d
print("\nn   w_n   D(|Q_n|)  log_{1.5}|Q_n|   cleanlev(P_n mod 3^w_n)")
for n in range(1, 26):
    K_n = sum(ts[:n+1]); w_n = 2*K_n + (ts[n+1] if n+1 <= N else 0)
    dQ = dlevel(Qabs[n])
    clP = min(dQ, w_n)
    print("%3d %5d %7d %10.2f %10d" % (n, w_n, dQ, math.log(Qabs[n], 1.5) if Qabs[n]>1 else 0, clP))

# ---------------- fingerprint: CF statistics of clean points vs random units ----------------
def analyze(x, NQ=120):
    b, t_, P_, Q_ = browkin2(x, NQ)
    nb = len(b)-1
    if nb < 50: return None
    tmean = sum(t_[1:])/nb
    logb = [math.log(abs(c))/L3 - t for (c,t) in b[1:] if c != 0]
    gm = math.exp(sum(lb*L3 for lb in logb)/len(logb))
    prof = []
    for n in range(5, nb-1):
        K_n = sum(t_[:n+1]); w_n = 2*K_n + t_[n+1]
        if abs(Q_[n]) > 3 and w_n > 0:
            prof.append((w_n, math.log(abs(Q_[n]))/L3, math.log(max(abs(P_[n]), abs(Q_[n])))/L3))
    dd = sum(w/l for (w,l,h) in prof)/len(prof)
    dH = sum(w/h for (w,l,h) in prof)/len(prof)
    maxt = max(t_[1:])
    return dict(nb=nb, tmean=tmean, gm=gm, dd=dd, dH=dH, maxt=maxt)

random.seed(20250722)
inv2 = (M3+1)//2
clean_pts = []
clean_pts.append(("u*^-1 (e=1)", uinv))
clean_pts.append(("4u*^-1 (e=4)", 4*uinv % M3))
clean_pts.append(("rider -1/(2u*)", (-inv2*uinv) % M3))
clean_pts.append(("rider -7/(2u*)", (-7*inv2*uinv) % M3))
# verify riders clean
for nm, j in clean_pts[2:]:
    assert dlevel(j, 50) >= 48, (nm, dlevel(j,50))
for i in range(6):
    e = 1 + sum(random.randint(0,1)*3**k for k in range(1, 238))
    clean_pts.append(("randclean%d" % i, e*uinv % M3))
rand_pts = []
for i in range(8):
    x = random.randint(1,2)
    for k in range(1, 238): x += random.randint(0,2)*3**k
    rand_pts.append(("randunit%d" % i, x))

cs = []
for nm, j in clean_pts:
    s = analyze(j)
    if s: cs.append((nm, s)); print("CLEAN %-18s E[t]=%.3f gm|b|=%.3f dden=%.3f dH=%.3f maxt=%d" % (nm, s['tmean'], s['gm'], s['dd'], s['dH'], s['maxt']))
rs = []
for nm, j in rand_pts:
    s = analyze(j)
    if s: rs.append((nm, s)); print("RAND  %-18s E[t]=%.3f gm|b|=%.3f dden=%.3f dH=%.3f maxt=%d" % (nm, s['tmean'], s['gm'], s['dd'], s['dH'], s['maxt']))
su = analyze(ustar)
print("U*    %-18s E[t]=%.3f gm|b|=%.3f dden=%.3f dH=%.3f maxt=%d" % ("u*", su['tmean'], su['gm'], su['dd'], su['dH'], su['maxt']))
def poolstat(pts, key): 
    v = [s[key] for _, s in pts]; return (sum(v)/len(v), (sum((x-sum(v)/len(v))**2 for x in v)/len(v))**0.5)
for key in ['tmean','gm','dd','dH','maxt']:
    cm, csd = poolstat(cs, key); rm, rsd = poolstat(rs, key)
    z = (cm-rm)/((csd**2+rsd**2)**0.5+1e-12)
    print("stat %-5s clean=%.3f±%.3f random=%.3f±%.3f  z=%.2f  u*=%.3f" % (key, cm, csd, rm, rsd, z, su[key]))

# ---------------- rationals e/j (finite clean e): periodicity ----------------
def browkin_frac(fr, N=150):
    x = fr; bs = []; sizes = []; term = -1
    for n in range(N):
        A, B = x.numerator, x.denominator
        a3 = v3int(A); b3 = v3int(B)
        v = a3 - b3
        if v >= 1:
            c = 0; t = 0
        elif v == 0:
            c = (A % 3) * inv(B % 3 if B % 3 else 1, 3) % 3
            if c == 2: c -= 3
            t = 0
        else:
            t = -v
            Bp = B // 3**b3
            c = (A % 3**(t+1)) * inv(Bp % 3**(t+1), 3**(t+1)) % 3**(t+1)
            if (c // 3**t) % 3 == 2: c -= 3**(t+1)
        bs.append((c, t)); sizes.append(max(abs(A), abs(B)))
        bn = Fraction(c, 3**t) if t else Fraction(c, 1)
        d = x - bn
        if d == 0: term = n; break
        x = 1/d
    return bs, sizes, term

print("\nrationals e/j (e finite clean, digit0=1): Browkin CF behaviour (150 steps)")
res_rat = []
for e in [1, 4, 13, 40, 121, 364, 1093, 3280]:
    for j in [2, 5, 7, 10]:
        bfr, sz, term = browkin_frac(Fraction(e, j), 150)
        per = None
        for p in range(1, 50):
            if len(bfr) >= 3*p and bfr[-3*p:-2*p] == bfr[-2*p:-p] == bfr[-p:]:
                per = p; break
        res_rat.append((e, j, term, per, max(sz), max(t for c,t in bfr), max(abs(c) for c,t in bfr)))
        print("e=%5d j=%2d: terminated=%s periodic(p<=%d)=%s maxsize=%d maxt=%d max|c|=%d" % (e, j, term if term>=0 else False, 49, per, res_rat[-1][4], res_rat[-1][5], res_rat[-1][6]))
