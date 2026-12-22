#!/usr/bin/env python3
# S22 add-on: exact-level champions, both-definition overlap, CF of clean e, slope fits
import math, random
import numpy as np

P = 239; M3 = 3**P; L3 = math.log(3)
def inv(a, m): return pow(a, -1, m)
def v3int(n):
    n = abs(n); v = 0
    while n and n % 3 == 0: n //= 3; v += 1
    return v
L4 = 0
for k in range(1, 320):
    v = v3int(k); k2 = k // 3**v
    if k - v >= P: continue
    t_ = pow(3, k-v, M3) * inv(k2, M3) % M3
    L4 = (L4 + (t_ if k & 1 else -t_)) % M3
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 3**20 == 235352482
uinv = inv(ustar, M3)

def browkin2(x, NQ=120):
    a = x % M3; t = 0
    bs = []; ts = []; Ps = []; Qs = []
    Pm2, Qm2 = 1, 0
    c0 = a % 3
    if c0 == 2: c0 -= 3
    Pm1, Qm1 = c0, 1
    bs.append((c0,0)); ts.append(0); Ps.append(c0); Qs.append(1)
    num = (a - c0) % M3; m = v3int(num)
    a = inv(num // 3**m, M3); t = m
    for n in range(1, NQ+1):
        if t + 2 > P: break
        c = a % 3**(t+1)
        if (c // 3**t) % 3 == 2: c -= 3**(t+1)
        mult = 3**(t + ts[n-1])
        Pn_ = c * Pm1 + mult * Pm2; Qn_ = c * Qm1 + mult * Qm2
        bs.append((c,t)); ts.append(t); Ps.append(Pn_); Qs.append(Qn_)
        Pm2, Qm2, Pm1, Qm1 = Pm1, Qm1, Pn_, Qn_
        num = (a - c) % M3; m = v3int(num)
        a = inv(num // 3**m, M3); t = m - t
    return bs, ts, Ps, Qs

bs, ts, Ps, Qs = browkin2(ustar, 120)
N = len(bs)-1
# slope fits (n = 1..N-1)
ns = np.arange(1, N)
Ks = np.cumsum(ts[1:])
wn = np.array([2*sum(ts[:n+1]) + (ts[n+1] if n+1 <= N else 0) for n in range(1, N)])
lQ = np.array([math.log(max(abs(Qs[n]),2)) for n in range(1, N)])
lP = np.array([math.log(max(abs(Ps[n]),2)) for n in range(1, N)])
sl_w = np.polyfit(ns, wn, 1)[0]; sl_Q = np.polyfit(ns, lQ, 1)[0]; sl_P = np.polyfit(ns, lP, 1)[0]
print("slopes per quotient: w_n = %.3f n ; log3|Q_n| = %.3f n ; log3|P_n| = %.3f n  (=> |Q_n| ~ 3^{%.2f n})" % (sl_w, sl_Q/L3, sl_P/L3, sl_Q/L3))
print("height H_n ~ 3^{%.3f n}; quality per height slope = %.3f" % (sl_P/L3, sl_w/(sl_P/L3)))

# ---- champions: both definitions, exact-level table ----
u40 = ustar % 3**40; A20 = u40 % 3**20; B20 = u40 // 3**20
W = 40; JMAX = 25_000_000; CH = 5_000_000
m20 = np.uint64(3**20); m40 = np.uint64(3**40); u3 = np.uint64(3)
A20u = np.uint64(A20); B20u = np.uint64(B20)
ge = [None]*(W+1); ex = [None]*(W+1)
for c0_ in range(1, JMAX+1, CH):
    lo, hi = c0_, min(c0_+CH-1, JMAX)
    js = np.arange(lo, hi+1, dtype=np.uint64)
    x = (js*A20u + m20*((js*B20u) % m20)) % m40
    idx = np.arange(js.size, dtype=np.int64); D = np.zeros(js.size, dtype=np.uint8)
    cur = x; curi = idx
    for d in range(W):
        if curi.size == 0: break
        keep = (cur % u3) <= np.uint64(1)
        curi = curi[keep]; cur = cur[keep] // u3
        if curi.size: D[curi] = d+1
    for w in range(1, W+1):
        if ge[w] is None:
            m = D >= w
            if m.any(): ge[w] = lo + int(np.argmax(m))
        if ex[w] is None:
            m = D == w
            if m.any(): ex[w] = lo + int(np.argmax(m))
print("\nEXACT-level champions (first j with D(j)==w), w=18..40:")
for w in range(18, W+1):
    print("w=%d:%s" % (w, ex[w]), end=" ")
    if (w-17) % 6 == 0: print()
print()
print("GE-champions 31..40:", [(w, ge[w]) for w in range(31, W+1)])
lj = [math.log(ex[w], 1.5) for w in range(20, W+1) if ex[w]]
print("exact-champ log_{1.5}(j_w) mean=%.2f over w=20..40" % (sum(lj)/len(lj)))

Qabs = [abs(q) for q in Qs]
setg = set(v for v in ge if v); sete = set(v for v in ex if v)
print("overlap GE-champions ∩ |Q_n| (n<=120):", [(n, Qabs[n]) for n in range(len(Qabs)) if Qabs[n] in setg] or "EMPTY")
print("overlap EXACT-champions ∩ |Q_n| (n<=120):", [(n, Qabs[n]) for n in range(len(Qabs)) if Qabs[n] in sete] or "EMPTY")
# divisibility / ratio structure
hits = []
for w in range(2, W+1):
    if ex[w]:
        for n in range(1, 40):
            if Qabs[n] and (Qabs[n] % ex[w] == 0 or ex[w] % Qabs[n] == 0):
                hits.append((w, ex[w], n, Qabs[n]))
print("divisibility hits (champion | Q_n or Q_n | champion):", hits or "NONE")
# quality gap: champion level vs CF quality at same size
print("\nsize-matched duel: at j~3.5e6 (champion D=45, banked 3^k*3495775):")
for n in range(len(Qabs)):
    if 3e6 < Qabs[n] < 4e6:
        w_n = 2*sum(ts[:n+1]) + (ts[n+1] if n+1 <= N else 0)
        print("  Q_%d = %d (log3=%.1f): CF quality w_%d = %d vs champion level 45" % (n, Qabs[n], math.log(Qabs[n],3), n, w_n))

# ---- CF of clean e directly (Cantor digits), vs random units ----
def analyze(x, NQ=120):
    b, t_, P_, Q_ = browkin2(x, NQ)
    nb = len(b)-1
    if nb < 50: return None
    tmean = sum(t_[1:])/nb
    logb = [math.log(abs(c))/L3 - t for (c,t) in b[1:] if c != 0]
    gm = math.exp(sum(lb*L3 for lb in logb)/len(logb))
    prof = [(2*sum(t_[:n+1])+t_[n+1], math.log(max(abs(Q_[n]),2))/L3) for n in range(5, nb-1) if abs(Q_[n]) > 3]
    dd = sum(w/l for w,l in prof)/len(prof)
    return dict(tmean=tmean, gm=gm, dd=dd, maxt=max(t_[1:]))

random.seed(777)
print("\nCF of CLEAN e (Cantor {0,1} digits) directly, vs random units:")
ces = []
for i in range(6):
    e = 1 + sum(random.randint(0,1)*3**k for k in range(1, 238))
    ces.append(analyze(e))
for i, s in enumerate(ces):
    print("  cleanE%d: E[t]=%.3f gm|b|=%.3f dden=%.3f maxt=%d" % (i, s['tmean'], s['gm'], s['dd'], s['maxt']))
rs = []
for i in range(6):
    x = random.randint(1,2)
    for k in range(1, 238): x += random.randint(0,2)*3**k
    rs.append(analyze(x))
for i, s in enumerate(rs):
    print("  randU%d: E[t]=%.3f gm|b|=%.3f dden=%.3f maxt=%d" % (i, s['tmean'], s['gm'], s['dd'], s['maxt']))
for key in ['tmean','gm','dd']:
    c = [s[key] for s in ces]; r = [s[key] for s in rs]
    cm, csd = np.mean(c), np.std(c); rm, rsd = np.mean(r), np.std(r)
    print("stat %-5s cleanE=%.3f±%.3f randU=%.3f±%.3f z=%.2f" % (key, cm, csd, rm, rsd, (cm-rm)/math.sqrt(csd**2+rsd**2+1e-12)))
# riders: t_n / digit periodicity check
for nm, j in [("rider -1/(2u*)", (-((M3+1)//2)*uinv) % M3), ("rider -7/(2u*)", (-7*((M3+1)//2)*uinv) % M3)]:
    b, t_, P_, Q_ = browkin2(j, 120)
    per = None
    for p in range(1, 40):
        if b[-3*p:-2*p] == b[-2*p:-p] == b[-p:] and len(b) >= 3*p: per = p; break
    print("%s: CF periodic? %s ; first 12 t_n: %s ; first 10 b: %s" % (nm, per, t_[1:13], [(c,t) for c,t in b[1:11]]))
