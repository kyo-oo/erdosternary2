# K30 — THE JOINT: dual socket Z3 x Z2, diagonal integers. Receipts: k30_joint.py
import numpy as np, time, math
t0 = time.time()
N = 10**7

# ---------------- souls ----------------
PREC = 61; M3p = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3p) * inv(k2, M3p) % M3p
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3p; k += 1
ustar = L4 // 3                      # u* = log(4)/3 in Z_3

P2 = 64; M2p = 2**P2
u2 = 0; k = 1                        # u2 = log(3)/4 = -sum 4^(k-1)/k in Z_2
while True:
    v = 0; k2 = k
    while k2 % 2 == 0: k2 //= 2; v += 1
    e = 2*(k-1) - v
    if e >= P2: break
    u2 = (u2 - pow(2, e, M2p) * inv(k2, M2p)) % M2p
    k += 1

def digs(x, b, n):
    s = ''
    for _ in range(n): s += str(x % b); x //= b
    return s

print('SOUL CHECKS: u*%9==7', ustar % 9 == 7, '| u*%2187==664', ustar % 2187 == 664,
      '| u*%3^20==235352482', ustar % 3**20 == 235352482, '| u2%16==13', u2 % 16 == 13, flush=True)
d60 = '121022010212101121000120012010002120112102000111102110102201'
q32 = '13302232012202030232231310322222'
print('u* digits match DOSSIER:', digs(ustar, 3, 60) == d60, '| u2 digits match M15:', digs(u2, 4, 32) == q32, flush=True)

# ---------------- depth engine ----------------
depth3 = np.zeros(N+1, dtype=np.int16)
depth2 = np.zeros(N+1, dtype=np.int16)

def run_face(base, u, depth, LUT_cap, maxlev, tag):
    surv = np.arange(1, N+1, dtype=np.int64)
    E = np.zeros(1, dtype=np.int64)
    w = 0; per = []
    while len(surv) and w < maxlev:
        w += 1; Mw = base**w
        if Mw <= LUT_cap:
            E = np.concatenate([E, E + base**(w-1)])       # E_w, digits {0,1}
            uinv = pow(u % Mw, -1, Mw)
            lut = np.zeros(Mw, dtype=bool)
            lut[(E * uinv) % Mw] = True                   # M_w = u^-1 E_w
            surv = surv[lut[surv % Mw]]
        else:                                             # Mw > N: n mod Mw = n
            keep = []
            for n in surv.tolist():
                t = (n * u) % Mw; ok = True
                for _ in range(w):
                    if t % base > 1: ok = False; break
                    t //= base
                if ok: keep.append(n)
            surv = np.array(keep, dtype=np.int64)
        if len(surv):
            depth[surv] = w
            per.append((w, len(surv), int(surv[0])))
    print(f'{tag}: levels reached {w}, survivors left {len(surv)}, time {time.time()-t0:.1f}s', flush=True)
    return per

per3 = run_face(3, ustar, depth3, 17_000_000, 48, 'WAR')
per2 = run_face(4, u2,   depth2, 17_000_000, 30, 'TWIN')

# anchors (DOSSIER champion table; M15 R6 twin)
anchor3 = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
got3 = {w:f for (w,c,f) in per3}
print('WAR champions match DOSSIER w=20..30:', all(got3.get(w)==f for w,f in anchor3.items()), flush=True)
got2 = {w:f for (w,c,f) in per2}
print('TWIN champion anchors: d=17:', got2.get(17), 'd=18:', got2.get(18), 'd=19:', got2.get(19), flush=True)

d3 = depth3[1:].astype(np.int32); d2 = depth2[1:].astype(np.int32)
jmin = np.minimum(d3, d2)

print('\n=== (1) MAXIMA / PREFIX TABLE ===')
for NN in (10**4, 10**5, 10**6, 10**7):
    print(f'N={NN:>9}: maxd3={int(d3[:NN].max()):>2} (null log1.5={math.log(NN,1.5):.1f}) '
          f'maxd2={int(d2[:NN].max()):>2} (null log2={math.log(NN,2):.1f}) '
          f'maxmin={int(jmin[:NN].max()):>2} (null log3={math.log(NN,3):.1f})', flush=True)
n3 = int(np.argmax(d3))+1; n2 = int(np.argmax(d2))+1; nJ = int(np.argmax(jmin))+1
print(f'champions of champions: maxd3={int(d3.max())} at n={n3}; maxd2={int(d2.max())} at n={n2}; '
      f'maxmin={int(jmin.max())} at n={nJ} (d3={int(d3[nJ-1])},d2={int(d2[nJ-1])})', flush=True)

print('\n=== LEVEL COUNTS: three extinction rates (ratio~1 = model) ===')
print(' L : S3(L) (3/2)^L*S3/N | S2(L) 2^L*S2/N | SJ(L) 3^L*SJ/N')
for L in range(1, 19):
    c3 = int((d3 >= L).sum()); c2 = int((d2 >= L).sum()); cJ = int((jmin >= L).sum())
    print(f'{L:2d} : {c3:8d} {c3*1.5**L/N:7.3f} | {c2:8d} {c2*2.0**L/N:7.3f} | {cJ:7d} {cJ*3.0**L/N:7.3f}', flush=True)

print('\n=== (4) JOINT CHAMPION TABLE (first n with min>=L) ===')
for L in range(1, int(jmin.max())+1):
    idx = int(np.argmax(jmin >= L)) + 1
    print(f'L={L:2d} n={idx:8d} n/3^L={idx/3.0**L:6.3f} d3={int(d3[idx-1]):2d} d2={int(d2[idx-1]):2d} '
          f'count={int((jmin>=L).sum())}', flush=True)

print('\n=== (2) CORRELATION ===')
a = d3.astype(np.float64); b = d2.astype(np.float64)
r = float(np.corrcoef(a, b)[0,1]); print(f'Pearson r(d3,d2), all {N}: {r:+.6f} (null width 1/sqrt(N)= {1/math.sqrt(N):.6f})')
m = d3 >= 5
print(f'restricted d3>=5 (n={int(m.sum())}): r={float(np.corrcoef(a[m], b[m])[0,1]):+.6f}')
for k in range(0, 13):
    s = d3 == k
    if s.sum() > 200: print(f'  E[d2 | d3={k:2d}] = {b[s].mean():.4f} (n={int(s.sum())})', flush=True)
for t in (10, 15, 20, 25, 30, 35):
    s = d3 >= t
    if s.sum() >= 20: print(f'E[d2 | d3>={t}] = {b[s].mean():.3f} K={int(s.sum())} (indep E=1.0)', flush=True)
for t in (12, 15, 18, 20):
    s = d2 >= t
    if s.sum() >= 20: print(f'E[d3 | d2>={t}] = {a[s].mean():.3f} K={int(s.sum())} (indep E=2.0)', flush=True)

print('\n=== deep war set: d3>=30, their twin depths ===')
sel = d3 >= 30; K = int(sel.sum()); vals = d2[sel]
idxs = np.nonzero(sel)[0] + 1
order = np.argsort(-d3[idxs-1])[:20]
for i in order: print(f'  n={int(idxs[i]):8d} d3={int(d3[idxs[i]-1]):2d} d2={int(d2[idxs[i]-1])}', flush=True)
print(f'K={K}, mean d2={vals.mean():.3f}, #{int((vals>=3).sum())} have d2>=3, all<=2? {bool((vals<=2).all())}, '
      f'p(all<=2|indep)=(7/8)^K={(7/8)**K:.4f}, max d2={int(vals.max())}', flush=True)

print('\n=== deep twin set: d2>=18, their war depths ===')
sel2 = d2 >= 18; K2 = int(sel2.sum()); vals2 = d3[sel2]
idxs2 = np.nonzero(sel2)[0] + 1
order2 = np.argsort(-d2[idxs2-1])[:15]
for i in order2: print(f'  n={int(idxs2[i]):8d} d2={int(d2[idxs2[i]-1]):2d} d3={int(d3[idxs2[i]-1])}', flush=True)
print(f'K2={K2}, mean d3={vals2.mean():.3f}, #{int((vals2>=4).sum())} have d3>=4, max d3={int(vals2.max())}, '
      f'E[d3]=2.0 indep', flush=True)

print('\n=== war/twin champion cross-tables (per-level first n) ===')
for (w, c, f) in per3:
    if w >= 31: print(f'WAR w={w:2d} n={f:8d} d2={int(d2[f-1])} count={c}', flush=True)
for (w, c, f) in per2:
    if w >= 15: print(f'TWIN d={w:2d} n={f:8d} d3={int(d3[f-1])} count={c}', flush=True)

print('\n=== census receipts (full periods, +1 for n=0) ===')
for w in (10, 12, 14):
    print(f'|M_{w}| mod 3^{w}: {int((d3[:3**w-1]>=w).sum())+1} (expect {2**w})', flush=True)
for w in (8, 10, 12):
    print(f'|M2_{w}| mod 4^{w}: {int((d2[:4**w-1]>=w).sum())+1} (expect {2**w})', flush=True)
for dd in range(1, 7):
    print(f'joint census mod 12^{dd}: {int((jmin[:12**dd-1]>=dd).sum())+1} (expect {4**dd})', flush=True)

print(f'\nTOTAL TIME {time.time()-t0:.1f}s', flush=True)
