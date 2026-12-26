#!/usr/bin/env python3
"""KE-01 anomaly census + zero-tail analysis (Tasks 2 and 3).

Loads engine results; verifies on ALL (v,sigma) of the sweep:
  ZT-LAW (binomial window theorem, proved in report S3):
    v = 3^a u, a = v_3(v), u_{t} = (4^{3^t}-1)/3^{t+1} (LTE units):
    first2(4^{3v+sig}) = a+2+jw  if jw <= a+1,   else >= 2a+4,
    jw = first 2-trit of (4^sig * u * u_{a+1} mod 3^{a+2}).
  PARENT-ZT: first2(4^v) = a+1+jb if jb <= a, else >= 2a+2,
    jb = first 2-trit of (u*u_a mod 3^{a+1}).
  SIGMA-0 DELAY LAW: if jb <= a then first2(4^{3v}) = first2(4^v) + 1.
Anatomy dump for every anomaly (first2 >= 20): factorization, classes,
quiet prefix, kill column, parent first2, delay, v-trit structure,
v_3, tail depth, walk j*-sequence.
"""
import time, pickle
from collections import Counter

P = "/home/z/breach-reports/K-work/KE-01/"
POW3 = [1] * 80
for j in range(1, 80):
    POW3[j] = POW3[j - 1] * 3

with open(P + "results.pkl", "rb") as f:
    D = pickle.load(f)
VMAX = D["VMAX"]; q0 = D["q0"]; q1 = D["q1"]; pp = D["pp"]
assert all(q0[v] > 0 and q1[v] > 0 and pp[v] > 0 for v in range(5, VMAX + 1)), "survivors present"

# ---- LTE units u_t, exact, t <= 13 ; U[a] = u_{a+1} mod 3^{a+2} ----
AMAX = 13
u = [0] * (AMAX + 2)
for t in range(0, AMAX + 2):
    u[t] = ((1 << (2 * 3 ** t)) - 1) // POW3[t + 1]   # 4^{3^t} = 2^{2*3^t}
# banked receipt: u* mod 3^20 = 235352482 ; modular recursion for u*
N20 = 20
uk = 1  # u_0 = 1
M = POW3[N20 + 2]
for t in range(0, 40):
    A = pow(4, 3 ** t, POW3[N20 + 3])
    uk = (uk * ((A * A + A + 1) // 3)) % M
ustar = uk % POW3[N20]
print(f"u* mod 3^20 (modular recursion) = {ustar}  banked = 235352482  match = {ustar == 235352482}")
for a in range(0, AMAX):
    print(f"u_{a+1} == u_{a} mod 3^{a+1}: {u[a+1] % POW3[a+1] == u[a] % POW3[a+1]}   "
          f"u_{a+1} == u* mod 3^{a+2}: {u[a+1] % POW3[a+2] == ustar % POW3[a+2]}")

def first2trit(w, width):
    """first index j<width with trit_j(w)==2, else width (window-quiet sentinel)."""
    for j in range(width):
        if w % 3 == 2:
            return j
        w //= 3
    return width

t0 = time.time()
# ---- global law verification + census accumulators ----
zt_ok = 0; zt_bad = 0
pzt_ok = 0; pzt_bad = 0
d0_ok = 0; d0_bad = 0
jw_hist = Counter(); jw_quiet = Counter()
tail_depth = Counter(); within = 0; on_tail = 0
delay_hist0 = Counter(); delay_hist1 = Counter()
a_of = [0] * (VMAX + 1)
# global first2 histogram (for the model table)
fhist = Counter()

def trit_len(x):
    n = 1
    while x >= POW3[n]:
        n += 1
    return n

for v in range(5, VMAX + 1):
    x = v; a = 0
    while x % 3 == 0:
        x //= 3; a += 1
    uu = x
    a_of[v] = a
    W = POW3[a + 2]
    # parent law
    wb = (uu * u[a]) % POW3[a + 1]
    jb = first2trit(wb, a + 1)
    p = pp[v]
    if jb <= a:
        pzt_ok += (p == a + 1 + jb); pzt_bad += (p != a + 1 + jb)
    else:
        pzt_ok += (p >= 2 * a + 2); pzt_bad += (p < 2 * a + 2)
    for sig, arr in ((0, q0), (1, q1)):
        w = (4 ** sig * uu * u[a + 1]) % W   # 4^sig * u * u_{a+1}
        jw = first2trit(w, a + 2)
        q = arr[v]
        if jw <= a + 1:
            zt_ok += (q == a + 2 + jw); zt_bad += (q != a + 2 + jw)
        else:
            zt_ok += (q >= 2 * a + 4); zt_bad += (q < 2 * a + 4)
        jw_hist[(sig, jw if jw <= a + 1 else a + 2)] += 1
        fhist[q] += 1
        # tail classification
        L = trit_len(v); tstar = q - 2
        if tstar >= L:
            on_tail += 1; tail_depth[tstar - L] += 1
        else:
            within += 1; tail_depth[tstar - L] += 1
        d = q - p
        (delay_hist0 if sig == 0 else delay_hist1)[d] += 1
    # sigma-0 delay law
    if jb <= a:
        d0_ok += (q0[v] == p + 1); d0_bad += (q0[v] != p + 1)

print(f"\nZT-LAW  (face):  verified {zt_ok} / {zt_ok+zt_bad}  (both faces, v=5..{VMAX})")
print(f"PARENT-ZT (base): verified {pzt_ok} / {pzt_ok+pzt_bad}  (v=5..{VMAX})")
print(f"SIGMA-0 DELAY LAW (q0 == p+1 when jb<=a): {d0_ok} / {d0_ok+d0_bad}")

print("\ndelay q-p histograms (delta: sigma0 count, sigma1 count):")
keys = sorted(set(delay_hist0) | set(delay_hist1))
print("  " + "  ".join(f"{k}:{delay_hist0.get(k,0)}/{delay_hist1.get(k,0)}" for k in keys))

print(f"\ntail classification: deaths within v-trits (t*<L): {within}   on zero tail (t*>=L): {on_tail}")
print("tail depth t*-L histogram (neg = within-trits):")
for k in sorted(tail_depth):
    print(f"  t*-L = {k:3d}: {tail_depth[k]:8d}")

# ---- model table: P(first2 >= q) vs (2/3)^(q-2) ----
print("\nobserved vs tree model  (n = 2*(VMAX-4) K):")
n = 2 * (VMAX - 4)
print("  q   #(first2>=q)   emp P        model (2/3)^(q-2)")
cum = 0
ge = sorted(fhist.items(), reverse=True)
for qq in range(2, 40):
    c = sum(cnt for qv, cnt in ge if qv >= qq)
    print(f"  {qq:2d}  {c:10d}  {c/n:.3e}  {(2/3)**(qq-2):.3e}")

# ---- anomaly anatomy ----
try:
    from sympy import factorint
    HAVE_SYMPY = True
except Exception:
    HAVE_SYMPY = False

ano = [(v, 0, q0[v]) for v in range(5, VMAX + 1) if q0[v] >= 20] + \
      [(v, 1, q1[v]) for v in range(5, VMAX + 1) if q1[v] >= 20]
ano.sort(key=lambda t: (-t[2], t[0], t[1]))

def jstar(t, sig, mu):
    d = (pow(4, 3 * mu + sig, POW3[t + 3]) // POW3[t + 2]) % 3
    return (2 - d) % 3

def walk_anatomy(m, sig, tstar):
    """j* values and margins (m_t - j*) mod 3 along surviving levels."""
    mu, t, mt = 0, 0, m % 3
    js = []; mg = []
    while t < tstar:
        j = jstar(t, sig, mu)
        js.append(j); mg.append((mt - j) % 3)
        mu += mt * POW3[t]; t += 1; mt = (m // POW3[t]) % 3
    jhit = jstar(tstar, sig, mu)  # must equal m_{t*}
    return js, mg, jhit

def trits(x):
    ds = []
    while x:
        x, r = divmod(x, 3)
        ds.append(r)
    return ds or [0]

with open(P + "anomalies_full.txt", "w") as f:
    f.write("# KE-01 anomaly anatomy (all K=3v+sig in sweep with first2 >= 20), sorted by first2 desc\n")
    f.write("# fields: v sig K q=first2(4^K) t*=q-2 p=first2(4^v) delay=q-p | a=v3(v) u=v/3^a u%3 L=tritlen(v) taildepth=t*-L | jw | fact(K) | fact(v) | prefix(4^K trits 0..q-1, LSB first) | trits(v) | K mod 3^j (j=2..min(q+2,14))\n")
    for (v, sig, q) in ano:
        K = 3 * v + sig
        tstar = q - 2
        p = pp[v]
        x = v; a = 0
        while x % 3 == 0:
            x //= 3; a += 1
        uu = x
        L = trit_len(v)
        w = (4 ** sig * uu * u[a + 1]) % POW3[a + 2]
        jw = first2trit(w, a + 2)
        js, mg, jhit = walk_anatomy(v, sig, tstar)
        # sanity: jhit must equal trit_{t*}(v) (the death level), and margins nonzero
        assert jhit == (v // POW3[tstar]) % 3 and all(m != 0 for m in mg)
        pref = []
        R = pow(4, K, POW3[q])
        for j in range(q):
            pref.append(R % 3); R //= 3
        fk = str(dict(factorint(K))) if HAVE_SYMPY else "n/a"
        fv = str(dict(factorint(v))) if HAVE_SYMPY else "n/a"
        cls = [K % POW3[j] for j in range(2, min(q + 2, 14) + 1)]
        f.write(f"{v} {sig} {K} {q} {tstar} {p} {q-p} | {a} {uu} {uu%3} {L} {tstar-L} | {jw if jw<=a+1 else 'WQ'} | {fk} | {fv} | {''.join(map(str,pref))} | {''.join(map(str,trits(v)))} | {cls} | j*={['%d'%j for j in js]} margins={mg}\n")

print(f"\nanatomy written: {len(ano)} anomalies -> anomalies_full.txt")

# anomaly aggregates
print("\n=== ANOMALY AGGREGATES (first2>=20) ===")
acc = Counter(a_of[v] for (v, s, q) in ano)
base = Counter(a_of[v] for v in range(5, VMAX + 1))
print("v_3(v)=a : #anomalies : #all v (base rate) : enrichment x")
for a in range(0, 14):
    if base.get(a):
        print(f"  a={a:2d}: {acc.get(a,0):5d} : {base[a]:7d} : {acc.get(a,0)/base[a]*1e6:.2f} per million")
adm = Counter((q - pp[v]) for (v, s, q) in ano)
print("anomaly delays:", dict(sorted(adm.items())))
au = Counter(((v // POW3[a_of[v]]) % 3) for (v, s, q) in ano)
print("anomaly u%3 distribution (u=v/3^a):", dict(au))
td = Counter((q - 2) - trit_len(v) for (v, s, q) in ano)
print("anomaly tail depth t*-L:", dict(sorted(td.items())))
ap = Counter(pp[v] >= x for (v, s, q) in ano)
print(f"anomaly parents with first2(4^v)>=10: {sum(1 for (v,s,q) in ano if pp[v]>=10)}, >=15: {sum(1 for (v,s,q) in ano if pp[v]>=15)}, >=20: {sum(1 for (v,s,q) in ano if pp[v]>=20)} of {len(ano)}")
b10 = sum(1 for v in range(5, VMAX+1) if pp[v] >= 10)
print(f"base rate first2(4^v)>=10 among all v: {b10} of {VMAX-4}")
wq = 0
# window-quiet among anomalies
wqct = 0
for (v, s, q) in ano:
    x = v; a = 0
    while x % 3 == 0:
        x //= 3; a += 1
    wv = (4 ** s * x * u[a + 1]) % POW3[a + 2]
    if first2trit(wv, a + 2) == a + 2:
        wqct += 1
print(f"anomalies whose window is QUIET (q >= 2a+4 route): {wqct} of {len(ano)}")

# families
print("\n=== FAMILY TABLES ===")
print("v = 3^a (u=1): predicted q = a+2+first2trit(4^sig*u_{a+1}, a+2)")
for a in range(0, 13):
    v = 3 ** a
    if v < 5 or v > VMAX:
        continue
    pred = []
    for sig in (0, 1):
        w = (4 ** sig * u[a + 1]) % POW3[a + 2]
        pred.append(a + 2 + first2trit(w, a + 2))
    got = (q0[v], q1[v])
    print(f"  a={a:2d} v={v:8d}: pred sigma0={pred[0]} sigma1={pred[1]}  engine={got}"
          f"  match={(got[0]==pred[0], got[1]==pred[1])}")
print("v = 2*3^a (u=2, gate law => q = a+2 exactly, both faces):")
for a in range(0, 12):
    v = 2 * 3 ** a
    if v > VMAX: break
    if v < 5: continue
    print(f"  a={a:2d} v={v:8d}: engine sigma0={q0[v]} sigma1={q1[v]}  (pred {a+2})")

print(f"\ncensus time: {time.time()-t0:.1f}s")
print("CENSUS COMPLETE")
