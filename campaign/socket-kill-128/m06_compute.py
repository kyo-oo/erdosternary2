import numpy as np
P = print
def sec(s): P("\n" + "="*72 + "\n" + s + "\n" + "="*72)

# ============ u* (DOSSIER §1 ladder, PREC=66 -> exact mod 3^65) ============
PREC = 66; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sg):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sg * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % M3; k += 1
ustar = L4 // 3
assert L4 % 3 == 0
DS = "121022010212101121000120012010002120112102000111102110102201"
ds = "".join(str((ustar // 3**i) % 3) for i in range(60))
P("u* receipts: mod3^20=%d %s | digits60 %s | mod9=7:%s | mod2187=664:%s" % (
    ustar % 3**20, "OK" if ustar % 3**20 == 235352482 else "FAIL",
    "OK" if ds == DS else "FAIL", ustar % 9 == 7, ustar % 2187 == 664))

# ============ PART 1: Fourier of 1_{E_k} on Z/3^k, k=1..7 ============
sec("PART1 hat{1_Ek}(d): direct sum vs closed form prod_{i<k}(1+w^{-d*3^i})")
HATS = {}
for kk in range(1, 8):
    q = 3**kk
    E = np.array([x for x in range(q) if all((x // (3**i)) % 3 < 2 for i in range(kk))], dtype=np.int64)
    assert len(E) == 2**kk
    d = np.arange(q, dtype=np.int64)
    hat = np.exp(-2j*np.pi * ((np.outer(d, E) % q) / q)).sum(axis=1)
    hp = np.ones(q, dtype=complex)
    for i in range(kk):
        hp *= 1.0 + np.exp(-2j*np.pi * (((d * 3**i) % q) / q))
    e1 = float(np.abs(hat - hp).max())
    HATS[kk] = hat
    ab = np.abs(hat)
    par = abs(float((ab**2).sum()) - q * (2**kk)) / (q * (2**kk))
    nz = ab.copy(); nz[0] = 0.0
    dm = int(nz.argmax())
    P("k=%d |E|=2^%-2d hat(0)=%.0f  max_{d>0}|hat|=%.4f at d=%d (3^{k-1}? %s) ratio=%.4f  |hat(3^{k-1})|=%.4f  prodErr=%.1e  parsevalRel=%.1e" % (
        kk, kk, ab[0], nz.max(), dm, dm == 3**(kk-1), nz.max()/(2**kk), ab[3**(kk-1)], e1, par))
e = 0.0
for kk in range(2, 8):
    for t in range(1, kk):
        qq = 3**(kk - t); u_ = np.arange(qq, dtype=np.int64)
        e = max(e, float(np.abs(HATS[kk][(3**t * u_) % (3**kk)] - 2.0**t * HATS[kk-t][u_]).max()))
P("self-sim hat_k(3^t u) = 2^t hat_{k-t}(u): maxErr = %.1e" % e)

# ============ PART 2: extinction, L=30, n <= 1e6 ============
sec("PART2 digit-witness extinction, L=30, n<=1e6 (u* exact to 3^65)")
L = 30; M = 3**L
u = ustar % M
P("u* mod 3^30 = %d" % u)
n = np.arange(1, 10**6 + 1, dtype=np.int64)
uhi = u >> 15; ulo = u & 32767
B = (((n * uhi) % M) << 15) % M          # int64-safe: <=6.8e18
t = (B + n * ulo) % M
okk = np.ones(10**6, dtype=bool); dep = np.zeros(10**6, dtype=np.int64)
for j in range(L):
    okk &= (((t // (3**j)) % 3) < 2); dep += okk
P("sanity: dep(1)=%d dep(3)=%d (u* digits 1,2 / 0,1,2)" % (dep[0], dep[2]))
dmax5 = int(dep[:10**5].max()); dmax6 = int(dep.max())
P("max depth: n<=1e5 -> %d | n<=1e6 -> %d" % (dmax5, dmax6))
chA = {}; chB = {}
for w in range(1, dmax6 + 1):
    ia = np.nonzero(dep >= w)[0]; chA[w] = int(n[ia[0]])
    ib = np.nonzero(dep == w)[0]; chB[w] = int(n[ib[0]]) if len(ib) else -1
DOS = {20:2037, 21:6111, 22:4111, 23:12333, 24:36999, 25:10363, 26:31089,
       27:5215, 28:15645, 29:46935, 30:140805}
mA = all(chA[w] == v for w, v in DOS.items())
mB = all(chB.get(w) == v for w, v in DOS.items())
P("DOSSIER champions w=20..30: convA(first dep>=w) 11/11 match: %s | convB(first dep==w) match: %s" % (mA, mB))
for w in range(18, dmax6 + 1):
    P("  w=%2d first(dep>=w)=%7d first(dep==w)=%7d  dossier=%s" % (w, chA[w], chB[w], DOS.get(w, "-")))
for N in (10**5, 10**6):
    S = [int((dep[:N] >= w).sum()) for w in range(0, dmax6 + 2)]
    P("S(w), N=%d: %s" % (N, " ".join("%d:%d" % (w, S[w]) for w in range(1, dmax6 + 1))))
N = 10**6
ws = np.arange(4, 27)
yS = np.log(np.maximum(1.0, np.array([(dep[:N] >= w).sum() for w in ws], dtype=float)))
base = float(np.exp(np.polyfit(ws, yS, 1)[0]))
P("survivor fit S(w) ~ N*base^w on w=4..26: base = %.4f  (2/3 = 0.6667)" % base)
P("S(w)*(3/2)^w/N, N=1e6: " + " ".join("%.2f" % ((dep[:N] >= w).sum() * (1.5**w) / N) for w in range(8, 27)))
wb = np.array([w for w in range(10, dmax6) if chB.get(w, -1) > 0], dtype=float)
mb = np.array([chB[int(w)] for w in wb], dtype=float)
sl2 = float(np.polyfit(wb, np.log(mb), 1)[0])
cw = mb / 1.5**wb
P("champion(convB) trend: d ln m/dw = %.4f vs ln(3/2) = %.4f; c_w = m_w/1.5^w in [%.3f, %.3f], median %.3f" % (
    sl2, np.log(1.5), cw.min(), cw.max(), float(np.median(cw))))

# ============ PART 2b: literal L=8..14, independent full-table engine ============
sec("PART2b literal L=8..14 (independent residue-table engine + per-n crosscheck)")
n5 = np.arange(1, 10**5 + 1, dtype=np.int64)
for Lc in range(8, 15):
    q = 3**Lc
    r = np.arange(q, dtype=np.int64)
    dl = np.zeros(q, dtype=np.int8); ok = np.ones(q, dtype=bool)
    for j in range(Lc):
        ok &= (((r // (3**j)) % 3) < 2); dl += ok
    uc = ustar % q
    dL = dl[(n5 * uc) % q].astype(np.int64)
    ag = bool(np.array_equal(dL, np.minimum(dep[:10**5], Lc)))
    P("L=%2d: maxd(1e5)=%d maxd(1e6)=%d survivors@cap(1e5)=%d (1e6)=%d  per-n crosscheck vs L=30 run: %s" % (
        Lc, int(dL.max()), min(dmax6, Lc), int((dep[:10**5] >= Lc).sum()), int((dep >= Lc).sum()),
        "OK" if ag else "FAIL"))

# ============ PART 3a: decay fit dmax(N) vs log_{3/2} N ============
sec("PART3a decay fit: max_{n<=N} d(n) vs log_{3/2} N")
Ns = sorted(set([10, 30, 100, 300, 1000, 3000, 10**4, 3*10**4, 10**5, 3*10**5, 10**6]))
dm = [int(dep[:N].max()) for N in Ns]
for N, v in zip(Ns, dm):
    P("  N=%7d dmax=%2d  log_{3/2}N=%6.2f  dmax-log=%+5.2f" % (N, v, np.log(N)/np.log(1.5), v - np.log(N)/np.log(1.5)))
x = np.log(np.array(Ns, float)) / np.log(1.5); y = np.array(dm, float)
sl, ic = np.polyfit(x, y, 1)
r2 = 1 - ((y - (sl*x + ic))**2).sum() / ((y - y.mean())**2).sum()
P("fit: dmax = %.3f * log_{3/2}N + %.2f  (R2=%.3f); slope vs banked 1.000; c = 1.5^(-icpt) = %.3f" % (sl, ic, r2, 1.5**(-ic)))

# ============ PART 3b: Riesz-product witness ============
sec("PART3b Riesz witness rho_w(x)=prod_{j<=w}(1+e^{-2pi i (x mod 3^j)/3^j})/2 at x=n*u*")
sec("|rho_w(x)| = prod_{j<=w} |cos(pi*(x mod 3^j)/3^j)|, n<=1e5, D_w = {n: d(n)>=w}")
t5 = t[:10**5]
AR = {}
for w in range(1, 13):
    v = np.ones(10**5)
    for j in range(1, w + 1):
        v *= np.abs(np.cos(np.pi * ((t5 % (3**j)) / (3.0**j))))
    AR[w] = v
P("w | S_dig(w) | min|rho|on D_w | median | max|rho|on D_w | max|rho| OFF D_w | kept@theta=min | frac of D_w in equal-kill top-set")
for w in (4, 6, 8, 10, 12):
    D = (dep[:10**5] >= w); S = int(D.sum())
    a = AR[w]
    mn = float(a[D].min()); md = float(np.median(a[D])); mx = float(a[D].max()); mo = float(a[~D].max())
    kept = int((a >= mn).sum())
    kth = max(1, int(round(10**5 * (2.0/3.0)**w)))
    th = np.sort(a)[::-1][kth - 1]
    fr = float((a[D] >= th).mean())
    P("%2d %6d   %.2e  %.4f  %.4f   %.4f   %6d   %.4f" % (w, S, mn, md, mx, mo, kept, fr))
q10 = 3**10
n1 = (((q10 - 1) // 2) * inv(ustar % q10, q10)) % q10
ver = all((n1 * ustar) % (3**j) == (3**j - 1) // 2 for j in range(1, 11))
r1 = 1.0
for j in range(1, 11):
    r1 *= abs(np.cos(np.pi * ((n1 * ustar) % (3**j)) / (3.0**j)))
n0 = 3**9
r0 = 1.0
for j in range(1, 11):
    r0 *= abs(np.cos(np.pi * ((n0 * ustar) % (3**j)) / (3.0**j)))
P("all-ones branch: n=%d (<3^10=%d), d(n)=%d, n*u* mod 3^j==(3^j-1)/2 all j<=10: %s, |rho_10(n)|=%.2e  [median |rho_10| over all n: %.2e]" % (
    n1, q10, int(dep[n1-1]), ver, r1, float(np.median(AR[10]))))
P("zero branch: n=3^9=%d, d(n)=%d, |rho_10(n)|=%.3f (near max)" % (n0, int(dep[n0-1]), r0))
am = int(AR[10].argmax())
P("argmax_n |rho_10|: n=%d, d(n)=%d, |rho_10|=%.3f" % (am + 1, int(dep[am]), float(AR[10][am])))
P("typical |rho_w| median all n: " + " ".join("w%d:%.4f" % (w, float(np.median(AR[w]))) for w in (4, 8, 12)))
