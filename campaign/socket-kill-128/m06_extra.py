import numpy as np
P = print
# u* ladder (DOSSIER §1)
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
L = 30; M = 3**L
u = ustar % M
n = np.arange(1, 10**6 + 1, dtype=np.int64)
uhi = u >> 15; ulo = u & 32767
B = (((n * uhi) % M) << 15) % M
t = (B + n * ulo) % M
okk = np.ones(10**6, dtype=bool); dep = np.zeros(10**6, dtype=np.int64)
for j in range(L):
    okk &= (((t // (3**j)) % 3) < 2); dep += okk

P("small-n special depths (IFS integers 7,21,63,97 in M_12):")
for nn in (2, 3, 5, 6, 7, 9, 10, 21, 63, 97):
    P("  dep(%d) = %d" % (nn, dep[nn-1]))
P("small-w champions (n<=1e6):")
for w in range(8, 20):
    ia = np.nonzero(dep >= w)[0]; ib = np.nonzero(dep == w)[0]
    P("  w=%2d first(dep>=w)=%6d first(dep==w)=%6d" % (w, n[ia[0]], n[ib[0]] if len(ib) else -1))
P("per-level kill ratio S(w)/S(w-1), N=1e6, w=8..24:")
P("  " + " ".join("%.3f" % ((dep >= w).sum() / max(1, (dep >= w-1).sum())) for w in range(8, 25)))
Ns = sorted(set([10, 30, 100, 300, 1000, 3000, 10**4, 3*10**4, 10**5, 3*10**5, 10**6]))
dm = [int(dep[:N].max()) for N in Ns]
for lo in (10, 1000):
    xs = [np.log(N)/np.log(1.5) for N in Ns if N >= lo]
    ys = [v for N, v in zip(Ns, dm) if N >= lo]
    sl, ic = np.polyfit(xs, ys, 1)
    r2 = 1 - ((np.array(ys)-(sl*np.array(xs)+ic))**2).sum()/((np.array(ys)-np.mean(ys))**2).sum()
    P("fit N>=%d: dmax = %.3f*log_{3/2}N + %.2f (R2=%.3f)" % (lo, sl, ic, r2))
P("decade slopes: " + " ".join("1e%d->1e%d: %.2f" % (e, e+1, (dm[i+1]-dm[i])/(np.log(10)/np.log(1.5)))
      for i, e in enumerate(range(1, 6))))
P("dmax-log1.5(N) residual at N>=3000: %s" % " ".join("%+0.1f" % (v-np.log(N)/np.log(1.5)) for N, v in zip(Ns, dm) if N >= 3000))
# second-deepest at 1e6 for the record
o = np.argsort(dep)[::-1]
P("top depths n<=1e6: " + " ".join("(n=%d,d=%d)" % (n[i], dep[i]) for i in o[:5]))
