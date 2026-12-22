#!/usr/bin/env python3
# M09 stage 2: the distance table v_3(u* - best e/n), champions, baseline, extinction.
import time, math

PREC = 210
M = 3 ** PREC
def inv(a, m): return pow(a, -1, m)

def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0
for k in range(1, PREC + 5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
uinv = inv(ustar, M)

W = 45
MW = 3 ** W
uW = ustar % MW

def depth(n):
    t = n * uW % MW
    d = 0
    while d < W and t % 3 != 2:
        t //= 3
        d += 1
    return d

# dossier champion list (w=20..30) for cross-check
dossier = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363,
           26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}
print("[dossier-chk] depth of dossier champions:", flush=True)
for w in sorted(dossier):
    print("   w=%d n=%d depth=%d" % (w, dossier[w], depth(dossier[w])), flush=True)

t0 = time.time()
N = 5_000_000
best = {}     # w -> min n with depth(n) >= w
rec = 0
exact_first = {}  # w -> min n with depth(n) == w
for n in range(1, N + 1):
    t = n * uW % MW
    d = 0
    while d < W and t % 3 != 2:
        t //= 3
        d += 1
    if d > rec:
        for w in range(rec + 1, d + 1):
            best[w] = n
        rec = d
print("[scan] N=%d elapsed %.1fs; max depth seen = %d" % (N, time.time() - t0, rec), flush=True)

def v3(x):
    if x == 0: return 999
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

print("[champions] w  m_w  v3(m_w)  exact depth(m_w)  v_3(u*-e/m_w)=depth-v3  m_w/(1.5^w)", flush=True)
for w in sorted(best):
    m = best[w]
    dm = depth(m)
    assert dm >= w
    print("   %2d  %-8d %d      %-8d  %-8d  %.3f" % (w, m, v3(m), dm, dm - v3(m), m / 1.5 ** w), flush=True)

# baseline family: e = 1, n_w = least positive rep of u*^-1 mod 3^w
print("[baseline] w  n_w=rep(u*^-1 mod 3^w)  exact v_3(u* - 1/n_w) = v_3(n_w*u*-1)", flush=True)
for w in range(4, 21, 2):
    mw = 3 ** w
    n_w = uinv % mw
    val = (n_w * ustar - 1) % (3 ** 60)
    print("   %2d  %-14d  %d" % (w, n_w, v3(val)), flush=True)

print("[extinction] ln(1e11)/ln(1.5) = %.2f (banked: extinction 49/59/62, none past 62)"
      % math.log(1e11, 1.5), flush=True)
print("[extinction] ln(5e6)/ln(1.5)  = %.2f (this scan: max depth %d)"
      % (math.log(N, 1.5), rec), flush=True)

# sanity: champions are exactly the min-n in M_w
for w in (10, 20, 30):
    m = best[w]
    t = m * uW % (3 ** w)
    ok = all((t // 3 ** i) % 3 != 2 for i in range(w))
    print("[sanity] m_%d=%d in M_%d: %s" % (w, m, w, ok), flush=True)
