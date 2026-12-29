#!/usr/bin/env python3
"""Task 4: the scale condition.  For K in [5, KMAX]: admissible decompositions K = a + 3^s j
(3^s <= K, digit_s(K) != 0, 4^a < 3^(s+1)), and the order-r tests (r = 1, 2, 3):
  order 1 (linear socket): D(4^a j) <= s            (exact through position 2s+1)
  order 2: 4^a (1 + W + W^2/2),  W = 3^(s+1) j u*, digit 2 at positions s+1..3s+1   (exact through 3s+1)
  order 3: 4^a (1 + W + W^2/2 + W^3/6), digit 2 at positions s+1..4s+2             (exact through 4s+2)
Ground truth: digits of 4^K itself (mod 3^60)."""
import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/D-01')
import core
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
L = 60
MOD = 3 ** L
C = core.Census(LIMB=13, NMAX=60)
U = core.ustar_series(64)

def v3(k):
    v = 0
    while k % 3 == 0:
        k //= 3; v += 1
    return v

def trunc(y, s, a, r, Lp):
    """4^a * sum_{k=0}^r W^k / k!  mod 3^Lp,  W = 3^(s+1) y.  (extra precision: W^k / 3^v loses v digits)"""
    Lp = Lp + r
    M = 3 ** Lp
    W = pow(3, s + 1, M) * (y % M) % M
    tot, Wk = 1, 1
    for k in range(1, r + 1):
        v = core.v3fact(k)
        Wk = Wk * W % M                      # W^k (valuation k(s+1) >= v)
        assert Wk % 3 ** v == 0
        unit = 1
        for m in range(2, k + 1):
            unit *= (m // 3 ** v3(m))
        tot = (tot + (Wk // 3 ** v) * pow(unit % M, -1, M)) % M
    return tot * pow(4, a, M) % 3 ** (Lp - r)

def digs(x, lo, hi):
    return [(x // 3 ** p) % 3 for p in range(lo, hi + 1)]

A = []
s = 1
while 3 ** s <= 2 * KMAX + 10:
    a = 0
    while 4 ** (a + 1) < 3 ** (s + 1):
        a += 1
    A.append(a)        # A[s-1] = max a with 4^a < 3^(s+1)
    s += 1

t0 = time.time()
n = dict(b0=0, b0_or_o1=0, b0_or_o1_or_o2=0, b0_or_o1_or_o2_or_o3=0, K=0, nodecomp=0, decomp=0, o1=0, o2=0, o3=0, actual=0, quiet60=0,
         decomp_not_o2_but_o3=0, decomp_not_o3=0,
         nodecomp_k2=0)
first2_hist = {}
gap = []        # (K, first2, s_max_admissible, 4*smax+2) for decomp & not o3
mism = 0
for K in range(5, KMAX + 1):
    n['K'] += 1
    x = pow(4, K, MOD)
    dd = digs(x, 0, L - 1)
    f2 = dd.index(2) if 2 in dd else None
    if f2 is None:
        n['quiet60'] += 1
    else:
        n['actual'] += 1
    # admissible decompositions
    adm = []
    kk = K
    s = 1
    smax_s = 0
    while 3 ** s <= K:
        a = K % 3 ** s
        if (K // 3 ** s) % 3 != 0 and a <= A[s - 1]:
            adm.append((s, a, (K - a) // 3 ** s))
        s += 1
    if not adm:
        n['nodecomp'] += 1
        if K % 3 == 2:
            n['nodecomp_k2'] += 1
        continue
    n['decomp'] += 1
    b0 = o1 = o2 = o3 = False
    for (s, a, j) in adm:
        y = j * U % 3 ** 60
        if 2 in digs(pow(4, a, MOD), 0, s):
            b0 = True
        daj = C.D(pow(4, a, 3 ** 50) * j)
        if daj is not None and daj <= s:
            o1 = True
        T2 = trunc(y, s, a, 2, 3 * s + 2)
        d2 = digs(T2, s + 1, 3 * s + 1)
        if any(d2[i] != dd[s + 1 + i] for i in range(2 * s + 1)):
            mism += 1
        if 2 in d2:
            o2 = True
        T3 = trunc(y, s, a, 3, 4 * s + 3)
        d3 = digs(T3, s + 1, 4 * s + 2)
        if any(d3[i] != dd[s + 1 + i] for i in range(3 * s + 2)):
            mism += 1
        if 2 in d3:
            o3 = True
    n['b0'] += b0; n['o1'] += o1; n['o2'] += o2; n['o3'] += o3
    n['b0_or_o1'] += (b0 or o1)
    n['b0_or_o1_or_o2'] += (b0 or o1 or o2)
    n['b0_or_o1_or_o2_or_o3'] += (b0 or o1 or o2 or o3)
    if not (b0 or o1 or o2 or o3):
        n['decomp_not_o3'] += 1
        gap.append((K, f2, max(s for s, _, _ in adm)))
print(f"# K in [5, {KMAX}]  [{time.time()-t0:.0f}s]   truncation/true-digit mismatches: {mism}")
for k_, v_ in n.items():
    print(f"{k_}: {v_}  ({v_ / n['K']:.6f})")
print("# among K with a decomposition:")
D_ = n['decomp']
print(f"  order-1 success {n['o1']/D_:.6f}  order-2 {n['o2']/D_:.6f}  order-3 {n['o3']/D_:.6f}")
print(f"# among all K: order-1 {n['o1']/n['K']:.6f} order-2 {n['o2']/n['K']:.6f} order-3 {n['o3']/n['K']:.6f}; "
      f"order-3 or no decomposition(=K=2 mod 3, dies mod 9): {(n['o3']+n['nodecomp'])/n['K']:.6f}")
print(f"# decomp, not order-3: {len(gap)}; first-2 position: min {min(g[1] for g in gap if g[1] is not None)} "
      f"max {max(g[1] for g in gap if g[1] is not None)}")
for g in gap[:15]:
    print("   K=%d first2=%s s_max=%d (4 s_max+2 = %d)" % (g[0], g[1], g[2], 4 * g[2] + 2))
import collections
print("# first-2 histogram (decomp, not order-3):", sorted(collections.Counter(g[1] for g in gap).items()))
