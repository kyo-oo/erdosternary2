# M06 PART 2g (v2, FIXED chunking) — plateau structure + envelope exits, L<=39.
import numpy as np, sys, math
sys.path.insert(0, '/home/z/my-project/socketwar')
from m06_engine import USTAR, check_ustar

assert check_ustar()
CSTAR = 0.560683
D = 45; B15 = 3**15

def R2(x, L):
    out = np.ones_like(x, dtype=np.float64)
    for m in range(1, L + 1):
        out *= 1.0 + np.cos(4 * np.pi * (x % (3**m)) / 3**m)
    return out

def x_mod(nv, cof, L):
    """nv * cof mod 3^L, int64-safe via 15-digit 3-chunks of cof mod 3^45."""
    ML = 3**L
    if L <= 18:                       # direct: nv*cof <= 1e6*3^18 = 3.9e14 < 2^63
        return (nv * (cof % ML)) % ML
    u = cof % (B15**3)                # u < 3^45
    c0, c1, c2 = u % B15, (u // B15) % B15, u // B15**2   # c2 < 3^15
    t = nv * c0; b0 = t % B15; carry = t // B15
    t = nv * c1 + carry; b1 = t % B15; carry = t // B15
    t = nv * c2 + carry; b2 = t % B15
    # assemble mod 3^L (avoid overflow; chunks above 3^L contribute 0)
    if L <= 15:
        return b0 % ML
    if L <= 30:
        return b0 + B15 * (b1 % (3**(L - 15)))
    return b0 + B15 * b1 + B15**2 * (b2 % (3**(L - 30)))

# verify chunked vs direct at L=18 and vs python big-int at L=39
nv_test = np.array([1, 7, 443, 5215, 656543, 999983], dtype=np.int64)
for L in (18, 24, 39):
    xs = x_mod(nv_test, USTAR % 3**D, L)
    for i, n in enumerate(nv_test):
        assert int(xs[i]) == (int(n) * USTAR) % 3**L, (L, n)
print("x_mod verified vs python big-int (L=18,24,39)")

NMAX = 10**6
nall = np.arange(1, NMAX + 1, dtype=np.int64)
prim = nall % 3 != 0
nvec = nall[prim]
dep = np.load('/home/z/my-project/socketwar/dep_ustar.npy')[prim]

def transport(cof, label):
    print(f"\n===== {label}: primitive (3!|n), n <= 10^6 =====")
    print(f"{'L':>3} {'log2maxR2-L':>12} {'argmax n':>9}")
    plateaus = []
    prev_c = None
    exits = np.zeros(len(nvec), dtype=np.int64)
    argn = {}
    for L in range(8, 40):
        x = x_mod(nvec, cof, L)
        r2 = R2(x, L)
        i2 = int(np.argmax(r2)); c = math.log2(r2[i2]) - L
        exits = np.maximum(exits, np.where(r2 >= CSTAR, L, 0))
        argn.setdefault(round(c, 3), []).append((L, int(nvec[i2])))
        if prev_c is None or abs(c - prev_c) > 0.01:
            plateaus.append([c, L, L, int(nvec[i2])])
            prev_c = c
        else:
            plateaus[-1][2] = L
    print("plateaus of maxR2 = 2^L * c  (c drops at Dirichlet-approximant depths):")
    for c, lo, hi, n in plateaus:
        print(f"   L={lo:>2d}..{hi:<2d}: c = 2^{c:+.3f} = {2**c:.5f}   argmax n = {n}")
    # all distinct argmax n with their L-ranges from argn map
    seen = {}
    for c, lst in argn.items():
        ns = {}
        for (L, n) in lst: ns.setdefault(n, []).append(L)
        for n, Ls in ns.items(): seen[n] = (min(Ls), max(Ls), c)
    print("distinct argmax n (L-range, c):")
    for n in sorted(seen, key=lambda n: seen[n][0]):
        lo, hi, c = seen[n]
        print(f"   n={n:>7d}: L={lo}..{hi}, c=2^{c:+.3f}")
    ie = int(np.argmax(exits))
    print(f"envelope-exit champion: n={nvec[ie]} in {{R2>=c*}} up to L={exits[ie]}")
    print(f"primitive n in envelope at L=39: {int((exits >= 39).sum())} "
          f"(fraction {int((exits >= 39).sum())/len(nvec):.4f})")
    print(f"deepest CLEAN primitive level: {int(dep.max())}")
    return exits

ex_ustar = transport(USTAR % 3**D, "u*")
rng = np.random.default_rng(77)
d = rng.integers(0, 3, D); d[0] = rng.integers(1, 3)
rcof = sum(int(dj) * 3**j for j, dj in enumerate(d))
ex_rand = transport(rcof, "Haar-random unit seed 77")

# Haar-x envelope fraction (full scan, L=14) for comparison
L = 14; N = 3**L
x = np.arange(N, dtype=np.int64)
r2 = R2(x, L)
print(f"\nHaar envelope fraction |{{R2_L >= c*}}|/3^L at L=14: {(r2 >= CSTAR).mean():.5f}")
print(f"  (E_14 fraction = (2/3)^14 = {(2/3)**L:.5f})")
