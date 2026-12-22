# M06 PART 2e — integer transport of the Riesz witnesses + depths (receipts).
# x_n = n*u* mod 3^L for n <= 10^6; depths to 45 via 3-chunk int64 arithmetic.
import numpy as np, sys
sys.path.insert(0, '/home/z/my-project/socketwar')
from m06_engine import E_list, USTAR, check_ustar

assert check_ustar()
D = 45                       # depth horizon
B = 3**15                    # chunk base
U45 = USTAR % 3**D
c = [U45 % B, (U45 // B) % B, (U45 // B**2) % B]

def mulmod_digits(nvec, cof):
    """digits (D,) per n of n*cof mod 3^D; cof < 3^D given as 3 chunks."""
    c0, c1, c2 = cof
    t = nvec * c0
    b0 = t % B; carry = t // B
    t = nvec * c1 + carry
    b1 = t % B; carry = t // B
    t = nvec * c2 + carry
    b2 = t % B
    blocks = [b0, b1, b2]
    dig = np.empty((len(nvec), D), dtype=np.int8)
    for i, blk in enumerate(blocks):
        b = blk.copy()
        for j in range(15):
            dig[:, i*15 + j] = b % 3
            b //= 3
    return dig

def depths_from(dig):
    ok = (dig <= 1)
    # depth = length of prefix all-True per row
    d = np.where(~ok, 0, 1).cumprod(axis=1) if False else None
    # prefix product: 1 while all previous ok
    pref = np.cumprod(ok.astype(np.int8), axis=1)
    depth = pref.sum(axis=1)
    # if all 45 ok, depth = 45 (capped)
    return depth

NMAX = 10**6
nvec = np.arange(1, NMAX + 1, dtype=np.int64)

def random_unit45(seed):
    rng = np.random.default_rng(seed)
    d = rng.integers(0, 3, D)
    d[0] = rng.integers(1, 3)          # unit
    x = sum(int(dj) * 3**j for j, dj in enumerate(d))
    return [x % B, (x // B) % B, (x // B**2) % B]

def report(cof, label, ustar_mode=True):
    dig = mulmod_digits(nvec, cof)
    dep = depths_from(dig)
    print(f"-- {label} --")
    print("champion table (first n reaching depth w):")
    firsts = {}
    for w in range(10, D + 1):
        idx = np.where(dep >= w)[0]
        if len(idx): firsts[w] = int(nvec[idx[0]])
        else: firsts[w] = None
    line = []
    for w in range(10, 36):
        line.append(f"w{w}:{firsts[w]}")
    print("  " + " ".join(line))
    for W in (10, 25, 30, 33, 34, 35, 40, 45):
        cnt = int((dep >= W).sum())
        print(f"  survivors at level {W:2d} among n<=10^6: {cnt}")
    hN = {}
    for k in range(1, 7):
        N = 10**k
        hN[N] = int(dep[:N].max())
        import math
        print(f"  h(10^{k}) = max depth = {hN[N]},  log_1.5(10^{k}) = "
              f"{math.log(N)/math.log(1.5):.2f},  h - log_1.5 = {hN[N]-math.log(N)/math.log(1.5):+.2f}")
    return dep

dep_ustar = report(c, "u* (digits verified vs dossier)")
# cross-check depth vs direct python for 20 random n
rng = np.random.default_rng(7)
for n in rng.integers(1, NMAX + 1, 20):
    x = (int(n) * U45) % 3**D
    d = 0
    while d < D and x % 3 <= 1: x //= 3; d += 1
    assert d == dep_ustar[int(n) - 1]
print("depth cross-check (20 random n, big-int recompute): OK")
print("dossier champions w=20:2037 w=24:36999 w=27:5215 w=30:140805 -> mine:",
      dep_ustar[2036], dep_ustar[36998], dep_ustar[5214], dep_ustar[140804])

dep_r1 = report(random_unit45(11), "Haar-random unit seed 11", ustar_mode=False)
dep_r2 = report(random_unit45(22), "Haar-random unit seed 22", ustar_mode=False)

np.save('/home/z/my-project/socketwar/dep_ustar.npy', dep_ustar)
np.save('/home/z/my-project/socketwar/dep_rand1.npy', dep_r1)
np.save('/home/z/my-project/socketwar/dep_rand2.npy', dep_r2)
