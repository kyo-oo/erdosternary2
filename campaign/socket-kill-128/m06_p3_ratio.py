# M06 PART 3 (v2) — ratio face: best approx u* ~ e/n, e in E_k (k<=14), n<=200
# max_e v3(nu*-e) = depth(nu*) if <14 else 14 + z14 (trailing zeros above digit 14)
import numpy as np, sys, math
sys.path.insert(0, '/home/z/my-project/socketwar')
from m06_engine import USTAR, check_ustar, E_list

assert check_ustar()
D = 45
U45 = USTAR % 3**D

def v3(x):
    v = 0
    while x % 3 == 0 and x: x //= 3; v += 1
    return v

def digits(x, L):
    return [(x // 3**j) % 3 for j in range(L)]

def best_E_approx(n, kmax=14):
    """max over e in E_kmax (as integer, digits 0/1 to kmax) of v3(n*u* - e)."""
    digs = digits((n * U45) % 3**D, D)
    d = 0
    while d < D and digs[d] <= 1: d += 1
    if d < kmax: return d, d
    # clean through kmax: e = nu* mod 3^kmax; agreement beyond = zero-run at kmax
    z = 0; j = kmax
    while j < D and digs[j] == 0: z += 1; j += 1
    return kmax + z, d

# verify the shortcut against brute force for n <= 60 (E_14 direct)
E14 = E_list(14)
for n in range(1, 61):
    bb = 0
    for e in E14:
        x = (n * U45 - e) % 3**D
        if x == 0: bb = D; break
        vv = 0
        while x % 3 == 0: x //= 3; vv += 1
        bb = max(bb, vv)
    s, d = best_E_approx(n)
    assert bb == s, (n, bb, s)
print("shortcut == brute force (E_14 direct), n <= 60: OK")

rows = []
for n in range(1, 201):
    t = v3(n)
    s, d = best_E_approx(n)
    e = (n * U45) % 3**14 if d >= 14 else (n * U45) % 3**min(d, 14)
    rows.append((n, s - t, e, t, d))
rows.sort(key=lambda r: (-r[1], r[0]))
print("\n== best-approximation table: max_{e in E_14} v3(u* - e/n), n <= 200 ==")
print("top 12 (ratio u* ~ e/n in E-rationals):")
for (n, Dn, e, t, d) in rows[:12]:
    print(f"  n={n:>3d} (v3={t}): v3(u*-e/n)={Dn:>2d}   e={e:>5d} = {np.base_repr(e, base=3)}_3")
bn, bD = rows[0][0], rows[0][1]
print(f"\nBEST n<=200: v3(u*-e/n) = {bD} at n={bn}; log_3({bn}) = {math.log(bn)/math.log(3):.2f}"
      f"  -> exponent D/log_3(n) = {bD/(math.log(bn)/math.log(3)):.2f}")
print(f"(for comparison: log_3(200) = {math.log(200)/math.log(3):.2f}, "
      f"log_1.5(200) = {math.log(200)/math.log(1.5):.2f})")

# random baselines
def rand_unit(seed):
    r = np.random.default_rng(seed)
    dd = r.integers(0, 3, D); dd[0] = r.integers(1, 3)
    return sum(int(dj) * 3**j for j, dj in enumerate(dd))
print("\n== random-unit baselines, best v3(x - e/n), e in E_14, n <= 200 ==")
for s in (101, 202, 303):
    X = rand_unit(s)
    bb = (0, 0)
    for n in range(1, 201):
        digs = digits((n * X) % 3**D, D)
        d = 0
        while d < D and digs[d] <= 1: d += 1
        z = 0; j = 14
        while d >= 14 and j < D and digs[j] == 0: z += 1; j += 1
        val = (d if d < 14 else 14 + z) - v3(n)
        if val > bb[0]: bb = (val, n)
    print(f"  seed {s}: best v3 = {bb[0]} at n={bb[1]}   (u*: {bD} at n={bn})")

# per-level survivors u* in E_k/n (k = 8..12), n <= 200
print("\n== E_k/n face: n <= 200 with u* in E_k/n  (== n*u* clean at k) ==")
dep = np.load('/home/z/my-project/socketwar/dep_ustar.npy')[:200]
for k in (8, 9, 10, 11, 12):
    surv = [n for n in range(1, 201) if dep[n-1] >= k]
    print(f"k={k:2d}: {surv}")

# universal plateau constant owner
print("\n== universal max-int plateau constant c(e) = lim R2_L(e)/2^L ==")
def R2v(x, L):
    out = 1.0
    for m in range(1, L + 1):
        out *= 1.0 + math.cos(4 * math.pi * ((x % 3**m) / 3**m))
    return out
bestc = (0, 0)
for e in range(1, 60000):
    if e % 3 == 0: continue
    c = R2v(e, 45) / 2**45
    if c > bestc[0]: bestc = (c, e)
print(f"argmax over unit e < 60000: e={bestc[1]}, c={bestc[0]:.5f} = "
      f"2^{math.log2(bestc[0]):.3f}, ternary {np.base_repr(bestc[1], base=3)}")

# Dirichlet riders: their e = nu* mod 3^45 and trailing structure
print("\n== Dirichlet riders of the max-int Riesz witness (u*, any e) ==")
for n in (443, 7004, 125102, 656543, 368453, 146428, 170120, 556042):
    e = (n * U45) % 3**D
    digs = digits(e, D)
    z = 0
    while z < D and digs[z] == 0: z += 1
    print(f"  n={n:>7d}: e=nu* mod 3^45 = {e} (~3^{math.log(e,3):.1f}), "
          f"e/3^{z}, digit pattern head {np.base_repr(e//3**z, base=3)[-10:]}")
