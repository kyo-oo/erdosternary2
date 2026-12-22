# M06 PART 2f (v2) — PRIMITIVE integer transport (3 !| n), L = 8..40 (receipts).
import numpy as np, sys, math
sys.path.insert(0, '/home/z/my-project/socketwar')
from m06_engine import E_list, USTAR, check_ustar

assert check_ustar()

def R1(x, L):
    out = np.ones_like(x, dtype=np.float64)
    for m in range(1, L + 1):
        out *= 1.0 + np.cos(2 * np.pi * (x % (3**m)) / 3**m)
    return out

def R2(x, L):
    out = np.ones_like(x, dtype=np.float64)
    for m in range(1, L + 1):
        out *= 1.0 + np.cos(4 * np.pi * (x % (3**m)) / 3**m)
    return out

dep = np.load('/home/z/my-project/socketwar/dep_ustar.npy')   # depth(n*u*), n=1..1e6
NMAX = 10**6
nall = np.arange(1, NMAX + 1, dtype=np.int64)
prim = nall % 3 != 0                     # primitive integers (3 !| n)
nvec = nall[prim]
depp = dep[prim]
print(f"primitive n <= 10^6 (3!|n): {len(nvec)}")

def x_mod(nv, L):
    ML = 3**L; uL = USTAR % ML
    if L <= 16:
        return (nv * uL) % ML
    B = 3**8; c0 = uL % B; c1 = (uL // B) % B; c2 = (uL // B**2) % B
    t = nv * c0; b0 = t % B; carry = t // B
    t = nv * c1 + carry; b1 = t % B; carry = t // B
    t = nv * c2 + carry; b2 = t % B
    return b0 + B * b1 + B**2 * (b2 % (ML // B**2))

print("\n== PRIMITIVE max-int witnesses R1_L, R2_L at n*u*, 3!|n, n<=10^6 ==")
print(f"{'L':>3} {'maxR2':>12} {'@n(R2)':>8} {'maxR1':>12} {'@n(R1)':>8} "
      f"{'surv_prim':>9} {'(2/3)^L*66e4':>12} {'log2 maxR2 -L':>13}")
res = []
for L in list(range(8, 17)) + [18, 20, 22, 24, 26, 27, 28, 30, 32, 34, 36, 38, 40]:
    x = x_mod(nvec, L)
    r2 = R2(x, L); r1 = R1(x, L)
    i2 = int(np.argmax(r2)); i1 = int(np.argmax(r1))
    surv = int((depp >= L).sum())
    res.append((L, float(r2[i2]), int(nvec[i2]), float(r1[i1]), int(nvec[i1]), surv))
    print(f"{L:>3} {r2[i2]:>12.4f} {nvec[i2]:>8d} {r1[i1]:>12.4f} {nvec[i1]:>8d} "
          f"{surv:>9d} {len(nvec)*(2/3)**L:>12.1f} {math.log2(r2[i2]) - L:>13.3f}")

# piecewise fits
for lo, hi, tag in [(8, 16, 'L=8..16 '), (28, 40, 'L=28..40')]:
    sel = [(L, r2v) for (L, r2v, n2, r1v, n1, s) in res if lo <= L <= hi]
    A = np.array([[1.0, L] for (L, _) in sel]); y = np.log2([v for (_, v) in sel])
    sl = np.linalg.lstsq(A, y, rcond=None)[0][1]
    print(f"fit log2 maxR2 ({tag}) slope = {sl:+.4f}  -> maxR2 ~ {2**sl:.4f}^L "
          f"(clean floor c* = 0.5607, peak 2^L)")

# generic constants
rng = np.random.default_rng(5)
U = rng.random(4 * 10**6)
f1 = 1 + np.cos(2 * np.pi * U); f2 = 1 + np.cos(4 * np.pi * U)
print(f"\ngeneric per-factor: E[log2 f1] = {np.log2(f1).mean():+.4f} (=-1), "
      f"sd = {np.log2(f1).std():.4f}")
print(f"                   E[log2 f2] = {np.log2(f2).mean():+.4f} (=-1), "
      f"sd = {np.log2(f2).std():.4f}")
print("=> generic max over N samples: log2 R2 ~ -L + sd*sqrt(2 L ln N): "
      f"at L=40, N=6.7e5: {-40 + np.log2(f2).std()*math.sqrt(2*40*math.log(6.7e5)):.1f}")

# clean riders: R2 at surviving (clean) primitive n; then count envelope riders
print("\n== clean riders (surviving primitive n) witness value + envelope riders ==")
for L in (20, 27, 28, 32, 36, 40):
    x = x_mod(nvec, L)
    r2 = R2(x, L)
    cl = depp >= L
    env = r2 >= 0.56068
    print(f"L={L:2d}: clean primitive n: {int(cl.sum()):>4d}, "
          f"their min R2 = {r2[cl].min() if cl.any() else float('nan'):.4f} "
          f"(>=0.5607), envelope riders R2>=c*: {int(env.sum()):>5d} "
          f"(heuristic 0.777^{L}*6.7e5 = {6.7e5*0.777**L:.1f})")
