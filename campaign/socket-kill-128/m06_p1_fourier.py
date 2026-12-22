# M06 PART 1 — Fourier transform of 1_{E_k} on Z/3^k, k <= 10 (receipts).
# Closed form: F_k(a) = prod_{i<k} (1 + w_k^{-a*3^i}),  w_k = exp(2i pi/3^k).
import numpy as np, cmath, sys
sys.path.insert(0, '/home/z/my-project/socketwar')
from m06_engine import E_list, check_ustar, USTAR

assert check_ustar()

def fourier_product(k):
    """F_k(a) for all a in Z/3^k via the closed form, as complex128 array."""
    N = 3**k
    a = np.arange(N)
    F = np.ones(N, dtype=complex)
    for i in range(k):
        # w_k^{-a*3^i} = exp(-2i pi a 3^i / 3^k)
        F *= (1.0 + np.exp(-2j * np.pi * (a * 3**i % N) / N))
    return F

def fourier_direct(k):
    """DFT of 1_{E_k}: F(a) = sum_{x in E_k} w^{-ax}."""
    N = 3**k
    E = np.array(E_list(k))
    a = np.arange(N)
    ph = np.exp(-2j * np.pi * np.outer(a, E) / N)   # a x E
    return ph.sum(axis=1)

print("== PART 1: Fourier of 1_{E_k} on Z/3^k ==")
for k in range(1, 11):
    Fp = fourier_product(k)
    if k <= 7:
        Fd = fourier_direct(k)
        err = np.max(np.abs(Fp - Fd))
        assert err < 1e-8, (k, err)
    else:
        # spot direct check on 50 random frequencies
        N = 3**k; E = np.array(E_list(k)); rng = np.random.default_rng(1)
        aa = rng.integers(0, N, 50)
        for a in aa:
            s = sum(np.exp(-2j*np.pi*(a*E % N)/N))
            assert abs(s - Fp[a]) < 1e-6 * max(1, abs(s))
        err = -1.0
    mn = np.min(np.abs(Fp))
    am = int(np.argmin(np.abs(Fp)))
    print(f"k={k:2d} |E_k|=2^{k}={len(E_list(k))}  closed-form==direct: "
          f"{'ALL' if err>=0 else 'spot50'}  min|F|={mn:.3e} at a={am}  "
          f"F(0)={Fp[0].real:.0f}  Plancherel: sum|F|^2={np.sum(np.abs(Fp)**2):.0f} vs 3^k*2^k={3**k*2**k}")

# --- nowhere-zero proof receipt + magnitude class closed form -------------
# |F_k(3^v u)| = 2^v * prod_{j=1}^{k-v} 2|cos(pi u/3^j)|   (u unit), F_k(0)=2^k
print("\n== class closed form |F_k(3^v u)| = 2^v prod_{j<=k-v} 2|cos(pi u/3^j)| ==")
ok = True
for k in (8, 9, 10):
    N = 3**k
    Fp = fourier_product(k)
    mag = np.abs(Fp)
    for a in range(N):
        if a == 0: assert abs(mag[a] - 2**k) < 1e-6; continue
        v = 0; t = a
        while t % 3 == 0: t //= 3; v += 1
        u = t
        pred = 2.0**v
        for j in range(1, k - v + 1):
            pred *= 2 * abs(np.cos(np.pi * (u % 3**j) / 3**j))
        if abs(pred - mag[a]) > 1e-6 * max(1, pred):
            ok = False; print("MISMATCH", k, a, pred, mag[a]); break
    print(f"k={k}: class closed form {'VERIFIED all a' if ok else 'FAILED'}")

# --- spectral profile by 3-adic class v = v_3(a) ---------------------------
print("\n== spectral profile: log2|F_k| by class v=v_3(a) (k=10) ==")
k = 10; N = 3**k; Fp = fourier_product(k)
mag = np.abs(Fp)
cls = np.zeros(N, dtype=int)
for a in range(N):
    t = a; v = 0
    while t and t % 3 == 0: t //= 3; v += 1
    cls[a] = v if a else k
print(f"{'v':>3} {'count':>7} {'min log2|F|':>12} {'geomean':>9} {'max':>7}")
for v in range(0, k + 1):
    sel = cls == v
    if not sel.any(): continue
    lm = np.log2(mag[sel])
    print(f"{v:>3} {sel.sum():>7} {lm.min():>12.3f} {lm.mean():>9.3f} {lm.max():>7.3f}")
print(f"\nspectral floor (units): min|F_10| over v=0 = {mag[cls==0].min():.4e} at a={int(np.argmin(np.where(cls==0, mag, 9)))}")
a1 = (3**k - 1) // 2   # all-ones unit (digits 111...1)
print(f"all-ones unit a=(3^k-1)/2: |F_10(a)|={mag[a1]:.4e} (predicted prod 2sin(pi/(2*3^j)))")
pred = 1.0
for j in range(1, k + 1): pred *= 2 * np.sin(np.pi / (2 * 3**j))
print(f"  predicted prod_j 2 sin(pi/(2 3^j)) = {pred:.4e}")
# geometric mean growth rate on units
for k in (8, 9, 10):
    N = 3**k; m = np.abs(fourier_product(k))
    units = np.array([a for a in range(1, N) if a % 3])
    print(f"k={k}: geomean log2|F| on units = {np.log2(m[units]).mean():+.4f}, "
          f"on ALL a = {np.log2(m).mean():+.4f}, RMS = {np.log2(np.sqrt((m**2).mean())):.3f}")
