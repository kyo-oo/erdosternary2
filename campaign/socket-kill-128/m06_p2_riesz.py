# M06 PART 2 — Riesz-product witnesses + integer transport (receipts).
# R1_L(x) = prod_{m=1..L} (1+cos(2 pi x/3^m))   (freq-1, "cos-type")
# R2_L(x) = prod_{m=1..L} (1+cos(4 pi x/3^m))   (freq-2, gap-protected)
# Both: R(0)=2^L, mean over Z/3^L = 1 (probability-normalized densities x/3^L).
import numpy as np, sys
sys.path.insert(0, '/home/z/my-project/socketwar')
from m06_engine import E_list, USTAR, check_ustar, PREC

assert check_ustar()
rng = np.random.default_rng(20260606)

def R1(x, L):   # x: int array of residues mod 3^L
    out = np.ones_like(x, dtype=np.float64)
    for m in range(1, L + 1):
        out *= 1.0 + np.cos(2 * np.pi * (x % (3**m)) / 3**m)
    return out

def R2(x, L):
    out = np.ones_like(x, dtype=np.float64)
    for m in range(1, L + 1):
        out *= 1.0 + np.cos(4 * np.pi * (x % (3**m)) / 3**m)
    return out

# ---------- (a) normalization receipts ------------------------------------
print("== (a) normalization: R(0)=2^L, mean=1, min>=0, on Z/3^L ==")
for L in (8, 10, 12, 13):
    N = 3**L
    x = np.arange(N, dtype=np.int64)
    r1 = R1(x, L); r2 = R2(x, L)
    assert r1.min() >= -1e-9 and r2.min() >= -1e-9
    print(f"L={L:2d}: R1(0)={r1[0]:.0f}(=2^{L}), mean R1={r1.mean():.6f}, "
          f"R2(0)={r2[0]:.0f}, mean R2={r2.mean():.6f}, "
          f"max R1={r1.max():.1f}, max R2={r2.max():.1f}")

# ---------- (b) window-gap lemma -------------------------------------------
print("\n== (b) window-gap: min over e in E_m of (1+cos(4 pi e/3^m)) >= 1/2 ==")
print("     (and the freq-1 analogue collapses)")
for m in (1, 2, 3, 5, 8, 10, 12, 14):
    E = np.array(E_list(m), dtype=np.float64)
    f2 = 1 + np.cos(4 * np.pi * E / 3**m)
    f1 = 1 + np.cos(2 * np.pi * E / 3**m)
    print(f"m={m:2d}: min freq-2 factor = {f2.min():.6f} (>= 0.5), "
          f"min freq-1 factor = {f1.min():.3e}")

# ---------- (c) clean lower bound ------------------------------------------
print("\n== (c) min over x in E_L of R2_L(x) >= 2^-L  (eternal-clean witness) ==")
for L in (8, 10, 12, 14):
    E = np.array(E_list(L), dtype=np.int64)
    r2 = R2(E, L); r1 = R1(E, L)
    print(f"L={L:2d}: min R2/E_L = {r2.min():.4e} vs 2^-L = {2.0**-L:.4e} "
          f"(bound {'HOLDS' if r2.min() >= 2**-L - 1e-9 else 'FAILS'}); "
          f"min R1/E_L = {r1.min():.3e}; max R2/E_L = {r2.max():.4f}")

# ---------- (d) concentration on E vs generic -------------------------------
print("\n== (d) L=12: distribution of R1/R2 on E_12 vs Z/3^12; mass fraction ==")
L = 12; N = 3**L
x = np.arange(N, dtype=np.int64)
r1 = R1(x, L); r2 = R2(x, L)
E = np.array(E_list(L), dtype=np.int64)
print(f"mass of R1 on E_12 / total = {r1[E].sum()/r1.sum():.5f} "
      f"(E-fraction of space = (2/3)^12 = {2.0**12/3**12:.5f})")
print(f"median R1 on Z/3^L = {np.median(r1):.3e}; on E_12 = {np.median(r1[E]):.4f}")
print(f"median R2 on Z/3^L = {np.median(r2):.3e}; on E_12 = {np.median(r2[E]):.4f}")
print(f"mean log2 R1 on E_12 = {np.log2(r1[E]).mean():.3f}; "
      f"mean log2 R2 on E_12 = {np.log2(r2[E]).mean():.3f}")
# generic per-factor constants
T = (rng.integers(0, 2, size=(200000, 40)) * (3.0 ** -np.arange(1, 41))).sum(axis=1)
print(f"window-law E[log2(1+cos 2piT)] = {np.log2(1+np.cos(2*np.pi*T)).mean():.4f}")
print(f"window-law E[log2(1+cos 4piT)] = {np.log2(1+np.cos(4*np.pi*T)).mean():.4f}")
U = rng.random(200000)
print(f"generic  E[log2(1+cos 2piU)] = {np.log2(1+np.cos(2*np.pi*U)).mean():.4f} (= -1, analytic)")
