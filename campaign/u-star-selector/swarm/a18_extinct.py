#!/usr/bin/env python3
# A18 (2)+(3) EXTINCTION CURVES: |S(L,k)| = #{w < 3^L, ternary digits in {0,1}, 2^k | w}.
#  (a) exact DP over residues mod 2^k (k <= 24), L = 1..k+10
#  (b) v(k) = minimal clean multiple of 2^k (j-enumeration, k <= 36) -> L*(k) = #digits(v(k))
#  (c) near-scale false-survivor curves for the shadow pairs (L(m)+s, k=2m), m=5..20
#  (d) exact-scale cross-check: only j in {1,2} -> 0 false survivors (analytic + numeric)
import numpy as np, math, time
t0 = time.time()
def digits3(n):
    ds = []
    while n: ds.append(n % 3); n //= 3
    return ds
def clean3(n):
    while n:
        if n % 3 == 2: return False
        n //= 3
    return True

# ---------- (a) DP |S(L,k)| ----------
print("=== (a) exact |S(L,k)| via residue DP (k=2..24) ===")
S = {}
for k in list(range(2, 21)) + [22, 24]:
    n = 1 << k
    cnt = np.zeros(n, dtype=np.int64); cnt[0] = 1
    res = [1]; p3 = 1
    for i in range(k + 10):
        p3 = (p3 * 3) % n
        cnt = cnt + np.roll(cnt, p3)
        res.append(int(cnt[0]))
    S[k] = res
    Lstar = next((L for L, v in enumerate(res) if v >= 2), None)
    print(f"  k={k:2d}: L*(k)={Lstar}  L*-k={Lstar-k if Lstar else None:+d}  "
          f"curve tail |S(L,k)| = {[res[L] for L in range(max(0,Lstar), Lstar+6)]}")

# ---------- (b) v(k) minimal clean multiple ----------
print("\n=== (b) v(k) = minimal clean multiple of 2^k (j-enumeration) ===")
def vmin(k, jcap=None):
    if jcap is None: jcap = max(2000, int(10 * 1.5**k))
    jcap = min(jcap, (1 << 62) >> k)
    CH = 1_000_000
    j0 = 1
    while j0 <= jcap:
        j1 = min(j0 + CH, jcap + 1)
        j = np.arange(j0, j1, dtype=np.int64)
        w = j << k
        bad = np.zeros(len(j), dtype=bool)
        v = w.copy()
        while v.any():
            bad |= (v % 3) == 2
            v //= 3
        hits = j[~bad]
        if len(hits): return int(hits[0]), int(hits[0]) << k
        j0 = j1
    return None, None
vk = {}
for k in list(range(2, 33)) + [34, 36]:
    j, w = vmin(k)
    vk[k] = (j, w)
    if j is not None and j <= 3:
        print(f"  k={k:2d}: v(k) = j*2^k with j={j}  v={w}  digits={len(digits3(w))}  L*-k={len(digits3(w))-k:+d}  <-- PAID/STRUCTURED")
    else:
        print(f"  k={k:2d}: v(k) = j*2^k with j={j}  digits(v)={len(digits3(w))}  L*-k={len(digits3(w))-k:+d}")
print("\n  L*(k)-k sequence (k=2..36):", [len(digits3(vk[k][1]))-k for k in sorted(vk)])
print("  j*(k) = v(k)/2^k:", {k: vk[k][0] for k in sorted(vk)})

# ---------- (c) near-scale false-survivor curves, shadow pairs ----------
print("\n=== (c) extinction curves at the shadow pairs: |S(L(m)+s, 2m)|, m=5..20 ===")
LOG34 = math.log(4, 3)
def Lm(m): return int(m * LOG34) + 1
def Scount(k, L):
    J = (3**L - 1) >> k
    CH = 2_000_000; j0 = 1; tot = 0
    while j0 <= J:
        j1 = min(j0 + CH, J + 1)
        j = np.arange(j0, j1, dtype=np.int64)
        w = j << k; bad = np.zeros(len(j), dtype=bool); v = w.copy()
        while v.any():
            bad |= (v % 3) == 2; v //= 3
        tot += int((~bad).sum()); j0 = j1
    return tot
for m in list(range(5, 21)):
    k = 2 * m; L0 = Lm(m)
    row = []
    for L in range(L0, min(2*m + 3, L0 + 14)):
        row.append(Scount(k, L))
    Ls = next((L for L in range(L0, 2*m+3) if Scount(k, L) > 0), None)
    print(f"  m={m:2d} k={k:2d} L(m)={L0:2d}: |S| from L(m): {row}   "
          f"isolation width L*(2m)-L(m) = {Ls-L0 if Ls else '>%d'%(2*m+2-L0)}")
print(f"\n[elapsed {time.time()-t0:.0f}s]")

# ---------- (d) exact scale ----------
print("\n=== (d) exact-scale cross-check: false survivors of 4^m at w < 3^L(m) ===")
bad = 0
for m in range(5, 65):
    L0 = Lm(m)
    for j in (1, 2):
        w = j * 4**m
        if w < 3**L0 and clean3(w) and w != 4**m: bad += 1
    assert 2*4**m % 3 == 2  # 2*4^m always dirty at row 0
print("  proof: 3^(L(m)-1) <= 4^m < 3^L(m) => multiples of 2^2m in [0,3^L(m)) are {0, 4^m, 2*4^m};")
print("         2*4^m = 2 (mod 3) is dirty at row 0. => false survivors at exact scale = 0 ALWAYS.")
print(f"  numeric check m=5..64: false survivors found = {bad}  (4^m itself dirty for all: no shadows)")
