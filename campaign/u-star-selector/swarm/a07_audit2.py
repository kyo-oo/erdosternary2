#!/usr/bin/env python3
# A07 part 2 — bonus checks: I30 §4 deeper-row survivor counts, 8-mod-81 set,
# death-row even/odd law, precision robustness of the s=15 death row.
def tpow(n): return 3**n
def lte_coeff(a, L):
    M = tpow(a+1+L); v = (pow(4, tpow(a), M)-1) % M
    return (v // tpow(a+1)) % tpow(L)
def Lam(L): return lte_coeff(L-1, L)
def trit(x, j): return (x % tpow(j+1)) // tpow(j)
def digit3(x, p): return (x % tpow(p+1)) // tpow(p)
def inv(a, L): return pow(a % tpow(L), -1, tpow(L))

# 1. deeper survivor counts after rows 2s+3..2s+5 (I30 claim: s=1: 4 mod 81, s=2: 5 mod 243, s=3: 16 mod 729)
print("=== I. survivors through row 2s+5, classes mod 3^(s+3) (I30 claims 4 / 5 / 16) ===")
for s in (1, 2, 3):
    M = tpow(s+3); R = 2*s+5
    surv = []
    for c in range(1, M, 3):
        N = pow(4, tpow(s)*c, tpow(R+1))
        if all(digit3(N, p) != 2 for p in range(s+1, R+1)): surv.append(c)
    print(f"  s={s}: survivors mod 3^{s+3} through row {R}: {len(surv)}  {surv if len(surv)<=20 else surv[:20]}")

# 2. the 8 classes mod 81 at s=2 (K=9*core)
L = 4; M = tpow(L); lam = Lam(L)
S82 = [c for c in range(1, M, 3) if all(trit(lam*c, j) in (0,1) for j in range(1, 3)) and trit(lam*c, 3) in (1,2)]
print("\n=== II. s=2 window+sheet survivors mod 81 (claim: 8 classes) ===")
print("  S82 =", S82)
print("  heads %9:", sorted(c % 9 for c in S82))

# 3. death-row law: f(s) = 3s+2 (even s>=4) / 3s+3 (odd s>=3), both classes
print("\n=== III. pinned-class death-row law, s=1..17 (precision L=4s+12, rows<=5s+12 exact) ===")
rows = {}
for s in range(1, 18):
    L = 4*s+12; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cstar = (num*i2) % M; K = tpow(s)*cstar
        N = pow(4, K, tpow(5*s+13))
        f = next((p for p in range(s+1, 5*s+12) if digit3(N, p) == 2), None)
        rows[(s, nm)] = f
for s in range(1, 18):
    pred = 3*s + (2 if s % 2 == 0 else 3)
    ok = all(rows[(s, nm)] == pred for nm in ("c4*", "c7*")) if s >= 4 else None
    print(f"  s={s:2d}: c4*={rows[(s,'c4*')]:<3d} c7*={rows[(s,'c7*')]:<3d} "
          f"ratio={rows[(s,'c4*')]/s:.3f}  ==3s+{2 if s%2==0 else 3}: {ok}")

# 4. precision robustness: s=15 death row at L=4s+12 vs L=4s+20 (must agree)
print("\n=== IV. precision robustness s=15 (L=72 vs L=80) ===")
for L in (4*15+12, 4*15+20):
    M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cstar = (num*i2) % M; K = tpow(15)*cstar
        N = pow(4, K, tpow(87))
        f = next((p for p in range(16, 87) if digit3(N, p) == 2), None)
        print(f"  L={L} {nm}: first fire {f}")

# 5. what kills them: the death row digit pattern (s=5..8) — is the killer trit in zone 2 (row<=3s+2) or zone 3?
print("\n=== V. killer rows vs zones (zone1 window rows s+1..2s+1, sheet 2s+2, zone2 ~2s+3..3s+2, zone3 ~3s+3..) ===")
for s in range(4, 9):
    L = 4*s+12; M = tpow(L); lam = Lam(L); i2 = inv(2*lam % M, L)
    for nm, num in (("c4*", -7), ("c7*", -1)):
        cstar = (num*i2) % M; K = tpow(s)*cstar
        N = pow(4, K, tpow(5*s+13))
        f = next(p for p in range(s+1, 5*s+12) if digit3(N, p) == 2)
        zone = 1 if f <= 2*s+1 else ("sheet" if f == 2*s+2 else (2 if f <= 3*s+2 else 3))
        print(f"  s={s} {nm}: dies row {f} (3s+2={3*s+2}, 3s+3={3*s+3}) zone={zone}")
