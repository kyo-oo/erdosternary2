#!/usr/bin/env python3
# KF-01 — numeric receipts for Theorem 1 (the R2 rung). Exact big-int, no floats.
# Charter Task 4: (1) m = 0..200: 4^(3m+2) % 9 = 7 and digit-1 = 2, exact big-int, second
# method included; (2) mod-27 strengthening probe (residues {16,25,7}? constant?); (3) digit-0
# = 1 always; (4) "no simpler route" check: what mod 9 kills for the other faces K≡0,1;
# (5) sample ternary strings. Python = /home/z/.venv/bin/python3 (sympy 1.14 available,
# not needed here — native big-int only).
import sys

N = 200  # m = 0..200 inclusive  (201 exponents K = 3m+2 = 2,5,...,602)

def ternary_digits(X):
    ds, x = [], X
    while x:
        ds.append(x % 3); x //= 3
    return ds

def d(p, X):
    return (X // 3**p) % 3

checks = fails = 0
def ck(name, ok):
    global checks, fails
    checks += 1
    if not ok:
        fails += 1
        print(f"  FAIL: {name}")

# ---------- (1) Theorem 1 core, m = 0..200, TWO independent methods ----------
# Method A: direct big-int pow + divmod digit extraction.
# Method B: pure modular route pow(4, 3m+2, 9) (three-line re-derivation: 16*u^3 mod 9,
#           u = pow(4, m, 9); and 16 * pow(64, m, 9) mod 9).
okA = okB = okB2 = True
for m in range(N + 1):
    K = 3 * m + 2
    X = 4 ** K                       # exact big-int
    okA &= (X % 9 == 7) and (d(1, X) == 2) and (d(0, X) == 1)
    okB &= pow(4, K, 9) == 7
    okB2 &= (16 * pow(4, m, 9) ** 3) % 9 == 7 == (16 * pow(64, m, 9)) % 9
ck("A: 4^(3m+2)%9=7, d1=2, d0=1 for m=0..200 (big-int)", okA)
ck("B: pow(4,3m+2,9)=7 for m=0..200 (modpow)", okB)
ck("B2: 16*u^3 ≡ 7 and 16*64^m ≡ 7 (mod 9), u=4^m mod 9, m=0..200", okB2)

# cross: digit arrays agree with modular digit extraction (third method)
okC = True
for m in range(0, N + 1, 7):
    X = 4 ** (3 * m + 2)
    ds = ternary_digits(X)
    for p in range(0, len(ds) + 2):
        okC &= d(p, X) == pow(4, 3 * m + 2, 3 ** (p + 1)) // 3 ** p % 3
        okC &= (ds[p] if p < len(ds) else 0) == d(p, X)
ck("C: digit arrays == per-position modular digits (m=0..200 step 7, all p)", okC)

# ---------- (2) mod-27 probe: is there a stronger single-kill column? ----------
res27 = {}   # m mod 3 -> set of 4^(3m+2) mod 27
for m in range(N + 1):
    res27.setdefault(m % 3, set()).add(pow(4, 3 * m + 2, 27))
print("(2) 4^(3m+2) mod 27 by m mod 3:", {k: sorted(v) for k, v in sorted(res27.items())})
ck("mod-27 residue depends on m mod 3 as {0:16, 1:25, 2:7}", all(sorted(res27[i]) == [16*(i==0) or (25 if i==1 else 7)] for i in range(3)))
# digit-2 value by class: 16=121_3 (d2=1), 25=221_3 (d2=2), 7=021_3 (d2=0)
okD2 = True
for m in range(N + 1):
    K = 3 * m + 2
    X = 4 ** K
    want = {0: 1, 1: 2, 2: 0}[m % 3]     # d2(4^(3m+2)) = 2 iff m ≡ 1 (mod 3)
    okD2 &= d(2, X) == want and pow(4, K, 27) // 9 == want
ck("d2(4^(3m+2)) = [1,2,0][m mod 3] (mod-27 classes 16,25,7 = 121,221,021_3), m=0..200", okD2)

# ---------- (3) digit-0 = 1 always (4 ≡ 1 mod 3) ----------
ck("d0(4^K) = 1 for all K=0..602 (4^K ≡ 1 mod 3)", all(pow(4, K, 3) == 1 for K in range(3 * N + 3)))
ck("d0(4^(3m+2)) = 1 for m=0..200", all(d(0, 4 ** (3 * m + 2)) == 1 for m in range(N + 1)))

# ---------- (4) "no simpler/other route at modulus 9" — the face table ----------
# 4^K mod 9 for K ≡ 0,1,2 (mod 3) over K = 0..602: expected {1}, {4}, {7} respectively.
faces = {0: set(), 1: set(), 2: set()}
for K in range(3 * N + 3):
    faces[K % 3].add(pow(4, K, 9))
print("(4) 4^K mod 9 by K mod 3:", {k: sorted(v) for k, v in sorted(faces.items())})
ck("K≡0: 4^K≡1 (digits (1,0)); K≡1: ≡4 (digits (1,1)); K≡2: ≡7 (digits (1,2))",
   faces[0] == {1} and faces[1] == {4} and faces[2] == {7})
# last-two-trits table: only the K≡2 face has a 2 in the low window; the KILL COLUMN
# for the r=2 face is exactly position 1 (first possible: position 0 is always 1).
low2 = {r: sorted({(pow(4, K, 9) % 3, pow(4, K, 9) // 3 % 3) for K in range(603) if K % 3 == r}) for r in (0, 1, 2)}
print("(4) low two trits (d0,d1) by K mod 3:", low2)
ck("only K≡2 mod 3 has d1=2 in the mod-9 window; K≡0,1 have none", low2[0] == [(1, 0)] and low2[1] == [(1, 1)] and low2[2] == [(1, 2)])
ck("first2(4^K)=1 for every K≡2 (mod 3), K≤602 (KILL COLUMN = 1 always)",
   all(next(p for p in range(200) if d(p, 4 ** K) == 2) == 1 for K in range(2, 603, 3)))

# ---------- (5) samples ----------
print("(5) samples:")
for m in range(6):
    X = 4 ** (3 * m + 2)
    s = ternary_digits(X)
    print(f"    m={m}: 4^{3*m+2} = {X} = {''.join(map(str, reversed(s)))}_3  "
          f"(d0,d1,d2)=({d(0,X)},{d(1,X)},{d(2,X)})")
print("    K=2 (m=0): 4^2 = 16 = 121_3 — the m=0 edge case, digit 1 = 2 ✓ (Lean base case)")

# ---------- (6) supplementary: mod-81 split (no uniform digit column beyond position 1) ----------
res81 = {}
for m in range(54):
    res81.setdefault(pow(4, 3 * m + 2, 81), []).append(m % 9)
ck("mod 81: 9 residue classes, each fixed by m mod 9, d3 takes all of {0,1,2} (m=0..53)",
   len(res81) == 9 and all(len(set(v)) == 1 for v in res81.values())
   and sorted({pow(4, 3 * m + 2, 81) // 27 for m in range(54)}) == [0, 1, 2])
ck("ord(10) mod 27 = 3 and 10^3 = 27*37+1 (mod-27 class-law proof check)",
   next(k for k in range(1, 28) if pow(10, k, 27) == 1) == 3 and 1000 == 27 * 37 + 1)

print(f"\n=== KF-01 RECEIPTS: {checks - fails}/{checks} checks passed ===")
sys.exit(1 if fails else 0)
