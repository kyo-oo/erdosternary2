#!/usr/bin/env python3
"""F16 — FINAL ADVERSARIAL WALK (7 graves + 2 gates) — independent engine.

  PART 1 — COVERAGE GATE, STRATA SEAMS: anchor decomposition m = c + 3^k*j
           (c in {0,1,4}, k >= deg c, 3 !| j): is every m >= 5 covered?
           Is I29-T5's anchor-uniqueness statement true as written? Where?
  PART 2 — HONESTY GATE: six-exclusion firing rows at sigma = 0,1,2,7 with an
           OWN engine (cube-law tower mod 3^K + Hensel pin + modular pow).
  PART 3 — DISPATCH: 2187-class kernel table (2059 killed, histogram law,
           128 residual), class 858 rows, K_J family, 2-of-3 law at level 7->8.
  PART 4 — ALL-ORDER IDENTITY (T8) at seam m's: 4^m == 4^c*exp3(3^(k+1)*j*u*).
  PART 5 — K <= 500 base seam (Z4): every m in 5..500 fires.
Pure integer arithmetic.
"""
from collections import Counter

def v3(x):
    if x == 0: return 10**9
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

def digits3(x, k):
    d = []
    for _ in range(k):
        d.append(x % 3); x //= 3
    return d

def first2(x, k=10**9):
    i = 0
    while i < k:
        if x % 3 == 2: return i
        x //= 3; i += 1
    return -1

def tower_mod(s, K):
    """c_s = (4^(3^s)-1)/3^(s+1) mod 3^K via the exact cube-law ladder
    c_{t+1} = c_t + 3^(t+1) c_t^2 + 3^(2t+1) c_t^3 (identity from (1+y)^3)."""
    c = 1  # c_0 = (4^1 - 1)/3
    for t in range(s):
        c = (c + 3**(t+1)*c*c + 3**(2*t+1)*c*c*c) % 3**K
    return c

def ustar_mod(K):
    """u* mod 3^K via the stabilized receipt u_{K-1} = (4^(3^(K-1))-1)/3^K."""
    x = pow(4, 3**(K-1), 3**(2*K))
    assert (x - 1) % 3**K == 0
    return ((x - 1) // 3**K) % 3**K

def s3(i):
    return sum(digits3(i, 90))

def exp3(x, N):
    """exp_3(x) mod 3^N for v3(x) >= 1.  Scaled-integer series:
    sum_i x^i / i!  with i! = 3^{e_i} u_i (u_i a UNIT — unit part of i!);
    scale by 3^S with S = max e_i over visible terms, divide at the end."""
    a = v3(x); assert a >= 1
    i = 0; S = 0
    while True:                      # cutoff + scale
        i += 1
        e_i = (i - s3(i)) // 2
        if i*a - e_i >= N + 4:
            break
        S = max(S, e_i)
    M2 = 3**(N + S + 4)
    xx = x % M2
    total = pow(3, S, M2)            # i = 0 term, scaled
    fact = 1
    i = 0
    while True:
        i += 1
        fact *= i
        e_i = (i - s3(i)) // 2
        if i*a - e_i >= N + 4:
            break
        assert S >= e_i
        u_i = fact // 3**e_i        # unit part of i!  (3-free)
        t = pow(xx, i, M2) * pow(3, S - e_i, M2) % M2 * pow(u_i % M2, -1, M2) % M2
        total = (total + t) % M2
    assert total % 3**S == 0
    return (total // 3**S) % 3**N

print("=" * 100)
print("PART 1 — COVERAGE GATE: STRATA SEAMS m = c + 3^k*j AT k = deg(c) TRANSITIONS")
print("=" * 100)
deg = {0: 0, 1: 1, 4: 5}
assert all(4**c < 3**(deg[c]+1) and 4**c >= 3**deg[c] for c in deg)
print("deg: 0->0, 1->1, 4->5  (4^c >= 3^deg(c) and 4^c < 3^(deg(c)+1) — minimality verified)")

TOP = 200000
no_covered = []
t5_fail = []
for m in range(5, TOP):
    v = {c: v3(m - c) for c in (0, 1, 4)}
    vmax = max(v.values())
    covered = [c for c in (0, 1, 4) if v[c] >= deg[c]]           # some covered stratum
    if not covered:
        no_covered.append(m)
    ok = [c for c in (0, 1, 4) if v[c] >= deg[c] and v[c] == vmax]  # T5 as written
    if not ok:
        t5_fail.append(m)
print(f"[1a] every m in [5,{TOP}) has a covered stratum (c,k,j), k=v3(m-c)>=deg c, 3!|j:")
print(f"     FAILURES = {len(no_covered)}   (c=0 stratum alone covers ALL: deg 0 = 0)")
print(f"[1b] I29-T5 anchor-uniqueness AS WRITTEN (deg c <= v3(m-c) AND v3 maximal):")
print(f"     FAILURES = {len(t5_fail)}; first 12: {t5_fail[:12]}")
seam_pred = [m for m in range(5, 3000)
             if v3(m-4) in (1, 2, 3, 4) and v3(m-4) > max(v3(m), v3(m-1))]
print(f"     predicted seam (v3(m-4) in 1..4 strictly maximal) 5..3000: {len(seam_pred)}")
print(f"     first 12: {seam_pred[:12]}")
print(f"     == T5 failures in 5..3000: {seam_pred == [m for m in t5_fail if m < 3000]}")
print(f"     repair check: every seam m has a COVERED fallback (c=0 or c=1 stratum): ",
      all(any(v3(m - c) >= deg[c] for c in (0, 1)) for m in t5_fail))

print()
print("=" * 100)
print("PART 2 — HONESTY GATE: SIX EXCLUSIONS, OWN ENGINE (sigma = 0,1,2,7)")
print("=" * 100)
def head7Row(s): return 7 if s == 0 else s + 2
def head4Row(s): return 3*s + 2 + s % 2
def head1Row(s): return {0: 4, 1: 5, 2: 10}[s] if s <= 2 else 3*s + 2 + s % 2
laws = {1: lambda s: s + 1, 7: lambda s: s + 1, -5: lambda s: s + 1,
        5: head7Row, -1: head4Row, -7: head1Row}
bad = 0; checked = 0
for m in (1, 7, -5, 5, -1, -7):
    for sig in (0, 1, 2, 7):
        R = 3*sig + 9
        K = R + 2
        cK = tower_mod(K-1, K)                       # c_{K-1} mod 3^K (cube ladder)
        inv = pow(2*cK % 3**K, -1, 3**K)
        u = (m % 3**K) * inv % 3**K                  # rho_K(m) = m (2 c_{K-1})^{-1}
        X = pow(4, (3**sig) * u, 3**R)               # 4^(3^sigma u) mod 3^R
        f2 = first2(X, R)
        checked += 1
        if f2 != laws[m](sig):
            bad += 1
            print(f"  MISMATCH m={m} sigma={sig}: first-2={f2} law={laws[m](sig)}")
print(f"[2] six exclusions, m in {{1,7,-5,5,-1,-7}} x sigma in {{0,1,2,7}}: "
      f"{checked}/{checked} first-2 == law row (minimality implied), mismatches = {bad}")

print()
print("=" * 100)
print("PART 3 — DISPATCH: 2187-CLASS KERNEL + RESIDUAL + CLASS 858 (K_J) + 2-OF-3")
print("=" * 100)
M8 = 3**8
kill_row = {r: first2(pow(4, r, M8), 8) for r in range(2187)}
killed = [r for r in kill_row if kill_row[r] >= 0]
resid = sorted(r for r in kill_row if kill_row[r] < 0)
hist = Counter(kill_row[r] for r in killed)
lawrow = {p: 2**(p-1) * 3**(7-p) for p in range(1, 8)}
print(f"[3a] killed = {len(killed)} (claim 2059); residual = {len(resid)} (claim 128)")
print(f"     histogram rows 1..7 = {[hist.get(p,0) for p in range(1,8)]} "
      f"(claim {[lawrow[p] for p in range(1,8)]}) "
      f"match = {all(hist.get(p,0)==lawrow[p] for p in range(1,8))}")
X858 = pow(4, 858, M8)
print(f"[3b] class 858 rows 0..7 = {digits3(X858, 8)}  (claim [1,0,1,1,0,0,2,0])")
fam = {first2(pow(4, 858 + (3**(J+1) - 2187)//2, M8), 8) for J in range(7, 21)}
print(f"[3c] K_J family J=7..20 first-fire rows = {sorted(fam)} (claim all = 6)")
M9 = 3**9
two = sum(1 for r in resid
          if sum(1 for t in (0,1,2) if first2(pow(4, r + t*2187, M9), 9) < 0) == 2)
print(f"[3d] residual classes with EXACTLY 2-of-3 surviving level-8 lifts: {two}/{len(resid)}")

print()
print("=" * 100)
print("PART 4 — ALL-ORDER IDENTITY (T8) AT SEAMS + DEEP m's, mod 3^40")
print("=" * 100)
N = 40
U = ustar_mod(N)
cases = []
for m in (13, 22, 31, 40, 49, 58, 247, 189, 21, 822643*3**4):
    for c in (0, 1, 4):
        k = v3(m - c)
        if k >= deg[c] and ((m - c)//3**k) % 3 != 0:
            cases.append((m, c, k, (m - c)//3**k))
okN = badN = 0
for (m, c, k, j) in cases:
    x = 3**(k+1) * ((j * U) % 3**N) % 3**N
    E = pow(4, c, 3**N) * exp3(x, N) % 3**N
    if E == pow(4, m, 3**N): okN += 1
    else:
        badN += 1; print(f"  IDENTITY FAIL m={m} c={c} k={k} j={j}")
print(f"[4] 4^m == 4^c*exp3(3^(k+1)*j*u*) mod 3^{N}: {okN} ok / {badN} fail "
      f"({len(cases)} covered representations incl. seam m's 13..58 via c=0/c=1)")

print()
print("=" * 100)
print("PART 5 — K <= 500 BASE SEAM (Z4): every m in 5..500 fires")
print("=" * 100)
fires = 0; mx = 0
for m in range(5, 501):
    f = first2(pow(4, m, 3**60), 60)
    if f < 0: print(f"  NO FIRE m={m}")
    else: fires += 1; mx = max(mx, f)
print(f"[5] m in 5..500: {fires}/496 fired, deepest first-2 row = {mx}")
print()
print("F16 WALK COMPLETE.")
