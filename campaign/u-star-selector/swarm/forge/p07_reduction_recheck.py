#!/usr/bin/env python3
# P07 (Wave P quick seat — A03's compact close-out) — I29 ALL-ORDER REDUCTION IDENTITY, window-form re-verification.
# Identity under test: 4^m = 4^c * exp3(3^(k+1) * j * u*) — read in its WINDOW form:
#   rows k+1..2k+1 of 4^m  ==  digits 0..k of j*4^c*u*   (carry-free, digit by digit),
# covered anchor: c=4 if v3(m-4)>=5, else c=1 if v3(m-1)>=1, else c=0;  k = v3(m-c);  j = (m-c)/3^k, 3∤j.
# u* to 60 digits via lteCoeff stabilization (u_L = (4^(3^L)-1)/3^(L+1) -> u* = log 4/3), two-method cross-check.
import random
from math import factorial

def v3(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def digit(x, p): return (x // 3**p) % 3

# ---------- u* (60 digits, lteCoeff stabilization + independent log-series method) ----------
def ustar(Q):                        # lteCoeff L = (4^(3^L)-1)/3^(L+1) = u* mod 3^(L+1); u_Q = u* mod 3^Q
    L = Q - 1
    x = pow(4, 3**L, 3**(L + 1 + Q + 4))
    return ((x - 1) // 3**(L + 1)) % 3**Q
USTAR = ustar(60)                    # 60 3-adic digits via LTE-coefficient stabilization
assert ustar(63) % 3**60 == USTAR and ustar(65) % 3**60 == USTAR      # stabilized across levels 59/62/64
assert digit(USTAR, 0) == 1                                          # unit: u* ≡ 1 (mod 3)
assert [digit(USTAR, p) for p in range(6)] == [1, 2, 1, 0, 2, 2]     # head 121022 (I14 pin)
S = 0                                                                # method 2: u* = log(4)/3 = Σ (-1)^(n+1) 3^(n-1)/n
for n in range(1, 201):
    e = v3(n); m = n // 3**e
    S = (S + (-1)**(n + 1) * 3**(n - 1 - e) * pow(m, -1, 3**60)) % 3**60
assert S == USTAR, "two-method u* disagreement (LTE limit vs log series)"

# ---------- anchor: P07 covered rule vs I29 deepest-paid-point rule ----------
def anchor(m):                       # P07 ordered rule
    if v3(m - 4) >= 5: return (4, v3(m - 4))
    if v3(m - 1) >= 1: return (1, v3(m - 1))
    return (0, v3(m))
DEG = {0: 0, 1: 1, 4: 5}
def anchor_i29(m):                   # i29_verify.py anchor (deepest valid paid point)
    best = (0, v3(m))
    for c in (1, 4):
        k = v3(m - c)
        if k >= DEG[c] and k > best[1]: best = (c, k)
    return best
for m in range(5, 50001): assert anchor(m) == anchor_i29(m)          # the two formulations coincide, whole range

# ---------- window-form check ----------
def window_check(m):                 # rows k+1..2k+1 of 4^m vs digits 0..k of j*4^c*u*
    c, k = anchor(m); j = (m - c) // 3**k
    assert j % 3 != 0 and 4**c < 3**(k + 1)                           # covered: head 4^c sits below the spine (carry-free)
    P = pow(4, m, 3**(2 * k + 3))
    jV = j * (pow(4, c, 3**61) * USTAR % 3**61) % 3**(k + 1)          # j*4^c*u* (mod 3^(k+1))
    head = all(digit(P, p) == digit(4**c, p) for p in range(k + 1))   # rows 0..k = 4^c zero-padded (I29 HEAD layer)
    spine = [digit(P, k + 1 + i) == digit(jV, i) for i in range(k + 1)]
    recon = P % 3**(2 * k + 2) == (4**c % 3**(k + 1) + 3**(k + 1) * jV) % 3**(2 * k + 2)  # no-carry reconstruction
    return c, k, j, head, spine, recon

random.seed(128)
ms = random.sample(range(5, 50001), 300)                              # 300 distinct random m ∈ [5, 50000]
match = rows_ok = rows_tot = heads = recons = 0
c_hist = {0: 0, 1: 0, 4: 0}; k_hist = {}; bad = []
for m in ms:
    c, k, j, head, spine, recon = window_check(m)
    match += all(spine); rows_ok += sum(spine); rows_tot += len(spine)
    heads += head; recons += recon
    c_hist[c] += 1; k_hist[k] = k_hist.get(k, 0) + 1
    if not all(spine) or not head or not recon: bad.append((m, c, k, j, head, spine, recon))

# ---------- supplementary 1: the full all-order congruence 4^m = 4^c*exp3(3^(k+1)*j*u*) (mod 3^26) on the same 300 m ----------
def exp3(x, N):                      # exp_3 on 3*Z_3 (i29_verify.py engine, verbatim logic)
    assert v3(x) >= 1
    M = 3**N; total = 1 % M
    for i in range(1, 2 * N + 2):
        v = v3(factorial(i))
        if i * v3(x) - v >= N: continue
        p = pow(x % 3**(N + v + 2), i, 3**(N + v + 2)) // 3**v
        total = (total + p % M * pow(factorial(i) // 3**v, -1, M)) % M
    return total
exp_ok = sum(1 for m in ms
             if pow(4, anchor(m)[0], 3**26) * exp3(3**(anchor(m)[1] + 1) * ((m - anchor(m)[0]) // 3**anchor(m)[1]) * USTAR, 26) % 3**26
                == pow(4, m, 3**26))

# ---------- supplementary 2: exhaustive c=4 branch in [5, 50000] (random 300 hits it only ~1 time) ----------
c4 = list(range(247, 50001, 243))    # all m = 4 + 243t >= 5 with v3(m-4) >= 5
c4_ok = sum(1 for m in c4 if all(window_check(m)[4]))
assert all(window_check(m)[0] == 4 for m in c4)

print(f"u*: 60 digits, lteCoeff-stabilized (levels 59/62/64 agree), head 121022..., unit; "
      f"log-series method agrees mod 3^60")
print(f"anchor rule == I29 deepest-paid-point anchor for ALL m in [5, 50000]")
print(f"(W) window form, 300 random m in [5,50000] (seed 128, distinct): {match}/300 exact full-window matches; "
      f"row-level {rows_ok}/{rows_tot}; head rows {heads}/300; carry-free reconstruction {recons}/300")
print(f"    c-histogram {c_hist}; k-histogram {dict(sorted(k_hist.items()))}")
print(f"(A) all-order congruence mod 3^26, same 300 m: {exp_ok}/300")
print(f"(X) exhaustive c=4 branch sweep, m=4+243t<=50000 ({len(c4)} cases): {c4_ok}/{len(c4)}")
print(f"mismatch cases: {bad if bad else 'NONE'}")
