#!/usr/bin/env python3
"""A11 shared lib — negative lane / anti-symmetry audit primitives.
All core quantities computed THREE WAYS where feasible:
  (A) pow-inverse  (B) extended-Euclid  (C) Hensel digit lift   (+D) negExp positive-power rep.
"""
import random
from itertools import product

P = [3**i for i in range(200)]

def digits3(x, k):
    """low-to-high ternary digits of x, k of them."""
    d = []
    for _ in range(k):
        d.append(x % 3); x //= 3
    return d

def fd(x, k=10**9):
    """first row with digit == 2, else -1"""
    i = 0
    while i < k:
        if x % 3 == 2: return i
        x //= 3; i += 1
    return -1

def cleanU(x, k): return fd(x, k) < 0

def v3(m):
    a = 0
    while m % 3 == 0: m //= 3; a += 1
    return a

def lowest_nonzero_digit(m):
    """t mod 3 where m = 3^a * t, 3∤t; 0 if m == 0."""
    if m == 0: return 0
    while m % 3 == 0: m //= 3
    return m % 3

def inv_pow(u, M):   return pow(u, -1, M)
def inv_euclid(u, M):
    a, b = M, u % M
    x0, x1 = 0, 1
    while b:
        q = a // b
        a, b = b, a - q*b
        x0, x1 = x1, x0 - q*x1
    assert a == 1, "not a unit"
    return x0 % M
def inv_hensel(u, K):
    """inverse of unit u mod 3^K, digit-by-digit Hensel (u % 3 == 1 or 2)."""
    w = u % 3
    assert w in (1, 2)
    if w == 2: w = 2           # 2*2=4≡1 mod 3
    for k in range(1, K):
        # lift w -> w + t*3^k so that u*w ≡ 1 mod 3^(k+1)
        t = ((1 - u*w) // P[k]) % 3
        w += t * P[k]
    assert (u * w) % P[K] == 1
    return w

def negExp(m, p):
    """I15's negExp: e with 4^e ≡ 4^(-m) mod 3^(p+1)."""
    r = m % P[p]
    return 0 if r == 0 else P[p] - r

def rho_neg(m, K):
    """first row of digit 2 in 4^(-m) mod 3^K (K rows: 0..K-1); -1 if clean."""
    # method D (independent positive-power rep): 4^{-m} = 4^{3^(K-1) - m} mod 3^K  (ord(4)=3^(K-1) mod 3^K)
    e = (P[K-1] - m) % P[K-1]
    return fd(pow(4, e, P[K]), K)

def rho_pos(m, K):
    return fd(pow(4, m, P[K]), K)

def clean_residues(K):
    """all residues mod 3^K with every ternary digit in {0,1} (as a sorted list)."""
    out = [0]
    for i in range(K):
        out = out + [r + P[i] for r in out]
    return out

def three_way_inverse_checks(K, us, tag):
    """M = 3^K; verify pow / euclid / hensel inverses agree on sample us."""
    M = P[K]
    for u in us:
        a, b, c = inv_pow(u, M), inv_euclid(u, M), inv_hensel(u, K)
        assert a == b == c, (tag, u, a, b, c)
    return True
