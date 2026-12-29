#!/usr/bin/env python3
"""Task 5: explicit exponents with large r(K) via the free-choice construction (a = 0, s = 1, K = 3j, j = 1 mod 3).
For such K the only admissible decomposition is s = 1 (Lemma ONE), so r(K) = min{r : N_r(1) > first2(K)}.
Rows of H (4^K = 1 + 9 H, H = c + 9 Q(c), c = j u*): row 0 = L_0, row i >= 1 = (L_i + kappa_i) mod 3 with kappa_i
determined by L_0..L_{i-1}; choose L_i so that the digit is not 2 (2 choices; take the smaller L_i, and also a
variant taking the larger).  Output: K, oracle first2, r(K) by direct predictions, verification.
Usage: python3 -I construct.py Pmax"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core as c

Pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
NB = Pmax + 6
U = c.ustar_robust(NB + 2)


def H_rows(cmod, M):
    """H = sum_{k>=1} 3^{2(k-1) - v_3(k!)} c^k u_k^{-1} mod M (n = 2)."""
    H = 0
    ck = 1
    k = 1
    while 2 * (k - 1) - c.V3F[k] <= NB:
        ck = ck * cmod % M
        H = (H + pow(3, 2 * (k - 1) - c.V3F[k], M) * ck % M * c.uk_inv(k, M)) % M
        k += 1
    return H


def build(P, prefer_low=True):
    """c mod 3^(P+1) with rows 0..P of H quiet; row 0 = 1 (c = 1 mod 3)."""
    M = 3 ** (NB)
    L = [1]                    # digits of c chosen so far
    cmod = 1
    for i in range(1, P + 1):
        H = H_rows(cmod, 3 ** (i + 1))
        kappa = (H // 3 ** i) % 3          # digit of H at row i for L_i = 0 is (0 + kappa) mod 3
        opts = [x for x in (0, 1, 2) if (x + kappa) % 3 != 2]
        assert len(opts) == 2
        x = min(opts) if prefer_low else max(opts)
        L.append(x)
        cmod += x * 3 ** i
    return cmod, L


for P in (20, 40, 60, 80, 100, Pmax):
    if P > Pmax:
        continue
    cmod, L = build(P)
    j = cmod * pow(U % 3 ** (P + 1), -1, 3 ** (P + 1)) % 3 ** (P + 1)
    assert j % 3 == 1
    K = 3 * j
    dec = c.decomp(K)
    assert dec == [(1, 0, j)], dec
    f2 = c.first_two(K, P + 12)
    r, det = c.rK_direct(K, c.ustar_robust(P + 12), rmax=400)
    # verify: order-r' predictions for r' < r are 2-free in their range (direct), and 4^K quiet below f2
    ok = True
    for rr in range(1, r):
        Pr, Nr = c.predict(0, 1, j, rr, c.ustar_robust(P + 12))
        if 2 in c.digits_low(Pr, Nr):
            ok = False
    print(f'P={P}: K={K} ({len(str(K))} digits), only decomposition {dec == [(1, 0, j)]}, oracle first2 = {f2} (expected {P + 3}), '
          f'r(K) = {r} (direct), all lower orders 2-free in range: {ok}, digits of K mod 81 = {K % 81}')
