#!/usr/bin/env python3
"""Counterexample to the pinned u* implementation (scripts/audit_intelligence.py::ustar_mod):
it breaks at the first k with k - v_3(k) >= N+1, but k - v_3(k) is not monotone in k (e.g. 8 -> 8, 9 -> 7),
so for some N it drops non-vanishing terms of the log series."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core as c

bad = [N for N in range(1, 200) if c.ustar_pinned(N) != c.ustar_robust(N)]
print('N in 1..199 with pinned != robust:', bad)
print('u* digits (robust) 0..23:', c.digits_low(c.ustar_robust(24), 24))
print('u* digits (pinned, N=7):', c.digits_low(c.ustar_pinned(7), 7), ' robust:', c.digits_low(c.ustar_robust(7), 7))
# exp check of the robust version: exp(3U) = 4 mod 3^40
def exp3(x, N):
    M = 3 ** (N + 1)
    S = 0
    k = 0
    while k - c.V3F[k] <= N:
        t = pow(3, k - c.V3F[k], M) * pow(x // 3, k, M) % M * c.uk_inv(k, M) % M if k > 0 else 1
        S = (S + t) % M
        k += 1
    return S
U = c.ustar_robust(40)
print('exp(3 u*) = 4 mod 3^40 (robust):', exp3(3 * U, 40) == 4 % 3 ** 40)
