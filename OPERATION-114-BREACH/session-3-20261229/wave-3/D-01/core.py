#!/usr/bin/env python3
"""D-01 core: u* = log(4)/3 in Z_3, two independent computations, digit helpers.

Convention (repo `digit3`): d_p(x) = (x // 3^p) % 3, LSB-indexed.
E = {x in Z_3 : all d_p(x) in {0,1}};  D(n) = least p with d_p(n u*) = 2 (None if none below LIM).
"""
import numpy as np

# ---------------------------------------------------------------- u* by the logarithm series
def ustar_series(N):
    """log(4) = sum_{k>=1} (-1)^(k+1) 3^k / k computed mod 3^(N+1), then divided by 3.
    Term k has valuation k - v_3(k); it vanishes mod 3^(N+1) iff k - v_3(k) >= N+1.
    k - v_3(k) is NOT monotone in k, so scan k up to 2(N+1) (for k > 2(N+1), k - v_3(k) > N+1)."""
    M = 3 ** (N + 1)
    T = N + 1
    log4 = 0
    for k in range(1, 2 * T + 1):
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e < T:
            term = pow(3, k - e, M) * pow(kp, -1, M) % M
            log4 = (log4 + term) if k % 2 == 1 else (log4 - term)
    return (log4 % M) // 3


# ---------------------------------------------------------------- independent reference
def ustar_iter(N, t=None):
    """Independent reference: u* mod 3^N = lim_t (4^(3^t) - 1)/3^(t+1) mod 3^N.
    Since 4^(3^t) = exp(3^(t+1) u*), (4^(3^t)-1)/3^(t+1) = u* + O(3^(t+1)); take t >= N-1.
    4^(3^t) is computed by t cubings modulo 3^(N+t+1) (so that the division is exact)."""
    if t is None:
        t = N
    Mod = 3 ** (N + t + 1)
    x = 4 % Mod
    for _ in range(t):
        x = pow(x, 3, Mod)
    return ((x - 1) // 3 ** (t + 1)) % 3 ** N


def digits_low(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


# ---------------------------------------------------------------- census machinery
class Census:
    """D(n) for many n via a lookup table on the low LIMB digits of n*u* mod 3^LIMB."""
    def __init__(self, LIMB=13, NMAX=130):
        self.LIMB = LIMB
        self.P = 3 ** LIMB
        self.u = ustar_series(NMAX + 3)
        self.u13 = self.u % self.P
        self.NMAX = NMAX
        tab = np.full(self.P, LIMB, dtype=np.uint8)   # default: no 2 in the limb
        c = np.arange(self.P, dtype=np.int64)
        for p in range(LIMB):
            d = (c // 3 ** p) % 3
            hit = np.nonzero((d == 2) & (tab == LIMB))[0]
            tab[hit] = p
        self.TAB = tab
        self.M130 = 3 ** NMAX

    def D_big(self, n):
        """Exact D(n) when the low LIMB digits contain no 2 (None if still none in NMAX digits)."""
        c = n * self.u % self.M130
        c //= 3 ** self.LIMB          # digits 0..LIMB-1 are known to be in {0,1}
        for p in range(self.LIMB, self.NMAX):
            if c % 3 == 2:
                return p
            c //= 3
        return None

    def D(self, n):
        pos = int(self.TAB[(n * self.u13) % self.P])
        if pos < self.LIMB:
            return pos
        return self.D_big(n)


# ---------------------------------------------------------------- exponential (precision-safe)
def v3fact(k):
    v, q = 0, 3
    while q <= k:
        v += k // q
        q *= 3
    return v


def exp3(x, N):
    """exp(x) mod 3^N for x in 3 Z_3.  x must be given modulo 3^(2N+2) (a tuple (value, modulus) or an
    integer assumed exact mod 3^(2N+2)).  Term k has valuation k - v_3(k!) >= (k+1)/2, so k <= 2N+1."""
    if isinstance(x, tuple):
        x = x[0]
    total = 1
    # NOTE: k - v_3(k!) = (k + s_3(k))/2 is NOT monotone in k (k=8 -> 6, k=9 -> 5), so there is no early break;
    # for k <= 2N+2 the terms with k - v_3(k!) >= N are automatically 0 mod 3^N.
    for k in range(1, 2 * N + 3):
        v = v3fact(k)
        E = v + 1
        M = 3 ** (N + E)
        xk = pow(x % M, k, M)
        assert xk % 3 ** v == 0
        unit = 1
        for m in range(2, k + 1):
            mm = m
            while mm % 3 == 0:
                mm //= 3
            unit = unit * mm % M
        term = (xk // 3 ** v) * pow(unit, -1, M) % M
        total = (total + term) % 3 ** N
    return total


def exp_ustar_times(c, N):
    """exp_3(3 c u*) mod 3^N for a 3-adic integer c given mod 3^(N+1) (c*u* needs one extra digit... actually
    3 c u* mod 3^(2N+2) needs c u* mod 3^(2N+1); c is assumed exact as a python integer or known mod 3^(2N+1))."""
    u = ustar_series(2 * N + 2)
    return exp3((3 * c * u) % 3 ** (2 * N + 2), N)
