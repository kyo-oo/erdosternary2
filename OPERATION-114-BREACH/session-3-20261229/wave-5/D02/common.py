"""u* = log(4)/3 in Z_3 mod 3^N  (copy of the CORRECT ustar_mod from scripts/audit_intelligence.py,
plus an independent reference via 4^(3^t) -> 1)."""
M_ODD = 3  # unused placeholder


def ustar_mod(N):
    """u* mod 3^N, series log(1+3) = sum (-1)^(k+1) 3^k / k, term k vanishes mod 3^(N+1) iff k - v3(k) >= N+1."""
    M = 3 ** (N + 1)
    log4 = 0
    T = N + 1
    for k in range(1, 2 * T + 1):
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e < T:
            term = pow(3, k - e, M) * pow(kp, -1, M) % M
            log4 = (log4 + term) if k % 2 == 1 else (log4 - term)
    return (log4 % M) // 3


def ustar_ref(N):
    """Independent reference: 4^(3^t) = exp(3^(t+1) u*), so (4^(3^t)-1)/3^(t+1) = u* + O(3^(t+1)).
    Hence with t = N-1 (v_3(4^(3^t)-1) = t+1 exactly by LTE) the quotient is u* mod 3^N."""
    t = N - 1
    M = 3 ** (N + t + 1)
    v = (pow(4, 3 ** t, M) - 1) % M
    assert v % 3 ** (t + 1) == 0 and (v // 3 ** (t + 1)) % 3 != 0
    return (v // 3 ** (t + 1)) % 3 ** N


def digits_low(x, n):
    return [(x // 3 ** i) % 3 for i in range(n)]
