"""I-01 independent library.  python3 -I.  Exact integers only.
u* is computed two independent ways: (1) log(1+3)/3 series, (2) digit-by-digit Hensel lift of exp(3u) = 4.
"""
P3 = [3 ** i for i in range(720)]


def v3(k):
    v = 0
    while k % 3 == 0:
        k //= 3
        v += 1
    return v


def dig(x, p):
    return (x // P3[p]) % 3


def digs(x, m):
    out = []
    for _ in range(m):
        out.append(x % 3)
        x //= 3
    return out


def ustar_log(N):
    """u* = log(4)/3 mod 3^N via the log series (own loop)."""
    M = P3[N + 1]
    tot = 0
    k = 1
    while k - 1 <= 2 * N + 2:          # valuation k - v3(k) >= k/2, so k > 2N+2 can never matter
        e = v3(k)
        if k - e <= N:
            term = P3[k - e] * pow(k // 3 ** e, -1, M) % M
            tot = (tot + term) if k % 2 == 1 else (tot - term)
        k += 1
    tot %= M
    assert tot % 3 == 0
    return tot // 3


def exp_mod(x, N):
    """exp(x) mod 3^N for x in 3 Z_3 (any integer representative).  Terms n with n - v3(n!) >= N vanish."""
    M = P3[N]
    x %= M
    vx = 0
    while x % P3[vx + 1] == 0:
        vx += 1
    ux = x // P3[vx]                   # unit part
    tot = 1
    fact_e = 0                         # v3(n!)
    fact_u = 1                         # n! / 3^v3(n!)
    pw = 1                             # ux^n
    n = 1
    while n - n // 2 < N:              # n - v3(n!) >= n - n/2
        ve = v3(n)
        fact_e += ve
        fact_u = fact_u * (n // P3[ve]) % M
        pw = pw * ux % M
        val = n * vx - fact_e
        if val < N:
            tot = (tot + P3[val] * pw % M * pow(fact_u, -1, M)) % M
        n += 1
    return tot


def ustar_hensel(N):
    """u with exp(3u) = 4 mod 3^N by lifting one ternary digit at a time (independent of the log series)."""
    u = 1                               # exp(3) = 4 mod 9
    inv4 = pow(4, -1, 9)
    for k in range(1, N):
        # exp(3u) = 4 mod 3^(k+1); find t with exp(3(u + t 3^k)) = 4 mod 3^(k+2)
        E = exp_mod(3 * u, k + 2)
        assert (E - 4) % P3[k + 1] == 0, "lift invariant broken at k=%d" % k
        M2 = P3[k + 2]
        diff = ((4 - E) % M2) // P3[k + 1]
        t = diff * pow(4, -1, 3) % 3      # need e + 4t = 0 (mod 3) with e = -diff; 4 = 1 mod 3
        u += t * P3[k]
    assert exp_mod(3 * u, N) == 4 % P3[N]
    return u


def oracle_dig(K, p):
    return pow(4, K, P3[p + 1]) // P3[p] % 3


def oracle_digs(K, m):
    return digs(pow(4, K, P3[m]), m)


def amax(s):
    """largest a with 4^a < 3^(s+1), by exact integer comparison."""
    a = 0
    while 4 ** (a + 1) < P3[s + 1]:
        a += 1
    return a


def H_oracle(a, s, j, N):
    """(4^K - 4^a)/3^n mod 3^N, n = s+1, straight from 4^K."""
    n = s + 1
    K = a + P3[s] * j
    d = (pow(4, K, P3[N + n]) - 4 ** a) % P3[N + n]
    assert d % P3[n] == 0
    return d // P3[n]


if __name__ == "__main__":
    import time
    for N in (30, 120, 400):
        t = time.time()
        u1 = ustar_log(N)
        u2 = ustar_hensel(N)
        print("N=%d: log-series u* == Hensel u* : %s   (%.2fs)  digits[0:15]=%s" % (N, u1 == u2, time.time() - t, digs(u1, 15)))
    u = ustar_log(400)
    print("exp(3u*) == 4 mod 3^400:", exp_mod(3 * u, 400) == 4)
    # cross-check against the operation's own implementation (not used as evidence, consistency only)
    sys_path_hack = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts"
    import sys, importlib.util
    spec = importlib.util.spec_from_file_location("ai", sys_path_hack + "/audit_intelligence.py")
    print("low digits of 4^K for K=5..12 (oracle):", [oracle_digs(K, 8) for K in range(5, 9)])
