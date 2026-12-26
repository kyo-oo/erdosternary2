# ustar3adic.py — Operation 114 compute weapon (restored after wipe; receipts re-verified)
# u* = 3-adic log(4)/3: exp_3(3 u*) = 4, certified mod 3^60.
# log(4) = log(1+3) = sum_{k>=1} (-1)^{k+1} 3^k / k  (3-adically convergent)
# u* = log(4)/3 = sum_{k>=1} (-1)^{k+1} 3^{k-1} / k
def v3(n):
    v = 0
    while n % 3 == 0 and n:
        v += 1; n //= 3
    return v

def ustar_int(M=60):
    """u* mod 3^M as an integer (unit: u* = 1 mod 3)."""
    m = 3**M
    s = 0
    for k in range(1, M + 12):
        e = k - 1 - v3(k)
        assert e >= 0, k
        oddpart = k // 3**v3(k)              # coprime to 3
        t = pow(3, e, m) * pow(oddpart, -1, m) % m
        s = (s + (t if k % 2 == 1 else -t)) % m
    return s

def exp3_mod(z, M):
    """exp_3(z) mod 3^M for integer z divisible by 3. Terms z^k/k!, per-term exact division."""
    m = 3**M
    s = 1
    for k in range(1, 2*M + 4):
        num = pow(z, k)                      # exact integer (big but fine)
        d = 1
        for i in range(1, k+1):
            d *= i
        vd = v3(d)
        assert v3(num) >= vd                 # term is 3-adically integral
        t = (num // 3**vd) * pow(d // 3**vd, -1, m) % m
        s = (s + t) % m
        # NOTE: term valuation k - v3(k!) is NOT monotone (drops at multiples of 9),
        # so no early break; loop bound suffices since v3(k!) <= k/2 => terms past 2M vanish.
    return s

def digits3(n):
    d = []
    while n:
        d.append(n % 3); n //= 3
    return d

def quiet(n):
    while n:
        if n % 3 == 2:
            return False
        n //= 3
    return True

def first_two_row(X):
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3; p += 1
    return None

def L(u, n, i):
    """i-th 3-adic digit of n*u* (u = ustar_int(prec large enough))."""
    return (n * u // 3**i) % 3

def decompose(K):
    """K = a + 3^s*j, 3 ∤ j, s >= 1, 4^a < 3^(s+1). Returns (a, s, j)."""
    for a in (0, 1, 4):
        r = K - a
        if r <= 0:
            continue
        s = 0
        while r % 3 == 0:
            r //= 3; s += 1
        if s >= 1 and 4**a < 3**(s+1):
            return (a, s, r)
    return None

def exp3_check(M=24):
    u = ustar_int(M)
    return u, exp3_mod(3*u % 3**(M+1), M) == 4 % 3**M

if __name__ == "__main__":
    u, ok = exp3_check(30)
    assert ok, "exp_3(3u*) == 4 FAILED"
    ds = digits3(u)
    assert ds[:10] == [1, 2, 1, 0, 2, 2, 0, 1, 0, 2], f"digit mismatch: {ds[:10]}"
    # witness decompose (Theorem III witness)
    assert decompose(398808318) == (0, 1, 132936106)
    # Theorem 1 spots
    assert digits3(16) == [1, 2, 1] and not quiet(16)
    assert digits3(128)[:5] == [2, 0, 2, 1, 1] and not quiet(128)
    # ladder kills
    assert not quiet(4**3) and not quiet(4**12) and not quiet(4**13)
    # ODD-2
    assert all(pow(2, e, 9) in (2, 5, 8) for e in range(1, 40, 2))
    # power census m <= 30
    assert [m for m in range(31) if quiet(4**m)] == [0, 1, 4]
    print("ustar3adic selftest: ALL PASS")
