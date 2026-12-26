# KG-08 library — the quiet-power hunt engines (spine + faces + repunit + u*)
# All arithmetic exact big-int. No floats in any decision.
import random

PY = "/home/z/.venv/bin/python3"

def pow_digit(K, p):
    """d_p(4^K) = (4^K // 3^p) % 3  — the brief's modular weapon (exact)."""
    return pow(4, K, 3 ** (p + 1)) // (3 ** p) % 3

def first2_pow(K, cap=200):
    """Engine A: early-exit per-digit pow scan. Returns first2(4^K) (position of
    first ternary digit 2), or cap+1 if nothing <= cap (never expected; caller escalates)."""
    for p in range(1, cap + 1):
        if pow_digit(K, p) == 2:
            return p
    return cap + 1  # sentinel: quiet through cap

def digits_bigint(X):
    """little-endian ternary digits of exact integer X"""
    ds = []
    while X:
        X, r = divmod(X, 3)
        ds.append(r)
    return ds

def quiet_bigint(X):
    if X == 0:
        return True
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return False
    return True

def first2_bigint(X):
    """first 2 position in exact integer X (0-based column)."""
    p = 0
    while X:
        X, r = divmod(X, 3)
        if r == 2:
            return p
        p += 1
    return -1  # quiet

def first2_sweep(lo, hi, cap=46):
    """Engine C: incremental mulmod sweep x <- 4x mod 3^cap for m in [lo, hi).
    Returns list F where F[m-lo] = first2(4^m), sentinel cap+1 if quiet through cap.
    Exact: x = 4^m mod 3^cap preserves the low `cap` ternary digits of 4^m."""
    M = 3 ** cap
    out = []
    x = pow(4, lo, M)  # 4^lo mod 3^cap
    for m in range(lo, hi):
        # digits of 4^m = digits of x below cap
        y = x
        p = 0
        f2 = cap + 1
        while y:
            y, r = divmod(y, 3)
            if r == 2:
                f2 = p
                break
            p += 1
        out.append(f2)
        x = 4 * x % M
    return out

def v3(n):
    if n == 0:
        return 10 ** 9
    t = 0
    while n % 3 == 0:
        n //= 3
        t += 1
    return t

def u_star(n, witness_t=None):
    """u* mod 3^n := lim_t u_t, u_t = (4^(3^t)-1)/3^(t+1).
    Route: x = 4^(3^(n-1)) mod 3^(2n)  ->  u_{n-1} mod 3^n  (v3(x-1) = n exactly < 2n).
    Stabilization: u_{n-1} = u* mod 3^n since u_{k+1} = u_k mod 3^(k+1).
    Returns (u*, u*_witness2) from t = n-1 and t = n (second route, agreement mod 3^n)."""
    t1 = n - 1
    x1 = pow(4, 3 ** t1, 3 ** (2 * n))
    u1 = ((x1 - 1) // (3 ** (t1 + 1))) % (3 ** n)
    t2 = n
    x2 = pow(4, 3 ** t2, 3 ** (2 * n + 2))
    u2 = ((x2 - 1) // (3 ** (t2 + 1))) % (3 ** n)
    assert u1 == u2, "u* stabilization failed"
    return u1

def exp3_check(u, P):
    """Verify exp_3(3u) == 4 mod 3^P by exact 3-adic series:
    term_k = (3u)^k/k! as a 3-adic integer mod 3^P (unit part inverted)."""
    mod = 3 ** P
    x = 3 * u % mod
    total = 1
    xk = 1  # x^k with valuation stripped handled per-term
    for k in range(1, 4 * P):
        # x^k has v3 = k; k! has v3 = e; term v3 = k-e >= P => stop after k-e>=P for all later? e grows ~k/2 so once k - e(k) >= P we can stop
        # compute e = v3(k!)
        kf = 1
        e = 0
        kk = k
        # k! valuation
        p3 = 3
        while p3 <= k:
            e += k // p3
            p3 *= 3
        if k - e >= P:
            break
        num = pow(x, k, mod * (3 ** e)) // (3 ** e) % mod  # x^k // 3^e mod 3^P  (x^k has v3 >= k >= e)
        # careful: x^k mod (mod*3^e) then divide by 3^e: exact only if we track full value; instead compute x^k exactly then divide
        num = (x ** k) // (3 ** e) % mod
        denom_unit = 1
        for i in range(2, k + 1):
            j = i
            while j % 3 == 0:
                j //= 3
            denom_unit = denom_unit * j % mod
        inv = pow(denom_unit, -1, mod)
        total = (total + num * inv) % mod
    return total % mod

def repunit_mod(v, P):
    """R_v = (4^v - 1)/3 mod 3^P (exact: v3(4^v-1) = 1+v3(v) <= 1+log3(v) < P+1 required)."""
    x = pow(4, v, 3 ** (P + 1))
    return ((x - 1) // 3) % (3 ** P)

def repunit_quiet_prefix(v, P):
    """first2(R_v) computed mod 3^P (returns P+1 sentinel if quiet through P)."""
    r = repunit_mod(v, P)
    p = 0
    while r:
        r, d = divmod(r, 3)
        if d == 2:
            return p
        p += 1
    return P + 1
