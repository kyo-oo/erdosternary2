"""I05 shared library: exact integer helpers (python3 -I safe)."""
import importlib.util
import math
import os

_AI = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts/audit_intelligence.py"
_spec = importlib.util.spec_from_file_location("audit_intelligence", _AI)
_ai = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_ai)
ustar_mod = _ai.ustar_mod          # the PINNED implementation (SEAT-COMMON §2)

_UC = {}


def U(N):
    """u* mod 3^N via the pinned ustar_mod."""
    if N not in _UC:
        _UC[N] = ustar_mod(N) % 3 ** N
    return _UC[N]


def ustar_ref(N):
    """independent reference: u* mod 3^N = lim_t (4^(3^t)-1)/3^(t+1)."""
    t = N + 2
    M = 3 ** (N + t + 1)
    return ((pow(4, 3 ** t, M) - 1) // 3 ** (t + 1)) % 3 ** N


def v3(n):
    if n == 0:
        return 10 ** 9
    v = 0
    n = abs(n)
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def v3fact(k):
    v = 0
    p = 3
    while p <= k:
        v += k // p
        p *= 3
    return v


def log3(x):
    """log_3 of a positive integer, exact-ish via bit length and math.log."""
    x = abs(int(x))
    if x == 0:
        return float("-inf")
    b = x.bit_length()
    if b > 900:
        x = x >> (b - 900)
    return math.log(x) / math.log(3) + max(0, b - 900) * math.log(2) / math.log(3)


def log3_exact_floor(x):
    """floor(log_3 x) for integer x >= 1, exactly."""
    f = 0
    while 3 ** (f + 1) <= x:
        f += 1
    return f


def dl(x, n):
    """low-to-high ternary digits of x (n digits)."""
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def d(x, p):
    return (x // 3 ** p) % 3


def bareiss(mat):
    """exact determinant (Bareiss fraction-free elimination)."""
    n = len(mat)
    mat = [row[:] for row in mat]
    if n == 0:
        return 1
    sign = 1
    prev = 1
    for k in range(n - 1):
        if mat[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if mat[r][k] != 0), None)
            if piv is None:
                return 0
            mat[k], mat[piv] = mat[piv], mat[k]
            sign = -sign
        mk = mat[k]
        for i in range(k + 1, n):
            mi = mat[i]
            mik = mi[k]
            mkk = mk[k]
            for j in range(k + 1, n):
                mi[j] = (mi[j] * mkk - mik * mk[j]) // prev
            mi[k] = 0
        prev = mat[k][k]
    return sign * mat[-1][-1]


_AC = {}


def A_of(s):
    """A(s) = max{a : 4^a < 3^(s+1)}; A_s = {0..A(s)}."""
    if s not in _AC:
        a = 0
        while 4 ** (a + 1) < 3 ** (s + 1):
            a += 1
        _AC[s] = a
    return _AC[s]


def admissible(K):
    """admissible scales: K = a + 3^s j, a = K mod 3^s, j >= 1, 3 !| j, 4^a < 3^(s+1)  ( <=> a <= A(s) )."""
    out = []
    s = 1
    p3 = 3
    while p3 <= K:
        a = K % p3
        j = K // p3
        if j % 3 != 0 and a <= A_of(s):
            out.append((s, a, j))
        s += 1
        p3 *= 3
    return out


def floor_log3(x):
    """floor(log_3 x) for integer x >= 1, exactly (bit-length guess + integer verification)."""
    if x < 3:
        return 0
    g = int((x.bit_length() - 1) * 0.6309297535714574)
    while 3 ** (g + 1) <= x:
        g += 1
    while 3 ** g > x:
        g -= 1
    return g


def core(a, j, N):
    """c = 4^a j u* mod 3^N."""
    M = 3 ** N
    return pow(4, a, M) * (j % M) % M * U(N) % M


_KU = {}


def _kunit_inv(k, M):
    key = (k, M)
    if key not in _KU:
        u = 1
        for m in range(2, k + 1):
            u *= m // (3 ** v3(m))
        _KU[key] = pow(u % M, -1, M)
    return _KU[key]


def pi(c, a, s, N):
    """pi_{a,s}(c) mod 3^N: sum_{k>=1} 3^((k-1)(s+1)) c^k / (k! 4^(a(k-1)))."""
    M = 3 ** N
    c %= M
    inv4a = pow(pow(4, a, M), -1, M)
    cp = 1          # c^k
    ip = 1          # inv4a^(k-1)
    tot = 0
    k = 1
    while (k - 1) * (s + 0.5) < N + 1:
        v = (k - 1) * (s + 1) - v3fact(k)
        if v < N:
            cp = cp * c % M
            term = pow(3, v, M) * cp % M * _kunit_inv(k, M) % M * ip % M
            tot = (tot + term) % M
        k += 1
        ip = ip * inv4a % M
    return tot


def D_of(c, N):
    """least i with digit i of c equal to 2 (None if none in N digits)."""
    x = c
    for i in range(N):
        if x % 3 == 2:
            return i
        x //= 3
    return None


def pad(s, n=10 ** 5):
    """Seat directory path helper."""
    return os.path.join("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05", s)


def check_pair(K, e_i, e_k, N=40):
    """AR(i)-(iv) and D(c) for one pair of admissible scales e_i=(s,a,j) < e_k=(s2,a2,j2) of K.
    All congruences are computed with enough digits (N + (s2-s)) so that gaps > N are handled."""
    s, a, j = e_i
    s2, a2, j2 = e_k
    g = s2 - s
    Np = N + g
    Mp = 3 ** Np
    up = L_U = U(Np)
    M = 3 ** N
    u = U(N)
    r = j % 3 ** g
    cs = pow(4, a, Mp) * (j % Mp) % Mp * up % Mp          # c_s  mod 3^(N+g)
    cs2 = pow(4, a2, M) * (j2 % M) % M * u % M            # c_s' mod 3^N
    out = {}
    # AR(i): 3^g c_s' = 4^(a2-a) c_s - 4^a2 r u*   (mod 3^N)   [lhs needs c_s' mod 3^N only]
    out["ar1"] = pow(3, g, Mp) * cs2 % Mp == (pow(4, a2 - a, Mp) * cs - pow(4, a2, Mp) * r % Mp * up) % Mp
    # AR(ii): c_s = 4^a r u* (mod 3^g)
    out["ar2a"] = cs % 3 ** g == pow(4, a, Mp) * r % Mp * up % 3 ** g
    # AR(ii) 4-power form: 4^a2 = 4^a (1 + 3^(s+1) r u*) (mod 3^(2s+2))
    mod2 = 3 ** (2 * s + 2)
    out["ar2b"] = pow(4, a2, mod2) == pow(4, a, mod2) * (1 + 3 ** (s + 1) * r % mod2 * U(2 * s + 2)) % mod2
    # AR(ii) digit forms: d_(s+1+i)(4^K) = d_(s+1+i)(4^a2) and rows 0..s of c_s = digits of 4^a2 at s+1..2s+1
    XK = pow(4, K, mod2)
    A2 = pow(4, a2, mod2)
    out["ar2c"] = all(d(XK, s + 1 + q) == d(A2, s + 1 + q) for q in range(s + 1))
    out["ar2d"] = all(dl(cs, 2 * s + 2)[q] == d(A2, s + 1 + q) for q in range(s + 1))
    # AR(iii): pi_{a2,s2}(c_s') = (pi_{a,s}(c_s) - B)/3^g,  B = (4^a2 - 4^a)/3^(s+1)
    Ps = pi(cs, a, s, Np)
    Ps2 = pi(cs2, a2, s2, N)
    B = (4 ** a2 - 4 ** a) // 3 ** (s + 1)
    Dv = (Ps - B) % Mp
    out["ar3"] = Dv % 3 ** g == 0 and Dv // 3 ** g % M == Ps2
    # AR(iv): c_s' = 4^(3^s r) (c_s - 4^a r u*)/3^g  (mod 3^N)
    rhs = pow(4, 3 ** s * r % Mp, Mp) * ((cs - pow(4, a, Mp) * r % Mp * up) % Mp) % Mp
    out["ar4"] = rhs % 3 ** g == 0 and rhs // 3 ** g % M == cs2
    # Theorem S(ii)(iii)
    out["S"] = s2 >= 2 * s + 1 and 4 ** (3 ** s) < 3 ** (s2 + 1) and a2 >= 3 ** s
    # D(c_s): socket kill at the smaller scale
    Dc = D_of(cs, N)
    out["kill"] = Dc is not None and Dc <= s
    pos = s + 1 + (Dc if Dc is not None else 0)
    out["kill_pos"] = pos if out["kill"] else None
    out["Dc"] = Dc
    return out
