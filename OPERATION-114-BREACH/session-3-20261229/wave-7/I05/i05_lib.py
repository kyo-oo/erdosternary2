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
