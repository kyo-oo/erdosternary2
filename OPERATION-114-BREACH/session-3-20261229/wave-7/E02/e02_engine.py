"""E02 engine: exact 3-adic arithmetic for the Worldtrace lock (python3 -I).
All decisions use exact integers.  u* = log(4)/3 in Z_3 via scripts/audit_intelligence.py:ustar_mod."""
import importlib.util

AI = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts/audit_intelligence.py"
SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/E02"
_spec = importlib.util.spec_from_file_location("ai", AI)
ai = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ai)
ustar_mod = ai.ustar_mod          # u* mod 3^N  (pinned convention)


def v3(n):
    """Exact v_3(n); None means infinity (n == 0)."""
    if n == 0:
        return None
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def c_exact(s):
    """c(s) = (4^(3^s) - 1) / 3^(s+1), exact integer."""
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def c_mod(s, N):
    """c(s) mod 3^N via x -> x^3 from 4 (no big integers): 4^(3^s) mod 3^(N+s+1), exact division."""
    M = 3 ** (N + s + 1)
    x = 4 % M
    for _ in range(s):
        x = pow(x, 3, M)
    return (x - 1) // 3 ** (s + 1) % 3 ** N


def A(u):
    """Corpus head: A(u) = (c(1) * u) mod 9 with c(1) = 7."""
    return (7 * u) % 9


def W_exact(u, s):
    """W_s(u) = 2u(4^(3^s)-1) - (6A(u)-27) 3^s as an exact integer."""
    return 2 * u * (4 ** (3 ** s) - 1) - (6 * A(u) - 27) * 3 ** s


def W_val_exact(u, s):
    return v3(W_exact(u, s)) - s


def W_val_mod(u, s, N):
    """v_3(W_s(u)) - s using c(s) mod 3^N (exact integers); returns >= N-1-s if the residue is 0."""
    r = (6 * u * c_mod(s, N) + 27 - 6 * A(u)) % 3 ** N      # W_s(u)/3^s mod 3^N
    v = v3(r)
    return (v if v is not None else N)  # v is v_3(W_s)-s, capped at N


def rho1(u, N):
    """all-ones depth rho_1(u) = v_3(X(u)), X(u) = 2u u* - 2A(u) + 9, computed mod 3^N (capped at N)."""
    X = (2 * u * ustar_mod(N) - 2 * A(u) + 9) % 3 ** N
    v = v3(X)
    return (v if v is not None else N)


def predicted_pattern(u, smax, N):
    """1 + min(rho1(u), s+1+v_3(u)) for s = 1..smax, with ties marked as '>='."""
    if u == 0:
        return ["=3"] * smax          # W_s(0) = 27 * 3^s
    r = rho1(u, N)
    out = []
    for s in range(1, smax + 1):
        t = s + 1 + v3(u)
        out.append((">=" if r == t else "=") + str(1 + min(r, t)))
    return out


def digits_low(x, n):
    return [(x // 3 ** i) % 3 for i in range(n)]


def first2(K, cap):
    """least p < cap with d_p(4^K) = 2, else None (exact oracle)."""
    x = pow(4, K, 3 ** (cap + 1))
    for p, d in enumerate(digits_low(x, cap)):
        if d == 2:
            return p
    return None


def three_free(K):
    """(sigma, u) with K = 3^sigma u, 3 !| u.  K = 0 -> (0, 0)."""
    if K == 0:
        return 0, 0
    s = 0
    while K % 3 == 0:
        K //= 3
        s += 1
    return s, K


def chart(K):
    """largest ADMISSIBLE scale (brief): K = a + 3^s j, a = K mod 3^s, j >= 1, 4^a < 3^(s+1); s maximal."""
    best = (K % 3, 0, K)
    s = 0
    while 3 ** (s + 1) <= K:
        s += 1
        a = K % 3 ** s
        if 4 ** a < 3 ** (s + 1):
            best = (a, s, K // 3 ** s)
    return best
