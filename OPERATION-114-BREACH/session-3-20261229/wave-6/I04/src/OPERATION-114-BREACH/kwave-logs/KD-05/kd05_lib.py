# KD-05 lib: quiet-digit tools, u* (3-adic log(4)/3), Psi, tree DP engine.
# Seat KD-05, Operation 114 / K-WAVE. All big-int exact, no floats.
import numpy as np

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v

def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def first2(x):
    k = 0
    while x:
        d = x % 3
        if d == 2:
            return k
        x //= 3
        k += 1
    return None

def quiet_mod(x, P):
    x %= 3**P
    for _ in range(P):
        if x % 3 == 2:
            return False
        x //= 3
    return True

def digit(x, p):
    return (x // 3**p) % 3

def ternary_str(x):
    if x == 0:
        return "0"
    ds = []
    while x:
        ds.append(str(x % 3))
        x //= 3
    return "".join(reversed(ds))

# ---------------- u* = log_3(4)/3  (two independent methods) ----------------

def log3_unit_plus3(N):
    """log_3(1+3) = sum_{k>=1} (-1)^(k+1) 3^k / k  mod 3^N.
    Terms with v3 = k - v3(k) < N (v3(k) <= log_3 k, so k <= 2N+2 suffices;
    v3(k)-a is NOT monotone, so we skip, never break)."""
    M = 3**N
    S = 0
    for k in range(1, 2 * N + 4):
        a = v3(k)
        e = k - a
        if e >= N:
            continue
        kp = k // 3**a
        term = pow(3, e, M) * pow(kp, -1, M) % M
        if k % 2 == 0:
            term = (-term) % M
        S = (S + term) % M
    return S, 2 * N + 3

def exp3(x, N):
    """exp_3(x) mod 3^N for x with v3(x)>=1 (x given as int)."""
    M = 3**N
    if x == 0:
        return 1 % M
    c = v3(x)
    assert c >= 1
    x0 = x // 3**c
    S = 1 % M
    fact = 1
    for j in range(1, 4 * N + 6):   # v3(j!) <= j/2, so e = c*j - v3(j!) >= j/2; 4N+6 >> 2N
        fact *= j
        a = v3(fact)
        e = c * j - a          # v3 of x^j / j!
        if e >= N:
            continue
        m2 = 3**(N - e)
        t = pow(x0, j, m2) * pow(fact // 3**a, -1, m2) % m2
        S = (S + pow(3, e, M) * t) % M
    return S

def ustar(N):
    """u* mod 3^(N-1) via log series; asserts exp_3(3u*)==4 mod 3^N (second method)."""
    L, kmax = log3_unit_plus3(N)
    assert L % 3 == 0
    u = (L // 3) % 3**(N - 1)
    # second method: exponential re-substitution
    E = exp3(3 * u, N)
    assert E == 4 % 3**N, (E, N)
    return u

# ---------------- Psi(x) = log_3(1+3x)/3, Psi^{-1}(y) = (4^y - 1)/3 ----------

def psi(x, P):
    """Psi(x) = log_3(1+3x)/3 mod 3^P (x any int representative).
    Series: log_3(1+3x) = sum_k (-1)^(k+1) (3x)^k / k, v3(term_k) = k*(1+v3(x)) - v3(k)."""
    N = P + 1
    M = 3**N
    X = 3 * x                      # the argument 1+X of log
    if X == 0:
        return 0
    aX = v3(X)
    S = 0
    for k in range(1, 4 * N + 6):
        a = v3(k)
        e = k * aX - a             # v3 of X^k / k
        if e >= N:
            continue
        kp = k // 3**a
        m2 = 3**(N - e)
        t = pow(X // 3**aX, k, m2) * pow(kp, -1, m2) % m2
        t = t * pow(3, e, M) % M
        if k % 2 == 0:
            t = (-t) % M
        S = (S + t) % M
    assert S % 3 == 0
    return (S // 3) % 3**P

def psi_inv(y, P):
    """Psi^{-1}(y) = (exp_3(3y) - 1)/3 mod 3^P  (NOT (4^y-1)/3: exp_3(3y) != 4^y)."""
    M = 3**(P + 1)
    v = exp3(3 * (y % M), P + 1)
    return ((v - 1) // 3) % 3**P

def Lambda(y, P):
    """Lambda(v) = (4^v - 1)/3 mod 3^P. Note 4^v = exp_3(3 u* v), and
    Lambda = Psi^{-1} o (u* .):  Psi^{-1}(u* v) = (4^v-1)/3."""
    M = 3**(P + 1)
    v = pow(4, y % (3**(P + 1)), M)
    return ((v - 1) // 3) % 3**P

# ---------------- quiet-exponent tree DP engine ----------------

def e_digits_chunk(nodes, P):
    """e_P(vbar) = d_P(4^vbar) for canonical vbar < 3^(P-1); chunked pow loop."""
    M = 3**(P + 1)
    tp = 3**P
    out = np.empty(len(nodes), dtype=np.int8)
    CH = 1 << 20
    n = len(nodes)
    for i in range(0, n, CH):
        chunk = nodes[i:i + CH].tolist()
        vals = [pow(4, v, M) // tp for v in chunk]
        out[i:i + CH] = np.fromiter((v % 3 for v in vals), dtype=np.int8, count=len(vals))
    return out

def lift_step(QP, P, verify_full=False):
    """One DP step: Q_{P+1} from Q_P (canonical reps). Returns (Q_{P+1}, stats).
    Theorem KD-05-A: d_P(4^(vbar + t*3^(P-1))) = (e_P(vbar) + t) mod 3,
    so the dead lift is t* = (2 - e_P) mod 3 and exactly 2 lifts survive."""
    mod_high = 3**(P + 1)
    tp = 3**P
    e = e_digits_chunk(QP, P)
    tstar = (2 - e) % 3
    base = 3**(P - 1)
    kids = []
    for t in range(3):
        sel = np.nonzero(tstar != t)[0]
        kids.append(QP[sel] + t * base)
    ts_hist = {int(t): int((tstar == t).sum()) for t in range(3)}
    e_hist = {int(d): int((e == d).sum()) for d in range(3)}
    # lift distribution: every node has exactly 2 live lifts by Theorem A; verify:
    if verify_full:
        # direct digit check of all 3 lifts for every node (second method)
        CH = 1 << 20
        n = len(QP)
        for i in range(0, n, CH):
            chunk = QP[i:i + CH].tolist()
            ec = e[i:i + CH].tolist()
            for idx, v in enumerate(chunk):
                for t in range(3):
                    d = pow(4, v + t * base, mod_high) // tp % 3
                    assert d == (ec[idx] + t) % 3, (P, v, t, d, ec[idx])
                live = sum(1 for t in range(3) if (ec[idx] + t) % 3 != 2)
                assert live == 2, (P, v, live)
    QP1 = np.concatenate(kids)
    return QP1, {"e": e, "tstar": tstar, "ts_hist": ts_hist, "e_hist": e_hist}

def brute_Q(P):
    """All classes v mod 3^(P-1) with 4^v quiet mod 3^P. Direct enumeration."""
    M = 3**P
    n = 3**(P - 1)
    res = np.empty(n, dtype=np.uint64)
    CH = 1 << 20
    for i in range(0, n, CH):
        hi = min(i + CH, n)
        res[i:hi] = np.fromiter((pow(4, v, M) for v in range(i, hi)),
                                dtype=np.uint64, count=hi - i)
    bad = np.zeros(n, dtype=bool)
    a = res.copy()
    for _ in range(P):
        bad |= (a % 3 == 2)
        a //= 3
    return np.nonzero(~bad)[0].astype(np.int64)

def brute_R(P):
    """m mod 3^(P-2) with 4^(3m+1) quiet mod 3^P (F1 face), direct."""
    M = 3**P
    n = 3**(P - 2)
    res = np.empty(n, dtype=np.uint64)
    CH = 1 << 20
    for i in range(0, n, CH):
        hi = min(i + CH, n)
        res[i:hi] = np.fromiter((pow(4, 3 * m + 1, M) for m in range(i, hi)),
                                dtype=np.uint64, count=hi - i)
    bad = np.zeros(n, dtype=bool)
    a = res.copy()
    for _ in range(P):
        bad |= (a % 3 == 2)
        a //= 3
    return np.nonzero(~bad)[0].astype(np.int64)

def brute_R0(P):
    """m mod 3^(P-2) with 4^(3m) quiet mod 3^P (F0 face), direct."""
    M = 3**P
    n = 3**(P - 2)
    res = np.empty(n, dtype=np.uint64)
    CH = 1 << 20
    for i in range(0, n, CH):
        hi = min(i + CH, n)
        res[i:hi] = np.fromiter((pow(4, 3 * m, M) for m in range(i, hi)),
                                dtype=np.uint64, count=hi - i)
    bad = np.zeros(n, dtype=bool)
    a = res.copy()
    for _ in range(P):
        bad |= (a % 3 == 2)
        a //= 3
    return np.nonzero(~bad)[0].astype(np.int64)

def E_set(t):
    """all {0,1}-digit integers in [0, 3^t) as numpy int64 (|E_t| = 2^t)."""
    E = np.array([0], dtype=np.int64)
    for k in range(t):
        E = np.concatenate([E, E + 3**k])
    return E

def quiet_np(arr, P):
    """vectorized: digits 0..P-1 of arr (uint64 residues) all in {0,1}."""
    bad = np.zeros(len(arr), dtype=bool)
    a = arr.copy()
    for _ in range(P):
        bad |= (a % 3 == 2)
        a //= 3
    return ~bad

def set_intersect(a, b):
    return np.intersect1d(a, b)
