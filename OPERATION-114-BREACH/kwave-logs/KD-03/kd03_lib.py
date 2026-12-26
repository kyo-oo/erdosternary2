# KD-03 shared library: Bridge A / chart machinery
# Exact big-int python, no floats. /home/z/.venv/bin/python3

def v3(x):
    if x == 0:
        return 10**9
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

def dg(x, p):          # p-th ternary digit, little-endian, p=0 units
    return (x // 3**p) % 3

def digits3(x):        # little-endian list
    t = []
    if x == 0: return [0]
    while x:
        t.append(x % 3); x //= 3
    return t

def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

def first2(x):
    p = 0
    while x:
        if x % 3 == 2: return p
        x //= 3; p += 1
    return None

def ustar(N):
    """u* = log(4)/3 = sum_{k>=1} (-1)^(k+1) 3^(k-1-v3(k)) inv(k/3^v3(k))  mod 3^N"""
    M = 3**N
    s = 0
    k = 1
    while True:
        v = v3(k); kk = k // 3**v
        e = k - 1 - v
        if e >= N:
            break
        term = pow(3, e, M) * pow(kk, -1, M) % M
        s = (s + term) % M if (k % 2 == 1) else (s - term) % M
        k += 1
    return s % M

def exp3(x, N):
    """3-adic exp of x (v3(x)>=1) mod 3^N."""
    M = 3**N
    vx = v3(x)
    assert vx >= 1, "exp3 needs v3(x)>=1"
    xu = x // 3**vx
    s = 1 % M
    num = 1 % M     # xu^k
    ukfac = 1 % M   # unit part of k!
    vkfac = 0       # v3(k!)
    for k in range(1, 5 * N + 2):
        vv = v3(k); uk = k // 3**vv
        vkfac += vv
        ukfac = ukfac * uk % M
        num = num * xu % M
        e = k * vx - vkfac
        if e < 0:
            continue          # cannot happen for vx>=1 beyond transient? keep safe
        if e >= N:
            # terms beyond may still re-enter? e is eventually increasing; stop when
            # minimal future e >= N:  e_k >= k*vx - (k-1)/2  (v3(k!)<= (k-1)/2)
            if k * vx - (k - 1) // 2 >= N:
                break
            continue
        t = pow(3, e, M) * num % M * pow(ukfac, -1, M) % M
        s = (s + t) % M
    return s % M

def chart_legal(m, s):
    """canonical chart of m at scale s: a = m mod 3^s, j = (m-a)/3^s.
    legal iff s>=1, 3∤j, 4^a < 3^(s+1). Returns (a, j) or None."""
    if s < 1:
        return None
    a = m % 3**s
    j = (m - a) // 3**s
    if j % 3 == 0:
        return None
    if 4**a >= 3**(s + 1):
        return None
    return (a, j)

def charts(m, smax=None):
    if smax is None:
        smax = m.bit_length()  # > log3(m) always
    out = []
    for s in range(1, smax + 1):
        c = chart_legal(m, s)
        if c:
            out.append((c[0], s, c[1]))
    return out

def Q(s, j):
    """Navigation quotient Q_s(j) = (4^(3^s j) - 1)/3^(s+1), integer by LTE."""
    return (4**(3**s * j) - 1) // 3**(s + 1)

def Ehat(Wunit, wv, N):
    """E_hat series: sum_{k>=0} W^k/(k+1)! mod 3^N, where W = 3^wv * Wunit (Wunit a unit).
    term_k = 3^(k*wv - v3((k+1)!)) * Wunit^k * inv(unit((k+1)!))."""
    M = 3**N
    s = 0 % M
    num = 1 % M            # Wunit^k
    ukfac = 1 % M          # unit part of (k+1)!
    vkfac = 0              # v3((k+1)!)
    for k in range(0, 5 * N + 2):
        if k >= 1:
            n_ = k + 1
            vv = v3(n_); un = n_ // 3**vv
            vkfac += vv
            ukfac = ukfac * un % M
            num = num * Wunit % M
        e = k * wv - vkfac
        if e < 0:
            continue
        if e >= N:
            if k * wv - (k + 1) // 2 >= N:   # v3((k+1)!) <= k/2
                break
            continue
        t = pow(3, e, M) * num % M * pow(ukfac, -1, M) % M
        s = (s + t) % M
    return s % M

def N_window(K, t):
    """A08 window object: N_t = floor(4^K / 3^(t+1))  (rows t+1.. of 4^K = digits of N_t)."""
    return 4**K // 3**(t + 1)

def H_mod(K, t, u, prec):
    """linear window model H_t = h_t + 4^{a_t} j_t u*  mod 3^prec.
    a_t = K mod 3^t, j_t = floor(K/3^t), h_t = floor(4^{a_t}/3^(t+1)) mod 3^prec."""
    a = K % 3**t
    j = K // 3**t
    h = (4**a // 3**(t + 1)) % 3**prec
    return (h + pow(4, a, 3**prec) * j % 3**prec * u) % 3**prec
