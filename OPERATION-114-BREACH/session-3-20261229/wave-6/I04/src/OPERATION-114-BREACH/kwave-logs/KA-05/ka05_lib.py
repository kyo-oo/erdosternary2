# ka05_lib.py — KA-05 (K-WAVE, OPERATION 114): shift-product algebra utilities.
# Conventions: ternary digits LITTLE-ENDIAN. span(X) = #trits of X (span(0)=0).
# quiet(X): all trits in {0,1}. first2(X): position of first trit 2 (-1 if none).

def tri(X):
    """Little-endian ternary digit list of X >= 0."""
    d = []
    if X == 0:
        return [0]
    while X:
        d.append(X % 3)
        X //= 3
    return d

def from_tri(ds):
    v = 0
    for t in reversed(ds):
        v = 3 * v + t
    return v

def quiet(X):
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

def quiet_digits(ds):
    return all(t <= 1 for t in ds)

def span(X):
    n = 0
    while X:
        n += 1
        X //= 3
    return n

def first2(X):
    p = 0
    while X:
        if X % 3 == 2:
            return p
        X //= 3
        p += 1
    return -1

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v

def offsets4(j):
    """The four block offsets of (3^j+1)^3: 0, j+1, 2j+1, 3j."""
    return (0, j + 1, 2 * j + 1, 3 * j)

def carry_sim(X, offs):
    """Full carry recurrence for Y = X * sum_o 3^o.

    Pre-carry digits:  d_t = sum_o a_{t-o}   (a = trits of X; out of [0,M) => 0)
    Carry:             e_t = d_t + k_t ;  y_t = e_t mod 3 ;  k_{t+1} = e_t // 3
    Returns (ys, is_quiet). Caller must assert from_tri(ys) == Y (exact reconstruction,
    the second, digit-level method against direct big-int arithmetic).
    """
    a = tri(X)
    M = len(a)
    hi = max(offs) + M + 2
    k = 0
    ys = []
    for t in range(hi):
        d = 0
        for o in offs:
            i = t - o
            if 0 <= i < M:
                d += a[i]
        e = d + k
        ys.append(e % 3)
        k = e // 3
    while k:
        ys.append(k % 3)
        k //= 3
    while ys and ys[-1] == 0:
        ys.pop()
    return ys, quiet_digits(ys)

def carry_trace(X, offs, only_interesting=True):
    """Detailed (t, d_t, k_in, y_t, k_out) rows; keep rows with d_t>=2 or carries
    when only_interesting (for the overlap-regime receipts)."""
    a = tri(X)
    M = len(a)
    hi = max(offs) + M + 2
    k = 0
    rows = []
    for t in range(hi):
        d = 0
        for o in offs:
            i = t - o
            if 0 <= i < M:
                d += a[i]
        e = d + k
        y = e % 3
        rows.append((t, d, k, y, e // 3))
        k = e // 3
    if only_interesting:
        rows = [r for r in rows if r[1] >= 2 or r[2] or r[4]]
    return rows

def superpose(X, offs):
    """OR-superposition of copies of trits(X) at the given offsets.
    REQUIRES pairwise disjoint block supports; asserts that."""
    a = tri(X)
    ds = {}
    for o in offs:
        for i, t in enumerate(a):
            if t:
                p = o + i
                assert ds.get(p, 0) == 0, "block support collision in superpose()"
                ds[p] = t
    if not ds:
        return []
    return [ds.get(i, 0) for i in range(max(ds) + 1)]

def core_info(c, fam):
    """fam='F0': defining quiet cube X = c^3.  fam='F1': X = 4*c^3.
    Returns:
      X   : the defining cube (caller asserts quiet(X), i.e. c is an F-member)
      M   : span(X)
      s   : v3(c), c0 = stripped core, X0 = defining cube of c0, M0 = span(X0)
      J   : M0 + 1            (CRITICAL SHIFT: all j >= J give membership,
                               j = J-1 always fails for member cores)
      bcol: 3*(M0+s)          (exact column of the trit 2 in X*(3^{J-1}+1)^3)
      a0  : trit 0 of X0      (equals 1 for every member core: c0 === 1 mod 3)
    """
    assert fam in ("F0", "F1")
    s = v3(c)
    c0 = c // 3**s
    if fam == "F0":
        X = c**3
        X0 = c0**3
    else:
        X = 4 * c**3
        X0 = 4 * c0**3
    M = span(X)
    M0 = span(X0)
    return dict(c=c, fam=fam, s=s, c0=c0, X=X, M=M, X0=X0, M0=M0,
                J=M0 + 1, bcol=3 * (M0 + s), a0=tri(X0)[0])
