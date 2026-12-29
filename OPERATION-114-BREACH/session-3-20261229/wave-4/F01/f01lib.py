"""F01 engine: exact carry geometry for multiplication by 4^h and for the cube.

Conventions (SEAT-COMMON): d_p(x) = (x // 3**p) % 3 (LSB-indexed). quiet(x): no ternary digit is 2.
Everything is exact Python integer arithmetic.
"""


def digits_low(x, n=None):
    """Ternary digits of x, LSB first. n = number of digits (default: minimal, [] for x = 0)."""
    if n is None:
        out = []
        while x:
            out.append(x % 3)
            x //= 3
        return out
    return [(x // 3 ** p) % 3 for p in range(n)]


def tern(x):
    """MSB-first ternal string."""
    if x == 0:
        return "0"
    ds = digits_low(x)
    return "".join(str(d) for d in reversed(ds))


def is_quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def first2(x):
    """Least p with d_p(x) = 2, or None."""
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3
        p += 1
    return None


def span(x):
    """Number of ternary digits of x (0 for x = 0)."""
    return len(digits_low(x))


# ---------------------------------------------------------------- multiplication by a constant n

def carry_C(n, Y, p):
    """C_p = floor(n * (Y mod 3^p) / 3^p)  -- the carry INTO column p for the product n*Y."""
    return (n * (Y % 3 ** p)) // 3 ** p


def mul_history(n, Y):
    """Full carry history of the product n*Y, processed LSB to MSB.

    Returns list of rows (p, C_p, d_p, e_p, C_{p+1}) for p = 0 .. P where P is the last column
    at which either the input digit or the carry is nonzero; the final carry is 0.
    e_p = d_p(n*Y) is the output digit, C_{p+1} = floor((C_p + n*d_p)/3).
    """
    rows = []
    C = 0
    p = 0
    x = Y
    while x or C:
        d = x % 3
        x //= 3
        t = C + n * d
        e = t % 3
        Cn = t // 3
        rows.append((p, C, d, e, Cn))
        C = Cn
        p += 1
    return rows


def reachable_carries(n, digit_set):
    """Reachable carry set from C_0 = 0 under C -> floor((C + n*d)/3), d in digit_set (BFS, exact)."""
    seen = {0}
    stack = [0]
    while stack:
        C = stack.pop()
        for d in digit_set:
            Cn = (C + n * d) // 3
            if Cn not in seen:
                seen.add(Cn)
                stack.append(Cn)
    return sorted(seen)


def quiet_output_graph(n, digit_set):
    """Subgraph of the carry automaton consisting of transitions whose output digit is in {0,1}.

    Returns (states, edges) where edges is a set of (C, d, e, Cn) and states are the carries
    reachable from 0 through quiet-output transitions only.
    """
    edges = []
    states = {0}
    frontier = [0]
    while frontier:
        C = frontier.pop()
        for d in digit_set:
            t = C + n * d
            e = t % 3
            Cn = t // 3
            if e != 2:
                edges.append((C, d, e, Cn))
                if Cn not in states:
                    states.add(Cn)
                    frontier.append(Cn)
    return sorted(states), edges


def quiet_cycles(n, digit_set):
    """All closed walks (as periodic input words) of minimal period <= 6 that keep the output quiet,
    together with the carry they start from.  Reported as (start_carry, input_word, output_word)."""
    out = []
    for period in range(1, 7):
        for code in range(len(digit_set) ** period):
            w = []
            c = code
            for _ in range(period):
                w.append(digit_set[c % len(digit_set)])
                c //= len(digit_set)
            # minimal period check
            if any(w == w[k:] + w[:k] for k in range(1, period)):
                continue
            # find carries that are periodic points for this word
            # C_{p+1} = floor((C_p + n d_p)/3) is monotone in C; iterate from a large value
            C = n  # fixed-point iteration from above converges to the maximal periodic orbit
            for _ in range(200):
                C0 = C
                for d in w:
                    C = (C + n * d) // 3
                if C == C0:
                    break
            Cstart = C
            C = Cstart
            ok = True
            outs = []
            for d in w:
                t = C + n * d
                if t % 3 == 2:
                    ok = False
                    break
                outs.append(t % 3)
                C = t // 3
            if ok and C == Cstart:
                out.append((Cstart, tuple(w), tuple(outs)))
    return out


# ---------------------------------------------------------------- survivor tree of exponents

def survivor_classes(P):
    """Residue classes K mod 3^(P-1) for which 4^K is quiet below column P (digits 0..P-1).
    Exact: uses the fact that 4^K mod 3^P depends only on K mod 3^(P-1) (ord divides 2*3^(P-1))."""
    M = 3 ** (P - 1)
    mod = 3 ** P
    out = []
    for K in range(M):
        x = pow(4, K, mod)
        if is_quiet(x):
            out.append(K)
    return out


def survivor_classes_fast(P):
    """Same as survivor_classes but by lifting: class a mod 3^(P-2) -> lifts a + t*3^(P-2), t in 0..2."""
    if P == 1:
        return [0]
    prev = survivor_classes_fast(P - 1)
    mod = 3 ** P
    out = []
    for a in prev:
        for t in range(3):
            K = a + t * 3 ** (P - 2)
            if is_quiet(pow(4, K, mod)):
                out.append(K)
    return out


# ---------------------------------------------------------------- cube

def cube_column_sums(yd):
    """c_n = sum over ordered triples (i,j,k), i+j+k = n, of y_i y_j y_k  (exact convolution)."""
    L = len(yd)
    # square first
    s = [0] * (2 * L - 1)
    for i, a in enumerate(yd):
        if a:
            for j, b in enumerate(yd):
                s[i + j] += a * b
    c = [0] * (3 * L - 2)
    for i, a in enumerate(s):
        if a:
            for j, b in enumerate(yd):
                c[i + j] += a * b
    return c


def cube_carry_history(eps, Y):
    """Carry history of Z = 4^eps * Y^3 through the column-sum recurrence:
    z_n = (4^eps c_n + kappa_n) mod 3, kappa_{n+1} = (4^eps c_n + kappa_n - z_n)/3, kappa_0 = 0.
    Returns list of (n, kappa_n, c_n, z_n, kappa_{n+1}) until kappa = 0 past the last c."""
    yd = digits_low(Y)
    c = cube_column_sums(yd)
    f = 4 ** eps
    rows = []
    k = 0
    n = 0
    while n < len(c) or k:
        cn = c[n] if n < len(c) else 0
        t = f * cn + k
        z = t % 3
        kn = (t - z) // 3
        rows.append((n, k, cn, z, kn))
        k = kn
        n += 1
    return rows


def cube_window_state(eps, Y, p):
    """Window state at step p for the cube: (C_p mod 3^(w+1), Y_p mod 3^w) is what the window
    automaton tracks; here we return the exact full pair (Y_p, C_p) with
    Y_p = Y mod 3^p and C_p = floor(4^eps * Y_p^3 / 3^p)."""
    Yp = Y % 3 ** p
    Cp = (4 ** eps * Yp ** 3) // 3 ** p
    return Yp, Cp
