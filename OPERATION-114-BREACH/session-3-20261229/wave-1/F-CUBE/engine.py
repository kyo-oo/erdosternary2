"""F-CUBE engine: exact ternary utilities and the cube carry recurrence."""
M3 = 3


def digits(x):
    """LSB-indexed ternary digits of x >= 0 (list of ints in {0,1,2})."""
    if x < 0:
        raise ValueError("x must be >= 0")
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def from_digits(ds):
    x = 0
    for d in reversed(ds):
        x = 3 * x + d
    return x


def quiet(x):
    """True iff every ternary digit of x is in {0,1}."""
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def first2(x):
    """Least p with d_p(x) = 2; None if x is quiet."""
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3
        p += 1
    return None


def supp2(x):
    """Set of positions p with d_p(x) = 2."""
    out = set()
    p = 0
    while x:
        if x % 3 == 2:
            out.add(p)
        x //= 3
        p += 1
    return out


def cube_coefficients(y):
    """c_n = sum over ordered triples (i,j,k), i+j+k=n, of y_i y_j y_k, for Y = sum y_i 3^i."""
    y = digits(y)
    L = len(y)
    c = [0] * (3 * L - 2)
    for i in range(L):
        if y[i] == 0:
            continue
        for j in range(L):
            if y[j] == 0:
                continue
            yij = y[i] * y[j]
            for k in range(L):
                c[i + j + k] += yij * y[k]
    return c


def carry_recurrence(y, eps):
    """Given Y = y (int) and eps in {0,1,2}, compute
    Z = 4^eps * Y^3 via  z_n + 3*kappa_{n+1} = 4^eps * c_n + kappa_n, kappa_0 = 0.
    Returns (c list, z digit list, kappa list)."""
    mult = 4 ** eps
    c = cube_coefficients(y)
    z = []
    kap = [0]
    for n in range(len(c)):
        t = mult * c[n] + kap[n]
        z.append(t % 3)
        kap.append(t // 3)
    while kap[-1] > 0:
        t = kap[-1]
        z.append(t % 3)
        kap.append(t // 3)
    while z and z[-1] == 0:
        z.pop()
    return c, z, kap


def sigma(x):
    """Ternary digit sum."""
    s = 0
    while x:
        s += x % 3
        x //= 3
    return s
