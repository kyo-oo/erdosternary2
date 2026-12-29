"""I-02 independent engine (adversarial review of F-CUBE). Exact integers only."""


def digits(x):
    """Ternary digits, LSB first."""
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def first2(x):
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3
        p += 1
    return None


def span(x):
    return len(digits(x))


def sigma(x):
    return sum(digits(x))


def cube_coeffs(ys):
    """c_n = sum_{i+j+k=n} y_i y_j y_k ; ys LSB-first."""
    L = len(ys)
    c = [0] * (3 * L)
    for i in range(L):
        if ys[i] == 0:
            continue
        for j in range(L):
            if ys[j] == 0:
                continue
            v = ys[i] * ys[j]
            for k in range(L):
                c[i + j + k] += v * ys[k]
    return c


def carry_recurrence(ys, mult):
    """kappa_0 = 0; z_n = (mult*c_n + kappa_n) mod 3 ; kappa_{n+1} = (mult*c_n + kappa_n - z_n)//3.
    Runs until both c_n and kappa_n are zero. Returns (z, kappa) with kappa[0]=0, len(kappa)=len(z)+1."""
    c = cube_coeffs(ys)
    z = []
    kappa = [0]
    n = 0
    while True:
        T = (mult * c[n] if n < len(c) else 0) + kappa[n]
        if T == 0 and n >= len(c):
            break
        zn = T % 3
        z.append(zn)
        kappa.append((T - zn) // 3)
        n += 1
    return z, kappa, c


def inF(n, eps):
    return quiet((4 ** eps) * n ** 3)


def r(t):
    return (3 ** t - 1) // 2
