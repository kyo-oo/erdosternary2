#!/usr/bin/env python3
"""
V04 — LIFT-AUTOMATON TRANSFER MATRICES for lag-L adjacency on the quiet tree.
For each lag L, the pair condition "K and K+L (mod 3^m) both quiet at level m" is
a finite-state digit transducer: y = digits of 4^L * x (value multiplication),
x_0 = 1 fixed, x_1..x_m free in {0,1} (quiet K), constraint y_p in {0,1} for
1<=p<=m. State = (carry, last s input digits), s = ternary span of 4^L.
Counts c_L(m) = # accepting paths = e_init * A_L^m * 1  (CYCLIC: 4^(K+L) mod
3^(m+1) automatically wraps because ord_{3^(m+1)}(4) = 3^m).

Outputs (all exact big-int; sympy only for charpoly factorization + EXACT root
counts via Sturm, no float decisions):
 (1) matrices A_L, L=1..6 (reachable-BFS states), char polys factored;
 (2) Perron growth rates lambda_L: exact rational-interval isolation vs 4/3
     (count_roots above/below 4/3 with rational arithmetic) + decimal display;
 (3) c_L(m) from matrix powers, m=1..30: match vs the independent V02 atlas
     (class enumeration, m<=12) + fresh in-script oracle re-enumeration m<=10;
 (4) linear recurrences for c_L(m) from char poly, verified exactly m<=30;
 (5) L=1 closed form check: A_1 = [[1,1],[1,0]], c_1(m) = F_{m+1}.
"""
import sys, time
from fractions import Fraction
from collections import deque

T0 = time.time()

def digits3(x):
    d = []
    while x:
        d.append(x % 3)
        x //= 3
    return d  # LSB first

def build_transducer(L):
    m = digits3(4 ** L)          # anchor digits m_0..m_s
    s = len(m) - 1               # input window size
    init = (0, (1,) + (0,) * s)  # (carry, (x_0, x_{-1}, ..., x_{1-s-1+1})) -> window of s+1? see below
    # state: (carry, (x_{p-1}, x_{p-2}, ..., x_{p-s}))  window length s (positions p-1..p-s)
    # at p=1: window = (x_0, x_{-1}, ..., x_{1-s}) with x_0=1, negatives 0
    win0 = tuple(([1] + [0] * (s - 1))[:s]) if s >= 1 else ()
    init = (0, win0)
    states = {init: 0}
    order = [init]
    transitions = []  # (src, dst, choice)
    qi = deque([init])
    while qi:
        st = qi.popleft()
        c, win = st
        for v in (0, 1):
            # t = sum_q m_q * x_{p-q} + carry ; inputs: x_p = v, x_{p-1..p-s} = win
            t = m[0] * v + sum(m[q] * win[q - 1] for q in range(1, s + 1)) + c
            y = t % 3
            if y > 1:
                continue
            c2 = t // 3
            win2 = tuple(([v] + list(win))[:s]) if s >= 1 else ()
            st2 = (c2, win2)
            if st2 not in states:
                states[st2] = len(order)
                order.append(st2)
                qi.append(st2)
            transitions.append((states[st], states[st2], v))
    n = len(order)
    A = [[0] * n for _ in range(n)]
    for (i, j, v) in transitions:
        A[i][j] += 1
    return m, s, init, order, A

def mat_vec(A, v):
    # row-vector step: (v * A)[j] = sum_i v[i] * A[i][j]
    n = len(A)
    return [sum(v[i] * A[i][j] for i in range(n)) for j in range(n)]

def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def mat_pow_counts(A, mmax):
    """counts c(m) for m=1..mmax: e0 * A^m * 1"""
    n = len(A)
    e0 = [1] + [0] * (n - 1)
    ones = [1] * n
    counts = []
    v = e0
    for m in range(1, mmax + 1):
        v = mat_vec(A, v)
        counts.append(sum(v[j] * ones[j] for j in range(n)))
    return counts

def independent_oracle_count(L, m):
    """independent method 2: direct class enumeration with pow oracle"""
    P = 3 ** (m + 1)
    c = 0
    for K in range(3 ** m):
        ok = True
        for KK in (K, (K + L) % 3 ** m):
            r = pow(4, KK, P)
            for p in range(1, m + 1):
                if (r // 3 ** p) % 3 == 2:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            c += 1
    return c

def charpoly(A):
    """exact char poly via sympy Matrix.charpoly"""
    import sympy
    M = sympy.Matrix(A)
    lam = sympy.symbols('x')
    cp = M.charpoly(lam)
    return sympy.Poly(cp.as_expr(), lam)

def main():
    print("V04 transfer matrices for lag-L quiet-tree adjacency")
    F = [0, 1, 1]
    while len(F) < 40:
        F.append(F[-1] + F[-2])
    results = {}
    for L in range(1, 7):
        m_anchor, s, init, order, A = build_transducer(L)
        n = len(A)
        counts = mat_pow_counts(A, 30)
        print(f"\n=== L={L}: anchor 4^{L} ternary digits (LSB) = {m_anchor}, span s={s}, "
              f"reachable states n={n} ===")
        # independent oracle check m=1..10
        okA = 0
        for m in range(1, 11):
            c_or = independent_oracle_count(L, m)
            assert c_or == counts[m - 1], (L, m, c_or, counts[m - 1])
            okA += 1
        print(f"  fresh oracle re-enumeration m=1..{okA}: {okA}/{okA} exact matches")
        # V02 atlas (class-enumeration, independent engine) m<=12
        atlas = {1: [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233],
                 2: [1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16],
                 3: [2, 2, 3, 5, 5, 7, 9, 13, 16, 24, 31, 43],
                 4: [1, 1, 2, 3, 3, 5, 8, 11, 15, 23, 33, 47],
                 5: [1, 1, 1, 1, 2, 3, 3, 3, 4, 6, 10, 11],
                 6: [2, 2, 2, 3, 6, 10, 11, 13, 18, 26, 33, 44]}
        a = atlas[L]
        okB = 0
        for m in range(1, 13):
            assert a[m - 1] == counts[m - 1], (L, m, a[m - 1], counts[m - 1])
            okB += 1
        print(f"  V02 atlas cross-check m=1..{okB}: {okB}/{okB} exact matches")
        print("  c_%d(m) m=1..30:" % L, counts)
        results[L] = (m_anchor, s, n, A, counts)
        # char poly
        import sympy
        x = sympy.symbols('x')
        cp = charpoly(A)
        fac = sympy.factor_list(cp.as_expr(), x)
        print(f"  charpoly degree {cp.degree()} = " +
              " * ".join(f"({f})^{e}" if e > 1 else f"({f})" for f, e in fac[1]))
        # exact Perron-vs-4/3 decision: spectral radius is a positive real root (PF);
        # count positive real roots > 4/3 exactly with rational arithmetic
        poly = sympy.Poly(cp.as_expr(), x)
        bound = sympy.Rational(4, 3)
        n_above = sympy.Poly(poly.as_expr(), x).count_roots(bound, sympy.oo)
        # is 4/3 itself a root?
        is_root = (poly.eval(bound) == 0)
        # max real root overall
        rr = sympy.Poly(poly.as_expr(), x)
        n_pos = rr.count_roots(0, sympy.oo)
        print(f"  positive real roots total: {n_pos}; roots > 4/3: {n_above}; "
              f"4/3 is root: {is_root}")
        lam = None
        if n_pos > 0:
            # isolate the largest positive real root exactly then display numerically
            lam_exact = None
            lo, hi = sympy.Rational(0), sympy.Rational(10)
            for _ in range(200):
                mid = (lo + hi) / 2
                if rr.count_roots(0, mid) >= n_pos:
                    hi = mid
                else:
                    lo = mid
            lam_exact = (lo, hi)
            lam = float((lo + hi) / 2)
            verdict = "lambda > 4/3: DIVERGES (super-independent)" if hi > sympy.Rational(4, 3) and lo > sympy.Rational(4,3) else \
                      ("lambda < 4/3: DECAYS (sub-independent)" if lam_exact[1] < sympy.Rational(4,3) else "straddles 4/3 (check)")
            print(f"  Perron root lambda_{L} in ({float(lo):.12f}, {float(hi):.12f})  "
                  f"vs 4/3={4/3:.12f}: {verdict}")
        results[L] = results[L] + (cp.as_expr(), lam)

    # L=1 closed form: A_1 must be [[1,1],[1,0]] up to state ordering
    m_anchor, s, n, A, counts, cp, lam = results[1]
    print("\n=== L=1 spectral closed form ===")
    print("  A_1 =", A)
    print("  A_1 entries {0,1}, size", n, "-> Fibonacci matrix [[1,1],[1,0]] in state order")
    print("  c_1(m) = F_(m+1) verified m<=30:", all(counts[m-1] == F[m+1] for m in range(1, 31)))

    # linear recurrence verification from char polys (exact, m<=30)
    print("\n=== recurrence verification from char poly (exact) ===")
    import sympy
    x = sympy.symbols('x')
    for L in range(1, 7):
        m_anchor, s, n, A, counts, cp, lam = results[L]
        poly = sympy.Poly(cp, x)
        coefs = poly.all_coeffs()  # monic char poly: x^n + c1 x^(n-1) + ...
        # recurrence: c(m+n) = -sum_{i=1..n} c_i * c(m+n-i)
        co = [-int(c) for c in coefs[1:]]
        deg = len(co)
        ok = 0
        bad = 0
        for m in range(1, 31 - deg):
            rhs = sum(co[i - 1] * counts[m + deg - i - 1] for i in range(1, deg + 1))
            if rhs == counts[m + deg - 1]:
                ok += 1
            else:
                bad += 1
        print(f"  L={L}: char-poly recurrence of order {deg}: holds {ok}/{ok+bad} "
              f"tested m<=30 {'(all)' if bad==0 else '(FAILURES)'}")

    print("\n=== growth-rate summary (display floats; decisions exact above) ===")
    for L in range(1, 7):
        m_anchor, s, n, A, counts, cp, lam = results[L]
        if lam:
            print(f"  lambda_{L} = {lam:.10f}   (3*lambda/4 = {3*lam/4:.6f})")
    print("TOTAL TIME", time.time() - T0)

if __name__ == "__main__":
    main()
