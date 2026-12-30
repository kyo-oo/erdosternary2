# Operation 114, seat PE (Division E — Worldtrace witness law): exact-integer verification.
# python3 -I verify_pe.py  (exact integers only; repository definitions restated).
def v3(n):
    n = abs(n)
    assert n != 0
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v

def c(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)

def head(u):
    return (c(1) * u) % 9

def W(u, s):
    # GSTWorldtraceMahler.worldtraceWitness
    return 2 * u * (4 ** (3 ** s) - 1) - (6 * head(u) - 27) * 3 ** s

def d(x, p):
    return (x // 3 ** p) % 3

def dpow(K, p):  # fast oracle
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3

# ---------- Law B: W_s(u) = 3^(s+3) (2 floor(u c(s)/9) + 1) for s >= 1 ----------
cnt = 0
for s in range(1, 7):
    for u in range(0, 300):
        assert W(u, s) == 3 ** (s + 3) * (2 * (u * c(s) // 9) + 1), (u, s)
        cnt += 1
print("Law B (witness = automatic 3^(s+3) times row factor), cases:", cnt, flush=True)

# ---------- Law A: automatic floor; sharpness ----------
cnt = 0
for s in range(1, 7):
    for u in range(0, 300):
        assert W(u, s) % 3 ** (s + 3) == 0
        cnt += 1
print("Law A (3^(s+3) | W_s(u)), cases:", cnt, flush=True)
# sharp: u = 2, s >= 2 gives v3 = s+3 exactly; u=2, s=1 is the tie (s+4)
print("v3(W_s(2)) - (s+3) for s=1..6:", [v3(W(2, s)) - (s + 3) for s in range(1, 7)], flush=True)
# s = 0 floor is s+2
print(flush=True) if False else print("v3(W_0(u)) - 2 for u=1..40 min/max:", min(v3(W(u, 0)) - 2 for u in range(1, 41)),
      max(v3(W(u, 0)) - 2 for u in range(1, 41)))

# ---------- Law C: new precision <-> run of ones from row 2 ----------
cnt = 0
for x in range(0, 20000):
    rho = v3(2 * (x // 9) + 1)
    run = 0
    while d(x, 2 + run) == 1:
        run += 1
    assert rho == run, (x, rho, run)
    cnt += 1
print("Law C (v3(2 floor(x/9)+1) = run of ones from row 2), cases:", cnt, flush=True)

# ---------- Law D: prefaced tower read (generalised pair read) ----------
# digit_{s+1+k}(4^(T + 3^s u)) = digit_k(4^T u c(s)) for k <= s, 4^T < 3^(s+1)
cnt = 0
for s in range(1, 8):
    lim = 3 ** (s + 1)
    T = 0
    while 4 ** T < lim:
        for u in range(0, 60):
            K = T + 3 ** s * u
            X = 4 ** T * u * c(s)
            for k in range(0, s + 1):
                assert dpow(K, s + 1 + k) == d(X, k), (T, u, s, k)
                cnt += 1
        T += 1
print("Law D (prefaced tower read, k <= s), cases:", cnt, flush=True)
# the window closes at k = s+1 (quadratic term enters at row 2s+2)
s = 3; T = 1; u = 5; K = T + 3 ** s * u
X = 4 ** T * u * c(s)
print("row 2s+2 of 4^K vs digit s+1 of X (window edge):", dpow(K, 2 * s + 2), d(X, s + 1), flush=True)

# ---------- Law E: quietness tie ----------
# K = u 3^s, quiet up to row 2s+1  <=>  digits 0..s of u c(s) in {0,1};
# then new precision rho = first n with row s+3+n != 1 (within window), exactly.
cnt = 0; rho0 = 0; examples = []
for s in range(2, 7):
    for u in range(1, 200):
        if u % 3 == 0:
            continue
        K = u * 3 ** s
        quiet = all(dpow(K, r) != 2 for r in range(0, 2 * s + 2))
        x = u * c(s)
        xq = all(d(x, k) in (0, 1) for k in range(0, s + 1))
        assert quiet == xq, (u, s)
        cnt += 1
        if quiet:
            rho = v3(2 * (x // 9) + 1)
            run = 0
            while run <= s - 1 and dpow(K, s + 3 + run) == 1:
                run += 1
            if run <= s - 1:  # first non-one row inside the window -> exact
                assert rho == run, (u, s, rho, run)
            else:
                assert rho >= s - 1
            assert v3(W(u, s)) == s + 3 + rho
            if rho == 0:
                rho0 += 1
            if len(examples) < 6:
                examples.append((u, s, rho))
print("Law E (quiet window <=> quiet core rows), cases:", cnt, flush=True)
print("  quiet cases with NEW PRECISION ZERO (counterexamples to 'quiet => stronger precision'):", rho0, flush=True)
print("  examples (u, s, rho):", examples, flush=True)

# ---------- Law F: pair-read row s+3 = digit 2 of X; kill zone ----------
cnt = 0
for s in range(2, 7):
    lim = 3 ** (s + 1)
    T = 0
    while 4 ** T < lim:
        for u in range(1, 60):
            K = T + 3 ** s * u
            X = 4 ** T * u * c(s)
            kill = (4 ** T * u * 16) % 27 >= 18
            assert (dpow(K, s + 3) == 2) == kill, (T, u, s)
            v = 4 ** T * u
            # precision of the witness W_s(v) beyond the automatic part
            rho = v3(2 * (v * c(s) // 9) + 1)
            assert (rho >= 1) == (dpow(K, s + 3) == 1)
            if dpow(K, s + 3) != 1:
                assert rho == 0
            cnt += 1
        T += 1
print("Law F (kill zone <-> row s+3 = 2; rho>=1 <-> row s+3 = 1), cases:", cnt, flush=True)

# ---------- Law G: two different witness rows (s+3 and s+4) both two ----------
cnt = 0; found = 0
for s in range(3, 6):
    lim = 3 ** (s + 1)
    T = 0
    while 4 ** T < lim:
        for u in range(1, 200):
            K = T + 3 ** s * u
            X = 4 ** T * u * c(s)
            if X % 81 >= 72:
                assert dpow(K, s + 3) == 2 and dpow(K, s + 4) == 2
                found += 1
            cnt += 1
        T += 1
print("Law G (X mod 81 in [72,81) => rows s+3 and s+4 both 2), cases:", cnt, "double witnesses:", found, flush=True)

# ---------- Law H: the full witness law (n <= s-1) ----------
cnt = 0
for s in range(2, 7):
    lim = 3 ** (s + 1)
    T = 0
    while 4 ** T < lim:
        for u in range(1, 40):
            K = T + 3 ** s * u
            v = 4 ** T * u
            for n in range(0, s):
                lhs = (W(v, s) % 3 ** (s + 3 + n) == 0)
                rhs = all(dpow(K, r) == 1 for r in range(s + 3, s + 3 + n))
                assert lhs == rhs, (T, u, s, n, lhs, rhs)
                cnt += 1
        T += 1
print("Law H (3^(s+3+n) | W_s(4^T u) <=> rows s+3..s+n+2 of 4^K all read 1, n <= s-1), cases:", cnt, flush=True)

# ---------- explicit counterexamples: quiet window, new precision zero ----------
def quiet_depth(K, cap=60):
    r = 0
    while r < cap and dpow(K, r) != 2:
        r += 1
    return r
for (u, s) in [(7, 2), (22, 2), (34, 2), (7, 3), (22, 3), (7, 4), (22, 5), (16, 2), (4, 2), (1, 3), (4, 3)]:
    K = u * 3 ** s
    print("  u=%d s=%d K=%d quiet rows 0..%d, v3(W_s(u)) = %d, new precision beyond 3^(s+3) = %d"
          % (u, s, K, quiet_depth(K) - 1, v3(W(u, s)), v3(W(u, s)) - (s + 3)), flush=True)
# count quiet-window cores with rho = 0 among all s in 2..6, u < 200 three-free
tot = 0; z = 0
for s in range(2, 7):
    for u in range(1, 200):
        if u % 3 == 0:
            continue
        K = u * 3 ** s
        if all(dpow(K, r) != 2 for r in range(0, 2 * s + 2)):
            tot += 1
            if v3(W(u, s)) == s + 3:
                z += 1
print("  quiet-window cores:", tot, "of which new precision exactly 0:", z, flush=True)
# the deep-quiet exponents K = 1, 4 are sheet zero (s = 0): the row law needs s >= 1; their witnesses:
for u in (1, 4):
    print("  u=%d: v3(W_s(u)) - s for s = 0..6:" % u, [v3(W(u, s)) - s for s in range(0, 7)], flush=True)

# ---------- Law I: mod-81 double witness and the dust unlimited window ----------
def H(m): return (64 ** m - 1) // 63
cnt = 0; found = 0
for s in range(3, 6):
    lim = 3 ** (s + 1); T = 0
    while 4 ** T < lim:
        for u in range(1, 120):
            K = T + 3 ** s * u
            if (4 ** T * u * 16) % 81 >= 72:
                assert dpow(K, s + 3) == 2 and dpow(K, s + 4) == 2, (T, u, s)
                found += 1
            cnt += 1
        T += 1
print("Law I ((4^T u 16) % 81 >= 72 => rows s+3 and s+4 both 2), cases:", cnt, "double witnesses:", found, flush=True)
cnt = 0
for m in range(1, 200):
    K = 1 + 3 * m; v = 4 * H(m)
    for n in range(0, 6):
        lhs = (W(v, 1) % 3 ** (4 + n) == 0); rhs = all(dpow(K, r) == 1 for r in range(4, 4 + n))
        assert lhs == rhs, (m, n)
        cnt += 1
print("Law J (dust: 3^(4+n) | W_1(4 H(m)) <=> rows 4..3+n of 4^(1+3m) read 1), cases:", cnt, flush=True)
# exact precision under quietness: the dichotomy at row s+3 over the quiet-window cores
cnt = 0; one = 0; zero = 0
for s in range(2, 7):
    lim = 3 ** (s + 1); T = 0
    while 4 ** T < lim:
        for u in range(1, 40):
            K = T + 3 ** s * u; v = 4 ** T * u
            if dpow(K, s + 3) != 2:
                rho = v3(W(v, s)) - (s + 3)
                if dpow(K, s + 3) == 1:
                    assert rho >= 1; one += 1
                else:
                    assert dpow(K, s + 3) == 0 and rho == 0; zero += 1
                cnt += 1
        T += 1
print("Law K (dichotomy: quiet row s+3 reads 1 => new precision >= 1; reads 0 => exactly 0), cases:", cnt,
      "ones:", one, "zeros:", zero, flush=True)
