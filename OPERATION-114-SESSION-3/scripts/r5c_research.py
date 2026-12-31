#!/usr/bin/env python3
"""r5c_research.py -- exact research for seat r5c: small integers deep in the quiet tree.

Run with `python3 -I r5c_research.py [NMAX]` (default NMAX = 18).  Exact integers only.

Objects.  d p x = x / 3^p % 3;  c(K) = least column p with d p (4^K) = 2 (None if 4^K is quiet);
D(K) = number of ternary digits of K;  level n of the quiet tree = { r < 3^n : no digit 2 in the
columns 0..n of 4^r } (2^n classes, built by the odometer law).
A "small deep integer" at digit count D is a node K < 3^D (a class of level D) with a large kill
column; the report uses the thresholds c(K) >= 2.5 D and c(K) >= 3 D.
"""
import sys
from math import log

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
FULL = min(NMAX, 13)          # digit counts checked by brute force over ALL K < 3^D


def ternary(K):
    """Ternary digits of K, least significant first."""
    out = []
    while K:
        out.append(K % 3)
        K //= 3
    return out


def tstr(K):
    """Ternary numeral of K, most significant first (0 for K = 0)."""
    s = ternary(K)
    return ''.join(str(a) for a in reversed(s)) if s else '0'


def D(K):
    return len(ternary(K))


def kill_column(K):
    """Least column with digit 2 in 4^K, None when 4^K is quiet (exact)."""
    m = 64
    while True:
        x = pow(4, K, 3 ** m)
        for p in range(m):
            if x % 3 == 2:
                return p
            x //= 3
        # no digit 2 below column m: quiet exactly when 4^K < 3^m (exact comparison)
        if 3 ** m > 4 ** K:
            return None
        m *= 2


def build_levels(N):
    """levels[n] = the classes of level n (r < 3^n, 4^r quiet below column n + 1)."""
    levels = [[0]]
    for n in range(N):
        p3n, p3n1, p3n2 = 3 ** n, 3 ** (n + 1), 3 ** (n + 2)
        nxt = []
        for r in levels[-1]:
            c = (pow(4, r, p3n2) // p3n1) % 3     # odometer law: the lift t dies iff (c + t) % 3 = 2
            for t in range(3):
                if (c + t) % 3 != 2:
                    nxt.append(r + t * p3n)
        levels.append(nxt)
    return levels


print(f"building the quiet tree to depth {NMAX}")
levels = build_levels(NMAX)
for n in range(NMAX + 1):
    assert len(levels[n]) == 2 ** n, (n, len(levels[n]))
print("levels 0..%d built; every level has 2^n classes" % NMAX)

# kill column of every class of every level (classes of level D are the K < 3^D with c(K) > D
# or quiet; every other K < 3^D has c(K) <= D)
ck = {}
for n in range(1, NMAX + 1):
    for r in levels[n]:
        ck[r] = kill_column(r)
quiet = [K for n in range(1, NMAX + 1) for K in levels[n] if ck[K] is None]
print("quiet exponents among the classes:", sorted(set(quiet)))

# ---------------------------------------------------------------- 1. the table
print()
print("1. Maximum kill column among the classes K < 3^D (node = class of level D)")
print("   D  #nodes   M(D)  argmax K   ternary        c>=2.5D  c>=3D  3D+3  2.71D  null  max(c-3D)  max(c/D)")
rows = []
for d in range(1, NMAX + 1):
    nodes = [K for K in levels[d] if ck[K] is not None]
    if nodes:
        m = max(ck[K] for K in nodes)
        arg = [K for K in nodes if ck[K] == m]
    else:                      # D = 1: the classes 0 and 1 are quiet; the largest kill column
        m, arg = d, []         # below 3^D is D (the exponent 2, killed in column 1)
    n25 = sum(1 for K in nodes if ck[K] >= 2.5 * d)
    n30 = sum(1 for K in nodes if ck[K] >= 3 * d)
    null = 1 + log(2 * 3 ** (d - 1), 1.5) if d >= 2 else 1.0
    gap = max([ck[K] - 3 * d for K in nodes] + [0])
    ratio = max([ck[K] / d for K in nodes] + [0])
    rows.append((d, len(nodes), m, arg[0] if arg else d, n25, n30, gap))
    print(f"  {d:2d} {len(nodes):7d}  {m:4d}  {(arg[0] if arg else d):9d}  {tstr(arg[0] if arg else d):13s}  {n25:7d}  {n30:5d}  "
          f"{3 * d + 3:4d}  {2.71 * d:5.2f}  {null:4.1f}  {gap:9d}  {ratio:8.3f}")
print("   bound c <= 3D + 3 over all classes of all levels: ",
      all(ck[K] <= 3 * d + 3 for d in range(1, NMAX + 1) for K in levels[d] if ck[K] is not None),
      "(max of c - 3D =", max(r[6] for r in rows), ")")

# brute force over ALL K < 3^D for the small digit counts (cross-check of the node reduction)
print()
print("2. Brute force over all K < 3^D (D <= %d): max c, number of quiet K, count c >= 2.5D" % FULL)
for d in range(1, FULL + 1):
    N = 3 ** d
    cs = [kill_column(K) for K in range(N)]
    mx = max(v for v in cs if v is not None)
    q = [K for K in range(N) if cs[K] is None]
    n25 = sum(1 for v in cs if v is not None and v >= 2.5 * d)
    # every K with c(K) >= 2.5D (> D) is a class of level D
    ok = all((K in levels[d]) == (cs[K] is None or cs[K] > d) for K in range(N))
    print(f"  D={d:2d}  max c={mx:3d}  quiet={q}  #c>=2.5D={n25:3d}  node<->c>D: {ok}")

# ---------------------------------------------------------------- 3. the deep classes
print()
print("3. Every class K < 3^D with c(K) >= 2.5 D, D <= 16 (D, K, ternary, c, j = trailing zeros,")
print("   lowest nonzero digit, excess c - (j + 2), digits in {0,1}?, sigma = digits of 4^K in columns")
print("   1..c-1 (least significant first), bval(sigma) mod 9, K mod 9, bval(sigma) mod 3, K mod 3)")
deep_all = []
for d in range(1, min(NMAX, 16) + 1):
    for K in levels[d]:
        c = ck[K]
        if c is not None and c >= 2.5 * d and D(K) == d:
            digs = ternary(K)
            j = next(i for i, a in enumerate(digs) if a != 0)       # trailing zeros
            a = digs[j]
            x = pow(4, K, 3 ** c)
            sigma = [(x // 3 ** q) % 3 for q in range(1, c)]        # digits of columns 1..c-1
            assert all(s in (0, 1) for s in sigma)
            bval = (x - 1) // 3                                      # value of sigma
            deep_all.append((d, K, c, j, a, sigma, bval))
            print(f"  D={d:2d} K={K:9d} {tstr(K):16s} c={c:3d} j={j:2d} a={a} c-(j+2)={c - j - 2:3d} "
                  f"01digits={all(a != 2 for a in digs)!s:5s} sigma={''.join(str(s) for s in sigma):36s} "
                  f"bval%9={bval % 9} K%9={K % 9} bval%3={bval % 3} K%3={K % 3}")
print("   count of deep classes with digits in {0,1}:",
      sum(1 for (d, K, c, j, a, s, b) in deep_all if all(x != 2 for x in ternary(K))),
      "of", len(deep_all))
print("   random-model expectation of the count sum_D 1.5*(8/9)^D over D <= 16:",
      round(sum(1.5 * (8 / 9) ** D for D in range(1, 17)), 3),
      "; observed number of (D,K) with c >= 3D below 3^16:",
      sum(1 for d in range(1, 17) for K in levels[d] if ck[K] is not None and ck[K] >= 3 * d))

# ---------------------------------------------------------------- 4. structure tests
print()
print("4. Structure tests on the deep classes (c >= 2.5D, D <= 16)")
# (i) is a deep class explained by a smaller class (same kill column after a shift 3^L)?
expl = []
for (d, K, c, j, a, s, b) in deep_all:
    for L in range(1, d):
        r = K % (3 ** L)
        if r in ck and ck[r] == c:
            expl.append((K, L, r))
            break
print("   (i) deep classes K with c(K) = c(K mod 3^L) for some 1 <= L < D (cut descent):", len(expl),
      "of", len(deep_all), expl)
print("       every deep class lies in every level below its kill column (levels <= NMAX):",
      all((K % 3 ** L) in levels[L] for (d, K, c, j, a, s, b) in deep_all for L in range(1, min(c, NMAX + 1))))
# (ii) the low-digit law
print("   (ii) lowest nonzero digit of every deep class is 1:",
      all(a == 1 for (d, K, c, j, a, s, b) in deep_all),
      "; excess c - (j + 2) min/max:", min(c - j - 2 for (d, K, c, j, a, s, b) in deep_all),
      max(c - j - 2 for (d, K, c, j, a, s, b) in deep_all))
print("        (the low-digit law only gives c >= j + 2; the depth is not explained by it)")
# (iii) c - 3D
print("   (iii) max of c - 3D over all classes of levels 1..%d:" % NMAX,
      max(ck[K] - 3 * d for d in range(1, NMAX + 1) for K in levels[d] if ck[K] is not None),
      "; max of c - 2.5D:", max(ck[K] - 2.5 * d for d in range(1, NMAX + 1) for K in levels[d] if ck[K] is not None))
# (iv) the ones family
print("   (iv) all-ones exponents ones(D) = (3^D - 1)/2: D, ones(D), c, c - D")
for d in range(1, min(NMAX, 16) + 1):
    K = (3 ** d - 1) // 2
    cK = ck.get(K, kill_column(K))
    print(f"        D={d:2d} ones={K:9d} ternary={tstr(K):16s} c={str(cK):>4s} "
          f"c-D={str(cK - d) if cK is not None else '-':>4s}  digits 0..D of 4^K:",
      [(pow(4, K, 3 ** (d + 2)) // 3 ** i) % 3 for i in range(d + 1)])
# (v) algebraic relation between K and sigma
print("   (v) bval(sigma) = (4^K - 1)/3 mod 3^(c-1) for the classes (c >= 3): bval % 9 == K % 9 ?")
tot = match = 0
for d in range(1, NMAX + 1):
    for K in levels[d]:
        c = ck[K]
        if c is None or c < 3:
            continue
        x = pow(4, K, 3 ** c)
        bval = (x - 1) // 3
        tot += 1
        match += (bval % 9 == K % 9)
print(f"        {match} of {tot}; bval % 3 == K % 3 :",
      sum(1 for d in range(1, NMAX + 1) for K in levels[d] if ck[K] and ((pow(4, K, 3 ** ck[K]) - 1) // 3) % 3 == K % 3),
      "of", tot)
# phi: for a class K of level D with c(K) > D, phi(c-1, sigma) = K (K is its own class up to column c-1)
print("   phi(c(K)-1, sigma(K)) = K for every class with a kill column:",
      all((lambda c: (pow(4, K, 3 ** c) - 1) // 3 == sum(((pow(4, K, 3 ** c) // 3 ** q) % 3) * 3 ** (q - 1)
                                                         for q in range(1, c)))
          (ck[K]) for d in range(1, 6) for K in levels[d] if ck[K]))

# ---------------------------------------------------------------- 5. the two laws of r5c_small.lean
print()
print("5. Laws of the Lean module, checked on all K < 3^13 (exact)")
N = 3 ** 13
# shift law: digits below column L+1 agree, kill column transferred when c <= L
cnt = [0, 0]
for r in range(N):
    c = ck.get(r)
    if c is None:
        c = kill_column(r)
        ck[r] = c
for L in range(0, 13):
    p3L = 3 ** L
    for r in range(p3L):
        cr = ck.get(r, kill_column(r))
        t = 0
        while r + p3L * t < N:
            K = r + p3L * t
            cK = ck.get(K, kill_column(K))
            x = pow(4, K, 3 ** (L + 1)); y = pow(4, r, 3 ** (L + 1))
            if x == y:
                cnt[0] += 1
            else:
                cnt[1] += 1
            ok = (cK == cr) if (cr is not None and cr <= L) else True
            ok = ok and (cK is None or cK > L or cr is None or cr <= L)
            if not ok:
                print("   MISMATCH shift", r, t, L, cr, cK); cnt[1] += 1
            else:
                cnt[0] += 1
            t += 1
print("   shift law (digits below L+1 equal; kill column equal when c(r) <= L; else c' > L):",
      cnt, "MATCH/MISMATCH")

# low-digit law in kill column form
m = [0, 0]
for K in range(N):
    c = ck.get(K, kill_column(K))
    for j in range(0, 13):
        if K % 3 ** (j + 1) == 2 * 3 ** j:
            m[0 if c == j + 1 else 1] += 1
        if K % 3 ** j == 0 and c is not None and c < j:
            m[1] += 1
print("   low-digit law (c = j+1 when K = 2*3^j mod 3^(j+1); c >= j when 3^j | K):", m)

# second low-digit law: K = 3^j + 3^(j+1) b mod 3^(j+2), j >= 1  =>  d (j+2) (4^K) = (b + 2) % 3
m = [0, 0]
for K in range(0, N):
    for j in range(1, 8):
        if K % 3 ** (j + 1) == 3 ** j:
            b = (K // 3 ** (j + 1)) % 3
            dig = (pow(4, K, 3 ** (j + 3)) // 3 ** (j + 2)) % 3
            m[0 if dig == (b + 2) % 3 else 1] += 1
print("   second low-digit law (j >= 1, K = 3^j mod 3^(j+1): digit j+2 = (b+2) mod 3):", m)

# the all-ones law
m = [0, 0]
for D in range(0, 14):
    ones = (3 ** D - 1) // 2
    for t in range(0, (N - ones) // 3 ** D + 1):
        K = ones + 3 ** D * t
        if K >= N:
            break
        x = pow(4, K, 3 ** (D + 2))
        digs = [(x // 3 ** i) % 3 for i in range(D + 1)]
        m[0 if all(a == 1 for a in digs) else 1] += 1
print("   all-ones law (K = ones(D) mod 3^D => digits 0..D of 4^K are 1):", m)
m = [0, 0]
for D in range(0, 13):
    for K in range(N):
        x = pow(4, K, 3 ** (D + 1))
        if x == (3 ** (D + 1) - 1) // 2:
            m[0 if K % 3 ** D == (3 ** D - 1) // 2 else 1] += 1
print("   all-ones law, converse (4^K = ones(D+1) mod 3^(D+1) => K = ones(D) mod 3^D):", m)
