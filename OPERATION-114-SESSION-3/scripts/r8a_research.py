#!/usr/bin/env python3
"""r8a_research.py -- exact-arithmetic research for a 2-adic obstruction (selector round r8a).

Run:  python3 -I r8a_research.py [NMAX]
Everything is exact integer arithmetic (no floating point in the decisions; floats are printed
only for the ratios).

A quiet number is a sum N = sum eps_i 3^i with eps_i in {0, 1}.  A core is a quiet number with
3 |/ N (eps_0 = 1); every quiet number is 3^a times its core, and the factor 3^a changes the digit
count but not the 2-adic valuation.  A shadow is an integer K >= 5 with 4 ^ K = 2 ^ (2 K) quiet.

Tables.
  (1) for n <= NMAX: the maximum of v2 (N) over the quiet cores N < 3 ^ n, the maximisers, and the
      maximum of the ratio v2 (N) / (digit count of the core);
  (2) the same restricted to the quiet multiples of 4, 16, 64;
  (3) the low-bit structure: for m in {2, 4, 6, 8, 10} the number of quiet strings of length n
      whose value is 0 modulo 2 ^ m, against the random rate 2 ^ n / 2 ^ m;
  (4) the linear laws v2 (N) <= a * n' + b for quiet cores with n' digits (the candidate law
      a = 4/3, b = 2 and the sharpest laws the data support);
  (5) the run law: v2 of a quiet number against the valuations of its maximal runs of 1s
      (rho (L) = v2 ((3 ^ L - 1) / 2) = 0 for odd L, 1 + v2 (L) for even L).
"""

import sys

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 22


def v2(n):
    """2-adic valuation (v2 (0) is not used: 0 is never a core)."""
    return (n & -n).bit_length() - 1


def runs_of(mask):
    """Maximal runs of 1s of a digit mask (least significant bit first): list of (start, length)."""
    out = []
    i = 0
    while mask:
        if mask & 1:
            j = i
            while mask & 1:
                mask >>= 1
                j += 1
            out.append((i, j - i))
            i = j
        else:
            mask >>= 1
            i += 1
    return out


def rho(L):
    """v2 of the value (3 ^ L - 1) / 2 of a run of L ones."""
    if L % 2 == 1:
        return 0
    return 1 + v2(L)


def ternary(n):
    if n == 0:
        return "0"
    out = []
    while n:
        out.append(str(n % 3))
        n //= 3
    return "".join(reversed(out))


def quiet_numbers(n):
    """Yield (N, mask) for the 2 ^ n quiet strings of length n (Gray-code walk, O (1) per step)."""
    pow3 = [3 ** i for i in range(n)]
    N = 0
    mask = 0
    yield N, mask
    for k in range(1, 1 << n):
        i = (k & -k).bit_length() - 1
        if (mask >> i) & 1:
            N -= pow3[i]
            mask &= ~(1 << i)
        else:
            N += pow3[i]
            mask |= 1 << i
        yield N, mask


# ----------------------------------------------------------------------------------------------------------------------
# (1), (2), (4), (5): one walk over the quiet strings of length NMAX
# ----------------------------------------------------------------------------------------------------------------------

pow3 = [3 ** i for i in range(NMAX + 1)]

maxv_core = [0] * (NMAX + 1)          # max v2 over cores with n' digits (n' <= NMAX)
argmax_core = [None] * (NMAX + 1)     # the smallest maximiser
nmax_core = [0] * (NMAX + 1)          # how many cores attain it
maxratio = [0.0] * (NMAX + 1)         # max of v2 / n' over cores with n' digits
argmax_ratio = [None] * (NMAX + 1)
maxv_mult = {4: [0] * (NMAX + 1), 16: [0] * (NMAX + 1), 64: [0] * (NMAX + 1)}
argmax_mult = {4: [None] * (NMAX + 1), 16: [None] * (NMAX + 1), 64: [None] * (NMAX + 1)}
count_core = [0] * (NMAX + 1)         # cores with n' digits
count_core_v2ge = [dict() for _ in range(NMAX + 1)]   # cores with n' digits and v2 >= m
worst_slope = {}                      # for a in slopes: max over cores of v2 - a n'
slopes = [(1, 1), (6, 5), (5, 4), (4, 3), (3, 2), (8, 5), (2, 1)]
for (p, q) in slopes:
    worst_slope[(p, q)] = (-10 ** 9, None)
# run law
run_checks = 0
run_lower_fail = 0
run_exact_fail = 0
run_exact_cases = 0
cancel_cases = 0                      # even count >= 2 at the minimum with v2 > minimum
run_check_n = 20                      # run law checked on all quiet numbers with at most this many digits

for N, mask in quiet_numbers(NMAX):
    if N == 0:
        continue
    v = v2(N)
    a = (mask & -mask).bit_length() - 1          # lowest digit (position of the lowest 1)
    h = mask.bit_length() - 1                     # highest digit
    if a == 0:                                    # a core
        np_ = h + 1
        count_core[np_] += 1
        d = count_core_v2ge[np_]
        for m in range(v + 1):
            d[m] = d.get(m, 0) + 1
        if v > maxv_core[np_]:
            maxv_core[np_] = v
            argmax_core[np_] = N
            nmax_core[np_] = 1
        elif v == maxv_core[np_]:
            nmax_core[np_] += 1
        r = v / np_
        if r > maxratio[np_]:
            maxratio[np_] = r
            argmax_ratio[np_] = N
        for q in (4, 16, 64):
            if N % q == 0 and v >= maxv_mult[q][np_]:
                if v > maxv_mult[q][np_]:
                    maxv_mult[q][np_] = v
                    argmax_mult[q][np_] = N
                elif N < argmax_mult[q][np_]:
                    argmax_mult[q][np_] = N
        for (p, qq) in slopes:
            w = v * qq - p * np_
            if w > worst_slope[(p, q if False else qq)][0]:
                worst_slope[(p, qq)] = (w, N)
        if h < run_check_n:
            rs = runs_of(mask)
            rhos = [rho(L) for (_, L) in rs]
            mn = min(rhos)
            cnt = sum(1 for x in rhos if x == mn)
            run_checks += 1
            if v < mn:
                run_lower_fail += 1
            if cnt % 2 == 1:
                run_exact_cases += 1
                if v != mn:
                    run_exact_fail += 1
            elif v > mn:
                cancel_cases += 1

print("=== (1) quiet cores below 3 ^ n: max v2, smallest maximiser, number of maximisers, max ratio v2 / n'")
print("  n   #cores(n')  maxv2  maximiser (ternary)            #max  n'  max v2/n'  at")
for np_ in range(1, NMAX + 1):
    M = argmax_core[np_]
    R = argmax_ratio[np_]
    print(f"{np_:3d} {count_core[np_]:10d}  {maxv_core[np_]:5d}  {M} = {ternary(M):<22s} {nmax_core[np_]:4d}"
          f"   {maxratio[np_]:7.4f}  {R} = {ternary(R)}")
# cumulative (over all cores below 3 ^ n)
print("  cumulative: n : max v2 over cores < 3 ^ n")
cum = 0
cumarg = None
line = []
for np_ in range(1, NMAX + 1):
    if maxv_core[np_] > cum:
        cum = maxv_core[np_]
        cumarg = argmax_core[np_]
    line.append(f"{np_}:{cum}@{ternary(cumarg)}")
print("  " + "  ".join(line))

print()
print("=== (2) quiet multiples of 4, 16, 64 below 3 ^ n: max v2 (cumulative over n' <= n), smallest maximiser")
for q in (4, 16, 64):
    cum = 0
    arg = None
    cells = []
    for np_ in range(1, NMAX + 1):
        if argmax_mult[q][np_] is not None and maxv_mult[q][np_] >= cum:
            cum = maxv_mult[q][np_]
            arg = argmax_mult[q][np_]
        cells.append(f"{np_}:{cum}" + (f"@{ternary(arg)}" if arg is not None else ""))
    print(f"  multiples of {q}: " + "  ".join(cells))

print()
print("=== (3) low-bit structure: quiet strings of length n with value 0 mod 2 ^ m, against the random rate")
print("      count / (2 ^ n / 2 ^ m) = excess ratio (1 = random)")
for m in (2, 4, 6, 8, 10):
    mod = 1 << m
    cnt = [0] * mod
    cnt[0] = 1
    row = []
    for n in range(1, NMAX + 1):
        w = pow3[n - 1] % mod
        new = cnt[:]
        for r in range(mod):
            if cnt[r]:
                new[(r + w) % mod] += cnt[r]
        cnt = new
        expect = (1 << n) / mod
        row.append(f"{n}:{cnt[0]}/{expect:.0f}={cnt[0] / expect:.3f}")
    print(f"  m = {m:2d}: " + "  ".join(row))

print()
print("=== (3b) quiet cores with n' digits: count with v2 >= m against the random rate #cores / 2 ^ m")
for np_ in (8, 12, 16, 20, 22):
    if count_core[np_] == 0:
        continue
    d = count_core_v2ge[np_]
    cells = []
    for m in range(0, max(d) + 1):
        c = d.get(m, 0)
        expect = count_core[np_] / (1 << m)
        cells.append(f"{m}:{c}/{expect:.1f}={c / expect:.2f}")
    print(f"  n' = {np_:2d}: " + "  ".join(cells))

print()
print("=== (4) linear laws v2 <= (p / q) * n' + b for quiet cores: largest b needed = max (v2 - (p / q) n')")
for (p, q) in slopes:
    w, N = worst_slope[(p, q)]
    print(f"  a = {p}/{q} = {p / q:.4f}: max (v2 - a n') = {w / q:.4f}  at N = {N} = {ternary(N)}")
print("  trivial bound: v2 (N) <= log2 (N) < log2 (3) * n' = %.4f * n'" % (1.5849625007211563,))
cand_ok = all(maxv_core[np_] <= 4 * np_ // 3 + 2 for np_ in range(1, NMAX + 1))
print(f"  candidate law v2 <= (4 / 3) n' + 2 for all cores with n' <= {NMAX}: {'HOLDS' if cand_ok else 'FALSE'}")
sharp = max(maxv_core[np_] - np_ for np_ in range(1, NMAX + 1))
print(f"  sharpest integral-slope law in the data: v2 <= n' + {sharp}  (max of v2 - n' over all cores)")
for np_ in range(1, NMAX + 1):
    if maxv_core[np_] - np_ == sharp:
        print(f"     attained at n' = {np_}: {argmax_core[np_]} = {ternary(argmax_core[np_])}, v2 = {maxv_core[np_]}")

print()
print(f"=== (5) run law on all {run_checks} quiet numbers with at most {run_check_n} digits")
print(f"  v2 (N) >= min rho (run):        failures {run_lower_fail}")
print(f"  odd count at the minimum => v2 (N) = minimum: {run_exact_cases} cases, failures {run_exact_fail}")
print(f"  cancellation (even count >= 2 at the minimum and v2 (N) > minimum): {cancel_cases} cases")
print("  rho (L) for L = 1..12:", [rho(L) for L in range(1, 13)])
print("  direct check of rho (L) = v2 ((3 ^ L - 1) / 2) for 1 <= L <= 20000:",
      all(rho(L) == v2((3 ** L - 1) // 2) for L in range(1, 20001)))
print("  pair law v2 (3 ^ i + 3 ^ (i + 1)) = 2 for 0 <= i <= 200:", all(v2(3 ** i + 3 ** (i + 1)) == 2 for i in range(201)))
print("  refuted pair law v2 (3 ^ i + 3 ^ (i + 1)) = i + 2: smallest counterexample i =",
      next(i for i in range(100) if v2(3 ** i + 3 ** (i + 1)) != i + 2))
print("  dyadic law v2 (R (2 ^ k)) = k + 1 for 0 <= k <= 14:", all(v2((3 ** (1 << k) - 1) // 2) == k + 1 for k in range(15)))

print()
print("=== (6) the shadows K = 1, 4 (4 ^ K quiet): runs, rho, count at the minimum, v2")
for K in (1, 2, 3, 4, 5, 6):
    N = 4 ** K
    mask = 0
    for i in range(2 * K):
        if (N // pow3[i]) % 3 == 1:
            mask |= 1 << i
    quiet = all((N // pow3[i]) % 3 != 2 for i in range(2 * K))
    rs = runs_of(mask)
    rhos = [rho(L) for (_, L) in rs]
    print(f"  K = {K}: 4 ^ K = {ternary(N)} quiet = {quiet}; runs (start, length) = {rs}; rho = {rhos};"
          f" min = {min(rhos) if rhos else None}; count at min = {rhos.count(min(rhos)) if rhos else 0}; v2 = {v2(N)} = 2K")

# ----------------------------------------------------------------------------------------------------------------------
# (7) the ratio a shadow needs
# ----------------------------------------------------------------------------------------------------------------------
print()
print("=== (7) a shadow K needs v2 = 2 K with D (4 ^ K) = floor (2 K log_3 2) + 1 digits: ratio against the trivial bound")
for K in (4, 5, 8, 16, 32, 64, 100):
    D = 1
    x = 4 ** K
    while x >= 3 ** D:
        D += 1
    print(f"  K = {K:3d}: digits {D:4d}, 2 K / D = {2 * K / D:.4f}  (trivial bound log2 3 = 1.5850)")
