#!/usr/bin/env python3
"""Independent exact-arithmetic cross-check of r5a_tiling.lean (seat r5a, selector round 5).

Run with `python3 -I r5a_check.py`. Every universal theorem of the Lean file is translated literally
and tested with exact integer arithmetic on
  * every quiet x < 3 ^ 16 = 43046721 with x = 4 * y (the run and tiling forms of the division law),
  * every binary string of length <= 12 (the automaton, the tilings, the runs, the counts),
  * every class K < 3 ^ 12 = 531441 (the predecessor and successor laws, their counts),
  * every string of length <= 12 (the string form of the predecessor law).
The digits of 4 ^ K in columns 0..12 are read from the exact residue 4 ^ K mod 3 ^ 14 (pow (4, K, m))
and a sample is re-read from the full integer 4 ^ K. The script prints MATCH / MISMATCH counts and the
smallest counterexamples of the refuted forms recorded in the header of the Lean file.

Index convention of the Lean file (that of R4B): `digitsOf K n` lists the digits of 4 ^ K in columns
1..n, least significant first; column 0 is always 1. `bits x k` lists the digits of x in columns
0..k-1 as Booleans (a digit 2 is rendered as 0).
"""
import sys

N = 12                       # all classes below 3 ^ N and all strings of length <= N are checked
M = 3 ** (N + 2)             # modulus for the residues (columns 0..N+1)


def d(p, x):
    """spine.d: p-th ternary digit, LSB-indexed."""
    return x // 3 ** p % 3


def bit(b):
    """R4B.bit."""
    return 1 if b else 0


def digits(x, k):
    """Digits d 0 .. d (k-1) of x."""
    return [d(i, x) for i in range(k)]


def quiet(x):
    """R1B.quiet."""
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def alt(x, k):
    """R1B.alt x k."""
    s = 0
    for i in range(k):
        s = d(i, x) - s
    return s


def altr(z, x, k):
    """R5A.altr z x k: the alternating states of the rendered digits."""
    s = z
    for i in range(k):
        s = d(i, x) % 2 - s
    return s


def bits(x, k):
    """R4B.bits x k: the digits of columns 0..k-1 as Booleans (2 is rendered False)."""
    return [d(i, x) == 1 for i in range(k)]


def OK(z, w):
    """R5A.OK: the state automaton on a Boolean string."""
    for b in w:
        if z not in (0, 1):
            return False
        z = bit(b) - z
    return z in (0, 1)


def tiling(w):
    """R5A.tiling."""
    w = list(w)
    while True:
        if not w:
            return True
        if not w[0]:
            w = w[1:]
        elif len(w) >= 2 and w[1]:
            w = w[2:]
        else:
            return False


def tilpref(w):
    """R5A.tilpref: a tiling, or a tiling followed by one pending 1."""
    return tiling(w) or (len(w) >= 1 and w[-1] and tiling(w[:-1]))


def pend(w):
    """R5A.Pend."""
    return (not w) or (w[0] and tilpref(w[1:]))


def runsFrom(c, w):
    """R5A.runsFrom: lengths of the maximal blocks of 1, with a pending block of c."""
    out = []
    for b in w:
        if b:
            c += 1
        else:
            if c:
                out.append(c)
            c = 0
    if c:
        out.append(c)
    return out


def runsOf(l):
    """R5A.runsOf on a list of digits."""
    return runsFrom(0, [a == 1 for a in l])


def all_even(l):
    return all(r % 2 == 0 for r in l)


def digs(x, k):
    """R5A.digs x k."""
    return digits(x, k)


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def strings(n):
    """R5A.strings n (the order of the Lean list)."""
    if n == 0:
        return [[]]
    return [[False] + s for s in strings(n - 1)] + [[True] + s for s in strings(n - 1)]


def pow4_digits(K, k):
    """Digits d 0 .. d (k-1) of 4 ^ K, exact (from the residue mod 3 ^ k)."""
    x = pow(4, K, 3 ** k)
    out = []
    for _ in range(k):
        out.append(x % 3)
        x //= 3
    return out


def quietN(n1, K):
    """quietN n1 K: no digit 2 in columns 0..n1-1 of 4 ^ K."""
    return all(t != 2 for t in pow4_digits(K, n1))


def surv(n1):
    """surv (n1): the classes below 3 ^ (n1-1) quiet below column n1."""
    return [K for K in range(3 ** (n1 - 1)) if quietN(n1, K)]


def tOf(c, b):
    return (3 - c % 3 + bit(b)) % 3


def phi(n, s):
    """R4B.phi."""
    r = 0
    for k in range(n):
        c = d(k + 1, pow(4, r, 3 ** (k + 2)))
        b = s[k] if k < len(s) else False
        r = r + tOf(c, b) * 3 ** k
    return r


def digitsOf(K, n):
    """R4B.digitsOf K n: the digits of columns 1..n of 4 ^ K as Booleans."""
    return bits(pow(4, K, 3 ** (n + 1)) // 3, n)


MATCH = 0
MISMATCH = 0
FIRST_BAD = []


def check(name, ok, info=None):
    global MATCH, MISMATCH
    if ok:
        MATCH += 1
    else:
        MISMATCH += 1
        if len(FIRST_BAD) < 8:
            FIRST_BAD.append((name, info))


# ---------------------------------------------------------------------------------------
print("== exact arithmetic: all quiet x < 3 ^ 16 with x = 4 y; all strings of length <= %d; "
      "all K < 3 ^ %d" % (N, N))

# ---- Part 0: bit_decide_mod ----------------------------------------------------------------
check("bit_decide_mod (a < 3)", all(bit(a == 1) == a % 2 for a in range(3)))

# ---- Part 1: altr_shift, altr_zero_eq_alt, ok_iff_altr --------------------------------------
bad = 0
for x in range(3 ** 9):
    for k in range(0, 10):
        z = (x % 5) - 2
        if altr(z, x, k + 1) != altr(d(0, x) % 2 - z, x // 3, k):
            bad += 1
        if OK(z, bits(x, k)) != all(altr(z, x, i) in (0, 1) for i in range(k + 1)):
            bad += 1
        if x % 3 != 2 and all(d(i, x) != 2 for i in range(k)):
            if altr(0, x, k) != alt(x, k):
                bad += 1
check("altr_shift, ok_iff_altr, altr_zero_eq_alt (x < 3 ^ 9, k <= 9)", bad == 0, bad)

# ---- Part 2: the automaton and the tilings ---------------------------------------------------
bad_ok0 = bad_ok1 = bad_bad = bad_iff = bad_snoc = bad_true_cons = bad_pend = 0
for n in range(N + 1):
    for s in strings(n):
        if OK(0, s) != tilpref(s):
            bad_ok0 += 1
        if OK(1, s) != pend(s):
            bad_ok1 += 1
        if tilpref(s) != (tiling(s) or tiling(s + [True])):
            bad_iff += 1
        if tilpref(s + [False]) != tiling(s):
            bad_snoc += 1
        # pend_false (w) : ¬ Pend (false :: w);  pend_true (w) : Pend (true :: w) ↔ TilPref w;
        # tilpref_true_cons (w) : TilPref (true :: w) ↔ Pend w
        if pend([False] + s):
            bad_pend += 1
        if pend([True] + s) != tilpref(s):
            bad_pend += 1
        if tilpref([True] + s) != pend(s):
            bad_true_cons += 1
        if OK(-1, s) or OK(2, s):
            bad_bad += 1
check("ok_zero_one : OK 0 w <-> TilPref w (all strings)", bad_ok0 == 0, bad_ok0)
check("ok_zero_one : OK 1 w <-> Pend w (all strings)", bad_ok1 == 0, bad_ok1)
check("ok_bad : no acceptance from a state outside {0, 1}", bad_bad == 0, bad_bad)
check("tilpref_iff : TilPref w <-> Tiling w or Tiling (w ++ [1])", bad_iff == 0, bad_iff)
check("tilpref_snoc_false : TilPref (w ++ [0]) <-> Tiling w", bad_snoc == 0, bad_snoc)
check("tilpref_true_cons, pend_true, pend_false", bad_true_cons + bad_pend == 0,
      bad_true_cons + bad_pend)

# ---- Part 4: runs -----------------------------------------------------------------------------
bad_runs = bad_even = 0
for n in range(N + 1):
    for s in strings(n):
        if tiling(s) != all_even(runsFrom(0, s)):
            bad_even += 1
        for c in range(0, 6):
            for c2 in range(0, 6):
                if c % 2 == c2 % 2 and all_even(runsFrom(c, s)) != all_even(runsFrom(c2, s)):
                    bad_runs += 1
check("runs_invariant (all strings, c, c' <= 5)", bad_runs == 0, bad_runs)
check("even_runs_iff_tiling (all strings)", bad_even == 0, bad_even)

# ---- Parts 3 and 4: the finite division law and the run form on all quiet x = 4 y < 3 ^ 16 ------
LIM = 3 ** 16
bad_win = bad_til = bad_run = bad_altform = bad_digs = 0
cnt = 0
for x in range(LIM):
    if x % 4 or not quiet(x):
        continue
    y = x // 4
    cnt += 1
    k = 1
    while x >= 3 ** k:
        k += 1
    b = bits(x, k)
    # window_tiling_iff / div_four_tiling_iff
    if quiet(y) != tiling(b):
        bad_til += 1
        if bad_til < 3:
            print("   MISMATCH tiling:", x, y, digits(x, k))
    # window_tilpref_iff with n = k (digits of x in columns 0..k end with 0)
    if quiet(y) != tilpref(bits(x, k + 1)):
        bad_win += 1
    # div_four_run_iff
    if quiet(y) != all_even(runsOf(digs(x, k))):
        bad_run += 1
    # run_iff_alt (R1B.div_four_iff)
    if all_even(runsOf(digs(x, k))) != all(alt(x, j) in (0, 1) for j in range(k + 2)):
        bad_altform += 1
    if [a == 1 for a in digs(x, k)] != b:
        bad_digs += 1
check("div_four_tiling_iff (all quiet x = 4 y < 3 ^ 16: %d pairs)" % cnt, bad_til == 0, bad_til)
check("window_tilpref_iff (all quiet x = 4 y < 3 ^ 16)", bad_win == 0, bad_win)
check("div_four_run_iff (all quiet x = 4 y < 3 ^ 16)", bad_run == 0, bad_run)
check("run_iff_alt (all quiet x = 4 y < 3 ^ 16)", bad_altform == 0, bad_altform)
check("digs_map_bits : rendering digs x k gives bits x k", bad_digs == 0, bad_digs)

# ---- Part 3 on all x = 4 y with quiet window (not necessarily quiet x) ------------------------
bad = 0
cnt = 0
for x in range(0, 3 ** 12, 4):
    y = x // 4
    for n in (3, 7, 11):
        if x < 3 ** n:
            continue
        if all(d(i, x) != 2 for i in range(n + 1)):
            cnt += 1
            lhs = all(d(p, y) != 2 for p in range(n + 1))
            if lhs != OK(0, bits(x, n + 1)) or lhs != tilpref(bits(x, n + 1)):
                bad += 1
            if d(n, x) == 0 and lhs != tiling(bits(x, n)):
                bad += 1
check("window_ok_iff, window_tilpref_iff, window_tiling_iff (x = 4 y < 3 ^ 12, quiet window: %d)" % cnt,
      bad == 0, bad)

# ---- Part 5: fib and the counts ---------------------------------------------------------------
bad_t = bad_p = bad_c = 0
for n in range(N + 1):
    S = strings(n)
    if len(set(map(tuple, S))) != 2 ** n or any(len(s) != n for s in S):
        bad_t += 1000
    if sum(1 for s in S if tiling(s)) != fib(n + 1):
        bad_t += 1
    if sum(1 for s in S if tilpref(s)) != fib(n + 2):
        bad_p += 1
    if sum(1 for s in strings(n + 1) if tilpref([True] + s)) != fib(n + 2):
        bad_c += 1
check("strings : all strings of length n, no duplicates; count_tilings = fib (n + 1)", bad_t == 0, bad_t)
check("count_tilpref = fib (n + 2)", bad_p == 0, bad_p)
check("count_pred_strings = fib (n + 2)", bad_c == 0, bad_c)

# ---- Part 6: the predecessor law --------------------------------------------------------------
SURV = {n1: set(surv(n1)) for n1 in range(1, N + 3)}
sample = [0, 1, 2, 5, 27, 40, 100, 1234, 3 ** N - 2, 3 ** N - 1]
check("residue digits = digits of the full integer 4 ^ K (sample)",
      all([d(q, pow(4, K)) for q in range(N + 2)] == pow4_digits(K, N + 2) for K in sample))
bad_bits = bad_pred = bad_sym = bad_both = bad_ok = 0
for n in range(0, N + 1):
    for K in SURV[n + 1]:
        if bits(pow(4, K, 3 ** (n + 2)), n + 1) != [True] + digitsOf(K, n):
            bad_bits += 1
        if K > 0:
            if (K - 1 in SURV[n + 1]) != tilpref([True] + digitsOf(K, n)):
                bad_pred += 1
                if bad_pred < 3:
                    print("   MISMATCH pred:", n, K)
        if K + 1 < 3 ** n:
            lhs = (K + 1 in SURV[n + 1])
            rhs = tilpref([True] + digitsOf(K + 1, n))
            if lhs != rhs:
                bad_sym += 1
                if bad_sym < 3:
                    print("   MISMATCH symmetry:", n, K)
            noadj = all(not (d(i, pow(4, K, 3 ** (n + 2))) == 1 and d(i + 1, pow(4, K, 3 ** (n + 2))) == 1)
                        for i in range(n))
            if OK(0, bits(pow(4, K + 1, 3 ** (n + 2)), n + 1)) != noadj:
                bad_ok += 1
            if (K in SURV[n + 1] and K + 1 in SURV[n + 1]) != (K in SURV[n + 1] and noadj and K + 1 < 3 ** n):
                bad_both += 1
check("bits_pow4_succ (all K in surv (n + 1), n <= N)", bad_bits == 0, bad_bits)
check("pred_both_quiet_iff (all K in surv (n + 1), K >= 1, n <= N)", bad_pred == 0, bad_pred)
check("succ_pred_symmetry (all K in surv (n + 1) with K + 1 < 3 ^ n)", bad_sym == 0, bad_sym)
check("succ_ok_iff (automaton form of the successor law)", bad_ok == 0, bad_ok)
check("succ_both_tilpref_iff / R4B.succ_both_quiet_iff", bad_both == 0, bad_both)

# ---- Part 6: the string form and the counts ---------------------------------------------------
bad_ps = 0
for n in range(1, N + 1):
    for s in strings(n):
        K = phi(n, s)
        if (0 < K and K - 1 in SURV[n + 1]) != tilpref([True] + s):
            bad_ps += 1
            if bad_ps < 3:
                print("   MISMATCH pred string:", n, s, K)
        if K not in SURV[n + 1] or digitsOf(K, n) != s:
            bad_ps += 1
check("pred_string_iff, phi_mem, digitsOf_phi (all strings of length 1..N)", bad_ps == 0, bad_ps)
bad_cnt = 0
for n in range(0, N + 1):
    S = SURV[n + 2]
    pred = sum(1 for K in S if 0 < K and K - 1 in S)
    succ = sum(1 for K in S if K + 1 in S)
    if pred != fib(n + 2) or succ != fib(n + 2):
        bad_cnt += 1
        print("   MISMATCH count:", n, pred, succ, fib(n + 2))
    if n >= 1:
        S1 = SURV[n + 1]
        if sum(1 for K in S1 if 0 < K and K - 1 in S1) != fib(n + 1):
            bad_cnt += 1
check("count_pred_survivors, count_succ_survivors (level n + 2 = fib (n + 2)), "
      "count_pred_survivors_level (level n + 1 = fib (n + 1), n >= 1)", bad_cnt == 0, bad_cnt)
print("   level n + 1 : size, classes with predecessor in the level, classes with successor in the level")
for n in range(0, 7):
    S = SURV[n + 1]
    print("   n = %d: %4d %4d %4d   fib (n + 1) = %d" % (
        n, len(S), sum(1 for K in S if 0 < K and K - 1 in S), sum(1 for K in S if K + 1 in S), fib(n + 1)))

# ---------------------------------------------------------------------------------------
print("== refuted forms (smallest counterexamples)")
x, y = 8, 2
print("(a) run law without 'quiet x': x = %d = %s_3, y = %d: runs of 1s in x: %s (all even), quiet y = %s" % (
    x, "".join(map(str, reversed(digits(x, 2)))), y, runsOf(digs(x, 2)), quiet(y)))
print("(b) complete tiling instead of a prefix: n = 2, K = 4: digits of 4 ^ 4 = 100111_3 in columns 0..2:",
      pow4_digits(4, 3), "3 in surv 3:", 3 in SURV[3], "Tiling [1,1,1]:", tiling([True, True, True]),
      "TilPref [1,1,1]:", tilpref([True, True, True]))
print("(c) digits in columns 0..n+1: n = 2, K = 4:", pow4_digits(4, 4), "Tiling:",
      tiling([t == 1 for t in pow4_digits(4, 4)]), "3 in surv 3:", 3 in SURV[3])
print("(d) [1, 0, 0, ...] tiles: Tiling [1,0,0,0] =", tiling([True, False, False, False]),
      " TilPref =", tilpref([True, False, False, False]), "; the string of exponent 0 (columns 1..n) tiles:",
      tiling(digitsOf(0, 4)))
print("(e) string form at n = 0: phi 0 [] = %d, 0 < 0: %s, TilPref [1]: %s" % (phi(0, []), 0 < 0, tilpref([True])))
print("(f) count at n = 0: surv 1 =", sorted(SURV[1]), "classes with 0 < K and K - 1 in surv 1:",
      sum(1 for K in SURV[1] if 0 < K and K - 1 in SURV[1]), "fib 1 =", fib(1))

# ---------------------------------------------------------------------------------------
print("== RESULT: MATCH %d, MISMATCH %d" % (MATCH, MISMATCH))
for name, info in FIRST_BAD:
    print("   MISMATCH:", name, info)
sys.exit(1 if MISMATCH else 0)
