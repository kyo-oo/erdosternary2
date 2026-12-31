#!/usr/bin/env python3
"""Independent exact-arithmetic cross-check of r4b_phi.lean (seat r4b, selector round 4).

Run with `python3 -I r4b_check.py`. Every universal theorem of the Lean file is translated literally
and tested on all binary strings of length <= 12 (plus longer strings for the 'excess digits are
ignored' laws) and on all classes r < 3 ^ 12 = 531441. All arithmetic is on Python integers; the
digits of 4 ^ r in columns 0..12 are read from the exact residue 4 ^ r mod 3 ^ 14 (pow (4, r, m)),
and a sample is re-read from the full integer 4 ^ r. The script prints MATCH / MISMATCH counts and
the smallest counterexamples of the refuted forms recorded in the header of the Lean file.

Index convention of the Lean file: a string s of length n describes the digits of 4 ^ r in columns
1..n, least significant first (s[q] is the digit of column q + 1); column 0 is always 1.
"""
import sys

N = 12                      # all classes below 3 ^ N and all strings of length <= N are checked
M = 3 ** (N + 2)            # modulus for the residues (columns 0..N+1)


def d(p, x):
    """p-th ternary digit, LSB-indexed (spine.d)."""
    return x // 3 ** p % 3


def bit(b):
    """R4B.bit: 1 for True, 0 for False."""
    return 1 if b else 0


def bval(s):
    """R4B.bval: value of the digit string, least significant first."""
    v = 0
    for b in reversed(s):
        v = bit(b) + 3 * v
    return v


def digits(r, k):
    """Digits d 0 .. d (k-1) of 4 ^ r, exact (from the residue mod 3 ^ k)."""
    x = pow(4, r, 3 ** k)
    out = []
    for _ in range(k):
        out.append(x % 3)
        x //= 3
    return out


def quietN(n1, r):
    """quietN n1 r: no digit 2 in columns 0..n1-1 of 4 ^ r."""
    return all(t != 2 for t in digits(r, n1))


def surv(n1):
    """surv (n1): classes below 3 ^ (n1-1) quiet below column n1."""
    n = n1 - 1
    return [r for r in range(3 ** n) if quietN(n1, r)]


def tOf(c, b):
    """R4B.tOf: the unique t < 3 with (c + t) % 3 = bit b."""
    return (3 - c % 3 + bit(b)) % 3


def sTake(n, s):
    """R4B.sTake: the first n digits."""
    return s[:n]


def phi(n, s):
    """R4B.phi: reads digit q at step q + 1 (a missing digit is False)."""
    r = 0
    for k in range(n):
        c = d(k + 1, pow(4, r, 3 ** (k + 2)))
        b = s[k] if k < len(s) else False
        r = r + tOf(c, b) * 3 ** k          # lift k r t = r + t * 3 ^ k
    return r


def bits_of(x, n):
    """R4B.bits: low n ternary digits of x as Booleans (2 is rendered False)."""
    out = []
    for _ in range(n):
        out.append(x % 3 == 1)
        x //= 3
    return out


def digitsOf(r, n):
    """R4B.digitsOf r n = bits (4 ^ r / 3) n: the digits of columns 1..n."""
    return bits_of(pow(4, r, 3 ** (n + 1)) // 3, n)


def bits4(r):
    """R4B.bits4: the four binary digits of r, least significant first."""
    return [r // 2 ** i % 2 == 1 for i in range(4)]


def getD(s, q):
    """List.getD q false: the q-th digit, False when missing."""
    return s[q] if q < len(s) else False


def strings(upto):
    """All binary strings (lists of Bool) of length 0..upto."""
    out = []
    for n in range(upto + 1):
        for m in range(2 ** n):
            out.append([(m >> q) & 1 == 1 for q in range(n)])
    return out


MATCH = 0
MISMATCH = 0
FIRST_BAD = []


def check(name, ok, info=None):
    global MATCH, MISMATCH
    if ok:
        MATCH += 1
    else:
        MISMATCH += 1
        if len(FIRST_BAD) < 5:
            FIRST_BAD.append((name, info))


# ---------------------------------------------------------------------------------------
print("== exact arithmetic: N = %d, all strings of length <= %d, all r < 3 ^ %d = %d" % (N, N, N, 3 ** N))

# the residues: digits of 4 ^ r in columns 0..N+1 for every r < 3 ^ N
DG = [digits(r, N + 2) for r in range(3 ** N)]
print("residues computed: %d classes" % len(DG))

# sample: the residue digits agree with the full integer 4 ^ r
bad = 0
for r in [0, 1, 2, 5, 27, 40, 100, 1234, 3 ** N - 2, 3 ** N - 1]:
    full = pow(4, r)
    if [d(q, full) for q in range(N + 2)] != DG[r]:
        bad += 1
check("residue digits = digits of the full integer 4 ^ r (sample)", bad == 0, bad)

# ---- tOf ----------------------------------------------------------------------------
bad = 0
for c in range(100):
    for b in (False, True):
        t = tOf(c, b)
        if not (t < 3 and (c + t) % 3 == bit(b)):
            bad += 1
        # uniqueness
        for t2 in range(3):
            if (c + t2) % 3 == bit(b) and t2 != t:
                bad += 1
check("tOf_lt, tOf_spec, tOf_uniq (c < 100)", bad == 0, bad)

# ---- strings: bval_lt, phi_lt, phi_mem, phi_digits, phi_digits_take, pow4_phi_mod ----
SS = strings(N)
longer = [[True] * (N + 1), [False] * (N + 2), [True, False] * 8, [True] + [False] * N]
bad = {}
for s in SS + longer:
    n = len(s)
    ok = bval(s) < 3 ** n
    check("bval_lt", ok, s)
    for k in range(0, N + 1):
        r = phi(k, s)
        check("phi_lt", r < 3 ** k, (s, k))
        check("phi_mem", (r < 3 ** k) and quietN(k + 1, r), (s, k))
        dg = DG[r] if r < 3 ** N else digits(r, k + 1)
        for q in range(k):
            check("phi_digits", dg[q + 1] == bit(getD(s, q)), (s, k, q))
        check("phi_sTake", phi(k, sTake(k, s)) == r, (s, k))
        for q in range(k):
            check("phi_digits_take", dg[q + 1] == bit(getD(s, q)), (s, k, q))
        if n == k and k <= N:
            res = pow(4, r, 3 ** (k + 1))
            check("pow4_phi_mod", res == 1 + 3 * bval(s), (s, k))
            check("digitsOf_phi", digitsOf(r, k) == s, (s, k))

# ---- phi_congr: strings agreeing below n give the same class ---------------------------
bad = 0
for s in strings(6):
    for pad in ([False], [True], [False, True]):
        if phi(len(s), s + pad) != phi(len(s), s):
            bad += 1
check("phi_congr (padding below n)", bad == 0, bad)

# ---- phi_inj: injective on strings of length n ------------------------------------------
bad = 0
for n in range(N + 1):
    seen = {}
    for m in range(2 ** n):
        s = [(m >> q) & 1 == 1 for q in range(n)]
        r = phi(n, s)
        if r in seen and seen[r] != s:
            bad += 1
        seen[r] = s
    if len(seen) != 2 ** n:
        bad += 1
check("phi_inj (all lengths <= N)", bad == 0, bad)

# ---- all classes r < 3 ^ N ------------------------------------------------------------
S12 = set(surv(N + 1))
surv_phi = {}
for m in range(2 ** N):
    s = [(m >> q) & 1 == 1 for q in range(N)]
    surv_phi[phi(N, s)] = s
check("phi maps the strings of length N onto surv (N + 1)",
      set(surv_phi.keys()) == S12, len(set(surv_phi.keys())))

bad_bij = bad_surv = bad_dsinj = bad_mod = bad_succ_law = bad_both = bad_both_str = bad_qres = 0
bad_ds = 0
seen_full = {}
seen_low = {}
for r in range(3 ** N):
    dg = DG[r]
    inS = r in S12
    # surv_bijection : r < 3 ^ N -> (r in surv (N+1) <-> r = phi N (digitsOf r N))
    if inS != (r == phi(N, digitsOf(r, N))):
        bad_bij += 1
    # phi_surv / phi_digitsOf / digitsOf_length
    if inS:
        s = digitsOf(r, N)
        if not (len(s) == N and phi(N, s) == r):
            bad_surv += 1
        # pow4_mod_bval
        if pow(4, r, 3 ** (N + 1)) != 1 + 3 * bval(s):
            bad_mod += 1
        # quiet_residue: the residue below column N+1 is quiet (all its digits)
        z = pow(4, r, 3 ** (N + 1))
        zz = z
        while zz:
            if zz % 3 == 2:
                bad_qres += 1
                break
            zz //= 3
        # digit_succ : for i < N, d(i+1, 4^(r+1)) = d(i+1, 4^r) + d(i, 4^r)
        dg1 = DG[r + 1] if r + 1 < 3 ** N else digits(r + 1, N + 2)
        for i in range(N):
            if dg1[i + 1] != dg[i + 1] + dg[i]:
                bad_succ_law += 1
        # surv_digits_inj: survivors with equal digits in columns 0..N are equal
        key = tuple(dg[:N + 1])
        if key in seen_full and seen_full[key] != r:
            bad_dsinj += 1
        seen_full[key] = r
        key_low = tuple(dg[:N])          # columns 0..N-1 only (the refuted form)
        if key_low in seen_low and seen_low[key_low] != r:
            bad_ds += 1
        seen_low[key_low] = r
    # succ_both_quiet_iff (digit form) and succ_both_digits_iff (string form)
    both = inS and ((r + 1) in S12)
    noadj = all(not (dg[i] == 1 and dg[i + 1] == 1) for i in range(N))
    if both != (inS and (r + 1 < 3 ** N) and noadj):
        bad_both += 1
    s = digitsOf(r, N)
    cond = (not s[0]) and all(not (s[j] and s[j + 1]) for j in range(N - 1))
    if both != (inS and (r + 1 < 3 ** N) and cond):
        bad_both_str += 1
check("surv_bijection (all r < 3 ^ N)", bad_bij == 0, bad_bij)
check("phi_surv, phi_digitsOf, digitsOf_length (all survivors)", bad_surv == 0, bad_surv)
check("pow4_mod_bval (all survivors)", bad_mod == 0, bad_mod)
check("quiet_residue (all survivors)", bad_qres == 0, bad_qres)
check("digit_succ (all survivors, all i < N)", bad_succ_law == 0, bad_succ_law)
check("surv_digits_inj (digits in columns 0..N)", bad_dsinj == 0, bad_dsinj)
check("succ_both_quiet_iff (all r < 3 ^ N)", bad_both == 0, bad_both)
check("succ_both_digits_iff / succ_both_string_iff (all r < 3 ^ N)", bad_both_str == 0, bad_both_str)
print("   survivors at level N + 1: %d = 2 ^ N: %s" % (len(S12), len(S12) == 2 ** N))
print("   pairs of distinct survivors agreeing in columns 0..N-1 only: %d" % bad_ds)

# ---- succ_both_string_iff on all strings of length N ------------------------------------
bad = 0
for m in range(2 ** N):
    s = [(m >> q) & 1 == 1 for q in range(N)]
    r = phi(N, s)
    both = (r in S12) and ((r + 1) in S12)
    cond = (r + 1 < 3 ** N) and (not s[0]) and all(not (s[j] and s[j + 1]) for j in range(N - 1))
    if both != cond:
        bad += 1
check("succ_both_string_iff (all strings of length N)", bad == 0, bad)

# ---- receipts ---------------------------------------------------------------------------
bad = 0
for n in range(N + 1):
    if phi(n, [False] * n) != 0:
        bad += 1
check("phi_zero : phi n (replicate n false) = 0 (n <= N)", bad == 0, bad)

table = [phi(4, bits4(r)) for r in range(16)]
expected = [0, 1, 12, 4, 36, 10, 48, 13, 27, 28, 39, 31, 63, 37, 75, 40]
check("phi_table_4", table == expected, table)
print("   phi 4 (bits4 r), r = 0..15:", table)
check("phi_table_4 lists exactly surv 5", sorted(table) == surv(5), sorted(table))

# ---- digit_succ needs the hypothesis: a counterexample without it -----------------------
r = 2                                   # 4 ^ 2 = 121_3 is loud in column 1
if d(1, pow(4, 3, 3 ** 4)) == d(1, pow(4, 2, 3 ** 4)) + d(0, pow(4, 2, 3 ** 4)):
    check("digit_succ fails without quietN (r = 2)", False)
else:
    check("digit_succ fails without quietN (r = 2)", True)

# ---------------------------------------------------------------------------------------
print("== refuted forms (smallest counterexamples)")
print("(a) d q (4 ^ phi n s) = s[q] for q < n: n = 1, s = [False], q = 0 ->",
      "phi 1 [False] =", phi(1, [False]), ", d 0 (4 ^ 0) =", d(0, 1), "but s[0] = 0")


def phi_literal(n, s):
    """the literal recursion of the task: head consumed at the top step (missing digits False)"""
    if n == 0:
        return 0
    u = s[1:]
    r = phi_literal(n - 1, u)
    b = s[0] if s else False
    c = d(n, pow(4, r, 3 ** (n + 1)))
    return r + tOf(c, b) * 3 ** (n - 1)


r = phi_literal(2, [True, False])
print("(b) literal recursion phi (n+1) (b :: s) = lift n (phi n s) (tOf c b): phi 2 [T, F] =", r,
      "with digits in columns 1, 2 =", d(1, pow(4, r, 27)), d(2, pow(4, r, 27)), "(string reversed)")
print("(c) phi n (true :: replicate (n-1) false) = 0: n = 1 -> phi 1 [True] =", phi(1, [True]),
      "(4 ^ 1 = 11_3); phi n (replicate n false) =", [phi(n, [False] * n) for n in range(1, 5)])
print("(d) surv_digits_inj with q < n: n = 1, r = 0, r' = 1: d 0 (4^0) =", d(0, 1), "d 0 (4^1) =", d(0, 4),
      "equal, but 0 <> 1")
print("(e) both quiet <-> no adjacent 1s inside the string only: n = 1, s = [True]: phi 1 [True] =",
      phi(1, [True]), "in surv 2:", phi(1, [True]) in surv(2), "2 in surv 2:", 2 in surv(2),
      "(4 ^ 2 = 121_3)")
print("(f) digits over columns 0..n-1 do not separate survivors: n = 1, r = 0 and r = 1 both have",
      "[d 0 = 1] =", [d(0, 1) == 1], [d(0, 4) == 1])

# ---------------------------------------------------------------------------------------
print("== RESULT: MATCH %d, MISMATCH %d" % (MATCH, MISMATCH))
for name, info in FIRST_BAD:
    print("   MISMATCH:", name, info)
sys.exit(1 if MISMATCH else 0)
