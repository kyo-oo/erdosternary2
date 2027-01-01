#!/usr/bin/env python3
"""Exact-arithmetic cross-check for OPERATION-114-SESSION-3/lean/rA20b_census.lean (seat r20b).

Run with `python3 -I r20b_check.py`.  Every integer is exact; the digits of the powers 4 ^ K are
read through modular arithmetic (`pow(4, K, 3 ** (p + 1)) // 3 ** p % 3`), never by forming 4 ^ K.

Conventions of the lane: d p x = x // 3 ** p % 3; quietN n r := no digit 2 in the columns 0..n-1
of 4 ^ r; level n := the classes c < 3 ** n with quietN (n + 1) c; hard c := c % 9 in (1, 4);
omegaCutWord 1 u = e 1 * (64 ** u - 1) / 63 (the cut factorisation 4 ** (3 * u) = 1 + 9 * W);
dustTest k c := (e (k - 1) * c) % 3 ** k < 2 * 3 ** (k - 1); TowerSurv n c := c % 3 == 1 and the
dust tests at the levels 2..n; phi n s (R4B) := the class below 3 ** n whose digits 1..n of the
power are the bits of s; bval s := the ternary value of the bits of s.

Checked statements (MATCH / MISMATCH counters):
  1. The digit analysis modulo 9 (which classes die at digit 1, at digit 2) and the split of the
     survivors into the hard family and the multiples of 3, for every level 2 <= n <= 9: the two
     halves have 2 ** (n - 1) classes each (`half_census_all`, `hard_census_all`,
     `halves_partition`), the lists of levels 2, 3, 4 are the kernel receipts.
  2. The sheet-one identity `sheet_one_iff` (quietN (n + 1) (3 u) <-> no digit 2 in the columns
     0..n-2 of the sheet-one cut word) for every u < 3 ** (n - 1), 2 <= n <= 8; the sheet-one
     census; the two-children law; the window form of the sheet-one tests; the dictionary with
     the dust tests of R17D at the levels 1 and 2; the tower survivors inside the window
     (n <= 3) for the cores congruent to 1 modulo 3; the refuted forms with their smallest
     counterexamples (scaled level, tower outside the window, the linear word 7 u).
  3. The two-family form of the gate on every K < 3 ** 12: every exponent from 5 on owns a digit
     2, the families that kill it, the bounds (u = 0 and c = 1 are quiet, u = 1 is loud).
  4. The census of the quiet numbers below 3 ** n by the residue modulo 3 (n <= 8) and the
     binary-string forms (hard <-> first bit true, multiple of 3 <-> first bit false,
     bval s % 3 = first bit).
"""
import sys

MATCH = 0
MISMATCH = 0
FIRST = {}
NAMES = {}


def check(name, cond, info=None):
    global MATCH, MISMATCH
    NAMES[name] = NAMES.get(name, 0) + 1
    if cond:
        MATCH += 1
    else:
        MISMATCH += 1
        if name not in FIRST:
            FIRST[name] = info


def digit(K, p):
    """Column p of 4 ^ K through modular arithmetic."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def digits(K, n):
    return [digit(K, p) for p in range(n)]


def quietN(n, r):
    return all(digit(r, q) != 2 for q in range(n))


def hard(c):
    return c % 9 == 1 or c % 9 == 4


def e_mod(s, m):
    """e(s) modulo 3 ** m."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % (3 ** m)


def dust_test(k, c):
    return (e_mod(k - 1, k) * c) % (3 ** k) < 2 * 3 ** (k - 1)


def tower_surv(n, c):
    return c % 3 == 1 and all(dust_test(k, c) for k in range(2, n + 1))


def cut_res(s, c, m):
    """omegaCutWord s c modulo 3 ** m."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s * c, M) - 1) // 3 ** (s + 1)) % (3 ** m)


def sheet_digits(n, u):
    """The digits 0..n-2 of the sheet-one cut word of u (empty list for n < 2)."""
    if n < 2:
        return []
    W = cut_res(1, u, n - 1)
    return [(W // 3 ** i) % 3 for i in range(n - 1)]


def sheet_quiet(n, u):
    return all(x != 2 for x in sheet_digits(n, u))


def bit(b):
    return 1 if b else 0


def tOf(c, b):
    return (3 - c % 3 + bit(b)) % 3


def phi(n, s):
    r = 0
    for k in range(n):
        b = s[k] if k < len(s) else False
        r = r + tOf(digit(r, k + 1), b) * 3 ** k
    return r


def bval(s):
    v = 0
    for b in reversed(s):
        v = 3 * v + bit(b)
    return v


def first_two(K, cap=60):
    for p in range(cap):
        if digit(K, p) == 2:
            return p
    return None


# ---------------------------------------------------------------- 1. the split and the halves
print("1. the split of the survivors and the half sizes")
table = {r: digits(r, 4) for r in range(9)}
for r in range(9):
    check("digit 0 of 4 ^ r is 1 (r < 9)", table[r][0] == 1, r)
    check("digit 1 of 4 ^ r is 2 iff r % 3 == 2", (table[r][1] == 2) == (r % 3 == 2), r)
    check("digit 2 of 4 ^ r is 2 iff r in {5, 6, 7}", (table[r][2] == 2) == (r in (5, 6, 7)), r)
    if r in (0, 1, 3, 4):
        check("classes 0, 1, 3, 4 survive the digits 0..2", table[r][:3] == [1, table[r][1], table[r][2]]
              and 2 not in table[r][:3], r)
    if r == 3:
        check("class 3 dies at digit 3 (not at digit 0)", table[3] == [1, 0, 1, 2], table[3])

for n in range(2, 10):
    N = 3 ** n
    surv = [c for c in range(N) if quietN(n + 1, c)]
    hs = [c for c in surv if hard(c)]
    ms = [c for c in surv if c % 3 == 0]
    other = [c for c in surv if not hard(c) and c % 3 != 0]
    check("level n has 2 ^ n survivors", len(surv) == 2 ** n, n)
    check("every survivor is hard or a multiple of 3 (survivor_split)", other == [], (n, other[:3]))
    check("hard half has 2 ^ (n - 1) classes (hard_census_all)", len(hs) == 2 ** (n - 1), (n, len(hs)))
    check("multiples-of-3 half has 2 ^ (n - 1) classes (half_census_all)",
          len(ms) == 2 ** (n - 1), (n, len(ms)))
    check("the halves are disjoint and cover the level (halves_partition)",
          len(hs) + len(ms) == len(surv) == 2 ** n, n)
    check("the survivor is in exactly one family",
          all((hard(c) + (c % 3 == 0)) == 1 for c in surv), n)
    if n <= 4:
        print("   level", n, "survivors", surv, "hard", hs, "multiples of 3", ms)
receipt = {2: [0, 3], 3: [0, 9, 12, 21], 4: [0, 12, 27, 36, 39, 48, 63, 75]}
for n in (2, 3, 4):
    ms = [c for c in range(3 ** n) if c % 3 == 0 and quietN(n + 1, c)]
    check("kernel receipt of the multiples-of-3 half at levels 2, 3, 4", ms == receipt[n], (n, ms))
    hs = [c for c in range(3 ** n) if hard(c) and quietN(n + 1, c)]
    check("kernel receipt of the hard half at levels 2, 3, 4", len(hs) == 2 ** (n - 1), (n, hs))

# ---------------------------------------------------------------- 2. the sheet-one description
print("2. the sheet-one description of the multiples of 3")
for n in range(2, 9):
    for u in range(3 ** (n - 1)):
        check("sheet_one_iff", quietN(n + 1, 3 * u) == sheet_quiet(n, u), (n, u))
    sheet = [u for u in range(3 ** (n - 1)) if sheet_quiet(n, u)]
    ms = [c for c in range(3 ** n) if c % 3 == 0 and quietN(n + 1, c)]
    check("sheet_one_census: 2 ^ (n - 1) sheet-one classes", len(sheet) == 2 ** (n - 1), (n, len(sheet)))
    wsheet = [u for u in range(3 ** (n - 1))
              if all(cut_res(1, u, k + 1) < 2 * 3 ** k for k in range(n - 1))]
    check("sheetTest_census (window form): the same 2 ^ (n - 1) classes", wsheet == sheet, n)
    check("the sheet-one half is 3 * u for the sheet-one classes", sorted(3 * u for u in sheet) == ms, n)
    # the two-children law
    ok = True
    for u in sheet:
        children = [u + t * 3 ** (n - 1) for t in range(3)]
        fails = [t for t in range(3) if not sheet_quiet(n + 1, u + t * 3 ** (n - 1))]
        if len(fails) != 1 or len(children) != 3:
            ok = False
    check("sheet_two_children", ok, n)
    # the window form of the sheet-one tests
    okw = True
    for u in range(min(3 ** (n - 1), 500)):
        for k in range(n - 1):
            W = cut_res(1, u, k + 1)
            if ((W // 3 ** k) % 3 != 2) != (W < 2 * 3 ** k):
                okw = False
    check("sheetTest_iff (window form)", okw, n)
    # the dictionary with the dust tests at the levels 1 and 2
    okd = True
    for u in range(min(3 ** (n - 1), 500)):
        for k in (0, 1):
            W = cut_res(1, u, k + 1)
            if ((W // 3 ** k) % 3 != 2) != dust_test(k + 1, u):
                okd = False
    check("sheetTest_dust (levels 0, 1 of the sheet tests)", okd, n)
    # the tower survivors inside the window: u % 3 == 1, n <= 3
    if n <= 3:
        okt = True
        for u in range(3 ** (n - 1)):
            if u % 3 == 1 and quietN(n + 1, 3 * u) != tower_surv(n - 1, u):
                okt = False
        check("tower_sheet_one_window (n <= 3, u % 3 == 1)", okt, n)
    # the free part of every nonzero sheet-one class is congruent to 1 modulo 3
    okf = True
    for u in sheet:
        if u == 0:
            continue
        w = u
        while w % 3 == 0:
            w //= 3
        if w % 3 != 1:
            okf = False
    check("the free part of a sheet-one class is 1 modulo 3", okf, n)

# refuted forms with their smallest counterexamples
check("refuted_scaled_level: quietN 4 1 and d 3 (4 ^ 3) = 2", quietN(4, 1) and digit(3, 3) == 2)
smallest = next(u for u in range(27) if quietN(4, u) and not quietN(5, 3 * u))
check("smallest counterexample of the scaled level is u = 1", smallest == 1, smallest)
lift3 = [u for u in range(27) if quietN(4, u) and quietN(5, 3 * u)]
check("6 of the 8 survivors of level 3 lift by 3 to level 4", len(lift3) == 6, lift3)
check("the lifting survivors of level 3 are 0, 4, 9, 12, 13, 21", lift3 == [0, 4, 9, 12, 13, 21], lift3)
ce = [(n, u) for n in range(2, 8) for u in range(3 ** (n - 1)) if u % 3 == 1
      and quietN(n + 1, 3 * u) != tower_surv(n - 1, u)]
check("refuted_tower_sheet_one: first counterexample (4, 7)", ce[:1] == [(4, 7)], ce[:3])
check("TowerSurv 3 7 holds and column 4 of 4 ^ 21 is 2", tower_surv(3, 7) and digit(21, 4) == 2)
check("refuted_tower_sheet_one': quietN 5 39 and not TowerSurv 3 13",
      quietN(5, 39) and not tower_surv(3, 13))
check("(4, 13) is a counterexample", (4, 13) in ce)
ce7 = [(n, u) for n in range(2, 8) for u in range(3 ** (n - 1))
       if quietN(n + 1, 3 * u) != all((7 * u // 3 ** j) % 3 != 2 for j in range(n - 1))]
check("refuted linear word 7 u: first counterexample (5, 13)", ce7[:1] == [(5, 13)], ce7[:3])
check("(5, 13): column 5 of 4 ^ 39 is 2 and 91 is quiet below column 4",
      digit(39, 5) == 2 and all((91 // 3 ** j) % 3 != 2 for j in range(4)))

# ---------------------------------------------------------------- 3. the two-family form of the gate
print("3. the two-family form of the gate (every K < 3 ^ 12)")
N = 3 ** 12
fam = {}
ok_bounds = True
for K in range(0, N):
    if K < 5:
        continue
    p = first_two(K)
    check("every K in [5, 3 ^ 12) owns a digit 2 (the gate on the range)", p is not None, K)
    if p is None:
        continue
    if hard(K):
        f = "hard"
        check("row_half_of_gate on the range: every hard K >= 5 owns a digit 2", True, K)
    elif K % 3 == 0:
        f = "multiple of 3"
        check("sheet_one_half_of_gate on the range: every multiple of 3 >= 5 owns a digit 2", True, K)
        if K // 3 < 1:
            ok_bounds = False
    elif K % 3 == 2:
        f = "digit 1"
        check("classes 2, 5, 8 modulo 9 die at digit 1", p == 1, K)
    elif K % 9 == 7:
        f = "digit 2"
        check("classes 7 modulo 9 die at digit 2", p == 2, K)
    else:
        f = "other"
    check("every loud K >= 5 is killed by one of the four families (gate_of_two_families)",
          f != "other", (K, f))
    fam[f] = fam.get(f, 0) + 1
check("every loud K >= 5 is killed by one of the four families", set(fam) <= {"hard", "multiple of 3", "digit 1", "digit 2"}, fam)
check("every multiple of 3 in [5, 3 ^ 12) is 3 u with u >= 1", ok_bounds)
check("the families cover the whole range", sum(fam.values()) == N - 5, fam)
print("   families:", fam)
check("the hard family is nonempty in the range", fam.get("hard", 0) > 0)
check("the sheet-one family is nonempty in the range", fam.get("multiple of 3", 0) > 0)
# the bounds
check("u = 0: 4 ^ 0 = 1 is quiet (the bound 1 <= u is needed)", first_two(0, 12) is None)
check("u = 1: 4 ^ 3 is loud at column 3 (the bound 1 <= u is exact)",
      first_two(3) == 3 and digit(3, 3) == 2)
check("c = 1: 4 ^ 1 = 4 is quiet (the bound 5 <= c is needed)", first_two(1, 12) is None)
check("c = 4: 4 ^ 4 is quiet", first_two(4, 12) is None)
check("the hard classes below 5 are 1 and 4", [c for c in range(5) if hard(c)] == [1, 4])
# the receipts
check("d 2 (4 ^ 6) = 2 and d 2 (4 ^ 7) = 2", digit(6, 2) == 2 and digit(7, 2) == 2)

# ---------------------------------------------------------------- 4. the census about quiet numbers
print("4. the census as a statement about quiet numbers")


def quiet_number(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


for n in range(1, 9):
    qs = [x for x in range(3 ** n) if quiet_number(x)]
    a1 = [x for x in qs if x % 3 == 1]
    a0 = [x for x in qs if x % 3 == 0]
    a2 = [x for x in qs if x % 3 == 2]
    check("quiet_below_count: 2 ^ n quiet numbers below 3 ^ n", len(qs) == 2 ** n, n)
    check("quiet_below_count_two_pow: 2 ^ (n - 1) with residue 1", len(a1) == 2 ** (n - 1), (n, len(a1)))
    check("quiet_below_count_two_pow: 2 ^ (n - 1) with residue 0", len(a0) == 2 ** (n - 1), (n, len(a0)))
    check("no quiet number has residue 2", a2 == [], n)
    check("the quiet numbers below 3 ^ n are 3 y and 3 y + 1 with y quiet below 3 ^ (n - 1)",
          sorted([3 * y for y in qs if y < 3 ** (n - 1)] + [3 * y + 1 for y in qs if y < 3 ** (n - 1)]) == qs, n)
    # the binary-string forms
    strings = [[(r >> k) & 1 == 1 for k in range(n)] for r in range(2 ** n)]
    okh = True
    okt = True
    okb = True
    okq = True
    for s in strings:
        r = phi(n, s)
        if quietN(n + 1, r) != True or r >= 3 ** n:
            okq = False
        if hard(r) != (s[0] == True):
            okh = False
        if (r % 3 == 0) != (s[0] == False):
            okt = False
        if bval(s) % 3 != bit(s[0]):
            okb = False
    check("phi n s survives level n (R4B.phi_mem)", okq, n)
    check("hard (phi n s) <-> first bit true (hard_phi_iff)", okh, n)
    check("3 | phi n s <-> first bit false (three_phi_iff)", okt, n)
    check("bval s % 3 = first bit (bval_mod_three)", okb, n)
    if n >= 2:
        check("hard (phi n s) <-> bval s % 3 = 1 (hard_phi_bval)",
              all(hard(phi(n, s)) == (bval(s) % 3 == 1) for s in strings), n)
        check("3 | phi n s <-> bval s % 3 = 0 (three_phi_bval)",
              all((phi(n, s) % 3 == 0) == (bval(s) % 3 == 0) for s in strings), n)
    check("bval s is quiet and below 3 ^ n (R19A.quiet_bval, R4B.bval_lt)",
          all(quiet_number(bval(s)) and bval(s) < 3 ** n for s in strings), n)
    check("the survivors of level n are the classes of the strings; the two halves are the "
          "strings with first bit true / false",
          sorted(phi(n, s) for s in strings if s[0]) == [c for c in range(3 ** n) if quietN(n + 1, c) and hard(c)]
          and sorted(phi(n, s) for s in strings if not s[0]) == [c for c in range(3 ** n) if quietN(n + 1, c) and c % 3 == 0], n)

for name in sorted(NAMES):
    print(f"   {NAMES[name]:7d}  {name}")
print(f"MATCH {MATCH}  MISMATCH {MISMATCH}")
if FIRST:
    for name, info in FIRST.items():
        print("first mismatch:", name, info)
sys.exit(0 if MISMATCH == 0 else 1)
