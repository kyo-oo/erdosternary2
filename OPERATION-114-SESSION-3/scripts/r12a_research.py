#!/usr/bin/env python3
"""r12a_research.py — research seat r12a: the Happy cells of 4 ^ K and the obstruction language.

Exact integer arithmetic (python3 -I; about 10 minutes).  Digit convention of the lane:
d p x = x / 3 ^ p % 3 (LSB-indexed).  Objects of rA10a_climb.lean:
  carry4 N p = (4 * (N % 3 ^ p)) / 3 ^ p          the carry of 4 * N at column p
  HappyCell C d : d = 2 and (C = 0 or C = 3)
  Climb         : every K >= 8 owns a column p >= 3 with HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))
  ClimbOfEven   : EvenLoud -> Climb  (open; EvenLoud : every K >= 8 owns a digit 2)

Parts.
  1. The carry automaton (states 0..3, digits 0..2) and the language of "no Happy cell": the
     transition table, the number of accepted strings of length n from every state, the growth
     rate (the largest root of x ^ 3 - 2 x ^ 2 - 2 x + 2), and the block form of the language
     above a non-Happy digit 2 ("02" or {0,1} * "12" between consecutive digit 2, then a tail of
     digits 0 and 1), verified by exhaustive enumeration up to length 12; the entry carry at
     column 3 of 4 ^ K by the class of K modulo 9.
  2. The powers of 4 against the language: for every K < 3 ^ 16 the first Happy column fh >= 3
     (no power lies in the language); the delay fh - q below 3 ^ 12, the exit patterns and the
     position of the first digit 2 of 4 ^ (K + 1) relative to that of 4 ^ K.
  3. Structural candidates on all K < 3 ^ 14:  T1 two digit-2 columns at distance >= 2 with a
     zero between;  T2 the last digit 2 is Happy;  T3 the digit 2 of the largest column is
     Happy;  T4 the leading digit 2 is Happy;  S1 adjacent digit 2;  S2 a digit 2 preceded by a
     zero which is not preceded by a digit 2;  S4 the first digit 2 is Happy exactly when the
     digit below it is 0;  S5 the exponent family 3 ^ j * (10 + 27 w), 3 ^ j * (13 + 27 w).
     The top of 4 ^ K is read from the fractional part of K * log_3 (4) with 90 decimal digits
     (checked against the exact expansion on K < 3000; every decision within 10 ^ -30 of a
     rounding boundary is recomputed with the exact expansion).
  4. Linked pairs (4 ^ K, 4 ^ (K + 1)): shared digit-2 columns, the first-two law, and the law
     that a digit 2 of 4 ^ (K + 1) lying below the first digit 2 of 4 ^ K is never Happy.
  5. Receipts for the Lean file: the Happy columns of 4 ^ K for 8 <= K <= 60 and the first Happy
     column (>= 3) of 4 ^ K for 8 <= K < 200.
"""

import sys
from collections import Counter

LIM12 = 3 ** 12           # 531441
LIM14 = 3 ** 14           # 4782969


# ------------------------------------------------------------------ helpers
def step(c, a):
    """the carry after the digit a is read from the carry c"""
    return (c + 4 * a) // 3


def lang(c, l):
    """the obstruction language: no Happy cell when l is read from the carry c"""
    for a in l:
        if a == 2 and (c == 0 or c == 3):
            return False
        c = step(c, a)
    return True


def window(K, B):
    """digits d 0 .. d (B-1) of 4 ^ K, the carries of 4 * 4 ^ K in the columns 0..B-1, the carry into column B"""
    N = pow(4, K, 3 ** B)
    dg = []
    for _ in range(B):
        dg.append(N % 3)
        N //= 3
    cs = []
    c = 0
    for a in dg:
        cs.append(c)
        c = (4 * a + c) // 3
    return dg, cs, c


def happy(dg, cs, p):
    return dg[p] == 2 and cs[p] in (0, 3)


def full_digits(N):
    out = []
    while N:
        out.append(N % 3)
        N //= 3
    return out


def carries(dg):
    c = 0
    out = []
    for a in dg:
        out.append(c)
        c = (4 * a + c) // 3
    return out


def ternary(N):
    s = ""
    while N:
        s = str(N % 3) + s
        N //= 3
    return s


def first_two(dg, start=0):
    for p in range(start, len(dg)):
        if dg[p] == 2:
            return p
    return None


def first_happy(dg, cs, start=3):
    for p in range(start, len(dg)):
        if happy(dg, cs, p):
            return p
    return None


print("=" * 78, flush=True)
print("1. THE CARRY AUTOMATON AND THE OBSTRUCTION LANGUAGE")
print("=" * 78, flush=True)
print("transition table: (carry, digit) -> next carry;  H = the cell (carry, digit) is Happy")
for c in range(4):
    print(f"  carry {c}: " + "   ".join(f"digit {a} -> {step(c, a)}{'H' if (a == 2 and c in (0, 3)) else ' '}"
                                      for a in range(3)))
print("  a Happy cell is a digit 2 read from the carry 0 or the carry 3; the language removes")
print("  exactly the two transitions (0, 2) and (3, 2).")

NMAX = 40
f = {c: [1] for c in range(4)}
for n in range(1, NMAX + 1):
    for c in range(4):
        f[c].append(sum(f[step(c, a)][n - 1] for a in range(3) if not (a == 2 and c in (0, 3))))
print("  accepted strings of length n (of 3 ^ n) from carry c:")
for c in range(4):
    print(f"    c = {c}: " + ", ".join(f"{f[c][n]}" for n in range(0, 13)))
# growth rate: largest root of x^3 - 2x^2 - 2x + 2 (Newton iteration)
x = 2.5
for _ in range(60):
    x = x - (x ** 3 - 2 * x ** 2 - 2 * x + 2) / (3 * x ** 2 - 4 * x - 2)
print(f"  growth rate: the largest root of x ^ 3 - 2 x ^ 2 - 2 x + 2 is {x:.6f}")
print("  f_3(n) / (root ^ n) for n = 10, 20, 30, 40: "
      + ", ".join(f"{f[3][n] / x ** n:.4f}" for n in (10, 20, 30, 40)))
print("  the characteristic polynomial of the transition matrix is (t - 1)(t ^ 3 - 2 t ^ 2 - 2 t + 2);")
print("  the share of accepted strings decays like ({:.4f} / 3) ^ n = {:.4f} ^ n.".format(x, x / 3))
print("  P(random string of length n after a non-Happy digit 2 is accepted), n = 5, 10, 20, 40: "
      + ", ".join(f"{f[3][n] / 3 ** n:.2e}" for n in (5, 10, 20, 40)))


def in_block_form(l):
    """l = blocks * tail, blocks in {"02"} or {0,1}*"12", tail in {0,1}*"""
    i = 0
    n = len(l)
    while i < n:
        j = i
        while j < n and l[j] != 2:
            j += 1
        if j == n:
            return all(a in (0, 1) for a in l[i:])
        block = l[i:j + 1]
        if block == [0, 2] or (len(block) >= 2 and block[-2] == 1 and all(a in (0, 1) for a in block[:-1])):
            i = j + 1
        else:
            return False
    return True


ok = True
total = 0
for n in range(0, 13):
    for m in range(3 ** n):
        l = []
        m2 = m
        for _ in range(n):
            l.append(m2 % 3)
            m2 //= 3
        total += 1
        if lang(3, l) != in_block_form(l):
            ok = False
            print("  MISMATCH", l)
print(f"  block form above a non-Happy digit 2 (carry 3): Lang = ('02' | {{0,1}}*'12')* {{0,1}}*  "
      f"verified on {total} strings: {'OK' if ok else 'FAILED'}")

print("  the classes K mod 9 and the entry carry at column 3 of 4 ^ K (digits d 1, d 2):")
for r in range(9):
    dg, cs, _ = window(r, 4)
    print(f"    K = {r} (mod 9): (d 1, d 2) = ({dg[1]}, {dg[2]}), entry carry at column 3 = {cs[3]}")

# ------------------------------------------------------------------ 2. powers
print(flush=True)
print("=" * 78, flush=True)
print("2. THE POWERS OF 4 AGAINST THE LANGUAGE")
print("=" * 78, flush=True)
B = 13
bad_res = []               # residues K mod 3 ^ 12 with no Happy cell in columns 3..12
x4 = 1                     # 4 ^ K mod 3 ^ 13
for K in range(LIM12):
    dg = []
    m = x4
    for _ in range(B):
        dg.append(m % 3)
        m //= 3
    cs = []
    c = 0
    for a in dg:
        cs.append(c)
        c = (4 * a + c) // 3
    if first_happy(dg, cs) is None:
        bad_res.append((K, c))
    x4 = 4 * x4 % 3 ** B
print(f"residues K mod 3 ^ 12 with no Happy cell in columns 3..12: {len(bad_res)} of {LIM12}", flush=True)

# lifts: K = r + 3 ^ 12 * t < 3 ^ 16, scanned from column 13 up to column 102
B2 = 13 + 90
MODB2 = 3 ** B2
failures = []
max_fh = (0, None)
max_q = (0, None)
for (r, c13) in bad_res:
    for t in range(81):
        K = r + LIM12 * t
        N = pow(4, K, MODB2)
        dg = []
        for _ in range(B2):
            dg.append(N % 3)
            N //= 3
        cs = []
        c = 0
        for a in dg:
            cs.append(c)
            c = (4 * a + c) // 3
        assert c13 == cs[13]
        fh = first_happy(dg, cs)
        q = first_two(dg)
        if fh is None:
            failures.append(K)
        elif fh > max_fh[0]:
            max_fh = (fh, K)
        if q is not None and q > max_q[0]:
            max_q = (q, K)
print(f"lifts checked to 3 ^ 16: {81 * len(bad_res)};  K < 3 ^ 16 with no Happy cell in columns 3..{B2 - 1}: {failures}")
print(f"largest first digit-2 column below 3 ^ 16: {max_q[0]} (K = {max_q[1]});  largest first Happy column: {max_fh[0]} (K = {max_fh[1]})")

# statistics below 3 ^ 12 with a wide window
BW = 110
delay = Counter()
low_delay = Counter()
patterns = Counter()
first_happy_count = 0
non_happy_first = 0
for K in range(LIM12):
    if K < 8:
        continue
    dg, cs, _ = window(K, BW)
    q = first_two(dg)
    if q is None:
        continue
    fh = first_happy(dg, cs)
    assert fh is not None
    if q >= 3:
        if happy(dg, cs, q):
            first_happy_count += 1
        else:
            non_happy_first += 1
            delay[fh - q] += 1
            patterns["".join(str(a) for a in dg[q:fh + 1])] += 1
    else:
        low_delay[(q, fh - q)] += 1
print(f"K < 3 ^ 12 with first digit 2 at column >= 3: first cell Happy {first_happy_count}, not Happy {non_happy_first}")
print("delay (first Happy column minus first digit-2 column) for the non-Happy first cells:")
print("  " + ", ".join(f"{d}:{n}" for d, n in sorted(delay.items())))
print("  ratio of successive classes (delay 4..24): "
      + ", ".join(f"{delay[d + 1] / delay[d]:.3f}" for d in range(4, 24)))
print("  (the random-model ratio is {:.4f}; the delay 2 never occurs: the patterns '2 0 2' and '2 1 2' are in the obstruction language)".format(x / 3))
print("exit patterns (digits from the first digit 2 to the first Happy cell), most frequent:")
for p, n in patterns.most_common(8):
    print(f"    {p}: {n}")
print("first 2 at column <= 2 (K >= 8), delay classes (q, fh - q) with at least 1000 cases: "
      + ", ".join(f"{k}:{v}" for k, v in sorted(low_delay.items()) if v >= 1000))

# ------------------------------------------------------------------ 3. structural candidates
print(flush=True)
print("=" * 78, flush=True)
print("3. STRUCTURAL CANDIDATES (all K < 3 ^ 14)")
print("=" * 78, flush=True)


def pairs_T1(dg, cs, colmin):
    """two non-Happy digit-2 columns >= colmin at distance >= 2 with a zero digit between"""
    twos = [p for p, a in enumerate(dg) if a == 2 and p >= colmin and not happy(dg, cs, p)]
    for i in range(len(twos)):
        for j in range(i + 1, len(twos)):
            if twos[j] - twos[i] >= 2 and any(dg[p] == 0 for p in range(twos[i] + 1, twos[j])):
                return (twos[i], twos[j])
    return None


first_T1 = None
first_T1_any = None
count_T1 = 0
for K in range(1, LIM12):
    dg, cs, _ = window(K, 100)
    pr = pairs_T1(dg, cs, 3)
    if pr is not None:
        count_T1 += 1
        if first_T1 is None and K >= 8:
            first_T1 = (K, pr)
    if first_T1_any is None:
        pr0 = pairs_T1(dg, cs, 0)
        if pr0 is not None:
            first_T1_any = (K, pr0)
print("T1 'between two digit-2 columns at distance >= 2 with a zero between one is Happy': REFUTED")
print(f"   smallest counterexample (columns >= 3, K >= 8): K = {first_T1[0]}, columns {first_T1[1]}, "
      f"4 ^ K = {ternary(4 ** first_T1[0])} subscript 3")
print(f"   smallest counterexample (any columns, K >= 1): K = {first_T1_any[0]}, columns {first_T1_any[1]}, "
      f"4 ^ K = {ternary(4 ** first_T1_any[0])} subscript 3")
print(f"   K < 3 ^ 12 with such a pair in columns >= 3: {count_T1} of {LIM12 - 1}")

# T2, T3, T4: the top of the power for every K < 3 ^ 14
from decimal import Decimal, getcontext
getcontext().prec = 90
ALPHA = Decimal(4).ln() / Decimal(3).ln()
EPS = Decimal(10) ** -30


def top_walk(K, steps):
    """(L, digits of the columns L - steps..L, carries into them) or None when a boundary is too close"""
    xa = Decimal(K) * ALPHA
    L = int(xa)
    frac = xa - L
    if frac < EPS or frac > 1 - EPS:
        return None
    y0 = Decimal(3) ** frac
    dL = int(y0)
    f = y0 - dL                    # fractional part of 4 ^ K / 3 ^ L
    if f < EPS or f > 1 - EPS:
        return None
    dg = {L: dL}
    cs = {}
    for p in range(L, L - steps - 1, -1):
        v = 4 * f
        if abs(v - round(v)) < EPS:
            return None
        cs[p] = int(v)
        if p == 0:
            break
        w = 3 * f
        if abs(w - round(w)) < EPS:
            return None
        dg[p - 1] = int(w)
        f = w - int(w)
        if f < EPS or f > 1 - EPS:
            return None
    return L, dg, cs


def exact_top(K, steps):
    dgf = full_digits(4 ** K)
    csf = carries(dgf)
    L = len(dgf) - 1
    return L, {p: dgf[p] for p in range(max(0, L - steps), L + 1)}, {p: csf[p] for p in range(max(0, L - steps), L + 1)}


def top_data(K, steps=60):
    r = top_walk(K, steps)
    if r is None:
        return exact_top(K, steps), True
    return r, False


for K in range(1, 3000):
    (L, dg, cs), _ = top_data(K, 20)
    Le, dge, cse = exact_top(K, 20)
    assert L == Le and all(dg[p] == dge[p] for p in dge) and all(cs[p] == cse[p] for p in cse), K
print("decimal top-digit method verified against the exact expansion on 1 <= K < 3000")

first_T2 = None
first_T2_K8 = None
first_T4 = None
first_T4_K8 = None
first_second_highest = None
count_T2 = 0
count_T2_K8 = 0
fallbacks = 0
for K in range(1, LIM14):
    (L, dg, cs), fb = top_data(K)
    fallbacks += fb
    twos = [p for p in sorted(dg, reverse=True) if dg[p] == 2]
    if not twos:
        continue                  # 4 ^ K has no digit 2 at all (K = 1, 2, 4)
    h = twos[0]
    if not happy(dg, cs, h):
        count_T2 += 1
        if first_T2 is None:
            first_T2 = K
        if K >= 8:
            count_T2_K8 += 1
            if first_T2_K8 is None:
                first_T2_K8 = K
            if len(twos) >= 2 and not happy(dg, cs, twos[1]) and first_second_highest is None:
                first_second_highest = K
    if dg[L] == 2 and not happy(dg, cs, L):
        if first_T4 is None:
            first_T4 = K
        if first_T4_K8 is None and K >= 8:
            first_T4_K8 = K
print(f"exact recomputations (boundaries too close): {fallbacks}")
print("T2/T3 'the last digit 2 (the digit 2 of the largest column) is Happy': REFUTED")
print(f"   smallest counterexample K = {first_T2} (4 ^ K = {ternary(4 ** first_T2)} subscript 3);  "
      f"smallest with K >= 8: K = {first_T2_K8} (4 ^ K = {ternary(4 ** first_T2_K8)} subscript 3)")
print(f"   counterexamples among 1 <= K < 3 ^ 14: {count_T2};  among 8 <= K < 3 ^ 14: {count_T2_K8}")
print(f"T4 'the leading digit 2 is Happy': REFUTED; smallest counterexample K = {first_T4} "
      f"(4 ^ K = {ternary(4 ** first_T4)} subscript 3), smallest with K >= 8: K = {first_T4_K8}")
print(f"   'among the last two digit 2 one is Happy': smallest counterexample with K >= 8: K = {first_second_highest}")

# survivors S1, S2, S4 on all K < 3 ^ 12
bad = Counter()
for K in range(LIM12):
    dg, cs, _ = window(K, 60)
    for p in range(2, 59):
        if dg[p] == 2:
            if dg[p + 1] == 2 and not (happy(dg, cs, p) or happy(dg, cs, p + 1)):
                bad["S1 adjacent"] += 1
            if dg[p - 1] == 0 and dg[p - 2] != 2 and not happy(dg, cs, p):
                bad["S2 zero below"] += 1
    q = first_two(dg)
    if q is not None and 1 <= q < 59 and happy(dg, cs, q) != (dg[q - 1] == 0):
        bad["S4 first two"] += 1
print("survivors, violations on all K < 3 ^ 12 (window of 60 columns):", dict(bad) if bad else "none")
print("  S1 two adjacent digit 2: one of the two cells is Happy")
print("  S2 a digit 2 preceded by a zero which is not preceded by a digit 2: the cell is Happy")
print("  S4 the first digit 2 is Happy exactly when the digit below it is 0")

# S5: exponent family, all j >= 2 with 3 ^ j * (13 + 27 w) < 3 ^ 14
bad5 = 0
n5 = 0
for j in range(2, 14):
    for b in (10, 13):
        w = 0
        while 3 ** j * (b + 27 * w) < LIM14:
            K = 3 ** j * (b + 27 * w)
            dg, cs, _ = window(K, j + 5)
            n5 += 1
            if not (dg[j + 3] == 2 and happy(dg, cs, j + 3)):
                bad5 += 1
            w += 1
print(f"S5 exponent family K = 3 ^ j * (10 + 27 w) or 3 ^ j * (13 + 27 w), j >= 2: digit 2 Happy in column j + 3 "
      f"on {n5} exponents < 3 ^ 14: {'OK' if bad5 == 0 else str(bad5) + ' VIOLATIONS'}")

# ------------------------------------------------------------------ 4. linked pairs
print(flush=True)
print("=" * 78, flush=True)
print("4. LINKED PAIRS (4 ^ K, 4 ^ (K + 1))")
print("=" * 78, flush=True)
viol = Counter()
cases = Counter()
for K in range(LIM12):
    dg, cs, _ = window(K, 60)
    dg1, cs1, _ = window(K + 1, 60)
    q = first_two(dg)
    q1 = first_two(dg1)
    if q is None or q1 is None:
        continue
    for p in range(60):
        if (dg[p] == 2 and dg1[p] == 2) != happy(dg, cs, p):
            viol["shared digit 2 = Happy cell"] += 1
    if q >= 1 and (dg1[q] == 2) != (dg[q - 1] == 0):
        viol["first digit 2 shared iff zero below"] += 1
    if q1 < q:
        cases["K + 1 killed below q"] += 1
        if happy(dg1, cs1, q1):
            viol["first digit 2 of 4 ^ (K + 1) below q is never Happy"] += 1
    elif q1 == q:
        cases["same first column"] += 1
    else:
        cases["K + 1 quiet below q"] += 1
print("violations on all K < 3 ^ 12:", dict(viol) if viol else "none")
print("position of the first digit 2 of 4 ^ (K + 1) relative to q (first digit 2 of 4 ^ K):", dict(cases))

# ------------------------------------------------------------------ 5. receipts
print(flush=True)
print("=" * 78, flush=True)
print("5. RECEIPTS")
print("=" * 78, flush=True)
rows = []
for K in range(8, 61):
    dg = full_digits(4 ** K)
    cs = carries(dg)
    hp = [p for p in range(len(dg)) if happy(dg, cs, p)]
    rows.append((K, hp))
    print(f"  K = {K}: {len(dg)} digits, Happy columns {hp}")
fh_table = {}
for K in range(8, 200):
    dg, cs, _ = window(K, 64)
    fh_table[K] = first_happy(dg, cs)
print("first Happy column (>= 3) of 4 ^ K, 8 <= K < 200:")
print("  " + ", ".join(f"{K}:{fh_table[K]}" for K in range(8, 200)))
print("  max first Happy column:", max(fh_table.values()))
print("Lean literal, Happy columns 8..60:")
print("  " + " ".join(f"| {K} => [{', '.join(map(str, hp))}]" for K, hp in rows))
print("Lean literal, first Happy column 8..199:")
print("  " + " ".join(f"| {K} => {fh_table[K]}" for K in range(8, 200)))
sys.exit(0)
