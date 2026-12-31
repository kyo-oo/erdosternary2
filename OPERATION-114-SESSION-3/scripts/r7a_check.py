#!/usr/bin/env python3
"""r7a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r7a_generator.lean.

Seat r7a (selector rounds): the generator law of the monolith (`pow4_generator_surj`), the shadow
logarithm, the clean words, the shadow structure theorem and the exact shadow count, in the convention
of the lane `d p x = x / 3 ^ p % 3`, `quietN n r` = no digit 2 in columns 0..n-1 of 4 ^ r.

Run with `python3 -I r7a_check.py`.  Everything is computed with exact Python integers.  The residues
`4 ^ r % 3 ^ (L + 1)` are read from `pow (4, r, 3 ^ (L + 1))` (exact modular arithmetic); for L <= 7
they are re-read from the full integer `4 ^ r`.  Every universal theorem of the Lean file is translated
translated one by one and tested on
  * all L <= 10 and all z < 3 ^ L (59049 words at L = 10): the generator law, the shadow logarithm
    (`shadowLog_lt`, `shadowLog_residue`, `shadowLog_spec`, `shadowLog_eq`, `shadowLog_inj`,
    `shadowLog_mod`), the identification `shadowLog_eq_phi` on the clean words and its refuted form on
    the words with a digit 2, the clean list (`cleanList_length`, `cleanList_bound`,
    `cleanList_complete`, `cleanList_nodup`), the shadow structure theorem (`shadow_class_iff`), the
    survivor count (`shadow_count_exact`, `shadowList_mem_iff`, `shadowList_perm_surv`);
  * all classes r < 3 ^ L (L <= 10): `pow4_generator_inj`, `lift_digit_unique` (L <= 6);
  * all Boolean strings of length <= 10: `shadowLog_bval`, `bval_bits_of_clean`;
  * samples for the window laws, the digit helpers and `survivors_are_lived_in`.
The refuted forms recorded in the header of the Lean file are checked as REFUTED.
"""
import random
import sys
import time

T0 = time.time()
LMAX = 10                       # all words and all classes below 3 ^ 10 are checked
random.seed(20261231)

counts = {}
order = []


def check(name, ok):
    if name not in counts:
        counts[name] = [0, 0]
        order.append(name)
    counts[name][0 if ok else 1] += 1


# ---------------------------------------------------------------- the Lean definitions, one by one


def d(p, x):
    """p-th ternary digit, LSB-indexed (spine.d)."""
    return x // 3 ** p % 3


def quietN(n1, r):
    """quiet_tree.quietN: no digit 2 in columns 0..n1-1 of 4 ^ r."""
    return all(d(q, pow(4, r, 3 ** n1)) != 2 for q in range(n1))


def lift(n, r, t):
    """quiet_tree.lift: the lift of r by the digit t at level n."""
    return r + t * 3 ** n


def tOf3(c, a):
    """R7A.tOf3: the unique t < 3 with (c + t) % 3 = a."""
    return (a + 3 - c % 3) % 3


def shadowLog(L, z):
    """R7A.shadowLog: lift of the class of z % 3 ^ L by the digit realising d L z in column L + 1."""
    if L == 0:
        return 0
    rp = shadowLog(L - 1, z % 3 ** (L - 1))
    return lift(L - 1, rp, tOf3(d(L, pow(4, rp, 3 ** (L + 1))), d(L - 1, z)))


def bit(b):
    """R4B.bit."""
    return 1 if b else 0


def tOf(c, b):
    """R4B.tOf."""
    return (3 - c % 3 + bit(b)) % 3


def phi(n, s):
    """R4B.phi (a missing digit is False)."""
    r = 0
    for k in range(n):
        c = d(k + 1, pow(4, r, 3 ** (k + 2)))
        b = s[k] if k < len(s) else False
        r = r + tOf(c, b) * 3 ** k
    return r


def bits(x, n):
    """R4B.bits: low n ternary digits of x as Booleans (a digit 2 is rendered False)."""
    out = []
    for _ in range(n):
        out.append(x % 3 == 1)
        x //= 3
    return out


def bval(s):
    """R4B.bval: value of the digit string, least significant first."""
    v = 0
    for b in reversed(s):
        v = bit(b) + 3 * v
    return v


def cleanList(n):
    """R7A.cleanList."""
    if n == 0:
        return [0]
    c = cleanList(n - 1)
    return [3 * z for z in c] + [3 * z + 1 for z in c]


def is_clean(n, z):
    """No digit 2 in columns 0..n-1."""
    return all(d(q, z) != 2 for q in range(n))


def liftRes(n, r):
    """quiet_tree.liftRes in the lane's order (t = 0, 1, 2, the digit 2 removed)."""
    return [lift(n, r, t) for t in range(3) if d(n + 1, pow(4, lift(n, r, t), 3 ** (n + 2))) != 2]


def surv(n1):
    """quiet_tree.surv (n1) in the lane's order."""
    s = [0]
    for n in range(0, n1 - 1):
        s = [x for r in s for x in liftRes(n, r)]
    return s


def shadowList(L):
    """R7A.shadowList."""
    return [shadowLog(L, z) for z in cleanList(L)]


# ---------------------------------------------------------------- 1. window laws and digit helpers
for _ in range(3000):
    R = random.randrange(3 ** 14)
    B = random.randint(1, 13)
    p = random.randrange(B)
    check("digit_mod_window : d p (R % 3 ^ B) = d p R (p < B)", d(p, R % 3 ** B) == d(p, R))
    check("digit_mod_window at p = B: the reduced digit is 0 (the law needs p < B)", d(B, R % 3 ** B) == 0)
    L = random.randint(0, 11)
    m = random.randrange(3 ** 14)
    M = 3 ** (L + 1)
    check("pow4_mod_window_class : 4 ^ m % 3 ^ (L + 1) = 4 ^ (m % 3 ^ L) % 3 ^ (L + 1)",
          pow(4, m, M) == pow(4, m % 3 ** L, M))
    y = random.randrange(10 ** 9)
    e = random.randrange(3)
    q = random.randint(0, 8)
    check("digit_shift_up (e < 3)", d(q + 1, 3 * y + e) == d(q, y))
    check("REFUTED digit_shift_up without e < 3 (e = 3: d (q+1) (3y + 3) = d q (y + 1))",
          d(q + 1, 3 * y + 3) == d(q, y + 1))
    z = random.randrange(3 ** 12)
    check("digit_one_plus_three : d (q + 1) (1 + 3 z) = d q z", d(q + 1, 1 + 3 * z) == d(q, z))
    L2 = random.randint(0, 10)
    check("one_plus_three_mod", (1 + 3 * z) % 3 ** (L2 + 1) == (1 + 3 * (z % 3 ** L2)) % 3 ** (L2 + 1))
check("REFUTED digit_mod_window without p < B (B = 1, p = 1, R = 5: d 1 (5 % 3) = 0 and d 1 5 = 1)",
      d(1, 5 % 3) == 0 and d(1, 5) == 1)
for c in range(0, 60):
    for a in range(3):
        check("tOf3_lt", tOf3(c, a) < 3)
        check("tOf3_spec (a < 3)", (c + tOf3(c, a)) % 3 == a)
        check("lift_digit_unique: exactly one t < 3 realises a (c + t) % 3 = a",
              sum(1 for t in range(3) if (c + t) % 3 == a) == 1)

# ---------------------------------------------------------------- 2. the generator law, all L <= 10
print("generator law, shadow logarithm, clean words: all L <= %d ..." % LMAX)
for L in range(0, LMAX + 1):
    P = 3 ** L
    M = 3 ** (L + 1)
    residues = {}
    for r in range(P):
        res = pow(4, r, M)
        if L <= 7:
            check("residue read from the full integer 4 ^ r (L <= 7)", res == 4 ** r % M)
        check("pow4_generator_inj (4 ^ r % 3 ^ (L + 1) pairwise distinct on r < 3 ^ L)", res not in residues)
        residues[res] = r
    cl = cleanList(L)
    clset = set(cl)
    check("cleanList_length", len(cl) == 2 ** L)
    check("cleanList_nodup", len(clset) == len(cl))
    check("cleanList_bound", all(z < P and is_clean(L, z) for z in cl))
    check("cleanList_complete", clset == {z for z in range(P) if is_clean(L, z)})
    sl = shadowList(L)
    check("shadowList_length", len(sl) == 2 ** L)
    check("shadowList_nodup", len(set(sl)) == len(sl))
    seen = set()
    for z in range(P):
        r = shadowLog(L, z)
        res = pow(4, r, M)
        # the generator law and its computed witness
        check("pow4_generator_surj : z < 3 ^ L -> exists r < 3 ^ L with 4 ^ r % 3 ^ (L+1) = (1 + 3 z) % 3 ^ (L+1)",
              ((1 + 3 * z) % M) in residues)
        check("shadowLog_lt", r < P)
        check("shadowLog_residue : 4 ^ shadowLog L z % 3 ^ (L+1) = (1 + 3 z) % 3 ^ (L+1)", res == (1 + 3 * z) % M)
        if z < P:
            check("shadowLog_spec : residue = 1 + 3 z (no reduction)", res == 1 + 3 * z)
        check("shadowLog_eq : the class carrying 1 + 3 z is unique and is shadowLog L z",
              r == residues[(1 + 3 * z) % M])
        check("shadowLog_inj", r not in seen)
        seen.add(r)
        check("shadowLog_mod : shadowLog L (z % 3 ^ L) = shadowLog L z", shadowLog(L, z % P) == r)
        # the identification with the lane parametrisation
        p_ = phi(L, bits(z, L))
        if z in clset:
            check("shadowLog_eq_phi (z in cleanList L)", r == p_)
            check("bval_bits_of_clean", bval(bits(z, L)) == z)
            check("shadow_class_iff, backward: a clean word gives a quiet class", quietN(L + 1, r))
        else:
            check("REFUTED shadowLog_eq_phi for every z < 3 ^ L: a word with a digit 2 gives r != phi L (bits z L)",
                  r != p_)
    for r in range(P):
        y = pow(4, r, M)
        carries = y % 3 == 1 and is_clean(L, (y - 1) // 3)
        check("shadow_class_iff : quietN (L + 1) r <-> 4 ^ r carries a clean word", quietN(L + 1, r) == carries)
        check("surv_shadow_iff / shadowList_mem_iff : r in shadowList L <-> quietN (L + 1) r",
              (r in set(sl)) == quietN(L + 1, r))
        if L <= 6:
            for delta in range(3):
                ts = [t for t in range(3) if d(L + 1, pow(4, lift(L, r, t), 3 ** (L + 2))) == delta]
                check("lift_digit_unique: exactly one lift realises the digit delta in column L + 1",
                      len(ts) == 1 and ts[0] < 3)
    sv = surv(L + 1)
    check("shadow_count_exact : 2 ^ L survivors, the shadow list has exactly the survivors",
          len(sv) == 2 ** L and set(sv) == set(sl))
    check("shadowList_perm_surv : same members as surv (L + 1)", set(sv) == set(sl) and len(set(sv)) == len(sv))
    if L <= 4:
        check("shadowList L = surv (L + 1) as ordered lists (holds for L <= 4)", sv == sl)
    else:
        check("REFUTED shadowList L = surv (L + 1) as ordered lists for every L (fails from L = 5)", sv != sl)
    # survivors_are_lived_in
    for r in sv[:300]:
        for k in (0, 1, 2, 7, 12345):
            m = r + k * P
            check("survivors_are_lived_in : m % 3 ^ L = r -> no digit 2 in columns < L + 1 of 4 ^ m",
                  all(d(q, pow(4, m, M)) != 2 for q in range(L + 1)))
            check("survivors_are_lived_in, digits: columns < L + 1 of 4 ^ m are those of 4 ^ r",
                  all(d(q, pow(4, m, M)) == d(q, pow(4, r, M)) for q in range(L + 1)))

# ---------------------------------------------------------------- 3. strings and receipts
for L in range(0, 11):
    for v in range(2 ** L):
        s = [(v >> q) & 1 == 1 for q in range(L)]
        check("shadowLog_bval : shadowLog L (bval s) = phi L s (s.length = L)",
              shadowLog(L, bval(s)) == phi(L, s))
        check("bval s is a clean word below 3 ^ L", bval(s) < 3 ** L and is_clean(L, bval(s)))
check("REFUTED `shadowLog L z = R4B.phi L (R4B.bits z L)` for all z < 3 ^ L: smallest counterexample "
      "L = 1, z = 2 (shadowLog 1 2 = 2, phi 1 (bits 2 1) = 0)",
      shadowLog(1, 2) == 2 and phi(1, bits(2, 1)) == 0 and bits(2, 1) == [False]
      and pow(4, 2, 9) == 7 == (1 + 3 * 2) % 9)
check("no smaller counterexample than (L, z) = (1, 2): the identification holds for (0, 0) and (1, 0), (1, 1)",
      all(shadowLog(L, z) == phi(L, bits(z, L)) for L in range(0, 2) for z in range(3 ** L)
          if (L, z) < (1, 2)))
check("REFUTED `shadowList L = surv (L + 1)` for every L: smallest counterexample L = 5 "
      "(shadowList 5 = [0, 81, 108, 189, 198, 36, ...], surv 6 = [0, 81, 108, 189, 36, 198, ...])",
      shadowList(5)[:6] == [0, 81, 108, 189, 198, 36] and surv(6)[:6] == [0, 81, 108, 189, 36, 198]
      and all(shadowList(L) == surv(L + 1) for L in range(0, 5)))
check("RECEIPT shadow_table_4 (kernel evaluation in the Lean file)",
      shadowList(4) == [0, 27, 36, 63, 12, 39, 48, 75, 1, 28, 10, 37, 4, 31, 13, 40]
      and cleanList(4) == [0, 27, 9, 36, 3, 30, 12, 39, 1, 28, 10, 37, 4, 31, 13, 40])
check("RECEIPT refuted_phi_all_words (kernel evaluation in the Lean file)",
      shadowLog(1, 2) == 2 and phi(1, bits(2, 1)) == 0)
check("RECEIPT refuted_shadowList_eq_surv (kernel evaluation in the Lean file)",
      shadowList(5)[:6] == [0, 81, 108, 189, 198, 36] and surv(6)[:6] == [0, 81, 108, 189, 36, 198])

# ---------------------------------------------------------------- report
print()
print("%-100s %10s %10s" % ("theorem / predicate", "MATCH", "MISMATCH"))
total_m = total_x = 0
for name in order:
    m_, x_ = counts[name]
    total_m += m_
    total_x += x_
    print("%-100s %10d %10d" % (name[:100], m_, x_))
print("%-100s %10d %10d" % ("TOTAL", total_m, total_x))
print("elapsed %.1f s" % (time.time() - T0))
sys.exit(0 if total_x == 0 else 1)
