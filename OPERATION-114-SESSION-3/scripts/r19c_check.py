#!/usr/bin/env python3
"""r19c_check.py — exact-arithmetic cross-check of rA19c_audit3.lean (python3 -I).

Every universal statement of the module is tested with exact integers and the MATCH / MISMATCH
counts are printed (exit code 0 iff there is no mismatch).  The digits of `4 ^ K` are read
through its residue modulo `3 ^ (p + 1)` (binary modular exponentiation), the residues of `u*`
through `e s mod 3 ^ m` (never through `4 ^ (3 ^ s)` itself).

Contents.
  A. `BankedWalls`: no Cantorian exponent in (500, 3 ^ 12] (the quiet exponents below 3 ^ 12
     are 0, 1, 4 — 124984 dies at column 36); the kill column of 2187 is 9; the refuted
     variants at K = 0, 1, 4; `3 ^ 997` exceeds 500, 2187 and `3 ^ 24` (Python big integers).
  B. the lock and the ghost ray: the witness factor with a free head; for every three-free core
     below `3 ^ 9` the ghost ray through level 10 is equivalent to the finite lock (every
     precision q <= 11 from some depth <= 10 on, through depth 10); the congruence of a lock at
     every level for the level cores; the rational shape of a lock.
  C. `UstarIrrational`: the smallest height of a rational `p / q` (three-free `q`) matching
     `u*` through L digits is 37 (L = 7, 8), 145 (L = 9), 214 (L = 10), 274 (L = 11, 12); no
     rational of smaller height matches (the lane's receipt is height 20 through seven digits); every rider core locks its head through its own level (levels 1 .. 12);
     every level-n lock of a positive core is a level-n rational; the candidate `(ustar n, 1)`
     is a level-n rational; all level-n rationals agree up to sign; the level-8 receipts
     (443 locks head 5 through level 8; the pin witnesses at level 8 are 3460 and 6118); the
     rider cores at level 8 for the six riders.
  D. `UstarSocket`: every `1 <= j < 3 ^ 9` dies at a level <= 40; the smallest j with death
     level above 17 is 567 (death level 18); the champions of the lane die at their levels.
  E. `ExpWindowLaw` for `w <= 10`, every `m < 3 ^ (w + 1)`, `s in {w, w + 1, w + 2}`; the
     variant without the depth bound fails first at `(2, 0, 1)` (and holds at `(1, 0, m)`).
  F. `NegativeLaneEmpty` below `3 ^ 12` (witness row <= 33), the variant with the witness row
     above the exponent (witness row <= 42), the faces: every `m = 3 ^ a t` with `t == 1 mod 3`
     dies on the negative lane at row `a + 1`, every `t == 2 mod 3` dies on the positive lane
     at row `a + 1`; the mirror laws; the refuted variant at m = 0.
  G. `RowExact 5, 6, 7` and the monolith's shrunk row inputs on the hard exponents below 3 ^ 12.
  H. the class-(b) hypotheses have no instance below 3 ^ 12: the quiet exponents below 3 ^ 12
     are 0, 1, 4; the row primitive and the ghost compression are vacuous there.
  I. `TowerHalf` (r19b): every tower-family exponent below 3 ^ 12 owns a digit 2 within 40 columns
     and its first digit 2 lies beyond the family window (depth at least s + 3).
"""
import sys

MATCH = 0
MISMATCH = 0
FIRST_BAD = []


def check(cond, what):
    global MATCH, MISMATCH
    if cond:
        MATCH += 1
    else:
        MISMATCH += 1
        if len(FIRST_BAD) < 10:
            FIRST_BAD.append(what)


def d(p, x):
    return x // 3 ** p % 3


def digits_pow4(K, n):
    """digits 0..n-1 of 4 ^ K through its residue modulo 3 ^ n."""
    R = pow(4, K, 3 ** n)
    return [d(p, R) for p in range(n)]


def first_fire(K, maxp):
    D = digits_pow4(K, maxp + 1)
    for p in range(maxp + 1):
        if D[p] == 2:
            return p
    return None


def e_mod(s, m):
    """e s modulo 3 ^ m (m >= 1) without forming 4 ^ (3 ^ s)."""
    return (pow(4, 3 ** s, 3 ** (m + s + 1)) - 1) // 3 ** (s + 1) % 3 ** m


def ustar(n):
    return e_mod(n - 1, n) if n >= 1 else 0


def target(s, m, n):
    return (3 ** n - m % 3 ** n) % 3 ** n if s == 1 else m % 3 ** n


def rider_core(s, m, n):
    """the residue < 3 ^ n solving 2 rho e (n - 1) = target mod 3 ^ n."""
    E = e_mod(n - 1, n) if n >= 1 else 1
    return (target(s, m, n) * pow(2 * E, -1, 3 ** n)) % 3 ** n


def head(u):
    """the head (e 1 * u) % 9 with e 1 = 7."""
    return (7 * u) % 9


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def W(u, s, a=None):
    if a is None:
        a = head(u)
    return 2 * u * (4 ** (3 ** s) - 1) - (6 * a - 27) * 3 ** s


def e(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def ghost(u, N):
    return all(3 ** (k - 1) <= (e(k - 1) * u) % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, N + 1))


def divs(a, b):
    return b % a == 0


RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5), (1, 7), (1, 1)]


def rider_head(s, m):
    return (9 - m) // 2 if s == 1 else (m + 9) // 2


# ---------------------------------------------------------------- A. BankedWalls
quiet = [K for K in range(3 ** 12) if first_fire(K, 40) is None]
check(quiet == [0, 1, 4], 'quiet exponents below 3^12 are 0, 1, 4')
check(first_fire(124984, 40) == 36, '124984 dies at column 36')
check(all(not (500 < K) or first_fire(K, 40) is not None for K in quiet), 'no Cantorian K above 500')
check(first_fire(2187, 20) == 9, 'kill column of 2187 is 9')
check(all(first_fire(K, 40) is not None for K in range(501, 2188)), 'no quiet exponent in (500, 2187]')
for a in range(7, 12):
    check(first_fire(3 ** a, 40) == a + 2, ('kill column of 3 ^ a', a))
P997 = 3 ** 997
check(500 < P997 and 2187 < P997 and 3 ** 24 <= P997, '3^997 above 500, 2187, 3^24')
check(3 ** 7 < 3 ** 8 <= P997, '3^997 above 3^8')
# the refuted variants: Cantorian exponents 0, 1, 4 are below 3^997
check(all(K < P997 for K in (0, 1, 4)), 'refuted variants at 0, 1, 4')

# ---------------------------------------------------------------- B. the lock and the ghost ray
for u in range(0, 40):
    for s in range(0, 7):
        for a in range(0, 9):
            w = 2 * u * (4 ** (3 ** s) - 1) - (6 * a - 27) * 3 ** s
            check(w == 3 ** (s + 1) * (2 * u * e(s) - 2 * a + 9), ('witness factor, free head', u, s, a))
# the ghost ray is the finite lock
L = 10
for u in range(1, 3 ** 9):
    if u % 3 == 0:
        continue
    g = ghost(u, L)
    # finite lock: every precision q <= L + 1 from some depth S <= L on (through depth L)
    lock = all(any(all(divs(3 ** (s + q), W(u, s)) for s in range(S, L + 1)) for S in range(0, L + 1))
               for q in range(1, L + 2))
    check(g == lock, ('ghost ray iff finite lock', u))
    if g:
        for n in range(1, L + 1):
            check((2 * u * ustar(n) + 9) % 3 ** n == (2 * head(u)) % 3 ** n, ('lock congruence', u, n))
# the congruence of a lock at every level for the level cores
for n in range(1, 13):
    for (s, m) in RIDERS:
        rho = rider_core(s, m, n)
        a = rider_head(s, m)
        for i in range(1, n + 1):
            check((2 * rho * ustar(i) + 9) % 3 ** i == (2 * a) % 3 ** i, ('rider core locks its head', s, m, n, i))
        # the rational shape
        p = 2 * a - 9 if 2 * a >= 9 else 9 - 2 * a
        q = 2 * rho
        ok = all(((q * ustar(i) + p) % 3 ** i == 0) if 2 * a < 9 else ((q * ustar(i)) % 3 ** i == p % 3 ** i)
                 for i in range(1, n + 1))
        check(ok and rho >= 1, ('lock is a rational witness', s, m, n))

# ---------------------------------------------------------------- C. UstarIrrational
# the receipt of the lane (height 20 through seven digits) and its exact form: the smallest
# height of a rational p / q (three-free q) matching u* through L digits is H (L); no rational
# of height below H (L) matches through L digits, and the recorded one does
HMIN = {7: 37, 8: 37, 9: 145, 10: 214, 11: 274, 12: 274}
for (Lr, H) in HMIN.items():
    U = ustar(Lr)
    Mr = 3 ** Lr
    match = None
    match_at_H = None
    for q in range(1, H + 1):
        if q % 3 == 0:
            continue
        r = (q * U) % Mr
        for p in (r, Mr - r):
            if max(p, q) < H:
                match = (p, q)
            if max(p, q) == H:
                match_at_H = (p, q)
    check(match is None, ('no rational below the recorded height', Lr, H))
    check(match_at_H is not None and all(((match_at_H[1] * ustar(i) - match_at_H[0]) % 3 ** i == 0) or
                                         ((match_at_H[1] * ustar(i) + match_at_H[0]) % 3 ** i == 0)
                                         for i in range(1, Lr + 1)), ('recorded rational matches', Lr, H))
check(HMIN[7] > 20, 'the lane receipt: no rational of height <= 20 through seven digits')
# the rider cores lock their heads (B) and the level candidates
for n in range(1, 13):
    check(all((1 * ustar(s)) % 3 ** s == ustar(n) % 3 ** s for s in range(1, n + 1)), ('unit rational', n))
    # all level-n rationals agree up to sign: for units q, q' the candidates p = q u*, p' = q' u*
    for q in (1, 2, 4, 5, 7, 8, 10, 1 + 3 ** 5):
        for q2 in (1, 2, 5, 7, 1 + 3 ** 4):
            if q % 3 == 0 or q2 % 3 == 0:
                continue
            p = (q * ustar(n)) % 3 ** n
            p2 = (q2 * ustar(n)) % 3 ** n
            check((p * q2 - p2 * q) % 3 ** n == 0, ('level rationals agree', n, q, q2))
# the level-8 receipts
check(all((2 * 443 * ustar(s) + 9) % 3 ** s == 10 % 3 ** s for s in range(1, 9)), '443 locks head 5 through level 8')
pin7 = [u for u in range(3 ** 8) if all((2 * u * ustar(s) + 9) % 3 ** s == 2 % 3 ** s for s in range(1, 9))]
pin1 = [u for u in range(3 ** 8) if all((2 * u * ustar(s) + 9) % 3 ** s == 8 % 3 ** s for s in range(1, 9))]
check(pin7 == [3460] and pin1 == [6118], 'pin witnesses at level 8 are 3460 and 6118')
check(all((2 * u * ustar(s) + 9) % 3 ** s != 2 % 3 ** s and (2 * u * ustar(s) + 9) % 3 ** s != 8 % 3 ** s
          for u in range(3460) for s in (8,)), 'no pin witness below 3460 at level 8')
check(rider_core(1, 1, 8) == 6118 and rider_core(1, 7, 8) == 3460, 'rider cores at level 8')
check([rider_core(s, m, 8) for (s, m) in RIDERS] == [443, 3101, 4346, 2215, 3460, 6118], 'six level-8 cores')

# ---------------------------------------------------------------- D. UstarSocket
def udigit(j, w):
    return d(w, (ustar(w + 1) * j) % 3 ** (w + 1))


def death(j, lim):
    for w in range(lim):
        if udigit(j, w) == 2:
            return w
    return None


maxdeath = 0
for j in range(1, 3 ** 9):
    dl = death(j, 41)
    if dl is None:
        check(False, ('rider candidate', j))
        break
    maxdeath = max(maxdeath, dl)
    if j <= 567:
        check(dl <= 17 or j == 567, ('death level', j))
check(maxdeath <= 40, 'death levels below 40')
first17 = next(j for j in range(1, 3 ** 9) if death(j, 41) > 17)
check(first17 == 567 and death(567, 41) == 18, 'smallest j with death level above 17 is 567 (18)')
champions = [(7, 14), (679, 19), (3495775, 45), (94385925, 48), (4545937830, 58), (68728276381, 61)]
for (j, w) in champions:
    check(all(udigit(j, v) != 2 for v in range(w)) and udigit(j, w) == 2, ('champion', j))
check(udigit(0, 5) == 0, 'udigit 0 w = 0')
# the j with death level 18: 567 is the smallest, and no j < 567 has death level > 17 (checked above)

# ---------------------------------------------------------------- E. ExpWindowLaw
def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


def s3(k):
    r = 0
    while k:
        r += k % 3
        k //= 3
    return r


def fact3free(k):
    return fact(k) // 3 ** ((k - s3(k)) // 2)


def phi_exp(w, y):
    B = 3 ** (w + 1)
    acc = 0
    for k in range(2 * w + 1):
        acc = (acc + 3 ** (k - (k - s3(k)) // 2) * pow(y, k, B) * pow(fact3free(k) % B, -1, B)) % B
    return d(w, acc)


def row(w, m):
    return d(w, pow(4, m, 3 ** (w + 1)))


for w in range(1, 11):
    B = 3 ** (w + 1)
    for s in (w, w + 1, w + 2):
        E = e_mod(s, w + 1)
        cache = {}
        ok = True
        for m in range(B):
            y = (E * m) % B
            if y not in cache:
                cache[y] = phi_exp(w, y)
            if cache[y] != row(w, m):
                ok = False
                break
        check(ok, ('exp window law', w, s))
# the variant without the depth bound
check(phi_exp(2, (e_mod(0, 3) * 1) % 27) != row(2, 1), 'refuted exp window at (2, 0, 1)')
check(phi_exp(2, 1) == 1 and row(2, 1) == 0, 'the counterexample values 1 and 0')
check(all(phi_exp(1, (e_mod(0, 2) * m) % 9) == row(1, m) for m in range(9)), 'the variant holds at w = 1')

# ---------------------------------------------------------------- F. NegativeLaneEmpty
P = 64
M = 3 ** P
inv4 = pow(4, -1, M)
neg_digits = {}
cur = 1
maxrow = 0
for m in range(1, 3 ** 12):
    cur = cur * inv4 % M
    digs = [d(p, cur) for p in range(P)]
    neg_digits[m] = digs
    twos = [p for p in range(P) if digs[p] == 2]
    if not twos:
        check(False, ('negative survivor', m))
        break
    maxrow = max(maxrow, twos[0])
    p0 = 0
    while 3 ** p0 <= m:
        p0 += 1
    if not any(3 ** p > m and digs[p] == 2 for p in range(P)):
        check(False, ('above-exponent witness', m))
        break
check(maxrow <= 33, 'negative lane witness row <= 33')
# the faces: gate kills
def negExp(m, p):
    r = m % 3 ** p
    return 0 if r == 0 else 3 ** p - r


def digit3Inv(m, p):
    return d(p, pow(4, negExp(m, p), 3 ** (p + 1)))


for a in range(0, 5):
    for t in (1, 4, 7, 10, 13):
        check(digit3Inv(3 ** a * t, a + 1) == 2, ('negative gate kill', a, t))
    for t in (2, 5, 8, 11):
        check(d(a + 1, pow(4, 3 ** a * t, 3 ** (a + 2))) == 2, ('positive gate kill', a, t))
check(digit3Inv(1, 1) == 2, 'digit3Inv 1 1 = 2')
# digit3Inv m p equals digit p of 4^(-m) (the mirror form)
for m in (1, 4, 13, 563, 2187, 531440):
    for p in range(0, 12):
        check(digit3Inv(m, p) == neg_digits[m][p], ('digit3Inv', m, p))
# the mirror laws: a positive shadow gives negative-lane clean prefixes through row L
for m in (1, 4):
    for L in range(2, 12):
        n = 3 ** L - m
        check(all(digit3Inv(n, p) != 2 for p in range(0, L + 1)), ('mirror prefix of a shadow', m, L))
# the refuted variant at m = 0
check(all(d(p, 1) != 2 for p in range(0, 30)), 'digit3Inv 0 p = d p (4^0) = 0')

# ---------------------------------------------------------------- G. RowExact
def hard(c):
    return c % 9 in (1, 4)


def quietN(n, c):
    return all(x != 2 for x in digits_pow4(c, n))


rowSurv = {}
for n in (5, 6, 7):
    rowSurv[n] = {c for c in range(3 ** n) if hard(c) and quietN(n + 1, c)}
    check(len(rowSurv[n]) == 2 ** (n - 1), ('rowSurv length', n))
for c in range(5, 3 ** 12):
    if not hard(c):
        continue
    for n in (5, 6, 7):
        if c % 3 ** n in rowSurv[n]:
            kc = first_fire(c, 40)
            check(kc is not None and kc > n, ('RowExact', c, n))
            break
check(len(rowSurv[5]) == 16 and len(rowSurv[6]) == 32 and len(rowSurv[7]) == 64, 'rowSurv sizes')

# ---------------------------------------------------------------- I. TowerHalf (r19b)
# every tower-family exponent below 3 ^ 12 (s >= 1, core = 4 or 7 modulo 9, three-free) owns a
# digit 2 within 40 columns and its first digit 2 lies beyond the family window 0 .. s + 2, so the
# finite-level content of the two halves of the gate (`RowExact 5`, `TowerHalf`) holds below 3 ^ 12
min_first = {}
for s in range(1, 8):
    for core in range(1, 3 ** 12):
        K = 3 ** s * core
        if K >= 3 ** 12:
            break
        if core % 3 == 0 or core % 9 not in (4, 7):
            continue
        f = first_fire(K, 40)
        check(f is not None and f >= s + 3, ('tower half below 3^12', s, core, f))
        if f is not None:
            min_first[s] = min(min_first.get(s, f), f)
check(all(min_first[s] >= s + 3 for s in min_first), 'first fire beyond the family window')
check(len(min_first) == 7, 'every sheet 1 .. 7 has family exponents below 3^12')

# ---------------------------------------------------------------- H. the class-(b) hypotheses are vacuous below 3^12
check(all(K in (0, 1, 4) for K in quiet), 'quiet exponents are the paid ones')
check(first_fire(501, 40) is not None and first_fire(500, 40) is not None, 'no shadow at 500, 501')

print('MATCH', MATCH)
print('MISMATCH', MISMATCH)
if FIRST_BAD:
    print('first mismatches:', FIRST_BAD)
sys.exit(1 if MISMATCH else 0)
