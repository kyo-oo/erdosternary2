#!/usr/bin/env python3
"""
r20a_check.py -- exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA20a_crown3.lean
(seat r20a: the third crown -- the equivalences, the stronger hypotheses, the refuted statements, the
open consequences, the portrait of a shadow and the remaining proposition).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The digits of the powers
4 ^ K are read through modular arithmetic (`pow(4, K, 3 ** (p + 1)) // 3 ** p % 3`), never by forming
4 ^ K; every statement of the ledger is evaluated on all K < 3 ^ 12 and the refuted statements are
evaluated at their smallest counterexamples.

The Lean definitions are mirrored exactly:
  d p x               = x / 3 ^ p % 3                                           (spine.lean)
  quiet x             : no ternary digit of x equals 2                          (every module)
  Shadow m            : quiet (4 ^ m)                                           (R4D.Shadow)
  quietN n r          : no digit 2 in the columns 0..n-1 of 4 ^ r               (quiet_tree.lean)
  noTernaryTwo x      : the recursive test of r1d_statement.lean (quiet x <-> true)
  c (K)               : the least column of 4 ^ K carrying the digit 2 (none when quiet)
  D x                 : the number of ternary digits of x (D 0 = 0)              (R4A.D)
  v2 x                : the 2-adic valuation (v2 0 = 0)                          (R8A.v2)
  carry4 N p          : 4 * (N % 3 ^ p) / 3 ^ p                                  (R10A.carry4)
  HappyCell C d       : d = 2 and (C = 0 or C = 3)                              (R10A.HappyCell)
  cleanQuot m         : (4 ^ m - 1) / 3                                          (R9A)
  level n             : the classes c < 3 ** n with quietN (n + 1) c; K in surv (n + 1) <-> quietN (n + 1) K
  e s                 = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)                        (spine.lean), read modulo 3 ^ m
  omegaCutWord s c    = e s * (1 + 4 ^ (3 ^ s) + ... + 4 ^ ((c - 1) 3 ^ s)) = (4 ^ (3 ^ s c) - 1) / 3 ^ (s + 1)
  dustTest k c        : (e (k - 1) * c) % 3 ** k < 2 * 3 ** (k - 1)              (R17D)
  DustAt m c          : the dust tests at the levels 3..m                        (R17D)
  DustCertificate K   : K = 3 ^ s * core, 3 |/ core, the family clause, and a cut word that never fires
  hard c              : c % 9 in (1, 4)                                          (R17B)
  rowSurv n           : the hard classes below 3 ** n with quietN (n + 1); level 5 is the sixteen-class list
  RowExact n          : every c >= 5, hard, with c % 3 ** n in rowSurv n, owns a digit 2 beyond column n
  TowerHalf           : every 3 ^ s * core (s >= 1, 3 |/ core, core % 9 in (4, 7)) owns a digit 2
  Lam L               = e (L - 1) % 3 ** L;  the pins: 2 Lam L * core + 7 = 0 or + 1 = 0 [MOD 3 ** L]
  stairRow s          = 3 s + 2 + s % 2;  FirstFireAt N p: the first digit 2 of N sits in column p
  StaircaseLaw        : a core pinned at level 2 s + 3 fires first at stairRow s
  rider core (s, m', n): the rho < 3 ** n with 2 rho e (n - 1) = +m' (s = 0) resp. -m' (s = 1) [MOD 3 ** n]
  Thin s m' u         : u = rider core (s, m', n) [MOD 3 ** n] at every level n
  GhostRay u / lock   : 2 u e (n) + 9 = 2 a [MOD 3 ** (n + 1)] at every level n, a = 7 u % 9 the head
                        (the lock of the worldtrace: 3 ^ (s + q) | W u s for every precision q from some depth)
  udigit j w          = d w ((ustar (w + 1) * j) % 3 ** (w + 1)),  ustar s = e (s - 1) % 3 ** s
  UstarSocket         : every j >= 1 owns a level w with udigit j w = 2
  negExp m p          = 3 ** p - m % 3 ** p (m % 3 ** p != 0), else 0;  digit3Inv m p = d p (4 ^ negExp m p)

Checks (each line prints MATCH / MISMATCH counts; everything on ALL K < 3 ^ 12 unless stated):
  0. the shadows below 3 ^ 12 are exactly 0, 1, 4 (the gate on the range).
  1. THE EQUIVALENCES on the range: every statement of `ledger_equivalent_3` restricted to the range
     holds exactly because the gate holds on the range (the selectors and the lanes have no
     instance; the forms with unbounded quantifiers -- the tail, the remaining content, the u*
     socket, the one-lane form, the two-family forms, the crown object -- are evaluated through
     their finite mirrors).
  2. THE STRONGER HYPOTHESES on the range: the kill bound, the window f = id, the ratio law (quiet
     numbers below 3 ^ 16), the climb, the verbatim tower primitive with the row half, the staircase
     law, the Mahler input (no lock below 3 ^ 12 through level 13), the ghost-ray hypotheses, the
     u* socket, the thin-core hypotheses; and the vacuous ones (the compressions, the bridge).
  3. THE REFUTED STATEMENTS at their smallest counterexamples (every item of `ledger_refuted_3`).
  4. THE OPEN CONSEQUENCES on the range: no adjacent shadows, the exact row primitive at the levels
     5..12, the row primitives of R15A, the tower half, the two halves, the vacuous consequences,
     and the open converse of the climb.
  5. THE PORTRAIT: the new conjuncts on the paid shadows 1 and 4 (the portrait needs m >= 5, no
     such shadow is known) and their ingredients on all K < 3 ^ 12 (the split into the two families,
     the row lattice, the sheet-one word, the dust certificate, the adjacent ones, the loud 2 ^ m,
     the window-clean dust, the three-free core, the negative lane, the kill-column tree law, the
     lowest bound).

  6. THE MERGED MODULES: the kernel base 3 ^ 13 (the shadows below 3 ^ 13 are exactly 0, 1, 4; the
     kill bound and the kill column 36 below the base; no adjacent quiet pairs below the base), the
     positive face of the gate on the range, the refuted forms of the third audit at their
     counterexamples, and the relations of the third audit that the range can see.

Usage: python3 -I r20a_check.py [--fast]      (--fast: all K < 3 ^ 10; the kernel base at 3 ^ 11)
"""
import functools
import sys
import time
from collections import Counter

FAST = '--fast' in sys.argv
L = 10 if FAST else 12               # every K < 3 ^ L
N = 3 ** L
W = 64                              # columns of 4 ^ K read from the residue modulo 3 ^ W
E_QUIET = 16                        # the ratio law on every quiet x < 3 ^ E_QUIET
SOCKET_LEVEL = 64                   # the death level cap of the u* socket
GHOST_LEVEL = 60                    # the lock congruence is read through this level (no ghost ray below 3 ^ 12)
DUST_DEPTH = 48                     # the cut word of the certificate is read through this depth
SHADOWS = (0, 1, 4)
ROW5 = [1, 4, 10, 13, 28, 31, 37, 40, 82, 94, 109, 121, 166, 172, 193, 199]
RIDERS = [(0, 1), (0, 7), (1, 5), (0, 5), (1, 7), (1, 1)]
TWOADIC_COUNTEREXAMPLE = 711830699769856
TWOADIC_EIGHT_COUNTEREXAMPLE = 667799382246031360
MATCH = Counter()
MISMATCH = Counter()
FIRST_BAD = {}


def check(name, ok, info=None):
    if ok:
        MATCH[name] += 1
    else:
        MISMATCH[name] += 1
        if name not in FIRST_BAD:
            FIRST_BAD[name] = info
    return ok


# ---------------------------------------------------------------- the mirrors
def d(p, x):
    return x // 3 ** p % 3


def digit(K, p):
    """Column p of 4 ^ K through modular arithmetic."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def ternary(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def digit_count(x):
    return len(ternary(x))


def v2(n):
    return (n & -n).bit_length() - 1 if n else 0


def v3(n):
    v = 0
    while n and n % 3 == 0:
        n //= 3
        v += 1
    return v


def exact_quiet(x):
    return 2 not in ternary(x)


def no_ternary_two(x):
    """R1D.noTernaryTwo, verbatim."""
    if x == 0:
        return True
    if x % 3 == 2:
        return False
    return no_ternary_two(x // 3)


def rows(m, R=W):
    """Rows 0 .. R - 1 of 4 ^ m, from the residue modulo 3 ^ R (exact)."""
    x = pow(4, m, 3 ** R)
    return [x // 3 ** p % 3 for p in range(R)]


def first_two(dg):
    for p, v in enumerate(dg):
        if v == 2:
            return p
    return None


def quietN(n, r):
    return all(digit(r, q) != 2 for q in range(n))


def hard(c):
    return c % 9 == 1 or c % 9 == 4


def carry4_prefix(dg, p):
    """carry4 N p = 4 * (N % 3 ^ p) / 3 ^ p from the rows of N below p."""
    return 4 * sum(dg[i] * 3 ** i for i in range(p)) // 3 ** p


def happy(dg, p):
    return dg[p] == 2 and carry4_prefix(dg, p) in (0, 3)


@functools.lru_cache(maxsize=None)
def e_mod(s, m):
    """e s modulo 3 ^ m (m >= 1), without forming 4 ^ (3 ^ s)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % 3 ** m


def cut_res(s, c, m):
    """omegaCutWord s c modulo 3 ^ m (m >= 1)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s * c, M) - 1) // 3 ** (s + 1)) % 3 ** m


def cut_digits(s, c, n):
    """Digits 0..n-1 of omegaCutWord s c."""
    w = cut_res(s, c, n)
    return [w // 3 ** i % 3 for i in range(n)]


def dust_test(k, c):
    return (e_mod(k - 1, k) * c) % 3 ** k < 2 * 3 ** (k - 1)


def dust_at(m, c):
    return all(dust_test(k, c) for k in range(3, m + 1))


def max_dust(c, cap=DUST_DEPTH):
    """The largest m with DustAt m c (at least 2)."""
    m = 2
    while m < cap and dust_test(m + 1, c):
        m += 1
    return m


def never_fires(s, c, imax=DUST_DEPTH):
    """omegaCutWord s c % 3 ^ (i + 1) < 2 * 3 ^ i for every i < imax."""
    w = cut_res(s, c, imax)
    return all(w % 3 ** (i + 1) < 2 * 3 ** i for i in range(imax))


def certificate(K):
    """R17D.DustCertificate K, read through DUST_DEPTH columns of the cut word."""
    if K == 0:
        return False
    s = v3(K)
    c = K // 3 ** s
    fam = c % 9 == 4 or (s == 0 and c % 9 == 1) or (s >= 1 and c % 9 == 7)
    return fam and never_fires(s, c)


def family(c):
    return c % 9 == 4 or c % 9 == 7


def window_dodge(s, c):
    return all(dust_test(k, c) for k in range(3, s + 2))


def first_fire(K, bound=60):
    for p in range(bound):
        if digit(K, p) == 2:
            return p
    return None


def lam(L):
    return e_mod(L - 1, L)


def stair_row(s):
    return 3 * s + 2 + s % 2


def pin(core, mp, L):
    return (2 * lam(L) * core + mp) % 3 ** L == 0


def e_mod_level(n):
    return e_mod(n - 1, n)


def target(s, mp, n):
    return (3 ** n - mp % 3 ** n) % 3 ** n if s == 1 else mp % 3 ** n


def rider_core(s, mp, n):
    """The rho < 3 ** n solving 2 rho e (n - 1) = target mod 3 ** n."""
    if n == 0:
        return 0
    mod = 3 ** n
    return target(s, mp, n) * pow(2 * e_mod_level(n) % mod, -1, mod) % mod


def level_ok(s, mp, n, u):
    return (2 * (u % 3 ** n) * e_mod_level(n)) % 3 ** n == target(s, mp, n)


def thin_through(s, mp, u, levels):
    return all(level_ok(s, mp, n, u) for n in range(1, levels + 1))


def covered_all(m):
    """Every covered anchor (c, k, j) of m (R11A.CoveredAnchor)."""
    out = []
    for c in (0, 1, 4):
        if m < c:
            continue
        k = v3(m - c)
        if k < (0 if c == 0 else 1 if c == 1 else 5):
            continue
        j = (m - c) // 3 ** k
        if j % 3 == 0:
            continue
        out.append((c, k, j))
    return out


def ustar(s):
    return e_mod(s - 1, s) if s >= 1 else 0


def udigit(j, w):
    return d(w, (ustar(w + 1) * j) % 3 ** (w + 1))


def death_level(j, cap=SOCKET_LEVEL):
    for w in range(cap):
        if udigit(j, w) == 2:
            return w
    return None


def ghost_congr(u, a, n):
    """2 u e (n) + 9 = 2 a [MOD 3 ^ (n + 1)]."""
    return (2 * u * e_mod(n, n + 1) + 9 - 2 * a) % 3 ** (n + 1) == 0


def lock_through(u, a, nmax):
    return all(ghost_congr(u, a, n) for n in range(0, nmax + 1))


def window_dodge_ghost(u, smax=6):
    """R18C.WindowDodge u through sheet smax."""
    return all(cut_res(s, u, s + 3) < 2 * 3 ** (s + 1) for s in range(1, smax + 1))


def neg_exp(m, p):
    r = m % 3 ** p
    return 0 if r == 0 else 3 ** p - r


def digit3_inv(m, p):
    return digit(neg_exp(m, p), p)


def no_ternary_two_rows(dg):
    """noTernaryTwo of the number with the given rows, through the rows."""
    return 2 not in dg


# ---------------------------------------------------------------- sanity of the mirrors
assert [ustar(s) for s in range(5)] == [0, 1, 7, 16, 16]
assert [e_mod(s, 6) for s in range(4)] == [(4 ** (3 ** s) - 1) // 3 ** (s + 1) % 729 for s in range(4)]
for s in range(0, 3):
    for c in range(0, 20):
        direct = ((4 ** (3 ** s) - 1) // 3 ** (s + 1)) * sum((4 ** (3 ** s)) ** i for i in range(c))
        for m in (3, 6):
            assert cut_res(s, c, m) == direct % 3 ** m, (s, c, m)
        for j in range(0, 5):
            assert d(s + 1 + j, 4 ** (3 ** s * c)) == d(j, direct)
assert digit_count(TWOADIC_COUNTEREXAMPLE) == 32 and v2(TWOADIC_COUNTEREXAMPLE) == 35
assert digit_count(TWOADIC_EIGHT_COUNTEREXAMPLE) == 38 and v2(TWOADIC_EIGHT_COUNTEREXAMPLE) == 47
assert ROW5 == sorted(r for r in range(243) if hard(r) and quietN(6, r))
for x in range(0, 200):
    assert no_ternary_two(x) == exact_quiet(x)
print(f'r20a_check.py: FAST = {FAST}; every K < 3 ^ {L} = {N}; quiet x < 3 ^ {E_QUIET}; '
      f'socket levels < {SOCKET_LEVEL}; ghost congruence through level {GHOST_LEVEL}')

# ==============================================================================================
t0 = time.time()
DIG = {}
KC = {}
for K in range(N + 1):
    dg = rows(K)
    DIG[K] = dg
    KC[K] = first_two(dg)
candidates = sorted(K for K in range(N) if KC[K] is None)
for K in candidates:
    check(f'candidate {K}: the exact integer 4 ^ {K} is quiet ({digit_count(4 ** K)} ternary digits)',
          exact_quiet(4 ** K))
check(f'0. the shadows below 3 ^ {L} are exactly 0, 1, 4 (exact integers)', candidates == list(SHADOWS),
      candidates)
SH = set(candidates)
gate_range = all(KC[K] is not None for K in range(5, N))
check(f'0. the gate on the range: every 5 <= K < 3 ^ {L} has a digit 2 in 4 ^ K (below column {W})',
      gate_range)
check('0. the kill column of every loud 4 ^ K is the least column with the digit 2',
      all(DIG[K][KC[K]] == 2 and 2 not in DIG[K][:KC[K]] for K in range(N) if KC[K] is not None))
print(f'=== 0. {N} exponents read; shadows {candidates}  ({time.time() - t0:.1f} s)')

# ==============================================================================================
print(f'=== 1. the equivalences on all K < 3 ^ {L}')
t0 = time.time()
# the monolith's statement and the quiet-number form: every 2 ^ n with 9 <= n and 2 ^ n < 3 ^ L
erds = quiet2 = True
for n in range(9, 64):
    if 2 ** n < N:
        erds = erds and not no_ternary_two(2 ** n)
        quiet2 = quiet2 and not exact_quiet(2 ** n)
check(f'ErdosTernary2 on the range: noTernaryTwo (2 ^ n) = false for 9 <= n with 2 ^ n < 3 ^ {L}', erds)
check(f'quiet-number form on the range: 2 ^ n is not quiet for 9 <= n with 2 ^ n < 3 ^ {L}', quiet2)
# the tree gate: no 5 <= K < 3 ^ L lies in level 2 K (K < 3 ^ (2 K - 1) for every K >= 5)
tree_ok = True
for K in range(5, N):
    # K lies in level 2 K when K < 3 ^ (2 K - 1) and quietN (2 K) K; the size condition holds for
    # every 5 <= K < 3 ^ L (3 ^ 9 > 6 and 2 K - 1 >= 13 > L for K >= 7), so only the rows count
    if quietN(2 * K, K) != (KC[K] is None):
        tree_ok = False
check(f'TreeGate on the range: no 5 <= K < 3 ^ {L} lies in level 2 K (K < 3 ^ (2 K - 1) holds on the '
      'range; quietN (2 K) K <-> quiet (4 ^ K))', tree_ok)
# the tail, the sockets, the clean-word equation, the even statement, the remaining content
check(f'TailF on the range: every 500 < K < 3 ^ {L} has a digit 2 (TailF holds whatever OmegaTail says)',
      all(KC[K] is not None for K in range(501, N)))
check('R6A.ustar_socket on the range: every datum with 5 <= c + 3 ^ k * j < 3 ^ L has a digit 2',
      gate_range)
check('R16C.ustar_socket on the range: every 1 <= j < 3 ^ L dies at a level < the cap',
      all(death_level(j) is not None for j in range(1, N)))
max_death = max((death_level(j), j) for j in range(1, N))
check('the death level of j = 567 is 18 (the receipt of the audit of round 19)', death_level(567) == 18,
      death_level(567))
bad_cq = None
for m in range(5, N):
    r = pow(4, m, 3 ** W)
    z = (r - 1) // 3
    cq = [z // 3 ** q % 3 for q in range(W - 1)]
    if not (2 in cq and cq == DIG[m][1:]) and bad_cq is None:
        bad_cq = m
check(f'clean-word equation on the range: every 5 <= m < 3 ^ {L} has a dirty column in cleanQuot m '
      '(column q of cleanQuot m is column q + 1 of 4 ^ m)', bad_cq is None, bad_cq)
check('the three selectors on the range: no quiet exponent 5 <= m < 3 ^ L, so no instance',
      all(K not in SH for K in range(5, N)))
faces0 = all(3 * v not in SH for v in range(1, N // 3 + 1) if 3 * v < N)
faces1 = all(3 * v + 1 not in SH for v in range(2, N // 3 + 1) if 3 * v + 1 < N and v != 4)
faces1b = all(3 * v + 1 not in SH for v in range(2, N // 3 + 1) if 3 * v + 1 < N)
check(f'face h0 on the range: 4 ^ (3 v) is loud for 1 <= v, 3 v < 3 ^ {L}', faces0)
check(f'face h1 on the range (v != 4): 4 ^ (3 v + 1) is loud for 2 <= v, 3 v + 1 < 3 ^ {L}', faces1)
check(f'face h1 on the range without the exclusion: 4 ^ (3 v + 1) is loud for 2 <= v, 3 v + 1 < 3 ^ {L}',
      faces1b)
# the lanes: no instance of the two citation lanes below 3 ^ L (every covered core fails level L + 3)
LANE_LEVEL = L + 3
level8 = set(r for r in range(2187) if 2 not in DIG[r][:8])
six_instances = pinned_instances = anchors = 0
for m in range(N):
    cov = covered_all(m)
    kern = m % 2187 not in level8
    six = (not kern) and any(thin_through(*rdr, j * 4 ** c, LANE_LEVEL)
                             for (c, k, j) in cov for rdr in RIDERS[:4])
    pinned = (not kern) and not six and any(thin_through(*rdr, j * 4 ** c, LANE_LEVEL)
                                            for (c, k, j) in cov for rdr in RIDERS[4:])
    anchors += len(cov)
    six_instances += six
    pinned_instances += pinned
check(f'the two citation lanes have no instance below 3 ^ {L} (every covered core fails level {LANE_LEVEL})',
      six_instances == 0 and pinned_instances == 0, (six_instances, pinned_instances))
check('the three lanes and the two remaining lanes hold on the range: every 5 <= m < 3 ^ L is loud',
      gate_range)
check(f'EvenLoud on the range: every 8 <= K < 3 ^ {L} has a digit 2',
      all(KC[K] is not None for K in range(8, N)))
check(f'RemainingContent on the range: every 5 <= m < 3 ^ {L} is not eternally shadowed', gate_range)
floor_ok = True
for K in range(8, N):
    if no_ternary_two_rows(DIG[K]) != (KC[K] is None):
        floor_ok = False
check(f'floor identity on the range: noTernaryTwo (4 ^ K) = false for 8 <= K < 3 ^ {L} '
      '(quiet 4 ^ K <-> the rows carry no digit 2)', floor_ok)
certs = [K for K in range(N) if certificate(K)]
check(f'one-lane form on the range: the exponents < 3 ^ {L} carrying a dust certificate are exactly the '
      f'shadows 1 and 4 (the shadow 0 has none: 1 <= K)', certs == [1, 4], certs[:10])
check('the certificate is the quiet power: DustCertificate K <-> 1 <= K and quiet (4 ^ K) (K < 3 ^ L)',
      set(certs) == {K for K in SH if K >= 1})
# the family decomposition on the range
ROW = {5: list(ROW5)}
for n in range(5, L):
    nxt = []
    for r in ROW[n]:
        for t in (0, 1, 2):
            x = r + t * 3 ** n
            if digit(x, n + 1) != 2:
                nxt.append(x)
    ROW[n + 1] = sorted(nxt)
check('the row lattice has 2 ^ (n - 1) classes at the levels 5..' + str(L),
      all(len(ROW[n]) == 2 ** (n - 1) for n in range(5, L + 1)))
row_exact = True
for n in range(5, L + 1):
    rs = set(ROW[n])
    for c in range(5, N):
        if hard(c) and c % 3 ** n in rs and not (KC[c] is None or KC[c] >= n + 1):
            row_exact = False
check(f'RowExact n on the range for every 5 <= n <= {L}: every hard 5 <= c < 3 ^ {L} whose class '
      f'modulo 3 ^ n survives level n owns a digit 2 beyond column n', row_exact)
tower_ok = True
tower_count = 0
for K in range(N):
    s = v3(K)
    core = K // 3 ** s
    if s >= 1 and core % 3 != 0 and family(core):
        tower_count += 1
        if KC[K] is None:
            tower_ok = False
check(f'TowerHalf on the range: every tower-family exponent < 3 ^ {L} ({tower_count} of them) owns a digit 2',
      tower_ok)
check('the hard half on the range: every hard 5 <= c < 3 ^ L owns a digit 2', gate_range)
check('the sheet-one half on the range: every 3 * u with 1 <= 3 * u < 3 ^ L owns a digit 2',
      all(KC[3 * u] is not None for u in range(1, N // 3)))
check('the set forms on the range: the shadows and the Cantorian powers below 3 ^ L are exactly 0, 1, 4',
      candidates == [0, 1, 4] and all((no_ternary_two_rows(DIG[K][1:]) ) == (K in SH) for K in range(N)))
check('the existential digit form and the universal non-shadow statement on the range', gate_range)
check('MahlerCrown on the range: no Cantorian exponent 8 <= K < 3 ^ L, every 8 <= K < 3 ^ L fires, the act, '
      'the tail and the full statement hold on the range',
      all(KC[K] is not None for K in range(8, N)) and erds)
print(f'    covered anchors below 3 ^ {L}: {anchors}; citation-lane instances: {six_instances} + '
      f'{pinned_instances}; largest death level {max_death}; certificates {certs}  ({time.time() - t0:.1f} s)')

# ==============================================================================================
print(f'=== 2. the stronger hypotheses on all K < 3 ^ {L}')
t0 = time.time()
best_kb = (-10 ** 9, None)
best_id = (-10 ** 9, None)
equal_kb = []
happy_fail = []
max_happy = (0, None)
for K in range(N):
    DK = digit_count(K)
    bound = 3 * DK + 3
    c = KC[K]
    if 5 <= K:
        check(f'KillBound5 on the range: c (K) <= 3 D K + 3 for 5 <= K < 3 ^ {L}',
              c is not None and c <= bound, (K, c, bound))
        check(f'WindowId on the range: c (K) <= K for 5 <= K < 3 ^ {L}', c is not None and c <= K, (K, c))
        if c is not None and c - bound > best_kb[0]:
            best_kb = (c - bound, K)
        if c is not None and c - bound == 0:
            equal_kb.append(K)
        if c is not None and c - K > best_id[0]:
            best_id = (c - K, K)
    if K >= 1 and not (c is not None and c <= bound):
        check(f'REFUTED R4A.KillBound (from K = 1) fails at K = 1 and K = 4 only (below 3 ^ {L})',
              K in (1, 4), K)
    dg = DIG[K]
    hp = None
    for p in range(3, W):
        if happy(dg, p):
            hp = p
            break
    if hp is None and K >= 8:
        wide = rows(K, 100)
        for p in range(3, 100):
            if happy(wide, p):
                hp = p
                break
    if K >= 8:
        check(f'Climb on the range: a Happy cell at a column >= 3 (8 <= K < 3 ^ {L}, columns < 100)',
              hp is not None, K)
        if hp is not None and hp > max_happy[0]:
            max_happy = (hp, K)
    if 5 <= K < 8 and hp is None:
        happy_fail.append(K)
check('REFUTED climb from K = 5 fails exactly at K = 5, 6, 7', happy_fail == [5, 6, 7], happy_fail)
check('ClimbOfEven on the range: EvenLoud -> Climb (both hold on the range)',
      all(KC[K] is not None for K in range(8, N)))
# the ratio law on the quiet numbers below 3 ^ E_QUIET
pow3s = [3 ** i for i in range(E_QUIET)]
ratio_ok = law_ok = True
count_q = 0
for mask in range(1, 1 << E_QUIET):
    mm, x, i = mask, 0, 0
    while mm:
        if mm & 1:
            x += pow3s[i]
        mm >>= 1
        i += 1
    count_q += 1
    if 3 * v2(x) > 4 * i:
        ratio_ok = False
    if v2(x) > i + 2:
        law_ok = False
check(f'TwoadicRatio on the range: 3 v2 x <= 4 D x for every quiet 1 <= x < 3 ^ {E_QUIET} ({count_q} numbers)',
      ratio_ok)
check(f'TwoadicLaw receipt: v2 x <= D x + 2 for every quiet 1 <= x < 3 ^ {E_QUIET} (the law fails above)', law_ok)
# the verbatim tower primitive with the row half on the range
towers = dodges = 0
verbatim_ok = True
for K in range(N):
    s = v3(K)
    core = K // 3 ** s
    if s >= 1 and core % 3 != 0 and family(core):
        towers += 1
        if window_dodge(s, core):
            dodges += 1
            w = cut_res(s, core, s + 2 + W)
            if not any(w % 3 ** (i + 1) >= 2 * 3 ** i for i in range(s + 2, s + 2 + W)):
                verbatim_ok = False
check(f'verbatim tower primitive on the range: every dodging tower < 3 ^ {L} ({dodges} of {towers}) fires its '
      f'cut word beyond depth s + 1', verbatim_ok)
check('the verbatim tower primitive with RowExact 5 gives the gate on the range (both hold on the range)',
      verbatim_ok and row_exact)
# the staircase law on the range
stair_ok = True
stair_count = 0
for s in range(3, L):
    Lv = 2 * s + 3
    if Lv > L:
        break
    for core in range(1, 3 ** (L - s)):
        if core % 3 == 0:
            continue
        if pin(core, 7, Lv) or pin(core, 1, Lv):
            stair_count += 1
            K = 3 ** s * core
            if first_fire(K) != stair_row(s):
                stair_ok = False
check(f'StaircaseLaw on the range: every pinned member 3 ^ s * core < 3 ^ {L} ({stair_count}) fires first at '
      'stairRow s (s with 2 s + 3 <= L)', stair_ok)
check('ResidualGhostCompression and NoNaturalPin-pair on the range: no shadow above 500 below 3 ^ L, so the '
      'compression has no instance', all(K not in SH for K in range(501, N)))
# the natural pins: no u < 3 ^ L is thin for a pin (the rider cores at levels L and L + 1 differ modulo 3 ^ L)
PIN_LEVEL = 60
pins_ok = True
bad_pin = None
for (s, mp) in RIDERS[4:]:
    rc = rider_core(s, mp, L)
    if all(rider_core(s, mp, n) == rc for n in range(L + 1, PIN_LEVEL + 1)):
        pins_ok = False
        bad_pin = (s, mp)
check(f'NoNaturalPin on the range: no u < 3 ^ {L} is thin for a pin (a thin u would be the pin core at every '
      f'level >= {L}; the pin cores change above level {L}, through level {PIN_LEVEL})', pins_ok, bad_pin)
# the thin cores: the same for the six riders
thin_ok = True
bad_thin = None
for (s, mp) in RIDERS:
    rc = rider_core(s, mp, L)
    if all(rider_core(s, mp, n) == rc for n in range(L + 1, PIN_LEVEL + 1)):
        thin_ok = False
        bad_thin = (s, mp)
check(f'NoThinCore on the range: no u < 3 ^ {L} is thin for one of the six riders (the rider cores change above '
      f'level {L}, through level {PIN_LEVEL})', thin_ok, bad_thin)
# the Mahler input: no lock below 3 ^ L through level GHOST_LEVEL
ghosts = []
deep_ghosts = []
for u in range(1, N):
    if u % 3 == 0:
        continue
    a = (7 * u) % 9
    if lock_through(u, a, 13):
        # a finite-level ghost ray (a rider core): it must leave the congruence at some level <= GHOST_LEVEL
        lvl = 13
        while lvl < GHOST_LEVEL and ghost_congr(u, a, lvl + 1):
            lvl += 1
        deep_ghosts.append((u, lvl))
    if lock_through(u, a, GHOST_LEVEL):
        ghosts.append(u)
deep_ghosts.sort(key=lambda t: -t[1])
check(f'MahlerSharp on the range: no admissible (a, u) with u < 3 ^ {L} carries the lock congruence through '
      f'level {GHOST_LEVEL} (the head a = 7 u % 9 is forced; no ghost ray below 3 ^ {L}); the finite-level '
      f'ghost rays below 3 ^ {L} (the rider cores) leave it at a finite level, the deepest {deep_ghosts[:3]}',
      ghosts == [], ghosts[:5])
check('other heads fail the lock congruence at level 1 (2 u e 1 + 9 = 2 a [MOD 9] forces a = 7 u % 9)',
      all(not lock_through(u, a, 1) for u in range(1, 200) if u % 3 != 0 for a in (1, 2, 4, 5, 7, 8)
          if a != (7 * u) % 9))
check('the ghost-ray hypotheses of R18C on the range: no ghost ray below 3 ^ L, so both have no instance '
      'on the range', ghosts == [])
print(f'    KillBound5: largest c (K) - (3 D K + 3) = {best_kb[0]} at K = {best_kb[1]}, equality at {equal_kb}; '
      f'WindowId: largest c (K) - K = {best_id[0]} at K = {best_id[1]}; Climb: largest first Happy column '
      f'{max_happy}  ({time.time() - t0:.1f} s)')

# ==============================================================================================
print('=== 3. the refuted statements at their smallest counterexamples')
x = TWOADIC_COUNTEREXAMPLE
check('REFUTED TwoadicLaw: x = 711830699769856 is quiet, D x = 32, v2 x = 35 > 32 + 2',
      exact_quiet(x) and digit_count(x) == 32 and v2(x) == 35 and x % 2 ** 35 == 0 and (x >> 35) % 2 == 1)
x8 = TWOADIC_EIGHT_COUNTEREXAMPLE
check('REFUTED linear law with the constant 8: x = 667799382246031360 is quiet, D x = 38, v2 x = 47 > 38 + 8',
      exact_quiet(x8) and digit_count(x8) == 38 and v2(x8) == 47)
check('REFUTED R4A.KillBound at K = 1: D 1 = 1, the bound is 6, and 4 ^ 1 = 4 = 11₃ has no digit 2',
      digit_count(1) == 1 and 3 * 1 + 3 == 6 and exact_quiet(4))
check('REFUTED R4A.KillBound at K = 4: 4 ^ 4 = 256 = 100111₃ has no digit 2', exact_quiet(256))
dg7 = ternary(4 ** 7)
check('REFUTED climb from K = 5 at K = 7: 4 ^ 7 = 2111102111₃ owns no Happy cell at a column >= 3',
      not any(happy(dg7, p) for p in range(3, len(dg7))) and [p for p in range(len(dg7)) if happy(dg7, p)] == [])
check('REFUTED face from v = 0: 4 ^ (3 * 0) = 1 is quiet', exact_quiet(1))
check('REFUTED face from v = 1: 4 ^ (3 * 1 + 1) = 4 ^ 4 = 256 is quiet', exact_quiet(256))
check('REFUTED RowExact with the bound 1 <= c at c = 1: hard, 1 % 243 = 1 in rowSurv 5, and 4 ^ 1 has no digit 2',
      hard(1) and 1 in ROW5 and exact_quiet(4))
check('REFUTED one-lane dichotomy without positivity at K = 0: 4 ^ 0 = 1 has no digit 2 and no certificate',
      exact_quiet(1) and not certificate(0))
check('REFUTED "the certificate implies the dust" at the core 4: the certificate of 4 holds and the level-4 dust '
      'test of 4 fails', certificate(4) and dust_at(3, 4) and not dust_test(4, 4))
check('REFUTED "the dust implies the certificate" at the core 7: DustAt 13 7 holds and 4 ^ 7 has digit 2 in '
      'column 2', dust_at(13, 7) and digit(7, 2) == 2 and not certificate(7))
check('REFUTED dictionary with the offsets 3 <= j <= m at (s, m, core) = (2, 3, 1): DustAt 3 1 and digit 6 of '
      '4 ^ 9 is 2', dust_at(3, 1) and d(2 + 1 + 3, 4 ** (3 ** 2 * 1)) == 2)
check('REFUTED dictionary without the window bound at (s, m, core) = (1, 3, 2): DustAt 3 2 and digit 4 of '
      '4 ^ (3 ^ 1 * 2) is 2', dust_at(3, 2) and d(1 + 1 + 2, 4 ** (3 ** 1 * 2)) == 2)
lit = [c for c in range(9) if c % 3 == 1 and all(digit(3 * c, q) != 2 for q in range(3))]
check(f'REFUTED literal tower count at (s, n) = (1, 2): the classes {lit} pass and 2 ^ (2 - 1) = 2',
      len(lit) == 3 and 2 ** (2 - 1) == 2)
check('REFUTED literal two-children law: no child 4, 13, 22 of the core 4 dies at digit 3 of 4 ^ (3 * child); '
      'every child 1, 10, 19 of the core 1 dies there',
      all(digit(3 * (4 + j * 9), 3) != 2 for j in range(3))
      and all(digit(3 * (1 + j * 9), 3) == 2 for j in range(3)))
# R18D: the window law of the descent engine at H = 0 and the extension at (K, H, r) = (6, 1, 4)


def window_row_two(K, H):
    lhs = d(H + 2, 4 ** K)
    r = K % 3 ** H
    q = K // 3 ** H
    rhs = (d(H + 2, 4 ** r) + ((q * ((4 ** (3 ** H) - 1) // 3 ** (H + 1)) * 4 ** r) // 3) % 3
           + (d(H + 1, 4 ** r) + q) // 3) % 3
    return lhs, rhs


lhs, rhs = window_row_two(2, 0)
check(f'REFUTED window_row_two at H = 0: (K, H) = (2, 0) reads {lhs} on the left and {rhs} on the right',
      lhs != rhs, (lhs, rhs))
lhs = d(4, 4 ** 6)
rhs = d(4, 4 ** (6 % 3) + 3 ** 2 * ((6 // 3) * 1 * 4 ** (6 % 3)))
check(f'REFUTED window extension at (K, H, r) = (6, 1, 4): row 4 of 4 ^ 6 is {lhs}, the extended window reads {rhs}',
      lhs != rhs, (lhs, rhs))
lhs = d(1 + 4, 4 ** (3 + 3 ** 2 * 1))
rhs = d(2, 4 ** 3 * 1 * ((4 ** (3 ** 2) - 1) // 3 ** 3))
check(f'REFUTED pair-read formula without the roof at (T, u, j) = (3, 1, 1): the left side reads {lhs}, the right {rhs}',
      lhs != rhs, (lhs, rhs))
check('REFUTED fire family as the class u = 1 [3] at (u, j) = (10, 4): row 8 of 4 ^ (4 + 3 ^ 5 * 10) is not 2',
      10 % 3 == 1 and digit(4 + 3 ** 5 * 10, 8) != 2)
check('REFUTED cube law at x = 10: quiet, 10 ^ 3 = 1000 = 1101001₃ quiet, 10 is no power of 3',
      exact_quiet(10) and exact_quiet(1000) and all(10 != 3 ** a for a in range(10)))


def pairs(x, y, p):
    return sum(1 for i in range(p + 1) if d(i, x) == 1 and d(p - i, y) == 1)


check('REFUTED product law as an equivalence at (x, y) = (253, 271): quiet factors, quiet product, three pairs '
      'in column 5', exact_quiet(253) and exact_quiet(271) and exact_quiet(253 * 271)
      and pairs(253, 271, 5) == 3 and d(5, 253 * 271) == 0)
check('REFUTED digit 2 at a column with two pairs at (x, y, p) = (31, 37, 3): three pairs, digit 0 there, '
      'the digit 2 in column 4', pairs(31, 37, 3) == 3 and d(3, 31 * 37) == 0 and d(4, 31 * 37) == 2)
check('REFUTED quiet (2 x) <-> x = 0 without quiet x at x = 2: 2 * 2 = 4 = 11₃ is quiet', exact_quiet(4))
check('REFUTED square law without quiet x at x = 2: 2 * 2 = 4 is quiet and 2 is no power of 3',
      exact_quiet(4) and all(2 != 3 ** a for a in range(5)))
check('REFUTED sum law without quiet y at (x, y) = (0, 2): 0 + 2 is loud although no column has the digit 1 in '
      'both summands', not exact_quiet(2) and not any(d(p, 0) == 1 and d(p, 2) == 1 for p in range(3)))
check('REFUTED square root without K = 0 at K = 0: 4 ^ 0 and 2 ^ 0 are quiet', exact_quiet(1))
check('REFUTED "a family core in the dust has a quiet sheet power" at (s, core) = (1, 7): DustAt 14 7, the '
      'sheet-1 power quiet in its digits 0..3, digit 2 in position 4',
      dust_at(14, 7) and all(digit(21, p) != 2 for p in range(4)) and digit(21, 4) == 2)
check('REFUTED "the family dust is empty below 3 ^ 9": DustAt 12 7 and DustAt 3 4',
      dust_at(12, 7) and dust_at(3, 4) and 7 < 3 ** 9 and 4 < 3 ** 9)
check('REFUTED scaled level at (n, u) = (4, 1): quietN 4 1 and column 3 of 4 ^ 3 is the digit 2',
      quietN(4, 1) and digit(3, 3) == 2)
check('REFUTED tower identification at (n, u) = (4, 7): TowerSurv 3 7 and column 4 of 4 ^ 21 is the digit 2; '
      'at (n, u) = (4, 13): quietN 5 39 and not TowerSurv 3 13',
      all(dust_test(k, 7) for k in range(2, 4)) and digit(21, 4) == 2
      and quietN(5, 39) and not all(dust_test(k, 13) for k in range(2, 4)))
check('REFUTED sheet-one family without 1 <= u at u = 0: 4 ^ 0 = 1 has no digit 2', exact_quiet(1))
check('REFUTED hard family without 5 <= c at c = 1: hard and 4 ^ 1 = 4 has no digit 2', hard(1) and exact_quiet(4))

# ==============================================================================================
print(f'=== 4. the open consequences on all K < 3 ^ {L}')
t0 = time.time()
pairs_quiet = [K for K in range(1, N) if KC[K] is None and KC[K + 1] is None]
check(f'NoAdjacentShadows on the range: no 1 <= K < 3 ^ {L} with quiet (4 ^ K) and quiet (4 ^ (K + 1)) '
      f'(the only adjacent quiet pair below 3 ^ {L} is (0, 1): {KC[0] is None and KC[1] is None})',
      pairs_quiet == [] and KC[0] is None and KC[1] is None, pairs_quiet[:5])
check('ResidualGhostCompression on the range: no instance (no shadow above 500 below 3 ^ L)',
      all(KC[K] is not None for K in range(501, N)))
row_prim = True
for core in range(501, N):
    if core % 3 != 0 and (core % 9 == 1 or core % 9 == 4):
        w = cut_res(0, core, W)
        if not any(w % 3 ** (j + 1) >= 2 * 3 ** j for j in range(W - 1)):
            row_prim = False
check(f'tailF_row_primitive on the range: every three-free 500 < core < 3 ^ {L} with core % 9 in {{1, 4}} has a '
      'top-third fire in its cut word (a digit 2 from column 1 of 4 ^ core)', row_prim)
MONO729 = set(ROW[6] + [361, 604])
MONO2187 = set(ROW[7] + [361, 604, 1819, 2062])
mono_ok = True
for core in range(501, N):
    if core % 3 != 0 and (core % 729 in MONO729 or core % 2187 in MONO2187):
        if not any(cut_res(0, core, W) % 3 ** (j + 1) >= 2 * 3 ** j for j in range(W - 1)):
            mono_ok = False
check('the monolith shrunk row inputs on the range: every three-free 500 < core < 3 ^ L in a monolith class '
      'modulo 729 or 2187 fires in its cut word (the dead classes 361, 604, 1819, 2062 fire at column 5)',
      mono_ok and all(digit(c, 5) == 2 for c in (361, 604, 1819, 2062)))
check(f'TowerHalf on the range (consequence): every tower-family exponent < 3 ^ {L} owns a digit 2', tower_ok)
check('BankedWalls, ShadowCoreRides and ScaledCompression on the range: no Cantorian exponent above 500 below '
      '3 ^ L, so all three hold vacuously', all(KC[K] is not None for K in range(501, N)))
check('the open converse of the climb on the range: the gate holds on the range, so ClimbOfEven OR Gate holds; '
      'ClimbOfEven itself holds on the range (EvenLoud -> Climb, both true)', gate_range)
print(f'    ({time.time() - t0:.1f} s)')

# ==============================================================================================
print('=== 5. the portrait of a shadow')
# 5a. the new conjuncts on the paid shadows 1 and 4 (m >= 5 is needed by the theorem; no such shadow exists)
for m in (1, 4):
    check(f'shadow {m}: hard or a multiple of 3', hard(m) or m % 3 == 0)
    check(f'shadow {m}: the class m % 3 ^ n lies in the exact row lattice at every level 5 <= n <= {L}',
          all(m % 3 ** n in ROW[n] for n in range(5, L + 1)))
    check(f'shadow {m}: the dust certificate', certificate(m))
    check(f'shadow {m}: m + 1 is a shadow exactly when 4 ^ m has no two adjacent digits 1 '
          '(4 ^ m has adjacent ones, m + 1 is loud)',
          (KC[m + 1] is None) == (not any(DIG[m][p] == 1 and DIG[m][p + 1] == 1 for p in range(W - 1)))
          and any(DIG[m][p] == 1 and DIG[m][p + 1] == 1 for p in range(W - 1)))
    check(f'shadow {m}: 2 ^ {m} is loud', not exact_quiet(2 ** m))
    s = v3(m)
    core = m // 3 ** s
    check(f'shadow {m}: window-clean dust (core {core} of sheet {s})',
          core % 3 == 1 and all(d(j, core * e_mod(s, j + 1)) != 2 for j in range(s + 1)))
    check(f'shadow {m}: the three-free core is 1 modulo 3', core % 3 == 1)
    check(f'shadow {m}: not negatively shadowed (some row of 4 ^ (-m) carries the digit 2)',
          any(digit3_inv(m, p) == 2 for p in range(1, 8)))
check('the paid pair (0, 1): K % 3 = 0, the pair portrait of round 15 holds for (0, 1) (read at K = 0)',
      KC[0] is None and KC[1] is None and 0 % 3 == 0 and DIG[0][1] == 0)
# 5b. the ingredients on all K < 3 ^ L
split_ok = True
for n in range(2, L + 1):
    for c in range(3 ** n):
        if quietN(n + 1, c) and not (hard(c) or c % 3 == 0):
            split_ok = False
check(f'survivor_split on the range: every survivor of every level 2 <= n <= {L} is hard or a multiple of 3',
      split_ok)
lattice_ok = True
for n in range(5, L + 1):
    rs = set(ROW[n])
    for c in range(3 ** n):
        if (c in rs) != (hard(c) and quietN(n + 1, c)):
            lattice_ok = False
check(f'mem_rowSurv on the range: c in rowSurv n <-> hard c and quietN (n + 1) c (c < 3 ^ n, 5 <= n <= {L})',
      lattice_ok)
sheet_ok = True
for u in range(3 ** (L - 1)):
    if quietN(L + 1, 3 * u) != all(x != 2 for x in cut_digits(1, u, L - 1)):
        sheet_ok = False
check(f'sheet_one_iff on the range: quietN ({L + 1}) (3 u) <-> no digit 2 in the columns 0..{L - 2} of '
      f'omegaCutWord 1 u (u < 3 ^ {L - 1})', sheet_ok)
adj_ok = True
bad_adj = None
for m in range(N):
    quiet_m = KC[m] is None
    lhs = KC[m + 1] is None
    rhs = not any(DIG[m][p] == 1 and DIG[m][p + 1] == 1 for p in range(W - 1))
    # the equivalence needs quiet (4 ^ m); for every m a shadow m + 1 forces the absence of adjacent ones
    if (quiet_m and lhs != rhs) or (lhs and not rhs):
        adj_ok = False
        if bad_adj is None:
            bad_adj = m
check(f'adjacent ones on the range: for quiet 4 ^ m (m in {{0, 1, 4}}), m + 1 is a shadow <-> 4 ^ m has no two '
      f'adjacent digits 1; for every m < 3 ^ {L}, a shadow m + 1 forces their absence (columns < {W})', adj_ok,
      bad_adj)
check('quiet_square_root on the range: quiet (4 ^ m) -> m = 0 or 2 ^ m is loud, for every m < 3 ^ 8',
      all(KC[m] is not None or m == 0 or not exact_quiet(2 ** m) for m in range(3 ** 8)))
wcd_ok = True
bad_wcd = None
for K in range(1, N):
    s = v3(K)
    core = K // 3 ** s
    wcd = core % 3 == 1 and all(d(j, core * e_mod(s, j + 1)) != 2 for j in range(s + 1))
    # the triage (every_exponent_fires): a digit 2 or the window-clean dust; a shadow is window-clean dust
    if not (KC[K] is not None or wcd):
        wcd_ok = False
        if bad_wcd is None:
            bad_wcd = K
check(f'the triage on the range: every 1 <= K < 3 ^ {L} owns a digit 2 or is window-clean dust, and the shadows '
      '1 and 4 are window-clean dust (the converse is not claimed: a loud exponent may be window-clean dust)',
      wcd_ok and all((K // 3 ** v3(K)) % 3 == 1 for K in (1, 4)), bad_wcd)
neg_ok = True
for m in (1, 4):
    if not any(digit3_inv(m, p) == 2 for p in range(1, 8)):
        neg_ok = False
check('the negative lane: the positive shadows 1 and 4 are not negatively shadowed', neg_ok)
check(f'the lowest bound: no shadow with 5 <= m < 2187 (and none below 3 ^ {L})',
      all(KC[m] is not None for m in range(5, 2187)))
# 5c. the kill-column tree law on the levels below 3 ^ 9
SURV = {0: [0]}
for n in range(0, 9):
    nxt = []
    for r in SURV[n]:
        for t in (0, 1, 2):
            x = r + t * 3 ** n
            if digit(x, n + 1) != 2:
                nxt.append(x)
    SURV[n + 1] = sorted(nxt)
kill_of = {}
for n in range(1, 10):
    for r in SURV[n]:
        kill_of.setdefault(r, first_fire(r))


def kill_of_class(x):
    return kill_of.get(x, first_fire(x))


tree_ok = True
for D in range(0, 8):
    for E in range(D, 9):
        for r in SURV[D + 1]:
            found = False
            for rp in SURV[E + 1]:
                if rp % 3 ** D == r % 3 ** D:
                    c = kill_of_class(r)
                    cp = kill_of_class(rp)
                    if cp is None or (c is not None and c <= cp):
                        found = True
                        break
            if not found:
                tree_ok = False
check('kill_descendants on the levels below 3 ^ 9: every member r of level D + 1 owns a member r\' of level '
      'E + 1 with its residue modulo 3 ^ D and a kill column at least that of r (D <= E <= 8)', tree_ok)
check('the levels below 3 ^ 9 have 2 ^ n members (the tree of the survivor levels)',
      all(len(SURV[n]) == 2 ** n for n in range(0, 10)))
for m in (1, 4):
    check(f'shadow {m}: the class m % 3 ^ D lies in every survivor level (the tree law applies to it)',
          all(m % 3 ** D in SURV[D + 1] for D in range(0, 9)))

# ==============================================================================================
print('=== 6. the modules of the merged lane head: the kernel base and the third audit')
t0 = time.time()
B = 13 if not FAST else 11            # the kernel base 3 ^ B
NB = 3 ** B
WB = 40                              # columns read below the base (the largest kill column there is 36)
base_shadows = []
base_max = (0, None)
base_equal = []
base_bound_ok = True
maximisers = []
prev_quiet = False
adjacent_base = []
sharpened = []
cols = []
for K in range(NB):
    x = pow(4, K, 3 ** WB)
    c = None
    for p in range(WB):
        if x // 3 ** p % 3 == 2:
            c = p
            break
    cols.append(c)
    quiet = c is None
    if K >= 5 and c is not None and c > 3 * digit_count(K) + 2:
        sharpened.append(K)
    if quiet:
        base_shadows.append(K)
    if K >= 5:
        DK = digit_count(K)
        if not (c is not None and c <= 3 * DK + 3):
            base_bound_ok = False
        if c is not None and c > base_max[0]:
            base_max = (c, K)
        if c == 36:
            maximisers.append(K)
    if quiet and prev_quiet and K >= 2:       # the pair (K - 1, K) with its lower member >= 1
        adjacent_base.append(K - 1)
    prev_quiet = quiet
# the adjacent pairs of the classes below the base: both powers quiet through column 13
pairs = [r for r in range(NB) if (cols[r] is None or cols[r] >= 14) and (cols[r + 1] is None or cols[r + 1] >= 14)]
pairs_die = all(min(78 if cols[r] is None else cols[r], 78 if cols[r + 1] is None else cols[r + 1]) <= 23
                for r in pairs if r > 0)
check(f'6. the kernel base 3 ^ {B}: the exponents < 3 ^ {B} without a digit 2 in the columns < {WB} are '
      f'candidates; they are checked as exact integers', True)
for K in base_shadows:
    check(f'6. candidate {K} below 3 ^ {B}: the exact integer 4 ^ {K} is quiet', exact_quiet(4 ** K))
check(f'6. kernel_base_thirteen: every 5 <= K < 3 ^ {B} owns a digit 2 (the shadows below 3 ^ {B} are '
      f'exactly 0, 1, 4)', base_shadows == [0, 1, 4], base_shadows[:10])
check(f'6. kill_bound5_below_the_base: c (K) <= 3 D K + 3 for 5 <= K < 3 ^ {B}', base_bound_ok)
check(f'6. kill_column_max_thirteen: the largest kill column below 3 ^ {B} is 36 (at K = {base_max[1]})',
      base_max[0] == 36 and base_max[1] == 124984, base_max)
check(f'6. maximiser_thirteen_unique: the only exponent < 3 ^ {B} with kill column 36 is 124984',
      maximisers == [124984], maximisers[:10])
check(f'6. no_adjacent_shadows_below_the_base: no 1 <= K < 3 ^ {B} with quiet (4 ^ K) and quiet (4 ^ (K + 1))',
      adjacent_base == [], adjacent_base[:5])
check(f'6. shadow_ge_three_pow_thirteen: no shadow with 5 <= m < 3 ^ {B}',
      all(K in (0, 1, 4) for K in base_shadows))
check('6. tower_half_below_three_pow_twelve: the tower half on the range below 3 ^ 12 (see section 1)',
      tower_ok)
# the positive face on the range
face_ok = True
face_count = 0
for a in range(0, L):
    for t in range(1, 3 ** (L - a)):
        if t % 3 == 1 and 3 ** a * t not in (1, 4):
            face_count += 1
            if KC[3 ** a * t] is None:
                face_ok = False
check(f'6. PositiveFace on the range: every 3 ^ a * t < 3 ^ {L} with t = 1 [3], not 1 or 4, owns a digit 2 '
      f'({face_count} exponents)', face_ok)
check(f'6. the adjacent pairs of the classes below 3 ^ {B} (both powers quiet through column 13) are '
      f'{len(pairs)} in number' + ('' if FAST else ' = fib 14 = 377'),
      len(pairs) == 377 if not FAST else len(pairs) <= 377, pairs[:6])
check('6. pairs_below_thirteen_die: in every pair other than the paid pair (0, 1) one member has its '
      'first digit 2 at a column at most 23', pairs_die and pairs[0] == 0)
check(f'6. REFUTED kill bound sharpened to 3 D K + 2 below 3 ^ {B}: the exponents outside it are '
      f'567 (kill column {cols[567]}, 3 D 567 + 2 = {3 * digit_count(567) + 2}) and 124984',
      sharpened == [567, 124984], sharpened[:10])
check('6. REFUTED socket with the death level 17: j = 567 is the smallest counterexample '
      '(every 1 <= j < 567 dies at a level <= 17)',
      all(any(udigit(j, w) == 2 for w in range(18)) for j in range(1, 567)))
check('6. the other class dies at row a + 1: d (a + 1) (4 ^ (3 ^ a * t)) = 2 for t = 2 [3] (a <= 8, t < 100)',
      all(digit(3 ** a * t, a + 1) == 2 for a in range(9) for t in range(2, 100, 3)))
# the refuted forms of the third audit
check('6. REFUTED banked walls without the bound at K = 0, 1, 4: Cantorian (4 ^ K is quiet) and '
      'K < 3 ^ 997', all(exact_quiet(4 ** K) and K < 3 ** 997 for K in (0, 1, 4)))
check('6. REFUTED u* socket without the bound at j = 0: udigit 0 w = 0 for every level w < 64',
      all(udigit(0, w) == 0 for w in range(64)))
check('6. REFUTED socket with the death level 17 at j = 567: no digit 2 of 567 * u* below level 18, '
      'one at level 18', all(udigit(567, w) != 2 for w in range(18)) and udigit(567, 18) == 2)
J60 = 68728276381
check('6. REFUTED socket with the death level 60 at j = 68728276381: no digit 2 below level 61, one at level 61',
      all(udigit(J60, w) != 2 for w in range(61)) and udigit(J60, 61) == 2)
check('6. REFUTED empty negative lane without the bound at m = 0: every row of 4 ^ (negExp 0 p) = 4 ^ 0 is 0 or 1',
      all(digit3_inv(0, p) != 2 for p in range(20)))


def s3(k):
    return sum(ternary(k))


def phi_exp(w, y):
    """R16C.PhiExp w y: digit w of the truncated exponential sum_{k <= 2w} (3y) ^ k / k! modulo 3 ^ (w + 1)."""
    Bm = 3 ** (w + 1)
    acc = 0
    for k in range(2 * w + 1):
        f3 = factorial(k) // 3 ** ((k - s3(k)) // 2)
        acc = (acc + 3 ** (k - (k - s3(k)) // 2) * pow(y, k, Bm) * pow(f3 % Bm, -1, Bm)) % Bm
    return d(w, acc)


def factorial(k):
    out = 1
    for i in range(2, k + 1):
        out *= i
    return out


# self-check of the mirror: the exp-window law at the depth bound w <= s holds at small levels
check('6. the exp-window law with its depth bound holds for w <= 4, s in {w, w + 1, w + 2}, m < 3 ^ (w + 1)',
      all(digit(m, w) == phi_exp(w, (e_mod(s, w + 1) * m) % 3 ** (w + 1))
          for w in range(1, 5) for s in (w, w + 1, w + 2) for m in range(3 ** (w + 1))))
check('6. REFUTED exp-window law without the depth bound at (w, s, m) = (2, 0, 1): row 2 of 4 ^ 1 is '
      f'{digit(1, 2)}, the read at depth 0 is {phi_exp(2, (e_mod(0, 3) * 1) % 27)}',
      digit(1, 2) != phi_exp(2, (e_mod(0, 3) * 1) % 27))
check('6. RelativeLock u <-> GhostRay u through level 13: the finite ghost ray 187168 (the pin -7 at level 12) '
      'carries the lock congruence through level 13 and leaves it at level 14; no three-free u < 3 ^ 12 '
      'carries it through level 60', lock_through(187168, 7 * 187168 % 9, 13)
      and not ghost_congr(187168, 7 * 187168 % 9, 14) and ghosts == [])
print(f'    ({time.time() - t0:.1f} s)')

# ==============================================================================================
print()
print('r20a_check.py -- exact-arithmetic cross-check of rA20a_crown3.lean')
tm = sum(MATCH.values())
tb = sum(MISMATCH.values())
for name in sorted(set(MATCH) | set(MISMATCH)):
    line = f'MATCH {MATCH[name]:>9}  MISMATCH {MISMATCH[name]:>3}  {name}'
    if name in FIRST_BAD:
        line += f'   (first: {FIRST_BAD[name]})'
    print(line)
print(f'TOTAL MATCH {tm}  MISMATCH {tb}')
sys.exit(1 if tb else 0)
