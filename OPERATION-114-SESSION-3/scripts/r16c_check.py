#!/usr/bin/env python3
"""Exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA16c_socket.lean (round r16c).

Every universal statement of the module is translated to exact integer arithmetic and tested on
all j < 3 ^ 12 and all levels <= 12 (and on the larger levels where a statement needs them: the
death levels of the champions run to 61, the horizon of the death level is 200).  The script
prints one MATCH / MISMATCH line per statement and a final total; it exits with status 1 on any
mismatch.

Vocabulary (as in the lane): d p x = x // 3 ^ p % 3; e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1), read
modulo 3 ^ m through the stabilised recursion e (s + 1) = e s (1 + 3 ^ (s + 1) e s + 3 ^ (2 s + 1)
e s ^ 2); ustar s = e (s - 1) % 3 ^ s; ustarInv n = the least x < 3 ^ n with ustar n x % 3 ^ n = 1;
udigit j w = d w ((ustar (w + 1) j) % 3 ^ (w + 1)); Mset n = the image of the Cantor set of level
n under c ↦ ustarInv n c mod 3 ^ n; SurvL L r = r < 3 ^ L and rows 0 .. L of 4 ^ r avoid the digit 2.
"""
import sys

N = 12
LIMIT = 3 ** N
HORIZON = 200
PREC = 64           # precision of the fixed residue of u* (every digit below 62 is read from it)
DEPTH = 33          # digits of j u* computed per j: the death levels below 3 ^ 12 are <= 31

match_count = 0
mismatch_count = 0


def report(name, ok, count=1):
    global match_count, mismatch_count
    if ok:
        match_count += count
        print(f"MATCH    {name}")
    else:
        mismatch_count += count
        print(f"MISMATCH {name}")


def d(p, x):
    return x // 3 ** p % 3


def emod(s, M):
    """e s modulo M (M >= 1) by the stabilised recursion."""
    v = 1 % M
    for k in range(s):
        v = (v * (1 + 3 ** (k + 1) * v + 3 ** (2 * k + 1) * v * v)) % M
    return v


def e_direct(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def ustar(s):
    if s == 0:
        return 0
    return emod(s - 1, 3 ** s)


def mod_inv_least(u, B):
    for x in range(B):
        if u * x % B == 1:
            return x
    return 1


USTAR = [ustar(s) for s in range(N + 3)]
UINV = [mod_inv_least(USTAR[s], 3 ** s) for s in range(N + 3)]
U = ustar(PREC)      # u* mod 3 ^ PREC


def udigit(j, w):
    """digit w of j u* (w <= PREC - 2)."""
    return d(w, (U * j) % 3 ** (w + 1))


def udigit_monolith(j, w):
    return d(w, (ustar(w + 1) * j) % 3 ** (w + 1))


def gamma(w, a):
    return udigit(a, w)


def digits_of(j, n):
    """digits 0 .. n - 1 of j u*."""
    x = (U * j) % 3 ** n
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def in_strata_digits(j, levels):
    """j rides the strata at the levels 1 .. levels (membership is the clean-digit read)."""
    return all(all(x <= 1 for x in digits_of(j, n)) for n in range(1, levels + 1))


def cantor(c, n):
    return all(d(p, c) <= 1 for p in range(n))


def mset_list(n):
    return sorted((UINV[n] * c) % 3 ** n for c in range(3 ** n) if cantor(c, n))


MSET = [mset_list(n) for n in range(N + 3)]
MSET_SET = [set(m) for m in MSET]


def mset(n, j):
    """the image predicate: some Cantor residue c of level n with j = ustarInv n c mod 3 ^ n"""
    return j in MSET_SET[n]


def death_level(j, horizon=HORIZON):
    for w in range(horizon):
        if udigit(j, w) == 2:
            return w
    return horizon


# ---- §1 -------------------------------------------------------------------------------
report("cascade recursion = direct definition (s < 6, mod 3 ^ 9)",
      all(emod(s, 3 ** 9) == e_direct(s) % 3 ** 9 for s in range(6)))
report("ustar 1 .. 5 = 1, 7, 16, 16, 178", USTAR[1:6] == [1, 7, 16, 16, 178])
report("ustarInv 1 .. 5 = 1, 4, 22, 76, 157", UINV[1:6] == [1, 4, 22, 76, 157])
ok = True
cnt = 0
for s in range(1, N + 1):
    for L in range(s - 1, N + 2):
        ok &= emod(L, 3 ** s) == USTAR[s]
        cnt += 1
report(f"ustar_coherent (1 <= s <= {N}, s - 1 <= L <= {N + 1})", ok, cnt)
ok = all(USTAR[n] % 3 == 1 and USTAR[n] * UINV[n] % 3 ** n == 1 and UINV[n] < 3 ** n
         and pow(USTAR[n], -1, 3 ** n) == UINV[n] for n in range(1, N + 1))
report(f"ustar_head_receipts; the least inverse is the inverse (n <= {N})", ok)
ok = True
cnt = 0
for j in range(0, 20000):
    for w in range(N + 1):
        ok &= udigit_monolith(j, w) == udigit(j, w)
        ok &= udigit(j, w) == d(w, (j * emod(w, 3 ** (w + 1))) % 3 ** (w + 1))
        cnt += 2
report(f"udigit (monolith form) = digit of j e w = read from the fixed residue (j < 20000, w <= {N})",
       ok, cnt)
ok = all(all(udigit(j, w) == digits_of(j, N + 1)[w] for w in range(N + 1)) for j in range(0, 3000))
report("the per-j digit list used below is the level-local read (j < 3000)", ok)

# ---- §2 -------------------------------------------------------------------------------
ok = all(len(MSET[n]) == 2 ** n == len(MSET_SET[n]) and max(MSET[n]) < 3 ** n for n in range(N + 1))
report(f"Mset_ncard: |Mset n| = 2 ^ n, no repetition, below 3 ^ n (n <= {N})", ok)
ok = all(mset(n, j) == any(j == (UINV[n] * c) % 3 ** n for c in range(3 ** n) if cantor(c, n))
         for n in range(0, 8) for j in range(3 ** n))
report("mem_Mset_iff: the predicate is the image (n <= 7)", ok)
ok = True
cnt = 0
for n in range(0, N):
    inv_next = UINV[n + 1]
    images = set()
    for x in MSET[n]:
        images.add(3 * x)
        images.add((inv_next + 3 * x) % 3 ** (n + 1))
        ok &= (3 * x) % 3 == 0 and (inv_next + 3 * x) % 3 ** (n + 1) % 3 == 1
    ok &= images == MSET_SET[n + 1]
    cnt += 1
report(f"multiple_ifs (n < {N}): the two images are Mset (n + 1)", ok, cnt)
ok = all(MSET_SET[n] == {y for y in range(3 ** n) if all(x <= 1 for x in digits_of(y, n))}
         for n in range(1, 8))
report("in_strata_iff_clean at a level (n <= 7): j % 3 ^ n ∈ Mset n iff digits 0 .. n - 1 of j u* are <= 1",
       ok)
ok = True
cnt = 0
for j in range(0, LIMIT // 3):
    if j % 3 == 0:
        for w in range(0, N):
            ok &= ((j % 3 ** (w + 1)) in MSET_SET[w + 1]) == (((j // 3) % 3 ** w) in MSET_SET[w])
            cnt += 1
        ok &= (j % 3 ** (N + 1) in MSET_SET[N + 1]) == all(x <= 1 for x in digits_of(j // 3, N))
        cnt += 1
report(f"strata_descent_iff level by level (3 | j < 3 ^ {N}, levels <= {N + 1})", ok, cnt)
ok = True
cnt = 0
for j in range(0, 20000):
    for p in range(0, 5):
        if j % 3 ** p == 0:
            ok &= in_strata_digits(j, 8) == in_strata_digits(j // 3 ** p, 8 - p)
            cnt += 1
report("strata_pow_descent (j < 20000, p < 5)", ok, cnt)
report("gap_form_trivial: Mset 0 = {0}", MSET[0] == [0])
ok = True
cnt = 0
for B in [0, 1, 2, 6, 7, 20, 100, 500, 1000, 3999, 20000]:
    W = 1 + max((death_level(a) for a in range(1, B + 1)), default=0)
    for a in range(0, B + 1):
        ok &= (not all(x <= 1 for x in digits_of(a, W))) or a == 0
        cnt += 1
    if B >= 7:
        ok &= all(udigit(7, i) <= 1 for i in range(14))
report("socket_iff_gap (corrected form): the level 1 + max D has no member in (0, B]", ok, cnt)
report("socket_iff_gap: the level is needed (7 rides Mset 13)",
      all(udigit(7, i) <= 1 for i in range(14)) and udigit(7, 14) == 2)


# ---- §3 -------------------------------------------------------------------------------
ok = True
cnt = 0
maxd = 0
for j in range(1, LIMIT):
    dj = digits_of(j, DEPTH)
    D = next(w for w in range(DEPTH) if dj[w] == 2)
    maxd = max(maxd, D)
    ok &= D < HORIZON and all(x != 2 for x in dj[:D])
    ok &= death_level(3 * j) == D + 1
    ok &= (dj[D] != 2) == ((d(D, j) + gamma(D, j % 3 ** D)) % 3 != 2)
    ok &= (d(D, j) + gamma(D, j % 3 ** D)) % 3 == 2
    ok &= (j // 3 ** D + gamma(D, j % 3 ** D)) % 3 == 2
    cnt += 6
report(f"deathLevel spec, div3_chain, death_law and the coupling at the death level (1 <= j < 3 ^ {N}; max D = {maxd})",
       ok, cnt)
ok = True
cnt = 0
for j in range(0, 20000):
    dj = digits_of(j, 10)
    for w in range(0, 10):
        ok &= dj[w] == (j // 3 ** w + gamma(w, j % 3 ** w)) % 3
        ok &= j % 3 ** (w + 1) == (j % 3 ** w) + 3 ** w * d(w, j)
        ok &= (j // 3 ** w - d(w, j)) // 3 == j // 3 ** (w + 1)
        ok &= dj[0] == j % 3
        ok &= udigit(3 * j, w + 1) == dj[w] and udigit(3 * j, 0) == 0
        cnt += 6
    for v in range(0, 6):
        for i in range(0, 4):
            ok &= udigit(3 ** v * j, v + i) == dj[i]
            cnt += 1
        ok &= (udigit(3 ** v * j, v - 1) == 0) if v >= 1 else True
        ok &= udigit(3 ** v * j, v) == j % 3
        cnt += 1
report("decimation_recursion, anchor_descent_step and the digit shifts (j < 20000)", ok, cnt)
ok = all(6 <= 6 <= 18 and mset(6, 0) and mset(6, 243)
         and 0 % 3 ** max(0, 6 - s) == 243 % 3 ** max(0, 6 - s) and gamma(6, 0) != gamma(6, 243)
         for s in range(1, 40))
report("gamma_memory_verdict: the witness (6, 0, 243) for every 1 <= s < 40", ok)
ok = True
cnt = 0
for j in range(1, 4000):
    D = death_level(j)
    ok &= D < HORIZON and udigit(j, D) == 2
    ok &= (d(D, j) + gamma(D, j % 3 ** D)) % 3 == 2
    cnt += 1
report("decimation_receipt (the monolith range 1 <= j < 4000)", ok, cnt)
report("decimation_receipt_kernel / extinction_receipt_501: every 1 <= j < 501 dies at a level <= 17",
      all(death_level(j) <= 17 for j in range(1, 501)))
report(f"extinction on the checked range: every 1 <= j < 3 ^ {N} dies at a level <= 31 (max D = {maxd})",
      maxd <= 31)
ok = all(all(udigit(j, v) != 2 for v in range(D)) and udigit(j, D) == 2
         for j, D in [(7, 14), (679, 19), (3495775, 45), (94385925, 48), (4545937830, 58), (68728276381, 61)])
report("champion_receipts", ok)

# ---- §4 -------------------------------------------------------------------------------
ok = True
cnt = 0
for q in range(1, 21):
    if q % 3 == 0:
        continue
    for p in range(0, 21):
        ok &= not all(q * USTAR[s] % 3 ** s == p % 3 ** s for s in range(1, 8))
        ok &= not all((q * USTAR[s] + p) % 3 ** s == 0 for s in range(1, 8))
        cnt += 1
report("ustar_not_rational_small (|p| <= 20, q <= 20, seven digits)", ok, cnt)
ok = True
cnt = 0
for w in range(1, 8):
    for a in MSET[w]:
        if a == 0:
            continue
        c = (USTAR[w + 1] * a) % 3 ** w
        for s in range(1, 6):
            X = (UINV[w + s] * c) % 3 ** (w + s)
            ok &= X % 3 ** w == a % 3 ** w
            ok &= X // 3 ** w == (X - a) // 3 ** w
            cnt += 1
report("kappaS is the integer (u*^-1 c_a - a) / 3 ^ w at the anchors (w <= 7, s <= 5)", ok, cnt)
report("ustar_mod_congr / ustarInv_congr: residues of u* and of its inverse agree below the lower modulus",
      all(USTAR[m] % 3 ** n == USTAR[n] % 3 ** n and UINV[m] % 3 ** n == UINV[n] % 3 ** n
          for n in range(1, N + 1) for m in range(n, N + 1)))
ok = True
cnt = 0
for w in range(1, 8):
    for a in MSET[w]:
        if a == 0:
            continue
        c = (USTAR[w + 1] * a) % 3 ** w
        for q in range(1, 8):
            if q % 3 == 0:
                continue
            for p in range(0, 8):
                ok &= (q * a != 3 ** w * p)
                for s in range(1, 5):
                    M = 3 ** (w + s)
                    u = USTAR[w + s]
                    kap = ((UINV[w + s] * c) % M) // 3 ** w
                    if (q * kap - p) % 3 ** s == 0:
                        ok &= ((q * a + 3 ** w * p) * u - q * c) % M == 0
                        cnt += 1
                    if (q * kap + p) % 3 ** s == 0:
                        ok &= (q * c + 3 ** w * p * u - u * (q * a)) % M == 0
                        cnt += 1
report("kappa_irrational: the reading-back congruences at the anchors (w <= 7, q < 8, p < 8, s < 5) "
       "and q a != p 3 ^ w", ok, cnt)

# ---- §5 -------------------------------------------------------------------------------
M41 = 3 ** 41
P41 = [pow(4, r, M41) for r in range(LIMIT)]   # 4 ^ r mod 3 ^ 41 has period 3 ^ 12 in r
R41 = []
for x in P41:
    row = []
    for _ in range(41):
        row.append(x % 3)
        x //= 3
    R41.append(row)


def rows(r, n):
    """digits 0 .. n - 1 of 4 ^ r (n <= 40)."""
    return R41[r % LIMIT][:n]


def surv_l(L, r):
    return all(x != 2 for x in rows(r, L + 1))


report("head_contact (m < 3 ^ 12)", all(R41[m][1] == (m % 3) for m in range(LIMIT)))
ok = True
cnt = 0
for w in range(1, N + 1):
    step = 3 ** (w - 1)
    for r in range(0, LIMIT):
        dw = R41[r][w]
        for t in range(3):
            ok &= R41[(r + t * step) % LIMIT][w] == (dw + t) % 3
            cnt += 1
report(f"step_law (w <= {N}, r < 3 ^ {N}, t < 3)", ok, cnt)


def s3(k):
    s = 0
    while k:
        s += k % 3
        k //= 3
    return s


def fact3_free(k):
    f = 1
    for i in range(1, k + 1):
        f *= i
    return f // 3 ** ((k - s3(k)) // 2)


def phi_exp_table(w):
    """Phi_w as a table over the window y < 3 ^ (w + 1)."""
    M = 3 ** (w + 1)
    coef = [(3 ** (k - (k - s3(k)) // 2) * mod_inv_least(fact3_free(k), M)) % M for k in range(2 * w + 1)]
    table = []
    for y in range(M):
        acc = 0
        p = 1
        for k in range(2 * w + 1):
            acc = (acc + coef[k] * p) % M
            p = p * y % M
        table.append(d(w, acc))
    return table


ok = True
cnt = 0
for w in range(1, 8):
    table = phi_exp_table(w)
    M = 3 ** (w + 1)
    for m in range(0, 3 ** 10):
        dw = R41[m][w]
        for s in (w, w + 1, w + 2):
            ok &= dw == table[(emod(s, M) * m) % M]
            cnt += 1
report("exp window law, clause (i) (w <= 7, m < 3 ^ 10, s in {w, w + 1, w + 2})", ok, cnt)
table2 = phi_exp_table(2)
ok = all(R41[m][2] == table2[(emod(s, 27) * m) % 27] for m in range(LIMIT) for s in (2, 3, 4, 5))
report("exp window law, clause (i), at level 2 (m < 3 ^ 12, s in 2 .. 5)", ok)
report(f"surv_census: |SurvL L| = 2 ^ L (L <= {N})",
      all(sum(1 for r in range(3 ** L) if surv_l(L, r)) == 2 ** L for L in range(0, N + 1)))
S7 = [r for r in range(2187) if surv_l(7, r)]
report("surv7 census 128; the intersection with Mset 7 has 25 classes",
      len(S7) == 128 and len(set(S7) & MSET_SET[7]) == 25)
report("linear_model_receipts: SurvL 1 = Mset 1 and SurvL 2 != Mset 2",
      [r for r in range(3) if surv_l(1, r)] == MSET[1] and
      [r for r in range(9) if surv_l(2, r)] != MSET[2])
riders = [m for m in range(LIMIT) if all(surv_l(L, m % 3 ** L) for L in range(0, N + 1))]
report(f"strata_ride through level {N}: every rider is a shadow or dies above row {N + 1} ({len(riders)} riders)",
      all(m in (0, 1, 4) or 2 in rows(m, 41) for m in riders) and all(m in riders for m in (0, 1, 4)))

# ---- §6, §7 ---------------------------------------------------------------------------
report("cantorian_wall_lane: no Cantorian K with 5 <= K < 2187",
      all(not (K >= 5 and 2 not in rows(K, 41)) for K in range(0, 2187)))
report("UstarSocket on the range: every 1 <= j < 200000 dies by level 61",
      all(death_level(j) <= 61 for j in range(1, 200000)))
ok = True
cnt = 0
DEG = {0: 0, 1: 1, 4: 5}
for c in (0, 1, 4):
    for k in range(DEG[c], N + 1):
        for j in range(1, 3 ** (N - k)):
            if j % 3 == 0:
                continue
            m = c + 3 ** k * j
            ok &= (2 in rows(m, 41)) or m in (0, 1, 4)
            cnt += 1
report(f"ustar_socket (selector form): no valid datum with c + 3 ^ k j < 3 ^ {N}, k <= {N} is clean", ok, cnt)
ok = True
cnt = 0
for c in (0, 1, 4):
    for k in range(DEG[c], 7):
        for j in range(1, 200):
            if j % 3 == 0:
                continue
            m = c + 3 ** k * j
            window = 2 not in rows(m, 2 * k + 2)
            ok &= window == ((j * 4 ** c) % 3 ** (k + 1) in MSET_SET[k + 1])
            cnt += 1
report("window_iff_core (anchors 0, 1, 4; k < 7; 3 ∤ j < 200)", ok, cnt)

print()
print(f"total: {match_count} MATCH, {mismatch_count} MISMATCH")
sys.exit(1 if mismatch_count else 0)
