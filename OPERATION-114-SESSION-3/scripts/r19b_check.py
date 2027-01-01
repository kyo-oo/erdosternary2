#!/usr/bin/env python3
"""r19b_check.py — exact-arithmetic cross-check of rA19b_towerhalf.lean (seat r19b).

Run with `python3 -I r19b_check.py`.  Every universal theorem of the Lean file is translated one to
one and tested with exact integers on a large sample; MATCH / MISMATCH counts are printed per
theorem and the script exits with status 1 on any mismatch.

Lane definitions (spine.lean, r8c_omegatail.lean, rA15a_tower.lean, rA17d_dust.lean):
  d p x        = x / 3^p % 3
  e s          = (4 ^ (3^s) - 1) / 3^(s+1)                 (read mod 3^m through cutModB)
  omegaCutWord s core = e s * sum_{i < core} (4 ^ (3^s))^i  (cube-lift recurrence, mod a modulus)
  dustTest k c = (omegaCutWord (k-1) 1 * c) % 3^k < 2 * 3^(k-1)
  DustAt m c   = all dustTest k c for 3 <= k <= m
  dust c       = all dustTest k c for k >= 3
  digitMod K p = (4 ^ K % 3^(p+1)) / 3^p % 3 = d p (4 ^ K)
  quiet x      = no digit 2;  Gate: every K >= 5 has quiet (4 ^ K) false
  hard c       = c % 9 in {1, 4};  rowSurv 5 = hard c < 243 with no digit 2 in columns 0..5
"""
import sys

MATCH = {}
MISMATCH = {}


def record(name, ok):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)


def d(p, x):
    return x // 3 ** p % 3


def cutModB(K, s, m):
    return (pow(4, K, 3 ** (m + s + 1)) - 1) // 3 ** (s + 1) % 3 ** m


def e_mod(s, m):
    """e s % 3^m (R8C.e_mod_modPow)."""
    return cutModB(3 ** s, s, m)


def dustTest(k, c):
    return (e_mod(k - 1, k) * c) % 3 ** k < 2 * 3 ** (k - 1)


def DustAt(m, c):
    return all(dustTest(k, c) for k in range(3, m + 1))


def max_dust(c, mmax):
    m = 2
    while m < mmax and dustTest(m + 1, c):
        m += 1
    return m


def digitMod(K, p):
    return (pow(4, K, 3 ** (p + 1)) // 3 ** p) % 3


def first_fire(K, bound=60):
    for p in range(bound):
        if digitMod(K, p) == 2:
            return p
    return None


def cut_mod(s, core, M):
    """omegaCutWord s core modulo M, by the cube-lift recurrence (R15A.omega_cut_word_cube_lift_exact):
    W_0 = (4^core - 1) / 3,  W_{t+1} = W_t + 3^(t+1) (W_t^2 + 3^t W_t^3)."""
    W = ((4 ** core - 1) // 3) % M
    for t in range(s):
        W = (W + 3 ** (t + 1) * (W * W + 3 ** t * W * W * W)) % M
    return W


def family(c):
    return c % 9 == 4 or c % 9 == 7


def window_dodge(s, c):
    return all((e_mod(k - 1, k) * c) % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, s + 2))


# self-checks of the mirrors against the direct definitions
for s in range(0, 4):
    for m in range(1, 12):
        assert e_mod(s, m) == ((4 ** (3 ** s) - 1) // 3 ** (s + 1)) % 3 ** m
for s in range(0, 4):
    for c in range(0, 25):
        direct = ((4 ** (3 ** s) - 1) // 3 ** (s + 1)) * sum((4 ** (3 ** s)) ** i for i in range(c))
        for M in (3 ** 5, 3 ** 9):
            assert cut_mod(s, c, M) == direct % M, (s, c)
        for j in range(0, 7):
            assert d(s + 1 + j, 4 ** (3 ** s * c)) == d(j, direct)
print("mirrors ok (e mod, cut word recurrence, cut digits)")


def rowSurv5():
    return sorted(c for c in range(243) if c % 9 in (1, 4)
                  and all(digitMod(c, q) != 2 for q in range(6)))


# ---------------------------------------------------------------- A. stability and the dictionary
mism = tot = 0
for s in range(0, 7):
    for j in range(0, 9):
        if s < j:
            continue
        for u in range(0, 3 ** 8):
            tot += 1
            if d(j, e_mod(s, j + 1) * u) != d(j, e_mod(j, j + 1) * u):
                mism += 1
record("stability: trit j of e s * u = trit j of e j * u (s <= 6, j <= 8, u < 3^8)", mism == 0)
print(f"  stability instances {tot}, mismatches {mism}")

mism = tot = 0
for s in range(1, 5):
    for j in range(2, s + 1):
        for u in range(1, 3 ** 8):
            tot += 1
            if (digitMod(3 ** s * u, s + 1 + j) == 2) != (not dustTest(j + 1, u)):
                mism += 1
record("sheet digit s+1+j = 2 iff not dustTest (j+1) (s <= 4, 2 <= j <= s, u < 3^8)", mism == 0)
print(f"  sheet/diagonal identity instances {tot}, mismatches {mism}")

# ---------------------------------------------------------------- B. the family
mism = tot = 0
for u in range(0, 3 ** 8):
    if family(u):
        tot += 1
        if u % 3 != 1:
            mism += 1
record("family_mod_three (u < 3^8)", mism == 0)

mism = tot = 0
for s in range(1, 5):
    for u in range(1, 3 ** 8, 3):
        if not family(u):
            continue
        K = 3 ** s * u
        tot += 1
        if 12 > K:
            mism += 1
        if any(digitMod(K, p) == 2 for p in range(s + 3)):
            mism += 1
record("family_exponent_ge and family_sheet_quiet_window (s <= 4, u < 3^8)", mism == 0)
print(f"  family instances {tot}")

# ---------------------------------------------------------------- C. the dictionary at the window
mism = tot = 0
for s in range(1, 7):
    for u in range(0, 3 ** 7):
        tot += 1
        if window_dodge(s, u) != DustAt(s + 1, u):
            mism += 1
record("window_dodge_iff_dustAt (s <= 6, u < 3^7)", mism == 0)

mism = tot = 0
for s in range(1, 5):
    for u in range(1, 3 ** 8, 3):
        if not family(u):
            continue
        K = 3 ** s * u
        tot += 1
        quiet = all(digitMod(K, p) != 2 for p in range(2 * s + 2))
        if DustAt(s + 1, u) != quiet:
            mism += 1
record("dustAt_iff_sheet_quiet_window (s <= 4, family u < 3^8)", mism == 0)

mism = tot = 0
for u in range(0, 3 ** 6):
    for m in range(3, 10):
        tot += 1
        if DustAt(m, u) != all(DustAt(s + 1, u) for s in range(0, m)):
            mism += 1
record("dust_iff_every_sheet (finite: DustAt m <-> all sheets s <= m-1 dodge; u < 3^6, m <= 9)",
       mism == 0)

mism = tot = 0
for u in range(1, 3 ** 7, 3):
    if not family(u):
        continue
    for m in range(3, 8):
        tot += 1
        lhs = DustAt(m, u)
        rhs = all(all(digitMod(3 ** s * u, p) != 2 for p in range(2 * s + 2))
                  for s in range(1, m))
        if lhs != rhs:
            mism += 1
record("dust_iff_all_sheets_quiet (finite levels m <= 7, family u < 3^7)", mism == 0)
print(f"  dictionary instances {tot}")

# ---------------------------------------------------------------- D. Gate <-> RowExact 5 & TowerHalf on K < 3^12
N = 3 ** 12
B = 60
rs = set(rowSurv5())
gate_ok = True
row_ok = True
tow_ok = True
split_ok = True
n_row = n_tow = n_other = 0
maxcol = -1
for K in range(5, N):
    ff = first_fire(K, B)
    loud = ff is not None
    if not loud:
        gate_ok = False
        split_ok = False
    maxcol = max(maxcol, ff if loud else -1)
    c, s = K, 0
    while c % 3 == 0:
        c //= 3
        s += 1
    if s == 0 and (c % 9 in (1, 4)):
        n_row += 1
        if c % 243 in rs and not (loud and ff >= 6):
            row_ok = False
            split_ok = False
    elif s >= 1 and family(c):
        n_tow += 1
        if not loud:
            tow_ok = False
            split_ok = False
    else:
        n_other += 1
record(f"Gate on 5 <= K < 3^12 (every K loud within column {B})", gate_ok)
record("RowExact 5 on c < 3^12 (hard c, class in rowSurv 5 -> first fire >= 6)", row_ok)
record("TowerHalf on 3^s * core < 3^12 (family -> loud)", tow_ok)
record("gate_iff_row_and_tower_half: both sides evaluate to the same truth value on K < 3^12",
       gate_ok == (row_ok and tow_ok) and split_ok)
print(f"  row case {n_row}, tower case {n_tow}, other (killed by the mod-9-one / mod-3-two laws) "
      f"{n_other}; max kill column {maxcol}")

# ---------------------------------------------------------------- E. the corrected primitive
mism = tot = mism_ver = sheet_row = 0
for s in range(1, 5):
    for u in range(1, 3 ** 8, 3):
        if not family(u):
            continue
        K = 3 ** s * u
        fires = first_fire(K, 60)
        exact_concl = False
        verbatim_concl = False
        if window_dodge(s, u):
            tot += 1
            j = fires - (s + 1)
            if j == s + 1:
                sheet_row += 1
            # exact: some i >= s+1 with 2*3^i <= W_s % 3^(i+1)
            for i in range(s + 1, 48):
                if 2 * 3 ** i <= cut_mod(s, u, 3 ** (i + 1)):
                    exact_concl = True
                    break
            for i in range(s + 2, 48):
                if 2 * 3 ** i <= cut_mod(s, u, 3 ** (i + 1)):
                    verbatim_concl = True
                    break
            if exact_concl != (fires is not None):
                mism += 1
            if not verbatim_concl:
                mism_ver += 1
record("tower_primitive_exact_iff (window dodge -> fire at depth >= s+1 iff sheet fires; "
       "s <= 4, family u < 3^8)", mism == 0)
record("tower_primitive_exact_of_verbatim on the range (window dodge -> fire at depth >= s+2; "
       "s <= 4, family u < 3^8)", mism_ver == 0)
print(f"  window-dodging pairs {tot}; first fire exactly at the sheet row (depth s+1): {sheet_row}; "
      f"verbatim bound s+2 not reached within depth 48: {mism_ver}")

# ---------------------------------------------------------------- F. the depth law
mism = tot = 0
for s in range(1, 5):
    for u in range(1, 3 ** 7, 3):
        if not family(u):
            continue
        K = 3 ** s * u
        j = first_fire(K, 60)
        if j is None:
            mism += 1
            continue
        j -= s + 1
        tot += 1
        if j < 2:
            mism += 1
        if j <= s:
            # (a) level j+1 fails, core outside the dust at that level, blade kills S >= j at S + j + 1
            if dustTest(j + 1, u):
                mism += 1
            for S in range(j, j + 4):
                if digitMod(3 ** S * u, S + j + 1) != 2:
                    mism += 1
        else:
            if not DustAt(s + 1, u):
                mism += 1
record("depth_law (s <= 4, family u < 3^7)", mism == 0)
print(f"  depth law instances {tot}")

mism = tot = 0
for u in range(1, 3 ** 6, 3):
    if not family(u):
        continue
    k = max_dust(u, 9) + 1
    if k > 9:
        continue
    for s in range(k - 1, k + 3):
        tot += 1
        if first_fire(3 ** s * u, 60) != s + k:
            mism += 1
record("first_fire_at_least_level (family u < 3^6 with least level <= 9, sheets k-1..k+2)",
       mism == 0)
print(f"  least-level instances {tot}")

# ---------------------------------------------------------------- G. receipts and refuted forms
record("dust_seven_fourteen: DustAt 14 7 and not DustAt 15 7", DustAt(14, 7) and not DustAt(15, 7))
ok = True
for m in range(3, 13):
    ok = ok and any(c % 9 == 7 and DustAt(m, c) for c in range(1, 3 ** m, 3))
record("family_dust_immortal (m = 3..12)", ok)
r5215 = (DustAt(27, 5215) and not DustAt(28, 5215)
         and all(digitMod(3 * 5215, p) != 2 for p in range(7)) and digitMod(3 * 5215, 7) == 2
         and all(digitMod(9 * 5215, p) != 2 for p in range(6)) and digitMod(9 * 5215, 6) == 2
         and all(digitMod(27 * 5215, p) != 2 for p in range(8)) and digitMod(27 * 5215, 8) == 2
         and all(digitMod(81 * 5215, p) != 2 for p in range(10)) and digitMod(81 * 5215, 10) == 2)
record("receipt_5215", r5215)
record("refuted_dust_gives_quiet_sheet (DustAt 14 7, sheet 1 of 7 fires at position 4)",
       DustAt(14, 7) and 7 % 9 == 7 and digitMod(21, 4) == 2
       and all(digitMod(21, p) != 2 for p in range(4)))
record("receipt_sheet_row_22 (first fire of 4^66 at position 4, next at 8)",
       window_dodge(1, 22) and 22 % 9 == 4 and 22 % 3 != 0
       and all(digitMod(66, p) != 2 for p in range(4)) and digitMod(66, 4) == 2
       and all(digitMod(66, p) != 2 for p in (5, 6, 7)) and digitMod(66, 8) == 2)
record("refuted_no_dust_twelve (DustAt 12 7, 7 % 3 = 1)", DustAt(12, 7) and 7 % 3 == 1)
record("refuted_family_dust_empty_three (DustAt 3 4)", DustAt(3, 4))
ok = True
for s in range(1, 5):
    for u in range(1, 3 ** 6, 3):
        if family(u) and 3 ** s * u < 2187 and first_fire(3 ** s * u, 60) is None:
            ok = False
record("tower_half_below_2187", ok)
record("least_diagonal_level: the first failing level k of a family core kills sheets S >= k-1 "
       "at S + k (family u < 3^7, k <= 9)",
       all(digitMod(3 ** S * u, S + k) == 2
           for u in range(1, 3 ** 7, 3) if family(u)
           for k in [max_dust(u, 9) + 1] if k <= 9 for S in range(k - 1, k + 2)))

# ---------------------------------------------------------------- H. the separation at finite levels
print()
print("finite dust levels of the family cores below 3^9 (level: number of cores):")
levels = {}
deepest = []
for u in range(1, 3 ** 9, 3):
    if family(u):
        m = max_dust(u, 30)
        for mm in range(3, m + 1):
            levels[mm] = levels.get(mm, 0) + 1
        deepest.append((m, u))
print("  " + ", ".join(f"{m}: {levels[m]}" for m in sorted(levels)))
print("  deepest family cores:", sorted(deepest, reverse=True)[:6])
print("  core 7: max dust level", max_dust(7, 40), "; sheet-1 power 4^21 first fire at position",
      first_fire(21))
print("  core 5215: max dust level", max_dust(5215, 40), "; first fires of its sheets 1..7:",
      [None if first_fire(3 ** s * 5215, 60) is None else first_fire(3 ** s * 5215, 60) - (s + 1)
       for s in range(1, 8)], "(depths; the sheet row is depth s+1)")
record("separation: some family core outside the dust has a sheet firing beyond its window "
       "(core 5215, least level 28, sheet 1 fires at depth 5 > 2)", r5215)
record("separation: a family core in the dust at level 14 has a firing sheet (core 7)",
       DustAt(14, 7) and digitMod(21, 4) == 2)

# ---------------------------------------------------------------- summary
print()
total_m = sum(MATCH.values())
total_x = sum(MISMATCH.values())
for name in MATCH:
    print(f"{'MATCH   ' if MISMATCH[name] == 0 else 'MISMATCH'}  {name}  "
          f"(ok {MATCH[name]}, bad {MISMATCH[name]})")
print(f"TOTAL MATCH {total_m}, MISMATCH {total_x}")
sys.exit(1 if total_x else 0)
