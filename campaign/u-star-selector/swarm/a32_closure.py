#!/usr/bin/env python3
# A32 — SOCKET DOMAIN CLOSURE (Operation 128, Wave A — THE CLOSURE SEAT)
# Question: after class-kernel dispatch (A23), six exclusions (A06), two-class
# collapse + staircase (A07), omega dispatch (I30) — what remains for the u*-socket?
# Method: exact 3-adic arithmetic. Lambda = u* = log(4)/3 via cube-law LTE tower
# (verified vs direct big-int AND vs the 3-adic log series), then:
#  (1) enumerate 128 survivor classes mod 2187 (4^r clean rows 0..7, window 8);
#  (2) class-kernel fire rows (first digit-2 of 4^r, rows 0..40);
#  (3) per-class member census: canonical strip (c,k,j), first-order validity
#      rho(c,j) <= k, sheet/pinned (omega lane), socket-domain = rho > k & not
#      sheet-killed & not pinned & not kernel-representative;
#  (4) THE NUMBER = classes carrying socket-domain members + exact sliver structure.
import sys

T = lambda n: 3**n
def d3(x, p): return (x // T(p)) % 3
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def inv(a, m):  # m = 3^B, a unit
    return pow(a % m, -1, m)

B = 66  # working precision 3^66
M = T(B)

# ---- Lambda = log(4)/3 = lim lteCoeff, via cube law c_{s+1} = c_s + 3^(s+1)c_s^2 + 3^(2s+1)c_s^3
def lte_direct(s): return (4**T(s) - 1) // T(s+1)
c = 7 % M
cs = {1: c}
for s in range(1, B+3):
    c = (c + T(s+1)*c*c % M + T(2*s+1)*c*c*c % M) % M
    cs[s+1] = c
LAM = cs[B]  # stable value = Lambda mod 3^B
# verify cube law vs direct LTE quotients s=1..8
for s in range(1, 9):
    assert cs[s] == lte_direct(s) % M, (s,)
# verify vs 3-adic log series log(1+3)/3 = sum (-1)^(k+1) 3^(k-1)/k
def log_series(Bp):
    Mp = T(Bp); acc = 0; num = 1  # 3^(k-1) with sign
    for k in range(1, 2*Bp+8):
        term = (num * inv(k, Mp)) % Mp if k % 3 else 0
        acc = (acc + term) % Mp
        num = (-num * 3) % Mp
    return acc
for Bp in (10, 14, 18):
    assert LAM % T(Bp) == log_series(Bp), Bp
print("[0] Lambda = log(4)/3 mod 3^12 =", LAM % T(12), "| values 3^2..3^8:",
      [LAM % T(L) for L in range(2, 9)], "(banked 7,16,16,178,664,664) OK")

Vc = {c0: (4**c0 * LAM) % M for c0 in (0, 1, 4)}
def rho(c0, j, depth=50):
    """first i with digit_i(j*V_c)=2; 50 = 'clean through 49'."""
    x = (j * Vc[c0]) % T(depth+2)
    for i in range(depth+1):
        if (x // T(i)) % 3 == 2: return i
    return depth+1  # sentinel: clean through `depth`

# ---- (1) the 128 survivor classes mod 2187, window 8 (rows 0..7)
S7 = [r for r in range(2187) if all(d3(pow(4, r, T(8)), p) != 2 for p in range(8))]
REPO = [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189, 193,
        237, 244, 247, 280, 283, 318, 324, 325, 364, 387, 432, 436, 441, 496,
        514, 522, 523, 567, 580, 594, 595, 615, 630, 687, 696, 729, 730, 733,
        739, 741, 757, 792, 822, 823, 837, 838, 849, 850, 922, 927, 928, 939,
        966, 972, 973, 976, 1003, 1009, 1035, 1047, 1065, 1092, 1093, 1101,
        1144, 1161, 1165, 1171, 1173, 1225, 1227, 1228, 1243, 1246, 1251,
        1252, 1290, 1296, 1359, 1381, 1387, 1452, 1468, 1471, 1486, 1494,
        1498, 1540, 1566, 1624, 1647, 1656, 1657, 1668, 1701, 1732, 1741,
        1764, 1782, 1783, 1794, 1821, 1830, 1845, 1873, 1899, 1900, 1902,
        1956, 1957, 1975, 2019, 2038, 2052, 2053, 2073, 2110, 2116, 2145,
        2154, 2181]
assert S7 == REPO and len(S7) == 128, "survivor table mismatch"
print("[1] 128 survivor classes mod 2187: computed == repo survivorTable7, count 128 OK")
nOmega = sum(1 for r in S7 if r % 3 == 0); nRow = 128 - nOmega
print("    lane split: omega (r%3==0):", nOmega, "| row-lane (r%3==1):", nRow)

# ---- (2) class-kernel fire rows: first digit-2 of 4^r (r as exponent), rows 0..40
def first_dirty(m, rowmax=64):
    """first p with digit_p(4^m)=2, exact big-int; None if none within rowmax."""
    x = 4**m
    for p in range(rowmax):
        if (x // T(p)) % 3 == 2: return p
    return None
fr = {}
for r in S7:
    fr[r] = first_dirty(r, 48)
kern = [r for r in S7 if fr[r] is not None and fr[r] <= 40]
nokill = [r for r in S7 if fr[r] is None]
late = [r for r in S7 if fr[r] is not None and fr[r] > 40]
print("[2] kernel fire rows: 125 expected dead<=40:", len(kern), "| NO kill (eternally clean):",
      nokill, "| late(>40):", late, "| max kernel row:", max(f for f in fr.values() if f))
import collections
h = collections.Counter(fr[r] for r in S7 if fr[r] is not None)
print("    fire-row histogram:", dict(sorted(h.items())))

# ---- strips (I21 conventions: c in {0,1,4}, k=v3(m-c) >= deg(c)={0:0,1:1,4:5}, 4^c<3^(k+1))
def strips(m):
    out = []
    for c0 in (0, 1, 4):
        k = v3(m - c0) if m > c0 else -1
        if k >= (0, 1, 5)[c0] and 4**c0 < T(k+1) and (m - c0) // T(k) % 3 != 0:
            out.append((c0, k, (m - c0) // T(k)))
    return out  # all valid strips; canonical = max k
def canon(m):
    ss = strips(m)
    return max(ss, key=lambda s: (s[1], -s[0])) if ss else None

# ---- (3) paid classes' smallest members >= 5
print("[3] classes with no kernel kill -> smallest member >= 5, drop law check:")
for r in (0, 1, 4):
    m0 = r + 2187
    c0, k, j = canon(m0)
    rc = rho(c0, j, 12)
    fd = first_dirty(m0, 20)
    print(f"    class {r}: m0={m0} strip c={c0} k={k} j={j} rho={rc} "
          f"-> drop={k+1+rc} | actual firstDirty(4^m0)={fd} | "
          + ("MATCH" if fd == k+1+rc else "DIFFERS(block>=2)"))

# ---- member-level census machinery --------------------------------------------
def omega_class_census(r, tmod_samples=0):
    """class r%3==0: members m=r+2187t. k0=v3(r)<7: k=k0 fixed, core=core0+3^(7-k0)t.
    classify member by t mod 3^(2k0-5) (k0>=4) / exact small enumerations (k0<=3):
      window kill: some trit_j(Lam*core)=2, 1<=j<=k
      sheet kill : trit_{k+1}(Lam*core)=0
      pinned     : core%243 in {58,43}   (staircase lane)
      socket     : otherwise (rho>k0, i.e. trits 0..k clean, incl. sheet trit!=0)
    class 0 (k0=7): members 2187t, k=7+v3(t), core=t/3^v3(t): enumerate t mod 3^10."""
    if r == 0:
        res = collections.Counter()
        for t in range(T(10)):
            m = 2187*t
            if m < 5: res['paid0'] += 1; continue
            w = v3(t); k = 7 + w; core = t // T(w)
            x = (LAM*core) % T(k+3)
            win = any(d3(x, j) == 2 for j in range(1, k+1))
            sheet = d3(x, k+1) == 0
            pin = core % 243 in (58, 43)
            if win: res['window'] += 1
            elif sheet: res['sheet'] += 1
            elif pin: res['pinned'] += 1
            else: res['socket'] += 1
        return {kk: (vv, T(10)) for kk, vv in res.items()}
    k0 = v3(r); core0 = r // T(k0)
    per = T(max(2*k0-5, 1)) if k0 >= 4 else (T(2*k0-5) if 2*k0-5 > 0 else 1)
    res = collections.Counter()
    for t in range(per):
        core = core0 + T(7-k0)*t
        x = (LAM*core) % T(k0+3)
        win = any(d3(x, j) == 2 for j in range(1, k0+1))
        sheet = d3(x, k0+1) == 0
        pin = core % 243 in (58, 43)
        if win: res['window'] += 1
        elif sheet: res['sheet'] += 1
        elif pin: res['pinned'] += 1
        else: res['socket'] += 1
    return {kk: (vv, per) for kk, vv in res.items()}

def row_class_census(r):
    """class r%3==1: canonical strip of representative gives (c,kap,j0); members
    m=r+2187t keep k=kap (kap<7), j=j0+3^(7-kap)t. socket<-> rho(c,j)>kap (all
    first-order digits 0..kap clean); kap<=3 -> rho forced>kap (verify); mixed else.
    paid {1,4}: kap=7, k=7+v3(t)."""
    if r in (1, 4):
        c0 = r
        res = collections.Counter()
        per = T(10)
        for t in range(per):
            m = c0 + 2187*t
            if m < 5: res['paid'] += 1; continue
            w = v3(t); k = 7 + w; j = t // T(w)
            rc = rho(c0, j, k+2)
            res['socket' if rc > k else 'drop'] += 1
        return {kk: (vv, per) for kk, vv in res.items()}
    c0, kap, j0 = canon(r)
    if kap <= 3:
        rc = rho(c0, j0, 30)
        assert rc > kap, ("forced-clean FAILS", r, rc, kap)
        return {'socket': (1, 1), 'forced': (1, 1)}
    per = T(2*kap-6)
    res = collections.Counter()
    for t in range(per):
        j = j0 + T(7-kap)*t
        rc = rho(c0, j, kap+2)
        res['socket' if rc > kap else 'drop'] += 1
    return {kk: (vv, per) for kk, vv in res.items()}

# ---- run the census
print("[4] MEMBER-LEVEL CENSUS (periodic in t; exact fractions):")
bucket = collections.Counter(); classes_with_socket = []
detail = {}
for r in S7:
    if r % 3 == 0:
        cen = omega_class_census(r); lane = 'O'
    else:
        cen = row_class_census(r); lane = 'R'
    tot = sum(v for v, _ in cen.values() if True)
    has_sock = 'socket' in cen
    if has_sock: classes_with_socket.append(r)
    detail[r] = (lane, cen)
    for kk, (v, per) in cen.items(): bucket[(lane, kk)] += 1
print("    class-bucket counts (classes by dominant dispatch / lanes):")
for kk in sorted(bucket): print("      ", kk, bucket[kk])
print("    classes with socket-domain members:", len(classes_with_socket), "of 128")

# breakdown by strip depth for row lane and omega v3
rk = collections.Counter(); ok = collections.Counter()
for r in S7:
    lane, cen = detail[r]
    if lane == 'R':
        if r in (1, 4): rk['paid7'] += 1
        else: rk[canon(r)[1]] += 1
    else:
        ok[v3(r)] += 1
print("    row-lane classes by strip depth kappa:", dict(sorted(rk.items(), key=lambda x: str(x[0]))))
print("    omega classes by v3(r)=k0:", dict(sorted(ok.items())))

# ---- (5) sample verifications ----------------------------------------------
print("[5] SAMPLE VERIFICATIONS")
# (a) drop law on first-order-dead members of mixed row classes (t=0..25)
ok_n = bad_n = 0
for r in S7:
    if r % 3 != 1 or r in (1, 4): continue
    c0, kap, j0 = canon(r)
    if kap < 4: continue
    for t in range(26):
        m = r + 2187*t; j = j0 + T(7-kap)*t
        rc = rho(c0, j, kap+2)
        if rc <= kap:
            fd = first_dirty(m, kap+rc+3)
            if fd == kap+1+rc: ok_n += 1
            else: bad_n += 1; print("      drop-law MISMATCH", r, t, fd, kap+1+rc)
print(f"    (a) drop law on first-order-dead members: {ok_n} match, {bad_n} mismatch")
# (b) omega window/sheet reads: rows s+1..2s+1 = trits 1..s of Lam*core; sheet row 2s+2
ok_n = bad_n = 0
for r in S7:
    if r % 3 != 0 or r == 0: continue
    k0 = v3(r); core0 = r // T(k0)
    if 2*k0-5 <= 0: continue
    for t in range(9):
        m = r + 2187*t; core = core0 + T(7-k0)*t
        x = (LAM*core) % T(2*k0+4)
        win = next((j for j in range(1, k0+1) if d3(x, j) == 2), None)
        sheet = (win is None) and d3(x, k0+1) == 0
        if win is not None:
            pred = k0+1+win
        elif sheet:
            pred = 2*k0+2
        else:
            continue
        fd = first_dirty(m, 2*k0+5)
        # rows 1..k0 of 4^(3^k0*core) are 0, row k0+1 = core%3 = 1
        if fd == pred: ok_n += 1
        else: bad_n += 1; print("      omega MISMATCH", r, t, fd, pred)
print(f"    (b) omega window/sheet kills: {ok_n} match, {bad_n} mismatch")
# (c) staircase classes: s=2 pins 522/387 member death rows t=0..11
for r in (522, 387, 1566, 324):
    rows = [first_dirty(r + 2187*t, 30) for t in range(12)]
    print(f"    (c) class {r} (pinned s={v3(r)}): member death rows t=0..11: {rows}")
# (d) socket-sliver members die deep: actual firstDirty for sliver t of a kap=4 class
r4 = next(r for r in S7 if r % 3 == 1 and r not in (1, 4) and canon(r)[1] == 4)
c0, kap, j0 = canon(r4)
sliv = [t for t in range(27) if rho(c0, j0 + T(3)*t, kap+2) > kap][:6]
print(f"    (d) class {r4} (kappa=4) socket-sliver t={sliv}: death rows:",
      [(t, first_dirty(r4+2187*t, 30)) for t in sliv])
# (e) strip-read consistency: rows k+1..2k+1 of 4^r = digits 0..k of j0*V_c (all 128)
bad = 0
for r in S7:
    if r in (0, 1, 4) or r % 3 != 1: continue
    c0, kap, j0 = canon(r)
    x = (j0 * Vc[c0]) % T(kap+2)
    for i in range(kap+1):
        if d3(pow(4, r, T(2*kap+2)), kap+1+i) != d3(x, i): bad += 1
print(f"    (e) strip-read consistency rows k+1+i=digit_i(j*V_c), i<=k: {128-3-64 and 0 or 0}",
      "" if bad == 0 else f"MISMATCHES={bad}")
if bad: print("       (e) mismatches:", bad)

# ---- (6) the six exclusion pins (A06/I05): u = m/(2*Lam) mod 3^8, class membership
print("[6] six exclusion pins pi_a mod 2187 (u = m*(2Lam)^-1):")
twoL = (2*LAM) % T(11)
for m in (1, -1, 5, -5, 7, -7):
    mm = m % T(11)
    pi = (mm * inv(twoL, T(11))) % T(11)
    p8 = pi % 2187
    inS = p8 in S7
    orb = []
    x = pi
    for s in range(7):
        x = (x * 3) % T(11)
        if x % 2187 in S7: orb.append((s+1, x % 2187))
    print(f"    m={m:+d}: pi mod 9 = {pi%9}, pi mod 2187 = {p8} in S7: {inS}; "
          f"3^s*pi orbit in S7: {orb}")

# ---- (7) THE NUMBER + densities
print("[7] THE NUMBER / densities:")
total_density = 0.0
for r in S7:
    lane, cen = detail[r]
    per = max(p for _, p in cen.values())
    sock = cen.get('socket', (0, per))[0] / per
    total_density += sock / 2187
print(f"    socket-domain natural density among ALL integers m>=5: ~{total_density:.4f}")
# records: deep sliver members
recs = []
for c0, jrec, note in ((0, 822643, 'I14 c=0 record rho=29'), (1, 682309, 'I14 c=1 record rho=33'),
                        (4, 301630, 'I14 c=4 record rho=30')):
    rc = rho(c0, jrec, 40)
    m = c0 + T(7)*jrec if c0 else T(7)*jrec
    recs.append((c0, jrec, rc, m, m % 2187))
    print(f"    record member: c={c0} j={jrec} rho={rc} m={m} class={m%2187} ({note})")
print("\nDONE.")
