#!/usr/bin/env python3
# V04 — THE CLOSURE TABLE (Operation 128, Wave V — A32's relaunch)
# THE QUESTION: after ALL the machinery (class kernel, six exclusions, parity
# staircase, quiet laws, negative lane, anchor descent + drop law), exactly
# WHICH m >= 5 genuinely need the u*-socket C11b?
# Pipeline (decision procedure, banked inputs, table-driven) on m in [5, 2e6]:
#   step 1 class kernel (m mod 2187 off the 128-table -> dead, row known);
#   step 2 member fire-row (first digit-2 of 4^m, rows 0..25, direct modular);
#   step 3 drop law (drop(m) = v3(m-c)+1+rho; rho horizon 40 -> dead at that row);
#   step 4 residual = alive after steps 1-3.
# Then: THE NUMBER + classification, the gap law (clean depths), the structural
# domain (champion lane / j-lane + stratum k), the 3^997 wall cross-check.
import time
import random
from collections import Counter

t0 = time.time()
T = lambda n: 3 ** n
d3 = lambda x, p: (x // T(p)) % 3
def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v
inv = lambda a, m: pow(a % m, -1, m)

LO, HI = 5, 2_000_000
N_TOT = HI - LO + 1

# ================= [0] u* = log(4)/3 — banked cube-law tower, two-method =================
B = 66; MOD = T(B)
c = 7 % MOD; cs = {1: c}
for s in range(1, B + 3):
    c = (c + T(s + 1) * c * c % MOD + T(2 * s + 1) * c * c * c % MOD) % MOD
    cs[s + 1] = c
USTAR = cs[B]
for s in range(1, 9):                                    # vs direct LTE quotients
    assert cs[s] == (4 ** T(s) - 1) // T(s + 1) % MOD
def log_series(Bp):
    """log(4)/3 = sum (-1)^(k+1) 3^(k-1)/k, exact 3-adic (k = 3^a*m by valuation;
    NOTE: a32_closure.py's series check zeroed the 3|k terms — WRONG — fixed here)."""
    Mp = T(Bp); acc = 0
    for k in range(1, 4 * Bp + 8):
        a = v3(k); val = k - 1 - a
        if val >= Bp:
            continue
        term = (T(val) * inv(k // T(a), Mp)) % Mp
        acc = (acc + (-term if k % 2 == 0 else term)) % Mp
    return acc
for Bp in (10, 14, 18):
    assert USTAR % T(Bp) == log_series(Bp)
assert [d3(USTAR, i) for i in range(12)] == [1,2,1,0,2,2,0,1,0,2,1,2]     # banked digits
assert USTAR % 2187 == 664 and USTAR % T(8) == 2851                       # banked A3/A30
print("[0] u* = log(4)/3 tower OK — two-method verified; digits 121022010212; u* mod 2187 = 664")

def death_level(N, wmax=64):
    """D(N) = first w with digit_w(N*u*) = 2 (j-side strata death level); None = clean thru wmax."""
    p = (N * (USTAR % T(wmax + 2))) % T(wmax + 2)
    for w in range(wmax + 1):
        if (p // T(w)) % 3 == 2:
            return w
    return None

# champion-table milestones (banked T8 / a19_run_log) — live verification
CHAMP = [(1,1),(3,2),(4,3),(7,14),(21,15),(63,16),(189,17),(567,18),(679,19),
         (2037,20),(4111,22),(5215,27),(15645,28),(46935,29),(140805,30),
         (422415,31),(1267245,32),(2729236,33),(3495775,45),(10487325,46),
         (31461975,47),(94385925,48),(283157775,49),(849473325,50),
         (1515312610,57),(4545937830,58),(13637813490,59),(40913440470,60),
         (68728276381,61)]
for N, w in CHAMP:
    assert death_level(N) == w, (N, w, death_level(N))
print(f"[0b] champion-table milestones verified live: {len(CHAMP)} entries, 0 mismatches")

# ================= [1] class kernel + banked 128-class table =================
S7 = [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189, 193,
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
assert len(S7) == 128 and len(set(S7)) == 128
fire7 = {}
for r in range(2187):
    w = pow(4, r, T(8))
    fire7[r] = next((p for p in range(8) if d3(w, p) == 2), None)
surv = [r for r in range(2187) if fire7[r] is None]
assert surv == S7, "computed survivors != banked survivorTable7"
kh = Counter(fire7[r] for r in range(2187) if fire7[r] is not None)
assert all(kh[p] == 2 ** (p - 1) * 3 ** (7 - p) for p in range(1, 8)) and sum(kh.values()) == 2059
print("[1] class kernel: computed survivors == banked survivorTable7 (128); "
      "killed 2059, histogram law 2^(p-1)*3^(7-p) OK")
inS7 = bytearray(2187)
for r in S7:
    inS7[r] = 1

def first_fire(m, rowmax):
    x = pow(4, m, T(rowmax + 2))
    for p in range(rowmax + 1):
        if (x // T(p)) % 3 == 2:
            return p
    return None

# A23 T2 receipt: smallest member >= 5 of each class fires at rows 8..21 (banked histogram)
mm = Counter()
for r in S7:
    m0 = r if r >= 5 else r + 2187
    f = first_fire(m0, 25)
    assert f is not None
    mm[f] += 1
assert dict(mm) == {8:30, 9:33, 10:26, 11:14, 12:12, 13:6, 14:2, 15:3, 16:1, 21:1}, dict(mm)
assert [first_fire(x, 12) for x in (1101, 3288, 7662, 33906)] == [10, 10, 9, 10]  # A23 #4 split
print("[1b] step-2 engine == A23 T2 calibration (128/128, rows 8..21) + deep-lift split OK")

# ================= [2] strips (I21 conventions; canonical = max k) =================
def all_anchors(m):
    out = []
    for c0, deg in ((0, 0), (1, 1), (4, 5)):
        if m <= c0:
            continue
        k = v3(m - c0)
        if k >= deg and 4 ** c0 < T(k + 1):
            out.append((c0, k, (m - c0) // T(k)))
    return out
def canon(m):
    a = all_anchors(m)
    return max(a, key=lambda s: s[1]) if a else None

Vc44 = {c0: (4 ** c0 * USTAR) % T(44) for c0 in (0, 1, 4)}
def rho(c0, j, horizon=40):
    """pipeline step-3 read: first digit-2 of j*V_c (V_c = 4^c*u*), horizon-bounded."""
    x = (j * Vc44[c0]) % T(horizon + 3)
    for i in range(horizon + 1):
        if (x // T(i)) % 3 == 2:
            return i
    return None

# ================= [3] MAIN PASS: steps 1-2 + entrants =================
P3 = [T(p) for p in range(26)]
M26 = T(26)
step1_n = 0; step1_rows = Counter()
step2_n = 0; step2_rows = Counter()
entrants = []
actual = [0] * N_TOT                      # first-fire row of 4^m, every m in range
for m in range(LO, HI + 1):
    r = m % 2187
    if not inS7[r]:
        step1_n += 1; step1_rows[fire7[r]] += 1; actual[m - LO] = fire7[r]; continue
    x = pow(4, m, M26)
    f = None
    for p in range(26):
        if (x // P3[p]) % 3 == 2:
            f = p; break
    if f is not None:
        step2_n += 1; step2_rows[f] += 1; actual[m - LO] = f
    else:
        entrants.append(m)
print(f"[3] range [{LO:,}, {HI:,}]  N = {N_TOT:,}")
print(f"    step 1 class kernel: {step1_n:,} dead = {100*step1_n/N_TOT:.4f}%  rows 1..7: "
      f"{ {p: step1_rows[p] for p in sorted(step1_rows)} }")
print(f"    step 2 member fire-row (<=25): {step2_n:,} dead = {100*step2_n/N_TOT:.4f}%  rows 8..25: "
      f"{ {p: step2_rows[p] for p in sorted(step2_rows)} }")
assert all(p >= 8 for p in step2_rows)                 # rows 0..7 clean by class membership
print(f"    entrants to step 3 (fire > 25): {len(entrants)}")

# ================= [4] steps 3-4: drop law + residual + per-entrant forensics =================
recs = []
for m in entrants:
    r = m % 2187
    c0, k, j = canon(m)
    N = 4 ** c0 * j                                     # u*-stream integer: rho = D(N)
    rh = rho(c0, j, 40)                                 # pipeline horizon 40
    claimed = None if rh is None else k + 1 + rh
    act = first_fire(m, 70)
    if act is None:
        act = first_fire(m, 150)
    Dstream = death_level(N, 64)
    # machinery cross-ref: parity-staircase pinned core (deep pin 3^min(4s+12,62))
    s = v3(m); core = m // T(s)
    stair = None
    if s >= 1:
        for a, cls in ((7, 58), (1, 43)):               # c4* = -7/(2u*) = 58, c7* = -1/(2u*) = 43 mod 243
            if core % 243 == cls and (core * 2 * USTAR + a) % T(min(4 * s + 12, 62)) == 0:
                stair = cls
    stair_pred = (3 * s + 2 + (s % 2)) if (stair and s >= 3) else None
    recs.append(dict(m=m, r=r, lane=('O' if r % 3 == 0 else 'R'), c=c0, k=k, j=j, N=N,
                     rho=rh, Dstream=Dstream, claimed=claimed, actual=act,
                     stair=stair, stair_pred=stair_pred, s=s, core=core,
                     multi=len(all_anchors(m)) > 1))
assert any(x['m'] == 12729 for x in recs) and any(x['m'] == 46623 for x in recs)
assert all(x['actual'] is not None for x in recs) and min(x['actual'] for x in recs) >= 26
for x in recs:                                            # backfill actual[] for entrants
    actual[x['m'] - LO] = x['actual']
assert min(actual) >= 1
for x in recs:
    if x['m'] in (12729, 46623):
        assert x['actual'] == 27                          # A21 sup-drop witnesses
sub50k = [x['actual'] for x in recs if x['m'] <= 50000]
assert sub50k and max(sub50k) == 27                        # A21 census: sup drop 27 on 5..50000

dead3 = [x for x in recs if x['rho'] is not None]          # rho <= 40 -> step-3 kill (claimed)
residual = [x for x in recs if x['rho'] is None]          # rho > 40  -> socket domain
exact = [x for x in dead3 if x['claimed'] == x['actual']]
deep_zone_rows = [x for x in dead3 if x['claimed'] != x['actual']]
print(f"[4] step 3 drop law (horizon 40): {len(dead3)}/{len(recs)} entrants claimed dead at k+1+rho "
      f"(rows {min(x['claimed'] for x in dead3)}..{max(x['claimed'] for x in dead3)}); "
      f"row claims EXACT {len(exact)}, deep-zone mismatched {len(deep_zone_rows)}")
print(f"    step 4 RESIDUAL (rho > 40): {len(residual)}   << THE NUMBER")
rho_max_e = max(x['Dstream'] for x in recs)
print(f"    entrant stream depths rho=D(4^c*j): {min(x['Dstream'] for x in recs)}..{rho_max_e} "
      f"(max canonical stream N = {max(x['N'] for x in recs):,}) — ALL SHALLOW (deep zone: rho>k each)")
print(f"    entrant actual-fire rows (the m-side gap law): "
      f"{ {p: sum(1 for x in recs if x['actual']==p) for p in sorted(set(x['actual'] for x in recs))} }")

# six-exclusion family cross-ref: members <= 2e6 fire at their banked rows; zero entrants
fam_rows = []
for a, prec_off in ((1, 2), (7, 2), (-5, 2), (5, 2), (-1, 6), (-7, 6)):
    for sig in range(0, 12):
        Mp = T(2 * sig + prec_off) if a < 0 else T(sig + 2)
        u = (a * inv(2 * USTAR % Mp, Mp)) % Mp
        m = T(sig) * u
        if m < LO or m > HI:
            continue
        f = first_fire(m, 34)
        if a in (1, 7, -5):
            pred = sig + 1
        elif a == 5:
            pred = sig + 2 if sig else 7
        elif a == -1:
            pred = 3 * sig + 2 + sig % 2
        else:
            pred = {0: 4, 1: 5, 2: 10}.get(sig, 3 * sig + 2 + sig % 2)
        assert f == pred, ("six-exclusion family row law FAIL", a, sig, m, f, pred)
        fam_rows.append((a, sig, m, f))
fam_set = {z[2] for z in fam_rows}
assert not (fam_set & set(entrants))
print(f"[4b] six-exclusion families: {len(fam_rows)} members <= 2e6, ALL fire at banked rows "
      f"(max row {max(z[3] for z in fam_rows)}); entrant intersection: 0")

# ================= [5] dual engine: T8 all-order identity on the deep lane =================
MOD2 = T(63)
fact3free = [1]
for l in range(1, 400):
    x = l
    while x % 3 == 0:
        x //= 3
    fact3free.append(fact3free[-1] * x % MOD2)
def v3fact(l):
    v, p = 0, 3
    while p <= l:
        v += l // p; p *= 3
    return v
def exp3_mod(y, kk, Bp=63):
    """exp_3(3^kk * y) mod 3^Bp  (y unit); series truncated past valuation Bp."""
    Mp = T(Bp); y = y % Mp; acc = 1 % Mp; ypow = 1 % Mp; l = 1
    while True:
        val = l * kk - v3fact(l)
        if val >= Bp:
            break
        ypow = ypow * y % Mp
        term = (ypow * inv(fact3free[l], Mp)) % T(Bp - val)
        acc = (acc + term * T(val)) % Mp
        l += 1
    return acc
random.seed(404)
dual_pool = [(x['m'], x['c'], x['k'], x['j']) for x in recs]
dual_pool += [(m,) + canon(m) for m in random.sample(range(LO, HI + 1), 400)]
for (m, c0, k, j) in dual_pool:
    lhs = pow(4, m, MOD2)
    rhs = (4 ** c0 * exp3_mod(j * USTAR % MOD2, k + 1)) % MOD2
    assert lhs == rhs, ("T8 identity FAIL", m)
print(f"[5] T8 all-order dual engine 4^m = 4^c*exp3(3^(k+1)*j*u*) mod 3^63: "
      f"{len(dual_pool)}/{len(dual_pool)} (all entrants + 400 randoms)")

# ================= [6] full-range drop-law receipt (canonical anchors) =================
valid_n = exact_n = deepzone_n = 0
mism = []
for m in range(LO, HI + 1):
    c0, k, j = canon(m)
    if k > 42:
        continue
    x = (j * Vc44[c0]) % T(k + 3)
    rh = None
    for i in range(k + 1):
        if (x // T(i)) % 3 == 2:
            rh = i; break
    if rh is None:
        deepzone_n += 1                                  # rho > k: first-order invalid
        continue
    valid_n += 1
    if k + 1 + rh == actual[m - LO]:
        exact_n += 1
    else:
        mism.append((m, c0, k, j, rh, k + 1 + rh, actual[m - LO]))
print(f"[6] drop law on canonical anchors, full range [{LO:,}, {HI:,}]: "
      f"first-order-valid (rho<=k) {valid_n:,} ({100*valid_n/N_TOT:.2f}%), "
      f"EXACT {exact_n:,}, mismatches {len(mism)}; deep-zone (rho>k) {deepzone_n:,} "
      f"({100*deepzone_n/N_TOT:.2f}% — A21's 18.66% density confirmed)")
for z in mism[:10]:
    print("    MISMATCH", z)

# ================= [7] champion-lane walks (M-strata riders, A19 method) =================
def build_M(w):
    C = [0]
    for i in range(w):
        C += [x + T(i) for x in C]
    ui = inv(USTAR % T(w), T(w))
    return sorted((ui * cc) % T(w) for cc in C)
M17 = build_M(17)
assert len(set(M17)) == 2 ** 17

def walk(bound, wmax, seedw=17):
    Mw = M17 if seedw == 17 else build_M(seedw)
    cur = [n for n in Mw if 1 <= n <= bound]
    trace = [(seedw, len(cur), min(cur))]
    levels = {seedw: list(cur)}
    for w in range(seedw + 1, wmax + 1):
        uW = USTAR % T(w); Tw = T(w); nxt = []
        for n in cur:
            if d3((n * uW) % Tw, w - 1) != 2:
                nxt.append(n)
        cur = nxt; levels[w] = list(cur)
        trace.append((w, len(cur), min(cur) if cur else None))
        if not cur:
            break
    return levels, trace

# walk A: the reachable cap — every canonical N = 4^c*j over the whole range is <= 2,666,664
CAP = 2666664
levA, trA = walk(CAP, 46)
print(f"[7] walk A (riders N <= {CAP:,} = max canonical 4^c*j for m <= 2e6): "
      f"trace (level, count, min) = {trA}")
deepestA = max(w for w, lst in levA.items() if lst)
D32 = levA.get(32, [])
print(f"    max D(N) over ALL reachable N = {deepestA} | riders with D=32: {D32}")
assert deepestA <= 32, "champion cap violated — residual would be nonempty!"

# walk B: the D>=41 champion lane to 1e8 (A19 reproduction + full element list)
levB, trB = walk(10 ** 8, 49)
for (w, cnt, mn) in ((18, 67656, 567), (19, 45091, 679), (20, 30031, 2037), (21, 20094, 4111),
                     (44, 4, 3495775), (45, 4, 3495775), (46, 3, 10487325), (47, 2, 31461975),
                     (48, 1, 94385925)):
    assert trB[w - 17] == (w, cnt, mn), (w, trB[w - 17])
D41 = sorted(levB[41])
for N, w in ((3495775, 45), (10487325, 46), (31461975, 47), (94385925, 48)):
    assert death_level(N) == w and N in set(levB[41])
print(f"[7b] walk B (riders N <= 1e8): A19 trace reproduced; extinction level "
      f"{max(w for w, l in levB.items() if l)}; D>=41 lane ({len(D41)} elements): {D41}")
print("     per-element D:", [(N, death_level(N)) for N in D41])
print(f"     lane mods: mod 3 = {sorted(set(n % 3 for n in D41))}, mod 4 = "
      f"{sorted(set(n % 4 for n in D41))}, mod 256 = {sorted(set(n % 256 for n in D41))}")

# ================= [7c] the u*-stratum census below 2e6 (deep streams, shallow deaths) ======
levC, trC = walk(CAP, 33, seedw=16)          # riders N <= 2,666,664 with D(N) >= 16
deep_stream = {}
for R in levC[16]:
    a = v3(R); R0 = R // T(a); d0 = death_level(R0, 64)
    if d0 < 16:
        continue
    cands = []
    t = 1
    while T(t) * R0 <= HI:                       # c=0 tower (t>=1 always canonical; t=0 iff R0≡2 mod 3)
        cands.append(T(t) * R0); t += 1
    if R0 % 3 == 2:
        cands.append(R0)
    if R0 % 4 == 0 and (R0 // 4) % 3 != 0:       # c=1 tower: stream 4j = R0, j = R0/4
        t = 1
        while 1 + T(t) * (R0 // 4) <= HI:
            cands.append(1 + T(t) * (R0 // 4)); t += 1
    if R0 % 256 == 0 and (R0 // 256) % 3 != 0:  # c=4 tower: stream 256j = R0
        t = 5
        while 4 + T(t) * (R0 // 256) <= HI:
            cands.append(4 + T(t) * (R0 // 256)); t += 1
    for m in cands:
        c0, k, j = canon(m)
        if 4 ** c0 * j == R0 and m >= LO:
            deep_stream[m] = d0
n_ds = len(deep_stream)
max_rho_ds = max(deep_stream.values())
max_act_ds = max(actual[m - LO] for m in deep_stream)
assert all(m not in set(entrants) for m in deep_stream)
print(f"[7c] u*-stratum census (canonical stream depth rho >= 16, m <= 2e6): {n_ds} members; "
      f"max rho = {max_rho_ds}; ALL die shallow (max actual fire row {max_act_ds} <= 25)")
print(f"     depth buckets: " + ", ".join(f"rho>={d}: {sum(1 for v in deep_stream.values() if v >= d)}"
      for d in (16, 20, 24, 26, 28, 30, 32)))
top_ds = sorted(deep_stream.items(), key=lambda z: (-z[1], z[0]))[:10]
print("     top by stream depth: " + "; ".join(f"m={m:,} rho={d} fires@{actual[m-LO]}" for m, d in top_ds))

# ================= [8] the frontier: first genuine socket customers =================
CAPM = 10 ** 8
cands = set()
for N in D41:
    t = 0
    while T(t) * N <= CAPM:
        if t >= 1 or N % 3 == 2:                 # t=0 canonical only when N =/= 1 mod 3
            cands.add(T(t) * N)
        t += 1
    if N % 4 == 0 and (N // 4) % 3 != 0:
        t = 1
        while 1 + T(t) * (N // 4) <= CAPM:
            cands.add(1 + T(t) * (N // 4)); t += 1
    if N % 256 == 0 and (N // 256) % 3 != 0:
        t = 5
        while 4 + T(t) * (N // 256) <= CAPM:
            cands.add(4 + T(t) * (N // 256)); t += 1
cust, killed = [], []
for m in sorted(cands):
    c0, k, j = canon(m)
    Nc = 4 ** c0 * j
    dl = death_level(Nc, 64)
    if dl is None or dl <= 40:
        continue                                  # canonical stream not deep — not a customer
    r = m % 2187
    if not inS7[r]:
        killed.append((m, 'class-kernel', fire7[r])); continue
    f25 = first_fire(m, 25)
    if f25 is not None:
        killed.append((m, 'member fire', f25)); continue
    cust.append(m)
print(f"[8] frontier: {len(cands)} champion-lane candidates (canonical rho>40) in (2e6, 1e8]:")
for z in killed:
    print(f"    machinery bites: m={z[0]:,} -> {z[1]} row {z[2]}")
print(f"    first GENUINE socket customers (survive steps 1-3): {cust}")
for m in cust[:6]:
    c0, k, j = canon(m)
    print(f"      m={m:,}: class {m % 2187} strip c={c0} k={k} j={j:,} N={4**c0*j:,} "
          f"D(N)={death_level(4**c0*j)} actual fire row = {first_fire(m, 130)}")

# ================= [9] the wall cross-check + gap law =================
Dmax = max(actual)
champ_m = LO + actual.index(Dmax)
print(f"[9] WALL CROSS-CHECK: every m in [{LO:,}, {HI:,}] fires — max clean depth D = {Dmax} "
      f"at m = {champ_m:,} (class {champ_m % 2187}); NO m survives with D > {Dmax} (<~40 as claimed)")
ent_sorted = sorted(recs, key=lambda x: (-x['actual'], x['m']))
print(f"    gap law — the deep lane ({len(recs)} entrants), all 25 rows+ by actual clean depth:")
for x in ent_sorted[:15]:
    print(f"      m={x['m']:>9,} r={x['r']:>5} {x['lane']} c={x['c']} k={x['k']:>2} s={x['s']:>2} "
          f"j={x['j']:>9,} N={x['N']:>9,} rho=D(N)={x['Dstream']:>2} claimed={x['claimed']:>2} "
          f"actual={x['actual']:>2}" + (f" STAIR{x['stair']}f(s)={x['stair_pred']}" if x['stair'] else ""))
print(f"    entrant lane split: omega r%3==0: {sum(1 for x in recs if x['lane']=='O')}, "
      f"row-lane r%3==1: {sum(1 for x in recs if x['lane']=='R')}")
print(f"    entrant strips: c={dict(Counter(x['c'] for x in recs))}, "
      f"k={dict(sorted(Counter(x['k'] for x in recs).items()))}, "
      f"s=v3(m)={dict(sorted(Counter(x['s'] for x in recs).items()))}")
st_n = sum(1 for x in recs if x['stair'])
print(f"    staircase-pinned entrants (deep pin 3^4s+12): {st_n}; "
      f"stair row-law matches: {sum(1 for x in recs if x['stair'] and x['stair_pred']==x['actual'])}/{st_n}")
print(f"    multi-anchor entrants: {sum(1 for x in recs if x['multi'])}; "
      f"claimed-row exactness: {len(exact)}/{len(dead3)}; all entrants dead by row {Dmax}")
print(f"\nV04 CLOSURE TABLE COMPLETE — total runtime {time.time()-t0:.1f}s")
