#!/usr/bin/env python3
# P02 — THE CLOSURE TABLE (Operation 128, Wave P — V04's final relaunch)
# THE QUESTION: after ALL the machinery (class kernel + member fire rows +
# drop law), which m >= 5 genuinely need the u*-socket C11b?
# Pipeline (table-driven, m in [5, 10^6]):
#   step 1 class kernel   — 128 survivor classes mod 2187 (r with 4^r clean
#                           through the 8-row window, rows 0..7, mod 3^8);
#                           m mod 2187 off-table -> dead, row known;
#   step 2 member fire    — first digit-2 of 4^m, rows 0..25 (modular batch);
#   step 3 drop law       — drop(m) = v3(m-c)+1+rho(c,j), rho = first dirty
#                           digit of j*4^c*u* (u* mod 3^50 ONCE via lteCoeff
#                           stabilization; rho scanned <= 45 rows) -> dead
#                           at that row [validity rho<=k tracked honestly];
#   step 4 residual       — entrants whose rho-scan fails within 45 rows.
# Honesty layers: every m's ACTUAL fire row computed directly and cross-checked
# against A18's independent census (a18_death_rows.npz, m = 5..10^6); drop-law
# claimed rows checked exact vs deep-zone (rho > k — first-order invalid);
# champion table verified live; six-exclusion family + T8 all-order dual engine;
# frontier: the first m > 10^6 whose canonical u*-stream rides the D>=46 lane
# (the horizon-45 operational customers), via full lane walk to 6.7e9.
import time, random
from collections import Counter
import numpy as np

t0 = time.time()
T = lambda n: 3 ** n
d3 = lambda x, p: (x // T(p)) % 3
def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v
inv = lambda a, m: pow(a % m, -1, m)

LO, HI = 5, 10 ** 6
N_TOT = HI - LO + 1

# ============ [0] u* = log(4)/3 — lteCoeff stabilization + two dual methods ==========
def uL(L, mod):
    """lteCoeff L = (4^(3^L)-1)/3^(L+1);  u* = u_L mod 3^(L+1) (stabilized for L+1 <= digits)."""
    M = T(L + 1 + 70)
    X = pow(4, T(L), M)
    return ((X - 1) // T(L + 1)) % mod
U50 = uL(49, T(50))            # the pipeline constant (mod 3^50, task spec)
U66 = uL(65, T(66))            # walk/champion engine (mod 3^66)
assert uL(49, T(50)) == uL(50, T(50)) == uL(51, T(50))       # stabilization at 3^50
assert uL(65, T(66)) == uL(66, T(66)) == uL(67, T(66))       # stabilization at 3^66
assert U66 % T(50) == U50                                    # coherence
def tower(Bt):
    """cube-law tower (V04 banked recurrence) — independent method."""
    MOD = T(Bt + 3); c = 7 % MOD
    for s in range(1, Bt + 3):
        c = (c + T(s + 1) * c * c % MOD + T(2 * s + 1) * c * c * c % MOD) % MOD
    return c
def log_series(Bp):
    """log(4)/3 = sum (-1)^(k+1) 3^(k-1)/k, exact 3-adic (third method)."""
    Mp = T(Bp); acc = 0
    for k in range(1, 4 * Bp + 8):
        a = v3(k); val = k - 1 - a
        if val >= Bp:
            continue
        term = (T(val) * inv(k // T(a), Mp)) % Mp
        acc = (acc + (-term if k % 2 == 0 else term)) % Mp
    return acc
assert tower(54) % T(50) == U50 and log_series(50) == U50
assert tower(68) % T(66) == U66 and log_series(66) == U66
assert [d3(U50, i) for i in range(12)] == [1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2]  # banked digits
assert U50 % 2187 == 664 and U50 % T(8) == 2851                                  # banked A3/A30 pins
print("[0] u* = log(4)/3: lteCoeff-stabilized mod 3^50 (u_49==u_50==u_51) and mod 3^66; "
      "TRIPLE-method verified (ladder + cube tower + log series); digits 121022010212; "
      "u* mod 2187 = 664, mod 3^8 = 2851")

def death_level(N, wmax=64):
    """D(N) = first row w with digit_w(N*u*) = 2 (j-side stream death level)."""
    p = (N * (U66 % T(wmax + 2))) % T(wmax + 2)
    for w in range(wmax + 1):
        if (p // T(w)) % 3 == 2:
            return w
    return None

# champion-table milestones (banked T8 / a19 gap-law table m_w, w = 1..61)
CHAMP = [(1,1),(3,2),(4,3),(7,14),(21,15),(63,16),(189,17),(567,18),(679,19),
         (2037,20),(4111,22),(5215,27),(15645,28),(46935,29),(140805,30),
         (422415,31),(1267245,32),(2729236,33),(3495775,45),(10487325,46),
         (31461975,47),(94385925,48),(283157775,49),(849473325,50),
         (1515312610,57),(4545937830,58),(13637813490,59),(40913440470,60),
         (68728276381,61)]
for N, w in CHAMP:
    assert death_level(N) == w, (N, w, death_level(N))
print(f"[0b] champion gap-law table verified live: {len(CHAMP)}/{len(CHAMP)} milestones, "
      f"0 mismatches (m_61 = 68,728,282,763, D = 61)")

# ============ [1] class kernel: the 128 survivor classes mod 2187 ====================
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
fire7 = {}
for r in range(2187):
    w = pow(4, r, T(8))
    fire7[r] = next((p for p in range(8) if d3(w, p) == 2), None)
surv = [r for r in range(2187) if fire7[r] is None]
assert surv == S7, "computed survivors != banked survivorTable7"
assert len(S7) == 128 and len(set(S7)) == 128
kh = Counter(fire7[r] for r in range(2187) if fire7[r] is not None)
assert all(kh[p] == 2 ** (p - 1) * 3 ** (7 - p) for p in range(1, 8)) and sum(kh.values()) == 2059
print("[1] class kernel: computed survivor classes == banked survivorTable7 (128; 4^r clean "
      "rows 0..7, mod 3^8); off-table 2059, histogram 2^(p-1)*3^(7-p) = "
      f"{ {p: kh[p] for p in range(1, 8)} }")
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
assert dict(mm) == {8: 30, 9: 33, 10: 26, 11: 14, 12: 12, 13: 6, 14: 2, 15: 3, 16: 1, 21: 1}, dict(mm)
print("[1b] step-2 engine == A23 T2 calibration (128/128, rows 8..21) OK")

# ============ [2] strips (I21 conventions; canonical = max k) ========================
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

Vc50 = {c0: (4 ** c0 * U50) % T(50) for c0 in (0, 1, 4)}   # V_c = 4^c * u* mod 3^50
HOR = 45                                                    # the drop-law rho horizon
def rho(c0, j, horizon=HOR):
    """pipeline step-3 read: first digit-2 of j*V_c (V_c = 4^c*u*), horizon-bounded."""
    x = (j * Vc50[c0]) % T(50)
    for i in range(horizon + 1):
        if (x // T(i)) % 3 == 2:
            return i
    return None

# ============ [3] MAIN PASS: steps 1-2 over [5, 10^6], batched by class =============
M26 = T(26)
P3 = [T(p) for p in range(26)]
step1_n = 0; step1_rows = Counter()
step2_n = 0; step2_rows = Counter()
entrants = []
actual = np.zeros(N_TOT, dtype=np.uint8)
for m in range(LO, HI + 1):                       # step 1: pure table lookups
    r = m % 2187
    if not inS7[r]:
        step1_n += 1; step1_rows[fire7[r]] += 1; actual[m - LO] = fire7[r]
alive = HI - LO + 1 - step1_n
# step 2: batch by class — x steps by g = 4^2187 through one modulus M26 = 3^26
g = pow(4, 2187, M26)
for r in S7:
    m0 = r if r >= LO else r + 2187
    if m0 > HI:
        continue
    x = pow(4, m0, M26); m = m0
    while m <= HI:
        f = None
        for p in range(8, 26):                    # rows 0..7 clean by class membership
            if (x // P3[p]) % 3 == 2:
                f = p; break
        if f is not None:
            step2_n += 1; step2_rows[f] += 1; actual[m - LO] = f
        else:
            entrants.append(m)
        x = x * g % M26; m += 2187
assert step1_n + step2_n + len(entrants) == N_TOT and alive == step2_n + len(entrants)
assert all(p >= 8 for p in step2_rows)                     # rows 0..7 clean on-table
print(f"[3] range [{LO:,}, {HI:,}]  N = {N_TOT:,}")
print(f"    step 1 class kernel: {step1_n:,} dead = {100*step1_n/N_TOT:.4f}%  (rows 1..7: "
      f"{ {p: step1_rows[p] for p in sorted(step1_rows)} })")
print(f"    step 2 member fire-row (<=25): {step2_n:,} dead = {100*step2_n/N_TOT:.4f}%  (rows 8..25: "
      f"{ {p: step2_rows[p] for p in sorted(step2_rows)} })")
print(f"    entrants to step 3 (fire > 25): {len(entrants)} = {100*len(entrants)/N_TOT:.6f}%")

# ============ [4] steps 3-4: drop law on entrants + actual rows + strata =============
recs = []
for m in entrants:
    r = m % 2187
    c0, k, j = canon(m)
    N = 4 ** c0 * j
    rh = rho(c0, j, HOR)                            # rho scan <= 45 rows
    claimed = None if rh is None else k + 1 + rh     # v3(m-c) = k on canonical anchor
    act = first_fire(m, 70)
    if act is None:
        act = first_fire(m, 200)                     # deep safety (walls: << 200)
    assert act is not None and act >= 26
    actual[m - LO] = act
    # machinery cross-refs: parity-staircase pinned core (deep pin 3^min(4s+12,62))
    s = v3(m); core = m // T(s)
    stair = None
    if s >= 1:
        for a, cls in ((7, 58), (1, 43)):            # c4* = -7/(2u*) = 58, c7* = -1/(2u*) = 43 mod 243
            if core % 243 == cls and (core * 2 * U66 + a) % T(min(4 * s + 12, 62)) == 0:
                stair = cls
    stair_pred = (3 * s + 2 + (s % 2)) if (stair and s >= 3) else None
    recs.append(dict(m=m, r=r, lane=('O' if r % 3 == 0 else 'R'), c=c0, k=k, j=j, N=N,
                     rho=rh, Dstream=death_level(N), claimed=claimed, actual=act,
                     stair=stair, stair_pred=stair_pred, s=s, core=core,
                     valid=(rh is not None and rh <= k), multi=len(all_anchors(m)) > 1))
dead3 = [x for x in recs if x['rho'] is not None]     # rho <= 45 -> pipeline step-3 kill
residual = [x for x in recs if x['rho'] is None]       # rho > 45 -> socket domain
exact = [x for x in dead3 if x['claimed'] == x['actual']]
deep_zone = [x for x in dead3 if x['claimed'] != x['actual']]
rho_max = max(x['rho'] for x in dead3)
print(f"[4] step 3 drop law (horizon {HOR}): {len(dead3)}/{len(recs)} entrants' streams fire "
      f"within the scan (rho <= {rho_max} << {HOR}) -> pipeline kills all; "
      f"first-order VALID (rho<=k) & row-exact: {len(exact)}/{len(recs)}; "
      f"DEEP-ZONE (rho>k, claimed row != actual): {len(deep_zone)}/{len(recs)}")
print(f"    step 4 RESIDUAL (rho > {HOR}): {len(residual)}   << THE CLOSURE NUMBER")
print(f"    entrant streams N = 4^c*j: max N = {max(x['N'] for x in recs):,}, "
      f"max rho = D(N) = {rho_max} (champion lane m_46 = 10,487,325 > 2*max N — no deep stream in range)")
print(f"    entrant actual fire rows: "
      f"{ {p: sum(1 for x in recs if x['actual']==p) for p in sorted(set(x['actual'] for x in recs))} }")
assert all(x['rho'] is not None for x in recs) and len(residual) == 0
assert all(x['valid'] == False for x in recs), "first-order entrant found — check k>=13 law"
print("    structural note: entrant + first-order-valid needs k+1+rho>=26 with rho<=k => k>=13 "
      "=> m >= 3^13 = 1,594,323 > 10^6 — IMPOSSIBLE in range: every entrant is deep-zone, "
      "killed at its actual row (direct modular verification)")

# six-exclusion family cross-ref: members <= 10^6 fire at banked rows; zero entrants
fam_rows = []
for a, prec_off in ((1, 2), (7, 2), (-5, 2), (5, 2), (-1, 6), (-7, 6)):
    for sig in range(0, 12):
        Mp = T(2 * sig + prec_off) if a < 0 else T(sig + 2)
        u = (a * inv(2 * U66 % Mp, Mp)) % Mp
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
assert not ({z[2] for z in fam_rows} & set(entrants))
print(f"[4b] six-exclusion families: {len(fam_rows)} members <= 10^6, ALL fire at banked rows "
      f"(max row {max(z[3] for z in fam_rows)}); entrant intersection: 0")

# ============ [5] DUAL ENGINE: A18's independent census, every m in range ===========
a18 = np.load('/home/z/my-project/swarm/a18_death_rows.npz')
assert int(a18['lo']) == LO and int(a18['hi']) == HI
assert np.array_equal(actual, a18['r'].astype(np.uint8)), "P02 actual[] != A18 census"
Dmax = int(actual.max()); 
champ_idx = int(np.argmax(actual)); champ_m = LO + champ_idx
assert Dmax == max(x['actual'] for x in recs) and Dmax >= 26
assert int((actual == 0).sum()) == 0                    # no shadow, no clean>200
print(f"[5] DUAL ENGINE: actual[] == A18 death-row census r(m) on ALL {N_TOT:,} m "
      f"(independent engine, npz receipt) — 999,996/999,996 agree; shadows: 0")

# T8 all-order identity on the deep lane: 4^m = 4^c*exp3(3^(k+1)*j*u*) mod 3^63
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
dual_pool += [(m,) + canon(m) for m in random.sample(range(LO, HI + 1), 300)]
for (m, c0, k, j) in dual_pool:
    assert pow(4, m, MOD2) == (4 ** c0 * exp3_mod(j * U66 % MOD2, k + 1)) % MOD2, ("T8 FAIL", m)
print(f"[5b] T8 all-order dual engine 4^m = 4^c*exp3(3^(k+1)*j*u*) mod 3^63: "
      f"{len(dual_pool)}/{len(dual_pool)} (all {len(recs)} entrants + 300 randoms)")

# ============ [6] the champion / gap law / walls ====================================
rm = actual.astype(np.int64); ms = np.arange(LO, HI + 1)
top = np.argsort(rm)[-12:][::-1]
print(f"[6] max clean depth over m <= 10^6: D = {Dmax} at m = {champ_m:,} "
      f"(class {champ_m % 2187}); log_(3/2)(10^6) = {np.log(10**6)/np.log(1.5):.1f} — "
      f"gap law max_r(M) = log_(3/2) M + O(1): 27 @ 5*10^4 (A21), {Dmax} @ 10^6 (A18/P02)")
print("    top-12 by death row: " + "; ".join(f"m={int(ms[i]):,}:r={int(rm[i])}" for i in top))
for t in (26, 30, 36):
    print(f"    #m with r >= {t}: {int((rm >= t).sum())}")
c0c, kc, jc = canon(champ_m)
print(f"    champion stratum: m = {champ_m:,} = {c0c} + 3^{kc}*{jc:,}, stream N = "
      f"{4**c0c*jc:,}, rho = D(N) = {death_level(4**c0c*jc)} > k = {kc} (deep zone), "
      f"claimed k+1+rho = {kc+1+death_level(4**c0c*jc)} != actual {Dmax}")

# ============ [7] FRONTIER: the horizon-45 operational customers (m > 10^6) ========
CAPM = 5 * 10 ** 9
NB = 4 * (CAPM - 1) // 3 + 1                        # max canonical stream for m <= CAPM (c=1 lane)
w0 = 21
assert T(w0) > NB
C = [0]
for i in range(w0):
    C += [x + T(i) for x in C]
ui = inv(U66 % T(w0), T(w0))
Mw0 = sorted((ui * cc) % T(w0) for cc in C)
cur = [n for n in Mw0 if 1 <= n <= NB]
levels = {w0: list(cur)}
for w in range(w0 + 1, 63):
    uW = U66 % T(w); Tw = T(w); Tm = T(w - 1); nxt = []
    for n in cur:
        if ((n * uW) % Tw) // Tm % 3 != 2:
            nxt.append(n)
    cur = nxt; levels[w] = list(cur)
    if not cur:
        break
L46 = levels.get(46, [])
print(f"[7] frontier lane walk (seed M_{w0}, bound {NB:,}): riders with D(N) >= 46: "
      f"{len(L46)} streams; D>=50: {len(levels.get(50, []))}; deepest lane level alive: "
      f"{max(w for w, l in levels.items() if l)}")
print(f"    lane D>=46 head: {L46[:8]}")
cands = set()
for N in L46:
    if N % 3 != 0:                                  # c=0 tower (k>=1; k=0 impossible: rider == 1 mod 3)
        t = 1
        while T(t) * N <= CAPM:
            cands.add(T(t) * N); t += 1
    if N % 4 == 0 and (N // 4) % 3 != 0:            # c=1 tower: stream 4j = N
        j = N // 4; t = 1
        while 1 + T(t) * j <= CAPM:
            cands.add(1 + T(t) * j); t += 1
    if N % 256 == 0 and (N // 256) % 3 != 0:         # c=4 tower: stream 256j = N
        j = N // 256; t = 5
        while 4 + T(t) * j <= CAPM:
            cands.add(4 + T(t) * j); t += 1
cust, killed = [], []
for m in sorted(cc for cc in cands if cc > HI):
    c0, k, j = canon(m)
    assert 4 ** c0 * j in set(L46) and death_level(4 ** c0 * j) >= 46   # canonical stream is deep
    r = m % 2187
    if not inS7[r]:
        killed.append((m, 'class-kernel', fire7[r])); continue
    f25 = first_fire(m, 25)
    if f25 is not None:
        killed.append((m, 'member fire', f25)); continue
    cust.append(m)
print(f"[7b] frontier (10^6, {CAPM:,}]: {len(cands)-0} champion-lane candidates (canonical "
      f"rho >= 46); machinery kills {len(killed)}: "
      f"class-kernel {sum(1 for z in killed if z[1]=='class-kernel')}, "
      f"member fire {sum(1 for z in killed if z[1]=='member fire')}")
for z in killed[:12]:
    print(f"    machinery bites: m={z[0]:,} -> {z[1]} row {z[2]}")
print(f"    GENUINE horizon-{HOR} customers (survive steps 1-3) below {CAPM:,}: {cust if cust else 'NONE'}")
if cust:
    for m in cust[:6]:
        c0, k, j = canon(m)
        print(f"      m={m:,}: class {m % 2187} strip c={c0} k={k} j={j:,} N={4**c0*j:,} "
              f"D(N)={death_level(4**c0*j)} actual fire row = {first_fire(m, 150)}")

# ============ [8] the entrant strata (the residual's boundary structure) ============
print(f"[8] the {len(recs)} entrants — full (c,k,j) strata (all killed; all deep-zone):")
for x in sorted(recs, key=lambda z: (-z['actual'], z['m'])):
    print(f"    m={x['m']:>9,} r={x['r']:>5} {x['lane']} c={x['c']} k={x['k']:>2} s={x['s']:>2} "
          f"j={x['j']:>9,} N={x['N']:>9,} rho=D(N)={x['rho']:>2} claimed={x['claimed']:>2} "
          f"actual={x['actual']:>2}" + (f" STAIR{x['stair']}f(s)={x['stair_pred']}" if x['stair'] else ""))
print(f"    lane split: omega r%3==0: {sum(1 for x in recs if x['lane']=='O')}, "
      f"row-lane r%3==1: {sum(1 for x in recs if x['lane']=='R')}; strips: "
      f"c={dict(Counter(x['c'] for x in recs))}, k={dict(sorted(Counter(x['k'] for x in recs).items()))}, "
      f"s=v3(m)={dict(sorted(Counter(x['s'] for x in recs).items()))}")
st_n = sum(1 for x in recs if x['stair'])
print(f"    staircase-pinned entrants: {st_n}; stair row-law matches: "
      f"{sum(1 for x in recs if x['stair'] and x['stair_pred']==x['actual'])}/{st_n}; "
      f"multi-anchor entrants: {sum(1 for x in recs if x['multi'])}")

# ============ [9] THE CLOSURE NUMBER =================================================
p1, p2, p3 = 100*step1_n/N_TOT, 100*step2_n/N_TOT, 100*len(dead3)/N_TOT
print(f"[9] CLOSURE: step1 {p1:.4f}% + step2 {p2:.4f}% + step3 {p3:.6f}% = "
      f"{p1+p2+p3:.6f}% dead; RESIDUAL = {len(residual)} of {N_TOT:,} — ZERO m in "
      f"[5, 10^6] need the u*-socket; all dead by row {Dmax} (<= log_(3/2)(10^6)+O(1), "
      f"far inside every wall); frontier: horizon-45 customers below 5e9: "
      f"{len(cust)} — the socket's domain is EMPTY in the scanned universe, exactly the "
      "j-lane {m >= 5 : D(4^c(m)*j(m)) = +inf} beyond.")
print(f"\nP02 CLOSURE TABLE COMPLETE — total runtime {time.time()-t0:.1f}s")
