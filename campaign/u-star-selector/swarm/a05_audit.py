#!/usr/bin/env python3
"""A05 — ADVERSARIAL AUDIT of the I14 DROP CLOSED FORM (Operation 128, Wave A).

Target: drop(m) = v3(m-c) + 1 + rho(c,j),  m = c + 3^k*j,  rho(c,j) = first dirty
digit of j*4^c*u*,  u* = log(4)/3.  I14 certified 2437/2437 on m in 5..3000.

AUDIT PLAN:
 (1) extend to m in 5..200000 — count mismatches (two independent drop algorithms)
 (2) quadratic fallback drop(7*3^k) = 2k+2 — verify k=0..45, explain symbolically
 (3) u* to 106 digits THREE ways: lteCoeff cube-lift recurrence (repo def),
     digit-by-digit Hensel lift of x with exp3(3x)=4, 3-adic log series
 (4) rho sup growth to 1e6 for c=0,1,4 — replicate I14's table exactly
 (5) honest bound: drop(m) <= k+1+f(c,j) with f computable — exact shape
"""
import json, time, random
from collections import Counter

T0 = time.time()
def el(): return round(time.time() - T0, 1)

# ---------------- helpers ----------------
P = [3**i for i in range(260)]
def p3(e): return P[e] if e < len(P) else 3**e
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1
def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds
DEG = {0: 0, 1: 1, 4: 5}

print("=" * 78)
print("A05 ADVERSARIAL AUDIT — drop closed form")
print("=" * 78)

# ================================================================
# SECTION 1 — u* THREE WAYS, 106 digits
# ================================================================
ND = 105                       # certify digits 0..105
W  = P[ND + 1]                 # 3^106

# (a) 3-adic log series: u* = log(1+3)/3 = sum_{n>=1} (-1)^(n+1) 3^(n-1)/n
u_log = 0
nterms = 0
for n in range(1, 8 * (ND + 1)):
    m2, s = n, 0
    while m2 % 3 == 0: m2 //= 3; s += 1
    e = n - 1 - s
    if e >= ND + 1: continue          # e(n) can DIP at 3|n (n-1-v3(n)); never break
    t = (P[e] * pow(m2, -1, W)) % W
    u_log = (u_log + (t if n % 2 == 1 else -t)) % W
    nterms += 1
assert u_log % 3 == 1

# (b) lteCoeff cube-lift recurrence (repo GSTCanonicalTailLTE.lean def):
#     lteCoeff 0 = 1; lteCoeff (r+1) = lteCoeff r + 3^(r+1)*c^2 + 3^(2r+1)*c^3
#     exact identity 4^(3^r) = 1 + 3^(r+1) * lteCoeff r;  lteCoeff L = u* mod 3^(L+1)
c = 1
for r in range(ND):
    t1 = P[r + 1] if r + 1 <= ND else 0          # powers >= 3^106 vanish mod W
    t2 = P[2 * r + 1] if 2 * r + 1 <= ND else 0
    c = (c + t1 * c * c + t2 * c * c * c) % W
u_lte = c
# receipt: direct LTE quotient at L = ND must equal the recurrence
xq = pow(4, P[ND], P[2 * ND + 2])
u_dir = ((xq - 1) // P[ND + 1]) % W
assert u_lte == u_dir, "lteCoeff recurrence != direct LTE quotient"
print(f"[1b] lteCoeff recurrence == direct LTE quotient at L={ND}: OK ({nterms} log-series terms used in (a))")

# (c) digit-by-digit Hensel lift of x with exp3(3x) = 4.
#     exp3(3x) = R^x with R = exp3(3) (exact 3-adic identity, x integer at each stage).
B = ND + 8; RB = P[B]
R = 1; mfree = 1; s = 0        # R = sum 3^n/n!, track n! = 3^s * mfree
for n in range(1, 8 * B):
    mm = n
    while mm % 3 == 0: mm //= 3; s += 1
    mfree = (mfree * pow(mm, -1, RB)) % RB
    if n - s >= B:
        if n > 6 * B: break
        continue
    R = (R + P[n - s] * pow(mfree, -1, RB)) % RB
xh = 1                          # u* = 1 mod 3
for n in range(1, ND + 1):
    for t in (0, 1, 2):
        cand = xh + t * P[n]
        if pow(R, cand, P[n + 2]) == 4:
            xh = cand; break
    else:
        raise AssertionError(f"Hensel lift failed at digit {n}")
u_hensel = xh % W
# closure receipt: exp3(3*u*) == 4 mod 3^107 and R itself = exp3(3)
assert pow(R, u_hensel, P[ND + 2]) == 4 % P[ND + 2]
print(f"[1c] Hensel lift of exp3(3x)=4 done to digit {ND}; closure pow(R,u*,3^{ND+3})==4: OK")

# three-way agreement
assert u_log == u_lte == u_hensel, "THREE-WAY u* DISAGREEMENT"
u_star = u_log
u_digits = digits3(u_star, ND + 1)
print(f"[1 ] u* three-way agreement (log series / lteCoeff cube-lift / Hensel): OK, {ND+1} digits")
print(f"     u* digits[0:24] = {u_digits[:24]}")

# stabilization receipt: u_L = (4^(3^L)-1)/3^(L+1) == u* mod 3^(L+1), L = 0..105
stab_ok = True
for L in range(ND + 1):
    uL = ((pow(4, P[L], P[L + ND + 2]) - 1) // P[L + 1]) % W
    if (uL - u_star) % P[min(L + 1, ND + 1)] != 0:
        stab_ok = False; print(f"     STABILIZATION FAIL at L={L}")
assert stab_ok
print(f"[1 ] u_L == u* mod 3^(L+1) for all L in 0..{ND}: OK ( strengthened Law 6 )")

V = {cc: pow(4, cc, W) * u_star % W for cc in (0, 1, 4)}
def rho(cc, j):
    r = first_dirty((j * V[cc]) % W, ND + 1)
    return ND + 1 if r < 0 else r

# I14 JSON receipts for u*
IJ = json.load(open('/home/z/my-project/swarm/I14-data.json'))
assert digits3(u_star, 60) == IJ['u_star']['digits60'], "u* digits60 != I14"
for cc in (0, 1, 4):
    assert digits3(V[cc], 40) == IJ['u_star']['V_digits40'][str(cc)], f"V_{cc} != I14"
assert rho(0, 1) == IJ['u_star']['rho_c1']['c0'] and rho(1, 1) == IJ['u_star']['rho_c1']['c1'] \
   and rho(4, 1) == IJ['u_star']['rho_c1']['c4']
# rho table receipt (all j<=2000, 3!|j)
rt_ok = rt_n = 0
for cc in ('0', '1', '4'):
    for js, rs in IJ['rho_table_j_le_2000'][cc].items():
        j = int(js); rt_n += 1
        if rho(int(cc), j) == rs: rt_ok += 1
print(f"[1 ] I14 receipts: u* digits60 OK, V_c digits40 OK, rho(c,1) OK, rho table j<=2000: {rt_ok}/{rt_n} OK")

# ================================================================
# SECTION 2 — drop table 5..200000 (algorithm A: running accumulator mod 3^64)
# ================================================================
M1 = P[64]
NMAX = 200000
drops = [0] * (NMAX + 1)
x = 1
for m in range(1, NMAX + 1):
    x = (x * 4) % M1
    if m >= 5: drops[m] = first_dirty(x, 64)

def drop_of(m):
    """algorithm B: direct pow with escalation. -1 => clean through 3^15552 (anomaly)."""
    L = 64
    while True:
        d = first_dirty(pow(4, m, p3(L)), L)
        if d >= 0: return d
        L *= 3
        if L > 20000: return -1

deep = [m for m in range(5, NMAX + 1) if drops[m] < 0]
esc = []
for m in deep:
    d = drop_of(m)
    esc.append((m, d))
    drops[m] = d
neg = [t for t in esc if t[1] < 0]
print(f"[2 ] drops 5..{NMAX}: accumulator pass, clean-through-64 count={len(deep)} "
      f"(escalated, all resolved: {len(neg)==0}); max drop = {max(drops[5:])}  t={el()}s")
# accumulator vs direct-pow cross receipt
random.seed(406)
xr = 0
for m in random.sample(range(5, NMAX + 1), 3000):
    if first_dirty(pow(4, m, P[64]), 64) == drops[m] or drops[m] > 64: xr += 1
assert xr == 3000
print(f"[2 ] accumulator vs direct pow: 3000/3000 random cross-checks OK")

def drop_full(m):
    """algorithm C: definitive full base-3 expansion of 4^m = 2^(2m)."""
    y = 1 << (2 * m); C = P[1000]; chunks = []
    while y > 0:
        y, r = divmod(y, C); chunks.append(r)
    for ci, r in enumerate(chunks):
        if r == 0: continue
        for t in range(1000):
            if r % 3 == 2: return ci * 1000 + t
            r //= 3
            if r == 0: break
    return -1

fb_ok = fb_n = 0
for m in range(5, 3001):                       # ALL of 5..3000 by full expansion
    if drop_full(m) == drops[m]: fb_ok += 1
    fb_n += 1
for m in random.sample(range(3001, 30001), 120):
    if drop_full(m) == drops[m]: fb_ok += 1
    fb_n += 1
print(f"[2 ] full base-3 expansion cross-check: {fb_ok}/{fb_n} OK (all 5..3000 + 120 random <=30000)  t={el()}s")
# I14 JSON receipt: entire drop table 5..3000 identical
dj = IJ['drop_levels_0_3000']
assert all(drops[m] == dj[str(m)] for m in range(5, 3001)), "drop table != I14 5..3000"
print("[2 ] I14 receipt: drop_levels 5..3000 identical to I14-data.json (2996/2996)")
print(f"[2 ] NO SHADOW in 5..{NMAX}: {all(drops[m]>0 for m in range(5,NMAX+1))} "
      f"(every drop finite; deepest verified rows = 64 unless escalated; escalated: {esc[:5]})")

# ================================================================
# SECTION 3 — the closed form on 5..3000: replicate I14 census EXACTLY
# ================================================================
def audit_range(lo, hi, dropget):
    match = no_valid = mism = multi = 0
    mism_list = []; multi_list = []; win = Counter(); e_hist = Counter()
    maxdk = {}
    for m in range(lo, hi + 1):
        drop = dropget(m)
        cands = []
        for cc in (0, 1, 4):
            k = v3(m - cc)
            if k >= DEG[cc]:
                j = (m - cc) // P[k]
                r = rho(cc, j)
                if r <= k: cands.append((k + 1 + r, cc, k, j, r))
        kmax = max(v3(m - cc) for cc in (0, 1, 4))
        e_hist[drop - (kmax + 1)] += 1
        maxdk.setdefault(kmax, [0, 0])
        if drop > maxdk[kmax][0]: maxdk[kmax] = [drop, m]
        if not cands:
            no_valid += 1
        else:
            best = min(cands)
            if len(cands) >= 2:
                multi += 1
                for pd in cands:
                    if pd[0] != drop: multi_list.append((m, drop, cands))
            if best[0] == drop:
                match += 1; win[best[1]] += 1
            else:
                mism += 1; mism_list.append((m, drop, best))
    return dict(match=match, no_valid=no_valid, mism=mism, mism_list=mism_list,
                multi=multi, multi_list=multi_list, win=win, e_hist=e_hist, maxdk=maxdk)

A3000 = audit_range(5, 3000, lambda m: drops[m])
va = IJ['v3_drop_analysis']
print(f"[3 ] 5..3000 replication: match={A3000['match']}/{va['match']}, no_valid={A3000['no_valid']}/{len(va['no_valid_c'])}, "
      f"mism={A3000['mism']}/{len(va['mismatches'])}, winner={dict(A3000['win'])}/{va['winner_c_hist']}")
assert A3000['match'] == va['match'] and A3000['no_valid'] == len(va['no_valid_c']) \
   and A3000['mism'] == len(va['mismatches']) and dict(A3000['win']) == {int(k): v for k, v in va['winner_c_hist'].items()}
assert {int(k): v for k, v in A3000['e_hist'].items()} == {int(k): v for k, v in va['e_hist'].items()}
assert A3000['multi'] == 0 and A3000['mism'] == 0
print(f"[3 ] e_hist identical to I14; multi-valid candidates: {A3000['multi']} (0 expected — no c-conflict, as forced by j1=1 mod 81 => V1=10 mod 27 clean)")
print(f"[3 ] max drop by kmax (5..3000): { {k: v[0] for k, v in sorted(A3000['maxdk'].items())} }")

# ================================================================
# SECTION 4 — EXTENSION: 5..200000 closed form, count mismatches
# ================================================================
A200k = audit_range(5, NMAX, lambda m: drops[m])
print(f"[4 ] *** THE EXTENSION 5..{NMAX}: match={A200k['match']}, no_valid(quadratic regime)={A200k['no_valid']}, "
      f"MISMATCHES={A200k['mism']}, multi-valid={A200k['multi']}  t={el()}s")
if A200k['mism_list']: print("     mismatches:", A200k['mism_list'][:10])
if A200k['multi_list']: print("     multi-valid conflicts:", A200k['multi_list'][:5])
tot = NMAX - 4
print(f"[4 ] valid-c rate = {A200k['match']}/{tot} = {A200k['match']/tot:.4f};  "
      f"winner census = {dict(A200k['win'])}")
print(f"[4 ] e_hist (5..200000): {dict(sorted(A200k['e_hist'].items()))}")
print(f"[4 ] sup e = {max(A200k['e_hist'])}; max drop by kmax: { {k: v for k, v in sorted(A200k['maxdk'].items())} }")
print(f"[4 ] max drop overall = {max(drops[5:])} at m = {drops[5:].index(max(drops[5:]))+5}")

# beyond-range rung-1 universality: for k >= rho(c,j), drop(c+3^k j) == k+1+rho  (m up to ~3^60)
uni_ok = uni_n = 0; uni_bad = []
for cc in (0, 1, 4):
    for j in range(1, 401):
        if j % 3 == 0: continue
        r = rho(cc, j)
        for k in range(max(DEG[cc], r), max(DEG[cc], r) + 12):
            m = cc + P[k] * j
            if m < 5: continue
            if drop_of(m) == k + 1 + r: uni_ok += 1
            else: uni_bad.append((cc, j, k, drop_of(m), k + 1 + r))
            uni_n += 1
print(f"[4 ] rung-1 universality beyond 200000 (k in [rho, rho+12], j<=400): {uni_ok}/{uni_n} exact; bad={uni_bad[:5]}")

# ================================================================
# SECTION 5 — QUADRATIC REGIME (no valid c): rung-2 / rung-3 closed form
#   4^m = 4^c * exp3(3^(k+1) j u*)  =>
#     rung1 rows k+1..2k+1   : digits 0..k of jV_c
#     rung2 rows 2k+2..3k+1  : digits of B = (jV_c >> (k+1)) + Q2,  Q2 = 4^c j^2 u*^2 /2
#     rung3 rows 3k+2..4k+2  : digits of C = (B >> k) + Q3,          Q3 = 4^c j^3 u*^3 /2
#     (T_n = 3^{n(k+1)-v3(n!)} * 4^c (j u*)^n * (3^{v3(n!)}/n!); note 3/6 = 1/2)
# ================================================================
INV2 = pow(2, -1, W)
def rungs(cc, k, j):
    """returns (rho1, rho2, rho3, B, C) — rung predictions; -1 = clean window."""
    jV = (j * V[cc]) % P[3 * k + 3]
    r1 = first_dirty((j * V[cc]) % P[2 * k + 2], k + 1)          # digits 0..k
    Q2 = (pow(4, cc, W) * j * j % W) * u_star % W * u_star % W * INV2 % W
    B = ((jV % P[2 * k + 1]) // P[k + 1] + Q2 % P[k]) % P[k]
    r2 = first_dirty(B, k) if k > 0 else -1                       # digits 0..k-1
    Q3 = (pow(4, cc, W) * pow(j, 3, W) % W) * u_star % W * u_star % W * u_star % W * INV2 % W
    Afull = (jV % P[3 * k + 2]) // P[k + 1]                      # jV digits k+1..3k+1
    Bfull = (Afull + Q2 % P[2 * k + 1]) % P[2 * k + 1]           # B_full mod 3^(2k+1)
    C = (Bfull // P[k] + Q3 % P[k + 1]) % P[k + 1]               # digits 0..k of (B>>k + Q3)
    r3 = first_dirty(C, k + 1)
    return r1, r2, r3, B, C

nq = r2_ok = r2_n = r3_ok = r3_n = r23_n = 0
r2_bad = []; r3_bad = []; ge2_bad = []
qk_hist = Counter(); ladder_depth = []
for m in range(5, NMAX + 1):
    drop = drops[m]
    for cc in (0, 1, 4):
        k = v3(m - cc)
        if k < DEG[cc]: continue
        j = (m - cc) // P[k]
        r = rho(cc, j)
        if r <= k: continue            # valid rung-1; quadratic only if rho > k
        nq += 1
        qk_hist[k] += 1
        if drop < 2 * k + 2: ge2_bad.append((m, cc, k, j, drop))
        r1, r2, r3, B, C = rungs(cc, k, j)
        if r2 >= 0:
            r2_n += 1
            if drop == 2 * k + 2 + r2: r2_ok += 1
            else: r2_bad.append((m, cc, k, j, drop, 2 * k + 2 + r2))
        elif r3 >= 0:
            r3_n += 1
            if drop == 3 * k + 2 + r3: r3_ok += 1
            else: r3_bad.append((m, cc, k, j, drop, 3 * k + 2 + r3))
        else:
            r23_n += 1                 # deeper than rung 3
            ladder_depth.append((drop - (2 * k + 2), m, cc, k, j))
print(f"[5 ] quadratic-regime (structural c, rho>k) pairs in 5..{NMAX}: {nq}; by k: {dict(sorted(qk_hist.items()))}")
print(f"[5 ] lower bound drop >= 2k+2 violations: {len(ge2_bad)} {ge2_bad[:5]}")
print(f"[5 ] rung-2 exact (drop = 2k+2+rho2): {r2_ok}/{r2_n}; rung-3 exact (drop = 3k+2+rho3): {r3_ok}/{r3_n}; "
      f"deeper than rung-3: {r23_n}  t={el()}s")
if r2_bad[:5]: print("     rung-2 FAILURES:", r2_bad[:5])
if r3_bad[:5]: print("     rung-3 FAILURES:", r3_bad[:5])
if ladder_depth:
    ld = sorted(ladder_depth, reverse=True)[:8]
    print(f"[5 ] deepest ladders (excess past 2k+2): {ld}")
    print(f"[5 ] excess-past-2k+2 census: {dict(sorted(Counter(z[0] for z in ladder_depth).items()))}")

# --- 7*3^k family to k=45 ---
print("[5 ] --- the quadratic family m = 7*3^k (c=0, j=7, rho(0,7)=%d) ---" % rho(0, 7))
d7u = digits3((7 * u_star) % P[24], 24)
print(f"     7u* digits[0:24] = {d7u}   (zero run at 6..{[i for i in range(24) if d7u[i]==2][:1]})")
rows7 = []
for k in range(0, 46):
    m = 7 * P[k]
    if m < 5: continue
    d = drop_of(m)
    pred2 = 2 * k + 2
    rows7.append((k, d, pred2, "2k+2 OK" if d == pred2 else f"off by {d-pred2}"))
    if len(rows7) <= 24: print(f"     k={k:2d}  m=7*3^{k:<2d}  drop={d:3d}  2k+2={pred2:3d}  {'EXACT' if d==pred2 else 'excess ' + str(d-pred2)}")
print(f"     ... k up to 45: exact-2k+2 ks = {[z[0] for z in rows7 if z[3]=='2k+2 OK']}")
print(f"     k>=rho(0,7)={rho(0,7)} rung-1 check: {[(k, z[1], k+1+rho(0,7)) for k, z in [(z[0], z) for z in rows7] if k >= rho(0,7)][:6]}")
ok_r1_7 = all(z[1] == z[0] + 1 + rho(0, 7) for z in rows7 if z[0] >= rho(0, 7))
print(f"     all k >= {rho(0,7)} satisfy rung-1 drop = k+{1+rho(0,7)}: {ok_r1_7}")
# symbolic explanation data
print(f"     symbolic: digit_(k+1)(7u*) for k=0..20 = {d7u[1:22]} (drop=2k+2 iff digit=0, since digit0(Q2)=digit0(49/2)=2)")

# worked traces
for (m0, cc0) in ((567, 0), (1668, 0), (10, 1)):
    k0 = v3(m0 - cc0); j0 = (m0 - cc0) // P[k0]
    r1, r2, r3, B, C = rungs(cc0, k0, j0)
    print(f"[5 ] trace m={m0}: c={cc0} k={k0} j={j0} rho={rho(cc0,j0)} drop={drops[m0] if m0<=NMAX else drop_of(m0)} "
          f"r2={r2} (pred {2*k0+2+r2}) r3={r3} (pred {3*k0+2+r3})")

# ================================================================
# SECTION 6 — rho sup growth to 1e6 (replicate I14 table)
# ================================================================
import numpy as np
MODN = P[38]; HALF = P[19]
Vn = {cc: V[cc] % MODN for cc in (0, 1, 4)}
res_growth = {}
for cc in (0, 1, 4):
    v0 = Vn[cc] % HALF; v1 = Vn[cc] // HALF
    jj = np.arange(1, 1000001, dtype=np.int64)
    jj = jj[jj % 3 != 0]
    sup = -1; tops = []; supJ = {}
    CH = 1 << 20
    for a in range(0, len(jj), CH):
        jb = jj[a:a + CH]
        jmod = jb % HALF
        X = ((jmod * (v1 % HALF) % HALF) * HALF + jb * v0) % MODN
        rho_arr = np.full(len(jb), -1, dtype=np.int8)
        Y = X.copy()
        for i in range(38):
            newly = (Y % 3 == 2) & (rho_arr < 0)
            rho_arr[newly] = i
            Y //= 3
        for idx in np.nonzero(rho_arr < 0)[0]:        # clean through 38 -> exact deep scan
            r = rho(cc, int(jb[idx]))
            rho_arr[idx] = min(r, 127)
        for r, j in zip(rho_arr.tolist(), jb.tolist()):
            if r > sup: sup = r; tops.append((r, j))
            if j in (100, 1000, 10000, 100000, 1000000): supJ[j] = sup
    res_growth[cc] = dict(sup=sup, supJ=supJ, tops=tops)
    g = IJ['rho_growth_to_1e6'][str(cc)]
    ok = (sup == g['sup_rho'] and supJ == {int(k): v for k, v in g['growth_at_J'].items()}
          and tops == [tuple(z) for z in g['top_records']])
    print(f"[6 ] c={cc}: sup rho(j<=1e6) = {sup} (I14: {g['sup_rho']}); growth {supJ}; "
          f"full record list identical to I14: {ok}  t={el()}s")
    assert ok, f"RHO GROWTH REPLICATION FAIL c={cc}"
# log_{3/2} comparison
import math
for cc in (0, 1, 4):
    print(f"[6 ] c={cc}: sup at 1e6 = {res_growth[cc]['sup']} vs log_1.5(1e6) = {math.log(1e6, 1.5):.1f} "
          f"(random-model); records tail: {res_growth[cc]['tops'][-3:]}")

# ================================================================
# SECTION 7 — THE HONEST BOUND: drop(m) <= k+1+f(c,j), f computable
#   f(c,j) := max over k' in [deg(c), rho(c,j)] (skip m'<5) of drop(c+3^k' j) - k' - 1,
#   which is >= rho(c,j) (the k'=rho entry gives exactly rho by rung-1).
#   Window is FINITE (k' <= rho), so f is a computable j-object. Selector shape.
# ================================================================
def f_of(cc, j, r):
    best = r                                  # k' = rho entry contributes rho (rung-1)
    for kp in range(DEG[cc], r):
        m2 = cc + P[kp] * j
        if m2 < 5: continue
        best = max(best, drop_of(m2) - kp - 1)
    return best

viol = checked = fmax = 0
qdist = Counter(); fwin = Counter()
for m in range(5, NMAX + 1):
    drop = drops[m]
    for cc in (0, 1, 4):
        k = v3(m - cc)
        if k < DEG[cc]: continue
        j = (m - cc) // P[k]
        r = rho(cc, j)
        if r <= k:
            continue                          # rung-1 exact: drop = k+1+r <= k+1+f trivially
        f = f_of(cc, j, r)
        checked += 1
        fmax = max(fmax, f); qdist[f - r] += 1; fwin[r - DEG[cc] + 1] += 1
        if drop > k + 1 + f: viol += 1
        if drop < 2 * k + 2: print("     LOWER-BOUND VIOLATION", m, cc)
# spot check rung-1 side too (f >= rho, equality of drop with k+1+rho)
spot = 0
for m in random.sample(range(5, NMAX + 1), 4000):
    for cc in (0, 1, 4):
        k = v3(m - cc)
        if k < DEG[cc]: continue
        j = (m - cc) // P[k]; r = rho(cc, j)
        if r > k: continue
        f = f_of(cc, j, r)
        assert drops[m] == k + 1 + r and f >= r
        assert drops[m] <= k + 1 + f
        spot += 1
print(f"[7 ] HONEST BOUND drop(m) <= v3(m-c)+1+f(c,j) on ALL {checked} quadratic (m,c) pairs + {spot} rung-1 spot pairs:")
print(f"     violations = {viol};  sup f = {fmax};  f-rho (quadratic excess Q) census: {dict(sorted(qdist.items()))}")
print(f"     f-window sizes (rho-deg+1) census: {dict(sorted(fwin.items())[:12])}")
# j=7 worked example of f
f7 = f_of(0, 7, rho(0, 7))
print(f"[7 ] f(0,7) = {f7} (rho(0,7)={rho(0,7)}, Q={f7-rho(0,7)}); window drops:",
      [drop_of(7 * P[kp]) - kp - 1 for kp in range(0, rho(0, 7)) if 7 * P[kp] >= 5])
print(f"[7 ] total elapsed {el()}s")
print("=== AUDIT COMPLETE ===")
