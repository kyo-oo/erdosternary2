# Operation 114, seat PA (Division A) -- exact-integer verification of every candidate forcing law
# before formalisation.  Run: python3 -I verify_pa.py   (exact integers only; no external mathematics).
# Conventions of SEAT-COMMON: d_p(x) = (x // 3**p) % 3 ; quiet(x) := no ternary digit equals 2.
import sys
from math import comb

def d(x, p):
    return (x // 3**p) % 3

def dpow(K, p):
    # fast oracle for digit p of 4^K
    return pow(4, K, 3**(p + 1)) // 3**p % 3

def nav(s, b):
    return 4**(3**s * b) // 3**(s + 1)

def quiet_upto(x, R):
    return all(d(x, p) != 2 for p in range(R + 1))

def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def carry_seq(X, D, K):
    # affine carries (D + 4*(X % 3^j)) // 3^j for j = 0..K
    out = []
    for j in range(K + 1):
        out.append((D + 4 * (X % 3**j)) // 3**j)
    return out

def q(C):
    return 5 if C == 0 else (21 if C == 3 else 15)

def ternary(x):
    s = ""
    while x:
        s = str(x % 3) + s
        x //= 3
    return s or "0"

results = {}

# ---------------- V1: S7 gate-row LTE cut x quiet ----------------
# digit_{s+1}(4^(3^s*core)) = core % 3 ; quiet at the gate row => core % 3 != 2.
chk = bad = inst = 0
for s in range(0, 7):
    for core in range(0, 400):
        K = 3**s * core
        lhs = dpow(K, s + 1)
        rhs = core % 3
        chk += 1
        if lhs != rhs:
            bad += 1
        if dpow(K, s + 1) != 2 and core % 3 == 2:
            inst += 1
results["V1 gate-row law checks"] = (chk, bad)
results["V1 quiet-at-gate-row but core%3==2 (must be 0)"] = (inst,)
chk = 0
for s in range(0, 7):
    for core in range(0, 400):
        K = 3**s * core
        if quiet_upto(pow(4, K, 3**(s + 2)), s + 1):
            assert core % 3 != 2
            chk += 1
results["V1 quiet prefix instances, forced core%3 in {0,1}"] = (chk,)

# ---------------- V2: S4 odometer x quiet ----------------
chk = bad = 0
killed = 0
pairs = 0
for p in range(0, 8):
    for m in range(0, 150):
        base = dpow(m, p + 1)
        kills = []
        for a in range(3):
            lhs = dpow(m + a * 3**p, p + 1)
            rhs = (base + a) % 3
            chk += 1
            if lhs != rhs:
                bad += 1
            if lhs == 2:
                kills.append(a)
        pairs += 1
        if kills == [(2 - base) % 3]:
            killed += 1
results["V2 odometer digit checks"] = (chk, bad)
results["V2 (p,m) pairs / exactly the lift a=(2-d)%3 is killed"] = (pairs, killed)

# ---------------- V3: cut form on Navigation states ----------------
chk = bad = 0
for s in range(1, 6):
    for a in range(0, 80):
        for k in range(0, 4):
            for m in range(0, 60):
                lhs = d(nav(s, a + 3**k * m), k)
                rhs = (d(nav(s, a), k) + m % 3) % 3
                pw = dpow(3**s * (a + 3**k * m), s + 1 + k)
                chk += 1
                if lhs != rhs or lhs != pw:
                    bad += 1
results["V3 navigation cut-law + power-digit bridge checks"] = (chk, bad)

# ---------------- V9: omegaCutWord = Navigation constant ----------------
chk = bad = 0
for a in range(0, 6):
    for core in range(0, 50):
        K = 3**a * core
        P = pow(4, K)
        chk += 1
        if P % 3**(a + 1) != 1 or (P - 1) // 3**(a + 1) != nav(a, core):
            bad += 1
results["V9 omegaCutWord a core = Nav(a,core) checks"] = (chk, bad)

# ---------------- S1 Past packet law ----------------
chk = bad = 0
for t in range(1, 5):
    for n in range(0, 40):
        for K in range(1, 7):
            lhs = 1 + 3**(t + 1) * (nav(t, n) % 3**K)
            rhs = pow(4, 3**t * (n % 3**K)) % 3**(t + 1 + K)
            chk += 1
            if lhs != rhs:
                bad += 1
results["S1 past-packet law checks"] = (chk, bad)

# ---------------- V6: omega parent projection ----------------
def carry(R, p):
    return (4 * (R % 3**p)) // 3**p

chk = bad = 0
for s in range(1, 5):
    for k in range(1, 4):
        for m in range(0, 30):
            n = 1 + 3**k * m
            T = nav(s, n)
            for j in range(0, 9):
                chk += 1
                if d(T, k + j) != dpow(3**s * n, s + 1 + k + j) or \
                   carry(T, k + j) != carry(4**(3**s * n), s + 1 + k + j):
                    bad += 1
results["V6 parent projection (digit and carry) checks"] = (chk, bad)

# ---------------- V4: no-22 ceiling on quiet words ----------------
KB = 12
quiet_words = [x for x in range(3**KB) if quiet(x)]
chk = viol = 0
strict = 0
for X in quiet_words:
    for m in range(1, 8):
        if X < 9**m:
            chk += 1
            if not (8 * X <= 7 * (9**m - 1)):
                viol += 1
            if 8 * X < 7 * (9**m - 1) - 3**m:   # strictly weaker than the quiet ceiling 2X+1<=3^K by a margin
                strict += 1
results["V4 quiet words < 3^12"] = (len(quiet_words),)
results["V4 no-22 ceiling checks / violations"] = (chk, viol)
results["V4 quiet ceiling 2X+1<=3^12 holds"] = (sum(1 for X in quiet_words if 2 * X + 1 <= 3**KB),)

# ---------------- V5: U-potential bounds on quiet words ----------------
KB = 10
qw = [x for x in range(3**KB) if quiet(x)]
chk = viol = 0
c3 = 0
sh = 0
shv = 0
term_chk = term_viol = 0
maxratio = {}
for X in qw:
    for D in range(4):
        cs = carry_seq(X, D, KB)
        for K in range(1, KB + 1):
            chk += 1
            lhs = 24 * (X % 3**K) + q(D)
            rhs = 3**K * q(cs[K])
            if lhs > rhs:
                viol += 1
            if K >= 1 and cs[K] == 3:
                c3 += 1
            sh += 1
            if 24 * (X % 3**K) + q(D) > 15 * 3**K:
                shv += 1
            if D + 4 * X < 3**K:
                term_chk += 1
                if 24 * X + q(D) > 5 * 3**K:
                    term_viol += 1
                r = (24 * X + q(D)) / 3**K
                if r > maxratio.get(K, 0):
                    maxratio[K] = r
results["V5 U-potential prefix-bound checks / violations"] = (chk, viol)
results["V5 quiet word with affine carry 3 at depth>=1 (must be 0)"] = (c3,)
results["V5 sharpened 24(X%3^K)+q(D) <= 15*3^K checks / violations"] = (sh, shv)
results["V5 terminal bound checks / violations"] = (term_chk, term_viol)
results["V5 max (24X+q(D))/3^K over quiet X with D+4X<3^K, K=2..10"] = tuple(round(maxratio.get(K, 0), 4) for K in range(2, 11))

# ---------------- V8(iv): bad-wave configuration is strictly larger than quiet ----------------
badtrace = 0
for X in range(3**10):
    ok = True
    cs = carry_seq(X, 0, 10)
    for j in range(10):
        if d(X, j) == 2 and cs[j] in (0, 3):
            ok = False
            break
    if ok:
        badtrace += 1
results["V8 words < 3^10: quiet / bad-trace(seed 0)"] = (len(qw), badtrace)

# ---------------- V7: M6 law 5 -- the two ceilings on a Cantorian power ----------------
known_quiet = [K for K in range(0, 60) if all(dpow(K, p) != 2 for p in range(0, 4 * K + 3))]
results["V7 Cantorian powers K < 60"] = tuple(known_quiet)
chk = viol = shv = 0
for K in known_quiet:
    P = pow(4, K)
    for Pw in range(1, 41):
        chk += 1
        if not (24 * (P % 3**Pw) + 5 <= 21 * 3**Pw):
            viol += 1
        if Pw >= 1 and 24 * (P % 3**Pw) + 5 > 15 * 3**Pw:
            shv += 1
    m = 1
    while 9**m <= P:
        m += 1
    for mm in range(m, m + 3):
        chk += 1
        if not (8 * P <= 7 * (9**mm - 1)):
            viol += 1
results["V7 two-ceiling checks / violations"] = (chk, viol)
results["V7 sharpened prefix ceiling violations (must be 0)"] = (shv,)
# weaker hypothesis: no common two between 4^K and 4^(K+1) at a row p >= 1
nc = 0
ncv = 0
for K in range(0, 60):
    if not any(dpow(K, p) == 2 and dpow(K + 1, p) == 2 for p in range(1, 4 * K + 6)):
        nc += 1
        P = pow(4, K)
        for Pw in range(1, 4 * K + 4):
            if 24 * (P % 3**Pw) + 5 > 21 * 3**Pw:
                ncv += 1
        for mm in range(1, 4 * K + 3):
            if P < 9**mm and not (8 * P <= 7 * (9**mm - 1)):
                ncv += 1
results["V7 K<60 with no common two / ceiling violations (must be 0)"] = (nc, ncv)

# ---------------- V8(v): Worldtrace row five forcing ----------------
chk = bad = inst = 0
for m in range(0, 2000):
    K = 1 + 3 * m
    lhs = dpow(K, 5)
    rhs = d(4 + 252 * m + 15876 * comb(m, 2), 5)
    chk += 1
    if lhs != rhs:
        bad += 1
    if lhs != 2:
        inst += 1
results["V8 Worldtrace row-5 read checks / mismatches"] = (chk, bad)
results["V8 instances with forced row-5 digit != 2"] = (inst,)

# ---------------- V8(iii): the forced configuration is realized ----------------
results["V8 Nav(0,1), Nav(0,4)"] = (nav(0, 1), nav(0, 4))
results["V8 quiet(Nav(0,1)), quiet(Nav(0,4))"] = (quiet(nav(0, 1)), quiet(nav(0, 4)))
results["V8 ternary of 4^4 and Nav(0,4)"] = (ternary(256), ternary(nav(0, 4)))

# ---------------- V8(vi): counterexample search: a quiet word violating ANY ceiling? ----------------
viol_all = 0
for X in [x for x in range(3**14) if quiet(x)]:
    for K in range(1, 15):
        if 1 + 4 * X < 3**K:
            if 24 * X + 15 > 5 * 3**K:
                viol_all += 1
    for m in range(1, 8):
        if X < 9**m and 8 * X > 7 * (9**m - 1):
            viol_all += 1
results["V8 quiet words < 3^14 violating terminal or no-22 ceiling (must be 0)"] = (viol_all,)


# ---------------- F3/F4: the GST-forbidden origin classes (residual NULL laws) ----------------
def carry_of(K, p):
    return (4 * (pow(4, K, 3**p))) // 3**p

def first_witness(K, lo, pmax):
    for p in range(lo, pmax):
        if dpow(K, p) == 2 and carry_of(K, p) in (0, 3):
            return p
    return None

f3 = [first_witness(3**s * 4, s + 2, 90) for s in range(1, 7)]
results["F3 origin 4, s=1..6: witness rows (digit 2, carry 0 or 3, row >= s+2)"] = tuple(f3)
f4chk = f4found = 0
f4rows = set()
for s in range(2, 6):
    for u in range(60):
        m = 4 + 9 * u                      # m = 4 mod 9  <=>  origin 1+3m = 13 mod 27
        r = first_witness(3**s * (1 + 3 * m), s + 2, 60)
        f4chk += 1
        f4found += (r is not None)
        f4rows.add((s, r))
results["F4 origin = 13 mod 27, s=2..5, 60 origins each: checks / witnesses found"] = (f4chk, f4found)
results["F4 witness rows (s, row)"] = tuple(sorted(f4rows))
for s in range(2, 6):
    surv = viol = 0
    for b in range(1, 3000):
        K = 3**s * b
        if all(dpow(K, p) != 2 for p in range(s + 1, s + 13)):
            surv += 1
            if b % 3 == 2 or b == 1 or b == 4 or b % 27 == 13:
                viol += 1
    results["F5 s=%d: origins b<3000 quiet on rows s+1..s+12 / of these in a GST-forbidden class (must be 0)" % s] = (surv, viol)

for k, v in results.items():
    print(f"{k}: {v}")
