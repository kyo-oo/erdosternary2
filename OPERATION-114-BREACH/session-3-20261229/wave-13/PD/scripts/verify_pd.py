"""Seat PD (Division D) -- exact-integer verification of every statement formalised in
PDDivisionDDecimationLaw.lean.   Run:  python3 -I verify_pd.py
Conventions (repository): Nav(s,b) = 4^(3^s*b) / 3^(s+1)  (gstNavigationConstant, L5102)
                         digit(R,p) = R // 3^p % 3        (gstDigitS, L8993)
u* = log(4)/3 from the campaign's pinned implementation `ustar_mod` (scripts/audit_intelligence.py).
"""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts")
from audit_intelligence import ustar_mod


def pow3(p):
    return 3 ** p


def digit(x, p):
    return (x // 3 ** p) % 3


def nav(s, b, P):
    """Navigation constant Nav(s,b) mod 3^P (exact)."""
    M = 3 ** (s + 1 + P)
    return ((pow(4, 3 ** s * b, M) - 1) // 3 ** (s + 1)) % 3 ** P


def nav_rows(s, b, n):
    """digits 0..n-1 of Nav(s,b)."""
    v = nav(s, b, n)
    return [digit(v, j) for j in range(n)]


def navfree(s, b):
    """Navigation state of level s free of digit 2 in rows 0..s."""
    return all(d != 2 for d in nav_rows(s, b, s + 1))


def quiet(K, cols):
    x = pow(4, K, 3 ** (cols + 2))
    return all(digit(x, p) != 2 for p in range(cols))


ok = True


def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("PASS " if cond else "FAIL ") + name)


# ---------- V1  Nav(s,b) = b*u* mod 3^(s+1) ----------
good = True
for s in range(0, 8):
    N = s + 1
    u = ustar_mod(N)
    for b in range(0, 3 ** (N + 1)):
        if nav(s, b, N) != (b * u) % 3 ** N:
            good = False
            print("  mismatch", s, b)
            break
check("V1 Nav(s,b) % 3^(s+1) = (b*u*) % 3^(s+1), s=0..7, b<3^(s+2)", good)

# ---------- V2/V3/V4  prefix law, odometer row, decimation ----------
good2 = good3 = good4 = True
for s in range(0, 8):
    for a in range(0, 3 ** (s + 1)):
        base = nav_rows(s, a, s + 1)
        for t in range(3):
            lifted = nav_rows(s, a + 3 ** s * t, s + 1)
            if lifted[:s] != base[:s]:
                good2 = False
            if lifted[s] != (base[s] + t) % 3:
                good3 = False
            expected = all(d != 2 for d in base[:s]) and (base[s] + t) % 3 != 2
            if navfree(s, a + 3 ** s * t) != expected:
                good4 = False
check("V2 prefix law: rows<s of Nav(s,a+3^s t) = rows<s of Nav(s,a), s<=7, a<3^(s+1), t<3", good2)
check("V3 odometer: digit_s Nav(s,a+3^s t) = (digit_s Nav(s,a)+t)%3", good3)
check("V4 decimation: NavFree(s,a+3^s t) <-> base free rows<s ∧ (d_s+t)%3<>2", good4)

# ---------- V5 survivor classes and the two-of-three lifts ----------
S = {0: [r for r in range(3) if navfree(0, r)]}
for s in range(1, 8):
    S[s] = [r for r in range(3 ** (s + 1)) if navfree(s, r)]
    # class restriction: depends only on b mod 3^(s+1)
    for b in range(3 ** (s + 1), 2 * 3 ** (s + 1)):
        if navfree(s, b) != navfree(s, b % 3 ** (s + 1)):
            print("  class restriction fails", s, b)
            ok = False
    # exactly the two-trit lifts of the level s-1 survivors
    lifts = sorted(a + 3 ** s * t for a in S[s - 1] for t in range(3)
                   if navfree(s, a + 3 ** s * t))
    if lifts != S[s]:
        print("  lift structure fails at s =", s)
        ok = False
    # each survivor has exactly two surviving lifts, each non-survivor none
    for a in range(3 ** s):
        n = sum(1 for t in range(3) if navfree(s, a + 3 ** s * t))
        want = 2 if navfree(s - 1, a) else 0
        if n != want:
            print("  count fails", s, a, n, want)
            ok = False
print("S_1 =", S[0], " S_2 =", S[1], " S_3 =", S[2])
check("V5 |S_(s+1)| = 2^(s+1), classes mod 3^(s+1), two lifts each (s<=7)",
      all(len(S[s]) == 2 ** (s + 1) for s in S))
print("counts:", [len(S[s]) for s in range(8)])

# ---------- V5b memory: forbidden trit determined by the single trit d_s ----------
good = True
for s in range(1, 8):
    for a in S[s - 1]:
        d = nav_rows(s, a, s + 1)[s]
        forb = (2 + 2 * d) % 3
        for t in range(3):
            if navfree(s, a + 3 ** s * t) != (t != forb):
                good = False
check("V5b forbidden trit = (2+2*d_s)%3 where d_s = digit_s Nav(s,a) (one trit of memory)", good)
# distribution of the memory trit among survivors
for s in range(1, 8):
    dist = [0, 0, 0]
    for a in S[s - 1]:
        dist[nav_rows(s, a, s + 1)[s]] += 1
    print("  memory trit distribution among level", s - 1, "survivors:", dist)

# ---------- V6 level compatibility: rows<s of Nav(s,a) = rows<s of Nav(s-1,a) ----------
good = True
for s in range(1, 7):
    for a in range(0, 3 ** (s + 2)):
        if nav_rows(s, a, s) != nav_rows(s - 1, a, s):
            good = False
            print("  level compat fails", s, a)
            break
check("V6 rows<s of Nav(s,a) = rows<s of Nav(s-1,a), s=1..6", good)

# ---------- V7 stabilisation of the LTE ladder: c_s % 3^(v+1) = c_v % 3^(v+1) ----------
def c(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)
good = True
for v in range(0, 7):
    for w in range(v, 8):
        if c(w) % 3 ** (v + 1) != c(v) % 3 ** (v + 1):
            good = False
check("V7 wave_word_freeze: c_w %% 3^(v+1) = c_v %% 3^(v+1), v<=w<=7", good)
good = True
for s in range(0, 8):
    for b in range(0, 3 ** (s + 2)):
        if nav(s, b, s + 1) != (b * c(s)) % 3 ** (s + 1):
            good = False
            print("  cut diagonal fails", s, b)
            break
check("V7b Nav(s,b) %% 3^(s+1) = (b*c_s) %% 3^(s+1) (omega_cut_diagonal), s<=7", good)
good = True
for v in range(0, 6):
    for s in range(v, 7):
        for b in range(0, 3 ** (v + 2)):
            if nav_rows(s, b, v + 1) != nav_rows(v, b, v + 1):
                good = False
                print("  stabilisation fails", v, s, b)
                break
check("V7c rows<=v of Nav(s,b) = rows<=v of Nav(v,b) for all s>=v (v<=5)", good)

# ---------- V8 tower-candidate wall (unconditional part): quiet 4^K -> omegaShadow K ----------
def shadow(K):
    s = 0
    core = K
    while core % 3 == 0:
        core //= 3
        s += 1
    return (core % 9 == 4) or (s == 0 and core % 9 == 1) or (s >= 1 and core % 9 == 7), s, core
good = True
quiet_K = []
for K in range(0, 3 ** 6):
    # K quiet means no digit 2 in ALL columns: use enough columns (4^K has ~1.26K digits)
    if quiet(K, 2 * K + 4):
        quiet_K.append(K)
        if K >= 5 and not shadow(K)[0]:
            good = False
            print("  wall fails at", K)
check("V8 every quiet K>=5 (K<3^6) lies in omegaShadow (core%%9=4 | s=0&core%%9=1 | s>=1&core%%9=7)", good)
print("quiet K < 3^6 (full integer check):", quiet_K)
good = True
cands = []
for K in range(5, 3 ** 6):
    sh, s, core = shadow(K)
    if not sh:
        continue
    # decimation restriction: if s>=1 and rows 0..s of Nav(s,core) contain a 2 -> dead
    if s >= 1 and not navfree(s, core):
        continue
    cands.append(K)
print("shadow exponents 5<=K<3^6:", sum(1 for K in range(5, 3 ** 6) if shadow(K)[0]),
      " of which pass the decimation rows 0..s:", len(cands))
# refined classes modulo 27 for sheets s>=2
ref = sorted(r for r in S[2] if r % 3 == 1)
print("core mod 27 allowed for s>=2 (S_3 ∩ 1 mod 3):", ref)
good = True
for s in range(2, 7):
    for core in range(1, 3 ** 7, 2):
        pass
for s in range(2, 7):
    allowed = sorted(r for r in range(3 ** (s + 1)) if r % 3 == 1 and navfree(s, r))
    allowed27 = sorted(set(r % 27 for r in allowed))
    if allowed27 != ref:
        good = False
    print("  s=%d: classes mod 3^(s+1) with core≡1 mod 3 passing rows 0..s: %d of %d; mod 27: %s"
          % (s, len(allowed), len([r for r in range(3 ** (s + 1)) if r % 3 == 1]), allowed27))
check("V8b for every s>=2 the allowed classes mod 27 are exactly S_3 ∩ (1 mod 3)", good)
# is every exponent in those classes really quiet up to row 2s+1 of the power? (sanity, s=2,3)
good = True
for s in (2, 3):
    for core in range(1, 200, 2):
        if core % 3 == 1 and navfree(s, core):
            x = pow(4, 3 ** s * core, 3 ** (2 * s + 3))
            if any(digit(x, p) == 2 for p in range(s + 1, 2 * s + 2)):
                good = False
        if core % 3 == 1 and not navfree(s, core):
            x = pow(4, 3 ** s * core, 3 ** (2 * s + 3))
            if not any(digit(x, p) == 2 for p in range(s + 1, 2 * s + 2)):
                good = False
check("V8c quiet rows s+1..2s+1 of 4^(3^s core) <=> Nav(s,core) free rows 0..s (s=2,3; core<200)", good)

# ---------- V9 ghost-pin classes: x with 2*c999*x+9 = 2a (mod 3^N) ----------
N = 60
M = 3 ** N
# c_(N-1) mod 3^N without building the integer 4^(3^(N-1)): reduce mod 3^(2N) first
cN = ((pow(4, 3 ** (N - 1), 3 ** (2 * N)) - 1) // 3 ** N) % M   # = c_(N-1) % 3^N = u* mod 3^N
check("V9 c_(N-1) % 3^N = ustar_mod(N) (N=60)", cN % M == ustar_mod(N))
for a in (1, 2, 4, 5, 7, 8):
    x = ((2 * a - 9) * pow(2 * cN, -1, M)) % M
    prod = (x * cN) % M
    dg = [digit(prod, j) for j in range(N)]
    print("  head a=%d: x%%9=%d  digits of x*u* (first 12): %s  all digits in {0,1}: %s  digits>=2 all 1: %s"
          % (a, x % 9, dg[:12], all(d != 2 for d in dg), all(d == 1 for d in dg[2:])))
print("ALL OK" if ok else "SOME CHECK FAILED")
