#!/usr/bin/env python3
"""E-LOCK -- test of the Worldtrace relative-precision lock on data that did not exist when it was proposed.

Corpus definitions (GSTWorldtraceMahlerRelativePrecision.lean:31-44, GSTTowerFire.lean:50):
    c(s)    = (4^(3^s) - 1) / 3^(s+1)
    A(u)    = (c(1) * u) mod 9 = 7u mod 9                      (c(1) = 63/9 = 7)
    W_s(u)  = 2u(4^(3^s) - 1) - (6A(u) - 27) 3^s = 3^(s+1) (2u c(s) - 2A(u) + 9)
    RelativeLock u :<=> forall q exists S forall s >= S : 3^(s+q) | W_s(u)

Derived here:  c(s+1) - c(s) = 3^(s+1) (c(s)^2 + 3^s c(s)^3), bracket a unit, so
    u* := lim c(s)  satisfies  v_3(u* - c(s)) = s + 1  exactly,
    W_s(u) / 3^(s+1) = X(u) + 2u (c(s) - u*),   X(u) := 2u u* - 2A(u) + 9  FIXED,
    v_3(W_s(u)) - s = 1 + min(v_3 X(u), s+1)  ->  v_3 X(u) + 1  (bounded; lock iff X(u) = 0),
    v_3 X(u) = rho1(u) := first position i >= 2 where u.u* has a digit != 1.
Exact integer arithmetic only.  Run: python3 -I elock.py
"""
import sys, importlib.util, time

SCRIPTS = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts"
T0 = time.time()


def log(*a):
    print(*a, flush=True)


def load(name):
    spec = importlib.util.spec_from_file_location(name, f"{SCRIPTS}/{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


audit = load("audit_intelligence")   # series implementation of u* (corrected stopping rule)
spot = load("spotcheck_a01")         # free_choice(a, s, rows)


def v3(x, cap=None):
    if x == 0:
        return cap
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v


def digs(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def ustar_tower(N):
    """Independent reference: u* mod 3^N = lim_t c(t), computed by iterated cubing (no series)."""
    t = N + 2
    M = 3 ** (N + t + 1)
    x = 4 % M
    for _ in range(t):
        x = pow(x, 3, M)      # one cube per step: x = 4^(3^i)
    return ((x - 1) % M) // 3 ** (t + 1) % 3 ** N


def c_rec(N, smax):
    """c(s) mod 3^N, s = 0..smax, by the cube law c(s+1) = c(s) + 3^(s+1) c(s)^2 + 3^(2s+1) c(s)^3."""
    M = 3 ** N
    out = [1 % M]
    c = 1 % M
    for s in range(smax):
        c2 = c * c % M
        c3 = c2 * c % M
        c = (c + pow(3, s + 1, M) * c2 + pow(3, 2 * s + 1, M) * c3) % M
        out.append(c)
    return out


def c_direct(s):
    """c(s) as an exact integer (s <= 17 is affordable)."""
    p = 4
    for _ in range(s):
        p = p ** 3
    return (p - 1) // 3 ** (s + 1)


def A_head(u):
    return (7 * u) % 9


def W_exact(u, s):
    p = 4
    for _ in range(s):
        p = p ** 3
    return 2 * u * (p - 1) - (6 * A_head(u) - 27) * 3 ** s


def Xval(u, U, N):
    """v_3(X(u)) = v_3(2 u u* - 2A(u) + 9), capped at N (needs u* mod 3^N)."""
    M = 3 ** N
    return v3((2 * u % M) * (U % M) % M - 2 * A_head(u) + 9, cap=N)


def rho1(u, U, N):
    """first i >= 2 with digit_i(u u*) != 1  (the all-ones depth); N = cap."""
    d = digs((u % 3 ** N) * (U % 3 ** N) % 3 ** N, N)
    for i in range(2, N):
        if d[i] != 1:
            return i
    return N


def rho2(u, U, N):
    """first i with digit_i(u u*) == 2 (the Cantor-clean depth of the stream)."""
    d = digs((u % 3 ** N) * (U % 3 ** N) % 3 ** N, N)
    return d.index(2) if 2 in d else N


def digit_p(K, p):
    """digit oracle d_p(4^K)."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3


def first2(K, limit):
    d = digs(pow(4, K, 3 ** limit), limit)
    return d.index(2) if 2 in d else None


def W_table_mod(u, s_list, cs, N):
    """v_3(W_s(u)) - s for s in s_list via W_s = 3^(s+1)(2u c(s) - 2A + 9), c(s) mod 3^N."""
    M = 3 ** N
    out = []
    for s in s_list:
        br = (2 * u * cs[s] - 2 * A_head(u) + 9) % M
        out.append(1 + v3(br, cap=N))
    return out


# ----------------------------------------------------------------------------------
log("=" * 78)
log("E-LOCK  --  Worldtrace relative-precision lock vs. quiet paths   (%.0fs)" % 0)
log("=" * 78)

# ---- Part 0: u* by two independent methods --------------------------------------
NCHECK = 80
ok = True
for N in range(3, NCHECK + 1):
    if ustar_tower(N) != audit.ustar_mod(N) % 3 ** N:
        ok = False
        log("  MISMATCH at N =", N)
log("[0] u* mod 3^N, tower (iterated cubing) == series (audit_intelligence.ustar_mod) for N = 3..%d : %s"
    % (NCHECK, ok))
log("    digits of u* (LSB first): %s" % digs(ustar_tower(12), 12))
# c_direct vs c_rec
bad = [s for s in range(0, 16) if c_direct(s) % 3 ** 40 != c_rec(40, 16)[s]]
log("    c_rec (cube law) == c_direct (4^(3^s)-1)/3^(s+1) exactly for s = 0..15 : %s" % (not bad))

# ---- Part 1: the two lemmas behind the test --------------------------------------
N1 = 70
cs = c_rec(N1 + 3, N1 + 2)
U1 = ustar_tower(N1 + 2)
lemA = all(v3((cs[s + 1] - cs[s]) % 3 ** (s + 3)) == s + 1 for s in range(N1))
lemB = all(v3((U1 - cs[s]) % 3 ** (s + 3)) == s + 1 for s in range(N1))
log("[1] Lemma A  v_3(c(s+1) - c(s)) = s+1  for s = 0..%d : %s" % (N1 - 1, lemA))
log("    Lemma B  v_3(u*  - c(s))   = s+1  for s = 0..%d : %s" % (N1 - 1, lemB))

# ---- Part 2: exact integer W_s(u) for the genuinely quiet exponents K = 1, 4 ----
log("[2] EXACT integers W_s(u) = 2u(4^(3^s)-1) - (6A(u)-27)3^s, s <= 17 (4^(3^17) ~ 2.6e8 bits)")
N2 = 30
U2 = ustar_tower(N2)
cs2 = c_rec(N2, 120)
for u in (1, 4, 2, 5, 7):
    tab = []
    for s in range(0, 18):
        tab.append(v3(W_exact(u, s)) - s)
    vX = Xval(u, U2, N2)
    pred = [1 + min(vX, s + 1) if vX != s + 1 else -1 for s in range(18)]
    log("    u=%d  A(u)=%d  v_3(X(u))=%d  quiet(4^u)=%s" % (u, A_head(u), vX, first2(u, 60) is None))
    log("       v_3(W_s)-s, s=0..17 : %s" % tab)
    log("       formula 1+min(v_3X,s+1): %s   (-1 = tie case s+1 = v_3 X)" % pred)
    # compare where no tie
    agree = all(tab[s] == pred[s] for s in range(18) if pred[s] != -1)
    log("       exact == formula (non-tie s): %s ; modular extension s=20,40,60,80,100: %s"
        % (agree, W_table_mod(u, [20, 40, 60, 80, 100], cs2, N2)))
log("    (K=1 -> u=1 ; K=4 -> u=4 are the genuinely quiet powers besides K=0.)")

# ---- Part 3: quiet paths from free_choice ---------------------------------------
ROWS = 300
log("[3] QUIET PATHS  K = a + 3^s j from spotcheck_a01.free_choice(a, s, rows=%d)" % ROWS)
paths = [(0, 1), (1, 1), (0, 3), (1, 3), (3, 3), (4, 5), (0, 5), (1, 7), (4, 7)]
NP = 60
UP = ustar_tower(NP)
csP = c_rec(NP, 110)
s_show = list(range(0, 13)) + [20, 30, 40, 60, 80, 100]
path_rows = []
path_summary = []
for (a, s) in paths:
    try:
        K, c = spot.free_choice(a, s, ROWS)
    except RuntimeError as e:
        log("    (a=%d,s=%d): free_choice stuck: %s" % (a, s, e))
        continue
    P = ROWS + s + 1
    f2 = first2(K, P + 1)                    # digits at positions 0..P
    sig = v3(K)
    qdepth = (P + 1 if f2 is None else f2)   # number of leading digits in {0,1}
    if f2 is not None and f2 <= s:
        log("    (a=%d, s=%d): NOT A QUIET PATH -- head digit of 4^a at position %d is 2 (4^a = %s_3); excluded from the quiet table"
            % (a, s, f2, "".join(map(str, reversed(digs(4 ** a, 12)))).lstrip("0") or "0"))
        continue
    log("    (a=%d, s=%d): K has %d digits, v_3(K)=%d, digits 0..%d of 4^K all in {0,1} (first 2 at %s)"
        % (a, s, len(str(K)), sig, qdepth - 1, f2))
    cands = [("j (anchor-stream multiplier)", (K - a) // 3 ** s),
             ("4^a j (= stream c / u*)", 4 ** a * (K - a) // 3 ** s),
             ("K/3^sigma (corpus three-free core)", K // 3 ** sig)]
    path_summary.append((a, s, f2, qdepth, [cc for cc in cands if cc[1] % 3 != 0]))
    for name, u in cands:
        if u % 3 == 0:
            log("       u = %-44s divisible by 3 -> outside the lock's scope (3 | u)" % name)
            continue
        r1, r2 = rho1(u, UP, NP), rho2(u, UP, NP)
        tab = W_table_mod(u, s_show, csP, NP)
        log("       u = %-44s v_3X=%2d  rho1(all-ones)=%2d  rho2(first 2)=%2d" % (name, Xval(u, UP, NP), r1, r2))
        log("          v_3(W_s(u)) - s : s=0..12 %s" % tab[:13])
        log("                             s=20,30,40,60,80,100 %s" % tab[13:])
        path_rows.append((a, s, name, r1, r2))
log("    SUMMARY (quiet paths only):  (a,s) | digits of 4^K in {0,1} | u | v_3 X(u) | v_3(W_s(u))-s for s=2..12 | at s=100 | lock fails from q =")
for (a, s, f2, qd, cands2) in path_summary:
    for name, u in cands2:
        tab = W_table_mod(u, list(range(2, 13)) + [100], csP, NP)
        log("      (%d,%d) | %d | %-28s | %d | %s | %d | %d"
            % (a, s, qd, name[:28], Xval(u, UP, NP), tab[:11], tab[11], tab[11] + 1))

# ---- Part 4: low end -- does the lock precision grow with quiet depth? ----------
log("[4] LOW END (a): same (a,s), quietness built to increasing depth rows")
for (a, s) in [(0, 1), (1, 1), (0, 3), (4, 5)]:
    line = []
    for rows in (12, 24, 48, 96, 192, 300):
        try:
            K, c = spot.free_choice(a, s, rows)
        except RuntimeError:
            line.append((rows, "stuck"))
            continue
        f2 = first2(K, rows + s + 2)
        u = (K - a) // 3 ** s
        line.append((rows, "quiet digits=%s" % (rows + s + 2 if f2 is None else f2), "rho1(j)=%d" % rho1(u, UP, NP),
                     "v3X(j)=%d" % Xval(u, UP, NP)))
    log("    (a=%d,s=%d): %s" % (a, s, line))

log("[4] LOW END (b): construction-free sweep, every K in 1..5000 -- quiet depth D(K) vs lock precision")
KMAX = 5000
LIM = 36
data = []
for K in range(1, KMAX + 1):
    f2 = first2(K, LIM)
    D = (LIM if f2 is None else f2)          # quiet through position D-1
    u = K // 3 ** v3(K)
    data.append((K, D, u, rho1(u, UP, NP)))
log("    K=1: D=%d rho1=%d ; K=4: D=%d rho1=%d" % (data[0][1], data[0][3], data[3][1], data[3][3]))
for d in (3, 5, 10, 15, 20, 25):
    S = [t for t in data if t[1] >= d]
    if S:
        r = [t[3] for t in S]
        log("    D >= %2d : n=%4d  rho1 in [%d, %d]  mean %.2f   (overall mean %.2f, overall max %d)"
            % (d, len(S), min(r), max(r), sum(r) / len(r),
               sum(t[3] for t in data) / len(data), max(t[3] for t in data)))
deep = sorted(data, key=lambda t: -t[1])[:12]
log("    deepest 12 in range: (K, D, rho1) = %s" % [(t[0], t[1], t[3]) for t in deep])
# correlation
import math
xs = [t[1] for t in data]; ys = [t[3] for t in data]
mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
vx = math.sqrt(sum((x - mx) ** 2 for x in xs)); vy = math.sqrt(sum((y - my) ** 2 for y in ys))
log("    Pearson r(D(K), rho1(core)) over K<=5000 : %.4f" % (cov / vx / vy))

# ---- Part 5: distribution of the lock precision over all three-free u < 3^10 -----
log("[5] all three-free u < 3^10: v_3 X(u) = rho1(u)")
ND = 10
hist = {}
mxu = (0, 0)
for u in range(1, 3 ** ND, 1):
    if u % 3 == 0:
        continue
    r = rho1(u, UP, NP)
    hist[r] = hist.get(r, 0) + 1
    if r > mxu[0]:
        mxu = (r, u)
log("    histogram rho1 -> count: %s" % dict(sorted(hist.items())))
log("    max rho1 = %d at u = %d ; number of u with rho1 >= 10 : %d (expected ~ 3^3 ghost-stream truncations)"
    % (mxu[0], mxu[1], sum(n for r, n in hist.items() if r >= 10)))

# ---- Part 6: the changing-core illusion -------------------------------------------
log("[6] CHANGING CORES: u_s := least u with rho1(u) >= s+1 (a truncation of a ghost stream)")
inv2U = pow(2 * UP % 3 ** NP, -1, 3 ** NP)
for s in (2, 5, 10, 20, 30):
    us = (inv2U) % 3 ** (s + 1)          # m = 1 stream, truncated: rho1 >= s+1
    if us % 3 == 0:
        continue
    here = W_table_mod(us, [s], csP, NP)[0]
    flat = W_table_mod(us, list(range(s, s + 6)), csP, NP)
    log("    s=%2d  u_s=%s  v_3(W_s(u_s)) - s = %2d  (ghost_witness would give s+2)   but for THIS fixed u_s, s=%d..%d : %s"
        % (s, str(us)[:12] + ("..." if us >= 10 ** 12 else ""), here, s, s + 5, flat))

# ---- Part 7: near-locked cores fire (I05 law check) --------------------------------
log("[7] NEAR-LOCKED cores u = m/(2u*) mod 3^Nn (m = 2A-9): GhostRay band == all-ones tail, and does 4^(3^sigma u) contain a 2 early?")
NP7 = 100                      # rider rows ~3sigma need lock depth 3sigma+6 <= 96 -> 100-digit u*
UP7 = ustar_tower(NP7)
cs7 = c_rec(NP7, NP7)
for m, lab in ((1, "non-rider"), (7, "non-rider"), (-5, "non-rider"),
               (5, "head 7"), (-1, "rider"), (-7, "rider")):
    res = []
    for sg in range(0, 31):
        Nn = (sg + 7) if lab in ("non-rider", "head 7") else (3 * sg + 6)   # the rider row ~3sigma needs that depth
        u = m * pow(2 * UP7 % 3 ** Nn, -1, 3 ** Nn) % 3 ** Nn
        r1 = rho1(u, UP7, NP7)
        # finite GhostRay band: digit_{k-1}(c(k-1) u) = 1 for 3 <= k <= Nn  (corpus definition)
        band = all(digs(cs7[k - 1] * u % 3 ** k, k)[k - 1] == 1 for k in range(3, Nn + 1))
        f2 = first2(3 ** sg * u, 3 * sg + 8)
        res.append((sg, Nn, r1, band, f2))
    allok = all(r1 >= Nn and band for _, Nn, r1, band, _ in res)
    if lab == "non-rider":
        law = all(f2 == sg + 1 for sg, _, _, _, f2 in res)
    elif lab == "head 7":
        law = all(f2 == (7 if sg == 0 else sg + 2) for sg, _, _, _, f2 in res)
    else:
        lo = 3 if m == -7 else 0                 # I05: m=-7 rows {4,5,10} at sigma in {0,1,2}, law joins at sigma >= 3
        law = all(f2 == 3 * sg + 2 + sg % 2 for sg, _, _, _, f2 in res if sg >= lo)
        if m == -7:
            law = law and [f2 for sg, _, _, _, f2 in res][:3] == [4, 5, 10]
    log("    m=%+d (%-8s): lock precision v_3X = rho1 >= Nn and GhostRay band holds to Nn at every sigma<=30: %s"
        % (m, lab, allok))
    log("        first 2 of 4^(3^sigma u) at I05 row %s: %s ; rows sigma=0..11: %s ; sigma=28..30: %s"
        % ("(sigma>=3 for m=-7)" if m == -7 else "for all sigma<=30", law,
           [f2 for *_, f2 in res][:12], [f2 for *_, f2 in res][28:]))

log("done, %.1fs" % (time.time() - T0))
