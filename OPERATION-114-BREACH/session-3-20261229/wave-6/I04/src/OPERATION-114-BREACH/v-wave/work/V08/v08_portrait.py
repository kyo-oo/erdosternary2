# v08_portrait.py — SEAT V08: the forced sigma=0 portrait vs the window law.
# Banked inputs: cascade law (KD-08/KA-09, correction D8-1), tiling iff (Bridge B),
# Theorem 1 (R2 rung), FaceArith, finite ladder 4^m quiet <=> m in {0,1,4}.
# V08 theorems:
#  (P1) CASCADE LAW battery: every quiet X<=3^18 with 4|X: X/4 quiet <=> all maximal
#       1-runs even; else first2(X/4)=end(first odd run)+1, digits (1,2) at (end,end+1);
#       first odd run never the top run. [+ KA-09-F closed-form count]
#  (P2) SIGMA-DESCENT THEOREM: v in F1 (X=4^{3v+1} quiet) => either all maximal 1-runs of X
#       are even, in which case X/4 = 4^{3v} is quiet (v in F0 — the descent sigma1->sigma0),
#       or X carries an odd maximal 1-run. For sigma=0 the anchor run [0] (singleton, ODD —
#       since X = 4^{3v} = 64^v = 1 mod 9) is forced: X/4 = 4^{3v-1} = 7 mod 9 (Theorem 1),
#       first2(X/4)=1, digits (1,2) at (0,1) of X/4.
#  (P3) F0 face census (v mod 3^t, 4^{3v} quiet mod 3^{t+2}, t<=14): anchor-block law
#       (digits 1..s zero, s=1+v3(v)), window law (digits s+1+i = d_i(w·u*), w=v/3^v3(v),
#       rows i<=min(s,t-s)), first-run/parity/saturation profile (the descent target data).
#  (P4) portrait receipts on the known quiet faces: 4^0=1, 4^1=4, 4^4=256 (F1: v=0,1)
#       and the falsifier-core faces 562^3, 7489^3, 61933^3 (F0 form), 4*871070230939^3 (F1 form).
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V06')
from ladder_engine import v3, ustar_mod, digs

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond
UC = {}
def U(D):
    if D not in UC: UC[D] = ustar_mod(D)
    return UC[D]

def runs_of(x):
    """maximal 1-runs of the ternary word of x, as (start,end) LSB indices."""
    rs = []; p = 0; cur = None
    while x:
        d = x % 3
        if d == 1:
            if cur is None: cur = [p, p]
            else: cur[1] = p
        else:
            if cur is not None: rs.append(tuple(cur)); cur = None
        x //= 3; p += 1
    if cur is not None: rs.append(tuple(cur))
    return rs

def first2(x):
    p = 0
    while x:
        if x % 3 == 2: return p
        x //= 3; p += 1
    return None

def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

# ---------- P1: cascade law battery, quiet X <= 3^18 with 4|X ----------
tmax = 18
# efficient: recursive enumeration of quiet numbers
def enum_quiet(t):
    out = []
    def rec(prefix, p):
        if p == t: out.append(prefix); return
        rec(prefix, p+1)            # digit 0
        rec(prefix + 3**p, p+1)     # digit 1
    rec(0, 0)
    return out
tot = 0; nchk = 0
for t in range(2, tmax + 1):
    qs = enum_quiet(t)   # all quiet x < 3^t  (2^t of them)
    m = [x for x in qs if x >= 4 and x % 4 == 0]
    for X in m:
        rs = runs_of(X)
        Y = X // 4
        all_even = all((e - s + 1) % 2 == 0 for (s, e) in rs)
        if all_even:
            nchk += chk(f"P1 tiling {X}", quiet(Y))
        else:
            odds = [(s, e) for (s, e) in rs if (e - s + 1) % 2 == 1]
            s0, e0 = odds[0]
            nchk += chk(f"P1 first2 {X}", first2(Y) == e0 + 1, f"{first2(Y)} vs {e0+1}")
            nchk += chk(f"P1 digits12 {X}", (Y // 3**e0) % 3 == 1 and (Y // 3**(e0+1)) % 3 == 2)
            nchk += chk(f"P1 not-top {X}", e0 != rs[-1][1])
            nchk += chk(f"P1 loud {X}", not quiet(Y))
        tot += 1
    # KA-09-F closed form
    chk(f"P1 KA-09-F count t={t}", len(m) == 2**(t-2) + 2**(t//2 - 1) - 1,
        f"{len(m)} vs {2**(t-2) + 2**(t//2 - 1) - 1}")
print(el(), f"P1 cascade battery: {tot} quiet X<=3^{tmax} with 4|X, {nchk} checks, fails={FAIL[0]}")

# ---------- P2: sigma-descent receipts ----------
# (a) every 4^{3v} = 1 mod 3^{s+1} (digits 1..s zero, s=1+v3(v)); X/4 = 7 mod 9 for all v>=1
for v in range(1, 400):
    s = 1 + v3(v)
    Xd = digs(pow(4, 3*v, 3**(s+2)), s+2)
    chk(f"P2 anchor v={v}", Xd[0] == 1 and all(Xd[p] == 0 for p in range(1, s+1)))
    chk(f"P2 X/4 mod 9 v={v}", pow(4, 3*v - 1, 9) == 7)
# (b) the known quiet faces and their portraits
for (name, X) in [("4^0", 1), ("4^1", 4), ("4^4", 256)]:
    chk(f"P2 quiet {name}", quiet(X))
for (name, v, eps) in [("F1 v=0", 0, 1), ("F1 v=1", 1, 1)]:
    X = 4**(3*v + eps)
    rs = runs_of(X)
    if v == 1:
        # 256 = 100111_3: runs [0..2](len3,odd), [5](len1,odd); X/4=64 loud; first2(64)=3=e+1
        chk("P2 256 runs", rs == [(0, 2), (5, 5)], str(rs))
        chk("P2 256 cascade", first2(64) == 3 and (64 // 3**2) % 3 == 1 and (64 // 3**3) % 3 == 2)
        chk("P2 256 odd runs", all((e - s + 1) % 2 == 1 for (s, e) in rs))
    else:
        chk("P2 4 runs even", rs == [(0, 1)] and quiet(1))  # 4=11_3, X/4=1 quiet
print(el(), "P2(a,b) receipts done, fails =", FAIL[0])

# ---------- P3: F0 face census t<=14 ----------
def face_census(eps, tmax):
    """F^{eps}_t = {v mod 3^t : 4^{3v+eps} quiet mod 3^{t+2}}; BFS in t."""
    # level 1: v mod 3 with 4^{3v+eps} quiet mod 27
    lev = [v for v in range(3) if all(d in (0, 1) for d in digs(pow(4, 3*v + eps, 27), 3))]
    cens = {1: sorted(lev)}
    for t in range(1, tmax):
        nxt = []
        M = 3**(t + 3)
        for v in lev:
            for r in range(3):
                v2 = v + r * 3**t
                x = pow(4, 3*v2 + eps, M)
                if all(d in (0, 1) for d in digs(x, t + 3)):
                    nxt.append(v2)
        lev = nxt
        cens[t + 1] = sorted(lev)
    return cens

cens0 = face_census(0, 14)
print(el(), "F0 census sizes:", {t: len(c) for t, c in cens0.items()})
for t in range(1, 15):
    chk(f"P3 |F0_{t}| = 2^{t}", len(cens0[t]) == 2**t, str(len(cens0[t])))

# structural checks per member
stats = {t: dict(anchor=0, win_full=0, win_part=0, win_none=0, first1=0, first2nd_odd=0,
                 first2nd_even=0, saturated=0, unresolved=0) for t in range(1, 15)}
for t in range(1, 15):
    for v in cens0[t]:
        M = 3**(t + 3)
        Xd = digs(pow(4, 3*v, M), t + 3)     # digits 0..t+2
        # v3 of the class v mod 3^t
        a = v3(v) if v != 0 else t           # v==0 class: v3 >= t
        s = 1 + a
        # anchor block: digits 1..min(s, t+2) all zero; digit 0 = 1
        chk(f"P3 anchor v={v} t={t}", Xd[0] == 1 and all(Xd[p] == 0 for p in range(1, min(s, t + 2) + 1)))
        if a >= t:   # v ~ 0 mod 3^t: window beyond verified range
            stats[t]["unresolved"] += 1
            continue
        w = v // 3**a if v else 1
        # window rows i<=min(a, t+2-(s+1)) : X digit s+1+i == L_i(w u*)
        i_max = min(a, t + 1 - (s + 1))
        if i_max < 0:
            stats[t]["win_none"] += 1
            continue
        uW = U(a + 1)
        L = (w % 3**(a + 1)) * uW % 3**(a + 1)
        Ld = digs(L, a + 1)
        ok = all(Xd[s + 1 + i] == Ld[i] for i in range(i_max + 1))
        if not chk(f"P3 window v={v} t={t}", ok, f"Xd={Xd[s+1:s+2+i_max]} L={Ld[:i_max+1]}"):
            break
        if i_max == a: stats[t]["win_full"] += 1
        else: stats[t]["win_part"] += 1
        # first T-row (digit s+1) must be 1 (w = 1 mod 3) for members with s+1<=t+2
        if s + 1 <= t + 2:
            chk(f"P3 first row w=1 mod 3 v={v} t={t}", Xd[s + 1] == 1)
            stats[t]["first1"] += 1
        # second-run profile: T-rows 0..i_max: first zero position j0
        Trows = [Xd[s + 1 + i] for i in range(i_max + 1)]
        if 0 in Trows:
            j0 = Trows.index(0)
            if j0 == 0:
                stats[t]["first2nd_odd"] += 0  # impossible: first row is 1
            else:
                stats[t]["first2nd_odd" if j0 % 2 == 1 else "first2nd_even"] += 1
        else:
            stats[t]["saturated"] += 1
print(el(), "P3 census structural checks done, fails =", FAIL[0])
for t in (4, 6, 8, 10, 12, 14):
    print(f"  F0 t={t}: {stats[t]}")

# refined landing profile: tabulate by window depth s = 1+v3(v) at level t=14
# (saturated := no 0 among verified window rows 0..i_max; first-run parity of T-word)
from collections import defaultdict
bys = defaultdict(lambda: dict(n=0, sat=0, odd=0, even=0))
for v in cens0[14]:
    if v == 0: continue
    a = v3(v); s = 1 + a
    i_max = min(s, 14 + 1 - (s + 1))
    if i_max < 0: continue
    Trows = [digs(pow(4, 3*v, 3**(s+2+i)), s+2+i)[s+1+i] for i in range(i_max+1)]
    bys[s]["n"] += 1
    if 0 in Trows:
        j0 = Trows.index(0)
        bys[s]["odd" if j0 % 2 == 1 else "even"] += 1
    else:
        bys[s]["sat"] += 1
print("  landing profile by window depth s (t=14):")
for s in sorted(bys):
    print(f"    s={s}: {dict(bys[s])}")

# ---------- P4: falsifier-core faces ----------
cores = [(562, 0, 19, 18), (7489, 0, 26, 25), (61933, 0, 32, 31), (871070230939, 1, 78, 77)]
for (c, eps, Texp, Mexp) in cores:
    q = 4**eps * c**3
    chk(f"P4 core {c} face quiet", quiet(q))
    M = 0; x = q
    while x: M += 1; x //= 3
    chk(f"P4 core {c} span = {Mexp}", M == Mexp, str(M))
    chk(f"P4 core {c} threshold T=M+1={Texp}", M + 1 == Texp)
    rs = runs_of(q)
    odds = [(s0, e0) for (s0, e0) in rs if (e0 - s0 + 1) % 2 == 1]
    if q % 4 == 0:
        Y = q // 4
        if odds:
            s0, e0 = odds[0]
            chk(f"P4 core {c} cascade first2", first2(Y) == e0 + 1, f"{first2(Y)} vs {e0+1}")
            chk(f"P4 core {c} cascade digits", (Y // 3**e0) % 3 == 1 and (Y // 3**(e0+1)) % 3 == 2)
            chk(f"P4 core {c} not top", e0 != rs[-1][1])
            quietY = quiet(Y)
        else:
            quietY = quiet(q // 4)
            chk(f"P4 core {c} all-even tiling", quietY)
    else:
        quietY = None
    print(f"  core {c}: eps={eps} quiet face runs={len(rs)} odd_runs={len(odds)} "
          f"first_odd={odds[0] if odds else None} Y_quiet={quietY}")
# supp2 of the F1 core
c = 871070230939
supp = [p for p in range(60) if (c // 3**p) % 3 == 2]
chk("P4 F1 core supp2 = {5,6,9,10,19,21}", supp == [5, 6, 9, 10, 19, 21], str(supp))
chk("P4 F1 core first2 = 5", supp[0] == 5)
chk("P4 F1 core in (3^24, 3^26)", 3**24 < c < 3**26)
print(el(), "P4 core receipts done, fails =", FAIL[0])

print("=" * 60)
print(f"V08 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
