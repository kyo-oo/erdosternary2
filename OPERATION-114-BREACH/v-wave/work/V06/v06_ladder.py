# v06_ladder.py — SEAT V06: the valuation ladder law R_{3^a·w} = 3^a·(w·u* window).
# Conventions: PINNED-CONVENTIONS.md. d_p(x)=(x//3^p)%3 LSB-indexed. u* = 3-adic (log4)/3, ustar_mod v2.
# Ladder claim (derived, see report): for a>=1, 3-free w, K=3^a·w:
#   (L0 split, EXACT)  4^K = 1 + 3^{a+1}·T,  T=(4^K-1)/3^{a+1};  d_p(4^K)= [p==0], 0 (1<=p<=a), d_{p-a-1}(T) (p>=a+1)
#   (L1 window, Thm I) d_i(T) = L_i := d_i(w·u*) for 0 <= i <= a
#   (L2 Thm II row)    d_{a+1}(T) = (L_{a+1} + 2) mod 3
#   => digits of 4^K through 2a+1 are [1, 0^a, L_0..L_a];  membership at tree level 2a+1 (quiet
#      through digit 2a+1)  <=>  w·u* window rows 0..a all in {0,1}.
#      Set form: {E mod 3^{2a+1} in R_{2a+2} : v3(E)=a} = 3^a · W_a,
#      W_a := {w in (Z/3^{a+1})^x : d_i(w·u*) in {0,1} for 0<=i<=a}, |W_a| = 2^a.
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work')
from ladder_engine import v3, ustar_mod, digs

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond

# ---------- 0. u* engine receipts (v2 + banked constants) ----------
U20 = ustar_mod(20)
chk("u* mod 3^20 == 235352482 (banked)", U20 == 235352482, hex(U20))
for D in range(2, 25):
    chk(f"u* coherence D={D}", all(ustar_mod(D) % 3**d == ustar_mod(d) for d in range(1, D)))
LTE = 0
for L in range(0, 9):
    lhs = ustar_mod(L+1)
    rhs = ((4**(3**L) - 1) // 3**(L+1)) % 3**(L+1)
    LTE += chk(f"LTE cross-check L={L}", lhs == rhs, f"{lhs} vs {rhs}")
chk("LTE cross-checks 9/9", LTE == 9)
DS60 = digs(ustar_mod(60), 60)
chk("u* 60 LSB digits banked string",
    "".join(map(str, DS60)) == "121022010212101121000120012010002120112102000111102110102201")
chk("u* dies at trit 1 (d_1(u*)=2)", DS60[1] == 2)
print(el(), "u* engine receipts done", PASS[0], "pass /", FAIL[0], "fail")

# ---------- 1. digit-level ladder law: charged range a<=6, 3-free w<=200 ----------
UCACHE = {}
def U(D):
    if D not in UCACHE: UCACHE[D] = ustar_mod(D)
    return UCACHE[D]

def ladder_check(a, w):
    """Full digit check for K=3^a w (3-free w): rows 0..2a+2 of 4^K vs formula."""
    K = 3**a * w
    N = 2*a + 3                      # verify digits 0..2a+2 (incl. Theorem-II row)
    M = 3**N
    x = pow(4, K, M)
    xd = digs(x, N)
    # formula
    uL = U(a+2)                      # need L rows 0..a+1
    L = (w % 3**(a+2)) * uL % 3**(a+2)
    Ld = digs(L, a+2)
    form = [1] + [0]*a + Ld[:a+1] + [(Ld[a+1] + 2) % 3]
    ok = (xd == form)
    # membership equivalence at level 2a+1
    uW = U(a+1)
    win = (w % 3**(a+1)) * uW % 3**(a+1)
    mem = all(dd in (0, 1) for dd in xd[:2*a+2])
    wcl = all(dd in (0, 1) for dd in digs(win, a+1))
    ok2 = (mem == wcl)
    # T-side exact split (independent integer route): d_i(T)=d_{a+1+i}(4^K)
    T = (pow(4, K, 3**(a+1+N)) - 1) // 3**(a+1)
    Td = digs(T % 3**(N), N)
    ok3 = all(Td[i] == xd[a+1+i] for i in range(N - a - 1))
    return ok and ok2 and ok3

n1 = 0
for a in range(1, 7):
    for w in range(1, 201):
        if w % 3 == 0: continue
        n1 += chk(f"charged digit law a={a} w={w}", ladder_check(a, w))
print(el(), f"charged range: {n1} full digit-law checks (a<=6, 3-free w<=200), fails={FAIL[0]}")

# ---------- 2. complete class scan a<=8: every 3-free class w mod 3^{a+1} ----------
for a in range(1, 9):
    m1 = 3**(a+1)                    # window modulus
    m2 = 3**(2*a+2)                  # 4^K mod m2 -> digits 0..2a+1
    uW = U(a+1)
    nwin = 0; nmem = 0; ncls = 0
    for w in range(1, m1):
        if w % 3 == 0: continue
        ncls += 1
        K = 3**a * w
        x = pow(4, K, m2)
        xd = digs(x, 2*a+2)
        mem = all(dd in (0, 1) for dd in xd)
        win = (w * uW) % m1
        wcl = all(dd in (0, 1) for dd in digs(win, a+1))
        if not chk(f"class equivalence a={a} w={w}", mem == wcl): break
        # digit formula (rows 0..2a+1): [1, 0^a, L_0..L_a]
        form = [1] + [0]*a + digs(win, a+1)
        if not chk(f"class digit formula a={a} w={w}", xd == form): break
        nwin += wcl; nmem += mem
    chk(f"|W_a| = 2^a (a={a})", nwin == 2**a, f"count={nwin}")
    chk(f"tree members with v3={a} at level 2a+1 = 2^a (a={a})", nmem == 2**a, f"count={nmem}")
    print(el(), f"a={a}: classes={ncls}  |W_a|={nwin} (exp {2**a})  tree-slice={nmem} (exp {2**a})")

# ---------- 3. second method for the count: full BFS of the exponent tree Q_t ----------
# Q_t := {E mod 3^t : 4^E quiet through digit t} (i.e. quiet mod 3^{t+1}); |Q_t| = 2^t (banked).
# BFS: level t -> t+1 via E -> E + r*3^t, r in {0,1,2}.
def bfs_Q(tmax):
    lev = [0, 1]  # classes mod 3^1 quiet mod 9 (E=0,1)
    counts = {1: 2}
    for t in range(1, tmax):
        nxt = []
        M = 3**(t+2)
        for E in lev:
            for r in range(3):
                E2 = E + r * 3**t
                x = pow(4, E2, M)
                if all(dd in (0, 1) for dd in digs(x, t+2)):
                    nxt.append(E2)
        lev = nxt
        counts[t+1] = len(lev)
    return counts, lev

counts, _ = bfs_Q(13)
chk("banked |Q_t| = 2^t (t<=13, second method)", all(counts[t] == 2**t for t in counts), str(counts))
print(el(), "Q-tree BFS sizes:", counts)

# v3-slice count via BFS at level 2a+1 (t = 2a+1): classes E mod 3^{2a+1}, quiet digits 0..2a+1
def bfs_Q_level(t):
    """all E mod 3^t with 4^E quiet through digit t"""
    lev = [0, 1]
    for lv in range(1, t):
        nxt = []
        M = 3**(lv+2)
        for E in lev:
            for r in range(3):
                E2 = E + r * 3**lv
                if all(dd in (0, 1) for dd in digs(pow(4, E2, M), lv+2)):
                    nxt.append(E2)
        lev = nxt
    return lev

for a in range(1, 7):
    t = 2*a + 1
    lev = bfs_Q_level(t)
    chk(f"level size 2^{t} (a={a})", len(lev) == 2**t, f"{len(lev)}")
    slice_a = [E for E in lev if E % 3**a == 0 and E % 3**(a+1) != 0]
    chk(f"v3={a} slice of Q_{t} = 2^a (a={a})", len(slice_a) == 2**a, f"{len(slice_a)}")
    # and the slice equals 3^a · W_a as SETS mod 3^{2a+1}
    uW = U(a+1)
    Wa = set()
    for w in range(1, 3**(a+1)):
        if w % 3 == 0: continue
        win = (w * uW) % 3**(a+1)
        if all(dd in (0, 1) for dd in digs(win, a+1)):
            Wa.add(3**a * w % 3**(2*a+1))
    chk(f"SET equality: v3-slice == 3^a·W_a (a={a})", set(slice_a) == Wa)
print(el(), "second-method slice counts + set equalities done, fails =", FAIL[0])

# ---------- 4. Theorem II row on the ladder: d_{2a+2}(4^{3^a w}) = (L_{a+1}+2)%3, all classes a<=5 ----------
n4 = 0
for a in range(1, 6):
    u2 = U(a+2)
    for w in range(1, 3**(a+2)):
        if w % 3 == 0: continue
        K = 3**a * w
        x = pow(4, K, 3**(2*a+3))
        dII = digs(x, 2*a+3)[2*a+2]
        L = (w * u2) % 3**(a+2)
        exp = (digs(L, a+2)[a+1] + 2) % 3
        n4 += chk(f"Thm II row a={a} w={w}", dII == exp, f"{dII} vs {exp}")
print(el(), f"Theorem II ladder rows: {n4} class checks, fails={FAIL[0]}")

print("=" * 60)
print(f"V06 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
