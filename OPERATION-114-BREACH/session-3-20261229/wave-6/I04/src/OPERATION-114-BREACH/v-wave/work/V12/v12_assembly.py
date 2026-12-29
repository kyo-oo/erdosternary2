# v12_assembly.py — SEAT V12: FULL DESCENT ASSEMBLY (sigma = 0 / F0 face).
# The assembled statement (report §1): for every integer v >= 1, with a = v3(v),
# w = v/3^a (3-free), s = a+1, L = w·u*, D = first 2-row of L:
#   K1: D <= s            -> first2(4^(3v)) = s+1+D  EXACTLY   [Theorem I kill]
#   K2: D = s+1            -> II-row cancelled; cake zone (first2 >= 2s+3)
#   K3: D > s+1, L_{s+1}=0 -> first2(4^(3v)) = 2s+2   EXACTLY   [Theorem II kill]
#   K4: D > s+1, L_{s+1}=1 -> cake zone
# hence L0-EXCL (all v >= 1: 4^(3v) loud) <=> the cake kill CK: no v in K2∪K4 with
# T_{0,s,w} = w·u*·E_s(w) Cantor-clean.
#
# (A) CENSUS: all v in 1..20000 — case classification + EXACT row verification for
#     K1/K3 against the ground-truth pow route; K2/K4 verified >= 2s+3; cake stats.
# (B) II-ROW BATTERY EXTENSION a = 6..9 (V06 complete a <= 5): all 3-free classes
#     w mod 3^(a+2): d_{2a+2}(4^(3^a w)) = (d_{a+1}(w·u*) + 2) mod 3.
# (C) HERO: Theorem III witness v = 132936106 (K = 398808318): case K2, first 2 at
#     row 24 — 20 rows of warp absorption (matches V10 C4).
# (D) counterexample search: the census IS the search against K1/K3 predictions.
import sys, time, random
from collections import Counter
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V11')
from v3common import *

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond

# ---------------- A: stratification census, v = 1..20000 ----------------
cases = Counter(); cake = Counter(); maxrow = 0; maxv = None
cake_max = (0, None); smax = 0
for v in range(1, 20001):
    st = strat(v, 0)
    cases[st['case']] += 1
    smax = max(smax, st['s'])
    act = first2_pow4(3 * v)
    if st['case'] in ('K1', 'K3'):
        chk(f"A pred v={v} {st['case']}", act == st['pred'],
            f"{st} act={act}")
    else:
        chk(f"A cake v={v} {st['case']}", act is not None and act >= 2 * st['s'] + 3,
            f"{st} act={act}")
        d = act - (2 * st['s'] + 2)
        cake[d] += 1
        if d > cake_max[0]: cake_max = (d, v)
    if act is not None and act > maxrow:
        maxrow = act; maxv = v
print(el(), f"A census v<=20000: cases={dict(cases)}, max s={smax}, fails={FAIL[0]}")
print(f"  deepest first-2 row: {maxrow} at v={maxv}; deepest cake excess: {cake_max}")
print(f"  cake depth (first2 - (2s+2)) histogram: {dict(sorted(cake.items()))}")
chk("A census all resolved", cases['UNRES'] == 0)

# spot second method: T-route re-verification of 300 random census rows
random.seed(114)
for _ in range(300):
    v = random.randrange(1, 20001)
    st = strat(v, 0)
    Tr, s, w = face_T_rows(v, 0, s_needed := st['s'] + 3)
    # independent case determination from the T-rows themselves (pow route):
    win = Tr[:s + 1]                       # must equal window rows (Theorem I)
    Ld = Ldig(1, w, s + 3)
    chk(f"A2 win v={v}", win == Ld[:s + 1])
    if 2 in win: case2 = 'K1'; pred2 = s + 1 + win.index(2)
    elif Tr[s + 1] == 2: case2 = 'K3'; pred2 = 2 * s + 2
    elif Tr[s + 1] == 1: case2 = 'K2'
    else: case2 = 'K4'
    chk(f"A2 case v={v}", case2 == st['case'], f"{case2} vs {st['case']}")
    if st['case'] in ('K1', 'K3'):
        chk(f"A2 pred v={v}", first2_pow4(3 * v) == st['pred'],
            f"{first2_pow4(3*v)} vs {st['pred']}")
print(el(), f"A2 second-method spot re-verification done, fails={FAIL[0]}")

# ---------------- B: II-row battery extension, a = 6..9 (complete classes) ----------------
nB = 0
for a in range(6, 10):
    m = 3 ** (a + 2)
    uW = U(a + 2)
    N = 2 * a + 3
    for w in range(1, m):
        if w % 3 == 0: continue
        L = w * uW % m
        Ld = digs(L, a + 2)
        X = pow(4, 3 ** a * w, 3 ** N)
        dII = (X // 3 ** (2 * a + 2)) % 3
        chk(f"B II-row a={a} w={w}", dII == (Ld[a + 1] + 2) % 3,
            f"{dII} vs {(Ld[a+1]+2)%3}")
        nB += 1
    print(el(), f"  B a={a}: {nB} cumulative class checks, fails={FAIL[0]}")
print(el(), f"B II-row extension a=6..9 complete: {nB} classes, fails={FAIL[0]}")

# ---------------- C: Theorem III witness ----------------
v = 132936106
st = strat(v, 0)
chk("C witness chart K = 3v = 398808318 = 3^1·132936106", 3 * v == 398808318)
chk("C witness 3-free w = v", st['a'] == 0 and st['w'] == v)
chk("C witness case K2 (II-cancel)", st['case'] == 'K2', str(st))
act = first2_pow4(3 * v)
chk("C witness first 2 at row 24", act == 24, str(act))
rows = [dp := (pow(4, 3 * v, 3 ** (p + 1)) // 3 ** p) % 3 for p in range(27)]
chk("C witness rows 0..23 clean, row 24 = 2",
    all(d in (0, 1) for d in rows[:24]) and rows[24] == 2)
print(el(), f"C witness: case={st['case']}, D={st['D']}, s={st['s']}, first2={act}, "
            f"absorption length = {act - (st['s']+1+st['D'])} rows beyond the window kill row")
print(f"  rows 0..26 of 4^398808318: {rows}")

print("=" * 60)
print(f"V12 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
