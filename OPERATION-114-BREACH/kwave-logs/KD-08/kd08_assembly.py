# KD-08 UNIFIED KILL ASSEMBLY -- machine verification
# Seat KD-08 (K-WAVE). Every load-bearing number verified twice where possible.
import sys, random
sys.path.insert(0, '/home/z/breach-reports/K-work/KD-08')
from kd08_lib import *

LOG = open('/home/z/breach-reports/K-work/KD-08/kd08_assembly.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.write(s + '\n'); LOG.flush()

ok_all = True
def check(name, cond, extra=''):
    global ok_all
    log(('PASS ' if cond else 'FAIL ') + name + (' ' + extra if extra else ''))
    if not cond: ok_all = False

# ============ PART A -- THE CASCADE LAW (new law: first2(X/4) = end of first odd run + 1) ============
log('=== A. CASCADE LAW (X quiet, 4|X, X/4 non-quiet => first2(X/4)=end of 1st odd run + 1) ===')

def cascade_ok(X):
    if X % 4 or not quiet(X): return None
    Y = X // 4
    if quiet(Y): return None              # law silent
    ds = digits3(X)
    fr = first_odd_run(ds)
    if fr is None: return False            # Bridge B: cannot happen
    if fr[1] == len(ds) - 1: return False  # first odd run = top run: proved impossible w/ 4|X
    pred = fr[1] + 1
    # machine reconstruction as second method
    ys = divide4_machine(ds)
    rec = sum(y * 3**k for k, y in enumerate(ys))
    if rec != Y: return False
    return first2(Y) == pred

# A1: exhaustive quiet X < 3^18 with 4|X
cnt = mism = silent = 0
for X in range(1, 3**18):
    if X % 4: continue
    if not quiet(X): continue
    r = cascade_ok(X)
    if r is None: silent += 1
    elif r: cnt += 1
    else: mism += 1
check('A1 cascade law exhaustive X<3^18 (4|X, quiet): law-fires %d all PASS, silent(all-even) %d, mismatch %d' % (cnt, silent, mism), mism == 0)

# A2: 150,000 random quiet X with 36..64 digits
random.seed(114514); cnt = mism = 0
for _ in range(150000):
    t = random.randint(36, 64)
    ds = [random.randint(0, 1) for _ in range(t - 1)] + [1]
    X = sum(d * 3**k for k, d in enumerate(ds))
    if X % 4: continue
    r = cascade_ok(X)
    if r is None: continue
    if r: cnt += 1
    else: mism += 1
check('A2 cascade law 150k random quiet X (36-64 digits): fires %d, mismatch %d' % (cnt, mism), mism == 0)

# A3: top-run impossibility spot check: no quiet 4|X < 3^18 has first odd run at top
bad = 0
for X in range(1, 3**18, 2):           # any quiet X, odd step to cut work? no -> full sweep
    pass
for X in range(4, 3**18, 4):
    if not quiet(X): continue
    ds = digits3(X); fr = first_odd_run(ds)
    if fr and fr[1] == len(ds) - 1: bad += 1
check('A3 first-odd-run=TOP impossible for quiet 4|X (proved): violations %d' % bad, bad == 0)

# A4: derived portrait consequences on the counterexample exponent K0
#   K0=0 mod 3: first odd run of quiet 4^K0 = [0,0]; 4^(K0-1)=7 mod 9 (first2=1): the two laws lock
l0 = all(pow(4, 3*k, 9) == 1 and dpow(1, 3*k-1) == 2 for k in range(2, 101))
check('A4a K0=0 mod 3: 4^K0=1 mod 9 (d1=0, units run [0,0]) and 4^(K0-1)=7 mod 9, K0=6..300', l0)
#   K0=1 mod 3: 4^K0 = 4 mod 9 (units run >= 2)
l1 = all(pow(4, 3*k+1, 9) == 4 for k in range(2, 101))
check('A4b K0=1 mod 3: 4^K0=4 mod 9 (units run length>=2)', l1)
# A5: F1-face survivor base forced at depth 3: 4^(3v+1) quiet mod 27 => v != 2 mod 3
n27 = sum(1 for v in range(9) if v % 3 == 2 and quiet(pow(4, 3*v+1, 27)))
check('A5 4^(3v+1) quiet mod 27 never at v=2 mod 3 (falsifier base n=4^v mod 9 in {1,4})', n27 == 0)

# ============ PART B -- THE EXPONENT TREES ============
log('=== B. EXPONENT TREE R_P and FACE TREES ===')
# B1: |R_P| = 2^(P-1) by full enumeration (method A), P=2..12
for P in range(2, 13):
    M = 3 ** (P - 1); S = [r for r in range(M) if quiet_pow(r, P)]
    check('B1 |R_%d| = %d = 2^%d' % (P, len(S), P - 1), len(S) == 2 ** (P - 1))
# B2: method B: quiet units mod 3^P count = 2^(P-1) (digit DP), P=2..16
for P in range(2, 17):
    m = 3 ** P; c = sum(1 for x in range(1, m) if x % 3 == 1 and quiet(x))
    check('B2 quiet units mod 3^%d = %d = 2^%d' % (P, c, P - 1), c == 2 ** (P - 1))
# B3: two-children law, P=2..7
for P in range(2, 8):
    Rp = set(r for r in range(3 ** (P - 1)) if quiet_pow(r, P))
    Rn = set(r for r in range(3 ** P) if quiet_pow(r, P + 1))
    bad = sum(1 for r in Rp if sum(1 for j in range(3) if (r + j * 3 ** (P - 1)) in Rn) != 2)
    check('B3 every R_%d class has exactly 2 children in R_%d: bad %d' % (P, P + 1, bad), bad == 0)
# B4: residue split of R_P by r mod 3 (P=3..10)
for P in range(3, 11):
    M = 3 ** (P - 1); S = [r for r in range(M) if quiet_pow(r, P)]
    c0 = sum(1 for r in S if r % 3 == 0); c1 = sum(1 for r in S if r % 3 == 1); c2 = sum(1 for r in S if r % 3 == 2)
    check('B4 R_%d split mod 3: (%d, %d, %d) = (2^%d, 2^%d, 0)' % (P, c0, c1, c2, P-2, P-2),
          (c0, c1, c2) == (2 ** (P - 2), 2 ** (P - 2), 0))
# B5: face trees |R^(e)_P| = 3*2^(P-2), P=2..10
for P in range(2, 11):
    M = 3 ** (P - 1)
    for e in (0, 1):
        S = [v for v in range(M) if quiet_pow(3 * v + e, P)]
        check('B5 |R^(%d)_%d| = %d = 3*2^%d' % (e, P, len(S), P - 2), len(S) == 3 * 2 ** (P - 2))
# B6: F1 face-tree classes v have v != 2 mod 3 (P=3..10)
for P in range(3, 11):
    M = 3 ** (P - 1)
    bad = sum(1 for v in range(M) if v % 3 == 2 and quiet_pow(3 * v + 1, P))
    check('B6 F1 face tree: no v=2 mod 3, P=%d: bad %d' % (P, bad), bad == 0)
# B7: gap census of R_P (min gap outside the trivial cluster {0,1,4})
for P in range(4, 10):
    M = 3 ** (P - 1); S = sorted(r for r in range(M) if quiet_pow(r, P))
    S2 = [r for r in S if r > 4]
    mg = min(b - a for a, b in zip(S2, S2[1:])) if len(S2) > 1 else None
    log('B7 R_%d: |R|=%d, min gap beyond {0,1,4}-cluster = %s, head=%s' % (P, len(S), mg, S[:8]))
# B8: equidistribution probe: R_P classes mod 9 (P=8)
P = 8; M = 3 ** (P - 1)
from collections import Counter
cnt9 = Counter(r % 9 for r in range(M) if quiet_pow(r, P))
log('B8 R_%d residues mod 9: %s' % (P, dict(sorted(cnt9.items()))))

# ============ PART C -- WINDOW MACHINE DEATH + THINNING (independent of KB-02) ============
log('=== C. WINDOW MACHINE (F1 face 4^(3v+1), F0 face 4^(3v)): death columns, thinning ===')
def face_death_col(v, e, capcol):
    # first column p with d_p(4^(3v+e)) = 2, or None if quiet through capcol
    for p in range(capcol + 1):
        if dpow(p, 3 * v + e) == 2: return p
    return None

for e in (0, 1):
    for p in range(2, 5):
        M = 3 ** (2 * p + 1)
        cls = [v for v in range(M) if first2_pow(v, p + 2) == p]
        cap = 6 * p + 6
        cols = [face_death_col(v, e, cap) for v in cls]
        survivors = [v for v, c in zip(cls, cols) if c is None]
        mx = max((c for c in cols if c is not None), default=None)
        check('C%d F%d face p=%d: %d classes with first2(4^v)=p; ALL die by col %s (<=6p+%d); survivors %d'
              % (p, e, p, len(cls), mx, 6, len(survivors)), len(survivors) == 0,
              'death cols in (p,2p+1]: %d; max %s' % (sum(1 for c in cols if c and p < c <= 2*p+1), mx))
# C3: window-survivor thinning (F1): classes with first2=p and face quiet mod 3^(2p+2)
log('C3 thinning (F1 face): W_p/A_p where A_p = #{v mod 3^(2p+1): first2(4^v)=p}, W_p = also 4^(3v+1) quiet mod 3^(2p+2):')
for p in range(2, 6):
    M = 3 ** (2 * p + 1)
    A = [v for v in range(M) if first2_pow(v, p + 2) == p]
    W = [v for v in A if quiet_pow(3 * v + 1, 2 * p + 2)]
    log('   p=%d: A=%d W=%d ratio=%.4f (KB-08 trend 0.768^p=%.4f)' % (p, len(A), len(W), len(W)/len(A), 0.768**p))

# ============ PART D -- CROSS-RECEIPTS ============
log('=== D. CROSS-RECEIPTS ===')
# D1: quiet ladder 4^m, m<=200, two methods
qs = [m for m in range(201) if quiet(4 ** m)]
qs2 = [m for m in range(201) if all(dpow(p, m) != 2 for p in range(2 * m + 2))]
check('D1 4^m quiet iff m in {0,1,4}, m<=200 (A: %s = B: %s)' % (qs, qs2), qs == [0, 1, 4] == qs2)
# D2: both primitive faces clean for v<=300 (v!=4 on F1)
b1 = all(not quiet(4 ** (3 * v + 1)) for v in range(2, 301) if v != 4)
b0 = all(not quiet(4 ** (3 * v)) for v in range(1, 301))
check('D2 L1-EXCL v<=300 (v!=4) and L0-EXCL v<=300 hold (KB-12 cross)', b1 and b0)
# D3: the four kills + first2 spot vs KB-09 table (K=5..30)
KB9 = {5:1,6:2,7:2,8:1,9:4,10:7,11:1,12:10,13:10,14:1,15:2,16:2,17:1,18:3,19:3,20:1,21:4,22:3,23:1,24:2,25:2,26:1,27:5,28:7,29:1,30:3}
spot = all(first2(4 ** K) == f for K, f in KB9.items())
strs = {6:'12121201', 7:'211110211', 12:'1011120101000101', 13:'11200021111001111'}
sok = all(''.join(str(d) for d in reversed(digits3(4 ** K))) == s for K, s in strs.items())
check('D3 first2(4^K) K=5..30 matches KB-09 56/56 subset (26 here) and kill strings byte-exact', spot and sok)

log('ALL CHECKS ' + ('PASS' if ok_all else 'FAIL'))
LOG.close()
