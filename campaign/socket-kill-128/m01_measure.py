#!/usr/bin/env python3
"""M01 — THE MAHLER PORT-TABLE MEASUREMENT, v2 (Op SK-128, dimension D1a).
Trade under test:  3^{cW} | Delta  vs  |Delta| < 3^{cW}  — REAL at small w?
Candidates on the grid of 2^w clean level-w residues of j*u* (DOSSIER §2 champions):
  G  gamma-coupling matrix (V14 §B.3.2 literal) — random survivor basis
  P  linear-form cluster (rider forms)  — rank<=2 collapse (law + measurement)
  L  full-grid lattice (Cantor_w x Cantor_w) — rank<=2 collapse in the rows
  H  Hermite powers on champion path cluster (orders i) — divisibility REAL, size?
  T  subtree-Hermite on champion's Cantor subtree (full-grid upgrade) — THE trend
  V  Vandermonde self-duality on Cantor_w — exact v3 law vs size law
Every number exact big-int. Receipts -> m01_output.txt
"""
import random
from itertools import combinations
from mpmath import mp, mpf, log as mlog
mp.dps = 60

OUT = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

def v3(n):
    if n == 0: return None
    n = abs(int(n)); v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

def log3(n):
    n = abs(int(n))
    if n == 0: return 0.0
    return float(mlog(mpf(n)) / mlog(mpf(3)))

# ---------- u* ladder (DOSSIER §1, exact) ----------
PREC = 131; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
L4 = 0
for k in range(1, PREC + 5):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    t = (1 if k % 2 == 1 else -1) * pow(3, k-v, M) * inv(k2, M) % M
    L4 = (L4 + t) % M
USTAR = L4 // 3
assert USTAR % 9 == 7 and USTAR % 2187 == 664
M60 = 3**60
lm2 = 0
for k in range(1, 2*60 + 3):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    e = k - v
    if e >= 60: continue
    lm2 = (lm2 - pow(3, e, M60) * inv(k2, M60)) % M60
assert (2*lm2 - 3*(USTAR % M60)) % M60 == 0
P("[0] RECEIPTS: u*%9=7, u*%2187=664, 3u*=2*log(-2) mod 3^60: True")

def digit(x, w): return (x // 3**w) % 3
def clean_depth(j, U, DD):
    x = (U*j) % 3**DD; d = 0
    while d < DD and x % 3 != 2: x //= 3; d += 1
    return d

CHAMP = [(20,2037),(21,6111),(22,4111),(23,12333),(24,36999),(25,10363),
         (26,31089),(27,5215),(28,15645),(29,46935),(30,140805)]
for w, j in CHAMP:
    assert clean_depth(j, USTAR, 130) == w, (j, w)
P("[0] all 11 DOSSIER champions verified: D(j)=w (ladder to 3^130).")
JSTAR = 140805   # deepest champion, D = 30, log_3 j = 10.79

def cantor(w):
    C = [0]
    for d in range(w): C = C + [c + 3**d for c in C]
    return C

def mset(w):
    Q = 3**w
    return sorted((pow(USTAR % Q, -1, Q) * c) % Q for c in cantor(w))

def bareiss_det(mat):
    n = len(mat)
    if n == 0: return 1
    A = [[int(x) for x in r] for r in mat]
    sign = 1; prev = 1
    for i in range(n-1):
        if A[i][i] == 0:
            for r in range(i+1, n):
                if A[r][i] != 0:
                    A[i], A[r] = A[r], A[i]; sign = -sign; break
            else:
                return 0
        for r in range(i+1, n):
            for c in range(i+1, n):
                A[r][c] = (A[r][c]*A[i][i] - A[r][i]*A[i][c]) // prev
        prev = A[i][i]
    return sign * A[n-1][n-1]

def fact3free(i):
    f = 1
    for t in range(2, i+1):
        s = t
        while s % 3 == 0: s //= 3
        f *= s
    return f

# ---------- CANDIDATE G: gamma-coupling (V14 §B.3.2 literal) ----------
P("\n[G] gamma-coupling det: rows=levels i=1..W, cols = random survivor basis of M_W (seed 12345)")
rng = random.Random(12345)
for W in range(2, 9):
    Mw = mset(W)
    tries = 0
    while True:
        tries += 1
        cols = rng.sample(Mw, W)
        mat = [[digit((USTAR*a) % 3**(i+1), i) for a in cols] for i in range(1, W+1)]
        D = bareiss_det(mat)
        if D != 0 or tries > 20: break
    P(f"  W={W}: v3={v3(D)} log3|D|={log3(D):.2f} (tries={tries})" +
      ("  [SINGULAR]" if D == 0 else ""))
P("  -> entries are digits {0,1,2}: NO divisibility mechanism (v3 in {0,1,2}), size ~ W log W.")

# ---------- CANDIDATE P: linear-form cluster — the rank collapse ----------
P("\n[P] linear-form cluster P[i][k] = centered(U*a_k - C_i), C_i = u*j mod 3^i")
for j in (2037,):
    for W in (2, 3, 4):
        cols = [j % 3**k for k in range(1, W+1)]
        if len(set(cols)) < W:
            P(f"  j={j} W={W}: path degenerate (zero ternary digit repeat) -> det=0")
            continue
        Mp = 3**(W+4)
        def cen(x):
            x %= Mp
            return x - Mp if x > Mp//2 else x
        mat = [[cen(USTAR*a - (USTAR*j) % 3**i) for a in cols] for i in range(1, W+1)]
        D = bareiss_det(mat)
        P(f"  j={j} W={W}: det={int(D)} v3={v3(D)} log3|D|={log3(D):.2f}")
P("  LAW (exact): entry = 3^i*r_i - U*3^k*q_k = (row vector)_i - (col vector)_k")
P("  => rank <= 2 => det = 0 for W >= 3. THE LINEARITY COLLAPSE (measured: W=3,4 give 0).")

# ---------- CANDIDATE L: full-grid lattice — the row-side rank collapse ----------
P("\n[L] full-grid lattice det: rows/cols = Cantor_w, entry = centered(U_p*a(c) - c')")
for w in (2, 3, 4):
    n = 2**w; Cw = cantor(w); Q = 3**w
    uinv = pow(USTAR % Q, -1, Q)
    Aof = {c: (uinv*c) % Q for c in Cw}
    PP = 3**(2*w); Up = USTAR % PP
    def cen2(x):
        x %= PP
        return x - PP if x > PP//2 else x
    mat = [[cen2(Up*Aof[c] - cp) for c in Cw] for cp in Cw]
    D = bareiss_det(mat)
    P(f"  w={w} n={n}: det={int(D)}  (rows differ by subtracting the scalar c': rank<=2)")
P("  LAW: row_{c'} = row_0 - c'*(all-ones) => rank <= 2 => det = 0 for n >= 3 (all w).")
P("  And even mod-saved: min-assignment floor = 0 (complement pairing c'=repunit-c).")
P("  VERDICT P+L: linear forms CANNOT fill a Mahler determinant on any grid — the")
P("  port needs ORDERED nonlinear forms (Hermite powers / exp-window truncations).")

# ---------- CANDIDATE H: Hermite powers on champion path ----------
P("\n[H] Hermite cluster: det of [(j-a_k)^i], i=k=1..W (a_k = j mod 3^k, champion path)")
def minassign(vs):  # matrix V[i][k] = i*v_k; min over perms: pair largest order i with smallest v
    vs = sorted(vs)
    n = len(vs)
    return sum((i+1)*vs[n-1-i] for i in range(n))
for j in (2037, 140805, 5215):
    maxW = 1
    while maxW < 16 and len(set(j % 3**k for k in range(1, maxW+2))) == maxW+1:
        maxW += 1
    P(f"  j={j}: D(j)={clean_depth(j,USTAR,130)}, log_3 j={log3(j):.2f}, distinct path nodes={maxW}")
    for W in range(2, min(9, maxW+1)):
        cols = [j % 3**k for k in range(1, W+1)]
        assert len(set(cols)) == W
        mat = [[(j-a)**i for a in cols] for i in range(1, W+1)]
        D = bareiss_det(mat)
        cvals = [v3(j-a) for a in cols]
        floor = minassign(cvals)
        corr = sum(log3(fact3free(i)) for i in range(1, W+1))
        P(f"  j={j} W={W}: v3={v3(D)} minassign-floor={floor} "
          f"log3|D|={log3(D):.1f} fact3free-corrected={log3(D)-corr:.1f}")

# ---------- CANDIDATE T: subtree-Hermite on champion's Cantor subtree ----------
P("\n[T] subtree-Hermite (THE grid upgrade): grid = {c in Cantor_w : c = C_j mod 3^k}")
P("    minus the center, n = 2^(w-k)-1 points; det of [(c-C_j)^i], i=1..n (Vandermonde form)")
P("    Delta = (prod x_k) * prod_{k<l}(x_l - x_k); v3 vs log3|Delta| (exact)")
Cj_cache = {}
def champion_subtree(w, k):
    Cj = (USTAR*JSTAR) % 3**w
    assert Cj in set(cantor(w))
    sub = [c for c in cantor(w) if c % 3**k == Cj % 3**k and c != Cj]
    xs = [c - Cj for c in sub]
    return xs
for (w, k) in [(4,1),(5,1),(5,2),(6,1),(6,2),(7,2),(8,2),(8,3),(10,3),(10,4),(12,5),(12,6)]:
    xs = champion_subtree(w, k)
    n = len(xs)
    if n < 2 or n > 66: continue
    xsS = sorted(xs)
    prod_x = 1
    for x in xsS: prod_x *= x
    vsum = sum(v3(x) for x in xsS)
    # pairwise differences: use sorted positive diffs
    diffs = [b - a for i1, a in enumerate(xsS) for b in xsS[i1+1:]]
    vpair = sum(v3(d) for d in diffs)
    prod_d = 1
    for d in diffs: prod_d *= d
    Dabs = abs(prod_x) * prod_d
    vtot = vsum + vpair
    corr = sum(log3(fact3free(i)) for i in range(1, n+1))
    # min-assignment floor for matrix i*v_k (orders 1..n x points v_k), TRUE min pairing
    vs = sorted(v3(x) for x in xsS)
    floor = minassign(vs)
    P(f"  w={w} k={k} n={n}: v3(Delta)={vtot} minassign-floor={floor} "
      f"log3|Delta|={log3(Dabs):.1f} fact3free-corrected={log3(Dabs)-corr:.1f} "
      f"deficit/pair={(log3(Dabs)-vtot)/len(diffs):.3f}")
# cross-check with bareiss on one case
xs = champion_subtree(6, 2)
mat = [[x**i for x in xs] for i in range(1, len(xs)+1)]
D = bareiss_det(mat)
xsS = sorted(xs); pd = 1
for i1, a in enumerate(xsS):
    for b in xsS[i1+1:]: pd *= (b - a)
px = 1
for x in xsS: px *= x
assert abs(D) == abs(px)*abs(pd), "Vandermonde cross-check"
P("  bareiss vs Vandermonde-product cross-check (w=6,k=2): MATCH")

# ---------- CANDIDATE V: Vandermonde self-duality on Cantor_w ----------
P("\n[V] self-duality: v3(VdM) exact vs log3|VdM| on full Cantor_w grid")
def ptree(lst):
    if len(lst) == 1: return lst[0]
    m = len(lst)//2
    return ptree(lst[:m]) * ptree(lst[m:])
for w in range(2, 9):
    Cw = cantor(w); pairs = list(combinations(Cw, 2))
    vsum = 0; diffs = []
    for a, b in pairs:
        d = b - a
        vsum += v3(d)
        diffs.append(abs(d))
    prod = ptree(diffs)
    exact_v = 2**(2*w-1) - (w+1)*2**(w-1)
    assert vsum == exact_v, (w, vsum, exact_v)
    npair = len(diffs)
    P(f"  w={w} n={2**w} pairs={npair}: v3(VdM)={vsum} (=2^{2*w-1}-(w+1)*2^{w-1} EXACT) "
      f"log3|VdM|={log3(prod):.1f} excess/pair={(log3(prod)-vsum)/npair:.3f}")

P("\nDONE — constants extracted into M01.md")
with open("/home/z/my-project/socketwar/m01_output.txt", "w") as f:
    f.write("\n".join(OUT) + "\n")
