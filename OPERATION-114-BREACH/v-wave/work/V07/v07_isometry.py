# v07_isometry.py — SEAT V07: the isometry law (j -> T is a 3-ADIC ISOMETRY, A16-banked)
# joined to the V06 ladder = the descent-step machinery (how one rung maps to the next).
# Objects (PINNED): chart (a,s,j), s>=1, 3|/ j, 4^a < 3^{s+1}; T_{a,s,j} = 4^a·j·u*·E_s(j);
#   E_s(j) = (exp3(W)-1)/W, W = 3^{s+1}·j·u*.
# V07 theorems to verify:
#  (I1) isometry: v3(T(j)-T(j')) = v3(j-j') for ALL j,j' (chart fixed)  [A16 T3, re-derived]
#  (I2) EXACT descent-step formula: T(j+h)-T(j) = h·u*·4^{a+3^s·j}·F(3^{s+1}·h·u*),
#       F(Y)=(exp3(Y)-1)/Y = sum_{k>=0} Y^k/(k+1)!, F(Y) = 1 mod 3^{v3(Y)};
#       proof: T(j+h)-T(j) = 4^a[exp3(W+Y)-exp3(W)]/3^{s+1} = 4^a·exp3(W)·(exp3(Y)-1)/3^{s+1}
#            = h·u*·4^{a+3^s·j}·F(Y).   [Y = 3^{s+1}hu*]
#  (I3) odometer child law on the ladder: for rung a (anchor 0, s=a), node w, child step
#       h = r·3^{a+1+i}: rows < a+1+i of T unchanged; row a+1+i shifts by exactly r:
#       d_{a+1+i}(T_a(w+h)) = d_{a+1+i}(T_a(w)) + r (mod 3); hence exactly one of the 3
#       children dies (r* = 2 - row value mod 3) — the branching law in ladder coordinates,
#       i.e. the rung->rung descent step.
#  (I4) bijection mod 3^N: j mod 3^N -> T(j) mod 3^N is a bijection (isometry consequence).
#  (I5) cube-lift rung relation: T_{0,a}(3w) = 3·T_{0,a+1}(w) (exact int), i.e. E_a(3w)=E_{a+1}(w)
#       (same W) — the window slides one row per rung.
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

def F_mod(Y, N):
    """F(Y) = (exp3(Y)-1)/Y = sum_{k>=0} Y^k/(k+1)!  mod 3^N. Y given mod 3^{N+?} exact int with v3(Y)>=1.
    term k valuation: k*v3(Y) - v3((k+1)!). Skip (never break) when >= N."""
    M = 3**N
    vy = v3(Y)
    total = 0  # sum over ALL k >= 0 of Y^k/(k+1)!  (k=0 term is 1)
    fact = 1  # (k+1)!
    for k in range(0, 2*N + 10):
        v = k*vy - v3(fact)
        if v >= N:
            fact *= (k + 2)
            continue
        den = (fact // 3**v3(fact)) % M
        t = pow(Y // 3**vy, k, M) * pow(3, v, M) % M * pow(den, -1, M) % M
        total = (total + t) % M
        fact *= (k + 2)
    return total % M

def Tmod(a, s, j, N):
    """T_{a,s,j} mod 3^N via the independent integer route pow(4,K)."""
    K = a + 3**s * j
    M = 3**(s + 1 + N)
    return ((pow(4, K, M) - pow(4, a, M)) % M) // 3**(s+1)

# ---------- I1: isometry, all pairs of units mod 3^m, charts (0,a) a=1..4, (1,1), (4,2) ----------
charts = [(0,1),(0,2),(0,3),(0,4),(1,1),(4,2)]
for (a, s) in charts:
    for m in (4, 5):
        N = 2*m + 2
        mods = 3**m
        js = [j for j in range(mods) if j % 3]
        Tvals = {j: Tmod(a, s, j, N) for j in js}
        okc = 0
        for j in js:
            for j2 in js:
                if j2 <= j: continue
                vL = v3(j - j2); vR = v3(Tvals[j] - Tvals[j2])
                okc += chk(f"isometry a={a} s={s} m={m} j={j},{j2}", vL == vR, f"{vL} vs {vR}")
        # also non-unit pairs (j or j' divisible by 3) on a sample: isometry holds on ALL of Z_3
        for j in (0, 3, 9, 27, 81, 243):
            for j2 in js[:9]:
                vL = v3(j - j2); vR = v3(Tmod(a, s, j, N) - Tvals[j2])
                chk(f"isometry(non-unit) a={a} s={s} j={j},{j2}", vL == vR)
print(el(), "I1 isometry pairs done, fails =", FAIL[0])

# ---------- I2: exact descent-step formula (second, independent method) ----------
# T(j+h)-T(j) == h*u* * 4^{a+3^s j} * F(3^{s+1} h u*)  mod 3^N   [F via own series; 4^{a+3^s j} via pow]
rng = [(0,1),(0,2),(0,3),(1,1),(4,2),(1,3)]
for (a, s) in rng:
    for j in (1, 4, 7, 13, 40, 121, 365, 1093, 3280):
        for h in (1, 2, 3, 6, 9, 27, 81, 243, 729, 2187, 1 + 3**3, 2 + 2*3**5):
            N = 14
            lhs = (Tmod(a, s, j + h, N) - Tmod(a, s, j, N)) % 3**N
            Y = (3**(s+1) * h % 3**(N+1)) * U(N+1) % 3**(N+1)
            rhs = (h % 3**N) * U(N) % 3**N * pow(4, a + 3**s * j, 3**N) % 3**N * F_mod(Y, N) % 3**N
            chk(f"I2 step formula a={a} s={s} j={j} h={h}", lhs == rhs, f"{lhs} vs {rhs}")
print(el(), "I2 descent-step formula done, fails =", FAIL[0])

# F congruence: F(Y) == 1 mod 3^{v3(Y)} (and NOT mod 3^{v3(Y)+1} unless Y=0 mod high)
for vy in (1, 2, 3, 4, 6):
    Y = 3**vy * 4  # any unit multiple
    Fv = F_mod(Y, vy + 3)
    chk(f"F(Y)=1 mod 3^{vy}", Fv % 3**vy == 1)
print(el(), "F congruence class done, fails =", FAIL[0])

# ---------- I3: odometer child law on ladder rungs a=1..5 ----------
for a in range(1, 6):
    m1 = 3**(a+1); uW = U(a+1)
    # collect ALL window-clean nodes w (3-free, rows 0..a clean) — the level-(2a+1) tree slice
    nodes = []
    for w in range(1, m1):
        if w % 3 == 0: continue
        win = (w * uW) % m1
        if all(dd in (0, 1) for dd in digs(win, a+1)):
            nodes.append(w)
    chk(f"rung a={a}: node count 2^a", len(nodes) == 2**a, str(len(nodes)))
    N = 2*a + 10
    for w in nodes:
        T0w = Tmod(0, a, w, N)
        for i in range(0, 4):                      # child step at rows a+1+i
            step = 3**(a+1+i)
            row = a + 1 + i
            d0 = digs(T0w, N)[row]
            dies = 0
            for r in (0, 1, 2):
                Tw = Tmod(0, a, w + r*step, N)
                dw = digs(Tw, N)
                chk(f"I3 row shift a={a} w={w} i={i} r={r}", dw[row] == (d0 + r) % 3,
                    f"{dw[row]} vs {(d0+r)%3}")
                chk(f"I3 frozen rows a={a} w={w} i={i} r={r}", dw[:row] == digs(T0w, N)[:row])
                if dw[row] == 2: dies += 1
            chk(f"I3 exactly one child dies a={a} w={w} i={i}", dies == 1, str(dies))
print(el(), "I3 odometer child law done, fails =", FAIL[0])

# ---------- I4: bijection mod 3^N ----------
for (a, s) in [(0,1),(0,3),(1,1)]:
    for N in (6, 7, 8):
        mods = 3**N
        img = set()
        for j in range(mods):
            img.add(Tmod(a, s, j, N))
        chk(f"I4 bijection mod 3^{N} chart ({a},{s})", len(img) == mods, str(len(img)))
print(el(), "I4 bijections done, fails =", FAIL[0])

# ---------- I5: cube-lift rung relation ----------
for a in (1, 2, 3):
    for w in (1, 2, 4, 5, 7, 13, 40):
        K = 3**(a+1) * w
        lhs = (4**K - 1) // 3**(a+1)        # T_{0,a}(3w) with j=3w
        rhs = 3 * ((4**K - 1) // 3**(a+2))  # 3·T_{0,a+1}(w)
        chk(f"I5 T_a(3w)=3T_(a+1)(w) a={a} w={w}", lhs == rhs)
# window slide: rows of T_a(3w) = 0, then rows of w·u* (shifted by one)
for a in (1, 2, 3):
    w = 4
    K = 3**(a+1) * w
    Ta = (4**K - 1) // 3**(a+1)
    uw = U(a+2)
    Ld = digs((w * uw) % 3**(a+2), a+2)
    chk(f"I5 window slide a={a}", digs(Ta % 3**(a+1), a+1) == [0] + Ld[:a])
print(el(), "I5 cube-lift done, fails =", FAIL[0])

print("=" * 60)
print(f"V07 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
