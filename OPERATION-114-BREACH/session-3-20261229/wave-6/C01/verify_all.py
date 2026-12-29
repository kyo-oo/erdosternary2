"""C01 consolidated verification (python3 -I verify_all.py). Reproduces every count quoted in the report.
Exact integer arithmetic only. Runtime ~3 min."""
import sys, time, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, no11, quiet_numbers, support, digs
t0 = time.time()
def rep(*a): print(*a, "| t=%ds" % round(time.time() - t0), flush=True)

# ---------- Theorem S (squares) ----------
P = 16
sol = [y for y in quiet_numbers(P) if quiet(y * y)]
rep("S: quiet Y<3^16 with Y^2 quiet:", len(sol), "== {0} u {3^a}:", sol == [0] + [3 ** a for a in range(P)])
nodes = [0]; cnt = []
for p in range(1, 21):                       # Z_3 tree with correct window: Y^2 quiet mod 3^(2p-1)
    m = 3 ** (2 * p - 1); nxt = []
    for y in nodes:
        for e in (0, 1):
            yy = y + e * 3 ** (p - 1)
            if quiet(yy * yy % m): nxt.append(yy)
    nodes = nxt; cnt.append(len(nodes))
rep("S: Z_3 tree levels 1..20 == [p+1]:", cnt == [p + 1 for p in range(1, 21)])
# Lemma C (leading-gap product)
Q = [y for y in quiet_numbers(9) if y % 3 == 1 and y != 1]
bad = [(y, z) for y in Q for z in Q if support(y)[1] == support(z)[1] and quiet(y * z)]
rep("C: leading-gap product, pairs", len(Q) ** 2, "counterexamples:", len(bad))

# ---------- Theorem P (n = 2 mod 3) ----------
cnt = 0; bad = []
for y in quiet_numbers(12):
    if y % 9 == 1 and y != 1:
        cnt += 1
        if any(quiet(y ** n) for n in (2, 5, 8, 14)): bad.append(y)
rep("P: quiet Y<3^12, Y=1 mod 9, Y!=1:", cnt, "counterexamples (n=2,5,8,14):", len(bad))

# ---------- Cubes: unit trees, F_0/F_1 census, double trees ----------
P = 20
def unit_tree(mult, P):
    levels = [[1]]
    for p in range(1, P):
        m = 3 ** (p + 2); nxt = []
        for n in levels[-1]:
            for e in (0, 1, 2):
                nn = n + e * 3 ** p
                if quiet(mult * nn ** 3 % m): nxt.append(nn)
        levels.append(nxt)
    return levels
L0 = unit_tree(1, P); L1 = unit_tree(4, P)
rep("cube trees full binary (2^p unit nodes at level p+1, p=1..19):", [len(x) for x in L0[1:]] == [2 ** p for p in range(1, P)], [len(x) for x in L1[1:]] == [2 ** p for p in range(1, P)])
bad = 0; cnt = 0
for Y in range(1, 3 ** 13):
    if not quiet(Y): continue
    s = support(Y); a = s[0]; L = 1
    while L < len(s) and s[L] == a + L: L += 1
    if L % 2 == 0 and L >= 2:
        cnt += 1
        if quiet(Y ** 3) or (Y ** 3) // 3 ** (3 * a + L + 1) % 3 != 2: bad += 1
rep("R1: quiet Y<3^13 with even lowest run L>=2:", cnt, " violations (cube quiet or digit 2 not at 3a+L+1):", bad)
def full(U):
    c = 1
    for m in U:
        a = 0
        while 3 ** a * m < 3 ** P: c += 1; a += 1
    return c
F0 = sorted(n for n in L0[P - 1] if quiet(n ** 3)); F1 = sorted(n for n in L1[P - 1] if quiet(4 * n ** 3))
rep("F_0 < 3^20:", full(F0), " F_1 < 3^20:", full(F1))
rep("  units: n^3 quiet", len(F0), "(quiet", len([n for n in F0 if quiet(n)]), "loud", sorted(n for n in F0 if not quiet(n)), ")",
    " 4n^3 quiet", len(F1), "(quiet", len([n for n in F1 if quiet(n)]), ", loud-cube", len([n for n in F1 if not quiet(n ** 3)]), ")")
rep("  F_0 units: no11(Y^3) <=> 4Y^3 quiet:", all(no11(n ** 3) == quiet(4 * n ** 3) for n in F0))
rep("  cores:", [(c, quiet(c ** 3), quiet(4 * c ** 3)) for c in (562, 7489, 61933)])
# three-element classification and run theorem
ok = [(b, c) for b in range(1, 14) for c in range(b + 1, 23 - b) if quiet((1 + 3 ** b + 3 ** c) ** 3)]
rep("T3: (b,c) with (1+3^b+3^c)^3 quiet:", ok, "== [(1,2)]+[(b,2b-1),b=3..11]:", ok == [(1, 2)] + [(b, 2 * b - 1) for b in range(3, 8)])
rep("T-run: N in 1..19 with R_N^3 quiet == odd N:", [N for N in range(1, 20) if quiet(((3 ** N - 1) // 2) ** 3)] == list(range(1, 20, 2)))
rep("T-run: digit_{N+1}(R_N^3)=2 for even N:", all(((3 ** N - 1) // 2) ** 3 // 3 ** (N + 1) % 3 == 2 for N in range(2, 20, 2)))
rep("T2: gaps b<20 with (1+3^b)^3 quiet == b>=2:", [b for b in range(1, 20) if quiet((1 + 3 ** b) ** 3)] == list(range(2, 20)))
# double trees (quiet Y and Y^3 quiet): total and unit-only, to level 30
def double_total(mult, P=30):
    nodes = [0, 1]; out = {}
    for p in range(1, P + 1):
        m = 3 ** (p + 2); nxt = []
        for n in nodes:
            for e in (0, 1):
                nn = n + e * 3 ** p
                if quiet(mult * nn ** 3 % m): nxt.append(nn)
        nodes = nxt
        if p in (10, 20, 26, 30): out[p] = len(nodes)
    return out
def double_unit(mult, P=30):
    nodes = [1]; out = {}
    for p in range(1, P + 1):
        m = 3 ** (p + 2); nxt = []
        for n in nodes:
            for e in (0, 1):
                nn = n + e * 3 ** p
                if quiet(mult * nn ** 3 % m): nxt.append(nn)
        nodes = nxt
        if p in (10, 20, 30): out[p] = len(nodes)
    return out
T0 = double_total(1); U0 = double_unit(1)
rep("double tree total (quiet & n^3 quiet) at p=10,20,30:", T0, " fraction of quiet n mod 3^31 (2^31):", round(T0[30] / 2 ** 31, 5))
rep("double tree units at p=10,20,30:", U0, " fraction of quiet units at 30:", round(U0[30] / 2 ** 30, 6))
T1 = double_total(4, 26); U1 = double_unit(4)
rep("same for 4n^3: total (p=10,20,26)", T1, " fraction of quiet mod 3^27:", round(T1[26] / 2 ** 27, 6), "| units", U1, " fraction", round(U1[30] / 2 ** 30, 6))

# ---------- Task 3: families ----------
rep("integer K<=40 with 4^K quiet:", [K for K in range(41) if quiet(4 ** K)])
for K in (1, 4):
    Y = 4 ** K
    rep("  K=%d:" % K, "4^2K", quiet(Y * Y), "4^3K", quiet(Y ** 3), "4^4K", quiet(Y ** 4), "4^5K", quiet(Y ** 5), "4^(K^2)", quiet(4 ** (K * K)),
        "2*4^K", quiet(2 * Y), "(4^K-1)/3", quiet((Y - 1) // 3), "4^K-1", quiet(Y - 1), "4^K+1", quiet(Y + 1))
def comp(f, P=18):
    nodes = [0]; out = []
    for p in range(1, P + 1):
        m = 3 ** (p + 1); nxt = []
        for K in nodes:
            for e in (0, 1, 2):
                KK = K + e * 3 ** (p - 1)
                if quiet(pow(4, KK, m)) and quiet(pow(4, f(KK), m)): nxt.append(KK)
        nodes = nxt; out.append(len(nodes))
    return out
rep("quiet tree sizes == 2^p (levels 2..19), i.e. 2^(p-1) nodes at level p:", comp(lambda K: 0) == [2 ** p for p in range(1, 19)])
for name, f in (("2K", lambda K: 2 * K), ("5K", lambda K: 5 * K), ("8K", lambda K: 8 * K), ("3K", lambda K: 3 * K), ("4K", lambda K: 4 * K), ("K^2", lambda K: K * K)):
    rep("  double tree (4^K, 4^(%s)) levels 1..18:" % name, comp(f))
nodes = [0]
for p in range(1, 7):
    m = 3 ** (p + 1); nxt = []
    for K in nodes:
        for e in (0, 1, 2):
            KK = K + e * 3 ** (p - 1)
            if quiet(pow(4, KK, m)) and quiet(pow(4, 3 * KK, m)): nxt.append(KK)
    nodes = nxt
rep("(K,3K) double tree level-6 classes mod 27:", sorted(set(K % 27 for K in nodes)))
a = [K for K in range(1, 3 ** 8, 9) if quiet(pow(4, K, 3 ** 9))]
rep("K=1 mod 9, 4^K quiet mod 3^9 (<3^8):", len(a), "all 4^(3K)=64 mod 81:", all(pow(4, 3 * K, 81) == 64 for K in a),
    "| K=6 mod 9 => 4^(3K)=55 mod 81:", all(pow(4, 3 * K, 81) == 55 for K in range(6, 3 ** 6, 9)))
rep("done")
