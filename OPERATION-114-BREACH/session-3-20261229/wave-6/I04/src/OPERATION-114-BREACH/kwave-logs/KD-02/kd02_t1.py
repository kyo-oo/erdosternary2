# KD-02 Task 1: THE COLLISION COUNT (both faces) + engine self-tests + cross-checks.
# System Sigma_eps(p) on exponent classes v mod 3^(2p+2):
#    first2(4^v) = p  AND  4^(3v+eps) quiet mod 3^(2p+2).
# Structure (proved affine/odometer law, machine-verified here):
#    solutions(p) = 9 * B_eps(p) * 2^p,  B_eps(p) = scale-p bottleneck count
#    B_eps(p) = #{joint nodes at level p-1 whose FIRST2-child survives the seed column}.
# Joint-tree alignments: A1 (primary, per-level coupling: Q-depth t, cube-depth t+1),
#    A2 (KB-08: Q-depth t, cube-depth t+2), A3 (charter task-3: Q-depth t-1, cube-depth t-1).
import sys, json, time, math, pickle
sys.path.insert(0, '/home/z/breach-reports/K-work/KD-02')
from kd02_lib import P3, dig_pow4, quiet_mod, make_node, children

t0 = time.time()
LOG = open('/home/z/breach-reports/K-work/KD-02/kd02_t1.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

KB08_J1 = {3: 7, 4: 8, 5: 15, 6: 21, 7: 28, 8: 44, 9: 66, 10: 86, 11: 129, 12: 199}
KB08_J0 = {3: 4, 4: 7, 5: 12, 6: 17, 7: 25, 8: 38, 9: 60, 10: 97, 11: 144, 12: 196}
KB08_K1 = [0, 0, 1, 4, 3, 7, 10, 26, 27, 54, 75, 122, 153, 251, 317, 547]
KB08_K0 = [0, 1, 0, 3, 2, 9, 7, 19, 24, 50, 61, 128, 133, 281, 317, 604]
KB02_WIN = {3: 16, 4: 128, 5: 192, 6: 896}

# ---------- [S1] single-constraint laws ----------
log("=== [S1] single-constraint tree laws: |Q_t|=|C1_t|=|C0_t|=2^t, t<=16 ===")
def run_single(which, T):
    attr = {'Q': 'q', 'C1': 'c1', 'C0': 'c0'}[which]
    cur = [make_node(0, 0)]; counts = [1]
    for t in range(T):
        cur = [ch for nd in cur for ch in children(nd, t) if getattr(ch, attr) != 2]
        counts.append(len(cur))
    return counts
ok = True
for which in ('Q', 'C1', 'C0'):
    c = run_single(which, 16)
    law = all(c[t] == 2 ** t for t in range(17)); ok &= law
    log(f"  {which}: 2^t law t<=16: {'PASS' if law else 'FAIL'}")
assert ok

# ---------- [S2] joint trees (A1) + bottlenecks, both faces ----------
P_MAX = 32
log(f"=== [S2] joint trees (A1 alignment) and bottlenecks B1/B0, p<= {P_MAX} ===")
J1 = [make_node(0, 0)]; J0 = [make_node(0, 0)]
J1c = [1]; J0c = [1]
J1branch = {}; J0branch = {}; J1pairs = {}; J0pairs = {}
J1sets = {0: [0]}; J0sets = {0: [0]}
B1 = {}; B0 = {}
same1 = diff1 = same0 = diff0 = 0
for t in range(0, P_MAX):
    p = t + 1
    b1 = []; b0 = []
    n1_2 = n1_1 = n0_2 = n0_1 = 0
    h1 = [[0]*3 for _ in range(3)]; h0 = [[0]*3 for _ in range(3)]
    newJ1 = []; newJ0 = []
    for nd in J1:
        kids = children(nd, t)
        jQ = [j for j in range(3) if kids[j].q == 2]
        jC = [j for j in range(3) if kids[j].c1 == 2]
        assert len(jQ) == 1 and len(jC) == 1
        jQ, jC = jQ[0], jC[0]
        h1[jQ][jC] += 1
        if jQ == jC: same1 += 1; n1_2 += 1
        else: diff1 += 1; n1_1 += 1
        newJ1.extend(kids[j] for j in range(3) if j != jQ and j != jC)
        if kids[jQ].c1 != 2: b1.append(kids[jQ].v)
    for nd in J0:
        kids = children(nd, t)
        jQ = [j for j in range(3) if kids[j].q == 2]
        jC = [j for j in range(3) if kids[j].c0 == 2]
        assert len(jQ) == 1 and len(jC) == 1
        jQ, jC = jQ[0], jC[0]
        h0[jQ][jC] += 1
        if jQ == jC: same0 += 1; n0_2 += 1
        else: diff0 += 1; n0_1 += 1
        newJ0.extend(kids[j] for j in range(3) if j != jQ and j != jC)
        if kids[jQ].c0 != 2: b0.append(kids[jQ].v)
    B1[p] = sorted(b1); B0[p] = sorted(b0)
    J1 = newJ1; J0 = newJ0
    J1c.append(len(J1)); J0c.append(len(J0))
    J1branch[p] = (n1_2, n1_1); J0branch[p] = (n0_2, n0_1)
    J1pairs[p] = h1; J0pairs[p] = h0
    if len(J1) <= 600000: J1sets[p] = sorted(nd.v for nd in J1)
    if len(J0) <= 600000: J0sets[p] = sorted(nd.v for nd in J0)
    if p >= 20 or p <= 16:
        log(f"  level {t+1:2d} (p={p:2d}): |J1|={len(J1):8d} |J0|={len(J0):8d} "
            f"B1={len(B1[p]):6d} B0={len(B0[p]):6d}  [{time.time()-t0:6.1f}s]")
log(f"  small B-sets: B1(3)={B1[3]} B0(2)={B0[2]} B0(4)={B0[4]} B1(5)={B1[5][:8]}")

# A2 alignment (KB-08): Q-depth t, cube-depth t+2 = A1 filtered by cube digit t+2
A2_1 = {}; A2_0 = {}
for t in range(1, 22):
    if t in J1sets:
        A2_1[t] = sum(1 for v in J1sets[t] if dig_pow4(3*v+1, t+2) != 2)
        A2_0[t] = sum(1 for v in J0sets[t] if dig_pow4(3*v, t+2) != 2)
for t, val in KB08_J1.items():
    assert A2_1.get(t) == val, ("A2-J1 mismatch", t, A2_1.get(t), val)
for t, val in KB08_J0.items():
    assert A2_0.get(t) == val, ("A2-J0 mismatch", t, A2_0.get(t), val)
for p in range(1, 17):
    assert len(B1[p]) == KB08_K1[p-1], ("B1 mismatch", p)
    assert len(B0[p]) == KB08_K0[p-1], ("B0 mismatch", p)
for p, val in KB02_WIN.items():
    assert len(B1[p]) * 2**(p+1) == val
log("  cross-checks: A2-J tables = KB-08 (t<=12); B1/B0 = KB-08 K_p/K0_p (p<=16); "
    "KB-02 window survivors p<=6: ALL PASS")

# A3 alignment (charter task-3): Q-depth t-1 AND cube-depth t-1, classes mod 3^t
log("=== [S2b] charter alignment A3(t) = #{v mod 3^t: 4^v quiet mod 3^t, 4^(3v+1) quiet mod 3^t} ===")
A3_1 = {}; A3_0 = {}
def qtree(T):
    cur = [make_node(0, 0)]
    for t in range(T):
        cur = [ch for nd in cur for ch in children(nd, t) if ch.q != 2]
    return cur
for t in range(1, 21):
    nodes = qtree(t-1)                     # Q-depth t-1 (digits 0..t-1), classes mod 3^(t-1)
    n1 = sum(1 for nd in nodes if quiet_mod(pow(4, 3*nd.v+1, P3(t)), t))
    n0 = sum(1 for nd in nodes if quiet_mod(pow(64, nd.v, P3(t)), t))
    A3_1[t] = 3 * n1; A3_0[t] = 3 * n0     # x3 free lifts mod 3^t (digit t-1 of v unconstrained by A3-Q? NO:
    # Q-depth t-1 = digits 0..t-1 of 4^v => determined by v mod 3^(t-1): the lift digit is free.
    log(f"  A3(t={t:2d}): F1 {A3_1[t]:9d}   F0 {A3_0[t]:9d}  [{time.time()-t0:6.1f}s]")

# ---------- [S3] doubling law ----------
log("=== [S3] doubling law: N(p,D) = B_eps(p)*2^(D-p) (C-only levels: exactly 2 of 3 children) ===")
def c_ext_count(classes, p, D, face):
    attr = 'c1' if face == 1 else 'c0'
    cur = [make_node(v, p) for v in classes]
    cnt = [len(cur)]
    for t in range(p, D):
        cur = [ch for nd in cur for ch in children(nd, t) if getattr(ch, attr) != 2]
        cnt.append(len(cur))
    return cnt
for p in (3, 4, 5, 6, 8):
    D = 2 * p + 4
    c1 = c_ext_count(B1[p], p, D, 1); c0 = c_ext_count(B0[p], p, D, 0)
    law1 = all(c1[i] == len(B1[p]) * 2**i for i in range(D - p + 1))
    law0 = all(c0[i] == len(B0[p]) * 2**i for i in range(D - p + 1))
    log(f"  p={p}: F1 {c1} {'PASS' if law1 else 'FAIL'}; F0 {c0} {'PASS' if law0 else 'FAIL'}")
    assert law1 and law0

# ---------- [S4] full independent brute of Sigma_eps(p), p=2..6 ----------
log("=== [S4] brute force of Sigma_eps(p) over ALL v mod 3^(2p+2), p=2..6, both faces ===")
def quiet_tab(k):
    tab = bytearray(P3(k)); tab[0] = 1
    for i in range(1, P3(k)):
        tab[i] = 1 if (i % 3 != 2) and tab[i // 3] else 0
    return tab
for p in range(2, 7):
    TOT = P3(2 * p + 2); tab = quiet_tab(2 * p + 2); Mp1 = P3(p + 1)
    f2 = [v for v in range(Mp1)
          if all(dig_pow4(v, i) != 2 for i in range(p)) and dig_pow4(v, p) == 2]
    cnt1 = cnt0 = 0
    for v0 in f2:
        for m in range(TOT // Mp1):
            v = v0 + m * Mp1
            if tab[pow(4, 3*v+1, TOT)]: cnt1 += 1
            if tab[pow(64, v, TOT)]: cnt0 += 1
    sol1 = 9 * len(B1[p]) * 2**p; sol0 = 9 * len(B0[p]) * 2**p
    log(f"  p={p}: brute F1={cnt1} vs formula {sol1} {'PASS' if cnt1==sol1 else 'FAIL'}; "
        f"F0={cnt0} vs {sol0} {'PASS' if cnt0==sol0 else 'FAIL'}")
    assert cnt1 == sol1 and cnt0 == sol0

# ---------- [S5] solutions table + fits ----------
log("=== [S5] solutions(p)=9*B(p)*2^p ; rate=solutions/3^(2p+2); growth fits ===")
log("  p |    B1    sol1        rate1    |    B0    sol0        rate0")
rows = []
for p in range(1, P_MAX + 1):
    s1 = 9 * len(B1[p]) * 2**p; s0 = 9 * len(B0[p]) * 2**p
    rows.append((p, len(B1[p]), s1, s1 / P3(2*p+2), len(B0[p]), s0, s0 / P3(2*p+2)))
    log(f"  {p:2d} | {len(B1[p]):6d} {s1:11d} {rows[-1][3]:.3e} | {len(B0[p]):6d} {s0:11d} {rows[-1][6]:.3e}")
def fit_slope(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    b = sum((x-mx)*(y-my) for x, y in zip(xs, ys)) / sum((x-mx)**2 for x in xs)
    return my - b*mx, b
for name, col, lo in (("B1", 1, 8), ("B0", 4, 8), ("B1", 1, 18), ("B0", 4, 18)):
    xs = [r[0] for r in rows if r[0] >= lo]
    ys = [math.log(r[col], 3) for r in rows if r[0] >= lo]
    a, b = fit_slope(xs, ys)
    log(f"  fit log3 {name}(p) = {b:.4f}*p + {a:.3f}  (p>={lo})")
for name, col in (("sol1", 2), ("sol0", 5)):
    xs = [r[0] for r in rows if r[0] >= 8]
    ys = [math.log(r[col], 3) for r in rows if r[0] >= 8]
    a, b = fit_slope(xs, ys)
    log(f"  fit log3 {name}(p) = {b:.4f}*p + {a:.3f}  =>  c = 2 - {b:.4f} = {2-b:.4f}")
# A3 fits
for name, d in (("A3_1", A3_1), ("A3_0", A3_0)):
    xs = [t for t in range(8, 21)]
    ys = [math.log(d[t], 3) for t in range(8, 21)]
    a, b = fit_slope(xs, ys)
    log(f"  fit log3 {name}(t) = {b:.4f}*t + {a:.3f}  (t=8..20)")

pickle.dump({'B1': B1, 'B0': B0, 'J1sets': J1sets, 'J0sets': J0sets},
            open('/home/z/breach-reports/K-work/KD-02/kd02_t1.pkl', 'wb'))
json.dump({
    'J1': J1c, 'J0': J0c, 'A2_1': A2_1, 'A2_0': A2_0, 'A3_1': A3_1, 'A3_0': A3_0,
    'B1': {p: B1[p] for p in B1 if p <= 20}, 'B0': {p: B0[p] for p in B0 if p <= 20},
    'B1n': {p: len(B1[p]) for p in B1}, 'B0n': {p: len(B0[p]) for p in B0},
    'J1branch': {str(k): v for k, v in J1branch.items()},
    'J0branch': {str(k): v for k, v in J0branch.items()},
    'J1pairs': {str(k): v for k, v in J1pairs.items()},
    'J0pairs': {str(k): v for k, v in J0pairs.items()},
    'same1': same1, 'diff1': diff1, 'same0': same0, 'diff0': diff0,
    'rows': rows, 'P_MAX': P_MAX,
}, open('/home/z/breach-reports/K-work/KD-02/kd02_t1.json', 'w'))
log(f"TOTAL TIME {time.time()-t0:.1f}s — ALL CHECKS PASS")
LOG.close()
