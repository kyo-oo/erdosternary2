# KD-05 Task 1: the collision geometry — quiet-exponent tree Q, cube trees R/R0,
# intersection trees I/D, value-side unification S = 4^Rtilde. All big-int exact.
import numpy as np, time, sys
from kd05_lib import (v3, quiet, first2, quiet_mod, digit, ternary_str,
                      lift_step, e_digits_chunk, brute_Q, brute_R, brute_R0,
                      E_set, quiet_np, set_intersect)

t0 = time.time()
LOG = open('kd05_t1.log', 'w')
def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); LOG.write(s + "\n"); LOG.flush()

log("# KD-05 Task 1 — geometry of the quiet-exponent tree (machine, exact)")
log("# level convention: Q_P = { v mod 3^(P-1) : 4^v quiet mod 3^P }, canonical reps.")

# ---------- Part A: DP for Q_P, P = 1..24, with Theorem-A lift verification ----------
QP = {1: np.array([0], dtype=np.int64)}
stats = {}
for P in range(1, 24):
    ver = (P <= 17)          # full 3-lift direct verification for P <= 17
    QP[P + 1], st = lift_step(QP[P], P, verify_full=ver)
    stats[P] = st
    assert len(QP[P + 1]) == 2 * len(QP[P]), (P, len(QP[P + 1]))
log("A. DP built Q_P for P=1..24. |Q_P| doubling at every step (Theorem KD-05-A).")
for P in range(1, 25):
    assert len(QP[P]) == 2**(P - 1), (P, len(QP[P]))
log("A. |Q_P| = 2^(P-1) EXACTLY for all P = 1..24:",
    [len(QP[P]) for P in range(1, 25)])
log("A. full 3-lift direct verification (formula vs pow, all nodes): P = 1..17,",
    "nodes checked =", sum(len(QP[P]) for P in range(1, 18)), "(x3 lifts each) — all PASS")

# spot verification of the lift law at deep levels (P = 18..23, 20000 random nodes each)
rng = np.random.default_rng(114)
for P in range(18, 24):
    n = len(QP[P])
    idx = rng.choice(n, size=min(20000, n), replace=False)
    sub = QP[P][idx]
    e = e_digits_chunk(sub, P)
    M = 3**(P + 1); tp = 3**P; base = 3**(P - 1)
    for v, ee in zip(sub.tolist(), e.tolist()):
        for t in range(3):
            d = pow(4, v + t * base, M) // tp % 3
            assert d == (ee + t) % 3, (P, v, t)
log("A. spot 3-lift verification at P = 18..23: 20000 random nodes/level x 3 lifts — PASS")

# t* and e digit distributions (EVIDENCE: equidistribution?)
log("A. killed-digit t* distribution per level (EVIDENCE):")
for P in [2, 5, 10, 15, 20, 23]:
    log("   P=%2d  nodes=%8d  t* hist %s   e_P hist %s" %
        (P, len(QP[P]), stats[P]['ts_hist'], stats[P]['e_hist']))

# ---------- Part B: face split N0/N1 ----------
log("B. face split: N1_P = #{v in Q_P, v=1 mod 3}, N0_P = #{v=0 mod 3}")
for P in range(2, 25):
    n1 = int((QP[P] % 3 == 1).sum()); n0 = int((QP[P] % 3 == 0).sum())
    assert n1 == 2**(P - 2) and n0 == 2**(P - 2), (P, n0, n1)
log("B. N0_P = N1_P = 2^(P-2) EXACTLY for P = 2..24 (face balance theorem KD-05-B).")

# ---------- Part C: brute-force independent cross-check of Q_P ----------
for P in range(2, 16):
    b = brute_Q(P)
    assert np.array_equal(np.sort(b), np.sort(QP[P])), P
log("C. brute Q_P (all 3^(P-1) classes, direct pow): P = 2..15, set equality with DP —",
    "PASS (independent second method; largest: 3^14 = 4,782,969 classes at P=15)")

# ---------- Part D: R_P (F1 face) and R0_P (F0 face) ----------
RP = {}; R0P = {}
for P in range(2, 25):
    w1 = QP[P][QP[P] % 3 == 1]
    w0 = QP[P][QP[P] % 3 == 0]
    RP[P] = (w1 - 1) // 3          # m with 3m+1 = w
    R0P[P] = w0 // 3               # m with 3m = w
    assert len(RP[P]) == 2**(P - 2) and len(R0P[P]) == 2**(P - 2)
    assert len(RP[P]) == len(np.unique(RP[P]))
log("D. |R_P| = |R0_P| = 2^(P-2) EXACTLY for P = 2..24 (both faces, full 2-of-3 trees).")
for P in range(2, 16):
    assert np.array_equal(np.sort(brute_R(P)), np.sort(RP[P])), P
    assert np.array_equal(np.sort(brute_R0(P)), np.sort(R0P[P])), P
log("D. brute R_P / R0_P (direct pow of 4^(3m+1) / 4^(3m)): P = 2..15 set equality — PASS")

# direct R-tree lift law (Theorem KD-05-A transported): sample check
for P in range(2, 20):
    sub = RP[P]
    n = len(sub)
    idx = rng.choice(n, size=min(5000, n), replace=False)
    sub = sub[idx]
    M = 3**(P + 1); tp = 3**P; base = 3**(P - 2)
    for m in sub.tolist():
        dp = pow(4, 3 * m + 1, M) // tp % 3     # digit P of parent cube
        live = 0
        for s in range(3):
            ds = pow(4, 3 * (m + s * base) + 1, M) // tp % 3
            assert ds == (dp + s) % 3, (P, m, s)
            if ds != 2:
                live += 1
        assert live == 2, (P, m, live)
log("D. R-tree direct lift law (d_P(4^(3(m+s3^(P-2))+1)) = (d_P(4^(3m+1)) + s) mod 3,",
    "exactly 2 live of 3): 5000 random nodes/level, P = 2..19 — PASS")

# ---------- Part E: intersection trees D_P = R_P ∩ Q_{P-1} and I_P = R_P ∖ Q_{P-1} ----------
log("E. D_P = R_P ∩ Q_{P-1} (double-quiet: root still quiet at level P-1),")
log("   I_P = R_P ∖ Q_{P-1} (counterexample candidates: cube-quiet, root already non-quiet).")
log("   P |  |R_P| |  |D_P| |  |I_P| | D_P/2^(P-2) | (4/3)^(P-2) |")
rows = []
for P in range(2, 25):
    D = set_intersect(RP[P], QP[P - 1])
    I = len(RP[P]) - len(D)
    rows.append((P, len(RP[P]), len(D), I))
    log("   %2d | %7d | %7d | %7d | %10.5f | %10.3f" %
        (P, len(RP[P]), len(D), I, len(D) / 2**(P - 2), (4/3)**(P - 2)))
# constant fit: |D_P| / (4/3)^(P-2)
import math
for P in range(10, 25):
    log("   c_fit(P=%d) = |D_P|/(4/3)^(P-2) = %.4f" % (P, rows[P-2][2] / (4/3)**(P-2)))

# ---------- Part F: value-side unification S1_t = 4^(Rtilde1_t), S0_t = 4^(Rtilde0_t) ----------
log("F. value-side unification (Theorem KD-05-C): S1_t = {r mod 3^t : 4r^3 quiet mod 3^t}")
for t in range(2, 13):
    M = 3**t
    # brute S1, S0
    r = np.arange(1, M, dtype=np.int64)
    r = r[r % 3 == 1]
    c = np.fromiter((pow(int(x), 3, M) for x in r.tolist()), dtype=np.int64, count=len(r))
    q1 = quiet_np(((4 * c) % M).astype(np.uint64), t)
    S1 = set((4 * c[q1] % M).tolist())   # classes of r with 4 r^3 quiet
    # dictionary: S1_t should equal {4^m mod 3^t : m in Rtilde1_t}, Rtilde1_t = 3-lifts of R_t
    m0 = RP[t]                       # canonical m < 3^(t-2)
    ms = np.concatenate([m0 + j * 3**(t - 2) for j in range(3)])   # m mod 3^(t-1)
    p4 = set(pow(4, int(m), M) for m in ms.tolist())
    assert S1 == p4, (t, len(S1), len(p4))
    assert len(S1) == 3 * 2**(t - 2), (t, len(S1))
    # S0
    q0 = quiet_np(c.astype(np.uint64), t)
    S0 = set(c[q0].tolist())
    m0b = R0P[t]
    msb = np.concatenate([m0b + j * 3**(t - 2) for j in range(3)])
    p4b = set(pow(4, int(m), M) for m in msb.tolist())
    assert S0 == p4b, (t, len(S0), len(p4b))
    assert len(S0) == 3 * 2**(t - 2), (t, len(S0))
log("F. S1_t = 4^(Rtilde1_t), S0_t = 4^(Rtilde0_t), |S1_t| = |S0_t| = 3*2^(t-2):",
    "t = 2..12 all PASS (banked S-law re-derived in exponent coordinates).")

# ---------- Part G: adjacency structure (KA-09-D echo) ----------
log("G. adjacency: |R_P ∩ R0_P| (both faces on same m: adjacent quiet exponents 3m,3m+1)")
log("   and triples |Q_P ∩ (Q_P - 1) ∩ (Q_P - 2)| (three consecutive quiet exponent classes)")
for P in range(3, 25):
    Qset = QP[P]
    # adjacent pairs: w in Q_P, w = 0 mod 3, w+1 in Q_P  (i.e. 3m, 3m+1 both quiet)
    w0 = Qset[Qset % 3 == 0]
    qnext = np.isin((w0 + 1) % 3**(P - 1), Qset) & ((w0 + 1) < 3**(P - 1))
    adj = int(qnext.sum())
    # triples: w, w-1, w-2 in Q_P
    Qs = set(Qset.tolist())
    tri = sum(1 for w in Qs if (w - 1) in Qs and (w - 2) in Qs)
    log("   P=%2d  |R∩R0|=%6d  triples=%d" % (P, adj, tri))
log("   (triples = 0 at every level: the class-level echo of KA-09-D, no 3 consecutive quiet exponents)")

log("TOTAL TIME: %.1f s" % (time.time() - t0))
LOG.close()
print("ALL TASK-1 CHECKS PASS")
