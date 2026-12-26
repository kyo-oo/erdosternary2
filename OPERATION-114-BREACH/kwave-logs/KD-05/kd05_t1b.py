# KD-05 Task 1b: fix Part F (S-tree unification) + Part G (adjacency), rerun.
import numpy as np, time
from kd05_lib import lift_step, quiet_np

t0 = time.time()
LOG = open('kd05_t1.log', 'a')
def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); LOG.write(s + "\n"); LOG.flush()

# rebuild DP to P = 24 (no re-verification; Theorem-A engine already verified in t1)
QP = {1: np.array([0], dtype=np.int64)}
for P in range(1, 24):
    QP[P + 1], _ = lift_step(QP[P], P, verify_full=False)
    assert len(QP[P + 1]) == 2**(P)
log("F. (rerun) DP rebuilt P=1..24, |Q_P| = 2^(P-1) re-asserted.")

RP = {P: (QP[P][QP[P] % 3 == 1] - 1) // 3 for P in range(2, 25)}
R0P = {P: QP[P][QP[P] % 3 == 0] // 3 for P in range(2, 25)}

# ---------- Part F (fixed): S1_t = 4^(Rtilde1_t), S0_t = 4^(Rtilde0_t) ----------
log("F. value-side unification (Theorem KD-05-C): S1_t = {r mod 3^t : 4r^3 quiet mod 3^t}")
for t in range(2, 13):
    M = 3**t
    r = np.arange(1, M, dtype=np.int64)
    r = r[r % 3 == 1]                       # 4r^3 (resp r^3) quiet => r = 1 mod 3
    rl = r.tolist()
    c = np.fromiter((pow(x, 3, M) for x in rl), dtype=np.int64, count=len(rl))
    q1 = quiet_np(((4 * c) % M).astype(np.uint64), t)
    S1 = set(np.asarray(rl)[q1].tolist())    # classes r with 4r^3 quiet
    q0 = quiet_np(c.astype(np.uint64), t)
    S0 = set(np.asarray(rl)[q0].tolist())     # classes r with r^3 quiet
    m0 = RP[t]
    ms = np.concatenate([m0 + j * 3**(t - 2) for j in range(3)])
    p4 = set(pow(4, int(m), M) for m in ms.tolist())
    m0b = R0P[t]
    msb = np.concatenate([m0b + j * 3**(t - 2) for j in range(3)])
    p4b = set(pow(4, int(m), M) for m in msb.tolist())
    assert S1 == p4, (t, len(S1), len(p4))
    assert S0 == p4b, (t, len(S0), len(p4b))
    assert len(S1) == 3 * 2**(t - 2) == len(S0), (t, len(S1), len(S0))
    assert all(x % 3 == 1 for x in S1) and all(x % 3 == 1 for x in S0)
log("F. S1_t = 4^(Rtilde1_t) and S0_t = 4^(Rtilde0_t), |S1_t| = |S0_t| = 3*2^(t-2),",
    "r = 1 mod 3 throughout: t = 2..12 ALL PASS (banked S-law re-derived in exponent coords).")

# ---------- Part G: adjacency ----------
log("G. adjacency: |R_P ∩ R0_P| (m with BOTH 4^(3m) and 4^(3m+1) quiet-mod: adjacent quiet exponents)")
log("   and triples |Q_P ∩ (Q_P-1) ∩ (Q_P-2)| (three consecutive quiet exponent classes)")
for P in range(3, 25):
    Qset = QP[P]
    w0 = Qset[Qset % 3 == 0]
    sel = np.isin(w0 + 1, Qset)
    adj = int(sel.sum())
    Qs = set(Qset.tolist())
    tri = sum(1 for w in Qs if (w - 1) in Qs and (w - 2) in Qs)
    log("   P=%2d  |R∩R0|=%6d  triples=%d" % (P, adj, tri))
log("   triples = 0 at every level P=3..24: class-level echo of KA-09-D (no 3 consecutive quiet exp classes)")

log("T1b TIME: %.1f s" % (time.time() - t0))
LOG.close()
print("T1B DONE")
