# KD-05 Task 3: socket ladder D(n), cube-pullback overlaps, integer-point trivia.
import numpy as np, time
from kd05_lib import (quiet, first2, quiet_mod, digit, ternary_str, lift_step,
                      E_set, set_intersect, ustar)

t0 = time.time()
LOG = open('kd05_t3.log', 'w')
def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); LOG.write(s + "\n"); LOG.flush()

u = ustar(46)

# ---------------- socket ladder: D(n) = first2(n * u*) ----------------
log("# KD-05 Task 3")
log("3.1 socket ladder (C11b evidence): D(n) = first 2-digit position of n*u*, n = 1..100000")
MOD = 3**26
maxD = (0, -1)
cnt2 = 0
for n in range(1, 100001):
    x = (n * u) % MOD
    d = first2(x)
    if d is None:
        cnt2 += 1
        log("    !!! n = %d has n*u* quiet mod 3^26 (M_inf integer point candidate!)" % n)
        break
    if d > maxD[1]:
        maxD = (n, d)
log("    max D(n) for n<=100000: %d at n=%d ; integer points with n*u* quiet mod 3^26: %d"
    % (maxD[1], maxD[0], cnt2))
hist = {}
for n in range(1, 20001):
    d = first2((n * u) % MOD)
    hist[d if d is not None else 99] = hist.get(d if d is not None else 99, 0) + 1
log("    D(n) histogram n<=20000:", dict(sorted(hist.items())))

# ---------------- cube-pullback overlap: R vs pullback of M ----------------
log("3.2 cube-pullback overlaps: P_M := {m : 3m+1 in M_(P)} = ((M ∩ (1 mod 3)) - 1)/3,")
log("    |R_P ∩ P_M| vs random-model 2^(P-2)*|M|/3^(P-1)... both sets have 2^(P-2) in Z/3^(P-2):")
QP = {1: np.array([0], dtype=np.int64)}
for P in range(1, 21):
    QP[P + 1], _ = lift_step(QP[P], P, verify_full=False)
    assert len(QP[P + 1]) == 2**P
log("    P |  |R_P| | |P_M| | |R∩P_M| | (4/9)^(P-2)*3^(P-2)/... ratio  |R∩P_M|/|R_P|")
for P in range(3, 21):
    m = 3**(P - 1)
    uinv = pow(u, -1, m)
    E = E_set(P - 1)
    M = np.sort(((E.astype(np.uint64) * np.uint64(uinv)) % np.uint64(m)).astype(np.int64))
    M1 = M[M % 3 == 1]
    PM = (M1 - 1) // 3
    R = (QP[P][QP[P] % 3 == 1] - 1) // 3
    ov = len(set_intersect(R, PM))
    log("    %2d | %7d | %7d | %8d |  %.5f" % (P, len(R), len(PM), ov, ov / len(R)))

# ---------------- integer points 0,1,4 in R; m=4 death level ----------------
log("3.3 integer paths in the cube tree:")
log("    m=0: 4^(1) = 4 quiet:", quiet(4), "  m=1: 4^4 = 256 quiet:", quiet(256))
f213 = first2(4**13)
assert f213 == 10
assert quiet_mod(4**13, 10) and not quiet_mod(4**13, 11)
log("    m=4: 4^13 first2 = %d -> m=4 in R_P iff P<=10, dies at P=11 (ladder kill 4^13)" % f213)
# verify m=0,1 are infinite paths: 4^(3m+1) quiet as integers
assert quiet(4**(3*0+1)) and quiet(4**(3*1+1))
log("    m in {0,1} are the banked trivial infinite paths (K = 1, 4).")

log("T3 TIME %.1f s" % (time.time() - t0))
LOG.close()
print("T3 DONE")
