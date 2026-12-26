import sys; sys.path.insert(0, "/home/z/breach-reports/K-work/KD-05")
# KD-05 Task 2: the socket dictionary — Q_inf vs M_inf, Psi-identification,
# spine/chart verification (Thm I), the four cores as certified paths of I_inf,
# retreat families, integer-point ladders. Exact big-int throughout.
import numpy as np, time
from kd05_lib import (v3, quiet, first2, quiet_mod, digit, ternary_str,
                      lift_step, brute_Q, E_set, quiet_np, set_intersect,
                      ustar, psi, psi_inv, Lambda)

t0 = time.time()
LOG = open('kd05_t2.log', 'w')
def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); LOG.write(s + "\n"); LOG.flush()

log("# KD-05 Task 2 — the socket dictionary (u*, Psi, M_inf) and certified paths")

# ---------------- u* and the socket M_inf ----------------
u = ustar(46)
log("2.1 u* computed mod 3^45 by log series; exp_3(3u*)==4 asserted inside;")
log("    u* mod 3^20 == 235352482 (banked):", u % 3**20 == 235352482)
log("    u* low digits (d0 first):", [digit(u, i) for i in range(12)])

# M_inf mod 3^(P-1) = u*^{-1} E_{P-1};  E_t = {0,1}-digit 3-adics mod 3^t
log("2.2 M_inf-level sets: M_P := u*^{-1} E_{P-1} mod 3^(P-1), |M_P| = 2^(P-1) expected")
# rebuild Q DP to P = 21 (socket comparisons capped at P=20 by uint64 products)
QP = {1: np.array([0], dtype=np.int64)}
for P in range(1, 21):
    QP[P + 1], _ = lift_step(QP[P], P, verify_full=False)
    assert len(QP[P + 1]) == 2**P
log("    Q_P DP rebuilt P=1..21 (|Q_P| = 2^(P-1) re-asserted).")

log("2.3 Q_P vs M_P overlap  (both are 2^(P-1)-subsets of Z/3^(P-1);")
log("    random-model expectation |A||B|/3^(P-1) = (4/3)^(P-1)):")
log("    P |  |Q_P| |  |M_P| |  |Q∩M| | (4/3)^(P-1) | ratio")
for P in range(2, 21):
    m = 3**(P - 1)
    uinv = pow(u, -1, m)
    E = E_set(P - 1)                      # int64 < 3^(P-1)
    M = (E.astype(np.uint64) * np.uint64(uinv)) % np.uint64(m)
    M = np.sort(M.astype(np.int64))
    assert len(np.unique(M)) == 2**(P - 1)
    ov = len(set_intersect(QP[P], M))
    exp = (4/3)**(P - 1)
    log("    %2d | %7d | %7d | %7d | %10.3f | %8.4f" % (P, len(QP[P]), len(M), ov, exp, ov / exp))

# certificates of non-identification
log("2.4 CERTIFICATES  Q_inf != M_inf  and  R_inf != M_inf (as subsets of Z_3):")
log("    (i) v = 1 in Q_inf: 4^1 = 4 = 11_3 quiet  ->", quiet(4))
log("        v = 1 NOT in M_inf: u* has d_1 = %d -> 1*u* not quiet" % digit(u, 1),
    "  (u* mod 9 = %d = %s_3)" % (u % 9, ternary_str(u % 9)))
# u*^{-1} in M_inf (since u* u*^{-1} = 1 in E); check whether in Q_inf: compute 4^(u*^{-1}) digits
uinv = pow(u, -1, 3**30)
died = None
for P in range(2, 30):
    if not quiet_mod(pow(4, uinv % 3**(P - 1), 3**P), P):
        died = P
        break
log("    (ii) u*^{-1} in M_inf (u*^{-1}*u* = 1 quiet).  4^(u*^{-1}) 3-adic: first 2 at digit",
    died, "->", ("u*^{-1} NOT in Q_inf (certificates both directions)" if died else "STILL QUIET to P=29"))

# ---------------- the Psi dictionary: Q_P = u*^{-1} Psi(E_{P-1}) ----------------
log("2.5 THE DICTIONARY (Theorem KD-05-D): Q_P = u*^{-1} Psi(E_{P-1}) mod 3^(P-1),")
log("    Psi(x) = log_3(1+3x)/3, Psi^{-1}(y) = (exp_3(3y)-1)/3, Psi^{-1}(u* v) = (4^v-1)/3.")
for P in range(2, 14):
    m = 3**(P - 1)
    uinv = pow(u, -1, m)
    E = E_set(P - 1)
    S = sorted((uinv * psi(int(e), P - 1)) % m for e in E.tolist())
    assert S == sorted(QP[P].tolist()), P
log("    set equality Q_P == u*^{-1} Psi(E_{P-1}) (mod 3^(P-1)): P = 2..13 ALL PASS.")
# M_inf is the SAME formula with Psi -> identity:
log("    M_inf = u*^{-1} E (same formula with Psi -> id). The two sockets differ by the")
log("    analytic twist Psi (Psi = id mod 3, Psi != id).")
# sanity of dictionary on integer points:
for v in [0, 1, 4]:
    eps = Lambda(v, 20)
    assert quiet(eps) if v else True
    log("    dictionary integer points: v=%d -> eps=(4^v-1)/3=%d quiet=%s (%s_3)"
        % (v, eps, quiet(eps), ternary_str(eps)))

# ---------------- spine/chart verification (Thm I) ----------------
log("2.6 Spine theorem (Thm I) verification in the Q-tree context:")
log("    chart of K: (s,a,j), a = K mod 3^s, j = floor(K/3^s), 3∤j, 4^a < 3^(s+1), s>=1;")
log("    claim: d_{s+1+i}(4^K) = L_i(j*4^a) = digit i of (j*4^a)*u*, for 0<=i<=s.")
rng = np.random.default_rng(114)
checks = 0
mism = 0
quiet_win = 0
for P in [8, 10, 12]:
    nodes = QP[P]
    idx = rng.choice(len(nodes), size=min(300, len(nodes)), replace=False)
    for K in nodes[idx].tolist():
        for s in range(1, (P - 2) // 2 + 1):
            j = K // 3**s
            if j == 0 or j % 3 == 0:
                continue
            a = K % 3**s
            if 4**a >= 3**(s + 1):
                continue
            x = (j * pow(4, a, 3**(s + 2))) % 3**(s + 2)
            y = (x * u) % 3**(s + 1)
            M4 = pow(4, K, 3**(2 * s + 2))
            for i in range(s + 1):
                lhs = (M4 // 3**(s + 1 + i)) % 3
                rhs = (y // 3**i) % 3
                checks += 1
                if lhs != rhs:
                    mism += 1
                    log("      MISMATCH", K, s, i, lhs, rhs)
            # socket corollary: quiet K at level P with 2s+1 <= P-1 => j*4^a in M_inf mod 3^(s+1)
            if 2 * s + 1 <= P - 1:
                assert quiet_mod(y, s + 1)
                quiet_win += 1
    # also the low part: digits 0..s of 4^K equal digits of 4^a
    for K in nodes[idx][:100].tolist():
        for s in range(1, (P - 2) // 2 + 1):
            j = K // 3**s
            if j == 0 or j % 3 == 0:
                continue
            a = K % 3**s
            if 4**a >= 3**(s + 1):
                continue
            assert pow(4, K, 3**(s + 1)) == pow(4, a, 3**(s + 1))
            checks += 1
log("    digit checks: %d (Thm I spine + low-part identity), mismatches: %d" % (checks, mism))
log("    socket corollary verified on %d (chart, K) pairs: j*4^a * u* quiet mod 3^(s+1)." % quiet_win)

# ---------------- the four cores as certified paths of the intersection tree ----------------
log("2.7 THE FOUR CORES = CERTIFIED NON-INTEGRAL PATHS OF I_inf:")
log("    for a core c (F0: c^3 quiet; F1: 4c^3 quiet, c not quiet): c = 1 mod 3, so")
log("    c = 4^(m_c) for a unique 3-adic m_c = log_4(c); then 4^(3m_c+eps) = c^3 or 4c^3")
log("    is quiet, i.e. m_c is an infinite path of R0_inf / Rtilde1_inf, and m_c NOT in")
log("    Q_inf beyond level first2(c)+1 (c itself non-quiet). Hensel lift:")
CORES = [("F0", 562), ("F0", 7489), ("F0", 61933), ("F1", 871070230939)]
for face, c in CORES:
    assert c % 3 == 1, c
    assert not quiet(c)
    cub = c**3 if face == "F0" else 4 * c**3
    assert quiet(cub)
    f2 = first2(c)
    # Hensel: find m mod 3^(P-1) with 4^m = c mod 3^P, P up to 21
    m_c = 0
    for P in range(1, 22):
        for t in range(3):
            cand = m_c + t * 3**(P - 1)
            if pow(4, cand, 3**(P + 1)) == c % 3**(P + 1):
                m_c = cand
                break
        else:
            raise AssertionError("hensel fail")
    assert pow(4, m_c, 3**22) == c % 3**22
    # m_c is a path of the cube tree: 4^(3m_c+1) or 4^(3m_c) quiet to depth 21
    w = 3 * m_c + (1 if face == "F1" else 0)
    for P in range(2, 22):
        assert quiet_mod(pow(4, w % 3**(P - 1), 3**P), P), (c, P)
    # and dies in Q-tree at level first2(c)+1
    # KH-06 fix (off-by-one): c's digits 0..f2-1 are quiet, d_{f2}(c)=2 by defn.
    assert quiet_mod(pow(4, m_c, 3**f2), f2), (c, "prefix")
    assert not quiet_mod(pow(4, m_c, 3**(f2 + 1)), f2 + 1), (c, "death at f2")
    # not an integer power path: c has an odd prime factor
    from sympy import factorint
    fac = factorint(c)
    assert any(p != 2 for p in fac)
    log("    core %-3s c=%d = %s_3: first2=%d, factors %s" % (face, c, ternary_str(c), f2, dict(fac)))
    log("      m_c = log_4(c) mod 3^21 = %d ; digits (d0..d11) = %s"
        % (m_c, [digit(m_c, i) for i in range(12)]))
    log("      m_c-path: quiet-cube through P=21 (verified), Q-death at P=%d, non-integral (odd prime)" % (f2 + 1))

# ---------------- retreat family on the m-side (Theorem KD-05-E) ----------------
log("2.8 m-side retreat family (Theorem KD-05-E): m = 3^(t-1) k, k not= 2 mod 3 =>")
log("    4^(3m+1) = 4*(4^(3^t))^k = 4 + k*3^(t+1)*4*(...) => quiet mod 3^(t+2);")
log("    k = 2 mod 3 => digit t+1 = 2 exactly (death at t+1).")
for t in range(1, 11):
    for k in [1, 3, 4, 7, 10, 2, 5]:
        m = 3**(t - 1) * k
        f2 = first2(4**(3 * m + 1))
        if f2 is None:
            continue  # KH-06 fix: quiet cube (e.g. m=1 -> K=4=256 quiet): deeper than any bound
        if k % 3 != 2:
            assert f2 >= t + 2, (t, k, f2)
        else:
            assert f2 == t + 1, (t, k, f2)
log("    verified t=1..10, k in {1,3,4,7,10} (bound) and k in {2,5} (exact death at t+1): PASS")
log("    => integer paths of the cube tree retreat: no finite window kills all m.")

# ---------------- integer-point ladders (EVIDENCE) ----------------
log("2.9 integer paths (EVIDENCE): depth of integer m in the cube tree = first2(4^(3m+1)).")
best = (0, 0)
for m in range(0, 2001):
    f2 = first2(4**(3 * m + 1))
    if f2 is None:
        continue  # KH-06 fix: quiet cube (m=0 -> K=1; m=1 -> K=4)
    if f2 > best[1]:
        best = (m, f2)
log("    m=0..2000: max depth %d at m=%d" % (best[1], best[0]))
qs = [v for v in range(0, 2001) if quiet(4**v)]
log("    quiet 4^v for v<=2000:", qs, "(banked: {0,1,4} to 260/1000)")
bq = (0, 0)
for v in range(0, 2001):
    f2 = first2(4**v)
    if f2 is None:
        continue  # KH-06 fix: v in {0,1,4} quiet
    if f2 > bq[1]:
        bq = (v, f2)
log("    Q-side: v=0..2000 max first2(4^v) = %d at v=%d (KA-09: 15 at 166)" % (bq[1], bq[0]))

# W_P modulus note: classes mod 2*3^(P-1) with 4^w quiet = 2 copies of Q_P
log("2.10 modulus note: W_P (charter's mod 2*3^(P-1)) = each Q_P class splits in 2 (ord(2)=2*3^(P-1)):")
for P in range(2, 9):
    M = 2 * 3**(P - 1)
    cnt = 0
    for w in range(M):
        if quiet_mod(pow(4, w, 3**P), P):
            cnt += 1
    assert cnt == 2 * 2**(P - 1), (P, cnt)
log("    |W_P| = 2*2^(P-1) = 2^P for P = 2..8 verified; R_P = (W_P - 1)/3 unchanged.")

log("TOTAL TIME %.1f s" % (time.time() - t0))
LOG.close()
print("T2 DONE")
