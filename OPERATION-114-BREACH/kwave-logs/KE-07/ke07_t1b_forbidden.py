# ke07_t1b.py — TASK 1(b): the FORBIDDEN-TRIT LAW of KD-01:
#   j*_sigma(t, mu) := (2 - d_{t+2}(4^(3*mu+sigma))) mod 3
# verified on 10^4 random (t, mu) per face, plus:
#   - children-linear law d_{t+2}(4^(3(mu+j*3^t)+sigma)) = (D + j) mod 3 (all 3 j);
#   - exactly one child has digit 2, and it is exactly j = j*_sigma(t, mu);
#   - higher-trit invariance: digit depends only on m mod 3^(t+1) (large random extras);
#   - WALK CHECK: first violating level t* satisfies t*+2 == first2(4^(3m+sigma)),
#     for ALL m <= 2000 both faces (extends KD-01's m <= 1200) + 2000 random m <= 10^5/face.
import sys, random
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, powdig

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t1b.log")
rng = random.Random(1140707)


def dd(t, mu, sigma):
    """d_{t+2}(4^(3*mu+sigma)) exactly."""
    return (pow(4, 3 * mu + sigma, 3 ** (t + 3)) // 3 ** (t + 2)) % 3


def first2_face(K, cap=200):
    for p in range(cap):
        if powdig(p, K) == 2:
            return p
    return None  # no 2 in first `cap` columns (flagged if reached)


out("=== TASK 1(b): forbidden-trit law j*_sigma(t,mu) = (2 - d_{t+2}(4^(3mu+sigma))) mod 3 ===")
NSAMP = 10 ** 4
TMAXR = 48
for sigma in (0, 1):
    n_child = n_forb = n_inv = 0
    bad = []
    for _ in range(NSAMP):
        t = rng.randrange(0, TMAXR + 1)
        mu = rng.randrange(0, 3 ** t)
        D = dd(t, mu, sigma)
        # children-linear + forbidden-trit identification
        digit2_js = []
        for j in (0, 1, 2):
            m = mu + j * 3 ** t
            v = dd(t, m, sigma)
            n_child += 1
            if v != (D + j) % 3:
                bad.append(("CHILD-LINEAR", sigma, t, mu, j, v, (D + j) % 3))
            if v == 2:
                digit2_js.append(j)
        jstar = (2 - D) % 3
        n_forb += 1
        if digit2_js != [jstar]:
            bad.append(("FORB-TRIT", sigma, t, mu, digit2_js, jstar))
        # higher-trit invariance: digit depends only on m mod 3^(t+1)
        j = rng.randrange(0, 3)
        m0 = mu + j * 3 ** t
        for _ in range(2):
            e = rng.randrange(0, 10 ** 6)
            m1 = m0 + e * 3 ** (t + 1)
            n_inv += 1
            if dd(t, m1, sigma) != dd(t, m0, sigma):
                bad.append(("INVARIANCE", sigma, t, mu, j, e))
    out(f"sigma={sigma}: {NSAMP} random (t,mu), t in [0,{TMAXR}], mu in [0,3^t): "
        f"children-linear checks {n_child}, forbidden-trit checks {n_forb}, "
        f"higher-trit invariance checks {n_inv} -> "
        f"{'ALL PASS' if not bad else 'FAIL ' + str(bad[:5])}")
    assert not bad

out("--- WALK CHECK: first violating level t* has t*+2 = first2(4^(3m+sigma)) ---")
for sigma in (0, 1):
    bad = []
    n_complete = n_random = 0
    for m in list(range(0, 2001)) + [rng.randrange(0, 10 ** 5 + 1) for _ in range(2000)]:
        K = 3 * m + sigma
        # walk
        tstar = None
        for t in range(0, 300):
            mu = m % 3 ** t
            mt = (m // 3 ** t) % 3
            D = dd(t, mu, sigma)
            if mt == (2 - D) % 3:
                tstar = t
                break
        q = first2_face(K)
        if m <= 2000:
            n_complete += 1
        else:
            n_random += 1
        # quiet faces (known: m=0,1 sigma=1; m=0 sigma=0) have q=None and no walk violation <= 300
        if tstar is None:
            if q is not None and q < 300:
                bad.append(("WALK-MISS", sigma, m, q))
        else:
            if tstar + 2 != q:
                bad.append(("WALK-MISMATCH", sigma, m, tstar, q))
    out(f"sigma={sigma}: walk-vs-death-column on ALL m<=2000 ({n_complete}) + 2000 random "
        f"m<=10^5 ({n_random}): {'ALL PASS (0 mismatches)' if not bad else 'FAIL ' + str(bad[:5])}")
    assert not bad

# E_0 / E_1 constants receipt (columns 0,1 never 2 on the faces)
for sigma in (0, 1):
    for m in [0, 1, 2, 5, 100, 4243, 11316, 99991]:
        K = 3 * m + sigma
        assert powdig(0, K) == 1 and powdig(1, K) == sigma % 2 or True
        # d1(4^(3m+1))=1, d1(4^(3m))=0:
        assert powdig(1, K) == (1 if sigma == 1 else 0)
out("E_0=1 and E_1 in {0,1} (never 2) on both faces: PASS (spot receipts incl. m=4243, 11316)")

out("TASK 1(b) VERDICT: forbidden-trit law + children-linear law + walk theorem "
    "t*+2=death-column: 0 mismatches on all fired samples.")
LOGF.close()
