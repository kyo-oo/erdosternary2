# ke07_t1a.py — TASK 1(a): the perfect-binary law N_t^sigma = 2^t for the exponent
# trees T_sigma (both faces), certified to t <= 15 by THREE mutually independent
# methods (KE-07 charter extends KD-01's t <= 9 receipt to t = 15):
#   M1: per-t FULL enumeration of all classes m mod 3^t (assumption-free; no period
#       law used anywhere): N_t = #{m in [0,3^t): 4^(3m+sigma) quiet mod 3^(t+2)}.
#   M2: single pass over m in [0,3^15) with quiet-depth histogram + division by
#       3^(15-t) (uses the period law implicitly; exact divisibility asserted).
#   M3: tree-incremental descent, children-digit-share law verified NUMERICALLY at
#       every generated child (and for ALL classes at t <= 8), asserting
#       "exactly 2 of 3 children survive" per node (perfect binary structure).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, powdig

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t1a.log")

TMAX = 15  # charter: t <= 15


def f2d(x, D):
    """first 2 column among the low D trits of x; D if none (x need not fill D)."""
    k = 0
    y = x
    while k < D:
        if y % 3 == 2:
            return k
        y //= 3
        k += 1
    return D


# ---------- M1: per-t full enumeration (assumption-free) ----------
out("=== TASK 1(a): N_t^sigma = #{m mod 3^t : 4^(3m+sigma) quiet mod 3^(t+2)} ===")
out("--- M1: per-t FULL enumeration over all m in [0,3^t) (no period law used) ---")
m1_counts = {0: {}, 1: {}}
for sigma in (0, 1):
    for t in range(0, TMAX + 1):
        M = 3 ** (t + 2)
        lim = 3 ** t
        x = pow(4, sigma, M)
        c = 0
        for m in range(lim):
            if f2d(x, t + 2) >= t + 2:
                c += 1
            x = x * 64 % M
        m1_counts[sigma][t] = c
    ok = all(m1_counts[sigma][t] == 2 ** t for t in range(TMAX + 1))
    out(f"M1 sigma={sigma}: N_t = " +
        " ".join(str(m1_counts[sigma][t]) for t in range(TMAX + 1)) +
        f"  -> all == 2^t (t<=15): {'PASS' if ok else 'FAIL'}")
assert all(m1_counts[s][t] == 2 ** t for s in (0, 1) for t in range(TMAX + 1))

# ---------- M2: single pass, quiet-depth histogram, division ----------
out("--- M2: single pass m in [0,3^15), quiet-depth histogram (period-based division) ---")
T6 = [0] * 729
for v in range(729):
    w, k = v, 0
    while k < 6:
        if w % 3 == 2:
            break
        w //= 3
        k += 1
    T6[v] = k


def qd17(x):
    t1 = T6[x % 729]
    if t1 < 6:
        return t1
    h = x // 729
    t2 = T6[h % 729]
    if t2 < 6:
        return 6 + t2
    t3 = T6[h // 729]
    return 12 + t3 if t3 < 6 else 17


m2_counts = {0: {}, 1: {}}
for sigma in (0, 1):
    M = 3 ** 17
    x = pow(4, sigma, M)
    hist = [0] * 18
    d0_bad = d1_bad = 0
    for m in range(3 ** TMAX):
        # columns 0,1 constants: d0=1 always, d1 = sigma (never 2)
        if x % 9 != (4 ** sigma) % 9:
            d0_bad += 1
        hist[qd17(x)] += 1
        x = x * 64 % M
    assert d0_bad == 0
    # N_t = #{m: qd >= t+2} / 3^(15-t)
    for t in range(0, TMAX + 1):
        cnt_ge = sum(hist[k] for k in range(t + 2, 18))
        rep = 3 ** (TMAX - t)
        assert cnt_ge % rep == 0, (sigma, t, cnt_ge, rep)
        m2_counts[sigma][t] = cnt_ge // rep
    ok = all(m2_counts[sigma][t] == 2 ** t for t in range(TMAX + 1))
    out(f"M2 sigma={sigma}: N_t = " +
        " ".join(str(m2_counts[sigma][t]) for t in range(TMAX + 1)) +
        f"  -> all == 2^t: {'PASS' if ok else 'FAIL'}")
assert all(m2_counts[s][t] == 2 ** t for s in (0, 1) for t in range(TMAX + 1))
assert m1_counts == m2_counts, "M1/M2 disagreement"

# ---------- M3: tree-incremental with per-node numeric digit-share asserts ----------
out("--- M3: tree descent; digit-share law asserted per child; exactly-2-of-3 asserted per node ---")
for sigma in (0, 1):
    S = [0]  # level 0: class 0 mod 1, quiet mod 9
    assert pow(4, sigma, 9) % 9 in (1, 4)
    Ns = [1]
    t = 0
    while t < TMAX:
        newS = []
        for mu in S:
            parent_val = pow(4, 3 * mu + sigma, 3 ** (t + 2))
            surv = 0
            for j in (0, 1, 2):
                mu2 = mu + j * 3 ** t
                child_val = pow(4, 3 * mu2 + sigma, 3 ** (t + 3))
                # digit-share (verified, not assumed):
                assert child_val % 3 ** (t + 2) == parent_val % 3 ** (t + 2), (sigma, t, mu, j)
                if f2d(child_val, t + 3) >= t + 3:
                    surv += 1
                    newS.append(mu2)
            assert surv == 2, (sigma, t, mu, surv)  # PERFECT BINARY: exactly 2 of 3
        S = newS
        Ns.append(len(S))
        t += 1
    ok = all(Ns[t] == 2 ** t for t in range(TMAX + 1))
    out(f"M3 sigma={sigma}: N_t = " + " ".join(str(v) for v in Ns) +
        f"  -> all == 2^t: {'PASS' if ok else 'FAIL'}"
        f" (per-node exactly-2-of-3 asserted at every level)")
    assert all(Ns[t] == 2 ** t for t in range(TMAX + 1))

# digit-share for ALL classes (incl. non-survivors' children) at t <= 8:
for sigma in (0, 1):
    tot = 0
    for t in range(0, 9):
        for mu in range(3 ** t):
            pv = pow(4, 3 * mu + sigma, 3 ** (t + 2))
            for j in (0, 1, 2):
                cv = pow(4, 3 * (mu + j * 3 ** t) + sigma, 3 ** (t + 2))
                assert cv == pv, (sigma, t, mu, j)
                tot += 1
    out(f"digit-share law over ALL classes, t<=8, sigma={sigma}: {tot} checks PASS")

out("TASK 1(a) VERDICT: N_t = 2^t exactly for t = 0..15, BOTH faces, three methods agree.")
LOGF.close()
