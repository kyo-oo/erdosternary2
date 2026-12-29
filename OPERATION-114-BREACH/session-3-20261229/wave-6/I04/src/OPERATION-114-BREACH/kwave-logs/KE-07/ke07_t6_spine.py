# ke07_t6.py — TASK 6: THE NUMERIC SPINE: 4^m quiet ⟺ m in {0,1,4}.
#   Mandatory: m <= 100 (exact, two methods). Extension "where feasible":
#   m <= 100,000 by early-exit modular scan + exact escalation (extends KB-08's
#   K <= 3005 and KA-09's m <= 260 by ~33x; combined with the face wall of task 1
#   the spine then covers every exponent K <= 100,000 outright).
import sys, random
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, face_kill, digits_exact, quietA, quietB, powdig

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t6.log")

# ---- m <= 100: two independent methods ----
out("=== TASK 6: numeric spine 4^m quiet <=> m in {0,1,4} ===")
out("--- m = 0..100: method 1 (exact big-int, BOTH extractors) ---")
q_small = [m for m in range(101) if quietA(4 ** m) and quietB(4 ** m)]
out(f"  quiet exponents m<=100: {q_small}: "
    f"{'PASS (= {0,1,4})' if q_small == [0, 1, 4] else 'FAIL'}")
assert q_small == [0, 1, 4]
out("--- m = 0..100: method 2 (modular early-exit scan, pow weapon) ---")
q_small2 = [m for m in range(101) if face_kill(m, cap=64)[1] == "QUIET"]
out(f"  quiet exponents m<=100: {q_small2}: "
    f"{'PASS' if q_small2 == [0, 1, 4] else 'FAIL'}")
assert q_small2 == [0, 1, 4]

# ---- extension sweep m <= 100,000 ----
MMAX = 100000
out(f"--- extension: early-exit modular sweep m = 0..{MMAX} (cap 64, exact escalation) ---")
quiet_set = []
first2 = {}
n_esc = 0
for m in range(0, MMAX + 1):
    q, kind = face_kill(m, cap=64)
    if kind == "QUIET":
        quiet_set.append(m)
        n_esc += 1
    else:
        first2[m] = q
        if q >= 64:
            n_esc += 1
out(f"  quiet exponents m <= {MMAX}: {quiet_set}: "
    f"{'PASS (= {0,1,4} exactly)' if quiet_set == [0, 1, 4] else 'FAIL'}")
assert quiet_set == [0, 1, 4]
mx = max(first2.values())
att = [m for m in first2 if first2[m] == mx]
out(f"  deepest first2(4^m) for m <= {MMAX}: column {mx} at m = {att}; "
    f"escalations (cap survivors resolved exactly): {n_esc}")

# Theorem-1 embedded receipt: every m = 2 mod 3 dies at column exactly 1:
bad = [m for m in range(0, MMAX + 1) if m % 3 == 2 and first2.get(m) != 1]
out(f"  embedded Theorem-1 receipt: all m ≡ 2 (mod 3) die at column 1: "
    f"{'PASS' if not bad else 'FAIL ' + str(bad[:5])} "
    f"({sum(1 for m in first2 if m % 3 == 2)} checked)")
assert not bad

# ---- cross-methods on a sample ----
rng = random.Random(707114)
sample = list(range(0, 2001)) + [rng.randrange(2001, MMAX + 1) for _ in range(500)]
bad = []
for m in sample:
    ds = digits_exact(4 ** m)
    q = next((p for p, d in enumerate(ds) if d == 2), None)
    if (q is None) != (m in quiet_set) or (q is not None and q != first2[m]):
        bad.append((m, q, first2.get(m)))
out(f"  big-int full-digit cross-check (all m<=2000 + 500 random m<={MMAX}): "
    f"{'0 mismatches' if not bad else bad[:5]}")
assert not bad

# reconciliation receipts:
out(f"  reconciliation: KB-08 K<=3005 and KA-09 m<=260 are contained in this sweep "
    f"(m<={MMAX}); quiet set exactly {{0,1,4}} — consistent with all prior seats.")
out("TASK 6 VERDICT: numeric spine certified: 4^m quiet ⟺ m ∈ {0,1,4} for all "
    f"m <= {MMAX} (two methods at m<=100 + sample, single exact method to {MMAX}).")
LOGF.close()
