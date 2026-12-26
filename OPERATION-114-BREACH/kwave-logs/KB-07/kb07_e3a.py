#!/usr/bin/env python3
# kb07_e3a.py — E3a: FULL-TREE TABLE. Enumerate S_sigma_t from the root for sigma in {1 (F0), 4 (F1)},
# classify every node by first2(C) (or quiet), verify |S_sigma_t| = 3*2^(t-2) (banked LAW),
# and produce the slice table N_sigma(t,p) = #{C in S_sigma_t : first2(C) = p} for all p < t.
# SECOND METHOD for the slice counts (independent of the per-p seed trees of kb07_e3b.py).
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-07")
from kb07_lib import P3, quiet_mod, first2

log = print
t0 = time.time()
TMAX = 21

for sigma, name in ((1, "F0 (C^3)"), (4, "F1 (4C^3)")):
    # level 1: C = 1 (root; sigma*1 = sigma quiet)
    assert sigma == 1 or sigma == 4
    level = [1]                      # canonical residues mod 3^1
    # first2 status per node: None = quiet so far, else first 2-position
    stat = [None]
    table = {}                       # (t, p_or_None) -> count  (fill for t = 1..TMAX)
    table[(1, None)] = 1
    for t in range(1, TMAX):
        m1 = P3[t + 1]               # need sigma*C^3 mod 3^(t+1) for the shared digit
        nxt = []
        nst = []
        cnt = {}
        for C, s in zip(level, stat):
            Y = (sigma * C * C * C) % m1
            D = (Y // P3[t]) % 3     # shared digit t (all-or-nothing, Theorem A (A1))
            if D == 2:
                continue
            base = s  # children inherit first2 status (digits <= t-1 unchanged)
            for j in (0, 1, 2):
                c = C + j * P3[t]
                ns = s
                if s is None:
                    ns = t if j == 2 else None   # digit t of the child
                nxt.append(c)
                nst.append(ns)
                cnt[ns] = cnt.get(ns, 0) + 1
        level, stat = nxt, nst
        t += 1
        assert len(level) == 3 * 2**(t - 2), (sigma, t, len(level))
        for k, v in cnt.items():
            table[(t, k)] = v
        # quiet slice count:
        # table[(t,None)]
    log(f"[E3a] sigma={sigma} ({name}): full tree to t={TMAX}: |S_t| = 3*2^(t-2) law OK at every t<=21")
    log(f"      total nodes traversed: {sum(1 for _ in range(0))+len(level)} at final level = {len(level)}; "
        f"quiet-slice at t=21: {table.get((21, None), 0)}")
    # slice table print
    log(f"      N_{sigma}(t,p) table (rows t=2..21, cols p=1..t-1, Q=quiet slice):")
    hdr = "t\\p " + "".join(f"{p:>8}" for p in range(1, 21)) + "     Q"
    log("      " + hdr)
    for t in range(2, TMAX + 1):
        row = f"{t:>4} " + "".join(f"{table.get((t,p),0):>8}" for p in range(1, 21)) + \
              f"{table.get((t,None),0):>6}"
        log("      " + row)
    # check the empty slices at the window scale 3p+3 (for p <= 6, 3p+3 <= 21):
    empt, alive = [], []
    for p in range(1, 7):
        T = 3 * p + 3
        n = table.get((T, p), 0)
        (empt if n == 0 else alive).append((p, n))
    log(f"      AT WINDOW SCALE T=3p+3 (p<=6): EMPTY slices: {empt}")
    log(f"                                NON-EMPTY slices: {alive}")
    # per-level total cross-check (sum of slices = |S_t|)
    for t in range(2, TMAX + 1):
        tot = sum(v for (tt, pp), v in table.items() if tt == t)
        assert tot == 3 * 2**(t - 2), (sigma, t, tot)
    log(f"      per-level slice sums == 3*2^(t-2) for all t<=21: OK")
    globals().setdefault("TABLES", {})[sigma] = table

# persist for cross-check with e3b
import json
out = {str(k): v for k, v in TABLES[1].items()}
json.dump({"F0": {f"{t}|{p}": v for (t, p), v in TABLES[1].items()},
           "F1": {f"{t}|{p}": v for (t, p), v in TABLES[4].items()}},
          open("/home/z/breach-reports/K-work/KB-07/kb07_e3a_table.json", "w"))
log(f"### E3a done in {time.time()-t0:.1f}s ###")
