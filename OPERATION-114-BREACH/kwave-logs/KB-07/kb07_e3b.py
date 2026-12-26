#!/usr/bin/env python3
# kb07_e3b.py — KB-07 E3b (the missing piece; written by KH-05 harvest): per-p SEED TREES.
# Second method for the E3a slice table N_sigma(t,p) — seeded directly at the first-2 classes
# (C = q + 2*3^p, q quiet principal prefix) instead of the single full-tree traversal.
# ALSO: the SLICE-LINK LAW  N_sigma(p+2, p) = 3 * K_p^sigma  connecting the C-side slices
# (KB-07) to the v-side coupled-window census K_p (KB-08/KB-10/KB-04), proved + verified.
import sys, time, json
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-07")
from kb07_lib import P3, quiet_mod, first2

t0 = time.time()
log = print
TMAX = 21   # slice table rows t = 2..21 (same depth as E3a)
PMAX = 14   # full per-p trees for p <= 14; beyond that only the p+2 link law

def quiet_units(p):
    """all q < 3^p, q = 1 mod 3, digits 1..p-1 in {0,1} (2^(p-1) values)"""
    qs = [1]
    for i in range(1, p):
        qs = qs + [q + P3[i] for q in qs]
    return qs

def Kp_vside(p, sigma_e):
    """v-side coupled-window census via the A-tree (2^(p-1) leaves; NOT a 3^p sweep):
    A-classes = v mod 3^p with first2(4^v) = p; keep those with 4^(3v+e) quiet mod 3^(p+2)."""
    lev = [0]  # level-t v-classes with 4^v quiet mod 3^(t+1), t = 0
    for t in range(0, p):
        nxt = []
        M = P3[t + 2]
        for c in lev:
            D = (pow(4, c, M) // P3[t + 1]) % 3
            for j in (0, 1, 2):
                if t + 1 < p:
                    if (D + j) % 3 <= 1:
                        nxt.append(c + j * P3[t])
                else:
                    if (D + j) % 3 == 2:
                        nxt.append(c + j * P3[t])
        lev = nxt
    assert len(lev) == 2 ** (p - 1), (p, len(lev))
    return [v for v in lev if quiet_mod(pow(4, 3 * v + sigma_e, P3[p + 2]), p + 2)]

fails = []
def check(name, ok):
    print(("[PASS] " if ok else "[FAIL] ") + name)
    if not ok:
        fails.append(name)

tab = json.load(open("/home/z/breach-reports/K-work/KB-07/kb07_e3a_table.json"))
TABS = {1: tab["F0"], 4: tab["F1"]}

for sigma, name in ((1, "F0 (C^3)"), (4, "F1 (4C^3)")):
    T = TABS[sigma]
    log(f"\n=== E3b sigma={sigma} ({name}): per-p seed trees, p=1..{PMAX}, levels to t={TMAX} ===")
    link_ok = True
    for p in range(1, PMAX + 1):
        # seeds at level p+1: C = q + 2*3^p with sigma*q^3 quiet mod 3^(p+1)
        seeds = [q + 2 * P3[p] for q in quiet_units(p)
                 if quiet_mod(sigma * pow(q, 3, P3[p + 1]), p + 1)]
        lev = seeds
        ok = True
        rows = {}
        rows[p + 1] = len(lev)
        for t in range(p + 1, TMAX):
            nxt = []
            for C in lev:
                Y = sigma * pow(C, 3, P3[t + 1])
                if (Y // P3[t]) % 3 != 2:          # parent's digit t: all 3 children live
                    nxt.extend(C + j * P3[t] for j in (0, 1, 2))
            lev = nxt
            rows[t + 1] = len(lev)
            if t + 1 <= TMAX:
                ok = ok and (rows[t + 1] == T.get(f"{t+1}|{p}", 0))
        # compare all available table entries (t = p+1 .. 21)
        ok = all(rows.get(t, 0) == T.get(f"{t}|{p}", 0) for t in range(p + 1, TMAX + 1))
        check(f"sigma={sigma} p={p:2d}: seed-tree slice counts == E3a table "
              f"(t={p+1}..{TMAX}; seed={rows[p+1]}, N(21,p)={rows.get(21)})", ok)
        # the SLICE-LINK LAW at t = p+2 (needs p+2 <= 21)
        if p + 2 <= TMAX:
            kp = len(Kp_vside(p, 1 if sigma == 4 else 0))
            link = (rows.get(p + 2, 0) == 3 * kp)
            link_ok = link_ok and link
            if not link or p <= 6 or p >= 12:
                log(f"    p={p:2d}: N(p+2,p) = {rows.get(p+2,0)}, 3*K_p = {3*kp} "
                    f"(K_p = {kp}) {'OK' if link else 'MISMATCH'}")
    # link law for p = 15..20 (only the p+2 row; cheap)
    for p in range(PMAX + 1, 20):
        seeds = [q + 2 * P3[p] for q in quiet_units(p)
                 if quiet_mod(sigma * pow(q, 3, P3[p + 1]), p + 1)]
        lev = seeds
        for t in range(p + 1, p + 2):
            nxt = []
            for C in lev:
                Y = sigma * pow(C, 3, P3[t + 1])
                if (Y // P3[t]) % 3 != 2:
                    nxt.extend(C + j * P3[t] for j in (0, 1, 2))
            lev = nxt
        kp = len(Kp_vside(p, 1 if sigma == 4 else 0))
        m = (len(lev) == 3 * kp) and (len(lev) == T.get(f"{p+2}|{p}", 0))
        link_ok = link_ok and m
        log(f"    p={p:2d}: N(p+2,p) = {len(lev)} == 3*K_p = {3*kp} and == E3a table: {'OK' if m else 'MISMATCH'}")
    check(f"sigma={sigma}: SLICE-LINK LAW N_sigma(p+2,p) = 3*K_p^sigma for all p <= 19", link_ok)

log(f"\n### E3b done in {time.time()-t0:.1f}s ###")
print("\nRESULT:", "ALL CHECKS PASS" if not fails else "FAILURES: " + str(fails))
sys.exit(0 if not fails else 1)
