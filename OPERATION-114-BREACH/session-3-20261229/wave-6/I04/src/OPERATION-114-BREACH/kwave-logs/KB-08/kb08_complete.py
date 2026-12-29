#!/usr/bin/env python3
# kb08_complete.py — KB-08 completion (KH-05 harvest): the two sections of t4b that
# the ghost's crash (TypeError at v=4, fixed in t4c) left unwritten:
#   (8) the survivor subtree for p=3 (class 3 mod 27) at levels 3..10;
#   (9) the K_p class lists written to kb08_Kp_classes.txt (p = 1..16).
# K_p := #{A-classes v mod 3^p : first2(4^v) = p, 4^(3v+1) quiet mod 3^(p+2)}
#  (the F1 coupled-window survivors; must reproduce KB-08 T4's table and
#   KB-10 T2's sigma=4 ROOTS column exactly).
import sys
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")

def quiet_mod(x, t):
    for _ in range(t):
        if x % 3 == 2:
            return False
        x //= 3
    return True

TMAX = 16
# ---- rebuild the A-tree (v-classes mod 3^t with 4^v quiet mod 3^(t+1)) ----
qlevel = {0: [0]}
lev = [0]
for t in range(1, TMAX + 1):
    M = 3 ** (t + 1)
    new = []
    for c in lev:
        a = (pow(4, c, M) // 3 ** t) % 3
        for j in (0, 1, 2):
            if (a + j) % 3 <= 1:
                new.append(c + j * 3 ** (t - 1))
    lev = new
    qlevel[t] = lev
    assert len(lev) == 2 ** t, (t, len(lev))

# ---- K_p per p: children of level-(p-1) quiet classes with digit p == 2, B-quiet check ----
Kprev = {}
for p in range(1, TMAX + 1):
    M = 3 ** (p + 2)
    kp = []
    for c in qlevel[p - 1]:
        a = (pow(4, c, 3 ** (p + 1)) // 3 ** p) % 3
        j = (2 - a) % 3                      # the child with digit p == 2
        v0 = c + j * 3 ** (p - 1)
        if quiet_mod(pow(4, 3 * v0 + 1, M), p + 2):
            kp.append(v0)
    Kprev[p] = sorted(kp)

expected = {1: 0, 2: 0, 3: 1, 4: 4, 5: 3, 6: 7, 7: 10, 8: 26,
            9: 27, 10: 54, 11: 75, 12: 122, 13: 153, 14: 251, 15: 317, 16: 547}
ok = all(len(Kprev[p]) == expected[p] for p in expected)
print("[T4b-fix] K_p rebuilt:", {p: len(Kprev[p]) for p in Kprev})
print("[T4b-fix] matches KB-08 T4 table / KB-10 T2 sigma=4 ROOTS / KB-04 completion:",
      "PASS" if ok else "FAIL")

# ---- section 8 (crashed run's survivor subtree for p=3) ----
print("\n[T4b.8] SURVIVOR SUBTREE for p=3 (A-class v=3 mod 27), joint classes at levels 3..10 (mod 3^t):")
lev = [3]
for t in range(3, 10):
    newlev = []
    for c in lev:
        for j in range(3):
            k = c + j * 3 ** t
            if quiet_mod(pow(4, 3 * k + 1, 3 ** (t + 3)), t + 3):
                newlev.append(k)
    lev = sorted(newlev)
    print(f"  level {t}: {len(lev)} joint classes mod 3^{t}: {lev if len(lev) <= 16 else str(lev[:16]) + '...'}")

# ---- section 9 (the K_p class lists file the crash skipped) ----
out = []
for p in range(1, TMAX + 1):
    out.append(f"p={p} K_p={len(Kprev[p])} classes mod 3^{p}: {sorted(Kprev[p])}")
(WORK / "kb08_Kp_classes.txt").write_text("\n".join(out) + "\n")
print("\n[T4b.9] K_p class lists saved to kb08_Kp_classes.txt (p=1..16)")
print("RESULT:", "ALL CHECKS PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
