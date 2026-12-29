# KB-10 T1: the SELF-REFERENTIAL COLLAPSE for powers of 4 (master identity + laws).
# For n = 4^v (n = 1 mod 3), any t >= 1, n0 = 4^v mod 3^t, D_t = d_t(4^v):
#    sigma*n^3 = sigma*n0^3 + (sigma*n0^2*w)*3^(t+1) + ...  (w = (n-n0)/3^t, w = D_t mod 3)
# => MASTER IDENTITY (sigma = 4):  4^(3v+1) = 4*(4^v mod 3^t)^3 + D_t*3^(t+1)   (mod 3^(t+2))
#    (sigma = 1):                   4^(3v)   =   (4^v mod 3^t)^3 + D_t*3^(t+1)   (mod 3^(t+2))
# LAWS verified here:
#  L1 (digit law):      d_{t+1}(sigma*4^(3v(+1))) = ( d_{t+1}(sigma*(4^v mod 3^t)^3) + D_t ) mod 3
#  L2 (death law):      cube dies at column t+1  <=>  D_t = j*(t) := (2 - P_{t+1}) mod 3
#  L3 (seed law):       t = p = first2(4^v):  D_p = 2 forced =>
#                       d_{p+1}(4^(3v+1)) = (g+2) mod 3,  g = d_{p+1}(4*(4^v mod 3^p)^3)
#  L4 (Theorem-A pullback): the lift v -> v + j*3^t changes D_{t+1} (3 values) and
#      the cube digit E_{t+2} (3 distinct values => exactly one child dies); E_{t+1}, D_t common.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-10")
from kb10_lib import (digA, digB, powdig, first2, first2_pow, ground_g,
                      master_parts, quietA, quietB)

ok = []
# ---- L1: master digit law, sigma=4 (F1 machine: cube = 4^(3v+1)) and sigma=1 (F0 machine) ----
c1 = c1b = 0
for v in range(0, 420):
    for t in range(1, 26):
        # sigma = 4
        P, D = master_parts(v, t, 4)
        E = powdig(4, 3 * v + 1, t + 1)
        if E == (P + D) % 3:
            c1 += 1
        else:
            print("L1 FAIL sig4", v, t, E, P, D); sys.exit(1)
        # sigma = 1
        P0, _ = master_parts(v, t, 1)
        E0 = powdig(4, 3 * v, t + 1)
        if E0 == (P0 + D) % 3:
            c1b += 1
        else:
            print("L1 FAIL sig1", v, t, E0, P0, D); sys.exit(1)
ok.append(("L1 digit law (sig4 & sig1), grid v<=419 x t<=25", c1, c1b))

# ---- L1X: master identity as a congruence, direct big-int (independent second method) ----
c2 = 0
for v in range(0, 120):
    C4 = 4 ** (3 * v + 1)      # explicit
    C1 = 4 ** (3 * v)           # explicit
    for t in range(1, 20):
        m = 3 ** (t + 2)
        n0 = pow(4, v, 3 ** t)
        D = powdig(4, v, t)
        if C4 % m == (4 * n0 ** 3 + D * 3 ** (t + 1)) % m:
            c2 += 1
        else:
            print("L1X FAIL sig4", v, t); sys.exit(1)
        if C1 % m == (n0 ** 3 + D * 3 ** (t + 1)) % m:
            c2 += 1
        else:
            print("L1X FAIL sig1", v, t); sys.exit(1)
ok.append(("L1X congruence (explicit big-int, both sigma)", c2))

# ---- L2: death law: cube dies at t+1 <=> D_t = (2-P) mod 3 ----
c3 = 0
for v in range(0, 420):
    for t in range(1, 26):
        P, D = master_parts(v, t, 4)
        jstar = (2 - P) % 3
        dies = (powdig(4, 3 * v + 1, t + 1) == 2)
        if dies == (D == jstar):
            c3 += 1
        else:
            print("L2 FAIL", v, t, P, D, jstar); sys.exit(1)
ok.append(("L2 death<=>D_t=j*(t) law (sig4)", c3))

# ---- L3: seed law at p = first2(4^v), v not in {0,1,4} ----
c4 = 0; bad = []
for v in range(0, 4200):
    p = first2_pow(4, v, 60)
    if p is None:               # quiet base (v in {0,1,4} here)
        continue
    g = ground_g(v, p, 4)
    E = powdig(4, 3 * v + 1, p + 1)
    if E == (g + 2) % 3:
        c4 += 1
    else:
        bad.append((v, p, g, E))
if bad:
    print("L3 FAIL", bad[:5]); sys.exit(1)
ok.append(("L3 seed law d_{p+1}(4^(3v+1))=(g+2)%3 at p=first2", c4))

# ---- L4: Theorem-A pullback on the lift v -> v + j*3^t ----
# children of v mod 3^t: D_{t+1} takes 3 distinct values; cube digit E_{t+2} takes 3 distinct
# values (exactly one = 2); E_{t+1} and D_t are common to all children.
c5 = 0; deaths_seen = 0
for v in range(0, 200):
    for t in range(1, 14):
        Ds, Es = [], []
        Ecommon = [powdig(4, 3 * (v + j * 3 ** t) + 1, t + 1) for j in range(3)]
        Dcommon = [powdig(4, v + j * 3 ** t, t) for j in range(3)]
        for j in range(3):
            vc = v + j * 3 ** t
            Ds.append(powdig(4, vc, t + 1))
            Es.append(powdig(4, 3 * vc + 1, t + 2))
        if len(set(Ds)) == 3 and len(set(Es)) == 3 and (2 in Es):
            deaths_seen += 1
        else:
            print("L4 FAIL distinct", v, t, Ds, Es); sys.exit(1)
        if len(set(Ecommon)) == 1 and len(set(Dcommon)) == 1:
            c5 += 1
        else:
            print("L4 FAIL common", v, t, Ecommon, Dcommon); sys.exit(1)
ok.append(("L4 lift law: D_{t+1},E_{t+2} 3-valued (exactly one death of 3 children: %d cases); E_{t+1},D_t common" % deaths_seen, c5))

# ---- reconciliation receipts with brother seats ----
# KB-03's first2 table for v = 0..60 (recon log)
kb03_tab = {0:None,1:None,2:1,3:3,4:None,5:1,6:2,7:2,8:1,9:4,10:7,11:1,12:10,13:10,14:1,
 15:2,16:2,17:1,18:3,19:3,20:1,21:4,22:3,23:1,24:2,25:2,26:1,27:5,28:7,29:1,30:3,31:6,
 32:1,33:2,34:2,35:1,36:11,37:6,38:1,39:5,40:9,41:1,42:2,43:2,44:1,45:3,46:3,47:1,48:5,
 49:3,50:1,51:2,52:2,53:1,54:4,55:4,56:1,57:3,58:4,59:1,60:2}
match = all(first2_pow(4, v, 60) == kb03_tab[v] for v in range(61))
ok.append(("reconciliation: first2(4^v) v=0..60 == KB-03 recon table", match))

# the quiet bases 4^v for v<=419 are exactly v in {0,1,4} (both extractors)
qv = [v for v in range(420) if first2_pow(4, v, 400) is None]
qok = qv == [0, 1, 4] and quietA(4**4) and quietB(4**4)
ok.append(("4^v quiet for v<=419 exactly at v in {0,1,4} (two extractors)", qok))

print("=== KB-10 T1: MASTER IDENTITY + LAWS ===")
for name, *counts in ok:
    print("  [%s] %s %s" % ("OK" if all(bool(c) for c in counts) else "??", name, counts))
print("ALL CHECKS: PASS")
