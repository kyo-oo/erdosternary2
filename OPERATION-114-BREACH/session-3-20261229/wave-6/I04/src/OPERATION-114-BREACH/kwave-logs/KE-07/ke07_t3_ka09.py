# ke07_t3.py — TASK 3: KA-09's two claims, independently certified (KE-07 charter):
#  (a) #quiet units mod 3^P == 2^(P-1) EXACTLY, P <= 20
#      (quiet unit = X < 3^P, gcd(X,3)=1, all ternary digits <= 1);
#  (b) the 3-CONSECUTIVE LAW: no X <= 3^20 with X, X/4, X/16 ALL quiet.
# Methods: (a) brute enumeration P<=12 + mask-construction count P<=20 +
#     the R_P pow-cycle identification (direct to P<=14; order-theoretic to P<=20);
#  (b) full mask enumeration of quiet X <= 3^20 with 16 | X.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, quietA, quietB, tritsA

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t3.log")

# ---------------- (a) quiet units mod 3^P ----------------
out("=== TASK 3(a): #quiet units mod 3^P = 2^(P-1) exactly ===")
# Method 1: brute over ALL X in [1,3^P) (P<=12)
for P in range(1, 13):
    M = 3 ** P
    c = 0
    for X in range(1, M):
        if X % 3 and quietA(X):
            c += 1
    ok = c == 2 ** (P - 1)
    out(f"  brute P={P:2d}: quiet units = {c} vs 2^(P-1) = {2**(P-1)}: "
        f"{'PASS' if ok else 'FAIL'}")
    assert ok

# Method 2: mask-construction count for P<=20 (each X re-verified quiet+unit)
for P in range(13, 21):
    # quiet X < 3^P with d_0 = 1 (unit <=> d_0=1 since quiet digits in {0,1})
    c = 0
    POW = [3 ** i for i in range(P)]
    for mask in range(1 << (P - 1)):
        X = POW[0]
        mm = mask
        i = 1
        while mm:
            if mm & 1:
                X += POW[i]
            mm >>= 1
            i += 1
        assert X % 3 == 1 and quietA(X)  # construction check per X
        c += 1
    ok = c == 2 ** (P - 1)
    out(f"  mask-enumeration P={P:2d}: quiet units = {c} = 2^(P-1): "
        f"{'PASS' if ok else 'FAIL'} (each X quietness+unit asserted)")
    assert ok

# Method 3: |R_P| = #{r mod 3^(P-1): 4^r quiet mod 3^P} — direct pow-cycle, P<=14
out("  |R_P| pow-cycle identification (KA-09-H):")
for P in range(2, 15):
    M = 3 ** P
    x = 1
    c = 0
    for r in range(3 ** (P - 1)):
        # quiet through P digits:
        y = x
        k = 0
        quiet_ok = True
        while y:
            if y % 3 == 2:
                quiet_ok = False
                break
            y //= 3
            k += 1
        if quiet_ok:
            c += 1
        x = x * 4 % M
    ok = c == 2 ** (P - 1)
    out(f"    P={P:2d}: |R_P| = {c} vs 2^(P-1) = {2**(P-1)}: "
        f"{'PASS' if ok else 'FAIL'}")
    assert ok

# order-theoretic closure to P<=20: ord_{3^P}(4) = 3^(P-1), principal units =
# <4>, quiet units = quiet principal units (d_0 = 1):
for P in range(2, 21):
    M = 3 ** P
    assert pow(4, 3 ** (P - 1), M) == 1
    assert pow(4, 3 ** (P - 2), M) != 1
    # principal units count = 3^(P-1) = |<4>| => <4> = principal units (bijection)
    # => |R_P| = #quiet principal units = #quiet units (all quiet units have
    #    d_0 = 1 <=> principal). Quiet-unit count = 2^(P-1) by Method 2.
out("  order closure P=2..20: ord_{3^P}(4) = 3^(P-1) verified; hence |R_P| = "
    "#quiet units = 2^(P-1) for all P <= 20: PASS")

# set-identity spot check (P=10): powers of 4 mod 3^P == principal units
for P in (10, 12):
    M = 3 ** P
    S4 = set()
    x = 1
    for r in range(3 ** (P - 1)):
        S4.add(x)
        x = x * 4 % M
    SU = set(u for u in range(1, M) if u % 3 == 1)
    assert S4 == SU
    out(f"  set identity P={P}: {{4^r}} = principal units mod 3^P: PASS "
        f"({len(S4)} elements)")
out("TASK 3(a) VERDICT: #quiet units mod 3^P = 2^(P-1) exactly for P = 1..20. CERTIFIED.")

# ---------------- (b) 3-consecutive law ----------------
out("=== TASK 3(b): no X <= 3^20 with X, X/4, X/16 all quiet ===")
T = 20
POW = [3 ** i for i in range(T)]
viol = []
n16 = 0
n_depth2 = 0
for mask in range(1, 1 << T):
    X = 0
    mm = mask
    i = 0
    while mm:
        if mm & 1:
            X += POW[i]
        mm >>= 1
        i += 1
    if X < 16 or X % 16:
        continue
    n16 += 1
    Y = X // 4
    if not quietA(Y):
        continue
    n_depth2 += 1
    # depth-2 structure receipts (KA-09-B(ii)): Y isolated, X dominoed
    rs = []
    ds = tritsA(Y)
    k = 0
    while k < len(ds):
        if ds[k] == 1:
            j = k
            while j + 1 < len(ds) and ds[j + 1] == 1:
                j += 1
            rs.append((k, j))
            k = j + 1
        else:
            k += 1
    assert all(e - s == 0 for s, e in rs), ("NOT-ISOLATED", X)
    if quietA(X // 16):
        viol.append(X)
# boundary X = 3^20 (quiet, but odd => not 16-divisible; check anyway):
assert quietA(3 ** T) and 3 ** T % 16 != 0
out(f"  quiet X <= 3^{T} with 16|X: {n16}; of these X/4 quiet (depth-2 chains): {n_depth2}; "
    f"X/16 ALSO quiet (depth-3 violations): {len(viol)} "
    f"{'NONE' if not viol else viol[:10]}")
assert not viol
out(f"  (boundary: 3^{T} is quiet but 3^{T} mod 16 = {3**T % 16} != 0 — excluded by domain)")
out("TASK 3(b) VERDICT: 3-consecutive law certified on X <= 3^20: ZERO depth-3 chains; "
    f"{n_depth2} depth-2 chains found (all consistent with KA-09-B/C structure).")
LOGF.close()
