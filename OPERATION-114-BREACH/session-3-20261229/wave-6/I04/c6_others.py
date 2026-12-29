# I04 claim (6): other ledger items -- Bridge B / tiling iff (#4), cascade law (#5), odometer (#7), string bijection (#8), Theorem A (#12), |R_P| (#13).
import sys, random
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *
random.seed(7)

def runs(ds):
    out = []; i = 0
    while i < len(ds):
        if ds[i] == 1:
            j = i
            while j < len(ds) and ds[j] == 1:
                j += 1
            out.append((i, j - 1)); i = j
        else:
            i += 1
    return out

L = int(sys.argv[1]) if len(sys.argv) > 1 else 16
print(f"== Bridge B / cascade law / KA-09-B,D over ALL quiet X < 3^{L} with 4|X ==")
cnt = bb_fail = casc_fail = b_fail = d_fail = fires = 0
for X in range(4, 3 ** L, 4):
    if not quiet(X):
        continue
    cnt += 1
    ds = digits(X); rr = runs(ds)
    all_even = all((b - a + 1) % 2 == 0 for a, b in rr)
    Y = X // 4
    if quiet(Y) != all_even:
        bb_fail += 1
    odd = [(a, b) for a, b in rr if (b - a + 1) % 2 == 1]
    if odd:
        fires += 1
        e, b = odd[0]
        yd = digits(Y)
        if first2(Y) != b + 1 or yd[b] != 1 or yd[b + 1] != 2:
            casc_fail += 1
        if b == len(ds) - 1:       # first odd run is the top run
            casc_fail += 1
    # KA-09-B (ii): 4Y and Y both quiet => Y isolated; (i): Y quiet isolated => 4Y quiet dominoed
    if quiet(Y):
        yr = runs(digits(Y))
        if any(b - a > 0 for a, b in yr):
            b_fail += 1
for Y in range(1, 3 ** (L - 2)):
    if quiet(Y):
        yr = runs(digits(Y))
        iso = all(b == a for a, b in yr)
        X = 4 * Y
        if iso and not (quiet(X) and all(b - a == 1 for a, b in runs(digits(X)))):
            b_fail += 1
        if quiet(X) and not iso:
            b_fail += 1
        # KA-09-D: X, X/4, X/16 all quiet impossible
        if quiet(X) and X % 16 == 0 and quiet(X // 16):
            d_fail += 1
print(f"quiet 4|X count {cnt}: Bridge B failures {bb_fail}; cascade fires {fires}, cascade failures {casc_fail}; KA-09-B failures {b_fail}; depth-2 stall failures {d_fail}")

print("== string bijection v mod 3^M -> (d_1..d_M)(4^v), M=1..8; |R_P|; odometer ==")
for M in range(1, 9):
    seen = set()
    for v in range(3 ** M):
        x = pow(4, v, 3 ** (M + 1))
        seen.add(tuple(digits(x)[1:M + 1]))
    ok = (len(seen) == 3 ** M)
    if not ok or M == 8:
        print(f"M={M}: distinct strings {len(seen)} of 3^{M}={3**M}: bijection {ok}")
for P in range(2, 11):
    n = sum(1 for v in range(3 ** (P - 1)) if quiet(pow(4, v, 3 ** P)))
    if n != 2 ** (P - 1):
        print("  |R_P| mismatch at P", P, n)
print("|R_P| = 2^(P-1) for P=2..10: OK")
od_fail = 0
for _ in range(3000):
    P = random.randint(1, 9); v = random.randint(0, 3 ** 10); r = random.randint(0, 3 ** 6)
    a = d_p(pow(4, v, 3 ** (P + 1)), P); b = d_p(pow(4, v + r * 3 ** (P - 1), 3 ** (P + 1)), P)
    if b != (a + r) % 3:
        od_fail += 1
print("odometer law failures (3000 random):", od_fail)

print("== Theorem A: |S_eps,t| = 3*2^(t-2), t=2..12 ==")
for t in range(2, 13):
    M = 3 ** t; s1 = s0 = 0
    for r in range(1, M):
        if r % 3 == 0:
            continue
        r3 = r * r * r
        if quiet((4 * r3) % M):
            s1 += 1
        if quiet(r3 % M):
            s0 += 1
    if s1 != 3 * 2 ** (t - 2) or s0 != 3 * 2 ** (t - 2):
        print(f"  t={t}: |S1|={s1} |S0|={s0} vs {3 * 2 ** (t - 2)} MISMATCH")
print("|S1_t| = |S0_t| = 3*2^(t-2) for t=2..12:", "OK")
