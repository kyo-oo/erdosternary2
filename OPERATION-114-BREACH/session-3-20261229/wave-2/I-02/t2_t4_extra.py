"""T2 deduction check (z vs kappa mod 3) and T4 with very large shifts."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import digits, quiet, span, carry_recurrence, r
bad = 0; tot = 0
for Y in list(range(0, 1500)) + [4 ** m for m in range(1, 30)] + [r(t) for t in range(1, 15)]:
    ys = digits(Y)
    for eps in (0, 1):
        z, kappa, c = carry_recurrence(ys, 4 ** eps)
        for n in range(len(z)):
            tot += 1
            if n % 3:
                ok = z[n] % 3 == kappa[n] % 3
            else:
                yi = ys[n // 3] if n // 3 < len(ys) else 0
                ok = z[n] % 3 == (4 ** eps * yi + kappa[n]) % 3
            bad += (not ok)
print(f"[T2] positions checked {tot}, violations {bad}")
# T4 with very large shifts
bad = 0; tot = 0
for n in (r(50), r(51), 3 ** 101 + 3 ** 50 + 1, (3 ** 60 - 1) // 2 * 2, 4 ** 7):
    for eps in (0, 1):
        Q = (4 ** eps) * n ** 3; M = span(Q); q = quiet(Q)
        for j in (M + 1, 2 * M, 500, 1000):
            tot += 1
            if quiet((4 ** eps) * (n * (3 ** j + 1)) ** 3) != q:
                bad += 1
        print(f"   n~3^{span(n)} eps={eps} in F: {q} M={M}", end=";")
print(f"\n[T4 large shifts] pairs {tot}, violations {bad}")
