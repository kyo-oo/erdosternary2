# Exact computation: exponents n for which 2^n (resp. 4^n) has NO digit 2 in base 3.
# Incremental digit-array doubling: O(#digits) per step. Range n = 0..NMAX. Pure integer arithmetic.
import sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
def step(d, m):
    # multiply base-3 digit list (LSB first) by m in {2,4}, with carry
    c = 0; L = len(d)
    for i in range(L):
        t = d[i] * m + c
        d[i] = t % 3; c = t // 3
    while c:
        d.append(c % 3); c //= 3
    return d
res = {}
for m, name, top in ((2, '2^n', NMAX), (4, '4^n', NMAX // 2)):
    d = [1]; quiet = [(0, '1')]
    for n in range(1, top + 1):
        step(d, m)
        if 2 not in d:
            quiet.append((n, ''.join(str(t) for t in reversed(d))))
    res[name] = quiet
print("NMAX =", NMAX)
for name, quiet in res.items():
    print("exponents n with %s having no ternary digit 2:" % name, [n for n, _ in quiet])
    print("ternary expansions:", quiet)
