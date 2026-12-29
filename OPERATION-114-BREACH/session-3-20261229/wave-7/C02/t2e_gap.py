# Task 2d: (1) every solution is in trivial family (X=4^a X0, X0 quiet, a>=f, Y=4^(a-f)X0(1+3^m)) or identity family
#          (X = 4^(f-1) R(1,m), m odd, Y=R(2,m));  (2) gap g>=3: w has an odd run => ww/4^g not quiet.
def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def L(x):
    l = 0
    while x:
        x //= 3
        l += 1
    return l

def v2(x):
    return (x & -x).bit_length() - 1

def odd_run(x):
    run = 0
    while x:
        if x % 3 == 1:
            run += 1
        else:
            if run % 2:
                return True
            run = 0
        x //= 3
    return run % 2 == 1

B = 3**14
qx = [x for x in range(1, B) if quiet(x)]
outsiders = 0; nsol = 0; nfam = 0; ntriv = 0; gap3 = 0; gap3tested = 0; fam_ms = set()
for x in qx:
    for m in range(L(x), 31):
        N = x * (1 + 3**m)
        if N < 4**5:
            continue
        vv = v2(N)
        for f in range(1, vv // 2 + 1):
            Y = N >> (2 * f)
            if not quiet(Y):
                continue
            nsol += 1
            # identity family?
            if x % (4**(f - 1)) == 0 and x // 4**(f - 1) == (3**m - 1) // 2:
                nfam += 1; fam_ms.add(m)
                continue
            # trivial family: exists a>=f, 4^a | x, x/4^a quiet
            ok = False
            a = f
            while 4**a <= x and x % 4**a == 0:
                if quiet(x // 4**a):
                    ok = True; break
                a += 1
            if ok:
                ntriv += 1
            else:
                outsiders += 1
                if outsiders <= 5:
                    print("OUTSIDER:", x, m, f)
print("solutions:", nsol, "identity-family:", nfam, "m in identity family:", sorted(fam_ms), "trivial:", ntriv, "outsiders:", outsiders)

# (2) gap test with correct base filter: a(X)=0 i.e. no a>=1 with 4^a|X and X/4^a quiet
gap3 = 0; gap3tested = 0; g1 = 0; g1bad = 0
for x in qx:
    a = 1
    while 4**a <= x and x % 4**a == 0:
        if quiet(x // 4**a):
            break
        a += 1
    else:
        a = 0
    if 4**a <= x and x % 4**a == 0 and a >= 1:
        continue
    for m in range(L(x), 31):
        N = x * (1 + 3**m)
        vv = v2(N)
        for g in range(1, vv // 2 + 1):
            gap3tested += 1
            if quiet(N >> (2 * g)):
                if g == 1:
                    g1 += 1
                    if x != (3**m - 1) // 2:
                        g1bad += 1
                else:
                    gap3 += 1
                    if gap3 <= 5:
                        print("GAP>=2:", x, m, g)
print("base X tested candidates:", gap3tested, "| g=1 quiet quotients:", g1, "not R(1,m):", g1bad, "| g>=2 quiet quotients:", gap3)
with open("t2e_results.txt", "w") as fo:
    fo.write("base tested %d g1 %d g1bad %d g2+ %d\n" % (gap3tested, g1, g1bad, gap3))
