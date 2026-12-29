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
# (2) gap test: X0 quiet with odd run (or 4∤X0 handled by valuation lemma), N=4^g Y, g>=3
for x in qx:
    if not odd_run(x):
        continue
    for m in range(L(x), 31):
        N = x * (1 + 3**m)
        vv = v2(N)
        for g in range(3, vv // 2 + 1):
            gap3tested += 1
            if quiet(N >> (2 * g)):
                gap3 += 1
                if gap3 <= 5:
                    print("GAP3:", x, m, g)
print("gap g>=3 tested:", gap3tested, "quiet quotients found:", gap3)
with open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t2d_results.txt", "w") as fo:
    fo.write("sol %d fam %d triv %d out %d; gap3 tested %d found %d\n" % (nsol, nfam, ntriv, outsiders, gap3tested, gap3))
