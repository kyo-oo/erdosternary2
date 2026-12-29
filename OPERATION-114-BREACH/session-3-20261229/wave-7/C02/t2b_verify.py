# Task 2b: verify run-parity theorem (f=1), valuation lemma, and extended search for f>=2 conjecture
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

def runs_even(n):
    # all maximal runs of 1-digits in ternary n have even length
    run = 0
    while n:
        if n % 3 == 1:
            run += 1
        else:
            if run % 2:
                return False
            run = 0
        n //= 3
    return run % 2 == 0

def v2(x):
    return (x & -x).bit_length() - 1

# (a) run-parity theorem for f=1: X<3^14, m in [L,30]
B = 3**14
qx = [x for x in range(1, B) if quiet(x)]
mism = 0; cnt = 0; nontriv = []
for x in qx:
    for m in range(L(x), 31):
        N = x * (1 + 3**m)
        if N % 4:
            continue
        Y = N // 4
        q = quiet(Y)
        r = runs_even(N)
        cnt += 1
        if q != r:
            mism += 1
        if q and x % 4:
            nontriv.append((x, m))
print("f=1 run-parity: pairs tested", cnt, "mismatches", mism)
print("non-trivial (4∤X) f=1 solutions, X<3^14, m<=30:", len(nontriv), "all X=R(1,m)?", all(x == (3**m - 1)//2 for x, m in nontriv), "m values:", sorted(set(m for x, m in nontriv)))

# (b) valuation lemma: 4∤X and f>=2 should be impossible -- check all (X,m) with X<3^12, m<=24
bad = 0
for x in qx:
    if x >= 3**12:
        break
    for m in range(L(x), 25):
        N = x * (1 + 3**m)
        vv = v2(N)
        for f in range(1, vv // 2 + 1):
            if x % (4**f) and f >= 2 and quiet(N >> (2*f)):
                bad += 1
print("valuation lemma violations (f>=2, 4^f∤X):", bad)

# (c) conjecture: f>=2 => X/4 quiet. Extended search X<3^14, m<=30
viol = []
for x in qx:
    for m in range(L(x), 31):
        N = x * (1 + 3**m)
        if N < 4**5:
            continue
        vv = v2(N)
        for f in range(2, vv // 2 + 1):
            if quiet(N >> (2*f)) and not quiet(x // 4):
                viol.append((x, m, f))
print("conjecture (f>=2 => X/4 quiet) violations, X<3^14, m<=30:", len(viol), viol[:5])
with open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t2b_results.txt", "w") as fo:
    fo.write("run-parity mismatches %d of %d\n" % (mism, cnt))
    fo.write("nontriv f=1 count %d, allR1 %s\n" % (len(nontriv), all(x == (3**m - 1)//2 for x, m in nontriv)))
    fo.write("valuation violations %d\n" % bad)
    fo.write("conjecture violations %d\n" % len(viol))
