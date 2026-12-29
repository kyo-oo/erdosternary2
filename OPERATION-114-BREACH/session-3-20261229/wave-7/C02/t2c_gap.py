# Task 2c: test gap statement (G) and study Y quiet with 16Y / 64Y quiet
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

B = 3**16
qx = [x for x in range(1, B) if quiet(x)]
print("quiet X < 3^16:", len(qx))
# (G): X0 quiet, X0/4 not quiet (X0 has an odd run), N = X0(1+3^m) = 4^g Y, g>=2, Y quiet  -- should be impossible
violG = 0; tested = 0
for x in qx:
    if x % 4 == 0 and quiet(x // 4):
        continue  # a>=1, not a base
    for m in range(L(x), 41):
        N = x * (1 + 3**m)
        vv = v2(N)
        for g in range(2, vv // 2 + 1):
            tested += 1
            if quiet(N >> (2 * g)):
                violG += 1
                if violG <= 5:
                    print("  G-violation:", x, m, g)
print("(G) candidates tested:", tested, "violations:", violG)
# structure of quiet Y with 16Y quiet (Y < 3^12)
cnt = 0; ys = []
B2 = 3**12
for y in range(1, B2):
    if quiet(y) and quiet(16 * y):
        cnt += 1
        if len(ys) < 12:
            ys.append(y)
print("quiet Y<3^12 with 16Y quiet:", cnt, "first:", ys)
def ter(n):
    s = ""
    while n:
        s = str(n % 3) + s
        n //= 3
    return s
print("  ternary of first few Y:", [ter(y) for y in ys[:8]])
print("  ternary of 16Y:", [ter(16 * y) for y in ys[:8]])
# same for 64Y
cnt64 = 0; ys64 = []
for y in range(1, B2):
    if quiet(y) and quiet(64 * y):
        cnt64 += 1
        if len(ys64) < 8:
            ys64.append(y)
print("quiet Y<3^12 with 64Y quiet:", cnt64, "ternary:", [ter(y) for y in ys64])
with open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t2c_results.txt", "w") as fo:
    fo.write("G tested %d viol %d\n" % (tested, violG))
    fo.write("16Y: %d %r\n" % (cnt, [ter(y) for y in ys]))
    fo.write("64Y: %d %r\n" % (cnt64, [ter(y) for y in ys64]))
