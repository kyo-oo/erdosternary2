# Task 1b: check v_2(R(m,n)) formula and search X*R(m,n) = 4^E for quiet X < 3^12, m >= L(X), n >= 2
def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def v2(x):
    return (x & -x).bit_length() - 1

def R(m, n):
    return (3**(m*n) - 1) // (3**m - 1)

bad = 0
for m in range(1, 9):
    for n in range(2, 12):
        f = (1 + v2(n)) if m % 2 == 1 else v2(n)
        if m % 2 == 1 and n % 2 == 1:
            f = 0
        if f != v2(R(m, n)):
            bad += 1
print("v2 formula mismatches (m<9,n in 2..11):", bad)

def L(x):
    l = 0
    while x:
        x //= 3
        l += 1
    return l

quietX = [x for x in range(1, 3**12) if quiet(x)]
print("quiet X < 3^12:", len(quietX))
sols = []
for x in quietX:
    lx = L(x)
    for m in range(lx, 13):
        for n in range(2, 16):
            N = x * R(m, n)
            e = (N.bit_length() - 1) // 2
            if 4**e == N:
                sols.append((x, m, n, e))
print("X*R(m,n)=4^E with m>=L(X), X<3^12, m<13, n in 2..15:", sols)

# unconstrained m (any m>=1): X*R(m,n) = 4^E
sols2 = []
for x in quietX:
    for m in range(1, 13):
        for n in range(2, 16):
            N = x * R(m, n)
            e = (N.bit_length() - 1) // 2
            if 4**e == N:
                sols2.append((x, m, n, e))
print("any m: X*R(m,n)=4^E:", len(sols2), "distinct X:", sorted(set(s[0] for s in sols2)), "(m,n) set:", sorted(set((s[1], s[2]) for s in sols2)))
# powers of two that are quiet, below 3^12
print("quiet powers of 2 below 3^12:", [2**k for k in range(0, 19) if 2**k < 3**12 and quiet(2**k)])
# R(m,n) a power of 2
print("R(m,n) power of 2 (m<13,n<16):", [(m, n) for m in range(1, 13) for n in range(2, 16) if (R(m, n) & (R(m, n) - 1)) == 0])
with open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t1_generalisation.txt", "w") as f:
    f.write("v2 mismatches %d\n" % bad)
    f.write("constrained sols %r\n" % (sols,))
    f.write("unconstrained sols %r\n" % (sols2,))
