# I08 independent check of B03 T9 side result: 4^x = 1 + 3x has exactly three 3-adic solutions 0, 1, -1/2.
# python3 -I d_side.py    exact integers only
# Convention (B03 T9): S_m = { x mod 3^(m+1) : 4^x = 1 + 3x (mod 3^(m+2)) }.
# Brute force for m = 0..4 (all residues), then Hensel lifting of EVERY residue mod 3^5 (m = 4) up to m = 40.

def ok(x, m):
    M = 3 ** (m + 2)
    return pow(4, x, M) == (1 + 3 * x) % M

print("brute force (all residues):")
S = None
for m in range(0, 5):
    S = [x for x in range(3 ** (m + 1)) if ok(x, m)]
    print("  m=%d  |S_m| = %d" % (m, len(S)))

print("Hensel tree from all residues mod 3^5 (level m=4), every child tested:")
counts = []
for m in range(4, 41):
    if m > 4:
        S = [x + t * 3 ** m for x in S for t in range(3) if ok(x + t * 3 ** m, m)]
    counts.append(len(S))
    M = 3 ** (m + 1)
    expect = sorted([0 % M, 1 % M, ((M - 1) // 2) % M])       # 0, 1, -1/2
    if len(S) == 3 and sorted(S) == expect:
        pass
    else:
        if m <= 14 or len(S) != 3:
            print("  m=%2d  |S_m| = %2d  survivors (not yet exactly {0,1,-1/2})" % (m, len(S)))
    if m in (28, 29, 30, 40):
        print("  m=%d: |S_m| = %d ; S_m == {0, 1, -1/2 mod 3^%d} : %s" % (m, len(S), m + 1, sorted(S) == expect))
print("counts |S_m| for m = 4..40:", counts)

# the task's wording: solutions mod 3^30 of the equation mod 3^30  <=> x mod 3^29, i.e. m = 28
M = 3 ** 30
sol = [x for x in S if ok(x, 28)]
print("x mod 3^30 with 4^x = 1+3x (mod 3^31): %d  ->  %s" % (len(S), sorted(S)))
print("x mod 3^29 with 4^x = 1+3x (mod 3^30): %d" % len([x for x in S if ok(x, 28)]))

# Strassmann data: g(x) = (4^x - 1 - 3x)/9 = sum a_k x^k ; a_1 = (u*-1)/3, a_k = 3^(k-2) u*^k / k!  (k >= 2)
# independent u*: u* = lim_t (4^(3^t) - 1)/3^(t+1)
def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v
N = 8
t = 6
u = ((pow(4, 3 ** t, 3 ** (N + t + 1)) - 1) // 3 ** (t + 1)) % 3 ** N
u2 = ((pow(4, 3 ** (t + 1), 3 ** (N + t + 2)) - 1) // 3 ** (t + 2)) % 3 ** N
print("u* mod 3^8 stable under t -> t+1:", u == u2, " v_3(u*-1) =", v3(u - 1))
M = 3 ** N
a = {}
a[1] = ((u - 1) // 3) % M
for k in range(2, 13):
    num = pow(3, k - 2, M) * pow(u, k, M) % M
    fk = 1
    for j in range(2, k + 1): fk *= j
    e = v3(fk)
    inv = pow(fk // 3 ** e, -1, M)
    # a_k = 3^(k-2) u^k / (3^e (k!/3^e)) ; need k-2 >= e so that the 3-power stays integral
    assert k - 2 >= e, (k, e)
    a[k] = pow(3, k - 2 - e, M) * pow(u, k, M) % M * inv % M
print("v_3(a_k) for k=1..12:", [v3(a[k]) for k in range(1, 13)])
# numerical confirmation of the series: g(x) for the residues x = 2, 3, 5, 7 mod 3^N
for x in (2, 3, 5, 7, 10):
    g = ((pow(4, x, 3 ** (N + 2)) - 1 - 3 * x) // 9) % M
    series = sum(a[k] * pow(x, k, M) for k in range(1, 13)) % M
    print("  g(%d) mod 3^8: direct %d, series(k<=12) %d, equal: %s" % (x, g, series, g == series))
