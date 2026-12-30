# PA probe: content of the residual-NULL forbidden classes (core = 1 at s>=1; core = 4 mod 9 at s>=2).
def dpow(K, p):
    return pow(4, K, 3**(p + 1)) // 3**p % 3
def carry(K, p):
    return (4 * (pow(4, K, 3**p))) // 3**p
def first2(K, pmax):
    for p in range(pmax):
        if dpow(K, p) == 2:
            return p
    return None
def lteCoeff(s):
    # LTE mean (4^(3^s)-1)/3^(s+1)  (repository lteCoeff s, for s>=1)
    return (pow(4, 3**s) - 1) // 3**(s + 1)
for s in range(1, 6):
    K = 3**s
    f = first2(K, 40)
    print("core=1 s=%d K=%d first2 row=%s carry=%d" % (s, K, f, carry(K, f)))
for s in range(1, 6):
    row = []
    for n in (4, 13, 22, 31, 40, 49):
        K = 3**s * n
        f = first2(K, 60)
        row.append((n, f, carry(K, f)))
    dodge = (lteCoeff(s) * 4) % 3**(s + 3) < 3**(s + 2) if s >= 1 else None
    print("s=%d core=4: dodge(lteCoeff*s core in lowest third)=%s ; (n, first2, carry)=%s" % (s, dodge, row))
