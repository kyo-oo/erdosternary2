# PA probe: the witness rows (digit 2 with carry 0 or 3) guaranteed by the residual-NULL laws.
def dpow(K, p):
    return pow(4, K, 3**(p + 1)) // 3**p % 3
def carry(K, p):
    return (4 * (pow(4, K, 3**p))) // 3**p
def first_witness(K, lo, pmax):
    for p in range(lo, pmax):
        if dpow(K, p) == 2 and carry(K, p) in (0, 3):
            return p
    return None
for s in range(1, 6):
    K = 3**s
    print("core=1 s=%d: first witness row >= s+2: %s" % (s, first_witness(K, s + 2, 80)))
for s in range(2, 5):
    row = []
    for n in (4, 13, 22, 31, 40, 49, 58, 67):
        K = 3**s * n
        row.append((n, first_witness(K, s + 2, 80)))
    print("s=%d core=4 mod 9 (origin 1+3n): witness rows %s" % (s, row))
# the trit-forcing form: quiet prefix at level s>=2 forces origin (LSB first) 1 then {0,2}
def nav(s, b):
    return pow(4, 3**s * b, 3**(s + 30)) // 3**(s + 1)
cnt = {"11": 0, "10": 0, "12": 0}
for s in (2, 3, 4):
    for b in range(1, 3**6):
        if b % 3 == 1 and pow(4, 3**s * b, 3**(s + 3)) // 3**(s + 1) % 3**2 == (b % 9) and False:
            pass
for s in (2, 3, 4, 5):
    ok = 0
    for b in range(4, 2000, 1):
        if b % 9 != 4:
            continue
        # is the power quiet at rows s+1..s+8 ?  (a quiet prefix would be a counterexample to the law)
        quiet_prefix = all(dpow(3**s * b, p) != 2 for p in range(s + 1, s + 9))
        if quiet_prefix:
            ok += 1
    print("s=%d: origins b=4 mod 9, b<2000, whose power is quiet on rows s+1..s+8: %d" % (s, ok))
