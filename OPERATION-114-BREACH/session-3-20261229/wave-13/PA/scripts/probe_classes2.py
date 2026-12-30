# PA probe (corrected classes): F3 origin 4 at s>=1 ; F4 origin = 1+3m with m = 4 mod 9 (origin 13 mod 27) at s>=2.
def dpow(K, p):
    return pow(4, K, 3**(p + 1)) // 3**p % 3
def carry(K, p):
    return (4 * (pow(4, K, 3**p))) // 3**p
def first_witness(K, lo, pmax):
    for p in range(lo, pmax):
        if dpow(K, p) == 2 and carry(K, p) in (0, 3):
            return p
    return None
f3 = [(s, first_witness(3**s * 4, s + 2, 90)) for s in range(1, 7)]
print("F3 origin 4: (s, first witness row >= s+2):", f3)
for s in range(2, 6):
    rows = [first_witness(3**s * (1 + 3 * m), s + 2, 60) for m in range(4, 4 + 9 * 60, 9)]
    print("F4 s=%d: m=4 mod 9 (60 values): witness rows min/max:" % s, min(rows), max(rows), "all found:", all(r is not None for r in rows))
# counterexample search: quiet prefixes on rows s+1..s+12 vs the forbidden classes
for s in range(2, 6):
    surv = 0
    viol = 0
    tot = 0
    for b in range(1, 3000):
        K = 3**s * b
        if all(dpow(K, p) != 2 for p in range(s + 1, s + 13)):
            surv += 1
            if b % 3 == 2 or b == 1 or b == 4 or b % 27 == 13:
                viol += 1
        tot += 1
    print("s=%d: origins b<3000: %d ; quiet on rows s+1..s+12: %d ; of these in a forbidden class (must be 0): %d" % (s, tot, surv, viol))
