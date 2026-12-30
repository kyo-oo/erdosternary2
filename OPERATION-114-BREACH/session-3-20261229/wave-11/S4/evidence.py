# Seat S4 (Operation 114): exact-integer evidence for the odometer = Navigation-cut law.
# Run: python3 -I evidence.py
import random
def dig(x, p): return (x // 3**p) % 3
# digit k of Nav(s,b) = digit (s+1+k) of 4^(3^s*b), read through the fast exact oracle
def navdig(s, b, k): return (pow(4, 3**s * b, 3**(s + 2 + k)) // 3**(s + 1 + k)) % 3
random.seed(114)
# 1. odometer law, all levels p in 0..P, random m, all a<3
P = 40; cnt = 0; bad = 0
for p in range(P + 1):
    for _ in range(40):
        m = random.randrange(0, 3**(P + 2))
        for a in range(3):
            lhs = dig(pow(4, m + a * 3**p, 3**(p + 2)), p + 1)
            rhs = (dig(pow(4, m, 3**(p + 2)), p + 1) + a) % 3
            cnt += 1
            if lhs != rhs: bad += 1
print("odometer law: checks", cnt, "failures", bad, "p in 0..", P)
# 2. the same-law identity: Nav cut digit == odometer digit of the lifted power; and the shift
cnt = 0; bad1 = 0; bad2 = 0; bad3 = 0
for s in range(1, 7):
    for k in range(0, 7):
        for _ in range(30):
            a = random.randrange(0, 3**4)
            m = random.randrange(0, 3**7)
            d_nav = navdig(s, a + 3**k * m, k)
            M = 3**s * a + 3**(s + k + 1) * (m // 3)
            lifted = M + (m % 3) * 3**(s + k)
            if lifted != 3**s * (a + 3**k * m): bad3 += 1          # exponent identity
            d_pow = dig(pow(4, lifted, 3**(s + k + 2)), s + k + 1)   # odometer digit
            if d_nav != d_pow: bad1 += 1                            # same digit
            d_M = dig(pow(4, M, 3**(s + k + 2)), s + k + 1)
            d_a = dig(pow(4, 3**s * a, 3**(s + k + 2)), s + k + 1)
            if d_M != d_a: bad2 += 1                                # periodicity (Main L88)
            if d_pow != (d_a + m % 3) % 3: bad2 += 1                # common shift
            cnt += 1
print("same-law identity: triples", cnt, "exponent-identity failures", bad3,
      "digit-identity failures", bad1, "shift/periodicity failures", bad2)
# 3. blade-wave root rows as odometer instances: digit_2(4^(1+3m)) = m%3, digit_3 = (m/3)%3, digit_4 has binomial term
bad = 0
for m in range(0, 3000):
    e = pow(4, 1 + 3 * m, 3**6)
    if dig(e, 2) != m % 3 or dig(e, 3) != (m // 3) % 3: bad += 1
    if dig(e, 4) != ((m // 9) % 3 + m * (m - 1) // 2) % 3: bad += 1
print("blade-wave rows 2,3,4 for m<3000: failures", bad)
# 4. the law needs no s >= 1: s = 0 (Nav(0,b) = 4^b / 3), all k in 0..8, a < 27, m < 81
bad = 0; cnt = 0
for k in range(9):
    for a in range(27):
        for m in range(81):
            d = dig(navdig(0, a + 3**k * m, k) * 0 + 4**(a + 3**k * m) // 3**(k + 1), 0)  # digit_{k+1} of the power
            if d != (4**a // 3**(k + 1) + m % 3) % 3: bad += 1
            cnt += 1
print("s = 0 cut law (k in 0..8, a<27, m<81): checks", cnt, "failures", bad)
