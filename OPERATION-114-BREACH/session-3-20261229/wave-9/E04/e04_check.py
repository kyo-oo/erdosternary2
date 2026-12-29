# E04 sanity check: Saye's Lemma 3.1 (1-indexed digits, u_k = 2*3^(k-1)) versus the
# operation's odometer law (0-indexed columns, lift r -> r + t*3^n for powers of 4).
# Exact integers only. Run: python3 -I e04_check.py
import random

def d(p, x):            # operation: LSB-indexed digit
    return (x // 3**p) % 3

def dS(k, x):           # Saye: d_1 = least significant
    return d(k - 1, x)

random.seed(114)
fails = 0
# (A) Saye (iii): d_{k+1}(2^(i u_k + j)) = d_{k+1}(2^j) + i*d_1(2^j)  (mod 3)
for k in range(1, 11):
    uk = 2 * 3**(k - 1)
    for _ in range(40):
        i = random.randrange(0, 3**6); j = random.randrange(0, 3**8)
        lhs = dS(k + 1, pow(2, i * uk + j, 3**(k + 1)))
        rhs = (dS(k + 1, pow(2, j, 3**(k + 1))) + i * dS(1, pow(2, j, 3))) % 3
        fails += (lhs != rhs)
print("A: Saye (iii) violations:", fails)

# (B) translation: Saye (iii) with even j = 2r, k = n+1  <=>  odometer d(n+1)(4^(r+t 3^n)) = (d(n+1)(4^r)+t)%3
fails = 0
for n in range(0, 10):
    for _ in range(40):
        r = random.randrange(0, 3**8); t = random.randrange(0, 3**5)
        k = n + 1; uk = 2 * 3**n; j = 2 * r
        lhs = dS(k + 1, pow(2, t * uk + j, 3**(k + 1)))          # Saye's form, i = t
        rhs = (d(n + 1, pow(4, r + t * 3**n, 3**(n + 2))))        # operation's odometer (t not reduced)
        if t < 3:
            rhs2 = (d(n + 1, pow(4, r, 3**(n + 2))) + t) % 3      # exactly the Lean statement
            fails += (rhs != rhs2)
        fails += (lhs != rhs % 3 if t < 3 else lhs != (rhs % 3))
print("B: translation Saye(iii)<->odometer violations:", fails)

# (C) Saye (b) / operation e_mod_three: 2^(u_k) = (1[0]_{k-1}1)_3 mod 3^(k+1) ; 4^(3^s) = 1 + 3^(s+1) e, e = 1 mod 3
fails = 0
for s in range(0, 12):
    v = pow(4, 3**s, 3**(s + 3))
    want = 1 + 3**(s + 1)                       # (1[0]_s 1)_3
    fails += (v % 3**(s + 2) != want)
    e = (pow(4, 3**s, 3**(s + 6)) - 1) // 3**(s + 1)
    fails += (e % 3 != 1)                       # e(s) is a unit  (and 3^(s+2) does not divide 4^(3^s)-1)
print("C: Saye(b)/e_mod_three violations:", fails)

# (D) Lagarias proof of Thm 1.4: exactly 2^(k-1) units mod 3^k omit digit 2; all are even powers of 2.
for k in range(1, 9):
    quiet = [x for x in range(3**k) if x % 3 != 0 and all(d(p, x) != 2 for p in range(k))]   # UNITS only (Lagarias)
    n_even = sum(1 for n in range(2 * 3**(k - 1)) if all(d(p, pow(2, n, 3**k)) != 2 for p in range(k)))
    n_odd = sum(1 for n in range(1, 2 * 3**(k - 1), 2) if all(d(p, pow(2, n, 3**k)) != 2 for p in range(k)))
    assert len(quiet) == 2**(k - 1) == n_even and n_odd == 0, k
print("D: 2^(k-1) quiet classes mod 3^k (k=1..8), all reached by even n only: OK")

# (E) Saye's record breakers (Sec. 4): rho_2(100) = 710982592620911336 ; n = 201015414581294 has 98 trailing non-2 digits
def trailing_non2(n, L):
    x = pow(2, n, 3**(L + 2)); c = 0
    while d(c, x) != 2 and c < L + 2:
        c += 1
    return c
print("E: trailing non-2 digits of 2^710982592620911336 :", trailing_non2(710982592620911336, 104))
print("E: trailing non-2 digits of 2^201015414581294   :", trailing_non2(201015414581294, 104))
