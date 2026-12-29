# I-00 item F, explanation check: for v with 2v < s (cubic term does not reach position 2s+2+2v),
#   d_{2s+2+2v}(4^K) = (digit_{s+1+2v}(c) + digit_{2v}(Q) + carry_v) mod 3,  Q = c^2/(2*4^a),
#   carry_v = carry out of position 2s+1+2v (digit_{s+2v}(c) + digit_{2v-1}(Q) + carry-in), chained through both positions.
# Hence the pinned "+2" form holds at v iff digit_{2v}(Q) + carry_v == 2 (mod 3) -- true at v=0, generically false after.
import sys
def v3(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def ustar_series(N):
    M = 3**N; acc = 0; k = 1
    while True:
        v = v3(k); e = k - 1 - v
        if e >= N: break
        t = (3**e) * pow(k // 3**v, -1, M) % M
        acc = (acc + (t if k % 2 else -t)) % M; k += 1
    return acc
def dig(x, i): return (x // 3**i) % 3
U = ustar_series(400)
charts = [(0, 1, 1), (0, 2, 1), (0, 132936106, 1), (1, 1, 2), (1, 5, 3), (2, 1, 3), (2, 7, 4), (3, 1, 4), (3, 4, 5),
          (4, 1, 5), (4, 1, 6), (5, 2, 6), (6, 1, 7), (7, 1, 8), (8, 1, 10), (10, 1, 12), (12, 5, 15), (15, 7, 18),
          (25, 11, 31), (50, 101, 63)]
tot = ok = pf_ok = pf_tot = 0
for (a, j, s) in charts:
    K = a + 3**s * j
    Nn = 2 * s + 2 + 2 * s + 10
    M = 3**(Nn + 1)
    x = pow(4, K, M)
    c = (4**a * j % M) * (U % M) % M
    Q = pow(c, 2, M) * pow(2 * 4**a, -1, M) % M
    carry = 0
    for v in range(0, s):
        if 2 * v >= s:
            break
        # position 2s+1+2v: digit_{s+2v}(c) + digit_{2v-1}(Q) (none for v=0) + carry
        s0 = dig(c, s + 2 * v) + (dig(Q, 2 * v - 1) if v >= 1 else 0) + carry
        carry0 = 1 if s0 >= 3 else 0
        # position 2s+2+2v (the pinned one): digit_{s+1+2v}(c) + digit_{2v}(Q) + carry0
        pred = (dig(c, s + 1 + 2 * v) + dig(Q, 2 * v) + carry0) % 3
        tot += 1; ok += (pred == dig(x, 2 * s + 2 + 2 * v))
        pf_tot += 1; pf_ok += (dig(x, 2 * s + 2 + 2 * v) == (dig(c, s + 2 * v + 1) + 2) % 3)
        s1 = dig(c, s + 1 + 2 * v) + dig(Q, 2 * v) + carry0
        carry = 1 if s1 >= 3 else 0
print("corrected formula (linear + quadratic digit + carry) for 2v < s: %d/%d digit assertions hold" % (ok, tot))
print("pinned '+2' form for 2v < s: %d/%d assertions hold (fails because digit_{2v}(Q)+carry is not identically 2)" % (pf_ok, pf_tot))
