# I-00 item F: summary of the pinned "+2" form + one explicit counterexample.
def v3(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def ustar(N):
    M = 3**N; acc = 0; k = 1
    while True:
        v = v3(k); e = k - 1 - v
        if e >= N: break
        t = (3**e) * pow(k // 3**v, -1, M) % M
        acc = (acc + (t if k % 2 else -t)) % M; k += 1
    return acc
def dig(x, i): return (x // 3**i) % 3
U = ustar(400)
charts = [(0, 1, 1), (0, 2, 1), (0, 132936106, 1), (1, 1, 2), (1, 5, 3), (2, 1, 3), (2, 7, 4), (3, 1, 4), (3, 4, 5),
          (4, 1, 5), (4, 1, 6), (5, 2, 6), (6, 1, 7), (7, 1, 8), (8, 1, 10), (10, 1, 12), (12, 5, 15), (15, 7, 18),
          (25, 11, 31), (50, 101, 63)]
full = []; partial = []
for (a, j, s) in charts:
    K = a + 3**s * j; v_c = (s + 1) // 2
    M = 3**(2 * s + 2 + 2 * v_c + 3)
    x = pow(4, K, M); c = (4**a * j % M) * (U % M) % M
    pf = all(dig(x, 2 * s + 2 + 2 * v) == (dig(c, s + 2 * v + 1) + 2) % 3 for v in range(v_c))
    (full if pf else partial).append((a, j, s))
print("pinned '+2' form holds for ALL v < v_c=ceil(s/2) on %d/20 charts: %s" % (len(full), full))
print("fails already for some v < v_c on %d/20 charts: %s" % (len(partial), partial))
a, j, s = 1, 5, 3
K = a + 3**s * j; M = 3**60
x = pow(4, K, M); c = (4**a * j % M) * (U % M) % M; Q = pow(c, 2, M) * pow(2 * 4**a, -1, M) % M
v = 1
print("example chart (a,j,s)=(1,5,3): K=%d, position 2s+2+2v=%d: actual digit of 4^K = %d ; pinned form predicts (digit_{s+3}(c)+2) mod 3 = (%d+2) mod 3 = %d"
      % (K, 2 * s + 2 + 2 * v, dig(x, 2 * s + 2 + 2 * v), dig(c, s + 3), (dig(c, s + 3) + 2) % 3))
print("   exact: digit_{s+3}(c)=%d + digit_2(Q)=%d + carry=%d -> %d  (cubic term starts at position %d > %d, so it is not involved)"
      % (dig(c, s + 3), dig(Q, 2), (1 if dig(c, s + 2) + dig(Q, 1) >= 3 else 0),
         (dig(c, s + 3) + dig(Q, 2) + (1 if dig(c, s + 2) + dig(Q, 1) >= 3 else 0)) % 3, 3 * s + 2, 2 * s + 2 + 2 * v))
