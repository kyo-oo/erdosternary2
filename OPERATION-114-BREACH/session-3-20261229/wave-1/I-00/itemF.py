# I-00 audit, item F: Theorems I/II of the 3-adic spine and the "pinned general form".
# Setup: a >= 0, j >= 1, 3∤j, s >= 1, 4^a < 3^(s+1), K = a + 3^s j, c = 4^a j u* (u* = log(4)/3 in Z_3).
#   (I)  d_{s+1+i}(4^K) = digit_i(c) for 0 <= i <= s
#   (II) d_{2s+2}(4^K) = (digit_{s+1}(c) + 2) mod 3
#   (PF) pinned general form: d_{2(s+v)+2}(4^K) = (digit_{s+2v+1}(c) + 2) mod 3 for v >= 0  -- range of v determined here.
# Derivation used for the explanation: 4^K = 4^a exp(3^(s+1) j u*) = 4^a + 3^(s+1) c + 3^(2s+2) Q + 3^(3s+2) C + ..., with
#   Q = c^2/(2*4^a) (unit), cubic term 3^(3s+2) * c^3/(2*4^(2a)) (valuation exactly 3s+2); quartic term has valuation 4s+3.
import sys, time

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v
def ustar_series(N):
    M = 3**N
    acc = 0
    k = 1
    while True:
        v = v3(k)
        e = k - 1 - v
        if e >= N:
            break
        term = (3**e) * pow(k // 3**v, -1, M) % M
        acc = (acc + (term if k % 2 else -term)) % M
        k += 1
    return acc
def dig(x, i):
    return (x // 3**i) % 3

N = 400
U = ustar_series(N)
charts = [(0, 1, 1), (0, 2, 1), (0, 132936106, 1), (1, 1, 2), (1, 5, 3), (2, 1, 3), (2, 7, 4), (3, 1, 4), (3, 4, 5),
          (4, 1, 5), (4, 1, 6), (5, 2, 6), (6, 1, 7), (7, 1, 8), (8, 1, 10), (10, 1, 12), (12, 5, 15), (15, 7, 18),
          (25, 11, 31), (50, 101, 63)]
t0 = time.time()
I_ok = II_ok = pf0_ok = 0
tot_I = 0
print("%-18s %-6s %-6s %-6s %-10s %-10s %s" % ("(a,j,s)", "Thm I", "Thm II", "PF v=0", "PF holds v in", "cubic val", "first PF failure / v_c=ceil(s/2)"))
for (a, j, s) in charts:
    assert 4**a < 3**(s + 1) and j % 3 and j >= 1 and s >= 1
    K = a + 3**s * j
    Nn = 2 * s + 2 + 2 * (s + 6) + 10
    M = 3**(Nn + 1)
    x = pow(4, K, M)                     # 4^K mod 3^(Nn+1)
    c = (4**a * j % M) * (U % M) % M
    Q = pow(c, 2, M) * pow(2 * 4**a, -1, M) % M
    # Theorem I
    okI = all(dig(x, s + 1 + i) == dig(c, i) for i in range(0, s + 1))
    tot_I += s + 1
    # Theorem II
    okII = dig(x, 2 * s + 2) == (dig(c, s + 1) + 2) % 3
    # pinned general form
    VMAX = s + 6
    pf = [dig(x, 2 * s + 2 + 2 * v) == (dig(c, s + 2 * v + 1) + 2) % 3 for v in range(0, VMAX + 1)]
    first_fail = next((v for v, ok in enumerate(pf) if not ok), None)
    v_c = (s + 1) // 2                     # smallest v with 2s+2+2v >= 3s+2  <=>  2v >= s
    # structural check of the decomposition: remainder after linear+quadratic has valuation exactly 3s+2
    R = (x - 4**a - 3**(s + 1) * c - 3**(2 * s + 2) * Q) % M
    val = v3(R) if R else None
    Cc = pow(c, 3, M) * pow(2 * 4**(2 * a), -1, M) % M      # 4^a X^3/6 = 3^(3s+2) c^3/(2*4^(2a))
    cub_ok = (val == 3 * s + 2) and ((R // 3**(3 * s + 2)) - Cc) % 3**(s + 1) == 0
    I_ok += okI; II_ok += okII; pf0_ok += pf[0]
    # classify first failure
    if first_fail is None:
        cls = "none up to v=%d" % VMAX
    elif first_fail < v_c:
        cls = "v=%d < v_c=%d (quadratic digit/carry, NOT cubic)" % (first_fail, v_c)
    else:
        cls = "v=%d >= v_c=%d" % (first_fail, v_c)
    holds = [v for v, ok in enumerate(pf) if ok]
    print("%-18s %-6s %-6s %-6s %-10s %-10s %s" % ("(%d,%d,%d)" % (a, j, s), "ok" if okI else "FAIL", "ok" if okII else "FAIL",
          "ok" if pf[0] else "FAIL", holds, "%d%s" % (val, "" if cub_ok else "(coeff?)"), cls))
print("Theorem I: %d/%d charts ok (%d digit assertions) -> %s" % (I_ok, len(charts), tot_I, "MATCH" if I_ok == len(charts) else "MISMATCH"))
print("Theorem II: %d/%d charts ok -> %s" % (II_ok, len(charts), "MATCH" if II_ok == len(charts) else "MISMATCH"))
print("Pinned form at v=0 (= Theorem II): %d/%d" % (pf0_ok, len(charts)))
print("t=%.1fs" % (time.time() - t0))

# Bonus: Theorem III witness K = 398808318 (a=0, s=1, j=132936106): 'linear fires at row 4, first physical 2 at row 24'
K = 398808318
assert K == 3 * 132936106
x = pow(4, K, 3**40)
c = (132936106 * U) % 3**40
first2 = next(p for p in range(40) if dig(x, p) == 2)
print("Witness K=398808318: first physical 2 of 4^K at position", first2, "(corpus: row 24);",
      "digits of c at 0..6:", [dig(c, i) for i in range(7)], "; digits of 4^K at 2..8:", [dig(x, p) for p in range(2, 9)])
