#!/usr/bin/env python3
"""G01 cross-world checks: what the 2-adic ('cardinal') world can and cannot see.
Exact integer arithmetic throughout."""
def v2(n):
    n = abs(n); return 0 if n == 0 else (n & -n).bit_length() - 1
def v3(n):
    n = abs(n); e = 0
    while n % 3 == 0: n //= 3; e += 1
    return e
def digs(x, b, n):
    out = []
    for _ in range(n):
        out.append(x % b); x //= b
    return out
def ndig(x, b):
    n = 0
    while x: x //= b; n += 1
    return n
def first2(K, limit):
    d = digs(pow(4, K, 3 ** limit), 3, limit)
    return d.index(2) if 2 in d else None
def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

# ------------------------------------------------ (a) d(j) is a truncated 3-adic reciprocal of a power of 2
print("== (a) d(j) = 3^(2^j) - (2^(j+2))^(-1) mod 3^(2^j) ; ternary expansion of -1/2^(j+2) is purely periodic, period 2^j ==")
for j in range(1, 10):
    N = 2 ** j
    d = (3 ** N - 1) // 2 ** (j + 2)
    inv = pow(2 ** (j + 2), -1, 3 ** N)
    inv2 = pow(2 ** (j + 2), -1, 3 ** (2 * N))          # one more period
    x = (3 ** (2 * N) - inv2) % 3 ** (2 * N)            # = -1/2^(j+2) mod 3^(2N)
    dg = digs(x, 3, 2 * N)
    per = dg[:N] == dg[N:2 * N]
    print(f"  j={j}: d(j)=3^N-inv: {d == 3**N - inv};  ternary digits of d(j) = {ndig(d,3)} <= period 2^j = {N}: {ndig(d,3) <= N};  "
          f"expansion of -1/2^(j+2) periodic with period {N}: {per};  first 2 in d(j) at position {dg.index(2) if 2 in dg[:ndig(d,3)] else None}")

print("\n== (b) Postulate I of the monolith (d(j) has a ternary digit 2, j>=2): first position, j = 1..16 ==")
res = []
for j in range(1, 17):
    N = 2 ** j
    inv = pow(2 ** (j + 2), -1, 3 ** N)
    dg = digs((3 ** N - inv) % 3 ** N, 3, N)   # low N digits of d(j); d(j) < 3^N
    pos = dg.index(2) if 2 in dg else None
    res.append((j, pos))
print("  (j, first 2 position):", res)
print("  even j -> position 0 (d(j) = -(-1)^j = 2 mod 3); odd j -> low two digits in {1,0},{1,1}")

# ------------------------------------------------ (c) the symmetric statement for the Navigation constants
print("\n== (c) c_s = 2^(2*3^s) - (3^(s+1))^(-1) mod 2^(2*3^s) ; binary expansion of -1/3^(s+1) purely periodic, period 2*3^s ==")
for s in range(0, 6):
    N = 2 * 3 ** s
    c = (4 ** (3 ** s) - 1) // 3 ** (s + 1)
    inv = pow(3 ** (s + 1), -1, 2 ** N)
    inv2 = pow(3 ** (s + 1), -1, 2 ** (2 * N))
    dg = digs((2 ** (2 * N) - inv2) % 2 ** (2 * N), 2, 2 * N)
    print(f"  s={s}: c_s = 2^N - inv: {c == 2**N - inv};  binary digits of c_s = {ndig(c,2)} <= period {N}: {ndig(c,2) <= N};  periodic: {dg[:N] == dg[N:]}")

# ------------------------------------------------ (d) blindness of the cardinal world
print("\n== (d) blindness: 4^K mod 2^N = 0 for all K with 2K >= N ==")
bad = cnt = 0
for N in range(1, 41):
    for K in range((N + 1) // 2, 61):
        cnt += 1
        if pow(4, K, 2 ** N) != 0: bad += 1
print(f"  N=1..40, ceil(N/2)<=K<=60: {cnt} cases, failures {bad}")
f2 = {}
for K in range(5, 101):
    p = first2(K, 80)
    f2.setdefault(p, []).append(K)
print(f"  first2(4^K) for K=5..100 takes values {sorted(f2)}  (all these K share the cardinal value 0 mod 2^40)")

# ------------------------------------------------ (e) surgery counterexample
print("\n== (e) cardinal surgery preserving the roof: X = 4^K mod 2^N, same number of ternary digits ==")
for K, N in ((10, 10), (20, 24), (30, 40)):       # N <= 2K so that 4^K = 0 mod 2^N; ranges kept to ~10^5 candidates
    X = 4 ** K; L = ndig(X, 3)
    ys = range((3 ** (L - 1) + 2 ** N - 1) // 2 ** N, (3 ** L + 2 ** N - 1) // 2 ** N)
    q = [2 ** N * y for y in ys if quiet(2 ** N * y)]
    h1 = [2 ** N * y for y in ys if digs(2 ** N * y, 3, 2)[1] == 2]
    print(f"  K={K}, N={N}: 4^K={X} has {L} ternary digits, first 2 at {first2(K, L)}, 4^K mod 2^N = {X % 2**N};  "
          f"quiet X' = 4^K mod 2^N with {L} digits: {len(q)} (least {q[0] if q else None} = {''.join(map(str, reversed(digs(q[0],3,L)))) if q else None}_3);  "
          f"X'' with digit 1 equal to 2: {len(h1)} (least {h1[0] if h1 else None})")

# ------------------------------------------------ (f) 6^j world is the 3^j world with a zero appended
print("\n== (f) 4^K mod 6^j is determined by 4^K mod 3^j once 2K >= j ==")
bad = cnt = 0
for j in range(1, 9):
    for K in range((j + 1) // 2, 41):
        cnt += 1
        r = pow(4, K, 6 ** j)
        if r % 2 ** j != 0 or r % 3 ** j != pow(4, K, 3 ** j): bad += 1
print(f"  j=1..8, ceil(j/2)<=K<=40: {cnt} cases, failures {bad}")

# ------------------------------------------------ (g) Postulate II of the monolith (finite range)
print("\n== (g) Postulate II: quiet n = 1 mod 3  =>  v2(n) <= log_3(n) + 3, i.e. 3^(v2(n)-3) <= n when v2(n) >= 3 ==")
viol = []; worst = (0, 0); hi = []
LIM = 3 ** 13
for n in range(1, LIM, 3):          # n = 1 mod 3
    if quiet(n):
        a = v2(n)
        if a >= 3 and 3 ** (a - 3) > n: viol.append(n)
        if a - 3 >= 0 and 3 ** (a - 3) <= n and n < 3 ** (a - 2): hi.append((n, a))   # the tight window 3^(a-3) <= n < 3^(a-2)
print(f"  n < 3^{13}: quiet, n=1 mod 3, violating Postulate II: {len(viol)}")
print(f"  tight cases (3^(v2-3) <= n < 3^(v2-2)): {hi[:12]}{' ...' if len(hi) > 12 else ''}  total {len(hi)}")
print(f"  consequence for powers of 4: quiet 4^K => 2K <= 2K log_3 2 + 3 => K <= 4; 4^4 = 256 = {''.join(map(str, reversed(digs(256,3,6))))}_3 is quiet, v2=8, 3^5=243<=256<729")
