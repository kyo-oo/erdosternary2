def digs(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3); x //= 3
    return out
bad_a = bad_b = cnt = 0
for P in range(3, 9):
    for K in range(0, 30):
        base = digs(pow(4, K, 3 ** P), P)
        for t in (1, 2, 4):
            cnt += 1
            a = digs(pow(4, K + t * 3 ** (P - 2), 3 ** P), P)
            b = digs(pow(4, K + t * 3 ** (P - 1), 3 ** P), P)
            exp_a = base[:P - 1] + [(base[P - 1] + t) % 3]
            if a != exp_a: bad_a += 1
            if b != base: bad_b += 1
print(f"P=3..8, K=0..29, t in (1,2,4): {cnt} cases")
print(f"  lift by t*3^(P-2): columns 0..P-2 fixed, column P-1 -> +t (mod 3): failures {bad_a}")
print(f"  lift by t*3^(P-1): columns 0..P-1 all fixed: failures {bad_b}")
