#!/usr/bin/env python3
"""G01: forbidden-remainder theorem (position determined by the class) and a quantitative look at the
monolith's Cardinal Postulate II.  Exact integer arithmetic."""
def v2(n):
    return 0 if n == 0 else (n & -n).bit_length() - 1
def digs(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3); x //= 3
    return out
def first2(K, limit):
    d = digs(pow(4, K, 3 ** limit), limit)
    return d.index(2) if 2 in d else None

# ------------------------------------------------ (h) forbidden-remainder theorem with its own position
print("== (h) survivors mod 3^(P-1) number 2^(P-1); a killed class rho has first 2 at a position depending only on rho ==")
for P in range(2, 10):
    M = 3 ** (P - 1)
    surv = [r for r in range(M) if first2(r, P) is None or first2(r, P) >= P]
    pos = {}
    ok = True
    for r in range(M):
        p = first2(r, P)
        if p is not None and p < P:
            pos[r] = p
            # same class, different K: K = r + t*3^(P-1), t = 0..4  -> same position
            for t in range(1, 5):
                if first2(r + t * M, P) != p: ok = False
    hist = {}
    for p in pos.values(): hist[p] = hist.get(p, 0) + 1
    print(f"  P={P}: survivors {len(surv)} (want {2**(P-1)});  killed classes {len(pos)};  position depends only on class: {ok};  "
          f"histogram (position: #classes) {dict(sorted(hist.items()))}")

# ------------------------------------------------ (i) Postulate II: smallest quiet n = 1 mod 3 with v2(n) = a
print("\n== (i) smallest quiet n = 1 (mod 3) with v2(n) = a, its ternary length L, versus Postulate II bound n >= 3^(a-3) ==")
best = {}
Lmax = 18                                   # 2^17 numbers at the top level; enough for a <= 14
def rec(i, L, n):
    if i == L:
        a = v2(n)
        if a not in best: best[a] = n
        return
    rec(i + 1, L, n)
    if i >= 1: rec(i + 1, L, n + 3 ** i)
for L in range(1, Lmax + 1):
    rec(1, L, 1)                             # digit 0 = 1, so n = 1 mod 3
for a in sorted(best):
    n = best[a]; L = 0; m = n
    while m: m //= 3; L += 1
    bound = 3 ** (a - 3) if a >= 3 else 0
    print(f"  a={a:2d}: least n = {n}, L = {L} ternary digits,  n = {''.join(map(str, reversed(digs(n, L))))}_3,  "
          f"n >= 3^(a-3) = {bound}: {n >= bound};  n / 3^(a-3) ~ {n / bound if bound else float('inf'):.3g}")
