#!/usr/bin/env python3
"""A21 supplement — forensics: quadratic failures k=11,12 + sup-drop m's structure."""
PR = 80; M = 3 ** PR
LA = PR - 1
A4 = pow(4, 3 ** LA, 3 ** (LA + 1 + PR)); uA = ((A4 - 1) // 3 ** (LA + 1)) % M
V = {c: pow(4, c, M) * uA % M for c in (0, 1, 4)}
def rho(c, j):
    X = j * V[c] % M; i = 0
    while X:
        if X % 3 == 2: return i
        X //= 3; i += 1
    return PR
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def drop_exact(m):
    X = 1 << (2 * m); i = 0
    while X:
        if X % 3 == 2: return i
        X //= 3; i += 1
    return -1
def dig(m, rows):
    X = pow(4, m, 3 ** (max(rows) + 2)); return {r: (X // 3 ** r) % 3 for r in rows}

for k in (11, 12):
    m = 7 * 3 ** k; d = drop_exact(m)
    print(f"k={k} m=7*3^{k}={m}: drop={d} (2k+2={2*k+2}), digits rows {2*k+2}..{d+1}:",
          dig(m, range(2 * k + 2, d + 2)))
for m in (567, 1668, 12729, 46623, 47979, 33949, 31347):
    km = max(v3(m), v3(m - 1), v3(m - 4))
    c = 0 if m % 3 == 0 else 1
    k = v3(m - c); j = (m - c) // 3 ** k
    print(f"m={m}: k(m)={km} c*={c} j={j} rho(c*,j)={rho(c,j)} drop={drop_exact(m)} "
          f"k+1+rho={k + 1 + rho(c, j)}")
