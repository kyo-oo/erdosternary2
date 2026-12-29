#!/usr/bin/env python3
"""Command's independent spot-check of the three most consequential audit mismatches (seat I-00)."""
import sys


def d(p, x):
    return x // 3**p % 3


def quiet_mod(k, x):
    return all(d(p, x) != 2 for p in range(k))


def quiet(x):
    return quiet_mod(x.bit_length() // 2 + 2, x)  # 3^k > x once k exceeds this


def ustar_mod(N):
    M = 3 ** (N + 1)
    log4, k = 0, 1
    while True:
        e, kp = 0, k
        while kp % 3 == 0:
            e, kp = e + 1, kp // 3
        if k - e >= N + 1:
            break
        t = pow(3, k - e, M) * pow(kp, -1, M) % M
        log4 = (log4 + t) if k % 2 else (log4 - t)
        k += 1
    return log4 % M // 3


print("== Mismatch 4: adjacency count nb(m) = #{e mod 3^m : 4^e, 4^(e+1) both quiet mod 3^(m+1)} ==")
vals = []
for m in range(0, 8):
    per = 3 ** m
    n = sum(1 for e in range(per) if quiet_mod(m + 1, pow(4, e, 3 ** (m + 1))) and quiet_mod(m + 1, pow(4, e + 1, 3 ** (m + 1))))
    vals.append(n)
fib = [1, 1]
while len(fib) < 9:
    fib.append(fib[-1] + fib[-2])
print("computed nb(m), m=0..7 :", vals)
print("claimed F_{m+1}          :", fib[:8])
print("2^(m-1) (m>=1)           :", [1] + [2 ** (m - 1) for m in range(1, 8)])
print("Fibonacci claim holds    :", vals == fib[:8], "| power-of-two law holds:", vals == [1] + [2 ** (m - 1) for m in range(1, 8)])

print("\n== Mismatch 3: pinned general form d_{2(s+v)+2} = (L_{s+2v+1} + 2) mod 3 ==")
U = ustar_mod(80)
ok = {0: [0, 0], 1: [0, 0], 2: [0, 0]}
for s in range(1, 6):
    for a in range(0, 10):
        if 4 ** a >= 3 ** (s + 1):
            break
        for j in range(1, 60, 3):          # 3 !| j
            K = a + 3 ** s * j
            c = 4 ** a * j * U % 3 ** 60
            for v in (0, 1, 2):
                pos = 2 * (s + v) + 2
                if pos >= 56:
                    continue
                phys = d(pos, pow(4, K, 3 ** (pos + 1)))
                pred = (d(s + 2 * v + 1, c) + 2) % 3
                ok[v][0 if phys == pred else 1] += 1
for v in (0, 1, 2):
    h, f = ok[v]
    print(f"v={v}: holds {h}, fails {f}")

print("\n== Mismatch 2: threshold law for a QUIET core (c = 28) ==")
c = 28
face = c ** 3
digits = []
x = face
while x:
    digits.append(x % 3)
    x //= 3
M = max(i for i, g in enumerate(digits) if g)          # span: top nonzero column
print(f"28^3 = {face}; ternary LSB-first {digits}; quiet: {quiet(face)}; span M = {M}; claimed clean threshold T = M+1 = {M + 1}")
for j in range(1, 14):
    q = (c * (3 ** j + 1)) ** 3
    print(f"  j={j:2d} (>= {j >= M + 1}): quiet={quiet(q)}")
