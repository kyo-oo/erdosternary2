#!/usr/bin/env python3
"""Side check: integers y = 1 mod 3, 4 <= y <= YMAX, with log(y)/3 in E (digits 0/1 in N digits)."""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/D-01')
import core
YMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
N = 30; M = 3 ** (N + 1)
inv = {k: pow(k, -1, M) for k in range(1, 2 * N + 3) if k % 3}
def log_over_3(y):
    z = (y - 1) % M
    s, zk = 0, 1
    for k in range(1, 2 * N + 3):
        zk = zk * z % M
        e, kp = 0, k
        while kp % 3 == 0: e += 1; kp //= 3
        if k - e < N + 1:
            t = zk // 3 ** e * inv[kp] % M
            s = (s + t) if k % 2 else (s - t)
    return (s % M) // 3
found = []
for y in range(4, YMAX + 1):
    if y % 3 != 1: continue
    c = log_over_3(y)
    if all((c // 3 ** p) % 3 < 2 for p in range(N)):
        found.append((y, 'power of 4' if (lambda v: v & (v - 1) == 0 and v.bit_length() % 2 == 1)(y) else 'NOT a power of 4'))
print(f"integers y=1 mod 3, y<= {YMAX}, with log(y)/3 having 30 digits in {{0,1}}: {len(found)}")
for f in found: print("  ", f)
