#!/usr/bin/env python3 -I
# closed-numeral instances of the two cases of the master law at s = 3 (t = 0)
def digit(x, p): return (x // 3**p) % 3
def d_pow(K, p): return pow(4, K, 3**(p + 1)) // 3**p % 3
def c1(): return (4**3 - 1) // 9
def witness(u, s):
    return 2 * u * (4**(3**s) - 1) - (6 * ((c1() * u) % 9) - 27) * 3**s
s = 3
found = {}
for b in range(1, 200):
    E = 3**s * b
    if any(d_pow(E, p) == 2 for p in range(s + 5)): continue
    rows = [d_pow(E, p) for p in range(s + 5)]
    dest = rows[s + 3] == 1 and rows[s + 4] == 1
    div5 = witness(b, s) % 3**(s + 5) == 0
    div4 = witness(b, s) % 3**(s + 4) == 0
    assert div5 == dest and div4 == (rows[s + 3] == 1)
    key = 'DESTROY' if dest else 'NEITHER'
    if key not in found and b % 27 not in (3, 8, 13, 15, 18, 20, 25):
        found[key] = (b, rows, witness(b, s))
for k, v in found.items():
    print(k, 'b =', v[0], 'b%27 =', v[0] % 27, 'rows 0..s+4 =', v[1], 'W =', v[2])
