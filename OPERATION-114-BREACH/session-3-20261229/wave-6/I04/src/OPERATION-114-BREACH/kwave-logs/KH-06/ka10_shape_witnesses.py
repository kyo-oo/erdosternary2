#!/usr/bin/env python3
"""KH-06 harvest: extract the S(X)-shape witnesses KA-10's crashed run censused.
S(X) = {j in 1..14 : 4^j | X, X/4^j quiet}, over all quiet X <= 3^18.
KA-10's assertion expected shapes <= {(1,), (3,4)} and FAILED; we record the
witnesses for every shape (esp. (8,), (7,), (3,), and the full chain (1..14))."""
import sys
LIM = 3 ** 18
JMAX = 14

def quiet(X):
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True

# enumerate quiet X < 3^18 via masks (2^18 masks)
POW3 = [3 ** i for i in range(19)]
low = [0] * (1 << 9)
for i in range(1, 1 << 9):
    b = (i & -i).bit_length() - 1
    low[i] = low[i & (i - 1)] + POW3[b]
shape_examples = {}
tally = {}
for hi in range(1 << 9):
    base = low[hi] << 9 if False else sum(POW3[9 + b] for b in range(9) if (hi >> b) & 1)
    for lo in range(1 << 9):
        X = base + low[lo]
        if X == 0 or X >= LIM:
            continue
        S = []
        for j in range(1, JMAX + 1):
            if X % (4 ** j) == 0 and quiet(X // 4 ** j):
                S.append(j)
        key = tuple(S)
        tally[key] = tally.get(key, 0) + 1
        if key and key not in shape_examples:
            shape_examples[key] = X
print("tally:", {str(k): v for k, v in sorted(tally.items(), key=lambda kv: -kv[1])})
print("witnesses (smallest X per nonzero shape):")
for k in sorted(shape_examples, key=lambda k: (len(k), k)):
    X = shape_examples[k]
    print(f"  S={k}: X={X} (X/4^{k[-1]}={X // 4**k[-1]})")
