"""B02 part 1: digit-level transformations of 4^K, K <= 2000. Exact integer arithmetic only."""
import sys

def digs(x):
    """ternary digits, LSB first"""
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out

def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def has2(x):
    return not quiet(x)

KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
P = [4 ** k for k in range(KM + 1)]

# --- target ---
q = [k for k in range(KM + 1) if quiet(P[k])]
print("quiet powers K<=%d:" % KM, q)

# --- doubling: 2*X with digits 2*d_i (valid when X quiet: no carry) ---
bad = 0
for k in range(KM + 1):
    x = P[k]
    dq = digs(2 * x)
    # doubling claim: x quiet  <=>  every digit of 2x is in {0,2}
    ok = all(d in (0, 2) for d in dq)
    if ok != quiet(x):
        bad += 1
print("doubling: mismatches of [x quiet <=> digits(2x) subset {0,2}]:", bad)

# --- complement: c(x) = sum (2-d_i) 3^i over the digit length of x = (3^L - 1) - x ---
bad = 0
for k in range(KM + 1):
    x = P[k]
    L = len(digs(x))
    c = 3 ** L - 1 - x
    ok = all(d in (0, 1) for d in digs(c))
    if ok != quiet(x):
        bad += 1
print("complement (within digit length): mismatches of [x quiet <=> comp quiet]:", bad)

# --- x+1 and x-1 ---
badp = badm = 0
for k in range(KM + 1):
    x = P[k]
    L = len(digs(x))
    for y, which in ((x + 1, 'p'), (x - 1, 'm')):
        ok = all(d in (0, 1, 2) and True for d in digs(y))
        # quiet(x) <=> ? we just record quiet(x+1), quiet(x-1) vs quiet(x)
    if quiet(x + 1) and not quiet(x):
        badp += 1
    if quiet(x - 1) and not quiet(x):
        badm += 1
print("quiet(x+1) but not quiet(x):", badp, " quiet(x-1) but not quiet(x):", badm)
print("quiet(x+1)&quiet(x):", sum(1 for k in range(KM + 1) if quiet(P[k] + 1) and quiet(P[k])),
      " quiet(x-1)&quiet(x):", sum(1 for k in range(KM + 1) if k > 0 and quiet(P[k] - 1) and quiet(P[k])))
print("quiet(x+1) for quiet x, list:", [k for k in range(KM + 1) if quiet(P[k] + 1)])
print("quiet(x-1) list:", [k for k in range(1, KM + 1) if quiet(P[k] - 1)])
