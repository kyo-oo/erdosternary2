#!/usr/bin/env python3
# KB-01 spot re-verification (independent second methods for the deepest near-misses
# and the order claim t=13..15 full brute force).
import sys

def dpow(p, e):
    m = 3 ** (p + 1)
    return (pow(4, e, m) // 3 ** p) % 3

def quiet_mod_pow(e, t):
    # first t ternary digits of 4^e all in {0,1}, via 3-arg pow (independent of big-int division chain)
    r = pow(4, e, 3 ** t)
    for _ in range(t):
        if r % 3 == 2: return False
        r //= 3
    return True

fails = []
def check(name, ok):
    if not ok: fails.append(name)
    print(('[PASS] ' if ok else '[FAIL] ') + name)

# deep near-misses: death level d means: quiet through digit d+1, digit d+2 = 2  (death = first2-1)
cases = [
    # (label, e, death level claimed)
    ("r=1 deepest: v=3297, e=9892, death 20  (quiet mod 3^21, d_21(4^9892)=2)", 9892, 20),
    ("r=1 second:  v=4134, e=12403, death 19 (quiet mod 3^20, d_20=2)", 12403, 19),
    ("r=0 deepest: m=4243, e=12729, death 26 (quiet mod 3^27, d_27=2)", 12729, 26),
    ("r=0 second:  m=189,  e=567,  death 20 (quiet mod 3^21, d_21=2)", 567, 20),
    ("v=28 kill:   e=85, death 4 (quiet mod 3^6, d_6(4^85)... first2=5)", 85, 4),
    ("ext deepest: v=8829, e=26488, death 16 (quiet mod 3^17, d_17=2)", 26488, 16),
]
for label, e, d in cases:
    ok = quiet_mod_pow(e, d + 1) and dpow(d + 2 - 1, e) == 2 and quiet_mod_pow(e, d + 2) is False
    # careful: death d ⟺ quiet through digit d+1 ⟺ quiet mod 3^(d+2); and first2 = d+1... first2 = d+1
    # means: digit (d+1) is 2 and all digits < d+1 are 0/1 ⟺ quiet mod 3^(d+1) and d_{d+1} = 2.
    ok = quiet_mod_pow(e, d + 1) and dpow(d + 1, e) == 2 and (d == 0 or quiet_mod_pow(e, d))
    check(label, ok)

# full brute force order for t = 13, 14, 15
for t in (13, 14, 15):
    m = 3 ** t
    k = 1
    while pow(4, k, m) != 1:
        k += 1
    check(f"ord_{{3^{t}}}(4) = {k} (full brute force, expect {3**(t-1)} = 3^{t-1})", k == 3 ** (t - 1))

# third method for balanced cycles at p=12: multiplication-chain count of d_12 over v < 3^12
p = 12; L = 3 ** p; M = 3 ** (p + 1)
cnt = [0, 0, 0]
r = 1
for v in range(L):
    cnt[(r // 3 ** p) % 3] += 1
    r = r * 4 % M
check(f"balanced cycle p=12 via multiplication chain: counts {cnt} (expect {L//3} each)",
      cnt == [L // 3] * 3)

# second method for digit-bijection at p=12 (chain, independent of 3-arg pow)
vals = set(); r = 1
for v in range(L):
    vals.add((r - 1) // 3)
    r = r * 4 % M
check(f"digit-bijection p=12 via multiplication chain: |{{(4^v-1)/3 mod 3^12}}| = {len(vals)} (expect {L})",
      len(vals) == L)

print()
print("RESULT:", "ALL SPOT CHECKS PASS" if not fails else "FAILURES: " + str(fails))
sys.exit(0 if not fails else 1)
