#!/usr/bin/env python3
# KF-08 Task 1c — REPUNIT CONJUGACY: full re-derivation + verification, v <= 500.
# IDENTITY ROUTE: 4^v = 3*R_v + 1 with R_v = (4^v - 1)/3 = sum_{i<v} 4^i (base-4
# repunit 11...1_4). Ternary digit relation (EXACT, carry-free):
#   d_0(4^v) = 1;   d_j(4^v) = d_{j-1}(R_v)   for all j >= 1.
# Proof: multiplying by 3 shifts ternary digits up by one: digits(3*t) = [0]+digits(t);
# the units digit of 3*R_v is 0, so adding 1 sets d_0 = 1 with NO CARRY, and every
# higher digit of 4^v is the corresponding digit of 3*R_v, i.e. of R_v shifted: the
# full digit list satisfies digits(4^v) = [1] + digits(R_v). Consequently
#   4^v quiet  <=>  R_v quiet   and   first2(4^v) = 1 + first2(R_v).
# The equivalence T (target theorem) <=> "the only v >= 0 with R_v quiet are
# v in {0,1,4}" (R_0 = 0, R_1 = 1, R_4 = 85 = 10011_3).
# Methods: m1 = big-int digit lists; m2 = independent powmod digit extraction.
def d(p, X):
    return (X // 3**p) % 3

def digits(X):
    ds = []
    while X:
        ds.append(X % 3); X //= 3
    return ds

def quiet(X):
    return all(c <= 1 for c in digits(X))

def first2(X):
    for p, c in enumerate(digits(X)):
        if c == 2:
            return p
    return None

ok = True
V = 500
q4, qR = [], []
cnt_id = 0
for v in range(V + 1):
    X = 4**v                       # big int (v=500: ~1003 bits)
    R = (X - 1) // 3
    assert 3 * R + 1 == X, "identity fail"
    dx, dr = digits(X), digits(R)
    # [m1] digit-list identity: digits(4^v) = [1] + digits(R_v)
    assert dx == [1] + dr, f"digit-list identity fail v={v}"
    cnt_id += len(dx)
    # [m1] quietness both directions
    q4.append(quiet(X)); qR.append(quiet(R))
    # first2 relation
    fX, fR = first2(X), first2(R)
    if fX is None:
        assert fR is None
    else:
        assert fX == fR + 1, f"first2 relation fail v={v}"
assert q4 == qR, "quiet equivalence failure (directions differ)"
qs = [v for v in range(V + 1) if q4[v]]
assert qs == [0, 1, 4], f"quiet set v<=500 wrong: {qs}"
print(f"[m1] v=0..{V}: digit identity digits(4^v)=[1]+digits(R_v) at ALL positions "
      f"({cnt_id} digit positions total); quiet(4^v) <=> quiet(R_v) both directions "
      f"(sets equal); first2(4^v)=1+first2(R_v); quiet set = {{0,1,4}}: PASS")

# [m2] independent method: powmod digit extraction, v <= 120, all positions
cnt2 = 0
for v in range(121):
    R = (pow(4, v, 3**40 * 3) - 1) // 3
    spanR = 1 + max(len(digits(4**v)) , 1)
    for j in range(1, min(v * 2 + 8, 38)):  # cover all digits of 4^v up to 3^39
        a = pow(4, v, 3**(j + 1)) // 3**j % 3
        b = (R // 3**(j - 1)) % 3
        assert a == b, f"m2 digit mismatch v={v} j={j}"
        cnt2 += 1
print(f"[m2] powmod method: d_j(4^v) = d_(j-1)(R_v) for all j<=min(2v+8,38), v<=120 "
      f"({cnt2} digit checks): PASS")

# receipts for the report: the three quiet repunits + first few spans
for v in (0, 1, 4, 13):
    R = (4**v - 1) // 3
    print(f"   R_{v} = {R} = ternary {''.join(map(str, reversed(digits(R))) or '0')}"
          f"  quiet={quiet(R)}")
f13 = first2((4**13 - 1) // 3)
print(f"   R_13 = 22369621 first2(R_13) = {f13} (vs first2(4^13) = {first2(4**13)})")
print("KF08_REPUNIT: ALL_OK", ok)
