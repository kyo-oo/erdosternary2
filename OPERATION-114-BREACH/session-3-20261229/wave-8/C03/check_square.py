#!/usr/bin/env python3
"""C03 — independent check of the Lean statements in C03_square.lean (Theorem S, C01).

Digits are computed by repeated divmod (a different algorithm from the Lean definition
d p x = x / 3^p % 3), so this check does not share code with the Lean port.
Run: python3 -I check_square.py   (exact integer arithmetic only)
"""
N = 14
LIM = 3 ** N


def digits(x):
    """Ternary digits, LSB first (independent implementation)."""
    out = []
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out


def dig(x, p):
    ds = digits(x)
    return ds[p] if p < len(ds) else 0


def quiet(x):
    return all(r in (0, 1) for r in digits(x))


# 1. Enumerate all quiet Y < 3^N by their digit vectors.
quiet_Y = []
for mask in range(2 ** N):
    y = 0
    for i in range(N):
        if (mask >> i) & 1:
            y += 3 ** i
    quiet_Y.append(y)
assert len(quiet_Y) == 2 ** N and all(quiet(y) for y in quiet_Y)
assert all(y < LIM for y in quiet_Y)
# every quiet number below 3^N is in the list (brute-force cross-check on a smaller range)
small = [y for y in range(3 ** 9) if quiet(y)]
assert small == [y for y in quiet_Y if y < 3 ** 9], "enumeration mismatch below 3^9"
print(f"[1] quiet Y < 3^{N}: {len(quiet_Y)} (expected {2 ** N}); enumeration cross-checked below 3^9")

# 2. main / main_iff: Quiet(Y*Y) <-> Y = 0 or Y = 3^a.
pows = {3 ** a for a in range(N)} | {0}
sol = [y for y in quiet_Y if quiet(y * y)]
bad_iff = [y for y in quiet_Y if quiet(y * y) != (y in pows)]
print(f"[2] quiet Y < 3^{N} with quiet square: {len(sol)} = {{0}} u {{3^a : a < {N}}}? "
      f"{set(sol) == pows}; violations of the iff: {len(bad_iff)}")
assert set(sol) == pows and not bad_iff

# 3. square_digit_two: Y = 3^a * (1 + 3^b * Z), Z % 3 = 1, quiet  =>  d_{2a+b}(Y^2) = 2.
# For every quiet Y with >= 2 one-digits: a = lowest 1, c = second 1, b = c - a.
cnt = 0
viol = []
b_min = None
for y in quiet_Y:
    ones = [i for i, r in enumerate(digits(y)) if r == 1]
    if len(ones) < 2:
        continue
    a, c = ones[0], ones[1]
    b = c - a
    assert b >= 1, (y, a, c)
    b_min = b if b_min is None else min(b_min, b)
    Z = y // 3 ** c
    assert Z % 3 == 1 and y == 3 ** a * (1 + 3 ** b * Z)
    cnt += 1
    if dig(y * y, 2 * a + b) != 2:
        viol.append(y)
    if quiet(y * y):
        viol.append(("quiet square", y))
print(f"[3] key lemma over quiet Y < 3^{N} with >= 2 one-digits: {cnt} cases, "
      f"digit at 2a+b (= a+c) equal to 2 in all; violations: {len(viol)}; min b = {b_min}")
assert not viol

# 4. square_loud_of_two_ones on random pairs (p < q, d_p = d_q = 1) — same set as [3], by definition.
# Also confirm that for Y = 3^a the digit 2 never occurs (quiet_three_pow_sq).
assert all(quiet(3 ** a * 3 ** a) and dig(3 ** a * 3 ** a, 2 * a) == 1 for a in range(N))
assert all(dig(3 ** a, q) == (1 if q == a else 0) for a in range(N) for q in range(N + 2))
print(f"[4] digits of 3^a (a < {N}) and of 3^a * 3^a as stated (digits_three_pow, quiet_three_pow_sq)")

# 5. loud_square_four_pow: for K >= 1 with 4^K quiet, 4^(K+K) is loud.
quietK = [K for K in range(0, 61) if quiet(4 ** K)]
loudok = all(not quiet(4 ** (K + K)) for K in quietK if K >= 1)
print(f"[5] K <= 60 with 4^K quiet: {quietK}; 4^(K+K) loud for all K >= 1 among them: {loudok}")
assert loudok

# 6. Hypotheses of digit_two_core are not superfluous (counterexamples when dropped).
m, W, T = 0, 1, 1
assert dig(1 + 2 * 3 ** m * W + 3 ** (m + 1) * T, m) == 0          # m = 0 fails
m, W, T = 2, 3, 1
assert dig(1 + 2 * 3 ** m * W + 3 ** (m + 1) * T, m) == 0          # W = 0 mod 3 fails
m, W, T = 2, 5, 1
assert dig(1 + 2 * 3 ** m * W + 3 ** (m + 1) * T, m) == 1          # W = 2 mod 3 fails
# b = 0 in square_digit_two: quietness of 3^a * (1 + Z), Z = 1 mod 3, fails (digit a is 2).
assert not quiet(3 ** 3 * (1 + 4))
print("[6] digit_two_core: hypotheses 1 <= m and W % 3 = 1 both necessary (digit 0 / 1 / 0 when dropped);")
print("    square_digit_two with b = 0: quietness hypothesis fails (digit a = 2), as the Lean proof uses.")

# 7. Lean sanity examples.
assert quiet(4) and dig(16, 1) == 2
assert quiet(12) and dig(144, 3) == 2
assert quiet(13) and dig(169, 1) == 2
assert quiet(9) and quiet(81)
print("[7] Lean examples 4, 12, 13, 9 verified independently.")
print("ALL CHECKS PASSED")
