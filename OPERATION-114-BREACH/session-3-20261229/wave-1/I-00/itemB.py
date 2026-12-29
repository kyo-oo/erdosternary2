# I-00 audit, item B: LTE v_3(4^n - 1) = 1 + v_3(n) for 1 <= n <= 200000 (two methods),
# and ord_{3^(t+1)}(4) = 3^t for t <= 12 (brute force where affordable + dividing logic).
import time

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v

t0 = time.time()
# Method 1: exact big integers, n <= 5000
bad1 = 0
for n in range(1, 5001):
    if v3(4**n - 1) != 1 + v3(n):
        bad1 += 1
print("M1 exact 4^n-1, n=1..5000 : mismatches", bad1, "(%d values)" % 5000, "t=%.1fs" % (time.time() - t0))

# Method 2: modular, n = 1..200000. 4^n mod 3^(w+4) where w = v_3(n); v_3(x-1) exact since < w+4 if law holds.
t0 = time.time()
bad2 = 0
cnt = 0
for n in range(1, 200001):
    w = v3(n)
    k = w + 4
    x = pow(4, n, 3**k) - 1
    if x == 0:
        bad2 += 1
        continue
    if v3(x) != 1 + w:
        bad2 += 1
    cnt += 1
print("M2 modular, n=1..200000 : mismatches", bad2, "checked", cnt, "t=%.1fs" % (time.time() - t0))

# Orders of 4 mod 3^(t+1): brute-force iteration for t <= 8, dividing logic for t <= 20
for t in range(0, 9):
    mod = 3**(t + 1)
    x = 4 % mod
    o = 1
    while x != 1:
        x = x * 4 % mod
        o += 1
    print("t=%d ord brute = %d  3^t = %d  %s" % (t, o, 3**t, "MATCH" if o == 3**t else "MISMATCH"))
bad = 0
for t in range(0, 21):
    mod = 3**(t + 1)
    a = pow(4, 3**t, mod)
    b = pow(4, 3**(t - 1), mod) if t >= 1 else None
    ok = (a == 1) and (t == 0 or b != 1)
    if not ok:
        bad += 1
print("ord check via 4^(3^t)=1 and 4^(3^(t-1))!=1, t=0..20 : mismatches", bad)
