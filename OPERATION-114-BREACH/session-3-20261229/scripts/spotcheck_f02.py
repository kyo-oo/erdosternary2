# Command spot-check of seat F02: T3 (classification counts over quiet Y < 3^12) and T11 (N_h(20)).
import itertools, time
def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True
def quiet_add(x, c):  # quiet(x + c) with c in 0..3, x already quiet
    return quiet(x + c)
# T3
cnt = [0, 0, 0, 0]
ys = [y for y in range(3 ** 12) if quiet(y)]
for y in ys:
    q = 4 * y
    for c in range(4):
        if quiet(q + c): cnt[c] += 1
print("T3 quiet Y < 3^12:", len(ys), "counts c=0..3:", cnt, "expected [144? ] claim: F(n+2),F(n+1),0,F(n) = 377,233,0,144")
# T11
t = time.time()
for h in range(1, 7):
    m = 4 ** h
    n = 0
    for w in range(1 << 20):
        # N(w): digits w_i in {0,1}, LSB first
        x = 0; p = 1; ww = w
        for _ in range(20):
            x += (ww & 1) * p; p *= 3; ww >>= 1
        if quiet(m * x): n += 1
    print("T11 N_%d(20) = %d" % (h, n), "elapsed %.0fs" % (time.time() - t), flush=True)
