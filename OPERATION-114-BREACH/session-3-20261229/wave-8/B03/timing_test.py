import time
def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v
t = time.time()
for L in (1, 5, 12, 39):
    m = min(sum(v3(x + t) for t in range(L)) for x in range(243))
    print("L", L, "minSum", m, round(time.time() - t, 3))
