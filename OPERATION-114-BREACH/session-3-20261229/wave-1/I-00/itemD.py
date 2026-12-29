# I-00 audit, item D: walls 4^m quiet iff m in {0,1,4} for m <= WALL_MAX; faces 4^(3v) (v>=1) and 4^(3v+1) (v>=1, v!=4)
# non-quiet for v <= FACE_MAX; records of first2(4^m).  Exact big integers, chunked base-3 scanning.
# Also prints the ternary strings of the small boundary cases needed for item H.
import sys, time
CH = 12
B = 3**CH
first2_tab = bytearray(B)      # index of first digit 2 inside a 12-trit chunk, CH if none
first2_tab[0] = CH
for c in range(1, B):
    lo = c % 3
    if lo == 2:
        f = 0
    else:
        fh = first2_tab[c // 3]
        f = CH if fh >= CH else fh + 1
    first2_tab[c] = f
quiet_chunk = bytes(1 if first2_tab[c] >= CH else 0 for c in range(B))

def first2_pow4(m):
    """first position p with d_p(4^m) = 2, or None if 4^m is quiet (full scan)."""
    x = 1 << (2 * m)
    k = 0
    while x:
        x, c = divmod(x, B)
        f = first2_tab[c]
        if f < CH:
            return k * CH + f
        k += 1
    return None

def digits_lsb(x):
    out = []
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out

WALL_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
FACE_MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20000

t0 = time.time()
# sanity: chunked first2 vs direct digit extraction
import random
random.seed(114)
for _ in range(300):
    x = random.randrange(3**40)
    d = digits_lsb(x)
    f = next((i for i, v in enumerate(d) if v == 2), None)
    g = None
    k = 0
    y = x
    while y:
        y, c = divmod(y, B)
        if first2_tab[c] < CH:
            g = k * CH + first2_tab[c]
            break
        k += 1
    assert f == g
assert first2_pow4(0) is None
for m in range(0, 60):
    d = digits_lsb(4**m)
    f = next((i for i, v in enumerate(d) if v == 2), None)
    assert first2_pow4(m) == f, m
print("sanity: chunked first2 == direct first2 for m = 0..59")

# ---- walls ----
quiet_ms = []
recs = []            # records of first2 over all m in range
best = -1
MMAX = max(WALL_MAX, 3 * FACE_MAX + 1)
first2_all = [None] * (MMAX + 1)
for m in range(0, MMAX + 1):
    f = first2_pow4(m)
    first2_all[m] = f
    if f is None:
        quiet_ms.append(m)
    elif f > best:
        best = f
        recs.append((m, f))
print("WALLS: m = 0..%d : 4^m quiet exactly for m in %s  -> %s (corpus: {0,1,4})" % (MMAX, quiet_ms, "MATCH" if quiet_ms == [0, 1, 4] else "MISMATCH"))

# ---- faces ----
bad0 = [v for v in range(1, FACE_MAX + 1) if first2_all[3 * v] is None]
bad1 = [v for v in range(1, FACE_MAX + 1) if v != 4 and first2_all[3 * v + 1] is None]
print("FACE eps=0: 4^(3v) non-quiet for v = 1..%d : violations %d -> %s" % (FACE_MAX, len(bad0), "MATCH" if not bad0 else "MISMATCH " + str(bad0[:10])))
print("FACE eps=1: 4^(3v+1) non-quiet for v = 1..%d, v != 4 : violations %d -> %s ; (v=4: first2(4^13) = %s, i.e. 4^13 is %s)"
      % (FACE_MAX, len(bad1), "MATCH" if not bad1 else "MISMATCH " + str(bad1[:10]), first2_all[13], "quiet" if first2_all[13] is None else "NON-quiet"))

# ---- records of first2 ----
print("RECORDS of first2(4^m), m = 1..%d (m with first2 > all earlier values):" % MMAX)
for m, f in recs:
    print("   m = %6d (m mod 3 = %d)  first2 = %d" % (m, m % 3, f))
for eps in (0, 1):
    sub = [(first2_all[3 * v + eps], v) for v in range(1, FACE_MAX + 1) if first2_all[3 * v + eps] is not None]
    mx = max(sub)
    print("FACE eps=%d: max first2 over v = 1..%d is %d at v = %d (exponent K = %d)" % (eps, FACE_MAX, mx[0], mx[1], 3 * mx[1] + eps))
    rec = []
    best = -1
    for v in range(1, FACE_MAX + 1):
        f = first2_all[3 * v + eps]
        if f is not None and f > best:
            best = f
            rec.append((v, f))
    print("      face records (v, first2):", rec)
print("t=%.1fs" % (time.time() - t0))

# ---- item H boundary strings ----
def str3(x):
    return "".join(str(d) for d in reversed(digits_lsb(x)))
for K in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14):
    x = 4**K
    d = digits_lsb(x)
    twos = [i for i, v in enumerate(d) if v == 2]
    print("K=%2d 4^K=%d = %s_3 (MSB first)  quiet=%s  positions of 2: %s" % (K, x, str3(x), not twos, twos))
