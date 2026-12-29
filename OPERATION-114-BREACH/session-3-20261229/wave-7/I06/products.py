"""I06 attack on C01 Theorem G (equal leading gap) and Theorem P (powers n = 2 mod 3).
python3 -I products.py -> products-output.txt
"""
import random

OUT = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I06/products-output.txt", "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    OUT.write(s + "\n")
    print(s)


def quiet_int(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def second_digit_pos(Y):
    """position of the second 1-digit of a quiet unit (>=1), or None."""
    found = 0
    i = 0
    while True:
        d = (Y // 3 ** i) % 3
        if d == 1:
            found += 1
            if found == 2:
                return i
        i += 1
        if 3 ** i > Y and found >= 1:
            return None


# ---------- Theorem G: all pairs of quiet units < 3^10 with equal second-digit position ----------
N = 10
units = []
for mask in range(1, 2 ** N, 2):  # digit 0 = 1
    units.append(sum(3 ** i for i in range(N) if (mask >> i) & 1))
P("quiet units < 3^10:", len(units))
bygap = {}
for u in units:
    g = second_digit_pos(u)
    if g is not None:
        bygap.setdefault(g, []).append(u)
P("units with a second digit, by gap:", {g: len(v) for g, v in sorted(bygap.items())})
pairs = 0
bad_digit = 0
quiet_products = 0
bad_examples = []
for g, L in bygap.items():
    for y in L:
        for z in L:
            pairs += 1
            prod = y * z
            if (prod // 3 ** g) % 3 != 2:
                bad_digit += 1
                if len(bad_examples) < 5:
                    bad_examples.append((y, z, g))
            if quiet_int(prod):
                quiet_products += 1
P("Theorem G: pairs with equal gap:", pairs, " digit g != 2:", bad_digit, " quiet products:", quiet_products, bad_examples)
# 3-adic lifts: multiply each unit by (1 + 3^10 w) and (1 + 3^10 w') with random quiet w, w'
random.seed(7)
viol = 0
tested = 0
gl = sorted(bygap)
for _ in range(50000):
    g = random.choice(gl)
    y = random.choice(bygap[g])
    z = random.choice(bygap[g])
    wy = sum(3 ** (N + i) for i in range(12) if random.getrandbits(1))
    wz = sum(3 ** (N + i) for i in range(12) if random.getrandbits(1))
    yl = (y + 3 ** N * wy) % 3 ** (N + 14)
    zl = (z + 3 ** N * wz) % 3 ** (N + 14)
    tested += 1
    if not (quiet_int(yl) and quiet_int(zl)):
        viol += 1
    if second_digit_pos(yl) != g or second_digit_pos(zl) != g:
        viol += 1
    if ((yl * zl) // 3 ** g) % 3 != 2:
        viol += 1
    # also: no digit 2 below position g in the product
    if not quiet_int((yl * zl) % 3 ** g):
        viol += 1
P("Theorem G lifts (Y + 3^10 w, Z + 3^10 w', quiet w): tested", tested, " violations", viol)

# unequal gaps: does the product have a 2 at position min(g,h)?  (not claimed; census only)
# ---------- Theorem G / S on Y = 4^K, K = 0 mod 3, K <= 2000 ----------
cnt = 0
bad = 0
gaps = {}
loud = 0
for K in range(0, 2001, 3):
    # find g = second digit position of 4^K using modular oracle
    g = None
    p = 1
    while p < 60:
        d = pow(4, K, 3 ** (p + 1)) // 3 ** p % 3
        if d == 2:
            g = -1  # loud below the second digit -> cannot happen for K=0 mod 3? record
            break
        if d == 1:
            g = p
            break
        p += 1
    if g is None or g < 0:
        loud += 1
        continue
    cnt += 1
    gaps[g] = gaps.get(g, 0) + 1
    # digit g of 4^(2K)
    d2 = pow(4, 2 * K, 3 ** (g + 1)) // 3 ** g % 3
    if d2 != 2:
        bad += 1
    # Theorem P: n = 2,5,8,...,23 : digit g of 4^(nK) = n mod 3
    for n in range(2, 24, 3):
        dn = pow(4, n * K, 3 ** (g + 1)) // 3 ** g % 3
        if dn != n % 3:
            bad += 1
P("Y=4^K, K=0 mod 3, K<=2000 (K=0 skipped as Y=1): tested", cnt, " (4^K loud below its 2nd digit:", loud, ") gaps", gaps, " violations:", bad)

# ---------- Theorem P on all quiet Y < 3^13 with Y = 1 mod 9, Y != 1 ----------
N = 13
tested = 0
viol = 0
bs = {}
for mask in range(1, 2 ** N, 2):
    Y = sum(3 ** i for i in range(N) if (mask >> i) & 1)
    if Y % 9 != 1 or Y == 1:
        continue
    b = second_digit_pos(Y)
    bs[b] = bs.get(b, 0) + 1
    for n in (2, 5, 8, 11, 14, 20, 101):
        Yn = pow(Y, n)
        if (Yn // 3 ** b) % 3 != n % 3:
            viol += 1
        if n % 3 == 2 and quiet_int(Yn):
            viol += 1
    tested += 1
P("Theorem P: quiet Y < 3^13, Y=1 mod 9, Y!=1: tested", tested, " b-histogram", bs, " violations:", viol)
# Theorem P without the mod-9 hypothesis: Y = 4 mod 9 (b = 1)
tested = viol = 0
for mask in range(1, 2 ** N, 2):
    Y = sum(3 ** i for i in range(N) if (mask >> i) & 1)
    if Y % 9 != 4:
        continue
    tested += 1
    for n in (2, 5, 8, 14):
        if (pow(Y, n) // 3) % 3 != n % 3:
            viol += 1
P("Theorem P (no mod-9 hyp), Y = 4 mod 9: tested", tested, " violations:", viol)
OUT.close()
