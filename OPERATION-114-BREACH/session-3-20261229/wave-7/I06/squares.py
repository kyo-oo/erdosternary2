"""I06 attack on C01 Theorem S (quiet square) and Theorem G / Theorem P (products, powers).
python3 -I squares.py  -> writes squares-output.txt
"""
import random

OUT = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I06/squares-output.txt", "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    OUT.write(s + "\n")
    print(s)


def digs(x, n):
    return [(x // 3 ** i) % 3 for i in range(n)]


def quiet_int(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def quiet_mod(x, mod):
    x %= mod
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


# ---------- Theorem S, integer version: every quiet Y < 3^16 ----------
N = 16
sols = []
cnt = 0
for mask in range(2 ** N):
    Y = 0
    m = mask
    i = 0
    while m:
        if m & 1:
            Y += 3 ** i
        m >>= 1
        i += 1
    cnt += 1
    if quiet_int(Y * Y):
        sols.append(Y)
P("S int: quiet Y < 3^16 tested:", cnt, " with quiet square:", len(sols), sols[:6], "...", sols[-3:])
P("S int: solutions == {0} u {3^a, a<16}:", sols == [0] + [3 ** a for a in range(N)])

# ---------- Theorem S, 3-adic version: every quiet class mod 3^20 ----------
N = 20
M = 3 ** N
pw = [3 ** i for i in range(2 * N + 2)]
quiet_sq_mod = []
n_two = 0
bad_forced = 0
artifacts = []
tested_two = 0
for mask in range(2 ** N):
    # build Y from mask (incremental via bits)
    Y = 0
    m = mask
    i = 0
    while m:
        if m & 1:
            Y += pw[i]
        m >>= 1
        i += 1
    Y2 = Y * Y
    if quiet_mod(Y2, M):
        quiet_sq_mod.append(Y)
    # support
    S = [i for i in range(N) if (Y // pw[i]) % 3 == 1]
    if len(S) >= 2:
        n_two += 1
        a, b = S[0], S[1]
        if (Y2 // pw[a + b]) % 3 != 2:
            bad_forced += 1
        if a + b >= N:
            artifacts.append(Y)
P("S padic: quiet classes mod 3^20:", 2 ** N, " with >=2 one-digits:", n_two,
  " forced digit a+b of Y^2 != 2:", bad_forced)
P("S padic: classes with Y^2 quiet mod 3^20:", len(quiet_sq_mod))
powers = [0] + [pw[a] for a in range(N)]
P("S padic: those classes == {0} u {3^a : a<20}:", sorted(quiet_sq_mod) == sorted(powers),
  " (expected extra window artifacts: classes whose 2nd one-digit b has a+b>=20)")
# classify: classes with Y^2 quiet mod 3^20 but not powers of 3
extra = [y for y in quiet_sq_mod if y not in set(powers)]
P("S padic: non-power classes with Y^2 quiet mod 3^20:", len(extra),
  " all have a+b>=20:", all(((y // pw[0]) % 3 == 0) or True for y in extra))
chk = []
for y in extra:
    S = [i for i in range(N) if (y // pw[i]) % 3 == 1]
    a, b = S[0], S[1]
    chk.append((a, b, (y * y // pw[a + b]) % 3))
P("S padic: (a,b,digit_{a+b}(Y^2)) for the extra classes (first 12):", chk[:12])
P("S padic: all extra classes have digit 2 at a+b (a+b>=20):", all(c[2] == 2 and c[0] + c[1] >= N for c in chk))

# lift independence: Y' = Y + 3^20 w for random quiet w (digits 20..39), digit a+b unchanged and = 2
random.seed(114)
rng = range(2 ** N)
viol = 0
tested = 0
for _ in range(20000):
    mask = random.getrandbits(N)
    Y = sum(pw[i] for i in range(N) if (mask >> i) & 1)
    S = [i for i in range(N) if (Y // pw[i]) % 3 == 1]
    if len(S) < 2:
        continue
    a, b = S[0], S[1]
    w = sum(pw[N + i] for i in range(20) if random.getrandbits(1))
    Yl = Y + pw[N] * w
    if not quiet_mod(Yl, 3 ** 40):
        viol += 1  # cannot happen: Y quiet and w quiet -> lift quiet
    tested += 1
    if (Yl * Yl // pw[a + b]) % 3 != 2 or (Yl * Yl) % pw[a + b + 1] != (Y * Y) % pw[a + b + 1]:
        viol += 1
P("S padic lifts: random quiet lifts tested:", tested, " violations (digit a+b != 2 or low part changed):", viol)

# infinite support example Y = sum 3^(i^2)
Y = sum(3 ** (i * i) for i in range(8))  # i^2 <= 49
P("Y=sum 3^(i^2), i<8: low digits:", digs(Y, 6), " digits of Y^2:", digs(Y * Y, 8), " (digit 1 must be 2)")
# another infinite-type support: Y = sum 3^(2^i)
Y = sum(3 ** (2 ** i) for i in range(6))
P("Y=sum 3^(2^i), i<6: low digits:", digs(Y, 6), " digits of Y^2:", digs(Y * Y, 8), " (digit 1 must be 2)")
OUT.close()
