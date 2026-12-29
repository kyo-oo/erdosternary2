# I04 claim (3): Theorem D, repunit F-membership, repunit conjugacy T4 (+u*-lens), KG-11 Fibonacci law.
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts')
from i04_lib import *

print("== Theorem D identity and F-membership of repunits r_t = (3^t-1)/2, t=1..60 ==")
badD = []; F1 = []; F0 = []
for t in range(1, 61):
    r = (3 ** t - 1) // 2
    face = 4 * r ** 3
    if face != r + 3 ** t + (r - 1) * 3 ** (2 * t):
        badD.append(t)
    ones = [i for i, d in enumerate(digits(face)) if d]
    if ones != list(range(0, t + 1)) + list(range(2 * t + 1, 3 * t)):
        badD.append(('supp', t))
    if quiet(face):
        F1.append(t)
    if quiet(r ** 3):
        F0.append(t)
print("Theorem D identity/support failures:", badD)
print(f"r_t in F1 for t in 1..60: {len(F1)}/60;  r_t in F0 exactly for odd t: {F0 == list(range(1, 61, 2))}")
print("r_2 = 4: 4 in F1?", inF(4, 1), " in F0?", inF(4, 0), "| r_4 = 40: F0?", inF(40, 0), "F1?", inF(40, 1))
print("4r_3^3 =", s3(4 * 13 ** 3), "_3 ; r_3^3 =", s3(13 ** 3), "_3 ; r_2^3 =", s3(4 ** 3), "_3 ; r_4^3 =", s3(40 ** 3), "_3")

print("== repunit conjugacy T4: d_j(4^v) = d_{j-1}(R_v), R_v=(4^v-1)/3, v=0..120 ==")
bad = 0
for v in range(0, 121):
    x = 4 ** v
    Rv = (x - 1) // 3
    dx, dR = digits(x), digits(Rv)
    if dx[0] != 1 or dx[1:] != dR:
        bad += 1
print("T4 failures:", bad, "| R_4 =", s3((4 ** 4 - 1) // 3), "_3 R_13 quiet?", quiet((4 ** 13 - 1) // 3))

print("== u*-lens: R_v = (4^v-1)/3 == v*u* mod 3^(1+2*v3(v)), v=1..60 ==")
from audit_intelligence import ustar_mod
def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3; v += 1
    return v
bad = 0
for v in range(1, 61):
    e = v3(v); N = 1 + 2 * e
    u = ustar_mod(N + 2)
    if ((4 ** v - 1) // 3 - v * u) % 3 ** N != 0:
        bad += 1
    # sharper: is it also valid mod 3^(N+1)?
print("u*-lens failures:", bad, "(u* mod 3^20 =", ustar_mod(20), "; corpus says 235352482)")

print("== KG-11 Fibonacci adjacency law nb(m) = #{e mod 3^m : 4^e, 4^{e+1} both quiet mod 3^(m+1)} ==")
def nb(m):
    M = 3 ** (m + 1)
    cnt = 0
    for e in range(3 ** m):
        if quiet(pow(4, e, M)) and quiet(pow(4, e + 1, M)):
            cnt += 1
    return cnt
fibs = [1, 1]
while len(fibs) < 20:
    fibs.append(fibs[-1] + fibs[-2])
vals = [nb(m) for m in range(1, 12)]
print("nb(1..11) =", vals, "| F_{m+1} =", fibs[1:12], "| match:", vals == fibs[1:12])
# the structural reason: y = R_e mod 3^m must have y_0 = 0 and no two adjacent 1s (derivation in report)
def nb_struct(m):
    M = 3 ** m
    cnt = 0
    for y in range(M):
        if not quiet(y):
            continue
        if quiet((4 * y + 1) % M):
            cnt += 1
    return cnt
print("count via {y quiet, 4y+1 quiet mod 3^m}:", [nb_struct(m) for m in range(1, 12)])
print("count of y in {0,1}^m with y_0=0 and no '11' in y_1..y_{m-1}:", [sum(1 for w in range(2 ** (m - 1)) if all(not ((w >> i) & 1 and (w >> (i + 1)) & 1) for i in range(m - 2))) for m in range(1, 12)])
