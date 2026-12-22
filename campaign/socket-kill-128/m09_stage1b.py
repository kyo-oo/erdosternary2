#!/usr/bin/env python3
# M09 stage 1b: fix witness ratio check (u*^-1 = e2/e1), twin tree sizes.
import time

PREC = 210
M = 3 ** PREC
def inv(a, m): return pow(a, -1, m)

def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0
for k in range(1, PREC + 5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
uinv = inv(ustar, M)

def Elist(k):
    out = [0]
    for i in range(k):
        p = 3 ** i
        out = [x + d * p for x in out for d in (0, 1)]
    return out

print("[ratio-u*] k  u*^-1 mod 3^k in E_k/E_k?  witness u*^-1 = e2/e1  check(e2*e1^-1==u*^-1)", flush=True)
for k in range(4, 15):
    m = 3 ** k
    ui = inv(ustar % m, m)
    Eks = set(Elist(k))
    wit = None
    for e1 in sorted(Eks):
        if e1 % 3 == 1 and e1 != 0:
            e2 = ui * e1 % m
            if e2 in Eks and e2 != 0:
                wit = (e1, e2); break
    ok = wit is not None
    chk = ok and (wit[1] * inv(wit[0], m)) % m == uinv % m
    print("           %d   %s        e1=%d e2=%d  check=%s" % (k, ok, wit[0], wit[1], chk), flush=True)

# twin tree: E_k cap u*E_k  (points e in E with u*^-1 e in E) -- sizes
print("[twin] k |E_k cap u*E_k| (u*^-1-tree) vs |E_k cap u*^-1 E_k| (M-tree)", flush=True)
for k in range(4, 19):
    m = 3 ** k
    u = ustar % m; ui = inv(u, m)
    Eks = set(Elist(k))
    T1 = Eks.intersection(u * e % m for e in Eks)     # e = u* f
    T2 = Eks.intersection(ui * e % m for e in Eks)    # e = u*^-1 f
    print("      %d   %-7d    %-7d" % (k, len(T1), len(T2)), flush=True)
