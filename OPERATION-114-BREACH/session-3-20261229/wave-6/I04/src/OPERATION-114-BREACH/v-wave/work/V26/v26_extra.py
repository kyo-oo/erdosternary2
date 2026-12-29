import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from V6COMMON import d, digits_lsb, quiet, first2, span, face_decompose
import random
# Extra receipts for V26/V30 (session log consolidated).
cnt = {0:0}; iff_ok = tot = 0
for v in range(5,501):
    for eps in (0,1):
        p,n0,w,A,B,C,D = face_decompose(v,eps)
        X = 4**(3*v+eps); tot += 1
        c = 0
        for k in range(p+1): c = (d(k,A)+c)//3   # single block => stays 0 (structural)
        cnt[c] = cnt.get(c,0)+1
        assert d(p+1,X) == (d(p+1,A)+2) % 3      # sharp seed theorem
        iff_ok += 1
print("carry-into-(p+1) distribution:", cnt, "of", tot)
print("sharp seed theorem d_(p+1)(X)=(d_(p+1)(A)+2) mod 3:", iff_ok, "/", tot)
exc = []
for v in range(301,501):
    for eps in (0,1):
        p = first2(4**v); k = first2(4**(3*v+eps))
        if k is not None and k > 3*p+1: exc.append((v,eps,p,k,k-(3*p+1)))
print("kills above 3p+1, v in [301,500]:", exc, "max excess:", max([e[4] for e in exc], default=0))
rng = random.Random(6); okd = 0
for _ in range(50):
    v = rng.randint(5,500); eps = rng.randint(0,1)
    p,n0,w,A,B,C,D = face_decompose(v,eps)
    assert (n0 + 3**p*w)**3 * 4**eps == 4**(3*v+eps) == A + B*3**(p+1) + C*3**(2*p+1) + D*3**(3*p)
    okd += 1
print("binomial second method (50 random):", okd, "/50 exact")
gd = {0:0,1:0,2:0}
for v in range(5,501):
    for eps in (0,1):
        p,n0,w,A,B,C,D = face_decompose(v,eps)
        if first2(4**(3*v+eps)) > p+1: gd[d(p+1,A)] += 1
print("ground digit on absorbed faces (kill>p+1):", gd)
