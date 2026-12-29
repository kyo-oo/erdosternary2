import sys, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *
_src = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07/task4.py").read().split('P("TASK 4')[0]
exec(_src.replace('out = open(SEAT + "/task4.txt", "w")', 'out = None'))   # definitions only; must not touch task4.txt

out = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07/task4b.txt", "w")
def P(*a):
    print(*a); print(*a, file=out)
P("TASK 4b: exhaustive structured isometry at R=9: all c, c' = c + u*3^t (u in {1,2}, t=0..8) and c'=c")
for (s, a) in [(1, 0), (1, 1), (2, 1), (3, 2)]:
    R = 9; M = 3 ** R; t0 = time.time()
    co = coeffs(s, a, R, M); Y = Ymap(co)
    bad = 0; n = 0
    for c in range(M):
        for t in range(R):
            for u in (1, 2):
                c2 = (c + u * 3 ** t) % M
                dy = (Y[c] - Y[c2]) % M
                n += 1
                bad += (v3(dy) != t)
    P("s=%d a=%d: pairs %d, isometry failures %d  (A09 census: quiet %d of which units %d)  %.1fs" % (
        s, a, n, bad, sum(1 for y in Y if quiet(y, R)), sum(1 for c, y in enumerate(Y) if quiet(y, R) and c % 3 != 0), time.time() - t0))
out.close()
