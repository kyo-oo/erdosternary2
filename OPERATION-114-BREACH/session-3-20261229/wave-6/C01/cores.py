import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support, digs
def s3(n): return ''.join(str(d) for d in reversed(digs(n)))
for c in (562, 7489, 61933):
    print(c, "=", s3(c), "_3 ; c^3 =", s3(c**3), "_3 quiet:", quiet(c**3), "; support:", support(c), " first 2 at:", digs(c).index(2))
# three-element classification: quiet Y=3^a(1+3^b+3^c), a=0, 1<=b<c, b+c<=22
import itertools
ok=[]; bad=[]
for b in range(1, 14):
    for c in range(b+1, 23-b):
        Y = 1 + 3**b + 3**c
        (ok if quiet(Y**3) else bad).append((b,c))
print("3-element (b,c) with quiet cube:", ok)
print("  all have c=2b-1 and b>=3:", all(c == 2*b-1 and b >= 3 for b,c in ok))
# two-element: gaps
print("2-element gaps b<20 with quiet cube:", [b for b in range(1,20) if quiet((1+3**b)**3)])
# full runs: N=1..19
print("full run lengths N with quiet cube:", [N for N in range(1,20) if quiet(((3**N-1)//2)**3)])
