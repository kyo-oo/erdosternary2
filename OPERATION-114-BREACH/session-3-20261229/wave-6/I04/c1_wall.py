# I04: independent wall 4^K quiet iff K in {0,1,4}, K <= KMAX, via modular oracle (first 64 columns).
import sys
sys.path.insert(0,'/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *
KMAX = int(sys.argv[1]); P = 64
M = 3 ** (P + 1)
res = []; deep = []
for K in range(0, KMAX + 1):
    R = pow(4, K, M)
    f = first2(R) if R < M else None
    if f is None:
        deep.append(K)           # no 2 in first P columns -> full check needed
print(f"K<= {KMAX}: K with no 2 in columns <{P}:", deep)
for K in deep:
    print(" full check", K, quiet(4 ** K))
print("max first2 over range:", max(first2(pow(4,K,M)) for K in range(5, KMAX+1)))
