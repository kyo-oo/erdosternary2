import sys, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support, digs, no11
F0u, F1u = pickle.load(open('F_units.pkl','rb'))
def s3(n): return ''.join(str(d) for d in reversed(digs(n)))
Q1 = sorted(n for n in F1u if quiet(n))
print("quiet units <3^20 with 4Y^3 quiet:", len(Q1), "; with Y^3 quiet:", len([n for n in Q1 if quiet(n**3)]),
      "; of those, Y^3 has adjacent 1s:", len([n for n in Q1 if quiet(n**3) and not no11(n**3)]))
L = [n for n in Q1 if not quiet(n**3)]
print("with loud cube:", len(L))
for n in L[:8]:
    c = n**3
    print("  Y=%d S=%s  Y^3=%s  2-positions=%s  4Y^3 quiet=%d" % (n, support(n), s3(c), [i for i,d in enumerate(digs(c)) if d==2], quiet(4*c)))
print("max number of 2s in Y^3 among these:", max(digs(n**3).count(2) for n in L))
# 3-element sets and F_1: Y=1+3^b+3^(2b-1): is 4Y^3 quiet?
print("4*(1+3^b+3^(2b-1))^3 quiet for b=3..12:", [quiet(4*(1+3**b+3**(2*b-1))**3) for b in range(3,13)])
print("4*(1+3^b)^3 quiet for b=2..8:", [quiet(4*(1+3**b)**3) for b in range(2,9)])
print("4*R_N^3 quiet for N=1,3,..,11:", [quiet(4*((3**N-1)//2)**3) for N in range(1,12,2)])
