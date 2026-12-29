import sys, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support
M0, _ = pickle.load(open('M0.pkl', 'rb'))
U = sorted(y for y in M0 if y % 3 == 1)
S = set(U)
prim = []
for y in U:
    fac = False
    for a in U:
        if a <= 1 or a * a > y: 
            if a*a > y: break
            continue
        if y % a == 0 and (y // a) in S and y // a > 1:
            fac = True; break
    if not fac: prim.append(y)
print("units:", len(U), " not a product of two smaller units-members:", len(prim))
for y in prim:
    s = support(y)
    print("  ", tuple(x - s[0] for x in s) if len(s) <= 6 else ("run len %d start %d" % (len(s), s[0]) if s == list(range(s[0], s[-1] + 1)) else tuple(x - s[0] for x in s)))
