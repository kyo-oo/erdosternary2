import sys, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support
M0, _ = pickle.load(open('M0.pkl', 'rb'))
U = [y for y in M0 if y % 3 == 1]   # units (quiet => y%3 in {0,1}); y=1 included
print("integer quiet < 3^30 with quiet cube:", len(M0), " units:", len(U))
def span(n):
    s = support(n); return s[-1] + 1
S = set(U)
prim = []
for y in U:
    sp = False
    j = 1
    while 3 ** j + 1 <= y:
        d = 3 ** j + 1
        if y % d == 0 and (y // d) in S and span((y // d) ** 3) + 2 <= j:
            sp = True; break
        j += 1
    if not sp: prim.append(y)
print("unit primitives:", len(prim))
# group by normalised support (shift so that min=0) and print those with |S|>=3 and top position >= 20
from collections import Counter
cnt = Counter()
for y in prim:
    s = support(y)
    shape = tuple(x - s[0] for x in s)
    cnt[shape] += 1
print("distinct normalised support shapes among unit primitives:", len(cnt))
big = sorted((max(k), k) for k in cnt if max(k) >= 20)
print("shapes reaching position >= 20:", len(big))
for top, k in big[:40]:
    print("  ", k)
