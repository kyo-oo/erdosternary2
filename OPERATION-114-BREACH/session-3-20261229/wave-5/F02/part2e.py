import itertools
def step(st, d):
    C, prev = st; T = C + prev + d
    return None if T % 3 == 2 else (T // 3, d)
def run(w, st):
    for d in w:
        st = step(st, d)
        if st is None: return None
    return step(st, 0)
INIT = [(0,0),(1,0),(2,0),(3,0)]
def live(w): return any(run(w, s) is not None for s in INIT)
def livewords(n): return [''.join(map(str,w)) for w in itertools.product(range(3), repeat=n) if live(w)]
for n in (3,4):
    L = livewords(n); print(n, len(L), L)
# which c works: label each live word by the set of c that work
for w in ['0','1','2','00','01','02','10','12','20','000','002','012','111','112','121','200','202','211','212']:
    cs = [c for c in range(4) if run([int(x) for x in w], INIT[c]) is not None]
    print(w, cs, end=' | ')
print()
# certificate pairs
R = [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(3,0)]
KILL = ['22','002','011','102','110','201','210']
seen = {('', frozenset(R))}; fr = [('', frozenset(R))]
while fr:
    tail, S = fr.pop()
    for d in '012':
        if any(k in tail+d for k in KILL if len(k) <= len(tail)+1): continue
        nS = frozenset(q2 for q in S for q2 in [step(q,int(d))] if q2 is not None)
        nt = (tail+d)[-2:]
        if (nt,nS) not in seen: seen.add((nt,nS)); fr.append((nt,nS))
for t,S in sorted(seen): print(repr(t), sorted(S))
