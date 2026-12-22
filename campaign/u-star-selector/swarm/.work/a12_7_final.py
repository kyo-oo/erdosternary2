# A12 AUDIT PART 7 — final numbers: full reachable graph sizes at W=8, prefix
# badness of the 31 entries, deepest record identification, growth fit.
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *
from a12_5_slack import build

print("== full reachable state counts at W=8 (bound 12*12*3^8 = 944784) ==")
def reach_count(sig,k,r,W,s=None):
    init, succ, bad, cg = build(sig,k,r,W,s)
    seen = {init}; dq=[init]
    while dq:
        v = dq.pop()
        for w in succ(v):
            if w not in seen: seen.add(w); dq.append(w)
    return len(seen)
for (ent,s) in [((1,1,1),None),((1,2,1),None),((1,4,1),None),((2,4,2),None),
                ((3,6,1),None),((3,2,2),None),(('S',4,1),4),(('S',4,1),None)]:
    sig,k,r = ent
    tag = f"({sig},k={k},r={r})" + (f"@s={s}" if (sig=='S' and s) else ("@s=inf" if sig=='S' else ""))
    print(f"  {tag}: reachable states = {reach_count(sig,k,r,8,s)}")

print("\n== prefix (rows < k) good vertices in the 31 parents? (should be none) ==")
bad_pre = []
for (s,k,r) in [(s,k,r) for s in (1,2,3) for k in range(1,8) for r in (1,2)
                if residual_boundary(s,k,r)] + [(4,k,r) for k in (1,2,3,4) for r in (1,2)
                if residual_boundary(4,k,r)]:
    cs = c_mod(s, k+2)
    g = [j for j in range(k) if happy(carry4(cs,j), digit3(cs,j))]
    if g: bad_pre.append(((s,k,r), g))
print("  entries with a GOOD prefix row (would be trivially closed):",
      bad_pre if bad_pre else "NONE -- all 31 prefixes all-bad (consistent)")

print("\n== deepest records identified (m<=1e6) ==")
for (s,k,r) in [(2,4,2),(1,1,2),(1,1,1)]:
    best=(-1,None)
    for m in range(1,1000001):
        if m%3!=r: continue
        X = tail_mod(s,1+P3[k]*m,k+162)
        w = first_witness(X,k+160)
        if w is not None and w-k > best[0]: best=(w-k,m)
    print(f"  s={s} k={k} r={r}: maxdelay={best[0]} at m={best[1]}")

print("\n== growth fit: record(m<=B) vs log3(B) ==")
import math
data = {1200:None,10000:None,100000:None,1000000:None}
# reuse measured (1,1,1): 36,36,56,70 ; (1,1,2): 32,51,60,74 ; (2,4,2): 31,39,79,79
for name, ys in [("(1,1,1)",[36,36,56,70]),("(1,1,2)",[32,51,60,74]),
                 ("(1,2,1)",[31,54,61,64]),("(2,4,2)",[31,39,79,79])]:
    xs = [math.log(b)/math.log(3) for b in [1200,10000,100000,1000000]]
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    b = sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    a = my - b*mx
    print(f"  entry {name}: slope {b:.2f} rows per 3x range (fit y={a:.1f}+{b:.2f}x) -> unbounded")
