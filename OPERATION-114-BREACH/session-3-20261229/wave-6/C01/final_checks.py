import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, support
# (K,3K) double tree nodes at level 6 (mod 729)
nodes=[0]
for p in range(1,7):
    m=3**(p+1); nxt=[]
    for K in nodes:
        for e in (0,1,2):
            KK=K+e*3**(p-1)
            if quiet(pow(4,KK,m)) and quiet(pow(4,3*KK,m)): nxt.append(KK)
    nodes=nxt
print("level-6 (K,3K) nodes:", len(nodes), " classes K mod 27:", sorted(set(K%27 for K in nodes)))
print("  all satisfy K%9==0 or K%27==4:", all(K%9==0 or K%27==4 for K in nodes))
# unit-only double tree counts at level 30 (quiet unit Y mod 3^p with Y^3 quiet mod 3^(p+1))
def unit_double(mult,P=30):
    nodes=[1]; out=[]
    for p in range(1,P+1):
        m=3**(p+2); nxt=[]
        for n in nodes:
            for e in (0,1):
                nn=n+e*3**p
                if quiet((mult*nn**3)%m): nxt.append(nn)
        nodes=nxt
        if p in (10,20,30): out.append(len(nodes))
    return out
c0=unit_double(1); c1=unit_double(4)
print("unit double tree (quiet & n^3 quiet) at levels 10,20,30:", c0, " fractions of quiet units:", [round(c/2**p,5) for c,p in zip(c0,(10,20,30))])
print("unit double tree (quiet & 4n^3 quiet) at levels 10,20,30:", c1, " fractions:", [round(c/2**p,5) for c,p in zip(c1,(10,20,30))])
