import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet
t0=time.time()
P=22
for mult in (1,4):
    nodes=[1]
    for p in range(1,P+1):
        m=3**(p+2); nxt=[]
        for n in nodes:
            for e in (0,1,2):
                nn=n+e*3**p
                if quiet((mult*nn**3)%m): nxt.append(nn)
        nodes=nxt
    mem=[n for n in nodes if quiet(mult*n**3)]
    print("mult",mult,"level",P,": unit tree nodes",len(nodes)," integer members < 3^%d:"%(P+1),len(mem),
          " quiet:",len([n for n in mem if quiet(n)])," loud:",len([n for n in mem if not quiet(n)]),
          " smallest loud:",sorted(n for n in mem if not quiet(n))[:8]," time",round(time.time()-t0),flush=True)
