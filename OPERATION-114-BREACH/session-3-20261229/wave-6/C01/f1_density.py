import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet
t0=time.time()
def tree(mult, start, P, marks):
    nodes=start; out={}
    for p in range(1,P+1):
        m=3**(p+2); nxt=[]
        for n in nodes:
            for e in ((0,1) if start==[1] else (0,1)):
                nn=n+e*3**p
                if quiet((mult*nn**3)%m): nxt.append(nn)
        nodes=nxt
        if p in marks: out[p]=len(nodes)
        del nxt
    return out
u=tree(4,[1],31,(10,20,31)); print("units (quiet & 4n^3 quiet) p=10,20,31:", u, " fraction of quiet units mod 3^32:", round(u[31]/2**31,6), "t", round(time.time()-t0), flush=True)
t=tree(4,[0,1],26,(10,20,26)); print("total (quiet & 4n^3 quiet) p=10,20,26:", t, " fraction of quiet mod 3^27:", round(t[26]/2**27,6), "t", round(time.time()-t0))
