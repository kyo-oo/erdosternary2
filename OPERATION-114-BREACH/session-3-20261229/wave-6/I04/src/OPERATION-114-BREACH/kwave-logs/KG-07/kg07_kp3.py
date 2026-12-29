#!/usr/bin/env python3
# KG-07: K_p per KD-08 C3 literal: A-classes mod 3^p (4^v quiet mod 3^p) with 4^{3v+sig} quiet mod 3^{p+2}
def qm(X,t):
    return all((X//3**i)%3<=1 for i in range(t))
for sig in (0,1):
    out=[]
    for p in range(1,11):
        c=0
        for v in range(3**p):
            if qm(pow(4,v,3**p),p) and qm(pow(4,3*v+sig,3**(p+2)),p+2):
                c+=1
        out.append(c)
    print(f"sigma={sig} K_p p=1..10:",out)
