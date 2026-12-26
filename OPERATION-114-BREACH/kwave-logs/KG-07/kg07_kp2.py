#!/usr/bin/env python3
# KG-07: K_p corridor-root recount (KD-01 §1.2(iv)/§3.4 definition):
# K_p(sigma) = #{c mod 3^p : 4^c quiet mod 3^p (prefix), d_p(4^c)=2 (first2 at p), and
#                                4^{3c+sigma} quiet at column p+1 (seed survives: g != 0)}
def quiet_mod(X,t):
    return all((X//3**p)%3<=1 for p in range(t))
for sig in (0,1):
    out=[]
    for p in range(1,11):
        M=3**(p+2)
        c=0
        for v in range(3**p):
            X=pow(4,v,M)
            if all((X//3**i)%3<=1 for i in range(p)) and (X//3**p)%3==2:
                F=pow(4,3*v+sig,M)
                if (F//3**(p+1))%3<=1: c+=1
        out.append(c)
    print(f"sigma={sig} K_p p=1..10:",out)
