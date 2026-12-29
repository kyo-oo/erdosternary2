#!/usr/bin/env python3
# KG-07: verify K_p tables (KD-01 §3.4 / KD-08 C3), p<=10, via incremental cycle.
def quiet_mod(X, t):
    for p in range(t):
        if (X//3**p)%3 == 2: return False
    return True
for sig in (0,1):
    Kp=[]
    for p in range(1,11):
        M = 3**(p+2); step = pow(4,3,M); x = pow(4,sig,M)
        # v=0 face value = 4^sig; iterate v: x_v = 4^{3v+sig} mod 3^{p+2}
        c=0; x = pow(4,sig,M)
        for v in range(3**p):
            if quiet_mod(x, p+2): c+=1
            x = (x*step) % M
        Kp.append(c)
    print(f"sigma={sig} K_p p=1..10:", Kp)
    fr=[Kp[p-1]/2**(p-1) for p in range(9,11)]
    print(f"  fractions p=9,10: {[round(f,5) for f in fr]}")
