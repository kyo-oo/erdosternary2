# PB experiment 2: carry reflection under the energy step; orbit events under the odometer lift
def d(x,p): return (x // 3**p) % 3
def C(x,p): return (4*(x % 3**p)) // 3**p
# (A) is carry_p(4R) == (-carry_p(R)) mod 3 ?
bad=0; tot=0
for K in range(1,40):
    R=4**K
    for p in range(1,12):
        tot+=1
        if C(4*R,p)%3 != (3-C(R,p)%3)%3: bad+=1
print("A carry reflection: total",tot,"violations",bad)
def ev(c,dd):
    e=(c+dd)%3
    return 'S' if (dd==2 and e==2) else 'D' if dd==2 else ('C' if e==2 else 'N')
# (B) orbit events: exponent 3^s*(a + 3^k t), row s+k+1
cnt={'S0':0,'CD':0,'other':0}; viol=0; n=0; surv=0
for s in range(0,5):
  for a in range(0,27):
    for k in range(0,4):
      p=s+k+1
      R0=4**(3**s*a); c=C(R0,p)%3; d0=d(R0,p)
      evs=[]
      for t in range(3):
          R=4**(3**s*(a+3**k*t))
          if d(R,p)!=(d0+t)%3 or C(R,p)!=C(R0,p) or R%3**p!=R0%3**p: viol+=1
          n+=1
          evs.append(ev(C(R,p),d(R,p)))
      if c==0:
          if evs.count('S')!=1 or evs.count('C')+evs.count('D')!=0: viol+=1
      else:
          if evs.count('C')!=1 or evs.count('D')!=1 or evs.count('S')!=0: viol+=1
          # mirror realized: CREATE world t -> DESTROY world (t+c)%3 ; DESTROY t -> CREATE (t+3-c)%3
          tc=evs.index('C'); td=evs.index('D')
          if td!=(tc+c)%3 or tc!=(td+(3-c))%3: viol+=1
      surv+=evs.count('S')
print("B orbit: states",n,"violations",viol,"survive cells",surv)
