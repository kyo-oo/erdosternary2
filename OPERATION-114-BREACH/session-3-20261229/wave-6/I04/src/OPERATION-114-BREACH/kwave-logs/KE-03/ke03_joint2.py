#!/usr/bin/env python3
# sub-structure: C_t (j*0 == j*1) vs X_t (differ) among jointly-surviving nodes at level t
import pickle
POW3 = [3**p for p in range(70)]
MODS = [3**(p+1) for p in range(60)]
def dgt(K,p): return pow(4,K,MODS[p]) // POW3[p]
def jstar(s,t,mu): return (2 - dgt(3*mu+s, t+2)) % 3
with open('ke03_census.pkl','rb') as f: C = pickle.load(f)
LO,HI = C['LO'],C['HI']; D0=C['D0']; D1=C['D1']
edgeD = {(0,0):-1,(0,1):-1,(1,0):3,(1,1):-1,(2,0):2,(2,1):2,(3,0):4,(3,1):7,(4,0):10,(4,1):10}
def Dv(m,s):
    if m < 5: return edgeD[(m,s)]
    if m <= HI: return (D0 if s==0 else D1)[m-LO]
    for p in range(50):
        if dgt(3*m+s,p)==2: return p
    return -1
def js_both(t, mu): return jstar(0,t,mu), jstar(1,t,mu)
print('t : joint : C_t (coincide) : X_t (differ) : 2C+X (children) : check C_t == joint(t-1)')
prev = None
for t in range(0, 9):
    joint = C = X = 0
    for c in range(POW3[t]):
        a = Dv(c,0); b = Dv(c,1)
        if (a==-1 or a>=t+2) and (b==-1 or b>=t+2):
            joint += 1
            j0,j1 = js_both(t,c)
            if j0==j1: C += 1
            else: X += 1
    print('%d : %5d : %5d : %5d : %5d : %s' % (t, joint, C, X, 2*C+X,
          ('C_t=%d vs joint(t-1)=%s' % (C, prev)) if prev is not None else ''))
    prev = joint
