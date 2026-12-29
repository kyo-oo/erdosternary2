#!/usr/bin/env python3
# KE-03 addendum: joint-tree extension to t=11 (needs D for m up to 3^11-1 = 177146)
import pickle
POW3 = [3**p for p in range(70)]
MODS = [3**(p+1) for p in range(60)]
def dgt(K, p): return pow(4, K, MODS[p]) // POW3[p]
def first2(K, cap=50):
    for p in range(cap):
        if dgt(K, p) == 2: return p
    return None
with open('ke03_census.pkl','rb') as f: C = pickle.load(f)
LO, HI = C['LO'], C['HI']; D0 = C['D0']; D1 = C['D1']
def Dat(m, s):
    if m <= HI: return (D0 if s==0 else D1)[m-LO]
    return first2(3*m+s)
# edge values m=0..4 (D=-1 means quiet/INF)
edgeD = {(0,0):-1,(0,1):-1,(1,0):3,(1,1):-1,(2,0):2,(2,1):2,(3,0):4,(3,1):7,(4,0):10,(4,1):10}
def Dv(m,s):
    if m < 5: return edgeD[(m,s)]
    return Dat(m,s)
fib = [0,1]
for _ in range(30): fib.append(fib[-1]+fib[-2])
print('t : |S^0_t cap S^1_t| (c < 3^t) : Fibonacci F_{t+2}')
for t in range(1, 12):
    j = 0
    for c in range(0, POW3[t]):
        a = Dv(c,0); b = Dv(c,1)
        if (a==-1 or a>=t+2) and (b==-1 or b>=t+2): j += 1
    print('%2d : %5d : F_%d = %d : %s' % (t, j, t+2, fib[t+2], 'MATCH' if j==fib[t+2] else 'DIFF'))
