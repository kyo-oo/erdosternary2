#!/usr/bin/env python3
# regenerate report tables from verified artifacts (no hand transcription)
import pickle, csv
with open('ke03_census.pkl','rb') as f: C = pickle.load(f)
LO,HI,D0,D1 = C['LO'],C['HI'],C['D0'],C['D1']
def trits_hi(m):
    s=''; x=m
    if x==0: return '0'
    while x: s=str(x%3)+s; x//=3
    return s
# threat table from the census arrays + threats csv (factorization)
facts={}
with open('ke03_threats.csv') as f:
    for row in csv.DictReader(f):
        facts[(int(row['m']),int(row['sigma']))]=row
ths=[]
for i,m in enumerate(range(LO,HI+1)):
    if D0[i]>=25: ths.append((m,0,D0[i]))
    if D1[i]>=25: ths.append((m,1,D1[i]))
ths.sort(key=lambda z:(-z[2],z[1],z[0]))
print('| m | sig | D | t*=D-2 | L(m) | trits of m | parent p | delay D-(p+1) | factorization |')
print('|---|---|---|---|---|---|---|---|---|')
for (m,s,D) in ths:
    r=facts[(m,s)]
    L=int(r['L']); p=int(r['paren p']); delay=int(r['delay']); fac=r['factorization']
    print('| %d | %d | %d | %d | %d | %s3 | %d | %+d | %s |' % (m,s,D,D-2,L,trits_hi(m),p,delay,fac))
print()
# D-matrix appendix table
print('| m | D_0 | D_1 | m | D_0 | D_1 | m | D_0 | D_1 | m | D_0 | D_1 |')
print('|---|----|----|---|----|----|---|----|----|---|----|----|')
rows=[(m,D0[m-LO],D1[m-LO]) for m in range(5,301)]
for k in range(0,len(rows),4):
    chunk=rows[k:k+4]
    print('| ' + ' | '.join('%d | %d | %d' % r for r in chunk) + ' |')
