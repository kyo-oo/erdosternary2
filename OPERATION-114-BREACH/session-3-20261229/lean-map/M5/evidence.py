# Numeric evidence for compositions of tail laws (exact integers). python3 -I
def d3(x,p): return (x//3**p)%3          # gstDigitS
def carry(x,p): return (4*(x%3**p))//3**p  # gstCarryS
def nav(s,b): return (4**(3**s*b)-1)//3**(s+1)  # gstNavigationConstant via lte identity
def gate(x,p): return d3(x,p)==2 and carry(x,p) in (0,3)
ok=True
# (1) L10789+L10805: b = 13 mod 27 => Nav(s,b) % 27 = 19 and NULL gate at position 2, s=2..6, b=13,40,67,94
c1=all(nav(s,b)%27==19 and gate(nav(s,b),2) and carry(nav(s,b),2)==0 for s in range(2,7) for b in (13,40,67,94,121))
# residue 21 mod 27: gate at position 1?
c1b=all(gate(nav(s,b),1) for s in range(2,6) for b in (21,48,75))
# residue 25 mod 27 (other level-3 class)
c1c=sorted({nav(s,b)%27 for s in range(2,7) for b in (25,52,79,106)})
print('(1) b=13 mod 27 -> Nav%27=19, NULL gate at 2:',c1,'| b=21 mod 27 -> gate at 1:',c1b,'| b=25 mod 27 Nav%27 set:',c1c[:6])
# (2) L11800 + L8319 past of Nav = 3^(t+1)*(Nav(t, n%3^K)%3^K) = 4^(3^t*(n%3^K)) % 3^(t+1+K) - 1
c2=True
for t in (2,3):
    for n in range(1,30):
        for K in (1,2,3):
            past=3**(t+1)*(nav(t,n)%3**K)
            c2&= (past==4**(3**t*(n%3**K))%3**(t+1+K)-1)
print('(2) Paradox Past of Nav = power fingerprint - 1:',c2)
# (3) L12288 residue jump on the Worldtrace polynomial P(m)=4+252m+15876*C(m,2): digit5 of 4^(1+3m) = 2 iff P jumps +2*3^5
c3=True
for m in range(0,200):
    P=4+252*m+15876*(m*(m-1)//2); x=4**(1+3*m)
    c3&= (d3(x,5)==2)==(P%3**6-P%3**5==2*3**5)
print('(3) Worldtrace polynomial +2-jump reads digit 5 of dust power:',c3)
# (4) no22 magnitude bound (L12734) on dust-power prefix words 4^(1+3m)%3^q (no22_of_pair_read family), q=6, m<200
def no22(x): return all(not(d3(x,j)==2 and d3(x,j+1)==2) for j in range(12))
c4=True; cnt=0
for m in range(0,200):
    x=4**(1+3*m)%729
    if no22(x):
        cnt+=1; c4&= 8*x<=7*(729-1)
print('(4) 8X<=7(9^m-1) on no-22 dust prefixes (m<200,q=6):',c4,'count',cnt)
# (5) local rotate: order 5, mass*4 mod 11
def rot(C,d):
    m=(C+4*d); return m//3,m%3
c5=True
for C in range(4):
    for d in range(3):
        x=(C,d)
        for _ in range(5): x=rot(*x)
        c5&= x==(C,d)
        y=rot(C,d); c5&= ((y[0]+4*y[1])%11==(4*(C+4*d))%11)
print('(5) rotate^5=id and mass*4 mod 11:',c5)
# (6) L11037 origin-cut digit law + L12432 exponent-trit law: same odometer shape; check Nav digit law
c6=True
for s in (2,3):
    for a in range(0,5):
        for k in (1,2):
            for m in range(0,20):
                c6&= d3(nav(s,a+3**k*m),k)==(d3(nav(s,a),k)+m%3)%3
print('(6) digit_k Nav(s,a+3^k m) = digit_k Nav(s,a) + m%3 (mod 3):',c6)
# (7) 21 and 63 with c_stable: Nav(s,4)=226 mod 243 for s>=4; (21*76)%81, (63*76)%81
print('(7) Nav(s,4)%243 for s=2..6:',[nav(s,4)%243 for s in range(2,7)],'| (21*inv16) mod 81 =',(21*pow(16,-1,81))%81,' (63*inv16) mod 81 =',(63*pow(16,-1,81))%81)
