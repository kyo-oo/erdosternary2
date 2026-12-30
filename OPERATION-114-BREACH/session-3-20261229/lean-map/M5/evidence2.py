def d3(x,p): return (x//3**p)%3
def carry(x,p): return (4*(x%3**p))//3**p
def nav(s,b): return (4**(3**s*b)-1)//3**(s+1)
# map b mod 27 -> Nav(3,b) mod 27 (s=3), classify position-2 gate
row={}
for b in range(27):
    R=nav(3,b)%27; row[b]=(R,d3(R,2),carry(R,2))
happy2=[b for b in range(27) if row[b][1]==2 and row[b][2] in (0,3)]
loud2=[b for b in range(27) if row[b][1]==2 and row[b][2] not in (0,3)]
print('Nav%27 by b mod 27 (s=3):',[row[b][0] for b in range(27)])
print('b-classes with NULL Happy gate at position 2 (all s=2..6):',[b for b in range(27) if all((nav(s,b)%27)//9==2 and carry(nav(s,b),2)==0 for s in range(2,7))])
print('b-classes with digit 2 at position 2 but ALT- carry:',loud2)
# 21 and 63 via mul3: Nav(s,3m)=Nav(s+1,m)
c=all(nav(s,21+27*m)==nav(s+1,7+9*m) and nav(s,63+81*m)==nav(s+2,7+9*m) for s in (1,2) for m in range(0,4))
print('Nav(s,21+27m)=Nav(s+1,7+9m) and Nav(s,63+81m)=Nav(s+2,7+9m):',c)
# Nav(3,7+9m) % 27 and gate positions
print('Nav(3,7+9m)%27 for m=0..5:',[nav(3,7+9*m)%27 for m in range(6)])
# b=25 class: digit at 2 is 2 but carry 1 (ALT-): confirm for s=2..6
print('b=25 mod 27: digit2/carry2:',[(d3(nav(s,25),2),carry(nav(s,25),2)) for s in range(2,7)])
# terminal word gates s=1..6: position and carry
def term(s): return (nav(s,4)-1)//9
print('terminal word: (digit2? , first gate pos):',[(d3(term(s),2),next(p for p in range(12) if d3(term(s),p)==2 and carry(term(s),p) in (0,3))) for s in range(1,7)])
# corrected mul3 law (head L5815): Nav(s,3m) = 3*Nav(s+1,m); Nav(s,9)=9*Nav(s+2,1)
def d3(x,p): return (x//3**p)%3
def carry(x,p): return (4*(x%3**p))//3**p
def nav(s,b): return (4**(3**s*b)-1)//3**(s+1)
c=all(nav(s,21+27*m)==3*nav(s+1,7+9*m) and nav(s,63+81*m)==3*nav(s+1,21+27*m) for s in (1,2) for m in range(0,4))
print('Nav(s,21+27m)=3*Nav(s+1,7+9m), Nav(s,63+81m)=3*Nav(s+1,21+27m):',c)
print('Nav(s,3)%27:',[nav(s,3)%27 for s in range(1,5)],'Nav(s,9)%81:',[nav(s,9)%81 for s in range(1,5)])
print('Nav(s,9) digits 0..4 / carry at 3:',[d3(nav(3,9),p) for p in range(5)],carry(nav(3,9),3))
