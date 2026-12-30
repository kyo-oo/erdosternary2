# Seat S5: exact-integer verification of the three target laws (as precisely restated).
def d3(x,p): return (x//3**p)%3
def d3pow(K,p): return pow(4,K,3**(p+1))//3**p%3   # fast oracle
def H(m): return (64**m-1)//63
# (c) trunk T = 4 mod 9: 4^T % 27 = 13; single branch fires at row j+4
bad=0; n=0
for T in range(4, 400, 9):
    if pow(4,T,27)!=13: bad+=1
    for j in range(4, 40):
        if 4**T < 3**(j+2):
            n+=1
            if d3pow(T+3**(j+1), j+4)!=2: bad+=1
print("(c) 4^T%27=13 & fire at row j+4, T=4..395 step 9, j=4..39: pairs", n, "violations", bad)
# (c') trunk T = 4 mod 9 only mod-9 info is NOT enough: residues 4,13,22 mod 27 give kill residues 10,19,1
print("(c') kill residues (r*16)%27 for r in 4,13,22:", [(r*16)%27 for r in (4,13,22)])
# (b) ceiling on 22-free dust prefixes, even lengths 2q, q=1..6, m<300
def no22(x): return all(not(d3(x,j)==2 and d3(x,j+1)==2) for j in range(0, 40))
cnt=0; bad=0; viol=0
for m in range(0,300):
    E=4**(1+3*m)
    for q in range(1,7):
        X=E%3**(2*q)
        if no22(X):
            cnt+=1
            if not 8*X<=7*(9**q-1): bad+=1
        else:
            if 7*(9**q-1)<8*X: viol+=1
print("(b) 22-free dust prefixes:", cnt, "ceiling violations among them:", bad, "| ceiling violators (all contain 22):", viol)
# (a) jump law and row laws
bad=0
for m in range(0,300):
    E=4**(1+3*m); h=H(m)
    for q in range(0,8):
        if (d3(h,q)==2)!=(E%(252*3**(q+1))==E%(252*3**q)+2*252*3**q): bad+=1
    for q in range(0,3):
        if (d3(E,q+2)==2)!=(d3(h,q)==2): bad+=1
    for q in range(0,8):
        if d3(E,q+2)!=d3(28*h,q): bad+=1
print("(a) violations (jump law, rows 2-4 iff, row shift):", bad)
# (a') counterexample to the row-5 reading: m=2
print("(a') m=2: digit3(H,3)=",d3(H(2),3)," digit3(E,5)=",d3(4**7,5), " H(2)=",H(2))
# (a'') general carry read: digit(E, q+2) = (digit_q(H) + floor(28*(H%3^q)/3^q)) mod 3
bad=sum(1 for m in range(300) for q in range(8) if d3(4**(1+3*m),q+2)!=(d3(H(m),q)+ (28*(H(m)%3**q))//3**q)%3)
print("(a'') carry-read violations:", bad)
