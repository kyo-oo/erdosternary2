# PB experiment 1: the Navigation Constant as an operator on the origin: n |-> Nav(t,n) mod 3^K
def Nav(t,n): return pow(4, 3**t*n) // 3**(t+1)
def d(x,p): return (x // 3**p) % 3
for t in (0,1,2):
    for K in (1,2,3):
        tab=[Nav(t,n)%3**K for n in range(3**K)]
        print("t",t,"K",K,"perm?",len(set(tab))==3**K, tab)
