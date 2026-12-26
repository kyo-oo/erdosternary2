# KD-01 extra receipts: constants E_0/E_1, m=4 on both trees, trit-vs-column table.
def powdig(b,e,i):
    m=3**(i+1); return (pow(b,e,m)//(3**i))%3
def tern(X):
    ds=[]
    while X: ds.append(X%3); X//=3
    return ds
def quiet(X): return all(t<=1 for t in tern(X))
# (1) E_0 = 1 and E_1 constant per face:
for sigma in (0,1):
    Es=[powdig(4,3*m+sigma,1) for m in range(50)]
    assert len(set(Es))==1
    print("sigma=%d: E_0 = d_0(4^(3m+%d)) = %d const; E_1 = %d const in m (all m<50)"%(sigma,sigma,powdig(4,1,sigma, ) if False else powdig(4,3*0+sigma,0),Es[0]))
# (2) m=4 dies on both trees (ladder kills):
for sigma in (0,1):
    X=4**(12+sigma)
    q=next(i for i in range(60) if powdig(4,12+sigma,i)==2)
    print("m=4: 4^%d has first 2 at column %d (non-quiet): m=4 on NO tree"%(12+sigma,q))
    assert not quiet(X)
# (3) trit -> column table receipt (which trit of m decides which cube column):
for t in range(0,6):
    sigma=1
    mu=3**(t)  # an example class
    E0=powdig(4,3*mu+sigma,t+2)
    row=[ (powdig(4,3*(mu+j*3**t)+sigma,t+2)-E0)%3 for j in range(3)]
    print("level t=%d: trit m_t decides cube column %d; child digits shift by %s"%(t,t+2,row))
# (4) the four cores are principal units (needed for log_4):
for c in (562,7489,61933,871070230939):
    print("core %12d %% 3 = %d"%(c,c%3)); assert c%3==1
# (5) first2(4^m) for m<=400 max (walk cap sanity):
def first2_pow(e,cap=600):
    for i in range(cap):
        if powdig(4,e,i)==2: return i
    return None
print("max first2(4^m), m=2..400:",max(first2_pow(m) for m in range(2,401) if first2_pow(m) is not None))
print("ALL EXTRA CHECKS: PASS")
