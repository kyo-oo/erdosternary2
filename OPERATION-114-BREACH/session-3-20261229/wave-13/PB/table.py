def d(x,p): return (x//3**p)%3
def C(x,p): return (4*(x%3**p))//3**p
def ev(c,dd):
    e=(c+dd)%3
    return 'SURVIVE' if (dd==2 and e==2) else 'DESTROY' if dd==2 else ('CREATE' if e==2 else 'neither')
def t3(x): 
    s=''; 
    while x: s=str(x%3)+s; x//=3
    return s or '0'
def Nav(s,b): return pow(4,3**s*b)//3**(s+1)
def Past(t,T,j): return 3**(t+1)*(T%3**j)
rows=[]
for s,a,k in [(1,1,1),(1,5,1),(2,1,1),(2,4,2),(3,2,1)]:
    p=s+k+1; R0=pow(4,3**s*a); c=C(R0,p)
    worlds=[]
    for t in range(3):
        R=pow(4,3**s*(a+3**k*t)); worlds.append((t,R%3**(p+1),d(R,p),ev(C(R,p),d(R,p))))
    rows.append((s,a,k,p,c%3,worlds))
    print(f"s={s} a={a} k={k} row={p} carry={c} (carry mod 3={c%3})")
    for t,res,dd,e in worlds: print(f"   world t={t}: power mod 3^{p+1} = {res} = {t3(res)}_3  digit={dd} 4R-digit={(c+dd)%3} event={e}  Past(k)={Past(s,Nav(s,a+3**k*t),k)}")
