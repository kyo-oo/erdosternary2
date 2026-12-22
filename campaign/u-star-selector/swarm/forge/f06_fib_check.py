# F06 pre-forge receipt: T_k window semantics (rows 0..k of 4^t, t < 3^k),
# |S_k| = 2^k, |T_k| = F_{k+1} (direct k=1..14, lift 15..19), A_k/B_k split,
# T_7 == I24 pairClasses7 (21 classes, all 0 mod 3). 0 failures. Part of
# Operation 128 Wave F (GSTQuietLaws.lean pre-check; mirrors a09_audit.py S4).
# F06 pre-forge check: T_k window semantics (rows 0..k of 4^t, t < 3^k), A_k/B_k split.
def digits3(x, n): return [(x // 3**p) % 3 for p in range(n)]
def quietw(w): return all(d != 2 for d in w)
def noadjw(w): return not any(w[i]==1 and w[i+1]==1 for i in range(len(w)-1))
G=[0,1]
for _ in range(40): G.append(G[-1]+G[-2])   # G[n] = F_n standard (F_0=0, F_1=1)
assert G[8]==21 and G[20]==6765 and G[19]==4181 and G[18]==2584

# direct enumeration k=1..14: |S_k|=2^k, |T_k|=F_{k+1}, split A_k=F_k, B_k=F_{k-1}
TD={}
for k in range(1,15):
    M=3**k; S=[]; T=[]
    for t in range(M):
        w=digits3(pow(4,t,3**(k+1)),k+1)
        if quietw(w):
            S.append(t)
            if noadjw(w): T.append(t)
    TD[k]=T
    A=sum(1 for t in T if digits3(pow(4,t,3**(k+1)),k+1)[k]==0)
    B=len(T)-A
    assert len(S)==2**k, (k,len(S))
    assert len(T)==G[k+1], (k,len(T),G[k+1])
    assert A==G[k] and B==G[k-1], (k,A,B,G[k],G[k-1])
print("direct k=1..14: |S_k|=2^k, |T_k|=F_{k+1}, A_k=F_k, B_k=F_{k-1} ALL OK")
i24pairs=[0, 12, 93, 120, 324, 522, 594, 729, 822, 837, 849, 927, 972, 1092, 1227,
          1251, 1656, 1782, 1899, 1956, 2052]
assert TD[7]==i24pairs, "T_7 mismatch"
assert all(t%3==0 for t in TD[7])
print("T_7 == I24 pairClasses7 (21 classes, all 0 mod 3): OK")
# lift 15..19: cardinality + split (split inside T_k checked BEFORE lifting k -> k+1)
T=TD[14]
for k in range(14,19):
    A=sum(1 for t in T if digits3(pow(4,t,3**(k+1)),k+1)[k]==0)
    B=len(T)-A
    assert A==G[k] and B==G[k-1], ("split",k,A,B,G[k],G[k-1])
    out=[]
    for t in T:
        for e in range(3):
            t2=t+e*3**k
            w=digits3(pow(4,t2,3**(k+2)),k+2)
            if quietw(w) and noadjw(w): out.append(t2)
    T=sorted(out)
    assert len(T)==G[k+2], ("card",k+1,len(T),G[k+2])
    print(f"lifted T_{k+1}: |T_{k+1}|=F_{k+2}={len(T)} ok")
print("ALL F06 CHECKS PASSED (split now verified k=1..18, card k=1..19)")
