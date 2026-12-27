# OPERATION 114 — V-WAVE CANONICAL u* TOOL (rebuild of the wiped ustar3adic.py)
# u* = 3-adic (log 4)/3 in Z_3. PINNED-CONVENTIONS v2 algorithm (skip-on-valuation, NEVER break).
def v3(k):
    v=0
    while k%3==0: v+=1; k//=3
    return v
def ustar_mod(D):
    total=0
    for k in range(1,2*D+6):
        val=k-1-v3(k)
        if val>=D: continue
        kp=k//3**v3(k)
        term=pow(3,val,3**D)*pow(kp,-1,3**D)%3**D
        total=(total+(-term if k%2==0 else term))%3**D
    return total
def dp4(K,p): return pow(4,K,3**(p+1))//3**p%3
def exp3(x, D):  # 3-adic exp of x (v3(x)>=1), mod 3^D
    total=0; term=1; k=0
    while True:
        if k>0: term=term*x%3**D
        # term = x^k; add x^k/k!  (k! handled via division by 3^v3(k!) then unit inverse)
        import math
        f=math.factorial(k); a=v3(f); unit=f//3**a
        val=(term//3**a if a<=0 else 0)
        # careful: term may not be divisible; use modular: x^k / k! = x^k / (3^a * unit)
        t=pow(term*pow(unit,-1,3**D)%3**D,1,3**D)
        t=t*pow(pow(3,a,3**D),-1,3**D)%3**D if a<D else 0
        total=(total+t)%3**D
        k+=1
        if k>2*D+4: break
    return total
if __name__=="__main__":
    # canonical self-test vs all banked constants
    assert ustar_mod(20)==235352482
    assert ustar_mod(60)%3**40==ustar_mod(40)
    digits=[]
    u=ustar_mod(60)
    for i in range(60): digits.append(u//3**i%3)
    assert digits[:12]==[1,2,1,0,2,2,0,1,0,2,1,2], digits[:12]
    print("u* mod 3^20 =", ustar_mod(20))
    print("first 60 LSB digits:", "".join(map(str,digits)))
    print("d1(u*) =", digits[1], "(KF-08 caveat datum: u* dies at trit 1)")
    print("SELF-TEST: ALL BANKED CONSTANTS MATCH")
