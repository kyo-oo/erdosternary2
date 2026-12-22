#!/usr/bin/bin/python3
# I18 battery 2: the cascade/masking structure.
#  E11: cascade block-2 closed form: digits s+1..2s+2 of Y_s(u) = (4^(3^s u)-1)/3^(s+1)
#       read digits 0..s+1 of [ (u*c_s)/3^(s+1) + C(u,2)*c_s^2 ]  -- verify vs direct.
#  E12: MASKING census: core-tree survivors above 3^s (rows s+1..s+j clean) whose u*u*
#       is DIRTY beyond the window (digit >= s+1): do they exist? (kills CleanCore).
#  C6': I05 rider firing at pinned cores u = rho_24(m) via modular digit reads.
K=60; M=3**K
c=[0]*(K+2); c[0]=1
for s in range(K):
    c[s+1]=(c[s]+(3**(s+1))*c[s]*c[s]+(3**(2*s+1))*c[s]**3)%M
UST=c[55]
def digs(x,k): return [(x//3**i)%3 for i in range(k)]
def clean(ds): return all(d!=2 for d in ds)
def firstdirty(ds):
    for i,d in enumerate(ds):
        if d==2: return i
    return None
def powdigit_rows(m, R):
    """digits 0..R-1 of 4^m (mod 3^R) -- works for astronomic m"""
    x = pow(4, m, 3**R)
    return digs(x, R)

print("E11 cascade block-2 closed form check (s=3..6, u units):")
ok=0;bad=0
for s in range(3,7):
    for u in range(1,80):
        if u%3==0: continue
        m=3**s*u
        if m>1600: continue
        R=3*s+6
        rows=powdigit_rows(m,R)
        if any(d==2 for d in rows): continue  # need clean through block2 to compare meaningfully; compare anyway
        Y=(pow(4,m,3**R)-1)//3**(s+1) if pow(4,m,3**(R+2))>=3**(s+1) else 0
        # direct: Y mod 3^(2s+3)
        Yd = digs(Y, 2*s+3)
        # predicted block2: digits 0..s+1 of (u*c_s)/3^(s+1) + C(u,2)*c_s^2  -- use exact integers c_s
        cs = c[s]  # c_s mod 3^60
        # (u*c_s) // 3^(s+1) mod 3^(s+2): u*c_s has v3 = s+1 exactly (u unit, c_s unit): compute mod 3^(2s+3)
        num = (u * c[s])  # big int? c[s] < 3^60, u<80 -> fine
        q = num // 3**(s+1)
        b2 = (q + (u*(u-1)//2) * c[s]*c[s]) % 3**(s+2)
        pred = digs(b2, s+2)
        actual = Yd[s+1:2*s+3]
        if pred==actual: ok+=1
        else:
            bad+=1
            if bad<4: print("  mismatch", s,u,pred,actual)
print(f"  block-2 form: ok {ok}, bad {bad}")

print("\nE12 MASKING census: core-tree survivors above 3^s with DIRTY u*u* beyond window:")
for s in (3,4,5):
    jmax = 11  # clean through row s+jmax
    R = s+jmax+2
    surv=[]; masked=0; total=0
    # walk residues u mod 3^(jmax) : rows s+1..s+jmax of 4^(3^s u) clean
    # do it by direct scan mod 3^j (small: 3^11 = 177k per sigma * pow ~ fine with early exit)
    for u in range(3**min(jmax,10)):
        if u%3==0: continue
        m = 3**s*u
        rows = powdigit_rows(m, R)
        if all(d!=2 for d in rows[s+1:R]):
            total+=1
            d = firstdirty(digs(u*UST, 24))
            if d is not None and d >= s+1:  # dirty beyond window
                masked+=1
                if masked<=3: surv.append((u, d, "dirty-idx", d))
            elif d is None:
                pass
    print(f"  s={s}: survivors-to-row-{R-1} (u<3^10): {total}, of which u*u* dirty beyond digit s: {masked}")
    for x in surv[:3]: print("    e.g.", x)

print("\nC6' I05 rider firing, pinned cores u=rho_24(m) (modular reads):")
def ray_trunc(m,k):
    two_ust=(2*UST)%(3**k)
    return (m%(3**k))*pow(two_ust,-1,3**k)%(3**k)
for m in (-1,-7):
    u=ray_trunc(m,24)
    for s in range(0,8):
        mm = (3**s)*u
        R = 3*s+8
        rows = powdigit_rows(mm, R)
        d = firstdirty(rows)
        pred = 3*s+2+(s%2)
        print(f"  m={m:3d} sigma={s}: first dirty row = {d}  I05-predicted {pred}  {'OK' if d==pred else 'DIFF'}")
print()
# non-rider + head7 firing laws for completeness
for m in (1,7,-5,5):
    u=ray_trunc(m,24)
    for s in (2,5):
        mm=(3**s)*u; R=s+6
        rows=powdigit_rows(mm,R); d=firstdirty(rows)
    print(f"  m={m:3d}: sigma=2 fire {firstdirty(powdigit_rows((3**2)*u, 12))} sigma=5 fire {firstdirty(powdigit_rows((3**5)*u, 18))}")
