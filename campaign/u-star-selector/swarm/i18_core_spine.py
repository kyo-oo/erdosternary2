#!/usr/bin/env python3
# I18 — SLOT-2 u*-spine verification battery.
# Claims to test:
#  C1 (FACT A / LTE window): rows s+1..2s+1 of 4^(3^s * u) = digits 0..s of u*u*  (s=sigma)
#  C2 (anchor law): Cantorian-cores-to-depth-j (survivors of 4^(3^s*u) through row s+j)
#        with j<=s+1  <=>  u*u* clean mod 3^j ; in particular survivors j=2 (rows s+1,s+2)
#        force u in {4,7} mod 9 (riders); non-riders fire at row s+1.
#  C3 (clean tree): #{u mod 3^j : u*u* clean mod 3^j} = 2^j ; kill rule
#        child u+t*3^j survives iff t != (2 - digit_j(u*u*)) % 3.
#  C4 (rider rays are the anchors): rho_inf(-1) = 7 mod 9, rho_inf(-7) = 4 mod 9 (heads 4,1)
#        and the six rays' heads match the case map.
#  C5 (fire-no-later law): drop(3^s*u) <= s+1+rho(0,u) whenever u*u* dirty (rho finite);
#        census of equality / strict / structure.  [the CoreClean crux]
#  C6 (I05 rider firing at pinned cores): u = truncation rho_k(m), k=30 -> fire at 3s+2+s%2.
#  C7 (pins are rays): the all-ones residues: 2*W_k-style pin check at small k vs rho_k(m).
import sys
def t3(n):  # ternary digits of n (list, low first)
    d=[]
    while n: d.append(n%3); n//=3
    return d
def digits_mod(x, k):  # low k ternary digits of integer x (x>=0)
    return [(x // 3**i) % 3 for i in range(k)]
def clean(ds): return all(d in (0,1) for d in ds)
def first_dirty(ds):
    for i,d in enumerate(ds):
        if d==2: return i
    return None

# --- u* via the cube-law tower c_{s+1} = c_s + 3^(s+1) c_s^2 + 3^(2s+1) c_s^3, mod 3^K ---
K = 60
M = 3**K
c = [0]*(K+2)
c[0] = 1  # (4^1 - 1)/3 = 1
for s in range(K):
    # c_{s+1} from c_s (exact identity mod 3^K)
    c[s+1] = (c[s] + (3**(s+1))*c[s]*c[s] + (3**(2*s+1))*c[s]**3) % M
def ustar_digits(k):  # digits 0..k-1 of u* = lim c_s  (c_{k-1} = u* mod 3^k)
    return digits_mod(c[k-1], k)
UST = c[55]  # u* mod 3^56 (stable: c_55 = u* mod 3^56)
print("C0 u* digits 0..19:", ustar_digits(20))
print("   (I14 says        [1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0])")
assert ustar_digits(20) == [1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0], "u* mismatch!"
print("C0 PASS: tower u* matches I14's literal digit string.\n")

# --- helpers ---
def drop_of(m, maxrow=4000):
    """first row p with digit p of 4^m == 2; None if none within maxrow"""
    x = pow(4, m)
    ds = t3(x)
    for i,d in enumerate(ds):
        if d==2: return i
    return None
def rho0(u, depth=45):
    """first dirty digit of u*u* (u* known to 56 digits)"""
    prod = u*UST
    ds = digits_mod(prod, depth)
    return first_dirty(ds)

# C1: FACT A window
print("C1 FACT A: rows s+1..2s+1 of 4^(3^s*u) == digits 0..s of u*u*")
ok=0; bad=0
for s in range(1,7):
    for u in range(1,60):
        if u%3==0: continue
        m = 3**s * u
        if m > 1500: continue
        ds = t3(pow(4,m))
        win_pow = ds[s+1:2*s+2]
        win_ust = digits_mod(u*UST, s+1)
        if win_pow == win_ust: ok+=1
        else:
            bad+=1
            if bad<3: print("  VIOLATION", s, u, win_pow, win_ust)
print(f"  matches {ok}, violations {bad}", "PASS" if bad==0 else "FAIL", "\n")

# C2: anchor law — survivors through rows s+1,s+2 <=> u in {4,7} mod 9; riders only
print("C2 anchor law: 4^(3^s*u) clean through row s+2  <=>  u in {4,7} mod 9")
ok=0; bad=0
for s in range(1,7):
    for u in range(1,90):
        if u%3==0: continue
        m=3**s*u
        if m>1600: continue
        ds=t3(pow(4,m))
        clean2 = all(d!=2 for d in ds[:s+3])
        inanchors = (u%9 in (4,7))
        if clean2==inanchors: ok+=1
        else: bad+=1; print("  VIOLATION", s,u,clean2,u%9)
print(f"  matches {ok}, violations {bad}", "PASS" if bad==0 else "FAIL", "\n")

# C3: the clean tree — count + kill rule
print("C3 clean tree: #{u mod 3^j: u*u* clean mod 3^j} = 2^j; kill rule t*=(2-d_j)%3")
for j in range(1,13):
    cnt=0; rule_ok=True; tot=0
    for u in range(3**j):
        ds = digits_mod(u*UST, j)
        if clean(ds): cnt+=1
    # kill rule on survivors at level j-1
    for u in range(3**(j-1)):
        ds = digits_mod(u*UST, j)
        if clean(ds[:-1]):
            dj = ds[j-1] if j-1 < len(ds) else 0
            tstar = (2-dj)%3
            for t in range(3):
                child=(u+t*3**(j-1))
                cds = digits_mod(child*UST, j)
                surv = clean(cds)
                expect = (t != tstar)
                tot+=1
                if surv!=expect: rule_ok=False
    print(f"  j={j:2d}: count={cnt} (2^j={2**j}) killrule={'OK' if rule_ok else 'FAIL'} ({tot} checks)")
print()

# C4: the six rays mod 9 / mod 27 / mod 81 — and heads
print("C4 the six rays rho_inf(m): u = m/(2u*): residues and heads")
def ray_residue(m, k):
    # u = m * inv(2*u*) mod 3^k  (m unit mod 3)
    two_ust = (2*UST) % (3**k)
    inv = pow(two_ust, -1, 3**k)
    return (m % (3**k)) * inv % (3**k)
for m in [1,-1,5,-5,7,-7]:
    u9 = ray_residue(m,9); u81 = ray_residue(m,81)
    head = (7*u9)%9   # c_1 = 7
    print(f"  m={m:3d}: u mod 9 = {u9}  (head a={head}, rider={'Y' if u9%3==1 else 'n'})   u mod 81 = {u81}")

# C5: fire-no-later law  drop(3^s*u) <= s+1+rho(0,u)
print("\nC5 fire-no-later: drop(3^s*u) <= s+1+rho(0,u)  [CoreClean crux]")
eq=0; early=0; late=0; tot=0; lates=[]
for s in range(1,6):
    for u in range(1, 3001, 2):
        if u%3==0: continue
        m=3**s*u
        if m>2400: continue
        d = drop_of(m)
        r = rho0(u)
        if d is None or r is None: continue
        tot+=1
        bound = s+1+r
        if d == bound: eq+=1
        elif d < bound: early+=1
        else:
            late+=1; lates.append((s,u,d,r))
print(f"  tested {tot}: equality {eq}, earlier (pollution/2nd-order fire) {early}, LATER (violation) {late}")
for v in lates[:10]: print("   VIOLATION", v)
print()

# C6: pinned cores (u = rho_30(m)) fire at 3s+2+s%2  (I05 rider law) — heads 1,4 only
print("C6 I05 rider firing at pinned cores u=rho_30(m), m=-1 (head 4) and m=-7 (head 1):")
for m in (-1,-7):
    u = ray_residue(m, 3**1 * 1) if False else None
# need natural truncation: u = rho_k(m) as an integer = residue mod 3^k
def ray_nat(m,k): return ray_residue(m, 3**k) if False else ray_residue(m, 3**0) # placeholder
def ray_trunc(m,k):
    two_ust=(2*UST)%(3**k)
    return (m%(3**k))*pow(two_ust,-1,3**k)%(3**k)
for m in (-1,-7):
    for k in (24,):
        u = ray_trunc(m,k)
        for s in range(1,7):
            mm=3**s*u
            if mm>2600: continue
            d=drop_of(mm)
            pred = 3*s+2+(s%2)
            print(f"  m={m:3d} k={k} u={u} sigma={s}: drop={d}  predicted rider row={pred}  {'OK' if d==pred else 'CHECK'}")
print()

# C7: pins vs rays at depth 8: 2*W_8*u + 9 == 2a  <=> u = rho_8(2a-9)  (all-ones shape)
print("C7 pin=rays at k=8: for each head a, the all-ones residue equals rho_8(2a-9):")
k=8
W = c[k-1]  # W_k = c_{k-1} = u* mod 3^k
for a in (1,2,4,5,7,8):
    m = 2*a-9
    u_ray = ray_residue(m, 3**k) if False else None
    two_ust=(2*UST)%(3**k)
    u_ray = (m%(3**k))*pow(two_ust,-1,3**k)%(3**k)
    # pin equation: (2*W*u + 9) % 3^k == 2a
    pin_ok = (2*W*u_ray + 9) % (3**k) == (2*a) % (3**k)
    # all-ones shape: 2*(u*u*) + 9 == 2a + 3^k
    shape_ok = (2*(u_ray*UST) + 9) % (3**k) == (2*a + 3**k - 9*0) % (3**k) or (2*(u_ray%(3**k))*UST + 9) % (3**k) == (2*a + 3**k) % (3**k)
    # direct all-ones check: digits of u_ray*u* mod 3^k = (1, x, 1,1,1,...) with head match
    ds = digits_mod(u_ray*UST, k)
    ones = ds[0]==(a%3) and all(dd==1 for dd in ds[2:])
    print(f"  a={a} m={m:+d}: pin-equation {pin_ok}, all-ones-tail {ones}, residue mod 9 = {u_ray%9}")
