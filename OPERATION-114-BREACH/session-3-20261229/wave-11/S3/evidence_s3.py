#!/usr/bin/env python3
# Operation 114, seat S3. Exact-integer evidence for the residue navigation law.
# Nav(s,b) = gstNavigationConstant s b = 4^(3^s*b) / 3^(s+1)   (ErdosTernary2.lean L5102)
# gstCarry R p = (4*(R % 3^p)) / 3^p                          (L4766)
# gstDigit R p = R / 3^p % 3                                  (L4769)
# space: carry 0 -> null, carry 3 -> gstPlus, else altMinus   (L4778)
import sys

def Nav(s, b):
    return pow(4, 3**s * b) // 3**(s + 1)

def carry(R, p):
    return (4 * (R % 3**p)) // 3**p

def digit(R, p):
    return (R // 3**p) % 3

def space(R, p):
    c = carry(R, p)
    return 'N' if c == 0 else ('P' if c == 3 else 'A')

def t3(R, width=4):
    return ''.join(str(digit(R, p)) for p in reversed(range(width)))

out = []
# 1. Nav(s,3) % 27 == 21, Nav(s,9) % 81 == 63, s = 1..7
ok1 = all(Nav(s, 3) % 27 == 21 for s in range(1, 8))
ok2 = all(Nav(s, 9) % 81 == 63 for s in range(1, 8))
ok2b = all(Nav(s, 9) % 243 == 63 for s in range(1, 8))  # is the next trit stable too?
out.append(f"Nav(s,3)%27==21 s=1..7: {ok1}")
out.append(f"Nav(s,9)%81==63 s=1..7: {ok2}")
out.append(f"Nav(s,9)%243==63 s=1..7: {ok2b}")
out.append("Nav(s,9)%243 for s=1..7: " + str([Nav(s, 9) % 243 for s in range(1, 8)]))

# 2. residue map b mod 27 -> Nav(s,b) mod 27, s = 2..6, b = 0..26 and stability for larger b
f = [Nav(2, r) % 27 for r in range(27)]
out.append("residue map f (s=2): " + str(f))
stable = all(Nav(s, r) % 27 == f[r] for s in range(2, 7) for r in range(27))
out.append(f"residue map stable for s=2..6, r=0..26: {stable}")
stable2 = all(Nav(s, b) % 27 == f[b % 27] for s in range(2, 6) for b in range(0, 300))
out.append(f"Nav(s,b)%27 == f[b%27] for s=2..5, b<300: {stable2}")
f1 = [Nav(1, r) % 27 for r in range(27)]
out.append("residue map at s=1: " + str(f1))
out.append("classes where s=1 differs from s>=2: " + str([r for r in range(27) if f1[r] != f[r]]))

# 3. gate structure per residue class (mod 27 of the constant), positions 0..3
out.append("class b -> Nav%27 (base 3) : (digit, carry, space) at positions 0,1,2")
for r in range(27):
    R = f[r]
    cells = ', '.join(f"p{p}=({digit(R,p)},{carry(R,p)},{space(R,p)})" for p in range(3))
    out.append(f"  b%27={r:2d} -> {R:2d} = {t3(R)}_3 : {cells}")

# 4. NULL gate at position 2 for b = 8,13,18 (mod 27); s = 2..6; b = r, r+27, r+54
okA = all(space(Nav(s, b), 2) == 'N' and digit(Nav(s, b), 2) == 2
          for s in range(2, 7) for r in (8, 13, 18) for b in (r, r + 27, r + 54))
out.append(f"NULL gate at p=2 for b=8,13,18 mod 27 (s=2..6, b=r,r+27,r+54): {okA}")
# 5. digit 2 with carry 1 for b = 3,15,20,25: which positions?
for r in (3, 15, 20, 25):
    R = f[r]
    pos = [p for p in range(3) if digit(R, p) == 2]
    out.append(f"  b%27={r:2d} -> {R:2d} = {t3(R)}_3 : digit-2 positions {pos}, carries {[carry(R,p) for p in pos]}, spaces {[space(R,p) for p in pos]}")

# 6. R = Nav(s,9) % 81 = 63: full cell data at positions 0..4 for the actual constants
out.append("Nav(s,9) low trits (positions 0..7) and cells at p=3:")
for s in range(1, 6):
    R = Nav(s, 9)
    out.append(f"  s={s}: {t3(R, 8)}_3 (reversed listing = p7..p0), p3: digit {digit(R,3)} carry {carry(R,3)} space {space(R,3)}")

# 7. Is any digit-2 of Nav(s,9) below position 8 a gate?
out.append("Nav(s,9) gates below position 12:")
for s in range(1, 6):
    R = Nav(s, 9)
    g = [p for p in range(12) if digit(R, p) == 2 and space(R, p) in ('N', 'P')]
    d2 = [p for p in range(12) if digit(R, p) == 2]
    out.append(f"  s={s}: digit-2 at {d2}, gates at {g}")

print('\n'.join(out))
