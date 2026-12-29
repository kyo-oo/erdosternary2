import sys, itertools
def digits(x, n): return [(x // 3**p) % 3 for p in range(n)]
def quiet(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True
out = []
# W=h insufficient: for each h find Y, Y' agreeing on columns p-h+1..p (and above), differing only at column p-h, with digit_p different
p = 12
for h in range(1, 7):
    hit = None
    for a in range(3):          # digit of Y at column p-h
        for b in range(3):      # digit of Y' at column p-h
            if a == b: continue
            for hi in itertools.product(range(3), repeat=h):   # common digits at columns p-h+1..p
                if all(t == 0 for t in hi): pass
                X = sum(t * 3**(p-h+1+j) for j, t in enumerate(hi))
                Y = X + a*3**(p-h); Yp = X + b*3**(p-h)
                if (4**h*Y // 3**p) % 3 != (4**h*Yp // 3**p) % 3:
                    hit = (a, b, hi, (4**h*Y // 3**p) % 3, (4**h*Yp // 3**p) % 3); break
            if hit: break
        if hit: break
    out.append(f"h={h}: Y,Y' differ only at column p-h={p-h} (digits {hit[0]} vs {hit[1]}), common digits p-h+1..p = {hit[2]}: digit_p = {hit[3]} vs {hit[4]}")
# T8 in Z_3: Y = -2/13 has digits 110110...
for n in (9, 15, 21):
    Yn = sum(3**(3*k) + 3**(3*k+1) for k in range(0, (n+1)//3 + 1) if 3*k+1 < n)
    out.append(f"Y_n = sum(3^3k + 3^(3k+1)) < 3^{n}: digits quiet? {quiet(Yn)}; 16*Y_n mod 3^{n} quiet? {quiet((16*Yn) % 3**n)}; -2/13 mod 3^{n} == Y_n mod 3^{n}? {(-2*pow(13,-1,3**n)) % 3**n == Yn % 3**n}")
txt = "\n".join(out); print(txt); open(sys.argv[1], 'w').write(txt + "\n")
