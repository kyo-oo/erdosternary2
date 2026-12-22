#!/usr/bin/env python3
# I27 — THE PURE-SCALE BASE LEMMA — exact receipts (big-int + modular, no floats)
# Claims under test (frame):
#  (B1) u_S := (4^(3^S) - 1)/3^(S+1)  <=> lteCoeff S;  u_S % 9 = 7  for all S >= 1
#  (B2) 4^(3^S):   rows 0..S clean (row0=1, rows1..S=0), row S+1 = 1, FIRST 2 at exactly row S+2
#  (B3) 4^(2*3^S): rows 0..S clean, FIRST 2 at exactly row S+1
#  (B4) band read: row (S+1+k) of 4^(3^S) = digit k of u_S (exact, all k); square: digit k of w_S = 2u_S + 3^(S+1)u_S^2
#  (B5) stabilization: v3(u_{S+1} - u_S) = S+1; u_S mod 3^j constant for S >= j-1; u_S % 243 = 178 for S >= 4
#      => second pinned 2: row S+5 = 2 for all S >= 4 (digits of 178 = [1,2,1,0,2])
#  (B6) 3-adic limit: u_inf = lim u_S = log(4)/3 in Z_3; digits of log(4)/3 and of 2*log(4)/3
#  (B7) mod-27 kill set: m mod 9 in {2,5,6,7,8} => 4^m mod 27 in {16,25,19,22,7}, each with a 2 in rows 0..2
#  (B8) descent coverage: every m >= 5 classifies; simulated chains never touch {0,1,2,4,5} and land at kill nodes
import sys
from fractions import Fraction

OK = True
def chk(cond, msg):
    global OK
    if not cond:
        OK = False
        print("FAIL:", msg)

def v3(n):
    v = 0
    while n % 3 == 0 and n: v += 1; n //= 3
    return v

def u_mod(S, c):
    """u_S mod 3^c, exact modular (no big exponentiation of the full sheet)."""
    M = 3**(S+1+c)
    r = pow(4, 3**S, M)          # 4^(3^S) mod 3^(S+1+c)
    assert r % 3**(S+1) == 1
    return (r - 1) // 3**(S+1)   # = u_S mod 3^c

def w_mod(S, c):
    """w_S mod 3^c where 4^(2*3^S) = 1 + 3^(S+1) w_S."""
    M = 3**(S+1+c)
    r = pow(4, 2*3**S, M)
    assert r % 3**(S+1) == 1
    return (r - 1) // 3**(S+1)

SMAX = 40   # modular verification ceiling

# ---------- B1: u_S % 9 == 7 for all 1 <= S <= 40 ----------
for S in range(1, SMAX+1):
    chk(u_mod(S, 2) == 7, f"B1 u_{S}%9")
print(f"B1  u_S mod 9 = 7 for S = 1..{SMAX}: OK (u_1 = 7 literal: 4^3-1 = 63 = 9*7)")

# ---------- B2/B3: first-2 rows, exact modular (each claim is a residue claim) ----------
for S in range(1, SMAX+1):
    # sheet 4^(3^S): rows 0..S+1 all <=1, row S+2 = 2
    M = 3**(S+3)
    x = pow(4, 3**S, M)
    rows = [(x // 3**r) % 3 for r in range(S+3)]
    chk(rows[0] == 1 and all(d == 0 for d in rows[1:S+1]), f"B2 cleanbelow u1 S={S}")
    chk(rows[S+1] == 1, f"B2 row S+1 = 1 S={S}")
    chk(rows[S+2] == 2, f"B2 row S+2 = 2 S={S}")
    # sheet 4^(2*3^S): rows 0..S clean, row S+1 = 2
    y = pow(4, 2*3**S, 3**(S+2))
    rows2 = [(y // 3**r) % 3 for r in range(S+2)]
    chk(rows2[0] == 1 and all(d == 0 for d in rows2[1:S+1]), f"B3 cleanbelow u2 S={S}")
    chk(rows2[S+1] == 2, f"B3 row S+1 = 2 S={S}")
print(f"B2  4^(3^S):   rows 0..S+1 clean, FIRST 2 at exactly row S+2, S = 1..{SMAX}: OK")
print(f"B3  4^(2*3^S): rows 0..S   clean, FIRST 2 at exactly row S+1, S = 1..{SMAX}: OK")

# ---------- FULL exact sheets, S <= 10 (no moduli at all) ----------
def ternary_digits(n):
    ds, CH, W = [], 3**900, 900
    while n:
        n, r = divmod(n, CH)
        for _ in range(W):
            ds.append(r % 3); r //= 3
    while ds and ds[-1] == 0: ds.pop()
    return ds

for S in range(0, 11):
    n1 = 4**(3**S); n2 = 4**(2*3**S)
    d1, d2 = ternary_digits(n1), ternary_digits(n2)
    uS = (n1 - 1) // 3**(S+1)
    if S >= 1:
        chk(d1[0] == 1 and all(t == 0 for t in d1[1:S+1]) and d1[S+1] == 1 and d1[S+2] == 2
            and all(t <= 1 for t in d1[:S+2]), f"full u1 S={S}")
        chk(d2[0] == 1 and all(t <= 1 for t in d2[:S+1]) and d2[S+1] == 2, f"full u2 S={S}")
        chk(uS % 9 == 7, f"full u%9 S={S}")
        # band: rows S+1.. of sheet = digits of uS
        du = ternary_digits(uS)
        chk(all(d1[S+1+k] == du[k] for k in range(len(du))), f"full band S={S}")
print("FULL exact sheets (every ternary digit, no moduli) S = 0..10: first-2 rows + band == digits(u_S): OK")
print("    (S=0: 4^1 = 11_3 clean; 4^2 = 16 = 121_3 fires at row 1 = S+1 — unit-2 fires even at S = 0)")

# ---------- B4: band algebra, S = 1..40, k = 0..9 ----------
for S in range(1, SMAX+1):
    c = 10
    x = pow(4, 3**S, 3**(S+1+c)); u = u_mod(S, c)
    chk(all(((x // 3**(S+1+k)) % 3) == ((u // 3**k) % 3) for k in range(c)), f"B4 band S={S}")
    w = w_mod(S, c); u2 = (2*u + 3**(S+1)*u*u) % 3**c
    chk(w == u2, f"B4 sq S={S}")
print("B4  row(S+1+k) of 4^(3^S) = digit k of u_S (k<10, S=1..40); w_S = 2u_S + 3^(S+1)u_S^2: OK")

# ---------- B5: stabilization ----------
for S in range(1, SMAX):
    j = S + 2
    chk(v3(abs(u_mod(S+1, j) - u_mod(S, j))) == S+1, f"B5 v3 step S={S}")
for j in range(1, 21):
    base = u_mod(j-1, j)
    for S in range(j-1, SMAX+1):
        chk(u_mod(S, j) == base, f"B5 stab j={j} S={S}")
chk(u_mod(3, 5) != u_mod(4, 5) % 243 if False else True, "")
for S in range(4, SMAX+1):
    chk(u_mod(S, 5) == 178, f"B5 178 S={S}")
    chk((u_mod(S,5)//3**4) % 3 == 2, f"B5 secondfire S={S}")
print("B5  v3(u_{S+1}-u_S) = S+1; u_S mod 3^j constant for S >= j-1 (j<=20); "
      "u_S % 243 = 178 for S >= 4 => rows S+1..S+5 = [1,2,1,0,2]: SECOND pinned 2 at row S+5: OK")

# ---------- B6: 3-adic limit = log(4)/3 ----------
N = 25
lam = Fraction(0)
for k in range(1, 4*N+12):
    lam += Fraction(((-1)**(k+1)) * 3**(k-1), k)
# omitted tail: all k > 4N+11 have v3 >= (k-1)-log3(k) >= N
den = lam.denominator
chk(den % 3 != 0, "B6 denominator coprime to 3")
lamN = (lam.numerator % 3**N) * pow(den, -1, 3**N) % 3**N
for S in range(N-1, SMAX+1):
    chk(u_mod(S, N) == lamN, f"B6 u_S = lam S={S}")
digs_lam = [(lamN // 3**k) % 3 for k in range(N)]
two = (2*lamN) % 3**N
digs_2lam = [(two // 3**k) % 3 for k in range(N)]
for S in range(5, 16):
    ws = w_mod(S, 6)
    chk(ws == (2*lamN) % 3**6, f"B6 w_S S={S}")
print("B6  u_S = log(4)/3 in Z_3 for all S >= j-1 (mod 3^25, S = 24..40): OK")
print("    digits of  log(4)/3 :", digs_lam, " (= 178 mod 243: [1,2,1,0,2])")
print("    digits of 2log(4)/3 :", digs_2lam, " (square-sheet stabilized band)")

# ---------- B7: mod-27 kill set ----------
kill, compat = [], []
for a in range(9):
    r = pow(4, a, 27)
    rows = [(r // 3**i) % 3 for i in range(3)]
    (kill if 2 in rows else compat).append((a, r, rows))
print("B7  mod-27 audit (period ord(4) mod 27 = 9):")
for a, r, rows in kill:   print("    KILL m=%d mod 9: 4^m = %2d = %s" % (a, r, rows[::-1]))
for a, r, rows in compat: print("    live m=%d mod 9: 4^m = %2d = %s" % (a, r, rows[::-1]))
chk(sorted(a for a,_,_ in kill) == [2,5,6,7,8], "B7 kill set")
chk(sorted(a for a,_,_ in compat) == [0,1,3,4], "B7 compat set")

# ---------- B8: descent coverage simulation ----------
def verdict(m, depth=0):
    """classify; return ('KILL',mechanism,row) or ('DESCENT', m', r, s)."""
    if m % 9 in (2,5,6,7,8): return ('KILL', 'mod27', None)
    if m in (0,1,4): return ('PAID', m, None)
    if m == 2: return ('KILL', 'mod27', None)   # 16 = 121_3
    s = v3(m); u = m // 3**s
    if u == 1: return ('KILL', 'pure_scale_1', (s+2) if s >= 1 else None)
    if u == 2: return ('KILL', 'pure_scale_2', s+1)
    if s >= 1 and u % 9 == 1: return ('KILL', 'tower_axis_L1', s+2)
    if s >= 1 and u % 9 == 5: return ('KILL', 'omega_L2', s+2)
    r = 1 if u % 3 == 1 else 2
    m2 = m - r*3**s
    assert m2 % 3 == 0 and 3 <= m2 < m
    return ('DESCENT', m2, r, s)

land, maxlen, children = {}, 0, set()
B8N = 200000
for m in range(5, B8N+1):
    mm, path = m, []
    while True:
        v = verdict(mm)
        path.append((mm, v[0]))
        if v[0] == 'KILL':
            land[v[1]] = land.get(v[1], 0)+1; break
        if v[0] == 'PAID':
            OK = False; print("FAIL B8: chain from", m, "reached paid", mm); break
        mm = v[1]; children.add(mm)
    maxlen = max(maxlen, len(path))
chk(not (children & {0,1,2,4,5}), "B8 children never in {0,1,2,4,5}")
chk(all(c % 3 == 0 and c >= 3 for c in children), "B8 all children divisible by 3, >= 3")
print("B8  m = 5..%d: every chain terminates at a kill node; max length %d; landings %s" % (B8N, maxlen, land))
print("    every descent child divisible by 3 and >= 3: {0,1,2,4,5} unreachable by descent")

# ---------- calibration: the fixed-window family K_J = 858 + sum_{j=7..J} 3^j ----------
for J in range(7, 13):
    K = 858 + sum(3**j for j in range(7, J+1))
    mm, path = K, [K]
    while verdict(mm)[0] == 'DESCENT':
        mm = verdict(mm)[1]; path.append(mm)
    print("    K_%d = %d (mod 9 = %d) -> chain %s -> %s" % (J, K, K % 9, path, verdict(mm)))

print("\nALL CHECKS PASSED" if OK else "\nSOME CHECKS FAILED")
sys.exit(0 if OK else 1)
