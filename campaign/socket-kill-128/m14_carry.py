#!/usr/bin/env python3
"""M14 (D7b) — the x-(u*) serial-multiplication carry transducer, base 3, LSB-first.
Carry update:  c' = (c + d*A - e)/3,  e = (c + d*A) mod 3,  d in {0,1,2}, c_0 = 0.
Semantics: c_w(x) = (A*x - y_w)/3^w,  y_w = (A*x) mod 3^w  ->  c_w = A*s - t,
s,t in [0,1) cap Q.  Engines: A (direct prefix enumeration), B (numpy two-limb),
C (rational exact closure).  All numbers below are receipts of this run."""
import numpy as np

PREC = 132; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
USTAR = L4 // 3

def tern(x, n):
    d = []
    for _ in range(n): d.append(x % 3); x //= 3
    return d

print("="*70); print("M14 CARRY ENGINE — u* = log(4)/3 in Z_3 (ladder to 3^132)"); print("="*70)
assert USTAR % 3 == 1 and USTAR % 9 == 7 and USTAR % 2187 == 664
DIG = "121022010212101121000120012010002120112102000111102110102201"
assert ''.join(map(str, tern(USTAR, 60))) == DIG
assert USTAR % 3**20 == 235352482
print("[0] u* receipts: =1 mod 3, =7 mod 9, =664 mod 2187, digits[0..59] match,")
print("    u* mod 3^20 = 235352482  [DOSSIER's 221734132 is a WRONG constant — corrected here]")

# sqrt(7) in Z_3 — second irrational (provably: 7 not a rational square)
r = 1
for e in range(2, 92):
    Me = 3**e
    r = (r + 7 * inv(r, Me)) % Me
    r = (r * inv(2, Me)) % Me
assert (r*r) % 3**88 == 7 % 3**88 and r % 3 == 1
SQ7 = r
print("[0b] sqrt(7) in Z_3: r^2 = 7 mod 3^88, r = 1 mod 3  (2nd irrational) OK")

# ---------- Engine A: direct prefix enumeration (pure python) ----------
def frontier_py(U, w, N):
    """C_w = { c_w(x) mod 3^N : 0 <= x < 3^w },  c_w(x) = (U*x mod 3^{w+N}) // 3^w."""
    Q = 3**(w + N); Qw = 3**w
    s = set()
    for x in range(Qw):
        s.add((U * x) % Q // Qw)
    return s

print("\n[1] CARRY FRONTIER |C_w| for alpha = u* (engine A, N = w+2):")
for w in range(0, 12):
    N = w + 2
    print("    w=%2d: |C_w| = %8d   3^w = %8d   %s"
          % (w, len(frontier_py(USTAR % 3**(w+N), w, N)), 3**w,
             "EXACT 3^w" if len(frontier_py(USTAR % 3**(w+N), w, N)) == 3**w else "MISMATCH"))
# stability in N
for w in (8, 10):
    for N in (w+2, w+4, w+6):
        print("    stability w=%d N=%d: |C_w|=%d (3^w=%d)" % (w, N, len(frontier_py(USTAR % 3**(w+N), w, N)), 3**w))

# ---------- Engine B: numpy two-limb ----------
def frontier_np(Ufull, w, N):
    total = w + N; b = (total + 1)//2
    B = 3**b; U = Ufull % 3**total
    U1 = np.uint64(U % B); U2 = np.uint64(U // B)
    x = np.arange(3**w, dtype=np.uint64)
    lo = (U1 * x) % np.uint64(3**total)          # U1*x < 3^(b+w) <= 3^39 ok
    hi = ((U2 * x) % np.uint64(B)) * np.uint64(B) # < 3^(total)
    c = ((lo + hi) % np.uint64(3**total)) // np.uint64(3**w)
    return np.unique(c)

print("\n[2] CARRY FRONTIER for alpha = u* (engine B, numpy, N = w+2):")
for w in range(12, 15):
    N = w + 2
    cs = frontier_np(USTAR, w, N)
    print("    w=%2d: |C_w| = %9d   3^w = %9d   %s"
          % (w, len(cs), 3**w, "EXACT 3^w" if len(cs) == 3**w else "MISMATCH"))
# cross-check engines A/B at w = 11, full precision N = 13
ca = frontier_py(USTAR % 3**24, 11, 13); cb = set(frontier_np(USTAR, 11, 13).tolist())
print("    A/B cross-check w=11 N=13: identical =", ca == cb, "(|C|=%d)" % len(ca))
# nesting C_v (subset) C_w as Z_3 elements: c_v(x) = c_w(x*3^{w-v}) mod 3^N
ok = all(((USTAR % 3**(v+N)) * x) % 3**(v+N) // 3**v ==
         ((USTAR % 3**(w+N)) * (x * 3**(w-v))) % 3**(w+N) // 3**w
         for v, w, N in [(5, 6, 18), (7, 9, 16), (4, 11, 15)]
         for x in range(3**v))
print("    nesting C_v <= C_w (c_v(x) = c_w(x*3^{w-v})), spot triples:", ok)

# second irrational
print("\n[3] alpha = sqrt(7) (irrational): |C_w| (engine B):")
for w in range(10, 14):
    cs = frontier_np(SQ7, w, w + 2)
    print("    w=%2d: |C_w| = %8d  3^w = %8d  %s"
          % (w, len(cs), 3**w, "EXACT 3^w" if len(cs) == 3**w else "MISMATCH"))

# ---------- density of carries ----------
print("\n[4] density: C_w(u*) mod 3^v coverage (w = 13):")
cs = frontier_np(USTAR, 13, 15)
for v in range(1, 12):
    cov = len(set((cs % np.uint64(3**v)).tolist()))
    print("    v=%2d: covered %6d / %6d = %.4f" % (v, cov, 3**v, cov/3**v))

# ---------- rational closures ----------
print("\n[5] RATIONAL alpha = p/q: exact carry closure (fractions):")
def rat_carries(p, q):
    assert q % 3 != 0 and q != 0 and p != 0
    iq = inv(q, 3)
    seen = {0}; fr = [0]
    while fr:
        nf = []
        for kk in fr:
            for d in (0, 1, 2):
                t = kk + d*p
                e = (t * iq) % 3
                assert (t - e*q) % 3 == 0
                k2 = (t - e*q)//3
                if k2 not in seen:
                    seen.add(k2); nf.append(k2)
        fr = nf
    return seen
for (p, q) in [(1,2), (-1,2), (5,2), (1,7), (22,7), (2,1), (10,1), (7,1), (100,7)]:
    S = rat_carries(p, q)
    mx = max(abs(k) for k in S)
    print("    alpha = %d/%d: |C_inf| = %3d, carries = k/q with |k| <= %d  "
          "(bound |p|+q = %d, 2(|p|+q)+1 = %d)  %s"
          % (p, q, len(S), mx, abs(p)+q, 2*(abs(p)+q)+1,
             "CLOSED" if mx <= abs(p)+q else "OVER BOUND"))

# ---------- rational alpha: periodic output on integer input ----------
print("\n[6] rational alpha=1/2, input j=5 (eventually-zero digits): output stream:")
def sim_rat(p, q, j, W):
    iq = inv(q, 3); c = 0; out = []
    js = j
    for w in range(W):
        d = js % 3; js //= 3
        e = ((c + d*p) * iq) % 3
        out.append(e)
        c = (c + d*p - e*q)//3
    return out, c
out, c = sim_rat(1, 2, 5, 30)
val = sum(o*3**i for i, o in enumerate(out)) % 3**30
# 5/2 mod 3^30:
target = (5 * inv(2, 3**30)) % 3**30
print("    digits:", ''.join(map(str, out[:12])), "... tail all", out[20],
      "| value = 5/2 mod 3^30:", val == target, "| carries cycle at", c)
print("    => ultimately periodic stream = rational output; rider orbit periodic.")

# ---------- irrational alpha: rider self-avoidance ----------
print("\n[7] u*: carry orbit of integer rider j, w = 0..44 (self-avoidance):")
def orbit(j, W=45, N=60):
    seen = {}
    for w in range(W):
        Q = 3**(w + N)
        c = (USTAR % Q * j) % Q // 3**w
        seen[w] = c
    return seen
bad = 0
for j in list(range(1, 65)) + [679, 2037, 6111, 4111, 12333, 3495775, 94385925, 1515312610, 68728276381]:
    o = orbit(j)
    if len(set(o.values())) != len(o): bad += 1; print("    REVISIT at j =", j)
print("    riders j=1..64 + 9 champions: all 45 carries pairwise distinct:", bad == 0)
print("    (revist would force u* in Q — banked false; orbit provably injective)")
print("\nDONE")
