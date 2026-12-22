# M12 part 1: THE 1-FORM BANKED CASE (reference pattern).
# (i)   the six pins rho_inf(m), the tower lock v_3(2u*c_s - m) = s+1+delta  (delta bounded?)
# (ii)  the window-word freeze 8*win1 == (m^2-4)*3^(s+1) mod 3^(2s+1)
# (iii) first-fire row receipts (spot, sigma <= 8)
# (iv)  the naive single-form trade on champions: v_3(j u* - c_w) vs log_3(c_w)  (the TIE)
import time
from m12_core import USTAR, USTAR_INV, digits3

K = 90
MOD = 3**K
def v3(x, cap=K):
    if x == 0: return cap
    v = 0
    while x % 3 == 0 and v < cap: x //= 3; v += 1
    return v

SIX = [1, -1, 5, -5, 7, -7]
inv2 = pow(2, -1, MOD)
pins = {m: (m * inv2 % MOD) * USTAR_INV % MOD for m in SIX}
for m in SIX:
    u = pins[m]
    print("pin rho(m=%+d) = ...%s  (u mod 3^10 = %s)" % (m, str(u)[-8:], u % 3**10))
print("pin u mod 3 (three-free):", {m: pins[m] % 3 for m in SIX})

# (i) tower lock: v_3(2 u c_s - m), c_s = (4^(3^s)-1)/3^(s+1)
print("\n(i) tower lock v_3(2u*c_s - m) - (s+1)  [the per-level relative precision delta]:")
print("    s : " + "  ".join("m=%+d" % m for m in SIX))
for s in range(1, 56):
    q = 30                                  # measure delta up to 30
    N = s + 1 + q + 2
    A = pow(4, 3**s, 3**(N+s+1))           # need c_s mod 3^N: A mod 3^(N+s+1)
    cs = (A - 1) // 3**(s+1) % 3**N         # exact: v3(A-1) = s+1 (LTE)
    row = []
    for m in SIX:
        u = pins[m] % 3**N
        val = (2*u*cs - m) % 3**N
        d = v3(val, cap=N) - (s+1)
        row.append(d)
    if s % 5 == 0 or s <= 3 or max(abs(d) for d in row) != 0:
        print("   %2d : %s" % (s, "  ".join("%+3d" % d for d in row)))

# (ii) window freeze: the digits s+1..2s of windowFirst = (4^(3^s u)-1)/3^(s+1)
#     spell the FIXED word (m^2-4)/8 mod 3^s; and the EDGE digit of
#     windowSecond = floor(windowFirst/3^(s+1)) at position s+s%2 is TWO.
print("\n(ii) window-word freeze: win1//3^(s+1) == (m^2-4)/8 mod 3^s; edge digit:")
inv8 = pow(8, -1, 3**40)
for s in range(1, 13):
    row = []; edge = []
    for m in SIX:
        u = pins[m]
        N = 3*s + 5
        E = (3**s * (u % 3**(2*s+3))) % 3**(N-1)   # K mod 3^(N-1), one spare digit
        A = pow(4, E, 3**N)
        win1 = (A - 1) // 3**(s+1)
        word = (win1 // 3**(s+1)) % 3**s
        target = ((m*m - 4) * inv8) % 3**s
        row.append(word == target)
        win2 = win1 // 3**(s+1)
        ed = (win2 // 3**(s + s % 2)) % 3
        edge.append(ed == 2)
    print("    s=%2d : word %s | edge %s" %
          (s, "  ".join("OK " if r else "FAIL" for r in row),
           "  ".join("OK " if r else "FAIL" for r in edge)))

# (iii) first-fire receipts (spot check, sigma <= 6): digit3(4^(3^s u))(row) == 2, first time
def first2(base_mod, x, caprow):
    for r in range(0, caprow):
        if (x // 3**r) % 3 == 2: return r
    return None
print("\n(iii) first ternary-two row of 4^(3^s*u) (pin u), claimed laws:")
print("     m=+1,+7,-5: s+1 | m=+5: 7 (s=0), s+2 (s>=1) | m=-1: 3s+2+s%2 | m=-7: 0->4,1->5,2->10, 3s+2+s%2")
for s in range(0, 7):
    N = 3*s + 8
    for m in SIX:
        u = pins[m]
        E = (3**s * (u % 3**(N-1-s))) % 3**(N-1)
        A = pow(4, E, 3**N)
        r = first2(None, A, N)
        if m in (1, 7, -5): claim = s + 1
        elif m == 5: claim = 7 if s == 0 else s + 2
        elif m == -1: claim = 3*s + 2 + s % 2
        else: claim = 4 if s == 0 else 5 if s == 1 else 10 if s == 2 else 3*s + 2 + s % 2
        tag = "OK" if r == claim else "MISMATCH"
        if tag != "OK": print("    s=%d m=%+d: first2=%s claim=%d %s" % (s, m, r, claim, tag))
print("    (all OK unless MISMATCH lines printed)")

# (iv) naive single-form trade on champions: v_3(j u* - c_w) vs log_3(c_w)
print("\n(iv) naive single-form trade (champions): w : j : v_3(j u* - c_w) : log_3 c_w : w - log_3 2")
print("    plus zero-run structure of the clean tail (exc_w = v_3((j u* - c_w)/3^w), w < D(j))")
import math
CH = [(20, 2037), (22, 4111), (27, 5215), (30, 140805), (33, 2729236), (45, 3495775),
      (48, 94385925), (57, 1515312610), (61, 68728276381)]
for wD, j in CH:
    N = 90
    x = (j*USTAR) % 3**N
    cw = x % 3**wD
    tail = x // 3**wD
    excs = []
    t = tail
    w = wD
    digs = []
    for i in range(N - wD):
        digs.append(t % 3); t //= 3
    # zero-run profile inside the clean part (digits of x below wD are clean 0/1)
    d = [ (x // 3**i) % 3 for i in range(wD) ]
    # exc_w for each w < wD: leading zeros of stream above w
    exc = 0; run = 0; best = 0
    for i in range(wD-1, -1, -1):
        if d[i] == 0: run += 1; best = max(best, run)
        else: run = 0
    print("    D=%2d j=%11d: v3(form)=%d, log3(c_D)=%.3f (max %.3f), max zero-run in clean word=%d, tail digit_D=%d"
          % (wD, j, wD, math.log(cw,3), wD - math.log(2,3), best, digs[0] if digs else -1))
