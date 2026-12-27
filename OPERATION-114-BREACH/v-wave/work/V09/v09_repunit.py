# v09_repunit.py — SEAT V09: repunit conjugacy within the ladder framework.
# repunits rho_t = (3^t-1)/2 = 11..1_3 (t ones).
# Claims:
#  (R1) LTE companion: v3(2*4^{rho_{t+1}} + 1) = t+2 EXACTLY  [proof: 2rho_{t+1}+1 = 3^{t+1},
#       4*4^{2rho_{t+1}} = 4^{3^{t+1}} = (2y-1)(2y+1)+1 with y=4^{rho_{t+1}};
#       v3(4^{3^{t+1}}-1) = t+2 (LTE), 3 | (2y+1) only]
#  (R2) all-ones prefix: 4^{rho_{t+1}} = 4^{3rho_t+1} = rho_{t+2} (mod 3^{t+2})   [Theorem D]
#  (R3) hence rho_t in F1 at depth t: the F1 face of the repunit is quiet with an
#       ALL-ONES prefix of length t+2.
#  (R4) T-window self-similarity: T_{1,1,rho_t} = (4^{rho_{t+1}}-4)/9 = rho_t (mod 3^t)
#       — the ladder rung of the repunit face has window = the repunit itself.
#  (R5) u*-window conjugacy: 4*u* * E_1(rho_t) = 1 (mod 3^t)  (T = 4 rho_t u* E_1 = rho_t)
#  (R6) pure-window warp depth: v3(4 rho_t u* - rho_t) = v3(E_1(rho_t)-1) — the u*-window
#       saturates (is all-ones) only to this depth < t: THE KF-08 caveat exhibited.
#  (R7) eps=0 repunit faces 4^{3rho_t} = 4^{rho_{t+1}}/4.
#  (R8) death rows: first 2 in 4^{rho_{t+1}} vs the u*-socket prediction 2+D(4 rho_t u*).
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V06')
from ladder_engine import v3, ustar_mod, digs

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond
UC = {}
def U(D):
    if D not in UC: UC[D] = ustar_mod(D)
    return UC[D]

def rho(t): return (3**t - 1) // 2

def F_mod(Y, N):
    """F(Y) = (exp3(Y)-1)/Y = sum_k Y^k/(k+1)! mod 3^N."""
    M = 3**N
    vy = v3(Y)
    total = 0; fact = 1
    for k in range(0, 2*N + 10):
        v = k*vy - v3(fact)
        if v >= N:
            fact *= (k + 2); continue
        den = (fact // 3**v3(fact)) % M
        total = (total + pow(Y // 3**vy, k, M) * pow(3, v, M) % M * pow(den, -1, M)) % M
        fact *= (k + 2)
    return total % M

# ---------- R1: LTE companion ----------
for t in range(1, 26):
    y = pow(4, rho(t+1), 3**(t+6))
    v = v3((2*y + 1) % 3**(t+6))
    chk(f"R1 v3(2*4^rho_{t+1}+1) = {t+2}", v == t + 2, f"got {v}")
# exact big-int second method, t<=12
for t in range(1, 13):
    y = 4**rho(t+1)
    chk(f"R1 exact t={t}", v3(2*y + 1) == t + 2, f"{v3(2*y+1)} vs {t+2}")
print(el(), "R1 LTE companion done, fails =", FAIL[0])

# ---------- R2/R3: Theorem D all-ones prefix ----------
for t in range(1, 41):
    x = pow(4, rho(t+1), 3**(t+3))
    chk(f"R2 4^rho_{t+1} = rho_{t+2} mod 3^{t+2}", x % 3**(t+2) == rho(t+2) % 3**(t+2))
# exact prefix depth delta_t = v3(4^{rho_{t+1}} - rho_{t+2}) for t<=12
depths = []
for t in range(1, 13):
    d = v3(4**rho(t+1) - rho(t+2))
    depths.append((t, d))
    chk(f"R2 depth >= t+2 (t={t})", d >= t + 2, str(d))
print("  exact prefix depths v3(4^{rho_{t+1}}-rho_{t+2}):", depths)
print(el(), "R2 all-ones prefixes done, fails =", FAIL[0])

# ---------- R4: T-window self-similarity ----------
for t in range(1, 26):
    Tt = (pow(4, rho(t+1), 3**(t+4)) - 4) // 9
    chk(f"R4 T_(1,1,rho_{t}) = rho_{t} mod 3^{t}", Tt % 3**t == rho(t) % 3**t,
        f"{Tt % 3**t} vs {rho(t) % 3**t}")
print(el(), "R4 T-window self-similarity done, fails =", FAIL[0])

# ---------- R5/R6: u*-window conjugacy + warp depth ----------
for t in range(2, 21):
    E = F_mod(9 * rho(t) * U(t+3) % 3**(t+3), t)          # E_1(rho_t) mod 3^t (W = 9 rho_t u*)
    chk(f"R5 4u*E_1(rho_{t}) = 1 mod 3^{t}", 4 * U(t) % 3**t * E % 3**t == 1 % 3**t)
# warp depth: v3(E_1(rho_t)-1) = v3(4 rho_t u* - rho_t), t<=13
for t in range(2, 14):
    E = F_mod(9 * rho(t) % 3**(t+4) * U(t+4) % 3**(t+4), t+4)
    lhs = v3(E - 1)
    # second method: pure window vs repunit (exact ints)
    pw = 4 * rho(t) * U(t+4)          # 4 rho_t u* mod 3^{t+4} (an exact integer < 3^{t+4})
    rhs = v3(pw - (rho(t) % 3**(t+4)))
    chk(f"R6 warp depth t={t}", lhs == rhs, f"{lhs} vs {rhs}")
    print(f"  t={t}: v3(E_1(rho_t)-1) = {lhs}, v3(4 rho_t u* - rho_t) = {rhs}, "
          f"leading pure-window rows all-ones to depth {rhs}")
print(el(), "R5/R6 conjugacy + warp done, fails =", FAIL[0])

# ---------- R7: eps=0 repunit faces ----------
for t in range(1, 14):
    x = pow(4, 3*rho(t), 3**(t+4))
    # identity: 4^{3rho_t} = 4^{rho_{t+1}}/4 = rho_{t+2}/4 mod 3^{t+2}
    inv4 = pow(4, -1, 3**(t+2))
    rhs = rho(t+2) % 3**(t+2) * inv4 % 3**(t+2)
    chk(f"R7 4^(3rho_{t}) = rho_{t+2}/4 mod 3^{t+2}", x % 3**(t+2) == rhs)
    # death row of the eps=0 repunit face
    p = 0; y = pow(4, 3*rho(t), 3**40)
    while (y // 3**p) % 3 != 2: p += 1
    print(f"  eps=0 t={t}: first2 at row {p}")
print(el(), "R7 eps=0 faces done, fails =", FAIL[0])

# ---------- R8: death rows of 4^{rho_{t+1}} vs u*-socket prediction ----------
def death_row_pow4(K, cap=90):
    y = pow(4, K, 3**(cap+1))
    p = 0
    while p <= cap and (y // 3**p) % 3 != 2: p += 1
    return p if p <= cap else None
def D_socket(j, cap=90):
    """first i with d_i(j u*) = 2"""
    L = (j % 3**(cap+1)) * U(cap+1) % 3**(cap+1)
    i = 0
    while i <= cap and (L // 3**i) % 3 != 2: i += 1
    return i if i <= cap else None
print("  t : death(4^{rho_{t+1}}) : socket-predict 2+D(4 rho_t u*) : T-death D(4rho_tu*E)...")
for t in range(1, 16):
    dr = death_row_pow4(rho(t+1))
    Dp = D_socket(4 * rho(t))
    print(f"  t={t:2d}: actual first2 of 4^(rho_{t+1}) at row {dr}; "
          f"socket predicts X-row 2+D(4 rho_t u*) = {2 + Dp if Dp is not None else None}")
print(el(), "R8 death rows done")
print("=" * 60)
print(f"V09 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
