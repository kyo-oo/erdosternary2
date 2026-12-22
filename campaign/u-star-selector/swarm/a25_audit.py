#!/usr/bin/env python3
"""A25 — FAST VERIFY of the A02 R7 spine-window finding (Wave A quick auditor).

Law under test, m = c + 3^k*j, V_c := 4^c*u*  (I29 SPINE, I14 drop law, A02 R7):
  ROW FORM:   rows k+1..2k+1 of 4^m == digits 0..k of j*V_c, carry-free
              (task's conservative statement: rows k+1..2k-5).
  LEVEL FORM: register window (rows L+1..L+6 of 4^m) == sliding window of j*V_c
              for L in [k, 2k-5]; feed (row L+7) == u*-stream digit for L in [k, 2k-6].
  BREAK:      first mismatch row s* = 2k+2 iff 3∤j — boundary law
              row 2k+2 = digit_{k+1}(jV_c) + digit_0(4^c·j^2·u*^2/2) mod 3,
              correction = 2·(j mod 3)·(4^c mod 3) ≠ 0 iff 3∤j;  3|j ⇒ 2k+2 clean, break later.
  DROP:       rho(c,j) := first i with digit_i(j*V_c)=2;  rho ≤ k ⇒ drop(4^m) = k+1+rho.

u* built INDEPENDENTLY: u_L = (4^(3^L)-1)/3^(L+1) at L=100 (u_L ≡ u* mod 3^(L+1)),
cross-checked against I14-data.json digits60. 500 random (c,k,j), k=8..25, c∈{0,1,4},
plus the R7 witness m = 822643*3^40.
"""
import json, random
from collections import Counter, defaultdict

P = [3**i for i in range(210)]
def digit(x, p): return (x // P[p]) % 3
def v3(n):
    v = 0
    while n and n % 3 == 0: n //= 3; v += 1
    return v

# ---- u*, independent construction + stabilization + two-method check vs I14 file ----
def u_of(L, D):  # u* to D digits via u_L = (4^(3^L)-1)/3^(L+1)
    return ((pow(4, 3**L, P[L + 1 + D]) - 1) // P[L + 1]) % P[D]
u_star = u_of(100, 100)
assert u_star % 3 == 1, "u* != 1 mod 3"
assert u_of(80, 100) % P[81] == u_star % P[81], "u_L stabilization (Law 6) fails"
Jf = json.load(open('/home/z/my-project/swarm/I14-data.json'))
u60_file = sum(d * P[i] for i, d in enumerate(Jf['u_star']['digits60']))
print(f"[u*] independent u_100 vs I14-data.json digits60: {'MATCH' if u_star % P[60] == u60_file else 'MISMATCH'}")

def audit(c, k, j, top_extra=14):
    m = c + j * P[k]
    top = 2 * k + 2 + top_extra            # scan rows k+1..top
    MOD = P[top + 1]
    Wm = pow(4, m, MOD)
    jV = (j * pow(4, c, MOD) * u_star) % MOD          # digits of j*V_c = j*4^c*u*
    ok_claim = all(digit(Wm, s) == digit(jV, s - k - 1) for s in range(k + 1, 2 * k - 4))   # rows k+1..2k-5
    ok_full  = all(digit(Wm, s) == digit(jV, s - k - 1) for s in range(k + 1, 2 * k + 2))  # rows k+1..2k+1
    s_break = next((s for s in range(k + 1, top + 1) if digit(Wm, s) != digit(jV, s - k - 1)), None)
    Lmax = top - 6
    L_win = next((L for L in range(k, Lmax + 1) if (Wm // P[L + 1]) % 729 != (jV // P[L - k]) % 729), None)
    L_feed = next((L for L in range(k, Lmax + 1) if digit(Wm, L + 7) != digit(jV, L + 6 - k)), None)
    quad0 = (pow(4, c, 3) * (j * j % 3) * (u_star * u_star % 3) * 2) % 3   # digit_0 of 4^c·j²·u*²/2
    bnd_ok = digit(Wm, 2 * k + 2) == (digit(jV, k + 1) + quad0) % 3       # I29 BOUNDARY
    jVc = (j * pow(4, c, P[100]) * u_star) % P[100]
    rho = next((i for i in range(90) if digit(jVc, i) == 2), 90)
    drop = next((i for i in range(top + 1) if digit(Wm, i) == 2), None)
    return dict(c=c, k=k, j=j, ok_claim=ok_claim, ok_full=ok_full, s_break=s_break,
               win_last=(L_win - 1 if L_win is not None else None),
               feed_last=(L_feed - 1 if L_feed is not None else None),
               bnd_ok=bnd_ok, rho=rho, drop=drop,
               drop_ok=(rho > k) or (drop == k + 1 + rho))

random.seed(2525)
res = [audit(random.choice((0, 1, 4)), random.randint(8, 25), random.randint(1, 10**6)) for _ in range(500)]

n_claim = sum(r['ok_claim'] for r in res)
n_full = sum(r['ok_full'] for r in res)
n_bnd = sum(r['bnd_ok'] for r in res)
neg = [r for r in res if r['s_break'] is not None and r['s_break'] < 2 * r['k'] + 2]
w_ex = sum(r['win_last'] == 2 * r['k'] - 5 for r in res)      # window last-good exactly 2k-5
f_ex = sum(r['feed_last'] == 2 * r['k'] - 6 for r in res)
w_ok = sum(r['win_last'] is None or r['win_last'] >= 2 * r['k'] - 5 for r in res)
f_ok = sum(r['feed_last'] is None or r['feed_last'] >= 2 * r['k'] - 6 for r in res)
app = [r for r in res if r['rho'] <= r['k']]
n_drop = sum(r['drop_ok'] for r in app)
print(f"[500 random (c,k,j), k=8..25] 3∤j: {sum(v3(r['j'])==0 for r in res)} | 3|j: {sum(v3(r['j'])>0 for r in res)}")
print(f"[rows]   law on k+1..2k-5: {n_claim}/500 | FULL spine k+1..2k+1: {n_full}/500 | early break (<2k+2): {len(neg)}")
print(f"[break]  boundary law at row 2k+2 (digit_(k+1)(jV_c)+digit_0(4^c j^2 u*^2/2)): {n_bnd}/500")
off = defaultdict(Counter)
for r in res:
    d = (r['s_break'] - (2 * r['k'] + 2)) if r['s_break'] is not None else '>=15 (beyond scan)'
    off[v3(r['j'])][d] += 1
for w in sorted(off): print(f"         v3(j)={w}: break offset s*-(2k+2) → {dict(off[w])}")
print(f"[levels] window last-good L == 2k-5: {w_ex}/500 (never <2k-5: {w_ok}/500) | feed last-good L == 2k-6: {f_ex}/500 (never <: {f_ok}/500)")
print(f"[drop]   rho≤k: {len(app)}/500, drop==k+1+rho: {n_drop}/{len(app)} | rho>k (deep/all-order zone): {500-len(app)}")
for r in neg[:5]: print("   EARLY BREAK (FALSIFIER):", r['c'], r['k'], r['j'], r['s_break'])

# ---- R7 witness ----
w = audit(0, 40, 822643)
print(f"[witness 822643·3^40] rho={w['rho']} drop={w['drop']} (=k+1+rho={41+w['rho']}) | win last-good L={w['win_last']} "
      f"(2k-5=75) | feed last-good L={w['feed_last']} (2k-6=74) | first break row s*={w['s_break']} (2k+2=82) "
      f"| boundary law: {w['bnd_ok']} | full spine rows 41..81: {w['ok_full']}")
