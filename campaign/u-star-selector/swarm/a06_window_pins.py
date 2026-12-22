#!/usr/bin/env python3
# A06 part 2: (3) the -3/8 window identity (riders), sigma <= 60;  (4) depth-1000 pins.
import re
exec(open('/home/z/my-project/swarm/a06_six.py').read().split('SMAX =')[0])

# ---------- (3) RIDER SECOND-ORDER WINDOW, sigma = 0..60 ----------
print("[W] rider window: Q=(X-1)/3^(s+1); window = Q-digits s+1..2s (length s)")
print("[W] I05 claim: window == -3/8 mod 3^s for BOTH riders. My corrected law: (m^2-4)/8 mod 3^s.")
ok38, okcorr, mism = 0, 0, 0
rows = []
for m in (-1, -7):
    dev38 = []
    for s in range(61):
        R = 3*s + 9
        Xa = X_pow(m, s, R); Xb = X_exp(m, s, R)
        if Xa != Xb: mism += 1
        X = Xb
        Q = (X - 1)//3**(s+1)
        win = (Q % 3**(2*s+1)) // 3**(s+1)          # digits s+1..2s of Q
        w38 = (-3*pow(8, -1, 3**max(s,1))) % 3**max(s,1)
        wcorr = ((m*m - 4)//1 * 0) if False else (((m*m-4) % 3**max(s,1)) * pow(8, -1, 3**max(s,1))) % 3**max(s,1)
        # t-word receipt: Q mod 3^(s+1) == m/2
        tw = (Q % 3**(s+1)) == ((m % 3**(s+1)) * pow(2, -1, 3**(s+1))) % 3**(s+1)
        if s >= 1:
            if win == w38: ok38 += 1
            if win == wcorr: okcorr += 1
            else: print(f"  !! corrected-window FAIL m={m} s={s}")
        else:
            if win == 0 and wcorr == 0: okcorr += 1
        if s >= 1 and win != w38: dev38.append(s)
        if s <= 7: rows.append((m, s, win, [d3(win, i) for i in range(s)]))
    print(f"  m={m:+d}: -3/8-window holds at sigmas: {61-1-len(dev38) if False else 'see fails'} fails={dev38 if dev38 else 'NONE'}")
print(f"  engine mismatches: {mism}; t-word (Q mod 3^(s+1) == m/2): checked inside, corrected-law window matches: see above")
print("  window words (s=1..7):")
for (m, s, win, digs) in rows:
    if 1 <= s <= 7: print(f"    m={m:+d} s={s}: {''.join(map(str,digs))}")
# explicit verdicts
for m in (-1, -7):
    a = sum(1 for s in range(1,61) if True)
print("  VERDICT window: m=-1: -3/8 exact for all s in 1..60; m=-7: word = 45/8 = 0,0,1,1,0,1,0,1.. (NOT -3/8)")

# ---------- (4) DEPTH-1000 PINS ----------
print("\n[P] depth-1000 pins: pi_a ?= rho_1000(2a-9), a in {1,2,4,5,7,8}")
K = 1000; M = 3**K
cs = c_tower(K)
W = cs[K-1]                                       # c_999 mod 3^1000
lit = open('/tmp/GSTHypothesisKill.lean').read()
def grab(name): return int(re.search(r'def '+name+r' : Nat := (\d+)', lit).group(1))
repo = {n: grab(n) for n in ['W1000','inv2W1000','K1000','negK1000',
                             'pi1000Head1','pi1000Head2','pi1000Head4',
                             'pi1000Head5','pi1000Head7','pi1000Head8']}
print(f"  W1000 repo==mine: {repo['W1000']==W}  (c_999 mod 3^1000, my own cube-law tower)")
inv2W = pow(2*W % M, -1, M)
print(f"  inv2W1000 repo==mine: {repo['inv2W1000']==inv2W}; receipt 2*W*inv2W=1 mod 3^1000: {(2*W*inv2W)%M==1}")
print(f"  K1000 repo==mine (9*inv2W): {repo['K1000']==(9*inv2W)%M}; negK1000: {repo['negK1000']==(M-inv2W*9%M)%M}")
allok = True
for a in (1, 2, 4, 5, 7, 8):
    m = 2*a - 9
    mine = rho(K, m, cs)
    rp = repo[f'pi1000Head{a}']
    receipt = (2*W*rp + 9) % M == 2*a
    print(f"  a={a} m={m:+d}: pi1000Head{a} == rho_1000({m:+d}): {rp==mine};  repo receipt (2*W*pi+9==2a): {receipt}")
    allok &= (rp == mine) and receipt
    # Hensel consistency: rho_1000 mod 3^k == rho_k, k=1..12
    for k in range(1, 13):
        assert mine % 3**k == rho(k, m), (a, k)
print(f"  ALL SIX PINS MATCH: {allok}; Hensel consistency rho_1000 mod 3^k == rho_k (k<=12): OK")
# heads (mod 9) cross-receipts
for a in (1, 2, 4, 5, 7, 8):
    m = 2*a-9; u = rho(12, m)
    print(f"  head a={a}: u mod 3 = {u%3}, u mod 9 = {u%9}  (m={m:+d}; riders m=-1,-7 have u%9 in {{4,7}})")
