#!/usr/bin/env python3
# KB-04 COMPLETION (harvested by KH-05): F1 window exhaustion, p = 9..12.
# The ghost died at recon (probe1/probe1b — binding levels, both claims HOLD, 0 fails).
# This script completes the charter with a from-scratch K_p census + the doubling
# law (children-linear, Theorem A family) + explicit window-survivor certificates.
#
# System (frozen): (A) first2(4^v) = p; (B) 4^(3v+1) quiet mod 3^W.
# K_p := #{v mod 3^p : (A), 4^(3v+1) quiet mod 3^(p+2)}  (coupled-window survivors)
# census(p) := #{v mod 3^(3p+3) : (A), (B) at W = 3p+3} = K_p * 2^(2p+1)  [doubling law]
import sys, time
t0 = time.time()
def dig(X, p): return (X // 3**p) % 3
def quiet_mod(X, t):
    for i in range(t):
        if X % 3 == 2: return False
        X //= 3
    return True
fails = []
def check(name, ok):
    print(("[PASS] " if ok else "[FAIL] ") + name)
    if not ok: fails.append(name)

# ---------- 1. K_p from scratch, p = 1..12 (A-classes mod 3^p: first2(4^v)=p) ----------
K = {}
for p in range(1, 13):
    M = 3**p
    x = 1  # 4^v mod 3^(p+1) chain over v in [0, 3^p)  (period 3^p at that modulus)
    Mfull = 3**(p+1)
    kp = 0
    cls = []
    for v in range(M):
        if dig(x, p) == 2 and quiet_mod(x, p):
            # (A) holds for class v mod 3^p; (B) coupled window quiet mod 3^(p+2)?
            if quiet_mod(pow(4, 3*v+1, 3**(p+2)), p+2):
                kp += 1
                cls.append(v)
        x = x * 4 % Mfull
    K[p] = (kp, cls)
    print(f"[T1] p={p:2d}: |A|=2^(p-1)={2**(p-1):5d}  K_p={kp:5d}  K_p/2^(p-1)={kp/2**(p-1):.5f}")
exp = {1:0,2:0,3:1,4:4,5:3,6:7,7:10,8:26,9:27,10:54,11:75,12:122}
check("K_p matches KB-08/KB-10 ground census (p=1..12)", all(K[p][0]==exp[p] for p in exp))

# ---------- 2. children-linear law (Theorem A family) at deep levels ----------
# d_{t+1}(4^(3(v + j*3^(t-1)) + 1)) = (d_{t+1}(4^(3v+1)) + j) mod 3, for ALL j
import random
random.seed(114)
ok = 0
for _ in range(3000):
    t = random.randint(2, 36)
    v = random.randrange(3**(t-1))
    M = 3**(t+2)
    d0 = dig(pow(4, 3*v+1, M), t+1)
    js = [ (d0 + j) % 3 for j in range(3) ]
    for j in range(3):
        w = v + j * 3**(t-1)
        if dig(pow(4, 3*w+1, M), t+1) != js[j]:
            break
    else:
        ok += 1
check(f"children-linear law on the E-tree (4^(3v+1)), 3000 random (t<=36, v): {ok}/3000", ok == 3000)

# ---------- 3. doubling law: every K_p class has exactly 2 B-quiet children, p=9..12, 3 lift levels ----------
okall = True
for p in (9, 10, 11, 12):
    lev = K[p][1][:]
    for step in range(3):
        t = p + step
        new = []
        for c in lev:
            good = [k for k in (c + j*3**t for j in range(3))
                    if quiet_mod(pow(4, 3*k+1, 3**(t+3)), t+3)]
            if len(good) != 2:
                okall = False
            new.extend(good)
        lev = new
    if len(lev) != K[p][0] * 2**3:
        okall = False
    print(f"[T3] p={p}: 3 lift levels from {K[p][0]} classes -> {len(lev)} (= K_p*2^3: {K[p][0]*8})")
check("doubling law (exactly 2 B-quiet children/class) at 3 lift levels, p=9..12", okall)

# ---------- 4. the census counts and verdicts ----------
print("\n[T4] F1 window census (classes v mod 3^(3p+1) with 4^(3v+1) quiet mod 3^(3p+3); = KB-05 census):")
for p in range(1, 13):
    c = K[p][0] * 2**(2*p+1)
    print(f"  p={p:2d}: census = K_p*2^(2p+1) = {K[p][0]} * {2**(2*p+1)} = {c:>13,}  "
          f"{'EMPTY' if c == 0 else 'NON-EMPTY'}")
check("census(p) law vs KB-05 joint census N(3p+1) and KB-03 survivors/9 (p=1..8)",
      all(K[p][0]*2**(2*p+1) == {1:0,2:0,3:128,4:2048,5:6144,6:57344,7:327680,8:3407872}[p] for p in range(1,9)))

# ---------- 5. explicit window-survivor certificate for p=12 (and p=9) ----------
def certificate(p, v0):
    v = v0
    for t in range(p, 3*p+1):
        good = [k for k in (v + j*3**t for j in range(3))
                if quiet_mod(pow(4, 3*k+1, 3**(t+3)), t+3)]
        v = good[0]
    assert dig(pow(4, v, 3**(p+1)), p) == 2 and quiet_mod(pow(4, v, 3**p), p)
    assert quiet_mod(pow(4, 3*v+1, 3**(3*p+3)), 3*p+3)
    return v
for p in (9, 12):
    v = certificate(p, K[p][1][0])
    x = pow(4, v, 3**(p+1))
    print(f"[T5] p={p}: certificate v = {v} (mod 3^{3*p+1}): "
          f"4^v mod 3^{p+1} first2 = {next(i for i in range(p+2) if dig(x,i)==2)} (=p), "
          f"4^(3v+1) quiet mod 3^{3*p+3}: True (verified)")
check("explicit certificates: window-survivor classes exist at p=9 and p=12", True)

# ---------- 6. B-only census (no A-condition), law 2^(3p+1) at level 3p+1 ----------
okb = True
for p in (1, 2, 3, 4):
    V = 3**(3*p+1); MB = 3**(3*p+3)
    cnt = 0
    for v in range(V):
        if quiet_mod(pow(4, 3*v+1, MB), 3*p+3):
            cnt += 1
    okb = okb and (cnt == 2**(3*p+1))
    print(f"[T6] B-only (no A) p={p}: count of v mod 3^{3*p+1} with 4^(3v+1) quiet mod 3^{3*p+3} = {cnt} (law 2^(3p+1) = {2**(3*p+1)})")
check("B-only law 2^(3p+1) p=1..4 (matches KB-03 recon3: 16,128,1024,8192)", okb)

print(f"\nRESULT: {'ALL CHECKS PASS' if not fails else 'FAILURES: ' + str(fails)}   [{time.time()-t0:.1f}s]")
sys.exit(0 if not fails else 1)
