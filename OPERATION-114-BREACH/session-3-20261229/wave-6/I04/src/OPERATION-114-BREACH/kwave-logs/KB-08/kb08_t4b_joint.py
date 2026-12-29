#!/usr/bin/env python3
"""KB-08 TASK 4 part 2: corrected inclusion, interior kill rates, J(p,W) law verification,
integer death delays, survivor subtree. See kb08_t4_joint.py for part 1 (K_p, kill profiles)."""
import statistics
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")

def quiet_mod(x, t):
    for i in range(t):
        if (x // 3**i) % 3 == 2:
            return False
    return True

def first2_pow(u, cap=400):
    k = 1
    while k <= cap:
        if (pow(4, u, 3**(k+1)) // 3**k) % 3 == 2:
            return k
        k += 1
    return None

# ---- quiet tree (A-tree), levels 0..16 ----
TMAX = 16
level = [0]; qlevel = {0: [0]}
for t in range(1, TMAX+1):
    M = 3**(t+1); step = 3**(t-1); new = []
    for c in level:
        a = (pow(4, c, M) // 3**t) % 3
        for j in range(3):
            if (a + j) % 3 <= 1:
                new.append(c + j*step)
    level = new; qlevel[t] = level

# ---- A-classes per p ----
Acls = {}
for p in range(1, TMAX+1):
    A = []
    for c in qlevel[p-1]:
        a = (pow(4, c, 3**(p+1)) // 3**p) % 3
        A.append(c + ((2 - a) % 3)*3**(p-1))
    Acls[p] = A

# ---- 1. CORRECTED INCLUSION: S_t = #{c in qlevel[t]: 4^(3c+1) quiet mod 3^(t+2)} (digits 0..t+1) ----
print("[T4b] CORRECTED INCLUSION (window 3^(t+2), i.e. B-digits 0..t+1 — the digits determined at level t):")
S = {}
for t in range(0, TMAX):
    S[t] = [c for c in qlevel[t] if quiet_mod(pow(4, 3*c+1, 3**(t+2)), t+2)]
    print(f"  t={t:2d}: quiet classes {len(qlevel[t]):6d}, B1-quiet (correct window): {len(S[t]):6d}  "
          f"sigma_t={len(S[t])/len(qlevel[t]):.4f}   [B0: {sum(1 for c in qlevel[t] if quiet_mod(pow(64, c, 3**(t+2)), t+2))/len(qlevel[t]):.4f}]")

# ---- 2. interior kill rates: m_c = #{c' in qlevel[c-1]: first B1-2 of 4^(3c'+1) at exactly column c} ----
print("\n[T4b] INTERIOR KILL RATES: over quiet classes mod 3^(c-1) [qlevel[c-1]], first B1-column with digit 2:")
print("  c :  m_c / 2^(c-1)  (p-independent interior rate q_c)")
for c in range(4, 17):
    cnt = {}
    for cc in qlevel[c-1]:
        x = pow(4, 3*cc+1, 3**(c+1))
        d = None
        for i in range(c+1):
            if (x // 3**i) % 3 == 2:
                d = i; break
        cnt[d] = cnt.get(d, 0) + 1
    tot = len(qlevel[c-1])
    at_c = cnt.get(c, 0)
    print(f"  c={c:2d}: dies exactly at column c: {at_c:5d}/{tot} = {at_c/tot:.5f}   "
          f"(earlier death: {sum(v for k, v in cnt.items() if k is not None and k < c):5d}; "
          f"survives through c: {cnt.get(None, 0):5d})")

# ---- 3. eps'_p: agreement among B-quiet parents; identity K_p = S_{p-1} - (#B-quiet parents with b==a) ----
print("\n[T4b] eps'_p = agreement rate among B-QUIET parents (b==a => A-child dies at seed column p+1):")
Kprev = {}
for p in range(1, TMAX+1):
    agree = sum(1 for c in S[p-1] if (pow(4, 3*c+1, 3**(p+2)) // 3**(p+1)) % 3
                == (pow(4, c, 3**(p+1)) // 3**p) % 3)
    K = [v0 for v0 in Acls[p] if quiet_mod(pow(4, 3*v0+1, 3**(p+2)), p+2)]
    Kprev[p] = K
    ok = (len(S[p-1]) - agree == len(K))
    print(f"  p={p:2d}: S_(p-1)={len(S[p-1]):6d}  agree={agree:6d}  K_p={len(K):5d}  "
          f"eps'={agree/max(1,len(S[p-1])):.4f}  identity S-agree==K: {ok}")

# ---- 4. J(p,W) brute vs law K_p*2^(W-2-p) ----
print("\n[T4b] JOINT COUNT J(p,W) = #{v mod 3^(W-2): first2(4^v)=p, 4^(3v+1) quiet mod 3^W}:")
print("      brute enumeration vs law J = K_p * 2^(W-2-p):")
bad = 0
for p in range(1, 6):
    K = Kprev[p]
    for W in range(p+2, min(p+10, 13)):
        L = W-2
        MA = 3**(p+1); MB = 3**W
        xa = 1; xb = 4 % MB
        cnt = 0
        for v in range(3**L):
            if v > 0:
                pass
            # check A: digits 0..p of 4^v (from xa), B: digits 0..W-1 of 4^(3v+1) (from xb)
            y = xa; f2 = None
            for i in range(p+1):
                if y % 3 == 2:
                    f2 = i; break
                y //= 3
            if f2 == p and quiet_mod(xb, W):
                cnt += 1
            xa = xa*4 % MA
            xb = xb*64 % MB
        law = len(K)*2**(W-2-p)
        match = cnt == law
        bad += (not match)
        print(f"  p={p}, W={W:2d} (3^{L}={3**L:8d} classes): brute J={cnt:7d}   law={law:7d}   MATCH={match}")
print(f"  [T4b] J-law verified: {bad} mismatches")

# ---- 5. doubling receipt: lift joint classes one level, count B-quiet children ----
print("\n[T4b] DOUBLING RECEIPT (each joint class has exactly 2 B-quiet children at level+1):")
for p in [3, 4, 5]:
    K = Kprev[p]
    lev = K[:]   # joint classes at level p (mod 3^p)
    for stepi in range(3):
        t = p + stepi          # current level; children at level t+1, new B-digit t+2
        newlev = []
        for c in lev:
            kids = [c + j*3**t for j in range(3)]
            good = [k for k in kids if quiet_mod(pow(4, 3*k+1, 3**(t+3)), t+3)]
            assert len(good) == 2, (p, t, c, len(good))
            newlev.extend(good)
        assert len(newlev) == 2*len(lev)
        lev = newlev
    print(f"  p={p}: 3 lift levels, each class exactly 2 B-quiet children — PASS (joint count {len(K)}->{len(lev)} = x2^3)")

# ---- 6. integer death delays for K_p survivor classes ----
print("\n[T4b] INTEGER DEATH DELAYS: for A-classes surviving the coupled window (K_p classes),")
print("      members v = v0 + m*3^p (m=0..127): delta = first2(4^(3v+1)) - p (B1) and first2(4^(3v)) - p (B0):")
for p in range(3, 9):
    K = Kprev[p]
    if not K:
        continue
    d1, d0 = [], []
    for v0 in K[:64]:
        for m in range(128):
            v = v0 + m*3**p
            d1.append(first2_pow(3*v+1) - p)
            d0.append(first2_pow(3*v) - p)
    print(f"  p={p}: {len(K)} K-classes (<=64 sampled x128 members): B1 delay min/mean/max = "
          f"{min(d1)}/{statistics.mean(d1):.1f}/{max(d1)}; B0 delay min/mean/max = {min(d0)}/{statistics.mean(d0):.1f}/{max(d0)}")

# ---- 7. global delay distribution v=2..1000 + ladder receipt ----
print("\n[T4b] GLOBAL: v=2..1000: p=first2(4^v); delta1=first2(4^(3v+1))-p; delta0=first2(4^(3v))-p:")
D1, D0 = [], []
q1 = q0 = 0
for v in range(2, 1001):
    p = first2_pow(v)
    f1 = first2_pow(3*v+1)
    f0 = first2_pow(3*v)
    if f1 is None: q1 += 1
    if f0 is None: q0 += 1
    D1.append(f1 - p); D0.append(f0 - p)
print(f"  delta1: min={min(D1)} mean={statistics.mean(D1):.2f} max={max(D1)}; "
      f"delta0: min={min(D0)} mean={statistics.mean(D0):.2f} max={max(D0)}")
print(f"  v with 4^(3v+1) fully quiet: {q1} (expect 0); v with 4^(3v) fully quiet: {q0} (expect 0)  [v range 2..1000]")
print(f"  [receipt: 4^K fully quiet iff K in {{0,1,4}}: here K=3v+1 up to 3001 and K=3v up to 3000 — no quiet ones beyond K=4]")

# ---- 8. survivor subtree for p=3 (class 3 mod 27) ----
print("\n[T4b] SURVIVOR SUBTREE for p=3 (A-class v=3 mod 27), joint classes at levels 3..10 (mod 3^t):")
lev = [3]
for t in range(3, 10):
    newlev = []
    for c in lev:
        for j in range(3):
            k = c + j*3**t
            if quiet_mod(pow(4, 3*k+1, 3**(t+3)), t+3):
                newlev.append(k)
    lev = sorted(newlev)
    print(f"  level {t}: {len(lev)} joint classes mod 3^{t}: {lev if len(lev) <= 16 else str(lev[:16])+'...'}")

# ---- 9. save K_p classes for KB-07 ----
with open(WORK/"kb08_Kp_classes.txt", "w") as f:
    for p in range(1, TMAX+1):
        f.write(f"p={p} K_p={len(Kprev[p])} classes mod 3^{p}: {sorted(Kprev[p])}\n")
print("\n[T4b] K_p class lists saved to kb08_Kp_classes.txt")
