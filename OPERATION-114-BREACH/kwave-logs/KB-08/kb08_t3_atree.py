#!/usr/bin/env python3
"""KB-08 TASK 3: THE (A)-TREE — v-classes with quiet prefix on 4^v.
Level conventions (frozen):
  - qlevel[t] = {v mod 3^t : 4^v quiet mod 3^(t+1)}   (digits 0..t of 4^v in {0,1})
  - Wmod[t]   = {v mod 3^t : 4^v quiet mod 3^t}       (digits 0..t-1 quiet)
Law to verify: |qlevel[t]| = 2^t;  |Wmod[t]| = 3*2^(t-1); per level each node kills exactly 1 of 3 children.
N_p = #{v mod 3^(p+1): first2(4^v)=p} (charter's (A) at level p+1) — tree method + brute method.
Charter model: 3^(p+1)*(2/3)^p*(1/3) = 2^p.  Corrected model: 3*2^(p-1) (digit 0 of 4^v is FORCED = 1)."""
import random
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")
random.seed(114)

# ---------- Lemma-1 receipt: d_t(4^(c + j*3^(t-1))) = d_t(4^c) + j  (mod 3) ----------
ok = 0
for _ in range(3000):
    t = random.randint(1, 12)
    c = random.randrange(3**(t-1))
    j = random.randint(0, 2)
    M = 3**(t+1)
    d0 = (pow(4, c, M) // 3**t) % 3
    d1 = (pow(4, c + j*3**(t-1), M) // 3**t) % 3
    assert d1 == (d0 + j) % 3, (t, c, j, d0, d1)
    ok += 1
print(f"[T3][LEMMA-1] child-digit shift d_t(4^(c+j*3^(t-1)))=d_t(4^c)+j mod 3: {ok}/3000 random cases PASS (t<=12)")

# ---------- the quiet tree (A)-tree ----------
TMAX = 18
level = [0]                       # qlevel[0] = {v mod 1}
qlevel = {0: [0]}
print("\n[T3] (A)-TREE WIDTHS: |qlevel[t]| = #{v mod 3^t: 4^v quiet mod 3^(t+1)}")
widths = []
for t in range(1, TMAX+1):
    M = 3**(t+1); step = 3**(t-1); new = []
    for c in level:
        a = (pow(4, c, M) // 3**t) % 3
        for j in range(3):
            if (a + j) % 3 <= 1:          # exactly 2 of 3 children survive (a,a+1,a+2)
                new.append(c + j*step)
    level = new
    qlevel[t] = level
    widths.append(len(level))
    assert len(level) == 2*len(qlevel[t-1]), f"width not doubling at t={t}"
print(f"  t : 0..{TMAX}")
print(f"  |qlevel[t]| = 1, {widths}")
print(f"  law 2^t:    {'MATCH' if all(w == 2**t for t, w in zip(range(1, TMAX+1), widths)) else 'FAIL'}")
print(f"  per-level kill: every node has exactly 1 of 3 children with d_t=2 (verified by construction + Lemma 1)")

# direct re-verification (2nd method) that listed classes really are quiet: t<=15
bad = 0; cnt = 0
for t in range(1, 16):
    M = 3**(t+1)
    for c in qlevel[t]:
        x = pow(4, c, M); cnt += 1
        for i in range(t+1):
            if (x // 3**i) % 3 == 2:
                bad += 1; break
print(f"[T3][2ND-METHOD] direct quiet-check of every listed qlevel[t] class, t<=15: {cnt-bad}/{cnt} PASS")

# ---------- A-classes (first2 = p, minimal modulus 3^p) and N_p ----------
print("\n[T3] N_p = #{v mod 3^(p+1): first2(4^v)=p}  vs charter model 2^p vs corrected 3*2^(p-1):")
Aclasses = {}
for p in range(1, 17):
    M = 3**(p+1); step = 3**(p-1); A = []
    for c in qlevel[p-1]:                 # parent: quiet mod 3^p, class mod 3^(p-1)
        a = (pow(4, c, M) // 3**p) % 3   # children digits at position p: a+j
        jstar = (2 - a) % 3              # unique child with digit p = 2
        A.append(c + jstar*step)
    Aclasses[p] = A
    # verify each A-class directly: quiet mod 3^p AND d_p = 2
    for v0 in A:
        x = pow(4, v0, 3**(p+1))
        assert all((x // 3**i) % 3 <= 1 for i in range(p)) and (x // 3**p) % 3 == 2
    print(f"  p={p:2d}: |A_p|={len(A):6d} (expect 2^(p-1)={2**(p-1)})   N_p=3*|A_p|={3*len(A):6d}   "
          f"model 2^p={2**p:6d}   exact/model={3*len(A)/2**p:.3f}")
print("  -> charter model 3^(p+1)*(2/3)^p*(1/3)=2^p UNDERCOUNTS by factor 3/2;")
print("     corrected model 3^(p+1)*(2/3)^(p-1)*(1/3)=3*2^(p-1) matches EXACTLY (digit 0 of 4^v is forced =1).")

# ---------- brute-force second method: N_p for p<=12 ----------
print("\n[T3][2ND-METHOD] brute force: enumerate v mod 3^(p+1), count first2=p (p<=12):")
for p in range(0, 13):
    M = 3**(p+1)
    x = 1; cnt = 0; quiet_mod_t = {t: 0 for t in range(1, p+1)}
    for v in range(M):
        # digits 0..p of 4^v from x = 4^v mod M
        y = x; f2 = None
        for i in range(p+1):
            if y % 3 == 2:
                f2 = i; break
            y //= 3
        if f2 == p:
            cnt += 1
        if f2 is None:
            for t in range(1, p+1):
                quiet_mod_t[t] += 1
        x = x*4 % M
    expect = 0 if p == 0 else 3*2**(p-1)
    print(f"  p={p:2d}: brute N_p={cnt:8d}   tree N_p={expect:8d}   MATCH={cnt==expect}")

# ---------- Wmod[t] and per-p first2-count receipt from the p=12 brute ----------
print("\n[T3] width Wmod[t] = #{v mod 3^t: 4^v quiet mod 3^t} from brute (p=12 pass) vs law 3*2^(t-1):")
# recompute quick for t<=10 brute
for t in range(1, 11):
    M = 3**t
    x = 1; cnt = 0
    for v in range(M):
        y = x; okq = True
        for i in range(t):
            if y % 3 == 2:
                okq = False; break
            y //= 3
        if okq: cnt += 1
        x = x*4 % M
    print(f"  t={t:2d}: Wmod={cnt:6d}  law 3*2^(t-1)={3*2**(t-1):6d}  MATCH={cnt==3*2**(t-1)}")

# ---------- brute: #{v mod 3^p: d_p(4^v)=2} = 3^(p-1) ----------
print("\n[T3] digit-2 class count #{v mod 3^p: d_p(4^v)=2} vs law 3^(p-1), p<=8:")
for p in range(1, 9):
    M = 3**(p+1); x = 1; cnt = 0
    for v in range(3**p):
        if (x // 3**p) % 3 == 2: cnt += 1
        x = x*4 % M
    print(f"  p={p}: count={cnt}  law 3^(p-1)={3**(p-1)}  MATCH={cnt==3**(p-1)}")
