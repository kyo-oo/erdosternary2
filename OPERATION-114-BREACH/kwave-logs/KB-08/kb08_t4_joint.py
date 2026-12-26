#!/usr/bin/env python3
"""KB-08 TASK 4: JOINT (A)∧(B) — the critical input for KB-07's kill theorem.
Setup (frozen):
  (A) at parameter p: first2(4^v) = p  (A-classes: minimal modulus 3^p, count 2^(p-1); charter level 3^(p+1): 3*2^(p-1)).
  (B1) 4^(3v+1) quiet mod 3^W (F1 window-machine condition for n = 4^v: 4n^3 quiet).
  (B0) 64^v = 4^(3v) quiet mod 3^W (F0 condition: n^3 quiet).
Laws to verify:
  L3-shift: d_{t+1}(4^(3(v+j*3^(t-1))+1)) = d_{t+1}(4^(3v+1)) + j mod 3;  same for 64^v.
  => B-trees binary: every node has exactly 2 of 3 children B-quiet  =>  J(p,W) = K_p * 2^(W-2-p) for W>=p+2,
     where K_p = #{A-classes mod 3^p : 4^(3v+1) quiet mod 3^(p+2)} (the coupled window, columns 0..p+1).
First-column law: A-child of quiet parent c dies at B-column p+1 iff b = a, where
  a = d_p(4^c), b = d_{p+1}(4^(3c+1)) (b - a is well-defined on the parent class)."""
import statistics, random
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")
random.seed(114)

def quiet_mod(x, t):        # digits 0..t-1 of x all in {0,1}
    for i in range(t):
        if (x // 3**i) % 3 == 2:
            return False
    return True

def first2_pow(u, cap=400):  # first2(4^u) by modular method
    k = 1
    while k <= cap:
        if (pow(4, u, 3**(k+1)) // 3**k) % 3 == 2:
            return k
        k += 1
    return None

# ---------- Lemma-3 receipts ----------
ok1 = ok0 = 0
for _ in range(2000):
    t = random.randint(2, 12)
    c = random.randrange(3**(t-1)); j = random.randint(0, 2)
    M = 3**(t+2)
    d0 = (pow(4, 3*c+1, M) // 3**(t+1)) % 3
    d1 = (pow(4, 3*(c + j*3**(t-1))+1, M) // 3**(t+1)) % 3
    assert d1 == (d0 + j) % 3
    ok1 += 1
    e0 = (pow(64, c, M) // 3**(t+1)) % 3
    e1 = (pow(64, c + j*3**(t-1), M) // 3**(t+1)) % 3
    assert e1 == (e0 + j) % 3
    ok0 += 1
print(f"[T4][LEMMA-3] B1-shift (4^(3v+1)) verified {ok1}/2000; B0-shift (64^v) verified {ok0}/2000 random cases")

# ---------- rebuild the (A)-tree (quiet parents) ----------
TMAX = 17
level = [0]; qlevel = {0: [0]}
for t in range(1, TMAX+1):
    M = 3**(t+1); step = 3**(t-1); new = []
    for c in level:
        a = (pow(4, c, M) // 3**t) % 3
        for j in range(3):
            if (a + j) % 3 <= 1:
                new.append(c + j*step)
    level = new; qlevel[t] = level

# ---------- inclusion: qlevel[t] (v mod 3^t, 4^v quiet mod 3^(t+1)) inside B-trees ----------
print("\n[T4] INCLUSION: is every quiet-prefix class also B-quiet? (B1: 4^(3v+1) quiet mod 3^(t+2); B0: 64^v quiet mod 3^(t+2))")
for t in range(0, 13):
    b1bad = [c for c in qlevel[t] if not quiet_mod(pow(4, 3*c+1, 3**(t+3)), t+3)]
    b0bad = [c for c in qlevel[t] if not quiet_mod(pow(64, c, 3**(t+3)), t+3)]
    print(f"  t={t:2d}: quiet classes {len(qlevel[t]):6d}; NOT B1-quiet: {len(b1bad):5d} {b1bad[:6]}; "
          f"NOT B0-quiet: {len(b0bad):5d} {b0bad[:6]}")

# ---------- K_p, K0_p, agreement eps_p, (a, b-a) histogram ----------
print("\n[T4] K_p = A-classes (mod 3^p) with 4^(3v+1) quiet mod 3^(p+2);  K0_p same for 64^v;")
print("     eps_p = fraction of quiet parents (mod 3^(p-1)) with b == a  (first-column agreement -> death at column p+1)")
print("  p :  #parents  eps_p(B1)   K_p  K_p/2^(p-1) |  eps_p(B0)  K0_p  K0_p/2^(p-1) | survivor classes (B1, mod 3^p, first 12)")
Kp, K0p, epsp, eps0p = {}, {}, {}, {}
for p in range(1, 17):
    parents = qlevel[p-1]
    diffs = []; diffs0 = []
    for c in parents:
        a = (pow(4, c, 3**(p+1)) // 3**p) % 3
        b = (pow(4, 3*c+1, 3**(p+2)) // 3**(p+1)) % 3
        diffs.append((b - a) % 3)
        b0 = (pow(64, c, 3**(p+2)) // 3**(p+1)) % 3
        diffs0.append((b0 - a) % 3)
    epsp[p] = sum(1 for d in diffs if d == 0)/len(parents)
    eps0p[p] = sum(1 for d in diffs0 if d == 0)/len(parents)
    A = []
    for c in parents:
        a = (pow(4, c, 3**(p+1)) // 3**p) % 3
        A.append(c + ((2 - a) % 3)*3**(p-1))
    K = [v0 for v0 in A if quiet_mod(pow(4, 3*v0+1, 3**(p+2)), p+2)]
    K0 = [v0 for v0 in A if quiet_mod(pow(64, v0, 3**(p+2)), p+2)]
    Kp[p] = K; K0p[p] = K0
    print(f"  {p:2d} : {len(parents):8d}   {epsp[p]:.4f}  {len(K):5d}   {len(K)/2**(p-1):.4f} |  "
          f"{eps0p[p]:.4f}  {len(K0):5d}   {len(K0)/2**(p-1):.4f} | {K[:12]}")
print("  [diff histogram (B1) over quiet parents, p=8]  diff=b-a: 0:{}, 1:{}, 2:{}".format(
    *[sum(1 for c in qlevel[7] if ((pow(4, 3*c+1, 3**10) // 3**8) % 3 - (pow(4, c, 3**9) // 3**8) % 3) % 3 == d) for d in range(3)]))

# ---------- kill profile: B-death column c* <= p+1 per A-class ----------
print("\n[T4] KILL PROFILE: distribution over A-classes (mod 3^p) of the first B1-column with digit 2 (c*<=p+1)")
for p in [1, 2, 3, 4, 5, 6, 8, 10]:
    parents = qlevel[p-1]; A = []
    for c in parents:
        a = (pow(4, c, 3**(p+1)) // 3**p) % 3
        A.append(c + ((2 - a) % 3)*3**(p-1))
    prof = {}
    for v0 in A:
        x = pow(4, 3*v0+1, 3**(p+2))
        cstar = None
        for i in range(p+2):
            if (x // 3**i) % 3 == 2:
                cstar = i; break
        prof[cstar if cstar is not None else 'W'] = prof.get(cstar if cstar is not None else 'W', 0) + 1
    print(f"  p={p:2d}: B1-death column histogram over {len(A)} A-classes: {dict(sorted(prof.items(), key=lambda kv: str(kv[0])))}")

print("\n[T4] KILL PROFILE (B0): first B0-column with digit 2, over A-classes")
for p in [1, 2, 3, 4, 5, 6, 8, 10]:
    parents = qlevel[p-1]; A = []
    for c in parents:
        a = (pow(4, c, 3**(p+1)) // 3**p) % 3
        A.append(c + ((2 - a) % 3)*3**(p-1))
    prof = {}
    for v0 in A:
        x = pow(64, v0, 3**(p+2))
        cstar = None
        for i in range(p+2):
            if (x // 3**i) % 3 == 2:
                cstar = i; break
        prof[cstar if cstar is not None else 'W'] = prof.get(cstar if cstar is not None else 'W', 0) + 1
    print(f"  p={p:2d}: B0-death column histogram: {dict(sorted(prof.items(), key=lambda kv: str(kv[0])))}")
