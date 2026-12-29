# v21_battery.py — Seat V21 battery: F0 face tree laws + M2 split verification + anchor profile.
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V21')
from v21_core import *

t0 = time.time()
print("=== BATTERY 1: face tree conventions and counts ===")
# Convention A: R^eps_t = {v in [0,3^t): 4^(3v+eps) quiet mod 3^(t+1)}  (digits 0..t)
for eps in (0, 1):
    for t in range(1, 13):
        m = 3 ** (t + 1)
        cnt = sum(1 for v in range(3 ** t) if quiet_mod(pow(4, 3 * v + eps, m), t + 1))
        pred = 3 * 2 ** (t - 2) if t >= 2 else None
        flag = "OK" if (pred is None or cnt == pred) else "MISMATCH"
        print(f"eps={eps} t={t:2d} convA count={cnt:8d} pred 3*2^(t-2)={pred} {flag}")
print(f"[{time.time()-t0:.1f}s]")

print("=== BATTERY 2: branching law on face trees (each node: exactly 2 of 3 children survive) ===")
bad = 0; nodes = 0
for eps in (0, 1):
    for t in range(1, 10):
        m1, m2 = 3 ** (t + 1), 3 ** (t + 2)
        surv = [v for v in range(3 ** t) if quiet_mod(pow(4, 3 * v + eps, m1), t + 1)]
        for v in surv:
            nodes += 1
            kids = sum(1 for r in range(3)
                       if quiet_mod(pow(4, 3 * (v + r * 3 ** t) + eps, m2), t + 2))
            if kids != 2:
                bad += 1
print(f"nodes checked={nodes}, nodes with !=2 surviving children: {bad}")
print(f"[{time.time()-t0:.1f}s]")

print("=== BATTERY 3: split over v mod 3 at depth 2 (mod 27 kill of v=2 mod 3 on BOTH faces) ===")
for eps in (0, 1):
    row = {}
    for r in range(3):
        ok = all(quiet_mod(pow(4, 3 * v + eps, 27), 3) for v in (r, r + 3, r + 6))
        row[r] = ok
    print(f"eps={eps}: v mod 3 -> quiet mod 27: {row}")
print("expected: residue 2 dead on both faces (4^6=19=201_3 resp 4^7*... )")

print("=== BATTERY 4: M2 split identity, two methods (sympy symbolic + exact int) ===")
import sympy
q_, n_, p_ = sympy.symbols('q n p', positive=True, integer=True)
a_ = q_ + 2 * 3 ** p_
expr = sympy.expand(a_ ** 3 + 3 * a_ ** 2 * 3 ** (p_ + 1) * n_ + 3 * a_ * 3 ** (2 * p_ + 2) * n_ ** 2 + 3 ** (3 * p_ + 3) * n_ ** 3)
targ = sympy.expand(q_ ** 3 + 3 ** (p_ + 1) * (2 * q_ ** 2 + 3 * a_ ** 2 * n_) + 3 ** (2 * p_ + 1) * (4 * q_ + 9 * a_ * n_ ** 2) + 3 ** (3 * p_) * (8 + 27 * n_ ** 3))
print("sympy symbolic identity holds:", sympy.simplify(expr - targ) == 0)
# numeric second pass on cores + 4^v
ok = 0
for (c, eps) in CORES:
    s = m2_split(c, eps); ok += 1
for v in list(range(5, 60)):
    s = m2_split(4 ** v, 0); s = m2_split(4 ** v, 1); ok += 1
print(f"exact-integer M2 splits verified: {ok} (all asserts passed)")
print(f"[{time.time()-t0:.1f}s]")

print("=== BATTERY 5: the four cores — membership + M2 anatomy (entry digits) ===")
for (c, eps) in CORES:
    verify_core(c, eps)
    s = m2_split(c, eps)
    p, q, a, n = s['p'], s['q'], s['a'], s['n']
    print(f"core c={c} eps={eps}: quiet(4^{eps}*c^3)=True  p=first2={p} q={q}({digits3(q)}) a={a} n={n}")
    print(f"   n mod 3={n%3}  d0(B)={d3(0,s['B'])} d0(C)={d3(0,s['C'])} D mod 27 = {s['D']%27} (D=4^eps*(8+27n^3))")
    print(f"   span(c)={span3(c)} span(face)={span3((4**eps)*c**3)}")
print(f"[{time.time()-t0:.1f}s]")

print("=== BATTERY 6: F0 anchor seeds — forced digits d0(B)=2, d0(C)=1, D=22_3 mod 27 (eps=0) ===")
bad = 0
for v in range(5, 400):
    X = 4 ** v
    for eps in (0, 1):
        s = m2_split(X, eps)
        if d3(0, s['B']) != 2: bad += 1
        if d3(0, s['C']) != 1: bad += 1
        if (s['D'] % 27) != (8 if eps == 0 else 32 % 27): bad += 1
print(f"v in [5,400), both eps: seed-digit violations: {bad} (expect 0; D%27=8 eps0 -> 22_3, =5=12_3 eps1)")
print(f"[{time.time()-t0:.1f}s]")
