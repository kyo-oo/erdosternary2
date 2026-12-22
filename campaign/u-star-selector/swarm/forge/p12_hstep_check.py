#!/usr/bin/env python3
# P12 (Wave P quick seat — A08's compact close-out) — HSTEP COVERAGE QUICK CHECK.
# Chain termination under I27's classifier (verbatim verdict() of i27_verify.py B8, as
# re-implemented in a22_verify.py / a08_audit.py) from 5000 distinct random starts
# m in [5, 10^6] (random.Random(12812).sample). Banked kills: mod27 / tower_axis_L1 /
# omega_L2 / pure_scale_1 / pure_scale_2; descent = m' = m - r*3^s (r = u mod 3).
# Stall = any chain NOT ending at a banked kill: PAID landing ({0,1,4} — the 256/64
# trap escape), unknown cell, child-bound violation (child not %3==0, <3, >=parent),
# or length cap 500. Bonus integrity: the class's claimed fire row of 4^m verified
# modularly (exact) at EVERY terminal landing.
import random, sys
OK = True
def chk(c, msg):
    global OK
    if not c: OK = False; print("FAIL:", msg)

def v3(n):
    v = 0
    while n % 3 == 0 and n: v += 1; n //= 3
    return v

def verdict(m):
    """I27's classifier (i27_verify.py B8), verbatim."""
    if m % 9 in (2,5,6,7,8):  return ('KILL', 'mod27', None)
    if m in (0,1,4):          return ('PAID', m, None)
    if m == 2:                return ('KILL', 'mod27', None)   # 16 = 121_3
    s = v3(m); u = m // 3**s
    if u == 1:                return ('KILL', 'pure_scale_1', s+2)
    if u == 2:                return ('KILL', 'pure_scale_2', s+1)
    if s >= 1 and u % 9 == 1: return ('KILL', 'tower_axis_L1', s+2)
    if s >= 1 and u % 9 == 5: return ('KILL', 'omega_L2', s+2)
    r = 1 if u % 3 == 1 else 2
    return ('DESCENT', m - r * 3**s, r, s)

def d3(x, k): return (x // 3**k) % 3

def killrow_ok(m, cls, row):
    """claimed fire row of the landing sheet 4^m, modular-exact."""
    s = v3(m)
    if cls == 'mod27':
        x = pow(4, m, 27); return 2 in [d3(x, i) for i in range(3)]
    if cls == 'pure_scale_1':   # rows 0..s+1 clean (<=1), row s+2 = 2
        x = pow(4, m, 3**(s+3)); return d3(x, s+2) == 2 and all(d3(x, i) <= 1 for i in range(s+2))
    if cls == 'pure_scale_2':   # rows 0..s clean, row s+1 = 2
        x = pow(4, m, 3**(s+2)); return d3(x, s+1) == 2 and all(d3(x, i) <= 1 for i in range(s+1))
    return d3(pow(4, m, 3**(s+3)), s+2) == 2   # tower_axis_L1 / omega_L2: 2 at row s+2

rng = random.Random(12812)
N, K, CAP = 10**6, 5000, 500
starts = rng.sample(range(5, N+1), K)
land, lens, children = {}, {}, set()
maxlen, argmax, stalls, edges = 0, None, 0, 0
for m in starts:
    mm, L = m, 0
    while True:
        L += 1
        if L > CAP:
            stalls += 1; chk(False, f"length cap exceeded from m={m}"); break
        v = verdict(mm)
        if v[0] == 'KILL':
            land[v[1]] = land.get(v[1], 0) + 1
            chk(killrow_ok(mm, v[1], v[2]), f"kill row at landing m={mm} class={v[1]}")
            if L > maxlen: maxlen, argmax = L, m
            break
        if v[0] == 'PAID':
            stalls += 1; chk(False, f"chain from m={m} landed on PAID cell {mm}"); break
        m2 = v[1]; edges += 1; children.add(m2)
        chk(m2 % 3 == 0 and 3 <= m2 < mm, f"child bounds {mm} -> {m2}")
        mm = m2
    lens[L] = lens.get(L, 0) + 1
tot = sum(land.values())
chk(not (children & {0, 1, 2, 4, 5}), "children never in {0,1,2,4,5}")
chk(tot + stalls == K, f"accounting kills+stalls == {K} (got {tot}+{stalls})")
print(f"starts: {K} distinct random m in [5, {N}] (random.Random(12812).sample, no replacement)")
print(f"KILLS REACHED: {tot}/{K}; STALLS: {stalls}")
print(f"MAX CHAIN LENGTH: {maxlen} nodes incl. terminal kill (start m={argmax}); descent edges total: {edges}")
print(f"length histogram: {dict(sorted(lens.items()))}")
print(f"kill census by class: {dict(sorted(land.items()))}")
print(f"descent children: {len(children)} distinct, all %3==0, >=3, <parent; none in {{0,1,2,4,5}}: "
      f"{'OK' if not (children & {0,1,2,4,5}) else 'FAIL'}")
print("terminal fire rows of 4^m verified modularly at every kill landing: OK" if OK
      else "INTEGRITY FAILURES ABOVE")
print("P12 ALL CHECKS PASSED" if OK and stalls == 0 and tot == K else "P12 FAILED")
sys.exit(0 if (OK and stalls == 0 and tot == K) else 1)
