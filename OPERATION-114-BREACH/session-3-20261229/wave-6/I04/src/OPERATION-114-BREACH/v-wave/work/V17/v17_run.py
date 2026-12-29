#!/usr/bin/env python3
"""V17 — SURVIVOR CERTIFICATES: deep integer witnesses, eternal greedy branches,
ladder-rung + retreat families, negative-lattice sweep, and the non-integrality obstruction.
All exact arithmetic. Receipts -> v17_receipt.out"""
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V17')
from engine import *

t0 = time.time()
print("=== V17: SURVIVOR CERTIFICATES (KB-05/06 re-derivation) ===")

def digs_int(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out

def first2_deep(K, lo=2, hi=400):
    """least q>=lo with d_q(4^K)=2 (q<=hi); None if clean through hi. Doubling+bisection."""
    def clean(q):
        X = pow(4, K, 3 ** (q + 1))
        for r in range(lo, q + 1):
            if (X // 3 ** r) % 3 == 2:
                return False
        return True
    if not clean(2):
        return 2
    q, lo_ok = 4, 2
    while q <= hi:
        if clean(q):
            lo_ok = q
            q *= 2
        else:
            hi2 = q
            while hi2 - lo_ok > 1:
                mid = (lo_ok + hi2) // 2
                if clean(mid):
                    lo_ok = mid
                else:
                    hi2 = mid
            return hi2
    return None

# --- [1] banked witness a = 1063003 ------------------------------------------
a = 1063003
print(f"[1] banked witness a = {a}: ternary digits (LSB first, 13): {digs_int(a, 13)}")
print(f"    v_3(a) = {v3(a)}; a mod 243 = {a % 243}")
print(f"    spine depth: first2(4^a) = {first2_deep(a, 1, 200)}   (cols 1..)")
for eps in (0, 1):
    print(f"    face eps={eps}: first2(4^(3a+eps)) = {first2_deep(3*a+eps, 2, 200)}  (cols 2..)")

# --- [2] ladder-rung certificate family (V06 LAD-1 prediction) ----------------
print("[2] ladder-rung family: v = 3^(t-1) (eps=0): face 4^(3^t); LAD-1 predicts death at col t+2")
bad = 0
for tt in range(1, 21):
    v = 3 ** (tt - 1)
    D = first2_deep(3 * v, 2, 120)
    if D != tt + 2:
        bad += 1
        print(f"    t={tt}: face death col = {D} (predict {tt+2}) MISMATCH")
print(f"    t=1..20: mismatches vs LAD-1 prediction (t+2): {bad}")
print("[2b] eps=1 anchor-1 family: v = 3^a: face 4^(3^(a+1)+1), first2:")
for aa in range(0, 13):
    v = 3 ** aa
    print(f"    a={aa}: v={v}: first2(4^(3^(a+1)+1)) = {first2_deep(3*v+1, 2, 120)}")

# --- [3] retreat family: v = 1 + 3^(t-1) (eps=1) -------------------------------
print("[3] retreat family v = 1+3^(t-1), eps=1 (K = 4 + 3^t -> clean through col t):")
for tt in range(2, 25):
    v = 1 + 3 ** (tt - 1)
    D = first2_deep(3 * v + 1, 2, 160)
    print(f"    t={tt}: v={v}: face death col = {D}  (retreat floor: {tt})")

# --- [4] eternal greedy branches ------------------------------------------------
def walk(eps, Mt, prefer, first_digit=None):
    """greedy face-tree walk: at level M pick digit 'prefer' unless killed.
    first_digit: force digit at M=0 (must be alive at root)."""
    u = 0
    stream = []
    for M in range(Mt):
        jstar = (2 - face_col(M + 2, u, eps)) % 3
        if M == 0 and first_digit is not None:
            j = first_digit
            assert j != jstar, "forced first digit is dead at root"
        else:
            j = prefer if prefer != jstar else (prefer + 1) % 3
        u += j * 3 ** M
        stream.append(j)
    return u, stream

for eps in (0, 1):
    u, s = walk(eps, 60, 1)
    ones = s.count(1); twos = s.count(2)
    print(f"[4] eps={eps} prefer-1 branch to depth 60: witness a_60 = {u}")
    print(f"    address digits (60): {''.join(map(str, s))}")
    print(f"    digit histogram: 1s={ones}, 2s={twos}, 0s={s.count(0)} (PROVABLY no 0s)")
    X = pow(4, 3 * u + eps, 3 ** 62)
    bad = [q for q in range(2, 62) if (X // 3 ** q) % 3 == 2]
    print(f"    verification: face 4^(3a+eps) cols 2..61 clean: {bad == []}")
    pos1 = [i for i, x in enumerate(s) if x == 1]
    print(f"    positions of 1s: {pos1}")
    print(f"    last 1 at position {pos1[-1] if pos1 else None} of 59 -> not eventually 2 up to depth 60: "
          f"{pos1[-1] >= 40 if pos1 else False}")
    per_found = None
    for p in range(1, 21):
        tail = s[60 - 2 * p:]
        if tail[:p] == tail[p:]:
            per_found = p
            break
    print(f"    address eventually periodic with period <= 20 (rational point)? {per_found}")

print("[4b] prefer-0 walk stuck at trivial points (receipt):")
for eps in (0, 1):
    u, s = walk(eps, 12, 0)
    print(f"    eps={eps}: prefer-0 address = {s} -> lands on trivial branch (all 0s): {all(x == 0 for x in s)}")
u, s = walk(1, 12, 0, first_digit=1)
print(f"    eps=1, forced first digit 1 then prefer-0: address = {s} -> follows v=1 (trivial): {all(x == 0 for x in s[1:])}")
u, s = walk(0, 40, 0, first_digit=1)
print(f"    eps=0, forced first digit 1 then prefer-0: address (40) = {''.join(map(str, s))}")
print(f"      witness {u}, face clean to col 41: "
      f"{all(pow(4, 3*u+0, 3**43)//3**q % 3 != 2 for q in range(2, 42))}")

# --- [5] negative-lattice sweep ---------------------------------------------------
print("[5] negative integers v = -n: face 4^(3v+eps) = 4^eps / 4^(3n) (3-adic): depth census, n <= 30000:")
for eps in (0, 1):
    alive = list(range(1, 30001))
    deaths = {}
    for q in range(2, 25):
        M = 3 ** (q + 1)
        nxt = []
        for n in alive:
            X = pow(4, eps, M) * pow(pow(4, 3 * n, M), -1, M) % M
            if (X // 3 ** q) % 3 != 2:
                nxt.append(n)
            else:
                deaths[n] = q
        alive = nxt
    print(f"    eps={eps}: survivors past col 24: {len(alive)} {alive[:10]}")
    if deaths:
        mx = max(deaths.values())
        deep = [n for n, dd in deaths.items() if dd >= 15]
        print(f"      max death col = {mx}; deepest (n with col >= 15): {sorted(deep)[:10]}")

# --- [6] the asymmetry receipt ------------------------------------------------------
print("[6] ASYMMETRY: every nontrivial integer v < 3^10 dies by col 36 (V16 sweep, re-asserted);")
print("    while eternal 3-adic branches exist at every depth (greedy walks, [4]).")
print("    => integer tree paths TERMINATE in range; 3-adic sponge paths need not.")

print(f"=== V17 done in {time.time()-t0:.1f}s ===")
