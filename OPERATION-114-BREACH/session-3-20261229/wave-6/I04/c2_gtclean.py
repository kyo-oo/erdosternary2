# I04 claim (2): GT-CLEAN (KA-11 P1) + threshold law (KA-07, KA-11 line 117, KH-01 #6).
import sys, random
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *

T = int(sys.argv[1]) if len(sys.argv) > 1 else 15
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20   # products bounded by 3^NMAX

def members(eps, T):
    """all n mod 3^T with 4^eps n^3 quiet mod 3^T, by the prefix tree."""
    cur = [0]
    for t in range(1, T + 1):
        nxt = []
        P = 3 ** (t + 1)
        for n in cur:
            for j in range(3):
                m = n + j * 3 ** (t - 1)
                if quiet(pow(4, eps, P) * pow(m, 3, P) % P):
                    nxt.append(m)
        cur = nxt
    return sorted(n for n in set(cur) if inF(n, eps))

random.seed(114)
mem = {eps: members(eps, T) for eps in (0, 1)}
print(f"depth {T}: |F0 members < 3^{T}| = {len(mem[0])}, |F1| = {len(mem[1])}; non-quiet: {sum(1 for n in mem[0] if not quiet(n))}, {sum(1 for n in mem[1] if not quiet(n))}")
# sanity: direct check of membership for a sample
for eps in (0, 1):
    for n in random.sample(mem[eps], 200):
        assert inF(n, eps)
print("sample direct membership check: 400/400 OK")

# ---- (A)+(B) KA-07 (i),(ii) on random quiet blocks B (any quiet number) ----
print("== A/B. KA-07 (i),(ii) on random quiet blocks B ==")
bad_i = bad_ii = 0; cnt = 0
for trial in range(400):
    L = random.randint(1, 30)
    B = sum(random.randint(0, 1) * 3 ** i for i in range(L))
    if B == 0:
        continue
    if random.random() < 0.5:
        B += 1  # ensure b0 = 1 half the time naturally
        if not quiet(B):
            B -= 1
    s = span(B)
    A = set(i for i, d in enumerate(digits(B)) if d)
    for j in range(max(1, s - 1), s + 4):
        S = B * (3 ** j + 1) ** 3
        cnt += 1
        disjoint = len({a + o for o in (0, j + 1, 2 * j + 1, 3 * j) for a in A}) == 4 * len(A)
        if j >= s + 1:
            if not (quiet(S) and disjoint):
                bad_i += 1
        elif j == s and digits(B)[0] == 1:
            if twos(S) != [3 * s]:
                bad_ii += 1
print(f"cases {cnt}: (i) failures {bad_i}; (ii) failures {bad_ii}")

# ---- (C) threshold law: T_member vs s+1 over all 3-free cores with small products ----
print("== C. membership threshold vs clean threshold over 3-free members (products < 3^%d) ==")
early = {}   # eps -> list of (c, s+1, T_member)
viol_forced = 0; law_ok = 0; checked = 0
dirty_below_all = 0
for eps in (0, 1):
    for c in mem[eps]:
        if c % 3 == 0 or c == 0:
            continue
        q = (4 ** eps) * c ** 3
        s = span(q)
        prod_bound = 3 ** NMAX // c
        jmax = 1
        while (3 ** (jmax + 1) + 1) <= prod_bound:
            jmax += 1
        if jmax < s + 1:
            continue  # cannot even reach the clean threshold within the bound
        checked += 1
        Tm = None
        for j in range(1, jmax + 1):
            n = c * (3 ** j + 1)
            if inF(n, eps):
                if Tm is None:
                    Tm = j
                if j < s + 1:
                    pass
            else:
                if j >= s + 1:
                    viol_forced += 1  # (i) says all j >= s+1 are members
        if Tm is None:
            viol_forced += 1
        elif Tm < s + 1:
            early.setdefault(eps, []).append((c, s + 1, Tm))
        else:
            law_ok += 1
        # (iv) forced dirtiness at s-2, s-1, s (b0=1), and s-3 for F1 blocks
        for j in (s - 2, s - 1, s):
            if s >= 7 and 1 <= j <= jmax and inF(c * (3 ** j + 1), eps):
                viol_forced += 1; print("  (iv) VIOLATION", eps, c, s, j)
        if eps == 1 and s >= 7 and s - 3 <= jmax and inF(c * (3 ** (s - 3) + 1), eps):
            viol_forced += 1
print(f"3-free members checked {checked}: T_member == s+1 for {law_ok}; early members (T_member < s+1): "
      f"F0 {len(early.get(0, []))}, F1 {len(early.get(1, []))}; (i)/(iv) violations {viol_forced}")
for eps in (0, 1):
    for c, sp1, Tm in early.get(eps, [])[:12]:
        print(f"  eps={eps} c={c} = {s3(c)}_3 quiet(c)={quiet(c)} clean-threshold s+1={sp1} first member at j={Tm}")
quiet_early = sum(1 for eps in (0, 1) for c, _, _ in early.get(eps, []) if quiet(c))
nonquiet_early = sum(1 for eps in (0, 1) for c, _, _ in early.get(eps, []) if not quiet(c))
print(f"early members: quiet cores {quiet_early}, NON-quiet cores {nonquiet_early}")

# ---- (D) quiet-in-quiet-out at ALL shifts (incl. colliding), members -> products < 3^NMAX ----
print("== D. quiet-in-quiet-out (O-a) at all shifts, all members ==")
pairs = 0; surv = 0; viol = []
for eps in (0, 1):
    for c in mem[eps]:
        if c == 0:
            continue
        j = 1
        while c * (3 ** (j + 1) + 1) < 3 ** NMAX:
            n = c * (3 ** j + 1)
            pairs += 1
            for e2 in (0, 1):
                if inF(n, e2):
                    surv += 1
                    if quiet(n) != quiet(c):
                        viol.append((eps, c, j, e2))
            j += 1
print(f"(member, shift) pairs {pairs}; member products {surv}; quiet(c) != quiet(c(3^j+1)) violations: {len(viol)} {viol[:5]}")
