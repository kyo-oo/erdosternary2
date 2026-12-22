# I25 — part 0: verify the implementation against banked Lean theorems (fast).
import sys, random
sys.path.insert(0, '/home/z/my-project/swarm')
from i25_lib import *

random.seed(128)
print("=== 0. implementation vs banked Lean theorems ===")
ok = True
for a in range(0, 4):
    for core in [1, 2, 4, 7, 10, 13, 22]:
        E = omega_cut_word_exact(a, core)
        ok &= (4**(3**a * core) == 1 + 3**(a+1) * E)
print("omega_cut_factor (exact, a<=3, core<=22):", ok)

ok = True
for a in range(0, 5):
    for core in [1, 4, 7, 13, 100, 4211]:
        for N in [3, 7]:
            ok &= (Q_mod(a, core, N) == omega_cut_word_exact(a, core) % 3**N)
print("Q_mod == omegaCutWord mod 3^N:", ok)

ok = True
for a in range(1, 5):
    for core in range(0, 40):
        ok &= (Q_mod(a, core, 2) == (7*core) % 9)
print("omega_cut_word_mod9 (a>=1): Q%9 == 7u%9:", ok)

ok = True
for a in range(2, 4):
    for core in range(0, 60):
        ok &= (Q_mod(a, core, 3) == (16*core) % 27)
print("omega_cut_word_mod27 (a>=2): Q%27 == 16u%27:", ok)

ok = True
for a in range(0, 4):
    for core in [1, 2, 4, 5, 7, 13, 22, 100, 941, 5003]:
        ok &= (pow4_digit(3**a * core, a+2) == (Q_mod(a, core, 2) // 3))
print("omega_level2_digit:", ok)

paid = [0,1,4]; nonpaid=[2,3,5,6,7]
def allquiet(K, upto=40):
    return all(pow4_digit(K,p)!=2 for p in range(upto))
print("paid shadows 0,1,4 quiet:", all(allquiet(m) for m in paid),
      "| nonpaid 2,3,5,6,7 have a 2:", all(not allquiet(m) for m in nonpaid))

ok = True
for (s,u) in [(1,4),(1,7),(2,4),(2,7),(3,13),(1,40),(0,1),(0,4)]:
    K = 3**s*u
    for j in range(0, 12):
        ok &= (pow4_digit(K, s+1+j) == rowQ(s, u, j))
print("digit(4^K, s+1+j) == row j of Q_s(u): (shadow <=> Q all-quiet):", ok)

ok = True
for s in range(0, 3):
    for core in [1,4,7,13,22]:
        W = omega_cut_word_exact(s, core)
        lhs = omega_cut_word_exact(s+1, core)
        ok &= (lhs == W + 3**(s+1)*W*W + 3**(2*s+1)*W**3)
print("omega_tripling_cut_word (cube recurrence):", ok)

ok = True
for s in range(1, 4):
    for core in [1,4,7,13,22,100,941, 3**6+1]:
        ok &= (pow4_digit(3**(s+1)*core, 2*s+3) == (pow4_digit(3**s*core, 2*s+2)+1)%3)
print("omega_tripling_digit_transfer (march, sheet digit +1 per ray step):", ok)

print()
print("=== 1. window law W(s,j): row j of Q_s(u) determined by u mod 3^w ===")
for s in [0,1,2,3]:
    out = []
    for j in range(0, 13):
        # is w=j+1 sufficient? test 300 random pairs agreeing mod 3^(j+1)
        suff = True
        for _ in range(300):
            u = random.randrange(0, 3**(j+5))
            t = random.randrange(1, 4)
            u2 = u + t * 3**(j+1)
            if rowQ(s, u, j) != rowQ(s, u2, j):
                suff = False; break
        # is w=j insufficient? find a pair agreeing mod 3^j with different rows
        wit = None
        for _ in range(400):
            u = random.randrange(0, 3**(j+5))
            t = random.randrange(1, 4)
            u2 = u + t * 3**j
            if rowQ(s, u, j) != rowQ(s, u2, j):
                wit = (u, u2); break
        out.append((j, suff, wit is not None))
    print(f"s={s}: " + " ".join(f"j{j}:suff(j+1)={a},w(j)-fails={b}" for j,a,b in out))

print()
print("=== 2. head classes ===")
for s in [1,2,3]:
    heads = [u for u in range(9) if all(digit3(Q_mod(s,u,2),j)!=2 for j in [0,1])]
    print(f"s={s}: quiet row0/1 heads mod 9: {sorted(heads)} -> 3∤u: {{4,7}}")
h0 = sorted(set(u % 9 for u in range(27) if all(digit3(Q_mod(0,u,3),j)!=2 for j in range(3))))
print("s=0: quiet row0..2 heads mod 9:", h0, "-> 3∤u: {1,4} (guard keeps head 1: m=4 is paid/killed)")

print()
print("=== 3. guard normalization check (handoff §1, paper/exact) ===")
# claim: for s>=1, guard_tailF(K) <=> head in {4,7} & rows 0..s+2 of Q_s(u) quiet
# (K=3^s u, 3∤u; check on all u mod 3^(s+3) for s=1,2)
for s in [1, 2]:
    mism = 0; tot = 0; ex = []
    mod = 3**(s+3)
    for u in range(1, mod):
        if u % 3 == 0: continue
        tot += 1
        g = guard_tailF(3**s * u) is not None
        q = (u % 9 in {4,7}) and all(rowQ(s, u, j) != 2 for j in range(0, s+3))
        if g != q:
            mism += 1
            if len(ex) < 6: ex.append((u, g, q))
    print(f"s={s}: guard vs (head + rows 0..{s+2} quiet): {tot-mism}/{tot} match; mismatches: {ex}")

print()
print("=== 4. two-cut / single-cut child-count law (quiet refinement) ===")
# parent: u quiet through row n-1 (rows 0..n-1).  children u+t*3^n+t'*3^(n+1)
# quiet through row n+1.  Count over the 9 pairs.
def childcount(s, u, n):
    c = []
    for t in range(3):
        for tp in range(3):
            u2 = u + t*3**n + tp*3**(n+1)
            if all(rowQ(s, u2, j) != 2 for j in range(0, n+2)):
                c.append((t, tp))
    return c

random.seed(128)
for s in [0,1,2,3]:
    dist2 = {}; dist1 = {}
    for trial in range(60):
        u = random.randrange(1, 3**6) | (4 if random.random()<.5 else 7)  # head-ish
        u = u - (u % 9) + (4 if trial % 2 == 0 else 7)
        n = random.randrange(2, 9)
        # parent quiet through n-1: enforce by search
        tries = 0
        while (not all(rowQ(s,u,j)!=2 for j in range(n))) and tries < 4000:
            u = random.randrange(1, 3**(n+2)); u = u - (u%9) + (4 if tries%2 else 7); tries += 1
        if tries >= 4000: continue
        c2 = childcount(s, u, n)
        dist2[len(c2)] = dist2.get(len(c2), 0) + 1
        c1 = [t for t in range(3) if all(rowQ(s, u + t*3**n, j)!=2 for j in range(n+1))]
        dist1[len(c1)] = dist1.get(len(c1), 0) + 1
    print(f"s={s}: two-cut survivors of 9: {dict(sorted(dist2.items()))} | single-cut of 3: {dict(sorted(dist1.items()))}")
