# I25 — part 0/1: verify the objects against banked Lean theorems,
# then pin the window law W(s,j), the two-cut child-count law, and the
# guard normalization equivalence.
import sys
sys.path.insert(0, '/home/z/my-project/swarm')
from i25_lib import *

print("=== 0. implementation vs banked Lean theorems ===")
# (a) omega_cut_factor: 4^(3^a*core) = 1 + 3^(a+1)*omegaCutWord a core
ok = True
for a in range(0, 4):
    for core in [1, 2, 4, 7, 10, 13, 22, 100, 941]:
        E = omega_cut_word_exact(a, core)
        ok &= (4**(3**a * core) == 1 + 3**(a+1) * E)
print("omega_cut_factor (exact, a<=3):", ok)
# (b) Q_mod vs exact
ok = True
for a in range(0, 5):
    for core in [1, 4, 7, 13, 100, 4211]:
        for N in [3, 7]:
            ok &= (Q_mod(a, core, N) == omega_cut_word_exact(a, core) % 3**N)
print("Q_mod == omegaCutWord mod 3^N:", ok)
# (c) omega_cut_word_mod9 (a>=1): omegaCutWord a core % 9 = 7*core % 9
ok = True
for a in range(1, 5):
    for core in range(0, 40):
        ok &= (Q_mod(a, core, 2) == (7*core) % 9)
print("omega_cut_word_mod9 (a>=1):", ok)
# (d) omega_cut_word_mod27 (a>=2): % 27 = 16*core % 27
ok = True
for a in range(2, 4):
    for core in range(0, 60):
        ok &= (Q_mod(a, core, 3) == (16*core) % 27)
print("omega_cut_word_mod27 (a>=2):", ok)
# (e) omega_level2_digit: digit3 (4^(3^a*core)) (a+2) = (omegaCutWord a core % 9)/3
ok = True
for a in range(0, 4):
    for core in [1, 2, 4, 5, 7, 13, 22, 100, 941, 5003]:
        ok &= (pow4_digit(3**a * core, a+2) == (Q_mod(a, core, 2) // 3))
print("omega_level2_digit:", ok)
# (f) paid shadows: 4^0,4^1,4^4 all-quiet; 4^2,4^3,4^5..4^7 not
paid = [0,1,4]; nonpaid=[2,3,5,6,7]
def allquiet(K, upto=40):
    return all(pow4_digit(K,p)!=2 for p in range(upto))
print("paid shadows quiet:", all(allquiet(m) for m in paid),
      "nonpaid have a 2:", all(not allquiet(m) for m in nonpaid))
# (g) 4^K = 1 + 3^(s+1) Q_s(u): digits of 4^K at rows >= s+1 are Q's rows
ok = True
for (s,u) in [(1,4),(1,7),(2,4),(2,7),(3,13),(1,40),(0,1),(0,4)]:
    K = 3**s*u
    for j in range(0, 12):
        d = pow4_digit(K, s+1+j)
        q = rowQ(s, u, j)
        ok &= (d == q)
print("digit(4^K, s+1+j) == row j of Q_s(u):", ok)
# (h) cube recurrence omega_tripling_cut_word
ok = True
for s in range(0, 4):
    for core in [1,4,7,13,100,941]:
        W = omega_cut_word_exact(s, core) if core <= 100 else None
        if W is None: continue
        lhs = omega_cut_word_exact(s+1, core)
        rhs = W + 3**(s+1)*W*W + 3**(2*s+1)*W**3
        ok &= (lhs == rhs)
print("omega_tripling_cut_word (cube recurrence):", ok)
# (i) march law omega_tripling_digit_transfer (s>=1, core%3=1):
#    digit3 (4^(3^(s+1)*core)) (2s+3) = (digit3 (4^(3^s*core)) (2s+2) + 1)%3
ok = True
for s in range(1, 4):
    for core in [1,4,7,13,22,100,941, 3**6+1]:
        ok &= (pow4_digit(3**(s+1)*core, 2*s+3) == (pow4_digit(3**s*core, 2*s+2)+1)%3)
print("omega_tripling_digit_transfer (march):", ok)

print()
print("=== 1. window law W(s,j): minimal w with row j of Q_s(u) <- u mod 3^w ===")
for s in [0,1,2,3]:
    out = []
    for j in range(0, 13):
        w = None
        for wtry in range(0, j+4):
            good = True
            for u in range(0, 3**(wtry+3), 7):   # sample bases
                for t in [0,1,2,3,4,5]:
                    u2 = u + t*3**wtry
                    if rowQ(s, u, j) != rowQ(s, u2, j):
                        good = False; break
                if not good: break
            if good:
                w = wtry; break
        out.append((j, w))
    print(f"s={s}: " + " ".join(f"j{j}:w{w}" for j,w in out))

print()
print("=== 2. head-class quietness of rows 0,1 ===")
# s>=1: Q_s(u)%9 = 7u%9; quiet heads {0,3,4,7}\... -> u mod 9 in {0,3,4,7} & 3!|u -> {4,7}
for s in [1,2,3]:
    heads = [u for u in range(9) if all(digit3(Q_mod(s,u,2),j)!=2 for j in [0,1])]
    print(f"s={s}: quiet (row0,row1) heads u mod 9: {sorted(heads)}  (3∤u -> {{4,7}})")
heads0 = [u for u in range(27) if all(digit3(Q_mod(0,u,3),j)!=2 for j in [0,1,2])]
print("s=0: quiet (row0..2) heads u mod 27:", sorted(heads0), " (3∤u -> mod9 in {1,4})")
