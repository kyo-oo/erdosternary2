# A14 part 5 — K_J calibration (J=7..12) + 256/64 non-certification + base-lemma receipts
# + s=7 extension of the class table (to close the class-level descent graph).
import sys
sys.path.insert(0, '/home/z/my-project/swarm')

def digit3p(x, p): return (x // 3**p) % 3
def first2(K, W=150):
    for p in range(W):
        if digit3p(pow(4, K, 3**(p + 1)), p) == 2:
            return p
    return None
def v3(m):
    s = 0
    while m % 3 == 0:
        m //= 3; s += 1
    return s
DEAD27 = {2, 5, 6, 7, 8}
HEADS = {4, 7}

def chain_ext(m):
    steps = []
    while m >= 5:
        if m % 9 in DEAD27: return ('mod27dead', m, steps)
        s = v3(m); u = m // 3**s
        if s == 0:
            if m % 9 == 1: return ('s0_nonhead_u1', m, steps)
            steps.append((s, u, (m - 1) // 3)); m = m - 1
        else:
            if u % 9 not in HEADS:
                return ('pure_scale_1' if u == 1 else 'pure_scale_2' if u == 2 else 'guard_nonhead', m, steps)
            n = (u - 1) // 3
            steps.append((s, u, n)); m = m - 3**s
    return ('below5', m, steps)

print("[5a] BASE LEMMA receipts (I13: lteCoeff S % 9 = 7; 4^(3^S) first 2 at row S+2;")
print("     4^(2*3^S) first 2 at row S+1; pure-scale sheets non-quiet):")
for S in range(1, 11):
    lte = (4**(3**S) - 1) // 3**(S + 1)
    p1 = first2(3**S, 3 * S + 8)
    p2 = first2(2 * 3**S, 3 * S + 8)
    ok = (lte % 9 == 7 and p1 == S + 2 and p2 == S + 1)
    print(f"     S={S}: lteCoeff%9={lte % 9} (want 7); first2(4^(3^S)) = row {p1} (want {S+2}); "
          f"first2(4^(2*3^S)) = row {p2} (want {S+1}) -> {'PASS' if ok else 'FAIL'}")

print("\n[5b] K_J CALIBRATION (K_J = 858 + sum_{j=7..J} 3^j), J=7..12:")
print("     known: family survives every FIXED window (Wolfram, refutation #1);")
print("     audit: actual first-2 row of 4^(K_J) (window 150), descent chain + where the")
print("     transport must fire (first non-quiet chain member and its row).")
for J in range(7, 13):
    K = 858 + sum(3**j for j in range(7, J + 1))
    s = v3(K); u = K // 3**s
    p = first2(K)
    # windows survived
    win20 = all(digit3p(pow(4, K, 3**(q + 1)), q) != 2 for q in range(20))
    win40 = all(digit3p(pow(4, K, 3**(q + 1)), q) != 2 for q in range(40))
    # descent chain + first-2 row of every member
    t, mB, steps = chain_ext(K)
    rows = []
    mm = K
    for (ss, uu, nn) in steps:
        rows.append(first2(mm))
        mm = mm - 3**ss
    rows.append(first2(mm))
    print(f"     J={J}: K={K}, v3={s}, unit u={u} (u%27={u%27}, head={u%9 in HEADS}); "
          f"4^K first 2 at row {p}; quiet through rows<20: {win20}, <40: {win40}")
    print(f"          chain ({len(steps)} steps) terminal {t} at {mB}; member first-2 rows {rows}")

print("\n[5c] 256/64 NON-CERTIFICATION (the trap):")
t256 = []
x = 256
while x:
    t256.append(x % 3); x //= 3
t64 = []
x = 64
while x:
    t64.append(x % 3); x //= 3
print(f"     4^4 = 256 = {t256[::-1]} (ternary, high..low): quiet = {all(d != 2 for d in t256)}")
print(f"     4^3 =  64 = {t64[::-1]}: has 2 at row {t64.index(2)}; 256/4 = 64 (refutation #3 counterexample base)")
print(f"     m=4: s=0, u=4 (head 4 mod 9); child candidate m'=3 = 3^1*1, child unit n=1:")
print(f"       n%9 = 1 not in {{4,7}} -> child NOT head-certified; ALSO descent_step_transport")
print(f"       requires s>=1 and m=4 has s=0 -> the transport CANNOT fire: 256 survives the genealogy")
print(f"       (consistent: 4^3 = 64 non-quiet would otherwise force a 2 into quiet 256).")
print(f"     m=4 chain: {chain_ext(4)}")

print("\n[5d] s=7 EXTENSION of the class table (close the class descent graph):")
def Qs(s, u, N):
    M = 3**(N + s + 1)
    return ((pow(4, (3**s) * u, M) - 1) // 3**(s + 1)) % 3**N
def rowQ(s, u, j): return (Qs(s, u, j + 1) // 3**j) % 3
for s in [7]:
    n0 = s + 2
    mod = 3**(n0 + 1)
    root = [u for u in range(mod) if u % 9 in HEADS
            and all(rowQ(s, u, j) != 2 for j in range(0, n0 + 1))]
    levels = {n0: root}
    for n in range(n0, 12):
        nxt = []
        for u in levels[n]:
            for t in range(3):
                u2 = u + t * 3**(n + 1)
                if rowQ(s, u2, n + 1) != 2:
                    nxt.append(u2)
        levels[n + 1] = nxt
    print(f"     s=7 quiet-tree level sizes: " + " ".join(f"n{n}:{len(v)}" for n, v in sorted(levels.items())))
    for c in range(27):
        if c % 9 in HEADS and c % 3 != 0:
            cnts = {n: sum(1 for u in lev if u % 27 == c) for n, lev in sorted(levels.items())}
            dead = [n for n, k in sorted(cnts.items()) if k == 0]
            child = Counter = {}
            from collections import Counter as Ctr
            ch = Ctr()
            for u in levels[max(levels)]:
                ch[((u - 1) // 3) % 27] += 1
            print(f"     s=7 class {c:>2}: {'KILLED@n=' + str(dead[0]) if dead else 'ALIVE (infinite tree)'}"
                  f"; child classes at s=8: {dict(sorted(ch.items()))}")

print("\n[5e] CLASS-LEVEL DESCENT GRAPH (from [4f]/[5d]; child head classes at s+1 only):")
print("     (1,13)->(2,22);  (2,22)->(3,7),(3,16);  (3,7)/(3,16)->non-heads DEAD END;")
print("     (3,22)->(4,7);  (4,7)->non-heads DEAD END;  (s,22)->(s+1,7)[alive],(s+1,25)[killed];")
print("     (s,7)->non-heads;  (s,4)->non-heads;  (s,16)->non-heads;  killed at guard: (1,7),(1,22),(s>=2: 13,25).")
print("     => every class chain terminates; ALL terminal kills are of the NON-HEAD-CHILD type")
print("        (the type blocked by the 256/64 child-head reading of the certificate).")
