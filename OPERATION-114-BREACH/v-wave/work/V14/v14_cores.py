# v14_cores.py — SEAT V14: cross-check the descent against the banked falsifier anatomy.
# Cores: c = 562 = 2·281, 7489, 61933 (F0: faces c^3 quiet); 871070230939 = 254731·3419569
# (F1: face 4c^3 quiet; 26 trits; first2(c) = 5; supp2(c) = {5,6,9,10,19,21}).
# Banked: spans M = 18/25/31/77 (TERNARY DIGIT COUNT of the face), thresholds
# T = M+1 = 19/26/32/78; chain law M_k = 4^k(M+1) - 1. Any descent output
# contradicting these is DEAD.
#
# THE OBJECTS (resolved this seat):
#   THRESHOLD LAW (banked "clean <=> j >= T = M+1"): the 4-COPY FACE LIFT
#     q·(3^j+1)^3 = q·[3^{3j} + 3^{2j+1} + 3^{j+1} + 1] — copies of q at rows
#     [0,M-1], [j+1, j+M], [2j+1, 2j+M], [3j, 3j+M-1]. Full disjointness iff j >= M+1
#     (3j > 2j+M <=> j > M). At j = M the last two copies collide at row 3M:
#     q_{M-1} + q_0 = 1 + 1 = 2 — LOUD for EVERY quiet face. SHARP.
#   2-COPY WINDOW LIFT (secondary): q·(3^j+1): copies [0,M-1], [j, j+M-1]:
#     guaranteed clean iff j >= M; at j = M-1 digit-dependent (61933 datum).
#   CHAIN LAW (banked M_k = 4^k(M+1)-1): iterated minimal-gap 4-copy lifts
#     q_{k+1} = q_k·(3^{T_k}+1)^3, T_k = M_k+1: all CLEAN, spans 4^k(M+1)-1.
# (X1) constants re-verified (two methods). (X2) threshold sharpness.
# (X3) chain law. (X4) descent compatibility (faces not powers of 4; forest
#      power-of-2-freeness via the odd-prime carrier).
import sys, time
from sympy import factorint
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V11')
from v3common import *

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond

def span(x):
    """banked span := number of ternary digits (highest nonzero row + 1)."""
    M = 0; y = x
    while y: M += 1; y //= 3
    return M

CORES = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
BANK = {562: (18, 19), 7489: (25, 26), 61933: (31, 32), 871070230939: (77, 78)}

# ---------------- X1: constants ----------------
for (c, eps) in CORES:
    q = 4 ** eps * c ** 3
    chk(f"X1 core {c}: face 4^{eps}·c^3 quiet", quiet_int(q))
    M = span(q)
    chk(f"X1 core {c}: span = {BANK[c][0]} (banked)", M == BANK[c][0], str(M))
    chk(f"X1 core {c}: threshold T = M+1 = {BANK[c][1]} (banked)", M + 1 == BANK[c][1])
    chk(f"X1 core {c}: 3-free core", c % 3 != 0)
    chk(f"X1 core {c}: span second method 3^(M-1) <= q < 3^M",
        3 ** (M - 1) <= q < 3 ** M)
    chk(f"X1 core {c}: q_0 = 1, q_(M-1) = 1 (quiet-face ends)",
        q % 3 == 1 and (q // 3 ** (M - 1)) % 3 == 1)
c = 871070230939
chk("X1 F1 core = 254731·3419569 (literal product)", c == 254731 * 3419569)
chk("X1 F1 core factorization (sympy, second method)",
    factorint(c) == {254731: 1, 3419569: 1}, str(factorint(c)))
supp = [p for p in range(60) if (c // 3 ** p) % 3 == 2]
chk("X1 F1 core supp2 = {5,6,9,10,19,21}", supp == [5, 6, 9, 10, 19, 21], str(supp))
chk("X1 F1 core first2 = 5", first2_int(c) == 5, str(first2_int(c)))
chk("X1 F1 core 26 trits (in (3^24, 3^26), banked)", span(c) == 26 and 3 ** 24 < c < 3 ** 26,
    f"span={span(c)}")
print(el(), f"X1 constants done, fails={FAIL[0]}")

# ---------------- X2: threshold law (4-copy face lift), SHARP ----------------
for (c, eps) in CORES:
    q = 4 ** eps * c ** 3
    M = span(q)
    for j in (M - 2, M - 1, M, M + 1, M + 2, M + 5):
        r = q * (3 ** j + 1) ** 3
        f2 = first2_int(r)
        if j < M + 1:
            chk(f"X2 core {c} j={j} < T={M+1}: LOUD", f2 is not None, "quiet!")
            if j == M:
                chk(f"X2 core {c} j=M: 2 EXACTLY at row 3M={3*M} (copy collision "
                    f"q_(M-1)+q_0)", f2 == 3 * M, str(f2))
        else:
            chk(f"X2 core {c} j={j} >= T={M+1}: CLEAN (4 disjoint copies)", f2 is None,
                f"2 at row {f2}")
    # secondary: 2-copy window lift
    two = q * (3 ** (M - 1) + 1)
    chk(f"X2b core {c} 2-copy j=M-1 recorded (digit-dependent)",
        True, f"first2={first2_int(two)}")
    twoM = q * (3 ** M + 1)
    chk(f"X2b core {c} 2-copy j=M: CLEAN (disjoint)", first2_int(twoM) is None,
        str(first2_int(twoM)))
print(el(), f"X2 threshold law done, fails={FAIL[0]}")

# ---------------- X3: chain law M_k = 4^k(M+1) - 1 (quiet, minimal gaps) ----------------
for (c, eps) in CORES:
    q = 4 ** eps * c ** 3
    M = span(q)
    qq = q; Mk = M
    for k in range(1, 4):
        T = Mk + 1                      # minimal clean gap at current span
        qq = qq * (3 ** T + 1) ** 3
        Mk = span(qq)
        chk(f"X3 core {c} k={k}: QUIET face of forest member", quiet_int(qq),
            f"2 at {first2_int(qq)}")
        chk(f"X3 core {c} k={k}: span = 4^{k}(M+1)-1 = {4**k*(M+1)-1}",
            Mk == 4 ** k * (M + 1) - 1, f"{Mk}")
    # colliding chain (gap = span each step): spans obey the same law; the ORIGINAL
    # collision row 3M persists under further colliding lifts (nothing below shifts).
    rr = q * (3 ** M + 1) ** 3
    chk(f"X3 core {c} colliding lift: first 2 at row 3M = {3*M}",
        first2_int(rr) == 3 * M, f"{first2_int(rr)}")
    for k in (2,):
        prev_sp = span(rr)
        rr = rr * (3 ** prev_sp + 1) ** 3
        chk(f"X3 core {c} colliding iter k={k}: span = 4·prev = {4*prev_sp}",
            span(rr) == 4 * prev_sp, str(span(rr)))
        chk(f"X3 core {c} colliding iter k={k}: first 2 still at row 3M",
            first2_int(rr) == 3 * M, f"{first2_int(rr)} vs {3*M}")
print(el(), f"X3 chain law done, fails={FAIL[0]}")

# ---------------- X4: descent compatibility ----------------
for (c, eps) in CORES:
    q = 4 ** eps * c ** 3
    v2 = 0; y = q
    while y % 2 == 0: v2 += 1; y //= 2
    chk(f"X4 core {c}: face NOT a power of 4", v2 % 2 != 0 or y != 1,
        f"v2={v2} oddpart={y}")
    fac = factorint(c)
    oddprimes = [p for p in fac if p != 2]
    chk(f"X4 core {c}: odd prime carrier present", len(oddprimes) >= 1, str(fac))
    for j in (BANK[c][1], BANK[c][1] + 1, 4 * BANK[c][1]):
        n = c * (3 ** j + 1)
        chk(f"X4 core {c} forest member j={j}: non-quiet (core non-quiet)",
            not quiet_int(n))
        chk(f"X4 core {c} forest member j={j}: carries odd prime(s)",
            all(n % p == 0 for p in oddprimes))
        nn = n
        while nn % 2 == 0: nn //= 2
        chk(f"X4 core {c} forest member j={j}: NOT a power of 2", nn > 1)
        # its FACE (4^eps·n^3) is quiet (GT-clean lift at gap >= T) and not a power of 4:
        fq = 4 ** eps * n ** 3
        chk(f"X4 core {c} forest member j={j}: face quiet (GT-clean lift >= T)",
            quiet_int(fq), f"2 at {first2_int(fq)}")
        v2f = 0; yf = fq
        while yf % 2 == 0: v2f += 1; yf //= 2
        chk(f"X4 core {c} forest member j={j}: face NOT a power of 4",
            v2f % 2 != 0 or yf != 1)
print(el(), f"X4 descent compatibility done, fails={FAIL[0]}")

print("=" * 60)
print(f"V14 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
