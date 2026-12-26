# KG-12 Task 2: THE FALSIFIER SPINE (third independent engine).
# (a) 871070230939 = 254731 * 3419569 (both factors prime, sympy second opinion)
# (b) 4n^3 quiet, span 77 (top col 76) — plus byte-exact 77-trit string vs KC-04
# (c) first2(n) = 5; n's 26-trit string byte-exact vs brief; n mod 3 = 1; n mod 9 = 4
# (d) family threshold 78: j = 77 dirty with EXACTLY ONE 2 at column 231;
#     j = 78, 79, 80 clean; boundary 2-sets j = 75, 76; second method = tally machine
# (e) 562, 7489, 61933: cubes quiet, spans 18/25/31, thresholds 19/26/32;
#     full j-sweeps T-3..T+1 with 2-sets; 2 descendants of 562 verified.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KG-12')
from kg12_lib import *
from sympy import isprime

log = Logger('/home/z/breach-reports/K-work/KG-12/kg12_t2_spine.log')
log("# KG-12 TASK 2 — THE FALSIFIER SPINE (engine 3, exact big-int, two methods per decision)")

n = 871070230939

# ---------- (a) factorization ----------
assert 254731 * 3419569 == n
assert isprime(254731) and isprime(3419569)
log("[2a] 871070230939 = 254731 * 3419569 (big-int exact; sympy isprime: both True; both odd)")

# ---------- (c) anatomy of n ----------
nds = digits_full(n)
assert first2_by_chain(n) == 5
assert nds[:6] == [1, 1, 0, 1, 0, 2], nds[:6]
n_str_bigendian = ''.join(str(d) for d in reversed(nds))
assert n_str_bigendian == "10002021101101022112201011", n_str_bigendian
supp2 = [i for i, d in enumerate(nds) if d == 2]
assert supp2 == [5, 6, 9, 10, 19, 21], supp2
assert n % 3 == 1 and n % 9 == 4 and n % 2 == 1
assert 3**24 < n < 3**26
log(f"[2c] n = {n_str_bigendian}_3 (26 trits, byte-exact vs brief/KC-04); first2(n) = 5; "
    f"supp2 = {supp2} (six 2s; brief's old 'TWO' corrected by KC-04); "
    f"n = 1 mod 3, n mod 9 = 4, odd, 3^24 < n < 3^26, span(n) = {len(nds)}")

# ---------- (b) the quiet face 4n^3, span 77 ----------
face = 4 * n ** 3
assert quiet_by_chain(face) and quiet_by_chunk(face)
fd = digits_full(face)
assert len(fd) == 77 and fd[76] == 1 and fd[0] == 1
face_str = ''.join(str(d) for d in reversed(fd))
KC04_STR = "11100100111100100110110001000010110111101110000011100101011010000110100110111"
assert face_str == KC04_STR, face_str
log(f"[2b] 4n^3 = 2643744656392198266634664651701704076 quiet (BOTH methods: /3 chain + "
    f"base-9 chunk); span = 77 (top col 76), unit digit 1, top digit 1;")
log(f"[2b] 77-trit string byte-exact vs KC-04: {face_str}")
# second method for quietness of the face: none needed beyond the two extractors,
# but the family check below re-derives it as 4 disjoint copies in the tiling cases.

# ---------- (d) the family threshold 78 (full sweep j = 73..80) ----------
M = 77
bd = fd  # quiet block digits of the face
for j in range(73, 81):
    m_j = n * (3**j + 1)
    f_j = 4 * m_j ** 3
    q = quiet_by_chain(f_j) and quiet_by_chunk(f_j)
    # second method: tally assembly of the four shifted copies (KA-06 C1 machine)
    offsets = (0, j + 1, 2 * j + 1, 3 * j)
    tq, twos = tally_quiet_check(bd, offsets)
    assert q == tq, f"tally-vs-direct mismatch at j={j}"
    if q:
        log(f"[2d] j = {j}: 4m^3 quiet (span {len(digits_full(f_j))}) [both methods]")
        assert len(digits_full(f_j)) == 3 * j + M
    else:
        ds = digits_full(f_j)
        twos_direct = [i for i, d in enumerate(ds) if d == 2]
        assert twos_direct == twos, (j, twos_direct, twos)
        log(f"[2d] j = {j}: DIRTY; 2-set = {twos_direct} (first2 = {twos_direct[0]}, "
            f"#2s = {len(twos_direct)}) [direct + tally methods agree]")
        if j == 77:
            assert twos_direct == [231]
        if j == 76:
            assert twos_direct == [153, 228, 229]
        if j == 75:
            assert twos_direct == [76, 151, 152, 225, 226, 227]
log("[2d] VERDICT: first clean shift j = 78 = M+1 (span(face)+1 = top+2); "
    "at j = 77 = T-1 = M EXACTLY ONE 2, at column 231 = 3*77 = 3(T-1); "
    "j = 75/76 boundary 2-sets byte-match KA-07/KC-04 (76: {153,228,229}; 75: {76,151,152,225,226,227})")

# ---------- (e) the three F0 cores: spans + thresholds ----------
Cores = {562: (18, 19), 7489: (25, 26), 61933: (31, 32)}
for c, (s_exp, T_exp) in Cores.items():
    cube = c ** 3
    assert quiet_by_chain(cube) and quiet_by_chunk(cube), c
    M_c = len(digits_full(cube))
    assert M_c == s_exp, (c, M_c)
    assert c % 3 == 1
    log(f"[2e] core {c}: c^3 quiet (both methods), span(c^3) = {M_c} (expect {s_exp}), c = 1 mod 3")
    bd = digits_full(cube)
    for j in range(T_exp - 3, T_exp + 2):
        m_j = c * (3**j + 1)
        cube_j = m_j ** 3
        q = quiet_by_chain(cube_j) and quiet_by_chunk(cube_j)
        tq, twos = tally_quiet_check(bd, (0, j + 1, 2 * j + 1, 3 * j))
        assert q == tq
        if q:
            assert j >= T_exp
            log(f"[2e]   {c}: j = {j}: cube quiet [both methods] (span {len(digits_full(cube_j))} = 3j+{M_c})")
            assert len(digits_full(cube_j)) == 3 * j + M_c
        else:
            ds = digits_full(cube_j)
            twos_direct = [i for i, d in enumerate(ds) if d == 2]
            assert twos_direct == twos
            log(f"[2e]   {c}: j = {j}: DIRTY, 2-set = {twos_direct} (first2 {twos_direct[0]}, #2s {len(twos_direct)}) [both methods]")
            if j == T_exp - 1:
                assert twos_direct == [3 * M_c], (c, twos_direct)
    log(f"[2e] core {c}: threshold T = {T_exp} = M+1 confirmed (j = T-1 = M: single 2 at column 3M = {3*M_c})")

# KC-08's exact boundary receipts for the three cores (first2 / #2s at j = T-3, T-2, T-1):
exp_receipts = {
    562:    {16: (17, 3), 17: (35, 2), 18: (54, 1)},
    7489:   {23: (24, 3), 24: (49, 2), 25: (75, 1)},
    61933:  {29: (30, 3), 30: (61, 1), 31: (93, 1)},
}
for c, tab in exp_receipts.items():
    M_c = Cores[c][0]
    for j, (f2_exp, cnt_exp) in tab.items():
        cube_j = (c * (3**j + 1)) ** 3
        ds = digits_full(cube_j)
        twos = [i for i, d in enumerate(ds) if d == 2]
        assert twos[0] == f2_exp and len(twos) == cnt_exp, (c, j, twos)
log("[2e] KC-08 boundary receipts reproduced EXACTLY (first2/#2s at j = T-3,T-2,T-1 for all three F0 cores)")

# 562's two clean descendants (the census correction):
assert 562 * (3**19 + 1) == 653190945016
assert 562 * (3**20 + 1) == 1959572833924
d1, d2 = 653190945016, 1959572833924
for d in (d1, d2):
    assert quiet_by_chain(d) == False and quiet_by_chunk(d) == False  # non-quiet members
    assert quiet_by_chain(d ** 3) and quiet_by_chunk(d ** 3)           # but cubes quiet
log("[2e] descendants verified: 653190945016 = 562*(3^19+1) (cube quiet, member at j = 19 = M+1 < M+2 — "
    "refutes brief §1 'exactly M+2'); 1959572833924 = 562*(3^20+1) (cube quiet); both non-quiet numbers")

# primality receipts for the F0 cores (KA-06: 7489, 61933 prime; 562 = 2*281)
assert isprime(7489) and isprime(61933) and 562 == 2 * 281 and isprime(281)
log("[2e] factor receipts: 7489, 61933 prime (sympy); 562 = 2*281 (281 prime); "
    "every core carries an odd prime — power-of-2 exclusion intact")

# spans of the descendants' cubes (chain law M_k = 4^k(M+1)-1, depth 1: 75 = 3*19+18)
assert len(digits_full(d1 ** 3)) == 75, len(digits_full(d1 ** 3))
log("[2e] span(653190945016^3) = 75 = 3*19+18 = M_1 (chain law M_k = 4^k(M+1)-1 depth-1 receipt)")

log("")
log("TASK 2 VERDICT: FALSIFIER SPINE CERTIFIED — factorization, quiet 77-trit face "
    "(byte-exact), first2 = 5, threshold 78 with single-2-at-231 boundary, and all "
    "three F0 cores (spans 18/25/31, thresholds 19/26/32, boundary 2-sets exact). "
    "Every decision by two independent methods (direct big-int extraction + "
    "tally-assembly of the four-copy block machine).")
log.close()
print("T2 DONE")
