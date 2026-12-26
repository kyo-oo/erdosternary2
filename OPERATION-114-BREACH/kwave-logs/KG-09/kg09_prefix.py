#!/usr/bin/env python3
"""KG-09 Task C: the corridor prefix census (class-level seed partition), p = 1..20, both faces.

For each p and sigma in {0,1}: enumerate ALL 2^{p-1} quiet prefixes n0 (n0 = 1 mod 3,
digits 0..p-1 in {0,1}), compute A = 4^s * n0^3 exactly (mod 3^{p+2}) and classify the
corridor class:
  pre-seed : first2(A) = delta_A <= p          (cube dies at delta_A, class-complete)
  ground-0 : A quiet on 0..p and a_{p+1} = 0   (cube dies at exactly p+1, class-complete)
  root     : A quiet on 0..p and a_{p+1} != 0  (class survives the seed; deeper fate splits)
K_p = #roots. Cross-checked against KB-10 t2 (hardcoded). Root structure dump for p <= 12.
Also: the g-distribution over all prefixes (the corridor-conditional ground law).
Writes kg09_prefix_census.csv + kg09_roots_dump.txt.
"""
import sys
FAIL = []
def check(cond, msg):
    if not cond: FAIL.append(msg); print("FAIL:", msg)

def digits_le(x, n): return [(x // 3**i) % 3 for i in range(n)]

# KB-10 t2 reference (verified there by independent implementation; re-verified here):
# sigma=1 (=KB-10 "sigma=4") ROOTS p=1..20 ; sigma=0 (=KB-10 "sigma=1") ROOTS p=1..20
REF_ROOTS = {1: [0,0,1,4,3,7,10,26,27,54,75,122,153,251,317,547,643,1096,1306,2217],
             0: [0,1,0,3,2,9,7,19,24,50,61,128,133,281,317,604,673,1298,1443,2715]}
REF_PRE   = {1: [0,0,0,1,6,15,37,84,194,415,884,1843,3808,7769,15789,31895,64337,129317,259730,520766],
             0: [0,0,1,2,7,16,41,89,197,418,886,1833,3794,7721,15723,31763,64130,128933,259164,519771]}
REF_SEED  = {1: [1,2,3,3,7,10,17,18,35,43,65,83,135,172,278,326,556,659,1108,1305],
             0: [1,1,3,3,7,7,16,20,35,44,77,87,169,190,344,401,733,841,1537,1802]}

PMAX = 20
roots_dump = open("kg09_roots_dump.txt", "w")
csv = open("kg09_prefix_census.csv", "w")
csv.write("sigma,p,npref,pre_seed,ground_zero,roots,g1,g2,gdist_0,gdist_1,gdist_2\n")

# g-distribution storage for the marginal analysis
marginal = {1: {}, 0: {}}

for s in (1, 0):
    print(f"===== sigma = {s} (cube 4^(3v+{s})) =====")
    print("  p |  npref  pre_seed  ground0  ROOTS [g=1 g=2] | g-dist over ALL prefixes (0/1/2) | K_p ref")
    for p in range(1, PMAX+1):
        M = 3**(p+2)
        mult = 4**s
        npre = nseed = nroot = g1 = g2 = 0
        gd = [0, 0, 0]     # g-distribution over ALL 2^{p-1} prefixes
        pre_delta_hist = {}   # delta_A -> count (pre-seed)
        roots_list = []
        # enumerate quiet prefixes: digit0 = 1, digits 1..p-1 in {0,1}
        for mask in range(2**(p-1)):
            n0 = 1
            m = mask; i = 1
            while m:
                if m & 1: n0 += 3**i
                m >>= 1; i += 1
            A = mult * (n0**3 % M) % M
            # scan digits 0..p for a 2 (pre-seed) then g
            x = A; kind = None
            for i in range(p+1):
                d = x % 3
                if d == 2:
                    kind = ('pre', i); break
                x //= 3
            if kind is None:
                g = x % 3            # digit p+1
                gd[g] += 1
                if g == 0:
                    kind = ('seed', None); nseed += 1
                else:
                    kind = ('root', g)
                    nroot += 1
                    if g == 1: g1 += 1
                    else: g2 += 1
                    if p <= 12: roots_list.append(n0)
            else:
                gd[(A // 3**(p+1)) % 3] += 1
                pre_delta_hist[kind[1]] = pre_delta_hist.get(kind[1], 0) + 1
            npre_c = None
        npref = 2**(p-1)
        check(npre := (sum(pre_delta_hist.values())) + nseed + nroot == npref,
              f"C count p={p} s={s}")
        check(nroot == REF_ROOTS[s][p-1], f"C K_p p={p} s={s}: {nroot} vs {REF_ROOTS[s][p-1]}")
        check(sum(pre_delta_hist.values()) == REF_PRE[s][p-1], f"C pre p={p} s={s}")
        check(nseed == REF_SEED[s][p-1], f"C seed p={p} s={s}")
        if p <= 12 and s == 0:
            print(f"  {p:2d} | {npref:6d} {sum(pre_delta_hist.values()):9d} {nseed:8d} {nroot:6d} [{g1:4d} {g2:4d}] | {gd} | {REF_ROOTS[s][p-1]}  pre-delta-hist {dict(sorted(pre_delta_hist.items()))}")
        else:
            print(f"  {p:2d} | {npref:6d} {sum(pre_delta_hist.values()):9d} {nseed:8d} {nroot:6d} [{g1:4d} {g2:4d}] | {gd} | {REF_ROOTS[s][p-1]}")
        marginal[s][p] = (gd, nseed, nroot, sum(pre_delta_hist.values()))
        csv.write(f"{s},{p},{npref},{sum(pre_delta_hist.values())},{nseed},{nroot},{g1},{g2},{gd[0]},{gd[1]},{gd[2]}\n")
        if p <= 12:
            roots_dump.write(f"sigma={s} p={p} roots({nroot}): " +
                             " ".join(str(n) for n in sorted(roots_list)) + "\n")
            if p <= 9:
                for n in sorted(roots_list):
                    roots_dump.write(f"   sigma={s} p={p} root n0={n} = {digits_le(n, p)} (LE digits 0..{p-1})\n")

roots_dump.close(); csv.close()

# --- falsifier prefix membership receipts ---
print("===== falsifier prefix membership (root classes) =====")
FALS = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
for c, s in FALS:
    # first2(c) = p_c ; n0 = c mod 3^{p_c}
    ds = digits_le(c, 30)
    pc = ds.index(2)
    n0 = c % 3**pc
    M = 3**(pc+2)
    A = (4**s) * (n0**3 % M) % M
    dA = digits_le(A, pc+2)
    is_root = all(d <= 1 for d in dA[:pc+1]) and dA[pc+1] != 0
    print(f"  c={c} sigma={s}: first2={pc}, prefix n0={n0} ({digits_le(n0,pc)}), A quiet0..{pc} & g!=0: {is_root}")
    check(is_root, f"falsifier prefix root c={c}")

# --- the corridor-conditional ground law: P(g=0 | corridor(p)) decomposed ---
print("===== corridor-conditional seed law (class level, from the census above) =====")
print("  (early = pre+ground = 1 - K_p/2^{p-1};  ground-only = seed/2^{p-1})")
for s in (1, 0):
    row = []
    for p in range(1, 21):
        gd, nseed, nroot, npre = marginal[s][p]
        npref = 2**(p-1)
        row.append(f"p{p}:{(nseed+npre)/npref:.3f}")
    print(f"  sigma={s}: early-kill fraction per p: " + " ".join(row))

if FAIL:
    print("FAILURES:", len(FAIL)); sys.exit(1)
print("ALL CHECKS: PASS")
