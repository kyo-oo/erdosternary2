# I04 claim (1): Descent Lemma (KA-11 LINK 5). Terminal table + pow2 brute force.
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *

print("== A. eleven terminal strings 4^m, m in {0,1,2,3,4,6,7,12,13,15,16} ==")
quiet_ms = []
for m in [0, 1, 2, 3, 4, 6, 7, 12, 13, 15, 16]:
    x = 4 ** m
    q = quiet(x)
    if q:
        quiet_ms.append(m)
    if m <= 7:
        print(f"m={m:2d} 4^m={x:6d} = {s3(x)}_3 quiet={q} first2={first2(x)}")
    else:
        print(f"m={m:2d} 4^m={x} quiet={q} first2={first2(x)} #2s={len(twos(x))}")
print("quiet among the 11:", quiet_ms, "(claim: exactly {0,1,4})")

print("== B. membership table {1,2,4,16,64,256,1024} x {F0,F1} ==")
for v in range(7):
    n = 4 ** v
    f0, f1 = inF(n, 0), inF(n, 1)
    print(f"4^{v}={n:5d} quiet={quiet(n)} F0={f0} F1={f1}  (face exponents 3v={3*v} for F0, 3v+1={3*v+1} for F1)")
print("claim: F1 cap {1,2,4,16,256,1024} = {1,4}; F0 = {1}")

print("== C. mod-8 shift lemma: (3^j+1) | 2^w  ==> j in {0,1}; brute j<=80, w<=40 ==")
hits = []
for j in range(0, 81):
    f = 3 ** j + 1
    for w in range(0, 41):
        if pow2(w) % f == 0:
            hits.append((j, w))
print("pairs (j,w) with 3^j+1 | 2^w:", hits)
print("3^j+1 is a 2-power iff j in:", [j for j in range(81) if (3 ** j + 1) & (3 ** j) == 0 or ((3**j+1) & ((3**j+1)-1)) == 0])

print("== D. ODD-2: 2^odd mod 9 in {2,5,8} and non-quiet, w<=3000 ==")
bad = 0
for w in range(1, 3001, 2):
    if pow(2, w, 9) not in (2, 5, 8):
        bad += 1
print("ODD-2 failures:", bad, " 2^1,2^3,2^5,2^7 =", [s3(2 ** w) for w in (1, 3, 5, 7)])

print("== E. pow2 brute force w=0..WMAX: F0/F1 membership, quietness, core status ==")
WMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
f0m, f1m, nonquiet_members = [], [], []
quiet_w = []
for w in range(0, WMAX + 1):
    n = pow2(w)
    f0, f1 = inF(n, 0), inF(n, 1)
    q = quiet(n)
    if q:
        quiet_w.append(w)
    if f0:
        f0m.append(w)
    if f1:
        f1m.append(w)
    if f0 or f1:
        if not q:
            nonquiet_members.append((w, f0, f1))
print(f"W={WMAX}: quiet powers of 2 at w in {quiet_w}")
print(f"F0 cap pow2 (w): {f0m}   F1 cap pow2 (w): {f1m}")
print(f"non-quiet pow2 F-members in range: {nonquiet_members}")
# core status of 4^v: core iff no j>=1 with (3^j+1)|4^v and 4^v/(3^j+1) in F0UF1
cores = []
for v in range(0, min(WMAX, 60) // 2 + 1):
    n = 4 ** v
    is_core = True
    for j in range(1, 41):
        f = 3 ** j + 1
        if n % f == 0 and (inF(n // f, 0) or inF(n // f, 1)):
            is_core = False
    if is_core:
        cores.append(v)
print("4^v that are CORES (v<=30):", cores)
print("4^v that are F-members AND cores:", [v for v in cores if inF(4 ** v, 0) or inF(4 ** v, 1)])
