"""Task 4/5: the roof decomposition ("coupled rectangles sharing boundaries") and the survivor tree.

Roof lemma.  Y >= 0, Z = 4Y.  For a cut c >= 0 write Y = A 3^c + B (B = Y mod 3^c), C_c = floor(4B / 3^c).
Then 4B = C_c 3^c + B' with 0 <= B' < 3^c, so  Z = (4A + C_c) 3^c + B'.   Hence
   bottom window  = digits of Z below c  = digits of B' = 4B mod 3^c      (depends on Y mod 3^c only)
   top window     = digits of Z at >= c   = digits of the integer 4A + C_c (depends on A and the ONE carry C_c)
Quietness of Z at column c-1 / c is a joint property of the two windows through C_c in {0,1,2,3}.
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import is_quiet, first2, span, survivor_classes_fast, digits_low, tern

checks = 0
fails = 0
for K in range(1, 41):
    Y = 4 ** (K - 1)
    Z = 4 ** K
    for c in range(0, span(Y) + 2):
        A = Y // 3 ** c
        B = Y % 3 ** c
        Cc = (4 * B) // 3 ** c
        Bp = (4 * B) % 3 ** c
        checks += 1
        if 4 * Y != (4 * A + Cc) * 3 ** c + Bp or not (0 <= Cc <= 3):
            fails += 1
print("Roof lemma identity 4Y = (4A + C_c) 3^c + (4B mod 3^c), C_c in {0,1,2,3}: checks %d (K = 1..40, all cuts), failures %d" % (checks, fails))

print()
print("Per K: cuts c for which the bottom window (4^K mod 3^c) is quiet, and cuts for which the top window")
print("(4^K // 3^c) is quiet.  Both quiet <=> 4^K quiet.  Also the carry C_c at the cut just above the first 2.")
print("K | roof | bottom-quiet cuts | top-quiet cuts | both | C_c at c = first2+1 | longest quiet top window (digits)")
rows = []
for K in range(1, 41):
    Z = 4 ** K
    Y = 4 ** (K - 1)
    w = span(Z)
    bottom = [c for c in range(0, w + 1) if is_quiet(Z % 3 ** c)]
    top = [c for c in range(0, w + 1) if is_quiet(Z // 3 ** c)]
    both = sorted(set(bottom) & set(top))
    f2 = first2(Z)
    c1 = (f2 + 1) if f2 is not None else None
    Cc = (4 * (Y % 3 ** c1)) // 3 ** c1 if c1 is not None else None
    longest_top = w - (max([c for c in top]) ) if top else 0  # number of digits of the largest quiet top window
    rows.append(dict(K=K, roof=w, bottom=bottom, top=top, both=both, C_at_first2_plus_1=Cc))
    print("%d | %d | %s | %s | %s | %s | %d" % (K, w, "0..%d" % max(bottom), "%d..%d" % (min(top), max(top)), both, Cc, longest_top))
json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "t5_roof_K1_40.json"), "w"))

print()
print("Survivor tree of exponents: classes K mod 3^(P-1) with 4^K quiet below column P (row P).")
print("P | modulus 3^(P-1) | #survivors | = 2^(P-1)? | 21 survivor? | 63 survivor?")
surv = {}
for P in range(1, 12):
    S = survivor_classes_fast(P)
    surv[P] = set(S)
    print("%d | %d | %d | %s | %s | %s" % (P, 3 ** (P - 1), len(S), len(S) == 2 ** (P - 1), (21 in S) if 21 < 3 ** (P - 1) else "n/a", (63 in S) if 63 < 3 ** (P - 1) else "n/a"))
# cross-check P <= 9 against the direct definition
direct_ok = True
for P in range(1, 10):
    Sd = set()
    M = 3 ** (P - 1)
    for K in range(M):
        if is_quiet(pow(4, K, 3 ** P)):
            Sd.add(K)
    if Sd != surv[P]:
        direct_ok = False
print("lifted tree == direct definition for P = 1..9:", direct_ok)
print()
print("Where do K = 21 and K = 63 die?  first2(4^21) = %d, first2(4^63) = %d ;  4^21 mod 3^5 = %s_3, 4^63 mod 3^5 = %s_3" % (first2(4 ** 21), first2(4 ** 63), tern(pow(4, 21, 3 ** 5)), tern(pow(4, 63, 3 ** 5))))
# residues newly forbidden at each row P: lifts of survivors of row P-1 that fail at row P
print()
print("Residues newly forbidden at row P (survive below column P-1 but not below column P), for P = 2..6:")
for P in range(2, 7):
    prev = surv[P - 1]
    M = 3 ** (P - 2)
    newforb = []
    for a in prev:
        for t in range(3):
            K = a + t * M
            if not is_quiet(pow(4, K, 3 ** P)):
                newforb.append(K)
    print("  P=%d: %d residues mod %d: %s" % (P, len(newforb), 3 ** (P - 1), sorted(newforb)))
