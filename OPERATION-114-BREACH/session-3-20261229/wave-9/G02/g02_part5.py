"""G02 part 5: the monolith's unproven hypothesis four_power_happy_climb (GSTInfiniteFourPowerNavigation.lean:141):
   forall K >= 8 there is p >= 3 with digit3(4^K) p = 2 and carry4(4^K) p in {0, 3}   [HappyCell]
and the weaker 'first 2 survives' property.  Exact integers.  Run: python3 -I g02_part5.py
"""
def digit(x, p):
    return (x // 3 ** p) % 3

def carry(R, p):
    return (4 * (R % 3 ** p)) // 3 ** p

KMAX = 2500
ok = 0
first_survives = 0
nfirst2_not_surv = 0
examples = []
maxpos = (0, 0)
for K in range(8, KMAX + 1):
    R = 4 ** K
    L = 0
    while 3 ** L <= R:
        L += 1
    found = None
    first2 = None
    for p in range(0, L):
        if digit(R, p) == 2:
            if first2 is None:
                first2 = p
                fs = carry(R, p) in (0, 3)
            if p >= 3 and carry(R, p) in (0, 3):
                found = p
                break
    ok += (found is not None)
    first_survives += (first2 is not None and first2 >= 3 and carry(R, first2) in (0, 3))
    if first2 is not None and not (first2 >= 3 and carry(R, first2) in (0, 3)):
        nfirst2_not_surv += 1
        if len(examples) < 6:
            examples.append((K, first2, carry(R, first2), found))
    if found is not None and found > maxpos[1]:
        maxpos = (K, found)
print("four_power_happy_climb (K >= 8: exists p >= 3 with digit 2 and carry in {0,3}): K=8..%d -> %d/%d" % (KMAX, ok, KMAX - 7))
print("K whose FIRST digit 2 (at position >= 3) already survives x4: %d/%d ; first 2 destroyed or below 3: %d"
      % (first_survives, KMAX - 7, nfirst2_not_surv))
print("examples (K, first2, carry at first2, first surviving position): %s" % examples)
print("largest first surviving position observed: K=%d p=%d" % maxpos)
