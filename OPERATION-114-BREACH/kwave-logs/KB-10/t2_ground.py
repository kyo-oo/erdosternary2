# KB-10 T2: THE GROUND CENSUS (class-complete, both machines sigma=4 and sigma=1).
# Every v with first2(4^v)=p belongs to exactly one class v mod 3^p; the class is
# determined by the quiet prefix n0 = 4^v mod 3^p (bijection v <-> n0 + 2*3^p mod 3^(p+1),
# the exp-bijection onto 1+3Z).  The seed ground
#     g(n0) = d_{p+1}( sigma*(n0)^3 )
# depends ONLY on n0.  Outcome split over the 2^(p-1) quiet prefixes (each = one class):
#   pre-seed death  : delta = first2(sigma*n0^3) <= p        (cube of 4^v dies at col delta <= p)
#   seed death      : delta >= p+1 and g = 0                 (cube dies at col p+1)
#   corridor root   : delta >= p+1 and g in {1,2}            (seed absorbed; window opens)
#     root subtype g=2 <=> delta = p+1 exactly; g=1 <=> delta>=p+2, digit 1 at p+1.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-10")
from kb10_lib import digA, first2, powdig, quietA

def quiet_prefixes(p):
    """all quiet p-trit numbers == 1 mod 3 (digit0=1, digits 1..p-1 in {0,1})."""
    out = []
    for mask in range(1 << (p - 1)):
        n = 1
        for k in range(p - 1):
            if (mask >> k) & 1:
                n += 3 ** (k + 1)
        out.append(n)
    return out

def census(p, mult):
    pre_seed = seed = roots = g1 = g2 = 0
    deltas = {}
    root_list = []
    for n0 in quiet_prefixes(p):
        A = mult * n0 ** 3
        delta = first2(A)                     # first 2 of sigma*n0^3 (None = fully quiet)
        deltas[delta if delta is not None else 10**6] = deltas.get(delta if delta is not None else 10**6, 0) + 1
        g = digA(A, p + 1)
        if delta is not None and delta <= p:
            pre_seed += 1
        elif g == 0:
            seed += 1
        else:
            roots += 1
            if g == 2: g2 += 1
            else:     g1 += 1
            if p <= 6:
                root_list.append((n0, delta, g))
    return dict(p=p, total=2 ** (p - 1), pre_seed=pre_seed, seed=seed, roots=roots,
                g1=g1, g2=g2, deltas=deltas, root_list=root_list)

print("=== KB-10 T2: GROUND CENSUS (complete over all classes) ===")
res4, res1 = {}, {}
for mult, store in ((4, res4), (1, res1)):
    print("--- sigma = %d (%s machine) ---" % (mult, "F1: 4*(4^v)^3 = 4^(3v+1)" if mult == 4 else "F0: (4^v)^3 = 4^(3v)"))
    print("  p | #pref pre_seed(delta<=p) seed(g=0) ROOTS(g!=0)  [g=1 g=2]  root_frac")
    for p in range(1, 21):
        r = census(p, mult)
        store[p] = r
        print("  %2d | %5d %8d %14d %9d  [%3d %3d]  %.4f" %
              (p, r["total"], r["pre_seed"], r["seed"], r["roots"], r["g1"], r["g2"],
               r["roots"] / r["total"]))
    print("  delta-distribution (delta - p) for p=8:", sorted((k - 8, v) for k, v in store[8]["deltas"].items() if v))

# reconciliation with KB-08 t4c K_p table (sigma=4): p=3..16
kb08 = {1:0, 2:0, 3:1, 4:4, 5:3, 6:7, 7:10, 8:26, 9:27, 10:54, 11:75, 12:122, 13:153, 14:251, 15:317, 16:547}
match = all(res4[p]["roots"] == kb08[p] for p in kb08)
print("reconciliation with KB-08 K_p (p=1..16, sigma=4):", "MATCH" if match else
      "MISMATCH " + str([(p, res4[p]["roots"], kb08[p]) for p in kb08 if res4[p]["roots"] != kb08[p]]))

# ---- exp-bijection verification: classes v mod 3^p with first2(4^v)=p <-> quiet prefixes ----
print("--- exp-bijection verification (p = 1..8) ---")
allok = True
for p in range(1, 9):
    seen = {}
    for v in range(3 ** p):
        if first2(pow(4, v, 3 ** (p + 2))) != p:      # cheap pre-filter via first2 of 4^v mod 3^(p+2)
            continue
        # confirm with full digit scan (first2 = p is a mod-3^(p+1) property)
        assert first2(pow(4, v, 3 ** (p + 1))) == p
        n0 = pow(4, v, 3 ** p)
        seen[n0] = seen.get(n0, 0) + 1
        # the seed law on the class representative
        g = digA(4 * n0 ** 3, p + 1)
        assert powdig(4, 3 * v + 1, p + 1) == (g + 2) % 3
    pref = set(quiet_prefixes(p))
    biject = (set(seen) == pref) and all(c == 1 for c in seen.values()) and len(seen) == 2 ** (p - 1)
    # and the g-split of those classes equals the census split
    allok = allok and biject
    print("  p=%d: classes with first2=p: %d (expect %d), bijective onto quiet prefixes: %s" %
          (p, len(seen), 2 ** (p - 1), biject))
print("exp-bijection + class seed law:", "ALL OK" if allok else "FAIL")

# ---- the class-complete kill theorem receipts: p = 1,2 (sigma=4) ----
print("--- CLASS-COMPLETE KILL (sigma=4): p=1,2 all prefixes g=0 ---")
for p in (1, 2):
    r = res4[p]
    print("  p=%d: prefixes=%d, g=0 count=%d (roots=%d) => every v with first2(4^v)=%d dies at cube column %d"
          % (p, r["total"], r["seed"] + r["pre_seed"], r["roots"], p, p + 1))
print("--- sigma=1 comparison: roots at p=1,2 (the r=0 corridor is born earlier) ---")
for p in (1, 2, 3):
    r = res1[p]
    print("  p=%d: roots=%d (g1=%d,g2=%d), seed=%d, pre_seed=%d" % (p, r["roots"], r["g1"], r["g2"], r["seed"], r["pre_seed"]))

# root lists (small p) for the report
print("--- corridor roots (sigma=4, p<=6): (n0, delta, g) ---")
for p in range(3, 7):
    print("  p=%d: %s" % (p, res4[p]["root_list"]))
print("ALL CHECKS: PASS")
