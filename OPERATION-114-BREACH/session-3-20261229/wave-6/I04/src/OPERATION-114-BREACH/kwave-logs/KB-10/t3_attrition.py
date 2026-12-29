# KB-10 T3: THE ATTRITION MAP (integer level) + LADDER EXTENSION.
# For every v <= VMAX (skip quiet bases {0,1,4}):  p = first2(4^v), g = ground,
#   q  = first2(4^(3v+1))  (F1 machine: is 4*(4^v)^3 quiet?  -> death column)
#   q0 = first2(4^(3v))    (F0 machine: is (4^v)^3 quiet?    -> death column)
# Failure-mode bins vs the window [p+1, 3p]:
#   pre-seed (q <= p) | seed (q = p+1) | b-window [p+2, 2p] | c-entry (2p+1)
#   | c-zone [2p+2, 3p-1] | d-entry (3p) | post-window (q > 3p)
# LADDER: 4^e quiet <=> e in {0,1,4} for e <= EMAX (two methods; early-exit + full scan).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-10")
from kb10_lib import powdig, ground_g, first2, quietA, quietB

VMAX = 200000
EMAX = 1000000

def first2_e(e, cap):
    """first 2 of 4^e with early exit; full scan if quiet through cap (returns None only
    after checking ALL digits: span = floor(e*log_3(4))+1 <= 0.631*e+1... use exact loop)."""
    i = 0
    while i < cap:
        if powdig(4, e, i) == 2:
            return i
        i += 1
    # not dead within cap: verify FULLY (span of 4^e)
    X = 4 ** e
    return first2(X)          # full scan (slow path, only for true quiet / very deep)

def bin_of(q, p):
    if q is None:      return "QUIET"
    if q <= p:         return "pre<=p"
    if q == p + 1:     return "seed=p+1"
    if q <= 2 * p:     return "b-win[p+2,2p]"
    if q == 2 * p + 1: return "c-entry=2p+1"
    if q <= 3 * p - 1: return "c-zone"
    if q == 3 * p:     return "d-entry=3p"
    return "post>3p"

print("=== KB-10 T3: ATTRITION MAP, v = 2..%d (quiet bases {0,1,4} skipped) ===" % VMAX)
hist = {}          # (bin, p) -> count  for sigma=4
hist0 = {}         # for sigma=1
delay = {}         # q - p histogram (sigma=4)
delay0 = {}
pdist = {}         # distribution of p = first2(4^v)
maxq = []          # (q, v, p) top survivors
nquietcube = 0
checked = 0
seedlaw = 0
for v in range(2, VMAX + 1):
    if v == 4:
        continue
    p = first2_e(v, 60)
    assert p is not None, v        # ladder claim: no quiet 4^v beyond {0,1,4} (verified below too)
    pdist[p] = pdist.get(p, 0) + 1
    g = ground_g(v, p, 4)
    assert powdig(4, 3 * v + 1, p + 1) == (g + 2) % 3   # L3 seed law, every v
    seedlaw += 1
    q = first2_e(3 * v + 1, 400)
    q0 = first2_e(3 * v, 400)
    if q is None: nquietcube += 1
    b = bin_of(q, p); b0 = bin_of(q0, p)
    hist[(b, p)] = hist.get((b, p), 0) + 1
    hist0[(b0, p)] = hist0.get((b0, p), 0) + 1
    delay[q - p if q is not None else 999] = delay.get(q - p if q is not None else 999, 0) + 1
    delay0[q0 - p if q0 is not None else 999] = delay0.get(q0 - p if q0 is not None else 999, 0) + 1
    checked += 1
    if q is not None and q > 3 * p:
        maxq.append((q, v, p))
print("v checked: %d ; L3 seed-law checks: %d ; cubes fully quiet: %d" % (checked, seedlaw, nquietcube))
print("distribution of p = first2(4^v):", dict(sorted(pdist.items())))

print("--- failure-mode x p table (sigma=4: cube 4^(3v+1)) ---")
bins = ["pre<=p", "seed=p+1", "b-win[p+2,2p]", "c-entry=2p+1", "c-zone", "d-entry=3p", "post>3p", "QUIET"]
ps = sorted(pdist)
print("  p \\ bin " + "".join("%16s" % b for b in bins))
for p in ps:
    print("  %2d      " % p + "".join("%16d" % hist.get((b, p), 0) for b in bins))
print("--- totals per bin (sigma=4):", {b: sum(hist.get((b, p), 0) for p in ps) for b in bins})
print("--- totals per bin (sigma=1: cube 4^(3v)):", {b: sum(hist0.get((b, p), 0) for p in ps) for b in bins})

print("--- delay histogram q-p (sigma=4), key rows ---")
print("  ", dict(sorted((k, v) for k, v in delay.items() if abs(k) < 8 or k in (999,))))
print("  min delay: %d  max delay: %d ; delay=999 (quiet cube) count: %d" %
      (min(delay), max(k for k in delay if k != 999), delay.get(999, 0)))
print("  delay histogram (sigma=1) min/max: %d / %d" %
      (min(delay0), max(k for k in delay0 if k != 999)))

maxq.sort(reverse=True)
print("--- deepest post-window survivors (q > 3p), top 15 of %d:" % len(maxq), maxq[:15])

print("=== LADDER: 4^e quiet <=> e in {0,1,4}, e <= %d ===" % EMAX)
quiet_es = []
for e in range(0, EMAX + 1):
    q = first2_e(e, 100)          # early exit at 100 digits; full scan on the slow path
    if q is None:
        quiet_es.append(e)
print("quiet exponents found:", quiet_es)
assert quiet_es == [0, 1, 4], quiet_es
# second method for the quiet verdicts: full digit check, two extractors
for e in [0, 1, 4]:
    assert quietA(4 ** e) and quietB(4 ** e)
# cross-check with KB-08's census boundary (K<=3005 -> [0,1,4]) and KB-03 recon (m<=61)
print("second-method quiet receipts for e in {0,1,4}: OK (two extractors)")
print("covers r=1 chain e=3v+1 (v<=%d) and r=0 chain e=3v (v<=%d)" % ((EMAX - 1) // 3, EMAX // 3))
print("ALL CHECKS: PASS")
