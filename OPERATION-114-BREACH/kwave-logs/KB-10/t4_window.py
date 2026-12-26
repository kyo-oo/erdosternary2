# KB-10 T4: THE WINDOW CENSUS at class level (corridor walk) + mechanism receipts.
# Corridor: S_t = { v mod 3^t : first2(4^v) = p  AND  d_i(4^(3v+1)) <= 1 for all i <= t+1 }.
# Verified laws:
#  (i)  |S_t| = K_p * 2^(t-p)  (each class has exactly 3 children, exactly 1 dies at column t+2)
#  (ii) deaths at column c (c>=p+2) = |S_{c-2}| = K_p*2^(c-p-2)   -- geometric, NEVER zero
#       => no finite-depth class kill for p >= 3 (the SOCKET; KB-03's extinct_at=None re-derived)
#  (iii) window mechanism receipts: corrected ripple tables (b-digits enter!) for flagship v.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-10")
from kb10_lib import powdig, ripple, first2

def E_alive(v, t):
    """cube digits 0..t all <= 1 (t+1 digit checks; E_i determined by v mod 3^i)."""
    for i in range(t + 1):
        if powdig(4, 3 * v + 1, i) == 2:
            return False
    return True

print("=== KB-10 T4: CORRIDOR WALK (class level, sigma=4) ===")
Kp = {1: 0, 2: 0, 3: 1, 4: 4, 5: 3, 6: 7, 7: 10, 8: 26}   # from t2 (== KB-08 K_p)
for p in range(3, 8):
    # roots: classes mod 3^p with first2 = p and cube quiet through column p+1
    roots = [v for v in range(3 ** p)
             if first2(pow(4, v, 3 ** (p + 1))) == p and E_alive(v, p + 1)]
    assert len(roots) == Kp[p], (p, len(roots))
    S = set(roots)
    print("p=%d: roots=%d %s" % (p, len(roots), roots if len(roots) <= 12 else "..."))
    law_ok = True
    for t in range(p, p + 13):
        # children: exactly one of 3 dies at column t+2
        nxt = []
        deaths = 0
        for v in S:
            died = 0
            for j in range(3):
                vc = v + j * 3 ** t
                if E_alive(vc, t + 2):
                    nxt.append(vc)
                else:
                    died += 1
                    assert powdig(4, 3 * vc + 1, t + 2) == 2   # death exactly at column t+2
            if died != 1:
                law_ok = False
        assert len(nxt) == 2 * len(S)
        deaths = len(S)
        expect = Kp[p] * 2 ** (t - p)
        assert len(S) == expect, (p, t, len(S), expect)
        assert law_ok
        if t == p + 12:
            print("   level t=%d: |S|=%d (law K_p*2^(t-p)=%d); deaths at column %d = %d ; one-dies-per-node: %s"
                  % (t, len(S), expect, t + 2, deaths, law_ok))
        S = set(nxt)
    # window death histogram (analytic law): deaths(c) = K_p*2^(c-p-2), c in [p+2, 3p+3]
    print("   window deaths: col p+2: %d  col 2p+1: %d  col 3p: %d  col 3p+3: %d (law x2 per column)"
          % (Kp[p], Kp[p] * 2 ** (2 * p - p - 1), Kp[p] * 2 ** (3 * p - p - 2), Kp[p] * 2 ** (2 * p + 1)))

print()
print("=== MECHANISM RECEIPTS: corrected window machine (sigma=4) ===")
def show(v, note, colrange, colrange2=None):
    p = first2(pow(4, v, 3 ** 62))
    n = 4 ** v
    rows = ripple(n, p, 4, col_hi=(colrange2[1] if colrange2 else colrange[1]))
    print("--- v=%d  p=%d  (%s) ---" % (v, p, note))
    print("   col |  a  b  c  d | cin sum dig | event")
    ranges = [colrange] + ([colrange2] if colrange2 else [])
    for (col, a, b, c, d, cin, s, dig, cout) in rows:
        if not any(lo <= col <= hi for lo, hi in ranges):
            continue
        ev = []
        if col == p + 1: ev.append("SEED col: b0=2 on ground a=%d" % a)
        if col == 2 * p + 1: ev.append("c-term entry (c0=1)")
        if col == 3 * p: ev.append("d-term entry (d0=2)")
        if dig == 2: ev.append("*** DEATH (sum=2 mod 3) ***")
        if a == 2 and dig != 2: ev.append("A-2 absorbed")
        if b == 2 and dig != 2: ev.append("b-2 absorbed")
        print("   %4d | %2d %2d %2d %2d | %3d %3d %3d | %s" % (col, a, b, c, d, cin, s, dig, "; ".join(ev)))

show(3, "the p=3 corridor root; death at 2p+1=7 (c-entry collision)", (2, 9))
show(41661, "deepest post-window survivor: p=7, q=36", (7, 12), (33, 38))
show(164919, "deepest p=3 survivor: q=28 (post-window)", (3, 10), (25, 30))

# death-column pattern census: what the sum looked like at the fatal column
print("=== FATAL-COLUMN PATTERN TALLY (v <= 30000, q in [p+2, 3p+3]) ===")
import collections
pat = collections.Counter()
for v in range(2, 30001):
    if v == 4: continue
    n = 4 ** v if v <= 30 else None
    p = first2(pow(4, v, 3 ** 62))
    # death column via early scan
    q = None
    for i in range(3 * p + 4):
        if powdig(4, 3 * v + 1, i) == 2:
            q = i; break
    if q is None or q <= p + 1:
        continue
    # ripple at the fatal column using modular arithmetic on the terms
    m = 3 ** (q + 2)
    n0 = pow(4, v, 3 ** p)
    w = (pow(4, v, m) - n0) // (3 ** p)      # w mod 3^(q+2-p), enough for digit q
    A = 4 * n0 ** 3
    B = 4 * n0 * n0 * w
    C = 4 * n0 * w * w
    D = 4 * w ** 3
    def dg(X, i): return (X // 3 ** i) % 3 if i >= 0 else 0
    a = dg(A, q); b = dg(B, q - p - 1); c = dg(C, q - 2 * p - 1); d = dg(D, q - 3 * p)
    cin = 0
    for col in range(q):     # full running carry to column q
        s = dg(A, col) + (dg(B, col - p - 1) if col >= p + 1 else 0) \
            + (dg(C, col - 2 * p - 1) if col >= 2 * p + 1 else 0) \
            + (dg(D, col - 3 * p) if col >= 3 * p else 0) + cin
        cin = s // 3
    tot = a + b + c + d + cin
    assert tot % 3 == 2, (v, q, a, b, c, d, cin)
    zone = ("b-win" if q <= 2 * p else "c-entry" if q == 2 * p + 1 else
            "c-zone" if q <= 3 * p - 1 else "d-entry" if q == 3 * p else "post")
    pat[(zone, tuple(x > 0 for x in (a, b, c, d, cin)))] += 1
for (zone, active), cnt in sorted(pat.items()):
    print("   %-8s a,b,c,d,carry active=%s : %d" % (zone, active, cnt))
print("ALL CHECKS: PASS")
