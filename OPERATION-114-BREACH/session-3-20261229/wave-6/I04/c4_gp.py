# I04 claim (4): KB-06 G(p) census (two methods), certificates p=9,12, doubling law, and what the certificate shows.
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *

def G_members(p):
    """M3 direct a-census: a mod 3^(p+1), a=1 mod 3, digits 1..p-1 in {0,1}, d_p(a)=2, a^3 quiet mod 3^(p+2)."""
    out = []
    for mask in range(2 ** (p - 1)):
        a = 1 + 2 * 3 ** p
        for i in range(p - 1):
            if (mask >> i) & 1:
                a += 3 ** (i + 1)
        if quiet(pow(a, 3, 3 ** (p + 2))):
            out.append(a)
    return sorted(out)

def G_via_v(p):
    """M2: v mod 3^p such that a=4^v mod 3^(p+1) has AP(p) pattern and (4^v)^3 quiet mod 3^(p+2)."""
    out = []
    for v in range(3 ** p):
        a = pow(4, v, 3 ** (p + 1))
        da = digits(a)
        if len(da) == p + 1 and da[p] == 2 and all(d <= 1 for d in da[1:p]) and quiet(pow(a, 3, 3 ** (p + 2))):
            out.append(v)
    return out

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
print("== |G(p)|, p=1..%d (M3 direct a-census; M2 v-census for p<=8) ==" % PMAX)
sizes = []
for p in range(1, PMAX + 1):
    g = G_members(p)
    sizes.append(len(g))
    if p <= 8:
        gv = G_via_v(p)
        assert len(gv) == len(g), (p, len(gv), len(g))
print("|G(1..%d)| = %s" % (PMAX, sizes))
print("corpus KB-06: 0, 1, 0, 3, 2, 9, 7, 19, 24, 50, 61, 128, 133, 281")

print("== certificates ==")
for p, a_claim, v_claim, mod_exp in [(9, 39622, 314203344115, 28), (12, 1063003, 207638350589370262, 37)]:
    g = G_members(p)
    a = pow(4, v_claim, 3 ** (p + 1))
    ok = (a_claim in g) and (a == a_claim) and (v_claim < 3 ** mod_exp)
    face39 = quiet(pow(4, 3 * v_claim, 3 ** (3 * p + 3)))
    face30 = quiet(pow(4, 3 * v_claim, 3 ** 30))
    # first 2 in the face 4^(3v0) of the integer v0 (modular oracle, up to column 3000)
    kill = None
    M = 3 ** 3001
    F = pow(4, 3 * v_claim, M)
    for pp in range(3 * p + 3, 3001):
        if (F // 3 ** pp) % 3 == 2:
            kill = pp; break
    first2v = first2(pow(4, v_claim, 3 ** (p + 2)))
    print(f"p={p}: a={a_claim} in G(p): {a_claim in g}; 4^v0 mod 3^(p+1) == a: {a == a_claim}; v0 < 3^{mod_exp}: {v_claim < 3**mod_exp}; "
          f"first2(4^v0)={first2v}; 4^(3v0) quiet mod 3^{3*p+3}: {face39}; quiet mod 3^30: {face30}; a = {s3(a_claim)}_3")
    print(f"   the INTEGER v0={v_claim}: face 4^(3v0) has {first2(0) if False else ''}span ~ {int(3*v_claim*1.261859507430113)+1} digits; "
          f"its first ternary 2 is at column {kill} (window covers columns 0..{3*p+2})")

print("== doubling law: N(3p+1) = |G(p)|*2^(2p+1), full tree lift from level p to 3p+1 (both faces for p<=6) ==")
def lift_count(p, eps):
    # start: v mod 3^p with AP(p) pattern on 4^v and face 4^(eps*? ) ... here face = 4^(3v+eps) is quiet mod 3^(3p+3) is the
    # KB-05 condition; G(p) is the eps=0 coupled window.  We lift v mod 3^p -> 3^(3p+1) keeping face digits quiet.
    start = G_via_v(p) if p <= 8 else None
    cur = start
    t = p
    while t < 3 * p + 1:
        nxt = []
        Mf = 3 ** (t + 3)   # face digits 0..t+2 determined by v mod 3^(t+1)
        for v in cur:
            for j in range(3):
                vv = v + j * 3 ** t
                if quiet(pow(4, 3 * vv + eps, Mf)):
                    nxt.append(vv)
        cur = nxt
        t += 1
    return len(cur), len(start)
for p in range(2, 7):
    n0, g = lift_count(p, 0)
    print(f"p={p} eps=0: start |G|={g}, lifted count at level 3p+1: {n0}, predicted |G|*2^(2p+1) = {g * 2 ** (2 * p + 1)}, match {n0 == g * 2 ** (2 * p + 1)}")
