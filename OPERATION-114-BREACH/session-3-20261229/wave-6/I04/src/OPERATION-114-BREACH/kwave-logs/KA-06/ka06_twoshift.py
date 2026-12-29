# KA-06 two-shift collision boxes + iterated-clean receipts.
# Col^2_eps(c) := {(j1,j2): 1<=j1<=j2<=M+2, c*(3^j1+1)(3^j2+1) in F_eps}
# (box = "both shifts small"; candidates <= (M+2)(M+3)/2 < (M+2)^2)
import sys, time
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-06')
import ka06_lib as L
from ka06_lib import quiet, span, feps, is_pow2

LOG = open('/home/z/breach-reports/K-work/KA-06/ka06_twoshift.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

NONQUIET = [562, 7489, 61933, 1959572833924, 653190945016, 871070230939]

def core_list():
    seen = {}
    items = [(1, '1')] + [(c, str(c)) for c in NONQUIET] + \
            [(4, '4'), (13, '13'), (28, '28'), (40, '40'), (82, '82'), (121, '121'), (244, '244')] + \
            [((3**t - 1) // 2, f'r{t}') for t in range(2, 25)] + \
            [(3**t + 1, f'p{t}') for t in range(1, 25)]
    for c, lbl in items:
        seen.setdefault(c, []).append(lbl)
    return [(c, '+'.join(v)) for c, v in seen.items()]

P("# KA-06 TWO-SHIFT COLLISION BOXES [1, M+2]^2 (j1<=j2), both classes per core")
t0 = time.time()
tot_pairs = 0; tot_members = 0; tot_pow2 = 0
iterclean_ok = 0; iterdead_ok = 0
grand_pow2_hits = []
for c, lbl in core_list():
    for eps in (0, 1):
        q = feps(c, eps)
        if not quiet(q):
            continue
        M = span(q)
        members = []
        for j1 in range(1, M + 3):
            f1 = 3**j1 + 1
            for j2 in range(j1, M + 3):
                n = c * f1 * (3**j2 + 1)
                tot_pairs += 1
                if quiet(feps(n, eps)):
                    members.append((j1, j2, is_pow2(n)))
        tot_members += len(members)
        hits = [m for m in members if m[2]]
        tot_pow2 += len(hits)
        grand_pow2_hits += [(c, eps, h) for h in hits]
        mlist = [ (a,b) for a,b,_ in members ]
        show = mlist if len(mlist) <= 40 else (mlist[:20] + ['...'] + mlist[-10:])
        P(f"c={c} [{lbl}] F{eps}: M={M} box=[1,{M+2}]^2 pairs={(M+2)*(M+3)//2} "
          f"members={len(members)} pow2hits={len(hits)}")
        P(f"   member pairs (j1,j2): {show}")
        # iterated-clean receipts: first shift clean (j1=M+1), second at/after intermediate T
        n1 = c * (3**(M+1) + 1)                 # clean member (Theorem C3a)
        assert quiet(feps(n1, eps))
        T2 = 3*(M+1) + M + 1                    # span(4^eps * n1^3) = 3(M+1)+M, T = span+1
        n2c = n1 * (3**T2 + 1)                  # clean second shift -> member
        n2d = n1 * (3**(T2 - 1) + 1)            # intermediate dead boundary -> NOT member
        assert quiet(feps(n2c, eps)), (c, eps, "iterclean")
        assert not quiet(feps(n2d, eps)), (c, eps, "iterdead")
        iterclean_ok += 1; iterdead_ok += 1
P(f"\ntotal two-shift pairs computed: {tot_pairs}")
P(f"total two-shift box members: {tot_members}")
P(f"total two-shift members that are powers of 2: {tot_pow2}  {grand_pow2_hits}")
P(f"iterated-clean receipts (clean->clean member): {iterclean_ok}; "
  f"iterated dead-boundary receipts (j2 = T_int - 1 not member): {iterdead_ok}")
P(f"elapsed {time.time()-t0:.1f}s")
LOG.close()
