"""KC-01 TASK 2c — depth-3 probes: interleaving at three shifts (extension beyond KA-06).

For 562 (M=18): the depth-2 interleaved band gives members like (39, 98) — clean 16-block
tilings that are NOT nested. Question: does the third shift admit sub-nested-clean members?
Search (39, 98, c) for c in [98, 429] (nested boundary is c >= 3*(39+98)+M+1 = 430).
Also verify the nested-on-interleaved chain (39, 98, 430) is a member.
Also: block-count identity at depth 3 for the interleaved pattern (39, 98, 430).
"""
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-01')
from kc01_lib import span, Xof, member, shift_factor, kfold_offsets, is_pow2

c0 = 562; mu = 0
M = span(Xof(c0, mu))
print(f"562: M = {M}")

hits = []
for x in range(98, 430):
    n = c0 * shift_factor(39) * shift_factor(98) * shift_factor(x)
    if member(n, mu):
        assert not is_pow2(n)
        hits.append(x)
print(f"(39,98,x) members for x in [98,429]: {hits}")
# CL64 check for those hits: 64 offsets distinct, gaps >= M?
def cl64(js, M):
    S = sorted(kfold_offsets(js))
    return len(set(S)) == len(S) and all(S[i+1]-S[i] >= M for i in range(len(S)-1))
for x in hits:
    print(f"  x={x}: CL64 = {cl64([39,98,x], M)}")
# nested-on-interleaved:
n = c0 * shift_factor(39) * shift_factor(98) * shift_factor(430)
print(f"(39,98,430) [nested-on-interleaved, span=3*(137)+18=429, T=430]: member = {member(n, mu)}")
assert member(n, mu)
# and the interleaved band formula applied to the PAIR structure at depth 2 (re-verify M=18 band edges):
# a=39: band = [2*39+20, 3*39-19] = [98, 98]; a=45: [110, 116]
for a in (39, 45, 60):
    lo, hi = 2*a+M+2, 3*a-M-1
    oks = [b for b in range(lo, hi+1) if member(c0*shift_factor(a)*shift_factor(b), mu)]
    print(f"a={a}: interleaved band [{lo},{hi}]: members {oks}")
print("TASK2c OK")
