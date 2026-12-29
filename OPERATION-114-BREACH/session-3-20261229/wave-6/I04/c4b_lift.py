# I04: what happens to the p=12 certificate class beyond its window (lift v0 mod 3^37 upward, counts to level 56).
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *
v0 = 207638350589370262; p = 12
def face_kill(v, maxcol):
    M = 3 ** (maxcol + 1); F = pow(4, 3 * v, M)
    for c in range(0, maxcol + 1):
        if (F // 3 ** c) % 3 == 2:
            return c
    return None
print("v0 itself: first 2 of 4^(3v0) at column", face_kill(v0, 200), "(window = columns 0..38)")
cur = [v0]; t = 37
while t <= 56:
    Mf = 3 ** (t + 3); M3 = 3 ** (t + 1)
    nxt = []
    for v in cur:
        for j in range(3):
            vv = v + j * 3 ** t
            if quiet(pow(4, 3 * vv, Mf)):
                nxt.append(vv)
    cur = nxt; t += 1
    if t in (38, 39, 40, 45, 50, 56):
        print(f"level {t} (face quiet through column {t+1}): {len(cur)} lifts of v0 mod 3^{t}; expected 2^{t-37} = {2**(t-37)}")
v = cur[-1]
print("a deepest lift (level 56) has the first 2 of its face at column", face_kill(v, 300))
