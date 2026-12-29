# KA-06 third independent method: base-9 digit reading (2 trits per digit).
# quiet(X) <=> every base-9 digit of X lies in {0,1,3,4} (pairs 00,01,10,11 of trits).
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-06')

def quiet_base9(X):
    if X == 0:
        return True
    while X:
        X, d = divmod(X, 9)
        if d in (2, 5, 6, 7, 8):
            return False
    return True

R = json.load(open('/home/z/breach-reports/K-work/KA-06/ka06_results.json'))
def span_from(c, eps):
    return R[f"{c}|{eps}"]['M']

CORES = {
    562: (0,), 7489: (0,), 61933: (0,), 1959572833924: (0,), 653190945016: (0,),
    871070230939: (1,),
    1: (0, 1), 4: (1,), 13: (0, 1), 28: (0, 1), 40: (1,), 82: (0, 1),
    121: (0, 1), 244: (0, 1),
}
# add families
for t in range(2, 25):
    r = (3**t - 1) // 2
    CORES[r] = tuple(sorted(set(CORES.get(r, ()) ) | {0, 1}))
    p = 3**t + 1
    CORES[p] = tuple(sorted(set(CORES.get(p, ())) | {0, 1}))

bad = 0; checked = 0; members3 = 0
for c, epss in CORES.items():
    for eps in epss:
        key = f"{c}|{eps}"
        if key not in R:
            continue
        M = R[key]['M']
        col = set(R[key]['col'])
        for j in range(1, M + 4):
            n = c * (3**j + 1)
            Q = n**3 if eps == 0 else 4 * n**3
            q3 = quiet_base9(Q)
            expect = (j >= M + 1) or (j in col)   # membership per the recorded table
            checked += 1
            if q3 != expect:
                bad += 1
                print("MISMATCH", c, eps, j, q3, expect)
            if q3:
                members3 += 1
print(f"third-method (base-9) checks: {checked}, mismatches: {bad}, members: {members3}")
print("(first/third method agreement on every (core,class,j) triple:",
      bad == 0, ")")
