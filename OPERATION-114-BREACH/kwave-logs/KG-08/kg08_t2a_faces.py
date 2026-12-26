# KG-08 TASK 2a': FACE CENSUS D_sigma(m) = first2(4^(3m+sigma)) for m < 10^6, both faces.
# Extends KE-03/KE-07 (m <= 10^5) by 10x. Method 1: incremental mulmod sweep (x <- 64x).
# Method 2: face class tree S^sigma_t (|S^sigma_t| = 2^t, KD-01 banked) DFS with natural cap.
# Cross: engine A pow + bigint exact m <= 500.
import sys, time, json, pickle
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-08")
from kg08_lib import *

HI = 10 ** 6
CAP = 46
M = 3 ** CAP
t0 = time.time()

def face_digit_class(m, sigma, t):
    """d_{t+2}(4^(3m+sigma)) — the face tree level-t child digit."""
    return pow(4, 3 * m + sigma, 3 ** (t + 3)) // (3 ** (t + 2)) % 3

results = {}
for sigma in (0, 1):
    # ---------- Method 1: sweep ----------
    D = [0] * HI
    x = pow(4, sigma, M)  # 4^sigma mod 3^CAP
    for m in range(HI):
        y = x
        p = 0
        f2 = CAP + 1
        while y:
            y, r = divmod(y, 3)
            if r == 2:
                f2 = p
                break
            p += 1
        D[m] = f2
        x = 64 * x % M
    sent = [m for m in range(HI) if D[m] == CAP + 1]
    quiet_faces = []
    for m in sent:
        f = first2_pow(3 * m + sigma, cap=300)
        if f == 301:
            quiet_faces.append(m)
            D[m] = 10 ** 9
        else:
            print(f"[M1] ESCALATION sigma={sigma} m={m} D={f}")
            D[m] = f
    exp_quiet = [0] if sigma == 0 else [0, 1]
    assert quiet_faces == exp_quiet, ("QUIET FACE BEYOND LADDER", sigma, quiet_faces)
    mx = max(d for d in D if d < 10 ** 9)
    arg = [m for m in range(HI) if D[m] == mx]
    print(f"[M1] sigma={sigma}: sweep done {time.time()-t0:.1f}s; quiet faces {quiet_faces} (expect {exp_quiet}); max D = {mx} at {arg[:6]}")
    results[sigma] = (D, mx, arg, quiet_faces)

    # ---------- Method 2: class tree DFS with natural cap ----------
    # S^sigma_t = classes c mod 3^t with 4^(3c+sigma) quiet mod 3^(t+2); |S| = 2^t.
    # children c -> c + r*3^t; digit_{t+2} of child = (digit_{t+2}(parent) + r) mod 3 (KD-01 banked).
    cls = [0]  # S^sigma_0 = {0} (class mod 1)
    checks = 0
    for t in range(0, 13):  # build to S^sigma_13 (classes mod 3^13)
        step = 3 ** t
        newc = []
        for c in cls:
            dpar = face_digit_class(c, sigma, t)
            for r in range(3):
                ch = c + r * step
                checks += 1
                dch = face_digit_class(ch, sigma, t)
                assert dch == (dpar + r) % 3, ("children-linear fail", sigma, t, c, r)
                if dch != 2:
                    newc.append(ch)
        cls = newc
        assert len(cls) == 2 ** (t + 1), ("face tree count fail", sigma, t, len(cls))
    print(f"[M2] sigma={sigma}: |S_13| = {len(cls)} = 2^13, {checks} child checks (children-linear verified)")
    # naturals: m < 10^6 with m mod 3^13 in S (m < 3^13 so class = m), then per-m filter from t=13
    S = sorted(c for c in cls if c < HI)
    print(f"[M2] sigma={sigma}: naturals quiet to face depth 15 (D>=15): {len(S)} (model {HI*(2/3)**13:.0f})")
    first = {}
    cur = list(S)
    t = 13
    while cur and t <= 300:
        nxt = []
        for m in cur:
            if face_digit_class(m, sigma, t) != 2:
                nxt.append(m)
            else:
                first[m] = t + 2
        cur = nxt
        t += 1
    for m in exp_quiet:
        first[m] = 10 ** 9
    # cross M1 vs M2
    bad = 0
    for m in S:
        if D[m] != first[m]:
            bad += 1
            print("M1/M2 FACE MISMATCH", sigma, m, D[m], first[m])
    assert bad == 0
    assert sum(1 for m in range(HI) if D[m] >= 15 or D[m] == 10 ** 9) == len(S)

    # engine A cross: all m <= 2000 + 3000 random + all D >= 25
    bad = 0
    checked = 0
    for m in range(0, 2001):
        if m in exp_quiet:
            continue
        checked += 1
        if first2_pow(3 * m + sigma, cap=120) != D[m]:
            bad += 1; print("A-MISMATCH", sigma, m)
    rng = random.Random(114 + sigma)
    for _ in range(3000):
        m = rng.randrange(0, HI)
        if m in exp_quiet:
            continue
        checked += 1
        if first2_pow(3 * m + sigma, cap=120) != D[m]:
            bad += 1; print("A-MISMATCH", sigma, m)
    deep = [m for m in range(HI) if 25 <= D[m] < 10 ** 9]
    for m in deep:
        checked += 1
        if first2_pow(3 * m + sigma, cap=120) != D[m]:
            bad += 1; print("A-MISMATCH deep", sigma, m)
    assert bad == 0
    print(f"[X ] sigma={sigma}: engine A cross {checked} checked 0 mismatch; deep(D>=25) count {len(deep)}")

# bigint exact m <= 500 both faces
for sigma in (0, 1):
    for m in range(0, 501):
        K = 3 * m + sigma
        fb = first2_bigint(4 ** K)
        if m in ([0] if sigma == 0 else [0, 1]):
            assert fb == -1
        else:
            assert fb == results[sigma][0][m], ("BIGINT FACE MISMATCH", sigma, m)
print("[X ] bigint exact face cross m<=500: 0 mismatches")

out = {}
for sigma in (0, 1):
    D, mx, arg, qf = results[sigma]
    Ad = {str(d): sum(1 for m in range(HI) if D[m] >= d or D[m] == 10 ** 9) for d in range(2, 50)}
    recs = sorted(((D[m], m) for m in range(HI) if D[m] < 10 ** 9), reverse=True)[:20]
    threats27 = sorted(m for m in range(HI) if D[m] >= 27 and D[m] < 10 ** 9)
    threats25 = sorted(m for m in range(HI) if D[m] >= 25 and D[m] < 10 ** 9)
    out[str(sigma)] = {"max_D": mx, "argmax": arg[:8], "top20": recs,
                       "A_profile": Ad, "n_D_ge27": len(threats27), "list_D_ge27": {str(m): D[m] for m in threats27},
                       "n_D_ge25": len(threats25), "quiet_faces": qf}
    print(f"== sigma={sigma}: max D = {mx} at {arg[:6]}; #D>=27: {len(threats27)} (model {HI*(2/3)**25:.1f}); #D>=25: {len(threats25)} (model {HI*(2/3)**23:.1f})")
    print(f"   top-10: {recs[:10]}")
    print(f"   A(d) d=15..35: " + str({d: Ad[str(d)] for d in range(15, 36)}))
with open("kg08_face_census.json", "w") as fh:
    json.dump(out, fh, indent=1)
with open("kg08_face_D.pkl", "wb") as fh:
    pickle.dump({0: results[0][0], 1: results[1][0]}, fh)
print("TOTAL TIME", time.time() - t0)
print("ALL FACE CHECKS PASS")
