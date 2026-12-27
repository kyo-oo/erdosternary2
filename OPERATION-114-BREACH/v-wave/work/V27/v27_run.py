import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from V6COMMON import d, digits_lsb, quiet, first2, span, face_decompose, ripple_digits

R = []
VMAX = 300
# ---------- Q1: ripple simulator vs direct 4^{3v+eps}, full digit streams ----------
n_faces = n_match = 0; kill_match = 0; adbc = 0
maxcarry = 0; carry_cols = 0; longest_carry_run = 0
kill_zone = {"<p+1":0, "=p+1":0, "(p+1,2p+1]":0, "(2p+1,3p+1]":0, ">3p+1":0}
max_k_minus_zone = -10**9; max_excess_v = None
sigma_ge4 = 0; annih_22 = 0
zone_records = []
for v in range(5, VMAX+1):
    for eps in (0, 1):
        p, n0, w, A, B, C, D = face_decompose(v, eps)
        X = 4**(3*v+eps)
        dX = digits_lsb(X)
        sim, final_carry = ripple_digits(A, B, C, D, p, len(dX)+3)
        # final carry chain must terminate: digits beyond span are 0
        assert all(dd == 0 for dd in sim[len(dX):]) and final_carry == 0
        n_faces += 1
        if sim[:len(dX)] == dX: n_match += 1
        else: print("MISMATCH", v, eps)
        # second method: reconstruct X from simulator digits
        rec = sum(dd*3**i for i, dd in enumerate(sim[:len(dX)]))
        assert rec == X
        k = first2(X); ks = first2(sum(dd*3**i for i, dd in enumerate(sim)))  # same by reconstruction
        if k == ks: kill_match += 1
        if A*D == B*C: adbc += 1
        # carry statistics inside collision zone [p+1, top of A]
        blocks = [(0, A), (p+1, B), (2*p+1, C), (3*p, D)]
        bd = [(off, digits_lsb(x)) for off, x in blocks]
        c = 0; run = 0; best = 0
        for kk in range(len(dX)+2):
            s = 0
            for off, dgs in bd:
                i = kk - off
                if 0 <= i < len(dgs): s += dgs[i]
            if s >= 4: sigma_ge4 += 1
            # 2+2 annihilation: exactly two blocks contribute 2 each, no third
            if sum(1 for off, dgs in bd if 0 <= kk-off < len(dgs) and dgs[kk-off] == 2) == 2 and s == 4:
                annih_22 += 1
            t = s + c; c = t // 3
            if c > maxcarry: maxcarry = c
            if c > 0: carry_cols += 1; run += 1; best = max(best, run)
            else: run = 0
        longest_carry_run = max(longest_carry_run, best)
        # kill-zone taxonomy
        if k < p+1: kill_zone["<p+1"] += 1
        elif k == p+1: kill_zone["=p+1"] += 1
        elif k <= 2*p+1: kill_zone["(p+1,2p+1]"] += 1
        elif k <= 3*p+1: kill_zone["(2p+1,3p+1]"] += 1
        else:
            kill_zone[">3p+1"] += 1
            if k - (3*p+1) > max_k_minus_zone:
                max_k_minus_zone = k - (3*p+1); max_excess_v = (v, eps, p, k)
        zone_records.append((v, eps, p, k))
R.append(f"Q1 simulator vs direct: {n_match}/{n_faces} faces (v in [5,{VMAX}], both eps) full digit-stream match; kill-column match {kill_match}/{n_faces}; reconstruction (2nd method) exact {n_faces}/{n_faces}.")
R.append(f"Q2 GP law AD=BC: {adbc}/{n_faces} exact.")
R.append(f"Q3 carry cascade: max carry value = {maxcarry}; carry-active columns total = {carry_cols}; longest consecutive carry run = {longest_carry_run}.")
R.append(f"Q4 kill-zone taxonomy: {kill_zone}")
R.append(f"Q5 deepest kill beyond 3p+1: excess k*-(3p+1) max = {max_k_minus_zone} at (v,eps,p,k*)={max_excess_v}")
R.append(f"Q6 collision events: columns with raw block-sum sigma_k >= 4: {sigma_ge4}; pure 2+2 pair annihilation columns: {annih_22}")

# ---------- Q7: pinning receipt: same v pins every partner column ----------
pin_ok = pin_tot = 0
for t in range(1, 9):
    step = 3**(t-1)
    for v in range(5, 5 + 60):
        for eps in (0, 1):
            X1 = 4**(3*v+eps); X2 = 4**(3*(v+step)+eps)
            pin_tot += 1
            if d(t, X1) == d(t, X2): pin_ok += 1
            else: print("PIN FAIL", t, v, eps)
R.append(f"Q7 pinning (d_t(4^K) depends only on K mod 3^t => faces of v, v+3^(t-1) agree at column t): {pin_ok}/{pin_tot} checks (t=1..8, v=5..64, both eps).")

# ---------- Q8: cores as quiet witnesses: collision-zone resolution ----------
def zone_anatomy(c, eps):
    p = first2(c); n0 = c % 3**p; w = (c-n0)//3**p
    q4 = 4**eps
    A = q4*n0**3; B = q4*n0**2*w; Cc = q4*n0*w**2; D = q4*w**3
    q = A + B*3**(p+1) + Cc*3**(2*p+1) + D*3**(3*p)
    assert quiet(q)
    blocks = [(0, A), (p+1, B), (2*p+1, Cc), (3*p, D)]
    bd = [(off, digits_lsb(x)) for off, x in blocks]
    events = []
    cc = 0
    for kk in range(len(digits_lsb(q))+1):
        s = 0; who = []
        for off, dgs in bd:
            i = kk - off
            if 0 <= i < len(dgs): s += dgs[i]
        t = s + cc
        if s >= 2 or cc > 0:
            events.append((kk, s, cc, t % 3, t // 3))
        cc = t // 3
    return p, events
R.append("Q8 core collision-zone anatomy (column, raw sigma, carry-in, resolved digit, carry-out) for columns with sigma>=2 or carry:")
for c, eps in [(562,0),(7489,0),(61933,0),(871070230939,1)]:
    p, ev = zone_anatomy(c, eps)
    R.append(f"   core {c} (eps={eps}, p={p}): {ev}")

print("\n".join(R))
