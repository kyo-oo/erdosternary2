"""SQUAD V4 shared engine (seats V16-V20). Owner of this copy: V16 (canonical ENGINES owner is V72).
Conventions (PINNED-CONVENTIONS.md + K-WAVE-FINAL-STATE §1/§4):
  d_p(x) = (x // 3^p) % 3   (ternary digit, LSB 0-indexed).
  Spine quiet class tree:   Q_M   = {K mod 3^M : d_q(4^K) in {0,1}, 1<=q<=M};  |Q_M| = 2^M.
     (banked R_P = Q_{P-1}: |R_P| = 2^(P-1), split (2^(P-2),2^(P-2),0) over K mod 3.)
  Face trees: F^eps_M = {v mod 3^M : d_q(4^(3v+eps)) in {0,1}, 2<=q<=M+1};  |F^eps_M| = 2^M.
     (banked R^(eps)_P = {v mod 3^(P-1): cols 2..P-1 quiet} = 3x lift of F^eps_{P-2}:
      |R^(eps)_P| = 3*2^(P-2).)
  Joint tree: J^eps_M = Q_M  cap  F^eps_M  (spine cols 1..M of 4^v AND face cols 2..M+1).
  Odometer (banked KE-04 T2, re-verified here): d_P(4^(w + r*3^(P-1))) = d_P(4^w) + r (mod 3).
"""
import sys

def v3(n):
    v = 0
    while n % 3 == 0:
        v += 1
        n //= 3
    return v

def d(p, K):
    """d_p(4^K), exact."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3

def face_col(q, v, eps):
    """d_q(4^(3v+eps)), exact."""
    return pow(4, 3 * v + eps, 3 ** (q + 1)) // 3 ** q % 3

def digits_of_power(K, maxq):
    """[d_0,...,d_maxq] of 4^K."""
    X = pow(4, K, 3 ** (maxq + 1))
    out = []
    for _ in range(maxq + 1):
        out.append(X % 3)
        X //= 3
    return out

def first2(K, maxq=300):
    """least q>=1 with d_q(4^K)=2 within cols 1..maxq; None if none (fully quiet in range)."""
    ds = digits_of_power(K, maxq)
    for q in range(1, maxq + 1):
        if ds[q] == 2:
            return q
    return None

def spine_levels(Mmax, verify=True):
    """levels[M] = sorted list of classes K mod 3^M with cols 1..M of 4^K quiet.
    Lift: children r + j*3^M; col-(M+1) digit = D+j (odometer), D = d(M+1, r); killed j*=(2-D)%3."""
    lev = [[0]]
    for M in range(Mmax):
        P3 = 3 ** M
        nxt = []
        for r in lev[-1]:
            D = d(M + 1, r)
            if verify:
                assert d(M + 1, r + P3) == (D + 1) % 3
                assert d(M + 1, r + 2 * P3) == (D + 2) % 3
            jstar = (2 - D) % 3
            for j in range(3):
                if j != jstar:
                    nxt.append(r + j * P3)
        nxt.sort()
        lev.append(nxt)
    return lev

def face_levels(eps, Mmax, verify=True):
    """levels[M] = classes v mod 3^M with face cols 2..M+1 quiet.
    Lift: children u + j*3^M; col-(M+2) digit = D+j, D = face_col(M+2,u,eps); killed j*=(2-D)%3."""
    lev = [[0]]
    for M in range(Mmax):
        P3 = 3 ** M
        nxt = []
        for u in lev[-1]:
            D = face_col(M + 2, u, eps)
            if verify:
                assert face_col(M + 2, u + P3, eps) == (D + 1) % 3
                assert face_col(M + 2, u + 2 * P3, eps) == (D + 2) % 3
            jstar = (2 - D) % 3
            for j in range(3):
                if j != jstar:
                    nxt.append(u + j * P3)
        nxt.sort()
        lev.append(nxt)
    return lev

def joint_levels(eps, Mmax, verify=True, cap=400000):
    """J^eps_M = Q_M cap F^eps_M.  Children of joint node u (class mod 3^M):
       spine kill j1 = (2 - d_{M+1}(4^u)) % 3 ;  face kill j2 = (2 - d_{M+2}(4^(3u+eps))) % 3.
       Two single kills => >= 1 child ALWAYS survives (THEOREM). Branching 1 or 2."""
    lev = [[0]]
    stats = []
    for M in range(Mmax):
        P3 = 3 ** M
        nxt = []
        n1 = n2 = 0
        for u in lev[-1]:
            Ds = d(M + 1, u)
            Df = face_col(M + 2, u, eps)
            j1 = (2 - Ds) % 3
            j2 = (2 - Df) % 3
            if verify:
                assert d(M + 1, u + P3) == (Ds + 1) % 3
                assert face_col(M + 2, u + P3, eps) == (Df + 1) % 3
            kids = [j for j in range(3) if j != j1 and j != j2]
            if len(kids) == 2:
                n2 += 1
            else:
                n1 += 1
            for j in kids:
                nxt.append(u + j * P3)
        nxt.sort()
        lev.append(nxt)
        stats.append((M + 1, len(nxt), n2, n1))
        if len(nxt) > cap:
            print(f"    [joint_levels] cap hit at M={M+1} ({len(nxt)} nodes); stopping build")
            break
    return lev, stats

def ustar_mod(D):
    """u* mod 3^D (PINNED-CONVENTIONS §2, FIXED v2)."""
    total = 0
    for k in range(1, 2 * D + 6):
        val = k - 1 - v3(k)
        if val >= D:
            continue
        kp = k // 3 ** v3(k)
        term = pow(3, val, 3 ** D) * pow(kp, -1, 3 ** D) % 3 ** D
        total = (total + (-term if k % 2 == 0 else term)) % 3 ** D
    return total

def face_death_sweep(Vmax, eps, maxq):
    """for v in [0,Vmax): level = least q>=1 with d_q(4^(3v+eps))=2 (q<=maxq); absent => survivor."""
    res = {}
    alive = list(range(Vmax))
    for q in range(1, maxq + 1):
        P3 = 3 ** q
        nxt = []
        for v in alive:
            if pow(4, 3 * v + eps, 3 * P3) // P3 % 3 != 2:
                nxt.append(v)
            else:
                res[v] = q
        alive = nxt
    return res, alive

def spine_death_sweep(Vmax, maxq):
    """for v in [0,Vmax): p(v) = least q>=1 with d_q(4^v)=2 (q<=maxq); absent => 4^v quiet in range."""
    res = {}
    alive = list(range(Vmax))
    for q in range(1, maxq + 1):
        P3 = 3 ** q
        nxt = []
        for v in alive:
            if pow(4, v, 3 * P3) // P3 % 3 != 2:
                nxt.append(v)
            else:
                res[v] = q
        alive = nxt
    return res, alive

def face_path(eps, Mt, prefer=0):
    """greedy face-sponge walk from class 0 at M=0 to M=Mt (prefer child 'prefer')."""
    u = 0
    stream = []
    for M in range(Mt):
        jstar = (2 - face_col(M + 2, u, eps)) % 3
        j = prefer if prefer != jstar else (prefer + 1) % 3
        u += j * 3 ** M
        stream.append(j)
    return u, stream

def joint_path(eps, Mt, prefer=0):
    """greedy joint-sponge walk (both powers quiet) from class 0 at M=0 to M=Mt."""
    u = 0
    stream = []
    branch2 = []
    for M in range(Mt):
        j1 = (2 - d(M + 1, u)) % 3
        j2 = (2 - face_col(M + 2, u, eps)) % 3
        kids = [j for j in range(3) if j != j1 and j != j2]
        branch2.append(len(kids) == 2)
        j = prefer if prefer in kids else kids[0]
        u += j * 3 ** M
        stream.append(j)
    return u, stream, branch2
