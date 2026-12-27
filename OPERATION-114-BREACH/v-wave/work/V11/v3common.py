# v3common.py — SQUAD V3 shared engine (V11..V15), Operation 114.
# Built on the banked V2 descent engine:
#   v-wave/work/V06/ladder_engine.py (ustar_mod v2, PINNED-CONVENTIONS §2),
#   V06 valuation ladder + V07 isometry / descent-step / cube-lift (reports V06.md, V07.md).
#
# Objects (PINNED §3 master decomposition, anchor a, chart (a,s,j), K = a + 3^s j):
#   4^K = 4^a + 3^{s+1} T,  T = 4^a·j·u*·E_s(j),  E_s(j) = (exp3(W)-1)/W, W = 3^{s+1} j u*.
#   X-rows 0..s = rows of 4^a; X-row s+1+i = T-row i (exact disjoint blocks).
#
# F0 face of an integer v>=1: exponent E = 3v; a = v3(v); w = v/3^a (3-free); s = a+1;
#   chart (0, s, w): X = 1 + 3^{s+1} T, T = w·u*·E_s(w); X-rows 0..s = [1, 0^s];
#   T-rows 0..s = rows 0..s of L := w·u*            (Theorem I, window);
#   T-row s+1   = (L_{s+1} + 2) mod 3               (Theorem II, the II-row).
# F1 face of v: exponent E = 3v+1; same (a,w,s); chart (1, s, w): X = 4 + 3^{s+1} T,
#   T = 4w·u*·E_s(w); X-rows 0,1 = (1,1), rows 2..s = 0; window L := 4·w·u*.
#
# STRATIFICATION (Squad V3 core object). With L = (4^eps)·w·u*, D := first 2-row of L:
#   K1: D <= s              -> first 2 of X EXACTLY at row s+1+D     [Theorem I kill]
#   K2: D == s+1            -> II-row cancelled (T-row s+1 = 1): cake zone (row >= 2s+3)
#   K3: D > s+1, L_{s+1}=0  -> first 2 of X EXACTLY at row 2s+2     [Theorem II kill]
#   K4: D > s+1, L_{s+1}=1  -> cake zone (row >= 2s+3)
import sys
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V06')
from ladder_engine import v3 as v3i, ustar_mod, digs

UC = {}
def U(D):
    """u* mod 3^D (cached; ustar_mod v2 — PINNED §2, never the v1 engine)."""
    if D not in UC:
        UC[D] = ustar_mod(D)
    return UC[D]

def _scan(x):
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3
        p += 1
    return None

def first2_int(x):
    """first row p with digit 2 in the ordinary nonneg integer x; None if x is quiet."""
    return _scan(x)

def quiet_int(x):
    return _scan(x) is None

LOG34 = 1.2618595071429148   # log_3(4) = ln4/ln3

def first2_pow4(K, caps=(96, 768, 6144, 49152, 200000)):
    """First row p with d_p(4^K) = 2 — ground-truth modular route (independent of u*).
    Returns None only if 4^K itself is quiet (verified to full span)."""
    span = int(K * LOG34) + 3
    for cap in caps:
        c = min(cap, span)
        x = pow(4, K, 3 ** (c + 1))
        r = _scan(x)                     # residue digits ARE the true low rows 0..c
        if r is not None:
            return r
        if c >= span:
            return None
    x = pow(4, K, 3 ** (span + 1))
    return _scan(x)

def D_lin(j, cap=96):
    """First 2-row of the linear stream j·u* (mod 3^cap). None if none <= cap-1."""
    L = (j % 3 ** cap) * U(cap) % 3 ** cap
    return _scan(L)

def Ldig(mcoef, w, depth):
    """digits 0..depth-1 (LSB list) of mcoef·w·u* mod 3^depth."""
    L = (mcoef * (w % 3 ** depth)) % 3 ** depth * U(depth) % 3 ** depth
    return digs(L, depth)

def strat(v, eps, dcap=96):
    """Stratification of the face X = 4^(3v+eps), v >= 1, eps in {0,1}.
    Returns dict with a=v3(v), w, s=a+1, D, case in {K1,K2,K3,K4,UNRES}, pred (the
    exact first-2 row for K1/K3, else None)."""
    a = v3i(v); w = v // 3 ** a; s = a + 1
    D = D_lin((4 ** eps) * w, dcap)
    base = dict(v=v, eps=eps, a=a, w=w, s=s, D=D)
    if D is None:
        return dict(base, case='UNRES', pred=None)
    if D <= s:
        return dict(base, case='K1', pred=s + 1 + D)
    if D == s + 1:
        return dict(base, case='K2', pred=None)
    L = (4 ** eps) * (w % 3 ** (s + 3)) % 3 ** (s + 3) * U(s + 3) % 3 ** (s + 3)
    if (L // 3 ** (s + 1)) % 3 == 0:
        return dict(base, case='K3', pred=2 * s + 2)
    return dict(base, case='K4', pred=None)

def face_T_rows(v, eps, N):
    """T-rows 0..N-1 of the face 4^(3v+eps) via the exact integer route
    (independent of u*). Also returns (s, w)."""
    a = v3i(v); w = v // 3 ** a; s = a + 1
    K = 3 * v + eps
    M = 3 ** (s + 1 + N)
    T = (pow(4, K, M) - pow(4, eps, M)) % M // 3 ** (s + 1)
    return digs(T, N), s, w

def face_census(eps, tmax):
    """F^eps_t := {v mod 3^t : 4^(3v+eps) quiet mod 3^(t+2)}; BFS in t (t = 1..tmax).
    Same convention as V08 P3 / V10 C5."""
    lev = [v for v in range(3)
           if all(d in (0, 1) for d in digs(pow(4, 3 * v + eps, 27), 3))]
    cens = {1: sorted(lev)}
    for t in range(1, tmax):
        nxt = []
        M = 3 ** (t + 3)
        for v in lev:
            for r in range(3):
                v2 = v + r * 3 ** t
                if all(d in (0, 1) for d in digs(pow(4, 3 * v2 + eps, M), t + 3)):
                    nxt.append(v2)
        lev = nxt
        cens[t + 1] = sorted(lev)
    return cens
