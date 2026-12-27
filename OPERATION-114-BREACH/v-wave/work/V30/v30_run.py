import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from V6COMMON import d, digits_lsb, quiet, first2, span, face_decompose, ripple_digits

def v3(k):
    v = 0
    while k % 3 == 0: v += 1; k //= 3
    return v

def ustar_mod(D):
    total = 0
    for k in range(1, 2*D+6):
        val = k - 1 - v3(k)
        if val >= D: continue
        kp = k // 3**v3(k)
        term = pow(3, val, 3**D) * pow(kp, -1, 3**D) % 3**D
        total = (total + (-term if k % 2 == 0 else term)) % 3**D
    return total

R = []
U20 = ustar_mod(20)
R.append(f"Q0 u* sanity (v2 engine): u* mod 3^20 = {U20} (banked 235352482: {U20 == 235352482}); LTE cross-check L=8: {ustar_mod(9) == ((4**(3**8)-1)//3**9) % 3**9}")

# ---------- Q1: integration re-verification (compact V26-V29 receipts) ----------
n_ok = 0
for v in range(5, 301):
    for eps in (0,1):
        p, n0, w, A, B, C, D = face_decompose(v, eps)
        X = 4**(3*v+eps)
        assert X == A + B*3**(p+1) + C*3**(2*p+1) + D*3**(3*p)
        assert B % 3 == 2 and D % 3 == 2 and A*D == B*C
        assert X % 3**(p+1) == A % 3**(p+1)   # low-block recursion: face low block = face of n0
        assert not quiet(X)                    # falsifier sweep: all loud
        n_ok += 1
R.append(f"Q1 integration: {n_ok}/592 faces (v<=300, both eps): block identity, seed B=D=2 (mod 3), AD=BC, low-block recursion X mod 3^(p+1) = A mod 3^(p+1), ALL LOUD (falsifier sweep empty).")

# ---------- Q2: dual-seed cross-check (master decomposition Theorem II on the face) ----------
U = ustar_mod(14)
okII = killII = 0
for v in range(5, 101):
    for eps in (0,1):
        s = 1 + v3(v); j = v // 3**v3(v)
        X = 4**(3*v+eps)
        L = (4**eps * j * U) % 3**(s+2)
        Lsp1 = d(s+1, L)
        # Theorem II: d_{2s+2}(X) = (L_{s+1}+2) mod 3
        if d(2*s+2, X) == (Lsp1 + 2) % 3: okII += 1
        if Lsp1 == 0 and first2(X) == 2*s+2: killII += 1
        elif Lsp1 == 0 and first2(X) > 2*s+2: print("II-ANOMALY", v, eps, first2(X), 2*s+2)
R.append(f"Q2 dual-seed (Theorem II on faces v<=100, both eps): d_(2s+2)(4^(3v+eps)) = (L_(s+1)+2) mod 3 holds {okII}/192; L_(s+1)=0 (bare layer-2 seed -> kill exactly at 2s+2): {killII} faces.")

# ---------- Q3: block pinning receipt: n0 pinned by v mod 3^(p-1) ----------
pin_ok = 0
for v in range(5, 60):
    p = first2(4**v)
    if p >= 1:
        v2_ = v + 3**(p-1)
        if (4**v % 3**p) == (4**v2_ % 3**p): pin_ok += 1
R.append(f"Q3 seed-ground pinning: n0(v) = 4^v mod 3^p is pinned by v mod 3^(p-1) (ord_{{3^p}}(4)=3^(p-1)): {pin_ok}/55 v in [5,60).")

# ---------- Q4: kill-zone assembly table ----------
rows = []
for v in range(5, 301):
    for eps in (0,1):
        p = first2(4**v); k = first2(4**(3*v+eps))
        rows.append((v, eps, p, k))
deep = [r for r in rows if r[3] > 3*r[2]+1]
at_seed = sum(1 for r in rows if r[3] == r[2]+1)
below = sum(1 for r in rows if r[3] < r[2]+1)
mid = sum(1 for r in rows if r[2]+1 < r[3] <= 2*r[2]+1)
mid2 = sum(1 for r in rows if 2*r[2]+1 < r[3] <= 3*r[2]+1)
R.append(f"Q4 kill-zone table (592 faces): below p+1 (A-block kill): {below}; AT seed p+1: {at_seed}; in (p+1,2p+1]: {mid}; in (2p+1,3p+1]: {mid2}; above 3p+1: {len(deep)}.")
R.append(f"   deep kills (>3p+1): {deep}")
mx = max(k for (_,_,_,k) in rows)
R.append(f"   deepest kill column overall: {mx}; deepest p: {max(r[2] for r in rows)}.")

# ---------- Q5: signature cross-table on the four cores (assembly anchors) ----------
def sig(c, eps):
    p = first2(c); n0 = c % 3**p; w = (c-n0)//3**p
    A = 4**eps*n0**3; B = 4**eps*n0**2*w; Cc = 4**eps*n0*w**2; D = 4**eps*w**3
    q = A + B*3**(p+1) + Cc*3**(2*p+1) + D*3**(3*p)
    g = d(p+1, A)
    return p, g, (g+2) % 3, quiet(q), span(q)
R.append("Q5 cores: (p, ground d_(p+1)(A), absorbed seed digit at p+1, face quiet, M):")
for c, eps in [(562,0),(7489,0),(61933,0),(871070230939,1)]:
    R.append(f"   core {c}: {sig(c, eps)}")

# ---------- Q6: escape accounting: which v<=300 dodge BOTH seeds (kill above 2p+1)? ----------
dodge = [r for r in rows if r[3] > 2*r[2]+1]
R.append(f"Q6 faces absorbing past the annihilation window (kill > 2p+1): {len(dodge)}: {dodge[:10]}{'...' if len(dodge)>10 else ''}")

print("\n".join(R))
