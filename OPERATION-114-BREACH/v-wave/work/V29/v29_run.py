import sys, os, math; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from V6COMMON import d, digits_lsb, quiet, first2, span, face_decompose

R = []
CORES = [(562,0),(7489,0),(61933,0),(871070230939,1)]

# ---------- Q1: chain law M_k = 4^k*T-1 with minimal clean gaps j_k = M_{k-1}+1 = 4^{k-1}*T ----------
R.append("Q1 iterated chain (minimal clean gaps j_k = 4^{k-1}*T; spans M_k = 4^k*T-1; q_k quiet):")
for c, eps in CORES:
    q = 4**eps * c**3
    M = span(q); T = M + 1
    ks = 4 if c == 562 else 3
    lines = []
    prod = q; ok_all = True; min_ok = True
    for k in range(1, ks+1):
        j = M + 1              # = 4^{k-1}*T minimal clean gap given current span M
        assert j == 4**(k-1)*T
        prod_before = prod
        prod = prod * (3**j + 1)**3
        Mk = span(prod)
        ok = (Mk == 4**k * T - 1) and quiet(prod)
        ok_all &= ok
        # minimality: gap j-1 (one below minimal) gives dirty product
        min_ok &= (not quiet(prod_before * (3**(j-1) + 1)**3))
        lines.append(f"k={k}: j_k={j}, M_k={Mk} (=4^{k}T-1={4**k*T-1}), quiet={quiet(prod)}")
        M = Mk
    R.append(f"   core {c} (T={T}): " + "; ".join(lines) + f" || all ok={ok_all}; gap M_{k-1} (one below minimal) dirty at every level: {min_ok}")

# ---------- Q2: no-dirty-rescue at level 1 (clean <=> j>=T exhaustively) ----------
R.append("Q2 for each core: all j < T give dirty q(3^j+1)^3; j in [T, T+2] clean (threshold law T=M+1 exactly):")
for c, eps in CORES:
    q = 4**eps*c**3; M = span(q); T = M+1
    dirty_below = sum(1 for j in range(0, T) if quiet(q*(3**j+1)**3))
    clean_above = all(quiet(q*(3**j+1)**3) for j in range(T, T+3))
    single2 = [i for i, dd in enumerate(digits_lsb(q*(3**M+1)**3)) if dd == 2]
    R.append(f"   core {c}: quiet products with j<T: {dirty_below} (want 0 of {T}); j in [T,T+2] clean: {clean_above}; j=M: 2-set {single2} (single at 3M={3*M})")

# ---------- Q3: Mod8Lemma receipts + power-of-4 clean-factor blocker ----------
pow2 = [j for j in range(0, 61) if (3**j+1) & ((3**j+1)-1) == 0]
R.append(f"Q3 3^j+1 is a power of 2 exactly for j in {pow2} (Mod8Lemma banked: {{0,1}}), j<=60 verified.")
v2s = [(j, 3**j+1) for j in range(2, 40) if (3**j+1) & ((3**j+1)-1) == 0]
R.append(f"Q3b no j in [2,40) with 3^j+1 a 2-power: {v2s == []}; hence any (3^j+1)|4^v has j in {{0,1}} -> NOT clean (clean needs j>=19): NO power 4^v admits a nontrivial clean-gap factor.")

# ---------- Q4: span budget ----------
R.append("Q4 falsifier span budget (k-th clean gap needs j_k >= 4^{k-1}*19, so chain depth <= floor(log_4(span/19))+1):")
for v in (5, 10, 50, 100, 300, 3000):
    S = span(4**v); Sf = max(span(4**(3*v)), span(4**(3*v+1)))
    km = max(0, math.floor(math.log(S/19, 4)) + 1) if S >= 19 else 0
    kf = max(0, math.floor(math.log(Sf/19, 4)) + 1) if Sf >= 19 else 0
    R.append(f"   v={v}: span(4^v)={S}, span(face)={Sf}; max clean chain depth member/face: {km}/{kf}")

# ---------- Q5: second method span accounting ----------
q = 562**3
R.append(f"Q5 second method (top-copy accounting): 562 k=1: top copy cols [{3*19}, {3*19+span(q)-1}] -> span {3*19+span(q)} = 4*19-1 = 75: {span(q*(3**19+1)**3) == 75}")
R.append(f"   recursion M_{k} = 3*j_k + M_{{k-1}} with j_k = M_{{k-1}}+1 gives M_k = 4*M_{{k-1}}+3; closed form 4^k*T-1: "
         f"solve: M_k+1 = 4(M_{{k-1}}+1) -> M_k+1 = 4^k*T ✓ (verified numerically in Q1 for all four cores).")

# ---------- Q6: skip-gap chains stay clean ----------
q = 562**3
R.append(f"Q6 skip gaps stay clean (chain minimal, not unique): j0=24: quiet={quiet(q*(3**24+1)**3)}; j0=19,j1=176: quiet={quiet(q*(3**19+1)**3*(3**176+1)**3)}")

print("\n".join(R))
