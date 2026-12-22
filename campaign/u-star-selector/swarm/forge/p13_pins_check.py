#!/usr/bin/env python3
# P13 — WAVE P QUICK SEAT (socket-evidence close-out):
#  (1) the SIX depth-1000 pins ARE the log-solutions rho_1000(m), m in {±1, ±5, ±7}:
#      (a) lteCoeff tower (exact cube law) -> stabilized word W = c_999 == W1000 literal
#      (b) u* = log(4)/3 to 1000 digits by the INDEPENDENT 3-adic log series
#      (c) per I05: solve j·u* ≡ m/2 [MOD 3^1000]  (the u*-stream solution)
#      (d) pins pi1000Head{a} == j_m == rho_1000(m); repo receipts 2·W1000·π_a + 9 ≡ 2a
#      (e) FULL ThinSolution lock at depth 1000: 3^k | 2·π·c_{k−1} − m, every k, all six
#  (2) firing rows at sigma = 100, 150, 200: laws σ+1 / σ+2 / 3σ+2+σ%2, two independent
#      engines (u-power 4^(3^σ·u) vs exact 3-adic exp series).
# Pins source: GSTHypothesisKill.lean @ origin/main faec38b (blob 752aaa0), byte-identical
# to the A06 working copy at /tmp/GSTHypothesisKill.lean (sha256 printed below).
import re, time, hashlib
from math import factorial

T0 = time.time()
SRC = '/tmp/GSTHypothesisKill.lean'
SHA = hashlib.sha256(open(SRC, 'rb').read()).hexdigest()[:16]

def c_tower(K, n=None):
    """cs[s] = c_s mod 3^K, s = 0..n-1; c_s = (4^(3^s)−1)/3^(s+1) = lteCoeff s = GSTTowerFire.c s.
       Exact cube law c_{s+1} = c_s + 3^(s+1)c_s^2 + 3^(2s+1)c_s^3, reduced mod 3^K."""
    M = 3**K; n = n or K
    cs = [1]; c = 1
    for s in range(n - 1):
        c = (c + pow(3, s+1, M)*(c*c % M) + pow(3, 2*s+1, M)*((c*c % M)*c % M)) % M
        cs.append(c)
    return cs

def rho(k, m, cs):
    """rho_k(m) = m·(2·c_{k−1})^{-1} mod 3^k — the unique u with 3^k | 2u·c_{k−1} − m."""
    P = 3**k
    return (m % P) * pow(2*cs[k-1] % P, -1, P) % P

def v3fact(j):
    v, p = 0, 3
    while p <= j: v += j//p; p *= 3
    return v

def X_exp(m, s, R):
    """Engine B: exp(3^(s+1)·m/2) mod 3^R, exact 3-adic exponential series (no u, no tower).
       jmax: for j beyond it, j(s+1) − v3(j!) ≥ j(s+1) − (j−1)/2 ≥ R (v3(j!) ≤ (j−1)/2)."""
    M = 3**R; tot = 1 % M
    for j in range(1, (2*R)//(2*s+1) + 7):
        fj = v3fact(j); v = j*(s+1) - fj
        if v >= R: continue
        Mj = 3**(R+fj)
        P = pow(3, j*(s+1), Mj) * pow(m % Mj, j, Mj) % Mj
        assert P % 3**fj == 0
        w = P // 3**fj
        den = (2**j) * (factorial(j)//3**fj)        # 3-free part of 2^j·j!
        tot = (tot + w * pow(den % M, -1, M)) % M
    return tot

def X_pow(m, s, R, cs):
    """Engine A: 4^(3^s·u) mod 3^R with u = rho_{R−s}(m) (u mod 3^{R−s−1} suffices)."""
    u = rho(R - s, m, cs)
    return pow(pow(4, 3**s, 3**R), u, 3**R)

def ustar_logseries(K):
    """u* = log(4)/3 mod 3^K, INDEPENDENT of the tower: log(1+3)/3 = Σ_{j≥1} (−1)^{j+1} 3^{j−1}/j."""
    M = 3**K; tot = 0
    for j in range(1, K + 8):
        fj, jj = 0, j
        while jj % 3 == 0: fj += 1; jj //= 3
        val = (j - 1) - fj
        if val >= K: continue
        t = pow(3, val, M) * pow(jj, -1, M) % M
        tot = (tot + t) % M if (j % 2) else (tot - t) % M
    return tot % M

def d3(x, p): return (x // 3**p) % 3

print(f"[P13] pins source: GSTHypothesisKill.lean @ origin/main faec38b (blob 752aaa0),"
      f" working-copy sha256:{SHA}…")

# ================= §1 THE SIX DEPTH-1000 PINS =================
K = 1000; M = 3**K
cs = c_tower(K, 1004)                                  # c_0..c_1003 mod 3^1000
for s in range(9):                                     # tower == direct LTE values
    assert cs[s] == ((4**(3**s) - 1)//3**(s+1)) % M, s
print("[§1.0] cube-law tower == direct (4^(3^s)−1)/3^(s+1), s=0..8: OK  (= lteCoeff = GSTTowerFire.c)")

lit = open(SRC).read()
def grab(name): return int(re.search(r'def ' + name + r' : Nat := (\d+)', lit).group(1))
repo = {n: grab(n) for n in ['W1000', 'inv2W1000', 'K1000', 'negK1000',
        'pi1000Head1', 'pi1000Head2', 'pi1000Head4', 'pi1000Head5', 'pi1000Head7', 'pi1000Head8']}
W = cs[999]
inv2W = pow(2*W % M, -1, M)
print(f"[§1.1] W1000 literal == c_999 (tower): {repo['W1000']==W};  inv2W1000 == (2W)^-1: "
      f"{repo['inv2W1000']==inv2W};  2·W·inv2W≡1: {(2*W*inv2W)%M==1};  K1000==9·inv2W: "
      f"{repo['K1000']==(9*inv2W)%M};  negK1000==−9·inv2W: {repo['negK1000']==(-9*inv2W)%M}")

ustar_ls = ustar_logseries(K)
stab = all(cs[999+i] == W for i in range(5))
print(f"[§1.2] u* = log(4)/3, 1000 digits, TWO ways: 3-adic log series == lteCoeff-stabilized word "
      f"(c_999=c_1000=c_1001=c_1002=c_1003=W1000): {ustar_ls==W} (stabilized: {stab});  "
      f"u* mod 9/27/729/2187 = {ustar_ls%9}/{ustar_ls%27}/{ustar_ls%729}/{ustar_ls%2187} "
      f"(A16/A13 receipts 7/16/664/664)")
assert ustar_ls == W and stab

inv2 = pow(2, -1, M)
PAIRS = [(1, -7), (2, -5), (4, -1), (5, 1), (7, 5), (8, 7)]      # head a ↔ m = 2a−9
print("\n[§1.3] THE SIX PINS = THE LOG-SOLUTIONS  (π_a ?= ρ_1000(m) [tower] ?= j_m [u*-stream: j·u*≡m/2])")
allpins = True
for a, m in PAIRS:
    pi = repo[f'pi1000Head{a}']
    rho_t = (m % M) * pow(2*W % M, -1, M) % M
    j_m = ((m % M) * inv2 % M) * pow(ustar_ls, -1, M) % M
    ok1 = pi == rho_t
    ok2 = pi == j_m
    ok3 = (2*W*pi + 9) % M == 2*a
    ok4 = (j_m*ustar_ls - (m % M)*inv2) % M == 0
    lock = all((2*pi*cs[k-1] - m) % 3**k == 0 for k in range(1, K+1))
    hensel = all(pi % 3**k == rho(k, m, cs) for k in list(range(1, 13)) + [500, 999])
    allpins &= ok1 and ok2 and ok3 and ok4 and lock and hensel
    print(f"  a={a} m={m:+d}: π==ρ_1000: {ok1}; π==j_m: {ok2}; 2W·π+9≡2a: {ok3}; j·u*≡m/2: {ok4}; "
          f"ThinSolution lock k=1..1000: {lock}; Hensel (k≤12,+500): {hensel}; "
          f"π mod 3 = {pi%3}, mod 9 = {pi%9}")
mir = all(repo[f'pi1000Head{9-a}'] + repo[f'pi1000Head{a}'] == M for a, _ in PAIRS)
print(f"  MIRROR π(9−a)+π(a) = 3^1000 (ρ(−m) = −ρ(m)): {mir}")
print(f"  ALL SIX PINS ARE THE LOG-SOLUTIONS: {allpins}")

# ================= §2 FIRING ROWS σ = 100, 150, 200 =================
print("\n[§2] FIRING ROWS at σ = 100/150/200 — first ternary-2 row of 4^(3^σ·u), u = ρ(m);"
      " laws: m∈{+1,+7,−5}→σ+1, m=+5→σ+2, m∈{−1,−7}→3σ+2+σ%2 (all three σ even)")
cs406 = c_tower(406, 406)
SIG = [100, 150, 200]
def law_row(m, s):
    if m in (1, 7, -5): return s + 1
    if m == 5: return 7 if s == 0 else s + 2
    return 3*s + 2 + (s % 2)                       # riders; m=−7 joins this branch for σ≥3
allrows = True
for m in (1, 7, -5, 5, -1, -7):
    cells, recs = [], 0
    for s in SIG:
        row = law_row(m, s); R = row + 4
        xa = X_pow(m, s, R, cs406); xb = X_exp(m, s, R)
        assert xa == xb, (m, s)                     # the two engines must agree
        first = next((p for p in range(R) if d3(xb, p) == 2), None)
        ok = (first == row)
        allrows &= ok
        if m in (1, 7, -5):
            u = rho(s+3, m, cs406); rec = ((u*cs406[s]) % 3 == 2)          # LTE one-line
        elif m == 5:
            u = rho(s+3, m, cs406); rec = ((u*cs406[s]) % 27 == 16)        # m/2 ≡ 16, digit₁(16)=2
        else:
            rec = (d3(xb, row) == 2)                                       # edge digit at law row
        recs += rec; allrows &= rec
        cells.append(f"σ={s}: {first}/{'LAW' if ok else f'LAW {row}'}{'' if ok else ' MISMATCH'}")
    print(f"  m={m:+d}: observed/law rows  {'   '.join(cells)};  engines agree: True;  receipts {recs}/3")

print("\n================= P13 VERDICT =================")
print(f"pins 6/6 == log-solutions (tower + u*-stream + repo receipts + full depth-1000 lock): {allpins}")
print(f"rows 18/18 law-exact at σ=100/150/200, engines agree 18/18, receipts 18/18: {allrows}")
print(f"runtime: {time.time()-T0:.1f}s")
