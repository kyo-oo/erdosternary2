#!/usr/bin/env python3
# M05 (seat D3a, Operation SK-128) — Fourier/Salem face of the u*-socket.
# Every printed number is a receipt (dual-engine where possible).
import numpy as np, math, sys
from mpmath import mp, mpf, pi as PI, cos as mcos, sin as msin

mp.dps = 60
RES = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); RES.append(s)

# ---------------- SEC 0: u* ladder (DOSSIER recipe, PREC=131) ----------------
PREC = 131; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3                      # u* = log(4)/3, exact
dg = []; t = ustar
for _ in range(130): dg.append(t % 3); t //= 3
P("S0 u* mod 9 =", ustar % 9, "mod 2187 =", ustar % 2187, "| DOSSIER 7 / 664 | match:", ustar % 9 == 7 and ustar % 2187 == 664)
P("S0 u* digits[0:60] match DOSSIER:", "".join(map(str, dg[:60])) == "121022010212101121000120012010002120112102000111102110102201")
# independent dual engine for the whole ladder: p-adic exp must give exp(3u*) = 4 mod 3^40
NP = 40; Q3 = 3**NP
def _unit(a):
    while a % 3 == 0: a //= 3
    return a
x = L4 % Q3; ux = _unit(x)
tot, e, u, n = 1, 1, ux % Q3, 1
while n < 300:
    if e >= NP: break
    tot = (tot + pow(3, e, Q3)*u) % Q3
    m = n + 1; vm = 0; mm = m
    while mm % 3 == 0: mm //= 3; vm += 1
    e = e + 1 - vm
    u = u * ux % Q3 * inv(_unit(m), Q3) % Q3
    n = m
P("S0 dual-engine exp(3u*) mod 3^40 =", tot, "| want 4 | match:", tot == 4)
P("S0 u* mod 3^20 =", ustar % 3**20, "(DOSSIER constant 221734132 is STALE: its own mod 2187 = 763 != 664; ours mod 2187 = 664, digits+exp agree)")
P("S0 u*^-1 mod 3^20 =", pow(ustar % 3**20, -1, 3**20))

# ---------------- SEC 1: closed form of mu-hat ----------------
# mu-hat(chi_{1,k}) = E exp(2i pi X/3^k), X = sum d_j 3^j, d_j iid {0,1}
# CLOSED FORM: exp(i pi (3^k-1)/(2*3^k)) * prod_{m=1..k} cos(pi/3^m)
# general unit a:  mu-hat(chi_{a,k}) = prod_{m=1..k} (1+zeta_{3^m}^{a mod 3^m})/2
def muhat_closed(k):
    p = 1.0
    for m in range(1, k+1): p *= math.cos(math.pi / 3**m)
    ph = math.pi * (3**k - 1) / (2 * 3**k)
    return complex(math.cos(ph)*p, math.sin(ph)*p)
def muhat_factor(k):
    r = 1.0 + 0j
    for j in range(k): r *= (1 + np.exp(2j*np.pi*(3**j)/3**k)) / 2   # angle kept exact, no power amplification
    return r
def muhat_brute(k):
    arr = np.zeros(1, dtype=np.int64)
    for j in range(k): arr = np.concatenate([arr, arr + 3**j])
    return np.exp(2j*np.pi*arr/3**k).mean()
errB = errF = 0.0
for k in range(1, 17):
    errB = max(errB, abs(muhat_brute(k) - muhat_closed(k)))
    errF = max(errF, abs(muhat_factor(k) - muhat_closed(k)))
P("S1 dual-engine: |closed - brute(2^k digit sums)| max, k<=16:", f"{errB:.2e}")
P("S1 dual-engine: |closed - factorproduct| max, k<=16:", f"{errF:.2e}")
# EXACT algebraic check in Q[x]/(Phi_{3^k}), k <= 4: full coefficient arithmetic, no floats
try:
    from sympy import Poly, symbols, cyclotomic_poly, invert, Rational
    _x = symbols('x')
    def _powmod(base, e, Phi):
        r = Poly(1, _x); b = base.rem(Phi)
        while e:
            if e & 1: r = r.mul(b).rem(Phi)
            b = b.mul(b).rem(Phi); e >>= 1
        return r
    for k in range(1, 5):
        Phi = Poly(cyclotomic_poly(3**k, _x), _x)
        one = Poly(1, _x); half = Poly(Rational(1, 2), _x)
        xinv = invert(Poly(_x, _x), Phi)
        lhs = one
        for j in range(k): lhs = lhs.mul(one + Poly(_x**(3**j), _x)).rem(Phi).mul(half)
        lhsb = one
        for j in range(k): lhsb = lhsb.mul(one + _powmod(xinv, 3**j, Phi)).rem(Phi).mul(half)
        def em(m): return _powmod(Poly(_x, _x), 3**(k-m) * ((3**m + 1)//2), Phi).mul(Poly(-1, _x))
        rhs = one
        for m in range(1, k+1):
            e = em(m); rhs = rhs.mul(e + invert(e, Phi)).rem(Phi).mul(half)
        ph = _powmod(em(k), (3**k - 1)//2, Phi)
        d1 = lhs.sub(ph.mul(rhs).rem(Phi)).rem(Phi)
        d2 = lhs.mul(lhsb).rem(Phi).sub(rhs.mul(rhs).rem(Phi)).rem(Phi)
        P(f"S1 EXACT k={k} (Q[x]/Phi_{{3^{k}}}): muhat = e^(i*pi(3^k-1)/2.3^k)*prod cos(pi/3^m): {d1.is_zero}; |muhat|^2 = prod cos^2: {d2.is_zero}")
except Exception as e:
    P("S1 exact check failed:", e)
Pinfty = mpf(1)
for m in range(1, 121): Pinfty *= mcos(PI / 3**m)
P("S1 P_inf = prod_{m>=1} cos(pi/3^m) =", mp.nstr(Pinfty, 22))
P("S1 P_inf^2 =", mp.nstr(Pinfty**2, 22))
# spectrum table: max (a = +-1), min (a = +-(1/2) class), ray a=1
P("S1 spectrum per level k: max_a |muhat| (a=+-1) | min_a (a=+-(3^k+-1)/2) | log10 min")
for k in [1,2,3,4,5,6,8,10,12,15,20]:
    mx = 1.0; mn = mpf(1)
    for m in range(1, k+1):
        mx *= math.cos(math.pi/3**m); mn *= msin(PI/(2*3**m))
    P(f"   k={k:2d}  max={mx:.12f}  min={mp.nstr(mn,4)}")
P("S1 ray |muhat(chi_k)| (non-Rajchman witness), k=1..20:",
  " ".join(f"{abs(muhat_closed(k)):.6f}" for k in range(1, 21)))
def spectrum_level(k):
    A = np.arange(3**k, dtype=np.int64)
    val = np.ones(3**k, dtype=complex)
    for m in range(1, k+1):
        val *= (1 + np.exp(2j*np.pi*(A % 3**m)/3**m)) / 2
    return val
for k in [1,2,3,4,5,6,8,10]:
    v = np.abs(spectrum_level(k))
    units = np.array([a for a in range(3**k) if a % 3 != 0])
    vu = v[units]
    amax = int(units[np.argmax(vu)]); amin = int(units[np.argmin(vu)])
    P(f"S1 k={k:2d}: argmax(units)={amax} (want 1 or {3**k-1}); argmin={amin} (want {(3**k-1)//2} or {(3**k+1)//2}); "
      f"max={vu.max():.10f} min={vu.min():.3e}; ZERO-FREE: {vu.min() > 0}")
P("S1 zero-free proof: (1+zeta_{3^m}^a)/2 = 0 needs zeta^a = -1, i.e. 3^m | 2a+... : -1 is never an odd-order root of unity.")

# ---------------- SEC 2: f_L (indicator of E_L) IS the mu-hat series ----------------
def fL_digits(x, L):
    for j in range(L):
        if x % 3 == 2: return 0
        x //= 3
    return 1
for L in range(1, 9):
    v = spectrum_level(L)                 # mu-hat(chi_{a,L}) for ALL a mod 3^L
    c = ((2/3)**L) * np.conj(v)            # DFT coefficients of f_L
    s1 = (np.abs(c)**2).sum(); s2 = (np.abs(v)**2).sum()
    units = np.array([a for a in range(3**L) if a % 3 != 0])
    s3 = (np.abs(v[units])**2).sum()
    fl = np.fft.ifft(c) * 3**L             # fl[x] = sum_a c_a e^{2 pi i a x/3^L}
    ind = np.array([fL_digits(x, L) for x in range(3**L)], dtype=float)
    err = np.abs(fl - ind).max()
    P(f"S2 L={L}: sum|c_a|^2={s1:.12f} (want (2/3)^L={(2/3)**L:.12f}) | sum|muhat|^2={s2:.6f} (want (3/2)^L={(3/2)**L:.6f}) | "
      f"units-only={s3:.6f} (want (1/2)(3/2)^(L-1)={0.5*(3/2)**(L-1):.6f}) | f_L fourier-vs-digits maxerr={err:.1e}")

# ---------------- SEC 3: socket depth / orbit of x_n = n*u* ----------------
W = 46; MW = 3**W
uW = ustar % MW
N = 300000
depths = np.zeros(N+1, dtype=np.int16)
for n in range(1, N+1):
    x = (n*uW) % MW; w = 0
    while w < W and x % 3 != 2:
        x //= 3; w += 1
    depths[n] = w
maxd = int(depths.max()); am = int(np.argmax(depths))
P(f"S3 depth(n) for n<=3*10^5 (digits of n*u* until first 2): max = {maxd} at n = {am} — every orbit point finite so far (socket = always finite).")
first_ge = {w: int(np.argmax(depths >= w)) for w in range(1, maxd+1)}
first_eq = {}
for n in range(1, N+1):
    d = int(depths[n])
    if d and d not in first_eq: first_eq[d] = n
P("S3 first n with depth>=w (w=10,15,20,25,30,31):", {w: first_ge[w] for w in (10,15,20,25,30,31) if w in first_ge})
P("S3 first n with depth==w (w=18..31):", {w: first_eq[w] for w in range(18, 32) if w in first_eq})
DOSS = {20:2037, 21:6111, 22:4111, 23:12333, 24:36999, 25:10363, 26:31089, 27:5215, 28:15645, 29:46935, 30:140805}
P("S3 DOSSIER champions w=20..30:", DOSS)
P("S3 DOSSIER matches 'first n with depth==w' reading:", all(first_eq.get(w) == DOSS[w] for w in DOSS))
for L in range(1, 11):
    cnt = int((depths[1:3**L+1] >= L).sum())
    P(f"S3 census L={L}: #{'{'}n<=3^L: depth>=L{'}'} = {cnt} (want 2^L = {2**L}) match: {cnt == 2**L}")
for L in (4, 6, 8):
    m = float((depths[1:10001] >= L).mean())
    P(f"S3 <f_L> along orbit n=1..10^4, L={L}: {m:.6f} vs Haar prediction (2/3)^L={(2/3)**L:.6f}")

# ---------------- SEC 4: E_L + E_L mod 3^L ----------------
def Elist(L):
    return np.array([sum(((x >> j) & 1) * 3**j for j in range(L)) for x in range(2**L)], dtype=np.int64)
for L in range(1, 9):
    E = Elist(L)
    S = (E[:, None] + E[None, :]).ravel()
    cnt = np.bincount(S, minlength=3**L)
    covered = bool((cnt > 0).all())
    ones = set(np.nonzero(cnt == 1)[0].tolist())
    cant02 = set(sum(((x >> j) & 1) * 2 * 3**j for j in range(L)) for x in range(2**L))
    law = all(cnt[z] == 2**sum(1 for j in range(L) if (z // 3**j) % 3 == 1) for z in range(3**L))
    P(f"S4 L={L}: E_L+E_L = Z/3^L? {covered} | min mult={int(cnt.min())} max={int(cnt.max())} | "
      f"unique-sum set == (0,2)-Cantor? {ones == cant02} | multiplicity law 2^(#1-digits)? {law}")

# ---------------- SEC 5: arithmetic progressions in E ----------------
for L in range(1, 11):
    Eset = set(Elist(L).tolist())
    aps = sum(1 for x in Eset for y in Eset if x != y and (2*y - x) % 3**L in Eset)
    P(f"S5 L={L}: nondegenerate 3-APs in E_L: {aps} (want 0; 4-APs contain 3-APs, so also 0)")

# ---------------- SEC 6: socket measure spectrum = mirror of mu ----------------
for L in range(1, 9):
    mod = 3**L
    uinv = pow(ustar % mod, -1, mod)
    E = Elist(L)
    M = sorted(set((int(e)*uinv) % mod for e in E))
    indE = np.zeros(mod); indE[E] = 1
    indM = np.zeros(mod); indM[np.array(M)] = 1
    mu = np.conj(np.fft.fft(indE)) / 2**L    # mu-hat(chi_{a,L}) = 2^-L sum_{e in E} e^{+2i pi a e/3^L}
    nu = np.conj(np.fft.fft(indM)) / 2**L    # socket measure coefficients
    perm = (np.arange(mod) * uinv) % mod
    errid = np.abs(nu - mu[perm]).max()
    units = np.array([a for a in range(mod) if a % 3 != 0])
    errms = np.abs(np.sort(np.abs(mu[units])) - np.sort(np.abs(nu[units]))).max()
    pk = int(units[np.argmax(np.abs(nu[units]))])
    up = ustar % mod
    P(f"S6 L={L}: |M_L|={len(M)} (want {2**L}) | identity nuhat(a)=muhat(a*u*^-1) maxerr={errid:.1e} | "
      f"multiset-eq over units maxerr={errms:.1e} | peak a={pk} in (u*={up}, -u*={(mod-up)%mod})? {pk in (up,(mod-up)%mod)}")
mod = 3**12; uinv = pow(ustar % mod, -1, mod)
M12 = sorted(set((int(e)*uinv) % mod for e in Elist(12)))
P("S6 M_12 starts:", M12[:8], "| DOSSIER [0,7,21,63,97,189,265,291] | match:", M12[:8] == [0,7,21,63,97,189,265,291], "| |M_12| =", len(M12))

# ---------------- SEC 7: 3-adic Salem singularity of mu*mu ----------------
vals = [abs(muhat_closed(k))**2 for k in range(1, 21)]
P("S7 |(mu*mu)^(chi_k)| = |muhat(chi_k)|^2, k=1..20:", " ".join(f"{v:.8f}" for v in vals))
P("S7 limit = P_inf^2 =", mp.nstr(Pinfty**2, 12), "!= 0 => mu*mu is non-Rajchman => mu*mu _|_ Haar (3-adic Riemann-Lebesgue), despite supp = E+E = Z_3.")

# ---------------- SEC 8: phase streams (aperiodicity receipt) ----------------
def evo_period(d, start=40):
    return [p for p in range(1, 31) if all(d[i] == d[i+p] for i in range(start, len(d)-p))]
P("S8 eventual periods (p<=30, preperiod<=40) of u* digits:", evo_period(dg), "(banked: u* ∉ Q => none)")
uinv_dg = []; t = pow(ustar, -1, 3**130)
for _ in range(130): uinv_dg.append(t % 3); t //= 3
P("S8 u*^-1 digits[0:40]:", "".join(map(str, uinv_dg[:40])), "| eventual periods:", evo_period(uinv_dg))

with open("/home/z/my-project/socketwar/m05/m05_output.txt", "w") as f:
    f.write("\n".join(RES) + "\n")
P("WROTE m05_output.txt")
