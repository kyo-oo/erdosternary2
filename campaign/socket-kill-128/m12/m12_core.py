# M12 core: u* ladder, verification, champion sieve, M_w/E_w census.
# Everything exact integer arithmetic. Run:  /home/z/.venv/bin/python3 m12_core.py
import sys
from fractions import Fraction

PREC = 200                      # u* known mod 3^PREC
M = 3 ** PREC

def inv(a, m): return pow(a, -1, m)

def term3(k, sign):             # sign*3^k/k with 3s factored out of k  (DOSSIER recipe)
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M

def build_ustar(prec=PREC):
    """u* = log(4)/3 = log(1+3)/3 mod 3^prec, exact ladder (DOSSIER section 1)."""
    mod = 3 ** prec
    L4 = 0; k = 1
    while k < prec + 5:
        L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % mod
        k += 1
    assert L4 % 3 == 0
    return L4 // 3

USTAR = build_ustar()
USTAR_INV = inv(USTAR, M)       # u* is a unit

def digits3(x, n):
    """first n ternary digits of x (least significant first)"""
    d = []
    for _ in range(n):
        d.append(x % 3); x //= 3
    return d

def clean(x, n):
    """digits of x mod 3^n all in {0,1}"""
    for _ in range(n):
        if x % 3 == 2: return False
        x //= 3
    return True

def D(j, cap=PREC):
    """clean depth of j: max w with digits of j*u* mod 3^w all in {0,1}"""
    x = (j * USTAR) % M
    w = 0
    while w < cap and x % 3 != 2:
        x //= 3; w += 1
    return w

# ---------- verification battery ----------
def verify():
    ok = []
    ok.append(("u* unit =1 mod 3", USTAR % 3 == 1))
    ok.append(("u* = 7 mod 9", USTAR % 9 == 7))
    ok.append(("u* = 664 mod 2187", USTAR % 2187 == 664))
    ds = ''.join(str(t) for t in digits3(USTAR, 60))
    ref = "121022010212101121000120012010002120112102000111102110102201"
    ok.append(("digits[0..59] match DOSSIER", ds == ref))
    # 3u* = 2*log(-2) exact: log(1-3) = sum (-3)^k/k, k>=1 => -sum 3^k/k
    Lm2 = 0; k = 1
    while k < PREC + 5:
        Lm2 = (Lm2 + term3(k, -1)) % M; k += 1     # log(1-3) = -sum 3^k/k
    ok.append(("3u* == 2*log(-2) mod 3^131", (3*USTAR - 2*Lm2) % 3**131 == 0))
    # exp(3u*) = 4 mod 3^40: term_k = (3u*)^k/k! = 3^(k-v3(k!)) * u*^k / (k!)_3free
    y = USTAR; e = 1; k = 0
    mod = 3**40
    kfree = 1                        # 3-free part of k!
    while k < 200:
        k += 1
        kf = k
        while kf % 3 == 0: kf //= 3
        kfree = kfree * kf % mod
        v3 = 0; f = k                # v3(k!) via Legendre-free direct
        while f: v3 += f // 3; f //= 3
        t3 = k - v3
        if t3 >= 40: break
        term = pow(y, k, mod) * pow(3, t3, mod) % mod * inv(kfree, mod) % mod
        e = (e + term) % mod
    ok.append(("exp(3u*)=4 mod 3^40", e % mod == 4 % mod))
    # u*^-1 sanity: u* * u*^-1 = 1
    ok.append(("u* unit inverse", (USTAR * USTAR_INV) % 3**60 == 1))
    # M_12 census + first elements (DOSSIER)
    w = 12; mw = sorted({(USTAR_INV * e) % 3**w for e in range(3**w) if clean(e, w)})
    ok.append((f"|M_12| = 2^12 = {len(mw)}", len(mw) == 4096))
    ok.append(("M_12 head = [0,7,21,63,97,189,265,291,...]",
               mw[:8] == [0, 7, 21, 63, 97, 189, 265, 291]))
    for name, good in ok:
        print(("PASS " if good else "FAIL ") + name)
        if not good: sys.exit(1)
    return all(g for _, g in ok)

if __name__ == "__main__":
    verify()
    print("foundation OK; u* mod 3^20 =", USTAR % 3**20)
