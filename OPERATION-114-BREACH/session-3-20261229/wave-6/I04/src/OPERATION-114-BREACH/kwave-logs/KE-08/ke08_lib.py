# KE-08 shared lib: the absorption census machinery.
# Conventions (KC-04): digits LITTLE-ENDIAN, d_p(X) = (X // 3^p) % 3, p=0 = units.
# Window machine (brief section 4): n = n0 + 3^p w at p = first2(n) (n0 quiet prefix,
#   w = 2 mod 3).  mult * n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p) with
#   A = mult*n0^3, B = mult*n0^2*w, C = mult*n0*w^2, D = mult*w^3.
# Ripple: at column k, sources (a_k, b_{k-p-1}, t_{k-2p-1}, u_{k-3p}, carry-in);
#   digit = S % 3, carry-out = S // 3, DEATH iff S == 2 (mod 3).
# Because the a-sources are A's already-normalized digits, the carry chain is 0
# through column p (GTL: no carry enters the seed column p+1) — so the death
# ripple may start at column p+1 with carry 0.

POW3 = [1]
while len(POW3) < 8300:
    POW3.append(POW3[-1] * 3)


def first2_scan(X):
    """First ternary digit-2 column (exact early-stop scan; None if X quiet)."""
    j = 0
    while X:
        if X % 3 == 2:
            return j
        X //= 3
        j += 1
    return None


def digits_le(X):
    """Little-endian digit list (method 1: repeated %,//)."""
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d


def digits_le2(X):
    """Little-endian digit list (method 2: power table)."""
    if X == 0:
        return []
    s = 0
    while POW3[s + 1] <= X:
        s += 1
    return [(X // POW3[p]) % 3 for p in range(s + 1)]


def digit(X, p):
    return (X // POW3[p]) % 3


def quiet_scan(X):
    """Quiet check, method 1 (early-stop scan)."""
    while X:
        if X % 3 == 2:
            return False
        X //= 3
    return True


def quiet_mod(base, exp, cap):
    """Quiet check, method 2 for base^exp: digit scan via modular pows, cols 0..cap.
    cap must be >= span-1 for a certified quiet verdict."""
    for j in range(cap + 1):
        if (pow(base, exp, POW3[j + 1]) // POW3[j]) % 3 == 2:
            return False
    return True


def span_le(X):
    s = 0
    while X:
        X //= 3
        s += 1
    return s


def span_pow2(e):
    """Exact trit count of 2^e (binary search on 3^s vs 2^e; no floats)."""
    if e == 0:
        return 1
    lo, hi = 0, min(e + 1, len(POW3) - 1)   # 3^0 <= 2^e < 3^(e+1); clamp to table
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if POW3[mid] <= (1 << e):
            lo = mid
        else:
            hi = mid - 1
    return lo + 1              # span = top+1


def verify_digits_pow(base, exp, diglist):
    """Second-method receipt: diglist[k] == d_k(base^exp) for k < len(diglist)."""
    for k, t in enumerate(diglist):
        if (pow(base, exp, POW3[k + 1]) // POW3[k]) % 3 != t:
            return False
    return True


def w_mod_pow4(v, p, M):
    """w mod 3^M where 4^v = n0 + 3^p w, n0 = 4^v mod 3^p (one modular pow, exact)."""
    if M <= 0:
        return 0
    r = pow(4, v, POW3[p + M])
    return (r - r % POW3[p]) // POW3[p]


def w_mod(n, p, M, n0):
    """w mod 3^M for an explicitly given n (n0 = n mod 3^p)."""
    if M <= 0:
        return 0
    return ((n % POW3[p + M]) - n0) // POW3[p]


def ripple(mult, n0, p, w, L):
    """Certified four-term ripple, columns 0..L, with EXACT w (big ints).
    Returns dict with A,B,C,D, digit lists, rows (col,a,b,t,u,cin,S,dig,cout),
    final carry.  rows[k][7] is the cube's digit at column k."""
    A = mult * n0 ** 3
    B = mult * n0 * n0 * w
    C = mult * n0 * w * w
    D = mult * w ** 3
    dA, dB, dC, dD = digits_le(A), digits_le(B), digits_le(C), digits_le(D)
    rows = []
    carry = 0
    for k in range(L + 1):
        av = dA[k] if k < len(dA) else 0
        bv = dB[k - p - 1] if p + 1 <= k and k - p - 1 < len(dB) else 0
        tv = dC[k - 2 * p - 1] if 2 * p + 1 <= k and k - 2 * p - 1 < len(dC) else 0
        uv = dD[k - 3 * p] if 3 * p <= k and k - 3 * p < len(dD) else 0
        s = av + bv + tv + uv + carry
        rows.append((k, av, bv, tv, uv, carry, s, s % 3, s // 3))
        carry = s // 3
    return dict(A=A, B=B, C=C, D=D, dA=dA, dB=dB, dC=dC, dD=dD,
                rows=rows, final_carry=carry)


def window_ripple_mod4(v, sigma, p, n0, kmax):
    """Light ripple columns p+1..kmax for n = 4^v using modular w-mods (exact
    digits; no big w).  Needs kmax >= p+1.  Returns rows like ripple()."""
    mult = 1 << (2 * sigma)
    A = mult * n0 ** 3
    Mq = kmax - p                      # B digits 0..kmax-p-1
    wB = w_mod_pow4(v, p, Mq)
    Bm = (mult * n0 * n0 % POW3[Mq]) * wB % POW3[Mq]
    if kmax >= 2 * p + 1:
        Mc = kmax - 2 * p              # C digits 0..kmax-2p-1
        wC = w_mod_pow4(v, p, Mc)
        Cm = (mult * n0 % POW3[Mc]) * (wC * wC % POW3[Mc]) % POW3[Mc]
    else:
        Mc = 0
        Cm = 0
    if kmax >= 3 * p:
        Md = kmax - 3 * p + 1           # D digits 0..kmax-3p
        wD = w_mod_pow4(v, p, Md)
        Dm = (mult % POW3[Md]) * (wD * wD % POW3[Md] * wD % POW3[Md]) % POW3[Md]
    else:
        Md = 0
        Dm = 0
    rows = []
    carry = 0
    for k in range(p + 1, kmax + 1):
        av = digit(A, k)
        bv = digit(Bm, k - p - 1) if k - p - 1 < Mq else 0
        tv = digit(Cm, k - 2 * p - 1) if (k >= 2 * p + 1 and k - 2 * p - 1 < Mc) else 0
        uv = digit(Dm, k - 3 * p) if (k >= 3 * p and k - 3 * p < Md) else 0
        s = av + bv + tv + uv + carry
        rows.append((k, av, bv, tv, uv, carry, s, s % 3, s // 3))
        carry = s // 3
    return rows


def death_cell(row):
    """Taxonomy key of a DEATH row (dig == 2): (Sigma, cin) where Sigma = a+b+t+u."""
    k, a, b, t, u, cin, s, dig, cout = row
    return (a + b + t + u, cin, a, b, t, u)


# ---- the complete (Sigma, cin) -> outcome table -----------------------------
# S = Sigma + cin; death iff S % 3 == 2; digit = S % 3; cout = S // 3.

def law_table():
    """Returns dict[(Sigma, cin)] = ('DEATH',) or ('OK', digit, cout) for Sigma<=8, cin<=2."""
    tab = {}
    for Sig in range(9):
        for cin in (0, 1, 2):
            S = Sig + cin
            if S % 3 == 2:
                tab[(Sig, cin)] = ('DEATH',)
            else:
                tab[(Sig, cin)] = ('OK', S % 3, S // 3)
    return tab
