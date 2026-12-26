# KE-02 shared weapons (Operation 114, seat KE-02: CORRIDOR ANATOMY).
# Conventions (frozen with K-WAVE-BRIEF / KD-01):
#   d_p(X)   = (X // 3^p) % 3                     (p = 0 = units, little-endian)
#   quiet(X) = all ternary digits of X in {0,1}
#   T_sigma (EXPONENT tree, KD-01): level t = classes m mod 3^t with 4^(3m+sigma) quiet
#              mod 3^(t+2)   (digits 0..t+1 of the face; N_t = 2^t exactly).
#   M_sigma (MEMBER binary tree, = Theorem A tree on the ROOT): level s = classes r mod 3^s
#              (3-free) with 4^sigma * r^3 quiet mod 3^(s+1).
#   S_sigma (brief's S1_t/S0_t): level t = classes r mod 3^t, 3-!r, cube quiet mod 3^t
#              (|S_t| = 3*2^(t-2), t >= 2).
#   j*_sigma(t, mu) = (2 - d_{t+2}(4^(3 mu + sigma))) mod 3   (forbidden trit, KD-01).
import sys

def banner(s):
    print("\n" + "=" * 100 + "\n== " + s + "\n" + "=" * 100, flush=True)

def tern(X):
    ds = []
    while X:
        ds.append(X % 3); X //= 3
    return ds

def str3(X):
    return "".join(map(str, reversed(tern(X)))) or "0"

def quietA(X):
    return all(t <= 1 for t in tern(X))

def quietB(X):                       # second checker: repeated divmod, no list
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True

def digA(X, i):
    return (X // (3 ** i)) % 3

def digB(X, i):                       # second extractor
    for _ in range(i): X //= 3
    return X % 3

def powdig(b, e, i):                  # digit i of b^e, modular (brief weapon)
    return (pow(b, e, 3 ** (i + 1)) // 3 ** i) % 3

def first2_pow(b, e, cap=600):        # first 2 in ternary of b^e, cap columns
    for i in range(cap):
        if powdig(b, e, i) == 2: return i
    return None

# ---- face digit on the exponent tree: d_{t+2}(4^(3 mu + sigma)), mu a level-t class ----
def facedig(sigma, t, mu):
    return (pow(4, 3 * mu + sigma, 3 ** (t + 3)) // 3 ** (t + 2)) % 3

def jstar(sigma, t, mu):
    return (2 - facedig(sigma, t, mu)) % 3

# ---- exponent tree growth: levels 0..Tmax(+1); returns levels + j* histograms ----
def cantor_class(mu):
    """all trits of the class representative are <= 1 (a Cantor / quiet-exponent class)"""
    while mu:
        if mu % 3 == 2: return False
        mu //= 3
    return True

def grow_T(sigma, Tmax):
    """levels[t] = sorted list of surviving classes mod 3^t (ints in [0,3^t)), t = 0..Tmax+1;
       jhist[t]  = counts of j* = 0,1,2 over the SURVIVING level-t nodes, t = 0..Tmax;
       chist[t]  = same, restricted to Cantor (all-trits-<=1) survivors.
       Engine: children-linear law (KD-01, banked): child j at position t of class mu dies
       iff j = j*_sigma(t, mu)  =>  exactly one of three children dies at every node."""
    levels = [[0]]
    jhist, chist = [], []
    for t in range(0, Tmax + 1):
        cur = levels[t]
        h = [0, 0, 0]; ch = [0, 0, 0]
        nxt = []
        P3 = 3 ** t
        for mu in cur:
            j = jstar(sigma, t, mu)          # one modpow per node
            h[j] += 1
            canto = cantor_class(mu)
            if canto: ch[j] += 1
            for c in range(3):
                if c != j:
                    nxt.append(mu + c * P3)
        nxt.sort()
        jhist.append(h); chist.append(ch)
        levels.append(nxt)
    return levels, jhist, chist

# ---- member binary tree growth: level s = classes mod 3^s, cube quiet mod 3^(s+1) ----
def grow_M(sigma, Smax):
    """Theorem-A tree on the ROOT r (levels s = 1..Smax+1). Level 1 = [1] (forced r = 1 mod 3).
       Child step at level s>=1: digit s+1 of 4^sigma (r + c 3^s)^3 = (E + c) mod 3 with
       E = d_{s+1}(4^sigma r^3)  (cross terms sit at columns >= s+2)."""
    levels = [[1]]                            # level 1: r = 1 mod 3 (forced)
    for s in range(1, Smax + 1):
        P3 = 3 ** s
        nxt = []
        for r in levels[-1]:
            E = (((4 ** sigma) * (r ** 3)) // 3 ** (s + 1)) % 3
            jstarv = (2 - E) % 3
            for c in range(3):
                if c != jstarv:
                    nxt.append(r + c * P3)
        nxt.sort()
        levels.append(nxt)
    return levels

# ---- log4 lift (KD-01 machinery): nu with 4^nu = z mod 3^(T+1), needs z = 1 mod 3 ----
def log4_class(c, T):
    assert c % 3 == 1
    nu = 0
    for t in range(0, T):
        for j in range(3):
            if pow(4, nu + j * 3 ** t, 3 ** (t + 2)) == c % 3 ** (t + 2):
                nu += j * 3 ** t
                break
        else:
            raise AssertionError("lift failed at t=%d" % t)
    return nu

def trit(nu, t):
    return (nu // 3 ** t) % 3
