# KD-08 shared lib -- K-WAVE unified kill assembly
# Exact big-int only. Two digit methods everywhere:
#   A: divmod chain;  B: modular d_p(X) = (X mod 3^(p+1)) // 3^p
def digits3(X):                     # little-endian divmod chain
    d = []
    while X:
        d.append(X % 3); X //= 3
    return d

def dpow(p, e):                     # d_p(4^e) without expansion
    m = 3 ** (p + 1)
    return (pow(4, e, m) // (3 ** p)) % 3

def quiet(X):
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True

def quiet_pow(e, P):                 # 4^e quiet mod 3^P ?
    m = 3 ** P
    x = pow(4, e, m)
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

def first2(X):
    p = 0
    while X:
        r = X % 3
        if r == 2: return p
        X //= 3; p += 1
    return None                     # quiet

def first2_pow(e, cap=64):          # first2(4^e), cap = search depth
    for p in range(cap):
        if dpow(p, e) == 2: return p
    return None

def runs_of(ds):                    # maximal 1-runs (little-endian digit list) -> [(start,end)]
    rs, i, n = [], 0, len(ds)
    while i < n:
        if ds[i] == 1:
            j = i
            while j + 1 < n and ds[j + 1] == 1: j += 1
            rs.append((i, j)); i = j + 1
        else:
            i += 1
    return rs

def divide4_machine(ds):            # cascade machine: digits of X/4 from X's digits
    # state (yprev, c); solves x_k = y_k + y_{k-1} + c_k (mod 3) bottom-up
    ys, yprev, c = [], 0, 0
    for k in range(len(ds) + 4):    # run past top to close
        xk = ds[k] if k < len(ds) else 0
        if yprev + c <= xk:
            yk = xk - yprev - c; cn = 0
        else:
            yk = xk + 3 - yprev - c; cn = 1
        ys.append(yk); yprev, c = yk, cn
        if k >= len(ds) and yprev == 0 and c == 0:
            break
    return ys

def first_odd_run(ds):
    for (s, e) in runs_of(ds):
        if (e - s + 1) % 2 == 1: return (s, e)
    return None
