# KG-12 independent certification library (K-WAVE OPERATION 114, third engine).
# Written from scratch: no seat code imported. All arithmetic exact big-int.
# Structure deliberately different from the audited seats (chunked digit
# conversion; adaptive-cap modular digit weapon; tally-assembly quiet checker).

def digits_le(x):
    """Little-endian ternary digit list of x >= 0 (empty for 0)."""
    ds = []
    while x:
        x, r = divmod(x, 3)
        ds.append(r)
    return ds

def quiet_by_chain(x):
    """Method A: divmod-by-3 chain."""
    if x == 0:
        return True
    while x:
        x, r = divmod(x, 3)
        if r > 1:
            return False
    return True

def quiet_by_chunk(x):
    """Method B: base-9 chunk scan (shares no code path with the /3 chain).
    A base-9 digit p encodes the ternary pair (p//3, p%3); quiet pair values
    are (0,0),(0,1),(1,0),(1,1) i.e. p in {0,1,3,4}."""
    if x == 0:
        return True
    CH = 3 ** 18
    while x:
        x, o = divmod(x, CH)
        while o:
            o, p = divmod(o, 9)
            if p in (2, 5, 6, 7, 8):  # pair contains a ternary 2
                return False
    return True

def first2_by_chain(x, cap=None):
    """First ternary digit-2 position (little-endian), or None if quiet.
    cap: stop after cap+1 digits (return 'CAP' sentinel if nothing found)."""
    p = 0
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return p
        p += 1
        if cap is not None and p > cap:
            return 'CAP'
    return None

def digits_full(x):
    """Full little-endian digit list via 3^18-chunk conversion (fast for big x)."""
    ds = []
    if x == 0:
        return []
    CH = 3 ** 18
    while x:
        x, o = divmod(x, CH)
        for _ in range(18):
            o, r = divmod(o, 3)
            ds.append(r)
    while ds and ds[-1] == 0:
        ds.pop()
    return ds

def span_of(x):
    """Number of ternary digits of x >= 1."""
    s = 0
    while x:
        x //= 3
        s += 1
    return s

def pow_digit(k, p):
    """d_p(4^k) via the brief's modular weapon: pow(4,k,3^(p+1))//3^p % 3."""
    m = 3 ** (p + 1)
    return (pow(4, k, m) // (3 ** p)) % 3

def first2_pow4(k, cap=70):
    """First digit-2 column of 4^k via modular weapon, adaptive cap.
    Returns int (first 2 column) or None if no 2 within cap+1 columns."""
    m = 3 ** (cap + 1)
    x = pow(4, k, m)
    p = 0
    t = 1  # 3^p
    while p <= cap:
        r = (x // t) % 3
        if r == 2:
            return p
        p += 1
        t *= 3
    return None

def is_quiet_pow4_exact(m_exp):
    """Exact quietness of 4^m_exp by full big-int extraction (chunk method)."""
    return quiet_by_chunk(4 ** m_exp)

def quiet_mod(x, t):
    """quiet(x) restricted to digits 0..t-1  (x given mod 3^t is enough)."""
    for p in range(t):
        if (x // (3 ** p)) % 3 == 2:
            return False
    return True

def quiet_mod_fast(x, t):
    """Same, divmod chain with early exit."""
    p = 0
    while p < t:
        x, r = divmod(x, 3)
        if r == 2:
            return False
        p += 1
    return True

def max_runs(digits):
    """Maximal 1-runs of a little-endian digit list -> list of (start, length)."""
    runs = []
    i = 0
    n = len(digits)
    while i < n:
        if digits[i] == 1:
            j = i
            while j < n and digits[j] == 1:
                j += 1
            runs.append((i, j - i))
            i = j
        else:
            i += 1
    return runs

def tally_quiet_check(base_digits, offsets):
    """KA-06 C1 digit recurrence: quietness of sum of copies of a quiet block
    (given as little-endian digit list) at the given column offsets.
    Returns (is_quiet, positions_of_2). Independent of any division."""
    M = len(base_digits)
    top = max(offsets) + M
    twos = []
    carry = 0
    for i in range(top):
        s = 0
        for o in offsets:
            j = i - o
            if 0 <= j < M:
                s += base_digits[j]
        t = s + carry
        d = t % 3
        if d == 2:
            twos.append(i)
        carry = t // 3
    # after the last column, remaining carry must be 0 for exactness
    assert carry == 0, "tally machine carry leftover (should not happen: blocks sum < 3^top)"
    return (len(twos) == 0), twos

class Logger:
    def __init__(self, path):
        self.f = open(path, 'w')
    def __call__(self, s=''):
        print(s)
        self.f.write(str(s) + '\n')
        self.f.flush()
    def close(self):
        self.f.close()
