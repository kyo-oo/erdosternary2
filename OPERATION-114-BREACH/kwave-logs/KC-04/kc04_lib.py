# KC-04 shared lib: the 871070230939 falsifier family anatomy.
# Conventions (stated once, used everywhere):
#   * digits are LITTLE-ENDIAN lists: d[p] = (X // 3^p) % 3, p=0 = units.
#   * span(X) = number of trits of X (X >= 1); top(X) = span-1 = highest column.
#   * A-13's log "span(4n^3)=76" is the TOP INDEX; KC-02/03's "M" is the TRIT COUNT.
#     Both conventions reconciled here: M = span = top+1, threshold T = M+1 = top+2.

POW3 = [1]
while len(POW3) < 1500:
    POW3.append(POW3[-1] * 3)

N = 871070230939  # the F1 primitive non-quiet core


def ter_le(X):
    """Little-endian ternary digits, extractor 1 (repeated %,//)."""
    d = []
    while X:
        d.append(X % 3)
        X //= 3
    return d


def ter_le2(X):
    """Little-endian ternary digits, extractor 2 (power table). Independent loop."""
    if X == 0:
        return []
    s = 0
    while POW3[s + 1] <= X:
        s += 1
    return [(X // POW3[p]) % 3 for p in range(s + 1)]


def be_str(X):
    return ''.join(str(t) for t in reversed(ter_le(X)))


def quiet1(X):
    return all(t <= 1 for t in ter_le(X))


def quiet2(X):
    """Second quiet check: direct column scan, no digit-list materialization."""
    if X == 0:
        return True
    p = 0
    while POW3[p] <= X:
        if (X // POW3[p]) % 3 == 2:
            return False
        p += 1
    return True


def digit(X, p):
    return (X // POW3[p]) % 3


def first2(X):
    for p, t in enumerate(ter_le(X)):
        if t == 2:
            return p
    return None


def supp2(X):
    return [p for p, t in enumerate(ter_le(X)) if t == 2]


def span1(X):
    return len(ter_le(X))


def span2(X):
    """Second span method: power comparison."""
    if X == 0:
        return 0
    s = 0
    while POW3[s + 1] <= X:
        s += 1
    return s + 1


def top(X):
    return span1(X) - 1


def tile(block, offsets, extra=4):
    """Independent digit construction: place copies of a digit array at the given
    column offsets and ripple-normalize. Never computes any cube.
    Returns the little-endian digit list of the sum."""
    L = max(offsets) + len(block) + extra
    arr = [0] * L
    for off in offsets:
        for i, b in enumerate(block):
            arr[off + i] += b
    carry = 0
    for c in range(L):
        s = arr[c] + carry
        arr[c] = s % 3
        carry = s // 3
    assert carry == 0 or carry < 3, "carry overflow in tile"
    while carry:
        arr.append(carry % 3)
        carry //= 3
    while arr and arr[-1] == 0:
        arr.pop()
    return arr


def window_machine(c, mult, tmax_col):
    """Window machine on core c with cube multiplier mult (F0: 1, F1: 4).
    Splits c = c0 + 3^p*w at p = first2(c); returns the four term coefficients
    and the full absorption (ripple) table for columns 0..tmax_col.
    Table row: (col, a, b, t3, u, cin, sum, digit, cout)."""
    p = first2(c)
    c0 = c % POW3[p]
    w = (c - c0) // POW3[p]
    A = mult * c0 ** 3          # shift 0
    B = mult * c0 * c0 * w      # shift p+1   (seed carrier)
    C = mult * c0 * w * w       # shift 2p+1
    D = mult * w ** 3           # shift 3p
    rows = []
    carry = 0
    for col in range(tmax_col + 1):
        a = digit(A, col) if col < span1(A) else 0
        b = digit(B, col - (p + 1)) if col >= p + 1 else 0
        t3 = digit(C, col - (2 * p + 1)) if col >= 2 * p + 1 else 0
        u = digit(D, col - (3 * p)) if col >= 3 * p else 0
        s = a + b + t3 + u + carry
        rows.append((col, a, b, t3, u, carry, s, s % 3, s // 3))
        carry = s // 3
    return dict(p=p, c0=c0, w=w, A=A, B=B, C=C, D=D, rows=rows)


def theoremA_path(n, tmax):
    """Theorem A (KA-01, banked) applied to n as an infinite survivor path.
    For t = 1..tmax: r = n mod 3^t. Children r + j*3^t.
      (i) 4r^3 mod 3^t quiet (parent is a survivor at level t);
      (ii) digit_t+1(4(r+j*3^t)^3) == (D + 4r^2*j) mod 3, D = digit_t+1(4r^3);
      (iii) exactly one child has digit 2 at column t+1 (dies);
      (iv) n's own digit at column t is NOT the killed child j* = (2-D) mod 3.
    Returns (counts, failures)."""
    cnt = dict(quiet=0, childlaw=0, onedies=0, dodge=0)
    fail = []
    for t in range(1, tmax + 1):
        P = POW3[t]
        r = n % P
        X = 4 * r ** 3
        bad = [p for p in range(t) if digit(X, p) == 2]
        if bad:
            fail.append(('parent-not-quiet', t, bad[:4]))
        else:
            cnt['quiet'] += 1
        D = digit(X, t + 1)
        coef = (4 * r * r) % 3
        dn = digit(n, t) if t < span1(n) else 0
        jstar = (2 - D) % 3
        dies = 0
        for j in (0, 1, 2):
            child = r + j * P
            dchild = digit(4 * child ** 3, t + 1)
            if dchild != (D + coef * j) % 3:
                fail.append(('childlaw', t, j, dchild, (D + coef * j) % 3))
            else:
                cnt['childlaw'] += 1
            if dchild == 2:
                dies += 1
        if dies != 1:
            fail.append(('not-exactly-one-dies', t, dies))
        else:
            cnt['onedies'] += 1
        if dn == jstar:
            fail.append(('path-hit-killed-child', t, dn, jstar))
        else:
            cnt['dodge'] += 1
    return cnt, fail
