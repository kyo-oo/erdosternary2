# a13_lib.py — ternary core for A-13 (Generation Theorem kill seat)
# Conventions: digits listed LOW -> HIGH. quiet(X) := all ternary digits of X in {0,1}.
# All arithmetic exact (Python bigint). No floats anywhere.

def digs(x):
    """Ternary digits of x, low -> high. digs(0) == []."""
    d = []
    while x:
        d.append(x % 3)
        x //= 3
    return d

def tdigit(x, q):
    """q-th ternary digit of x."""
    return (x // 3**q) % 3

def quiet(x):
    return all(t < 2 for t in digs(x))

def first2(x):
    """Lowest position q with digit 2, or None if quiet."""
    q = 0
    while x:
        if x % 3 == 2:
            return q
        x //= 3
        q += 1
    return None

def supp2(x):
    """All positions holding digit 2."""
    out = []
    q = 0
    while x:
        if x % 3 == 2:
            out.append(q)
        x //= 3
        q += 1
    return out

def span(x):
    """Position of top digit (x>0); span(0) = -1."""
    return len(digs(x)) - 1

def adj_ones(x):
    """Positions q>=1 with digit_{q-1}=digit_q=1 (adjacent-1 pairs (q-1,q))."""
    d = digs(x)
    return [q for q in range(1, len(d)) if d[q] == 1 and d[q-1] == 1]

def tri(x):
    """Ternary string, high -> low."""
    if x == 0:
        return "0"
    return "".join(str(t) for t in reversed(digs(x)))

# ---- LEMMA Q machinery: 4x = x + 3x digitwise for quiet x (carry-free) ----

def lemmaQ_sum(x):
    """Digitwise sum d_q + d_{q-1} (no carries) as a number; only meaningful when x quiet."""
    d = digs(x) + [0]
    s = 0
    for q in range(1, len(d)):
        s += (d[q] + d[q-1]) * 3**q
    s += d[0]  # column 0: x_0 alone
    return s

# ---- CARRY AUTOMATON for y = x + 3x = 4x (general x) ----
# State = incoming carry c in {0,1} at column q; column sum s = x_q + x_{q-1} + c.
# Allowed s in {0,1,3,4} (digit s%3 in {0,1}); outgoing carry = 1 if s>=3 else 0.
# Transition table over (a,b) = (x_{q-1}, x_q):
#   c=0: (0,0)->(d0,c0) (0,1)->(d1,c0) (1,0)->(d1,c0) (1,2)->(d0,c1) (2,1)->(d0,c1) (2,2)->(d1,c1)
#        FORBIDDEN: (0,2),(1,1),(2,0)
#   c=1: (0,0)->(d1,c0) (0,2)->(d0,c1) (1,1)->(d0,c1) (1,2)->(d1,c1) (2,0)->(d0,c1) (2,1)->(d1,c1)
#        FORBIDDEN: (0,1),(1,0),(2,2)

AUTOM_C0_OK = {(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)}
AUTOM_C1_OK = {(0,0),(0,2),(1,1),(1,2),(2,0),(2,1)}

def automaton_quiet4(x):
    """Is 4x quiet, decided purely by the carry automaton on the digit string of x."""
    d = digs(x) + [0, 0]  # pad: x_{-1} treated via column 0 rule, and top zeros
    if d[0] == 2:        # column 0 sum = x_0 = 2 -> dead
        return False
    c = 0
    q = 1
    while q < len(d) - 1 or c:                 # run until past top AND carry dead
        a, b = d[q-1], d[q]
        if c == 0:
            ok = (a, b) in AUTOM_C0_OK
        else:
            ok = (a, b) in AUTOM_C1_OK
        if not ok:
            return False
        s = a + b + c
        c = 1 if s >= 3 else 0
        q += 1
    return True
