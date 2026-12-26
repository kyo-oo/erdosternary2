# KD-02 lib: the exponent-tree engine (cycle side) for the tiling-vs-collision analysis.
# Objects: exponent v (the hypothetical primitive is n = 4^v, face exponent 3v+eps).
#   Q  : digit t+1 of 4^v            in {0,1}  (root quietness;   determined by v mod 3^(t+1))
#   C1 : digit t+2 of 4^(3v+1)       in {0,1}  (F1 face 4n^3 = 4^(3v+1))
#   C0 : digit t+2 of 64^v = 4^(3v)  in {0,1}  (F0 face n^3     = 4^(3v))
# Level t = knowledge of v mod 3^t.  At level t the fully determined objects are
#   digits 0..t of 4^v  and  digits 0..t+1 of 4^(3v+eps).
# (ord_{3^k}(4) = 3^(k-1) by LTE v3(4^n-1)=1+v3(n).)
# Every claim big-int exact.  Run: /home/z/.venv/bin/python3

def P3(k):
    return 3 ** k

def dig_pow4(e, i):
    """digit i of 4^e."""
    return (pow(4, e, P3(i + 1)) // P3(i)) % 3

def quiet_mod(X, k):
    """all digits 0..k-1 of X (only X mod 3^k matters) in {0,1}?"""
    for i in range(k):
        if (X // P3(i)) % 3 == 2:
            return False
    return True

def first2_pow4(e, cap=400):
    """first i with digit i of 4^e == 2 (cap digits scanned); None if quiet within cap."""
    M = 1
    for i in range(cap):
        M *= 3
        if ((pow(4, e, M) // (M // 3)) % 3) == 2:
            return i
    return None

class TN:
    __slots__ = ('v', 'X', 'Y', 'Z', 'q', 'c1', 'c0')
    # X = 4^v mod 3^(t+2); Y = 4^(3v+1) mod 3^(t+3); Z = 64^v mod 3^(t+3)  (node at level t)
    # q/c1/c0 = the constraint digit that admitted this node (digit t-1 of 4^v / digit t of cube, resp.)
    #           (None at level 0)

def make_node(v, t):
    nd = TN()
    nd.v = v
    nd.X = pow(4, v, P3(t + 2))
    nd.Y = pow(4, 3 * v + 1, P3(t + 3))
    nd.Z = pow(64, v, P3(t + 3))
    nd.q = nd.c1 = nd.c0 = None
    return nd

def children(nd, t):
    """children v+j*3^t (j=0,1,2) as level-(t+1) nodes with their three constraint digits:
       q  = digit t+1 of 4^v', c1 = digit t+2 of 4^(3v'+1), c0 = digit t+2 of 64^v'.
       AFFINE LAW (proved, verified): each of q, c1, c0 takes each value in {0,1,2}
       exactly once across j."""
    out = []
    step = P3(t)
    M3 = P3(t + 3)          # for X (child at level t+1: X mod 3^(t+3))
    M4 = P3(t + 4)          # for Y, Z
    d_q = P3(t + 1)
    d_c = P3(t + 2)
    for j in (0, 1, 2):
        v = nd.v + j * step
        X = pow(4, v, M3)
        Y = pow(4, 3 * v + 1, M4)
        Z = pow(64, v, M4)
        ch = TN(); ch.v = v; ch.X = X; ch.Y = Y; ch.Z = Z
        ch.q = (X // d_q) % 3
        ch.c1 = (Y // d_c) % 3
        ch.c0 = (Z // d_c) % 3
        out.append(ch)
    return out

def run_joint(T_max, face):
    """Joint tree J_face = Q ^ C_face. Returns dict:
       counts[t], branch[t] = (n2, n1) [#nodes with 2 resp. 1 joint-surviving children],
       pairs[t] = 3x3 hist of (jQ, jC) killed-child indices,
       sets[t] = sorted survivor list (kept while <= 400k entries),
       plus 'same' and 'diff' totals."""
    ckey = 'c1' if face == 1 else 'c0'
    counts = [0] * (T_max + 1)
    branch = {}
    pairs = {}
    sets = {}
    same = diff = 0
    cur = [make_node(0, 0)]
    counts[0] = 1
    sets[0] = [0]
    for t in range(0, T_max):
        newn = []
        n2 = n1 = 0
        hist = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
        for nd in cur:
            kids = children(nd, t)
            jQ = [j for j in range(3) if kids[j].q == 2]
            jC = [j for j in range(3) if getattr(kids[j], ckey) == 2]
            assert len(jQ) == 1 and len(jC) == 1, ("affine-law failure", t, nd.v)
            jQ, jC = jQ[0], jC[0]
            hist[jQ][jC] += 1
            if jQ == jC:
                same += 1
            else:
                diff += 1
            surv = [kids[j] for j in range(3) if j != jQ and j != jC]
            if len(surv) == 2:
                n2 += 1
            else:
                n1 += 1
            newn.extend(surv)
        cur = newn
        counts[t + 1] = len(cur)
        branch[t + 1] = (n2, n1)
        pairs[t + 1] = hist
        if len(cur) <= 400000:
            sets[t + 1] = sorted(nd.v for nd in cur)
    return {'counts': counts, 'branch': branch, 'pairs': pairs, 'sets': sets,
            'same': same, 'diff': diff, 'face': face}

def run_single(T_max, which):
    """Single-constraint tree. which in {'Q','C1','C0'}."""
    attr = {'Q': 'q', 'C1': 'c1', 'C0': 'c0'}[which]
    counts = [0] * (T_max + 1)
    cur = [make_node(0, 0)]
    counts[0] = 1
    for t in range(0, T_max):
        cur = [ch for nd in cur for ch in children(nd, t)
               if getattr(ch, attr) != 2]
        counts[t + 1] = len(cur)
    return counts

def bottleneck(Jset_nodes, t, face):
    """From joint nodes at level t (= p-1), take each node's FIRST2-child
       (unique child with q==2) and test the face constraint digit at the seed column.
       Returns list of surviving classes v mod 3^(t+1) (= scale p = t+1)."""
    ckey = 'c1' if face == 1 else 'c0'
    out = []
    for nd in Jset_nodes:
        kids = children(nd, t)
        jstar = [j for j in range(3) if kids[j].q == 2]
        assert len(jstar) == 1
        ch = kids[jstar[0]]
        if getattr(ch, ckey) != 2:
            out.append(ch.v)
    return sorted(out)
