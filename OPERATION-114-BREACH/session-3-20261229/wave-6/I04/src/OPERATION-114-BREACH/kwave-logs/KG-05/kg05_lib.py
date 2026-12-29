#!/usr/bin/env python3
"""KG-05 shared library — K-WAVE, OPERATION 114.
Targets: (1) cascade law (corrected form, KE-07/KF-07) — independent re-verification
+ from-scratch proof (division-recursion machine + full solution table);
(2) the 16-KILL theorem (Z quiet >= 1 => 16Z not quiet), the neighbor-kill matrix,
the multiplier-lift (A-set) theory.
Big-int exact; no floating point in any load-bearing claim."""

# ---------------------------------------------------------------- ternary utils
def tri(X):
    """little-endian ternary digits (divmod-3 chain)."""
    if X == 0:
        return [0]
    d = []
    while X:
        X, r = divmod(X, 3)
        d.append(r)
    return d

def tri9(X):
    """SECOND extractor: base-9 chunks split into trits (independent method)."""
    if X == 0:
        return [0]
    d = []
    while X:
        X, r = divmod(X, 9)
        d.append(r % 3)
        d.append(r // 3)
    while len(d) > 1 and d[-1] == 0:
        d.pop()
    return d

def from_tri(d):
    """value of little-endian digit list."""
    v = 0
    for t in reversed(d):
        v = 3 * v + t
    return v

def quiet(X):
    return all(t <= 1 for t in tri(X))

def quiet9(X):
    return all(t <= 1 for t in tri9(X))

def first2(X):
    for i, t in enumerate(tri(X)):
        if t == 2:
            return i
    return -1

def first2_from_digits(d):
    for i, t in enumerate(d):
        if t == 2:
            return i
    return -1

def runs1(X):
    """maximal 1-runs of quiet X: [(start, length), ...] little-endian."""
    d = tri(X)
    out, i, n = [], 0, len(d)
    while i < n:
        if d[i] == 1:
            j = i
            while j < n and d[j] == 1:
                j += 1
            out.append((i, j - i))
            i = j
        else:
            i += 1
    return out

def isolated(X):
    return all(L == 1 for (_, L) in runs1(X))

def gaps_of(X):
    """positions of 1s (quiet X), and consecutive gaps."""
    d = tri(X)
    ps = [i for i, t in enumerate(d) if t == 1]
    g = [b - a for a, b in zip(ps, ps[1:])]
    return ps, g

# ------------------------------------------------- cascade machine (X = 4Y = Y+3Y)
# state (a, c) = (y_{k-1}, carry into column k); input x_k in {0,1} (X quiet).
# alpha: a+c <= x  -> y = x-a-c,  carry' = 0
# beta : a+c >  x  -> y = x+3-a-c, carry' = 1   (always carry 1: column sum = x+3 <= 4)
def casc_step(a, c, x):
    if a + c <= x:
        return (x - a - c, 0)
    return (x + 3 - a - c, 1)

def cascade_Y(xd):
    """xd = little-endian digits of QUIET X. Returns (ydigits, n_tail) of X/4 if 4|X
    (machine absorbs), else None (machine would loop: X not divisible by 4)."""
    a, c = 0, 0
    ys = []
    for x in xd:
        y, cn = casc_step(a, c, x)
        ys.append(y)
        a, c = y, cn
    n_tail = 0
    while (a, c) != (0, 0):
        y, cn = casc_step(a, c, 0)
        ys.append(y)
        a, c = y, cn
        n_tail += 1
        if n_tail > 8:            # loops (2,1)<->(0,1) or (1,1): never absorbs
            return None
    while len(ys) > 1 and ys[-1] == 0:
        ys.pop()
    return ys, n_tail

# reachable states of the cascade machine under quiet inputs, from (0,0):
CASC_STATES = [(0, 0), (1, 0), (2, 1), (0, 1), (1, 1)]
CASC_TABLE = {}   # (a,c) -> {x: (y, (a',c'))}
for _s in CASC_STATES:
    a, c = _s
    CASC_TABLE[_s] = {}
    for _x in (0, 1):
        _y, _n = casc_step(a, c, _x)
        CASC_TABLE[_s][_x] = (_y, _n)

# ------------------------------------------------- multiplier automaton (M*Z, Z quiet)
class MultAut:
    """Digit automaton of M*Z for QUIET Z (inputs z in {0,1}).
    State = (b, c): b = (z_{k-1},...,z_{k-r}) remembered inputs (m padded to len r+1),
    c = carry into column k, 0 <= c <= sumd//2.
    step(state, z) = None  <=>  output digit 2 (forbidden for quiet product)."""
    def __init__(self, M):
        self.M = M
        m = tri(M)
        if len(m) < 2:
            m = m + [0]           # pad so r >= 1 (state must remember last input)
        self.m = tuple(m)
        self.r = len(self.m) - 1
        self.sumd = sum(self.m)
        self.Cmax = self.sumd // 2
        self._start = ((0,) * self.r, 0)

    def start(self):
        return self._start

    def step(self, st, z):
        b, c = st
        m = self.m
        s = m[0] * z
        for i in range(1, self.r + 1):
            s += m[i] * b[i - 1]
        s += c
        d = s % 3
        if d > 1:
            return None
        c2 = s // 3
        assert c2 <= self.Cmax, "carry bound violated"
        nb = (z,) + b[: self.r - 1]
        return (nb, c2)

    def reach_table(self):
        """BFS over legal transitions. Returns (R, T): R = set of states,
        T = {state: {0: state|None, 1: state|None}}."""
        start = self._start
        R = {start}
        T = {}
        frontier = [start]
        while frontier:
            st = frontier.pop()
            if st in T:
                continue
            row = {}
            for z in (0, 1):
                s2 = self.step(st, z)
                row[z] = s2
                if s2 is not None and s2 not in R:
                    R.add(s2)
                    frontier.append(s2)
            T[st] = row
        return R, T

    def tailsafe(self, st, maxsteps=None):
        """True iff the z=0 tail from st emits only digits <= 1 and reaches the
        absorbing state ((0,)*r, 0).  False iff a 2 is emitted.  Never cycles
        quietly (the tail computes the ternary digits of a fixed finite value)."""
        absorb = ((0,) * self.r, 0)
        if maxsteps is None:
            maxsteps = 4 * (2 ** self.r) * (self.Cmax + 1) + 16
        seen = set()
        cur = st
        for _ in range(maxsteps):
            if cur == absorb:
                return True
            if cur in seen:
                raise RuntimeError("quiet cycle in 0-tail: impossible: bug")
            seen.add(cur)
            nxt = self.step(cur, 0)
            if nxt is None:
                return False
            cur = nxt
        raise RuntimeError("0-tail did not resolve: bug")

    def accepted_top_states(self, R=None, T=None):
        """states in R reachable as TOP (last input z=1, i.e. b[0]==1) whose
        0-tail is quiet: acceptance set of the language {Z quiet>=1: MZ quiet}."""
        if R is None:
            R, T = self.reach_table()
        return {s for s in R if s[0][0] == 1 and self.tailsafe(s)}

    def language_empty(self):
        R, T = self.reach_table()
        acc = self.accepted_top_states(R, T)
        return len(acc) == 0, len(R), acc

    def count_lang(self, tmax, R=None, T=None, acc=None):
        """#{quiet Z: 1 <= Z < 3^tmax, MZ quiet} via DFA path counting."""
        if R is None:
            R, T = self.reach_table()
        if acc is None:
            acc = self.accepted_top_states(R, T)
        dist = {self._start: 1}
        total = 0
        for _length in range(1, tmax + 1):
            nd = {}
            for st, cnt in dist.items():
                row = T[st]
                if row[1] is not None and row[1] in acc:
                    total += cnt        # word of this length ending in digit 1 (top)
                for z in (0, 1):
                    s2 = row[z]
                    if s2 is not None:
                        nd[s2] = nd.get(s2, 0) + cnt
            dist = nd
        return total

    def witness(self, R=None, T=None, acc=None):
        """shortest accepted word (little-endian digits) or None."""
        if R is None:
            R, T = self.reach_table()
        if acc is None:
            acc = self.accepted_top_states(R, T)
        if not acc:
            return None
        # BFS from start; track predecessor
        from collections import deque
        start = self._start
        prev = {start: None}
        q = deque([start])
        goal = None
        while q:
            st = q.popleft()
            row = T[st]
            if row[1] is not None and row[1] in acc:
                goal = (st, 1)
                break
            for z in (0, 1):
                s2 = row[z]
                if s2 is not None and s2 not in prev:
                    prev[s2] = (st, z)
                    q.append(s2)
            if st not in prev:      # unreachable branch safety
                prev[st] = prev.get(st)
        if goal is None:
            return None
        # reconstruct: path start->goal_state with final edge z=1
        st, z = goal
        word = [z]
        cur = st
        while prev[cur] is not None:
            p, pz = prev[cur]
            word.append(pz)
            cur = p
        word.reverse()
        return word

# ------------------------------------------------- candidate DFAs (language shapes)
class CandDFA:
    """Minimal-shape candidate DFA over quiet digit strings. Interface matches
    MultAut: start(), step(st, z) -> st' or None (dead), accept(st) -> bool."""
    pass

class DFAAll(CandDFA):
    """all quiet Z >= 1 (canonical words ending in 1)."""
    def start(self):
        return 0
    def step(self, st, z):
        return z
    def accept(self, st):
        return st == 1

class DFAIso(CandDFA):
    """isolated: no two adjacent 1s."""
    def start(self):
        return 0
    def step(self, st, z):
        if st == 1 and z == 1:
            return None
        return z
    def accept(self, st):
        return st == 1

class DFAGap(CandDFA):
    """1s pairwise >= G apart (G >= 2)."""
    def __init__(self, G):
        self.G = G
    def start(self):
        return self.G          # count of zeros since last 1, capped at G
    def step(self, st, z):
        if z == 1:
            if st >= self.G:
                return 0
            return None
        return min(st + 1, self.G)
    def accept(self, st):
        return st == 0         # last digit was a 1 (canonical top)

class DFAPairs(CandDFA):
    """1s in adjacent pairs (g, g+1), pairs separated by >= S zeros."""
    PRE, OPEN = 0, 1           # PRE: no pair yet; OPEN: just read 1st '1' of a pair
    def __init__(self, S):
        self.S = S
    def start(self):
        return self.PRE
    def step(self, st, z):
        if st == self.PRE:
            return self.OPEN if z == 1 else self.PRE
        if st == self.OPEN:
            if z == 1:
                return 0                     # pair complete, 0 zeros since
            return None
        # st = c in [0, S]: zeros since last completed pair
        if z == 1:
            return self.OPEN if st >= self.S else None
        return min(st + 1, self.S)
    def accept(self, st):
        return st == 0         # just completed a pair (top digit is a pair end)

def dfa_equiv(A, B, cap=2_000_000):
    """Language equivalence of two DFAs over {0,1} (DEAD absorbing, accept(DEAD)=F).
    Returns (True, None) or (False, counterexample word).  Complete for ALL words."""
    DEAD = "\x00"
    def stA(a, z):
        if a == DEAD:
            return DEAD
        return A.step(a, z)
    def stB(b, z):
        if b == DEAD:
            return DEAD
        return B.step(b, z)
    def accA(a):
        return False if a == DEAD else A.accept(a)
    def accB(b):
        return False if b == DEAD else B.accept(b)
    start = (A.start(), B.start())
    if accA(start[0]) != accB(start[1]):      # only matters for empty word
        return False, []
    seen = {start}
    stack = [start]
    prev = {start: None}
    while stack:
        (a, b) = stack.pop()
        if accA(a) != accB(b):
            w = []
            cur = (a, b)
            while prev[cur] is not None:
                p, z = prev[cur]
                w.append(z)
                cur = p
            w.reverse()
            return False, w
        for z in (0, 1):
            n = (stA(a, z), stB(b, z))
            if n not in seen:
                seen.add(n)
                prev[n] = ((a, b), z)
                stack.append(n)
                if len(seen) > cap:
                    raise RuntimeError("product too large")
    return True, None

class AutDFA:
    """wrap a MultAut (with reach table) as a DFA for equivalence checks."""
    def __init__(self, aut, R=None, T=None, acc=None):
        self.aut = aut
        if R is None:
            R, T = aut.reach_table()
            acc = aut.accepted_top_states(R, T)
        self.T = T
        self.acc = acc
    def start(self):
        return self.aut.start()
    def step(self, st, z):
        return self.T[st][z]        # None = dead
    def accept(self, st):
        return st in self.acc

# ------------------------------------------------- misc
def fib(n):
    a, b = 1, 1
    for _ in range(n - 1):
        a, b = b, a + b
    return a

def ka09f_counts(t):
    """(N4 incl 0, NE incl 0): quiet X < 3^t with 4|X; all-even runs (KA-09-F)."""
    N4 = 2 ** (t - 2) + 2 ** (t // 2 - 1)
    NE = fib(t + 1)
    return N4, NE
