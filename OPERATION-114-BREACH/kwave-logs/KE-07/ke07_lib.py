# ke07_lib.py — KE-07 (SECOND-ENGINE CERTIFIER) independent library.
# Written from scratch, structured differently from the audited seats' code:
#  - two structurally different trit extractors (divmod-3 chain vs base-9 chunk scan)
#    with equality asserted on every evaluation that matters;
#  - power-digit weapon d_p(4^K) via modular pow (the brief's formula), used for the
#    early-exit scans; exact big-int escalation with 3^26-chunk conversion for the
#    rare survivors;
#  - no floats anywhere near a load-bearing decision (spans/digits by exact integer
#    comparisons only).

POW3 = [1]
for _ in range(420):
    POW3.append(POW3[-1] * 3)


def tritsA(n):
    """Method A: classic divmod-by-3 chain. Little-endian digit list."""
    if n == 0:
        return [0]
    ds = []
    while n:
        n, r = divmod(n, 3)
        ds.append(r)
    return ds


def tritsB(n):
    """Method B (different structure): base-9 chunks, each chunk -> 2 trits."""
    if n == 0:
        return [0]
    ds = []
    while n:
        n, c = divmod(n, 9)
        ds.append(c % 3)
        ds.append(c // 3)
    while len(ds) > 1 and ds[-1] == 0:
        ds.pop()
    return ds


def quietA(n):
    return all(d <= 1 for d in tritsA(n))


def quietB(n):
    return all(d <= 1 for d in tritsB(n))


def quiet2(n):
    """Quietness decided by two independent extractors, asserted equal."""
    qa, qb = quietA(n), quietB(n)
    assert qa == qb, (n, qa, qb)
    return qa


def first2A(n):
    ds = tritsA(n)
    for p, d in enumerate(ds):
        if d == 2:
            return p
    return None


def powdig(p, K):
    """d_p(4^K) exactly, via the brief's modular weapon."""
    m = POW3[p + 1]
    return (pow(4, K, m) // POW3[p]) % 3


# --- exact big-int digit machinery for escalation (chunked base 3^26) ---
CHUNK = 3 ** 26


def _chunk_trits(c):
    ds = []
    for _ in range(26):
        c, r = divmod(c, 3)
        ds.append(r)
    assert c == 0
    return ds


def digits_exact(N):
    """Full little-endian trit list of big N via 3^26-chunk conversion."""
    if N == 0:
        return [0]
    out = []
    while N:
        N, c = divmod(N, CHUNK)
        out.extend(_chunk_trits(c))
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def face_kill(K, cap=64):
    """Exact status of 4^K: returns (q, kind), kind in {'DEAD','QUIET'},
    q = first-2 column (None for QUIET). Early modular scan up to `cap` columns;
    if nothing found, EXACT full-span big-int escalation (never truncated).
    QUIET verdicts additionally confirmed by both extractors."""
    for p in range(cap):
        if powdig(p, K) == 2:
            return p, "DEAD"
    ds = digits_exact(4 ** K)
    for p, d in enumerate(ds):
        if d == 2:
            return p, "DEAD"
    assert quietA(4 ** K) is True and quietB(4 ** K) is True
    return None, "QUIET"


def log_open(path):
    f = open(path, "w")

    def out(*a):
        s = " ".join(str(x) for x in a)
        print(s, flush=True)
        print(s, file=f, flush=True)

    return out, f
