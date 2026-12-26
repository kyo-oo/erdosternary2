#!/usr/bin/env python3
# KA-07 CENSUS: every F0/F1 member whose block has span <= 27
#   F0: n <= 19682  (n^3 < 3^27), member iff n^3 quiet
#   F1: n <= 12393  (4n^3 < 3^27), member iff 4n^3 quiet
# For every member: block B, s = span(B), T = first clean j (scan 1..s+1).
# Law under test: T = s+1 for every 3-FREE member (b_0 = 1); for 3-divisible
# members (b_0 = 0) T is governed by the 3^a-shifted core member.
# Also prune cores (member not = m*(3^j+1) with m a member) and report T per core.

def tdigs(X):
    if X == 0:
        return [0]
    ds = []
    while X:
        ds.append(X % 3)
        X //= 3
    return ds

def quiet(X):
    return all(d <= 1 for d in tdigs(X))

def T_of(B, s):
    for j in range(1, s + 2):
        if quiet(B * (3**j + 1)**3):
            return j
    return None

def census(kind, NMAX):
    memb = []
    for n in range(1, NMAX + 1):
        B = n**3 if kind == 'F0' else 4 * n**3
        if quiet(B):
            memb.append(n)
    mset = set(memb)
    cores = []
    for n in memb:
        is_core = True
        j = 1
        while 3**j + 1 <= n:
            d = 3**j + 1
            if n % d == 0 and (n // d) in mset:
                is_core = False
                break
            j += 1
        if is_core:
            cores.append(n)
    return memb, cores

for kind, NMAX in (('F0', 19682), ('F1', 12393)):
    memb, cores = census(kind, NMAX)
    print("=== %s: members with block-span <= 27 (n <= %d): %d members, %d cores ==="
          % (kind, NMAX, len(memb), len(cores)))
    # T for every member
    ok3free = exc3free = okmask = 0
    exceptions = []
    for n in memb:
        B = n**3 if kind == 'F0' else 4 * n**3
        bB = tdigs(B)
        s = len(bB)
        T = T_of(B, s)
        assert T is not None, ("no clean j?!", n)   # theorem Part i
        if n % 3 == 0:
            # 3-divisible: T must equal T of the 3^a-free part (shift invariance)
            m = n
            while m % 3 == 0:
                m //= 3
            Bm = m**3 if kind == 'F0' else 4 * m**3
            Tm = T_of(Bm, len(tdigs(Bm)))
            if T == Tm:
                okmask += 1
            else:
                exceptions.append((n, s, T, 'shift-invariance FAIL', Tm))
        else:
            if T == s + 1:
                ok3free += 1
            else:
                exc3free += 1
                b0, b1 = bB[0], bB[1]
                exceptions.append((n, s, T, 'T != s+1 (3-free)', 'b0=%d b1=%d' % (b0, b1)))
    print("3-free members: %d with T = s+1 exactly; %d exceptions" % (ok3free, exc3free))
    print("3-divisible members: %d with T = T(3-free part) [shift invariance]; %d failures"
          % (okmask, len([e for e in exceptions if 'shift' in str(e[3])])))
    if exceptions:
        for e in exceptions:
            print("   EXCEPTION:", e)
    # cores table
    print("cores (%s, n <= %d):" % (kind, NMAX))
    for n in cores:
        B = n**3 if kind == 'F0' else 4 * n**3
        bB = tdigs(B)
        s = len(bB)
        T = T_of(B, s)
        tag = "" if (n % 3 != 0 and T == s + 1) else "  <-- see above"
        print("   core n=%7d  s=%3d  T=%3d  quiet(n)=%s  3-free=%s%s"
              % (n, s, T, quiet(n), n % 3 != 0, tag))
    print()
