#!/usr/bin/env python3
"""target (2) exact check: determinant of a cell and its cardinal mirror image.
(1) the repository's signed mirror cell (PB `pbMirrorCell`): (C,d) -> ((3 - C % 3) % 3, (C+4d) % 3);
(2) EVERY lift of the cardinal mirror to the six active cells (CREATE <-> DESTROY bijections x
    SURVIVE identity/swap): is det in {0} for SURVIVE and {-1,1} for CREATE/DESTROY?
"""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ph_lib import det, out, ev, mass

cells = [(C, D) for C in range(4) for D in range(3)]
create = [u for u in cells if ev(*u) == 'C']
destroy = [u for u in cells if ev(*u) == 'D']
survive = [u for u in cells if ev(*u) == 'S']
print('CREATE', create, 'DESTROY', destroy, 'SURVIVE', survive)

print('--- (1) repository signed mirror cell (PB): det(cell, mirror cell)')
for u in cells:
    m = ((3 - u[0] % 3) % 3, out(*u))
    print('  %s mass %2d %s  mirror %s mass %2d %s   det %3d' % (u, mass(*u), ev(*u), m, mass(*m), ev(*m), det(u, m)))

print('--- (2) all lifts of the cardinal mirror to active cells: (det at CREATE cells, det at DESTROY, det at SURVIVE)')
ok = 0
for perm in itertools.permutations(destroy):
    for sfix in (0, 1):
        M = dict(zip(create, perm))
        M.update({v: k for k, v in zip(create, perm)})
        if sfix == 0:
            M.update({u: u for u in survive})
        else:
            M.update({survive[0]: survive[1], survive[1]: survive[0]})
        dets = {u: det(u, M[u]) for u in M}
        good = all(dets[u] == 0 for u in survive) and all(abs(dets[u]) == 1 for u in create + destroy)
        ok += good
        print('  C->D %s  SURVIVE %s : dets %s %s' % (perm, 'id' if sfix == 0 else 'swap',
              {u: dets[u] for u in sorted(dets)}, 'OK' if good else 'fails'))
print('lifts satisfying target (2):', ok)
