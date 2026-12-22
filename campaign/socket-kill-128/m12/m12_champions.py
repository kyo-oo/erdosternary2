# M12 step 1: champion sieve + reconciliation with DOSSIER/A19 tables.
import sys, time, array, json
from m12_core import USTAR, USTAR_INV, digits3, clean, D, verify

t0 = time.time()
N = 5_000_000
L = 55
U = USTAR % 3**L
MOD = 3**L

depth = array.array('H', bytes(2*(N+1)))   # depth[j] = D(j) (capped at 65535)
for j in range(1, N+1):
    x = (j*U) % MOD
    w = 0
    while x % 3 != 2:
        x //= 3; w += 1
    depth[j] = w
print("sieve done in %.1fs" % (time.time()-t0))

dmax = max(depth)
# firsts[d] = min{j : depth[j] == d}
firsts = {}
for j in range(1, N+1):
    d = depth[j]
    if d not in firsts: firsts[d] = j
chD = dict(firsts)
# chR[w] = min{j : depth[j] >= w} = suffix min of firsts
chR = {}
running = None
for w in range(dmax, -1, -1):
    f = firsts.get(w)
    if f is not None and (running is None or f < running):
        running = f
    chR[w] = running
print("Dmax(%d) = %d" % (N, dmax))
print("chR w=1..%d:" % dmax, [chR[w] for w in range(1, dmax+1)])
print("chD w=1..%d:" % dmax, [chD.get(w) for w in range(1, dmax+1)])

# DOSSIER champion table reconciliation
dossier = {20:2037, 21:6111, 22:4111, 23:12333, 24:36999, 25:10363, 26:31089,
           27:5215, 28:15645, 29:46935, 30:140805}
print("\nDOSSIER table check:")
for w, j in sorted(dossier.items()):
    print("  w=%2d j=%8d: D(j)=%2d  chD[w]=%s  chR[w]=%s" %
          (w, j, D(j, 60), chD.get(w), chR.get(w)))

# A19 chain checks
print("\nA19 chain checks:")
for j, Dw in [(7,14),(567,18),(679,19),(3495775,45),(94385925,48),
              (1515312610,57),(68728276381,61)]:
    print("  j=%11d claimed D=%2d : measured D=%2d" % (j, Dw, D(j, 70)))

json.dump({"chD": {str(k): v for k, v in chD.items()},
           "chR": {str(k): v for k, v in chR.items()},
           "dmax": dmax, "N": N}, open("champions.json", "w"))
print("\nsaved champions.json")
