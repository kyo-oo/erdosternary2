"""Task 2: exact carry automaton for multiplication by n = 4^h.
State C (integer), input d in {0,1} (quiet input) or {0,1,2} (unrestricted), output (C + n d) mod 3,
next state floor((C + n d)/3).  We compute the exact reachable sets and the quiet-output subgraph."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import reachable_carries, quiet_output_graph, quiet_cycles, tern

H = 10
print("h | n=4^h | quiet-input reachable carries | full-input reachable carries | [0,n/2-1] size | [0,n-1] size")
rows = []
for h in range(0, H + 1):
    n = 4**h
    Rq = reachable_carries(n, (0, 1))
    Rf = reachable_carries(n, (0, 1, 2))
    rows.append((h, n, Rq, Rf))
    fmt = lambda R: R if len(R) <= 16 else "%s ...(%d total)" % (R[:12], len(R))
    print(h, n, len(Rq), fmt(Rq), "|", len(Rf), fmt(Rf), "| bound", n // 2, "| bound", n)
print()
print("Invariants checked: quiet reachable max <= n/2 - 1 ; full reachable max <= n - 1 ; n itself never reachable from 0")
ok = True
for (h, n, Rq, Rf) in rows:
    if Rq and max(Rq) > n // 2 - 1 and h > 0: ok = False
    if Rf and max(Rf) > n - 1: ok = False
    if n in Rf: ok = False
    if not set(Rq) <= set(Rf): ok = False
print("invariants:", "HOLD" if ok else "VIOLATED")
print()
print("Is the quiet-input reachable set exactly [0, n/2-1] for h>=2?  (n/2-1 = 4^h/2 - 1)")
for (h, n, Rq, Rf) in rows:
    if h >= 1:
        full = list(range(0, n // 2))
        print(h, "quiet reachable == [0,n/2-1]:", Rq == full, "| count", len(Rq), "of", len(full),
              "| full reachable == [0,n-1]:", Rf == list(range(0, n)), "| count", len(Rf), "of", n)
print()
print("Quiet-output subgraph (unrestricted input), h = 1 (n = 4):")
st, ed = quiet_output_graph(4, (0, 1, 2))
print(" states:", st)
for (C, d, e, Cn) in sorted(ed):
    print("   C=%d, d=%d -> e=%d, C'=%d" % (C, d, e, Cn))
print("Quiet-output subgraph (quiet input), h = 1 (n = 4):")
st, ed = quiet_output_graph(4, (0, 1))
print(" states:", st)
for (C, d, e, Cn) in sorted(ed):
    print("   C=%d, d=%d -> e=%d, C'=%d" % (C, d, e, Cn))
print()
print("Periodic absorbers (closed walks keeping the output quiet), minimal period <= 6:")
for h in range(1, 5):
    n = 4**h
    for name, D in (("quiet input", (0, 1)), ("full input", (0, 1, 2))):
        cyc = quiet_cycles(n, D)
        # keep only those whose start carry is reachable from 0 through quiet-output transitions
        st, ed = quiet_output_graph(n, D)
        reach = set(st)
        cyc = [c for c in cyc if c[0] in reach]
        cyc = [c for c in cyc if c[1] != tuple([0] * len(c[1]))]
        print(" h=%d n=%d %s: %d nontrivial periodic absorbers reachable from C_0=0" % (h, n, name, len(cyc)))
        for c in cyc[:8]:
            print("    start carry %d, input word %s, output word %s" % (c[0], "".join(map(str, c[1])), "".join(map(str, c[2]))))
        if len(cyc) > 8:
            print("    ... (%d more)" % (len(cyc) - 8))
