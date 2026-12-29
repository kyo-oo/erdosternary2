"""Task 4: complete carry histories of 4^K, K = 5..40, at full width (the true roof).
 (a) multiplication step:  Z = 4^K = 4 * Y, Y = 4^(K-1);   carry C_p, input d_p(Y), output d_p(Z).
 (b) cube step:           K = 3m + eps,  Z = 4^K = 4^eps * Y^3, Y = 4^m;
     column-sum carry kappa_n (input c_n = sum_{i+j+k=n} y_i y_j y_k) and quotient carry C_p.
For each history we locate the exit transitions (output digit 2) and test the absorber question on the
real path: which quiet transitions precede the exit, how long is the longest quiet run, and does the
tail after the last 2 follow a closed absorber pattern of the automaton.
Exact integer arithmetic throughout; full histories are written to JSON."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import mul_history, cube_carry_history, digits_low, is_quiet, first2, span, tern, quiet_output_graph

ALPHA = None  # computed from integers only: roof = span(4^K)
out = {}
st4, edges4 = quiet_output_graph(4, (0, 1, 2))
quiet_trans4 = {(C, d): (e, Cn) for (C, d, e, Cn) in edges4}


def runs_of_2(dg):
    """positions of digit 2, and the longest run of consecutive quiet positions."""
    pos2 = [i for i, v in enumerate(dg) if v == 2]
    best = (0, 0, 0)  # length, start, end
    cur = None
    for i, v in enumerate(dg + [2]):
        if v != 2:
            if cur is None:
                cur = i
        else:
            if cur is not None and i - cur > best[0]:
                best = (i - cur, cur, i - 1)
            cur = None
    return pos2, best


print("K | roof w=#digits of 4^K | quiet? | #2s | first2 | last2 | longest quiet run (len,start) | tail after last 2")
mul_tab = []
for K in range(1, 41):
    Z = 4 ** K
    Y = 4 ** (K - 1)
    rows = mul_history(4, Y)
    zd = digits_low(Z)
    yd = digits_low(Y)
    # consistency
    assert [e for (_, _, _, e, _) in rows] == zd and rows[-1][4] == 0
    pos2, best = runs_of_2(zd)
    tail = (len(zd) - 1 - pos2[-1]) if pos2 else len(zd)
    # exit transitions
    exits = [(p, C, d) for (p, C, d, e, Cn) in rows if e == 2]
    mul_tab.append(dict(K=K, roof=len(zd), quiet=is_quiet(Z), n2=len(pos2), first2=first2(Z), last2=(pos2[-1] if pos2 else None),
                        longest_quiet=(best[0], best[1]), tail=tail, exits=exits,
                        carries=[C for (_, C, _, _, _) in rows], inputs=yd, outputs=zd))
    print("%d | %d | %s | %d | %s | %s | %s | %d | exit types %s" % (K, len(zd), is_quiet(Z), len(pos2), first2(Z), pos2[-1] if pos2 else None,
          (best[0], best[1]), tail, sorted(set((C, d) for (_, C, d) in exits))))
json.dump(mul_tab, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "t4_mul_K1_40.json"), "w"))

print()
print("Cube step: K = 3m + eps = 1 + 3m (eps=1), 2+3m (eps=2), 3m (eps=0).  Carry history of Z = 4^eps * (4^m)^3.")
print("K | m | eps | roof | #2s | first2 | max kappa_n | sum kappa_n | kappa==0 from n= | exit (n, kappa_n, c_n mod 3, z_n) first 3")
cube_tab = []
for K in range(5, 41):
    m, eps = divmod(K, 3)
    Y = 4 ** m
    Z = 4 ** K
    assert 4 ** eps * Y ** 3 == Z
    rows = cube_carry_history(eps, Y)
    zd = digits_low(Z)
    assert [z for (_, _, _, z, _) in rows][:len(zd)] == zd and all(z == 0 for (_, _, _, z, _) in rows[len(zd):]) and rows[-1][4] == 0
    pos2, best = runs_of_2(zd)
    kap = [k for (_, k, _, _, _) in rows]
    exits = [(n, k, c % 3, z) for (n, k, c, z, kn) in rows if z == 2]
    cube_tab.append(dict(K=K, m=m, eps=eps, roof=len(zd), n2=len(pos2), first2=first2(Z), max_kappa=max(kap), sum_kappa=sum(kap),
                         len_hist=len(rows), exits=exits[:50], kappa=kap))
    print("%d | %d | %d | %d | %d | %s | %d | %d | %d | %s" % (K, m, eps, len(zd), len(pos2), first2(Z), max(kap), sum(kap), len(rows), exits[:3]))
json.dump(cube_tab, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "t4_cube_K5_40.json"), "w"))

print()
print("Absorber test on the real x4 paths (K = 5..40): the segment BEFORE the first exit.")
print("For Y = 4^(K-1): first exit at column p0 with (C, d).  Input digits below p0: #2s in Y below p0, and the quiet-output prefix length.")
print("K | p0 | (C,d) at exit | carry path up to exit | input 2s absorbed before p0 (positions)")
for K in range(5, 41):
    rows = mul_history(4, 4 ** (K - 1))
    p0 = next((p for (p, C, d, e, Cn) in rows if e == 2), None)
    if p0 is None:
        print(K, "no exit (quiet)")
        continue
    pre = [r for r in rows if r[0] <= p0]
    absorbed = [r[0] for r in pre if r[2] == 2 and r[3] != 2]
    print("%d | %d | %s | %s | %s" % (K, p0, (pre[-1][1], pre[-1][2]), "".join(str(r[1]) for r in pre), absorbed))
