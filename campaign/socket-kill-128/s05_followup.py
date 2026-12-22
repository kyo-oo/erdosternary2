# S05 follow-up: 2-unit law + N2 digit formula + naive size measurement
import math
exec(open('/home/z/my-project/socketwar/s05_meter.py').read().split('# ============ TABLE 1')[0])

L2_3 = math.log(2, 3)
print("[F1] TWO-UNIT LAW on full grid (alive j): u_e = 2 <=> digit_{a(e)}(j*u*) = 0; truncation: u = d_{w+eta}")
for j in [7, 21, 63, 97, 189, 265, 291, 2037, 6111, 140805]:
    w = 12; D = Dof(j); d = digs(j); xm = pow(4, j, M)
    n2_grid = 0; n2_law = 0; bad = 0
    for i in range(1 << w):
        diff = (xm - root(i, w)) % M
        v = v3(diff); u = (diff // 3**v) % 3
        assert u in (1, 2)
        a = agree(i, d, w)
        if u == 2:
            n2_grid += 1
            pred = (a == w and d[w + eta_of(j, w)] == 2) or (a < w and d[a] == 0)
            if not pred: bad += 1
    # digit formula
    n2f = sum(2**(w-1-a) for a in range(w) if d[a] == 0) + (1 if d[w+eta_of(j,w)] == 2 else 0)
    print(f"  j={j:6d} w=12: N2(grid)={n2_grid:5d} N2(digit-law)={n2f:5d} two-unit-law violations={bad} "
          f"{'OK' if n2_grid==n2f and bad==0 else 'FAIL'}")

print("\n[F2] margin bound: N2 <= 2^w - 1 alive (all-zero prefix); margin/V <= log3(2)/2 = "
      f"{100*L2_3/2:.2f}% (demand V >= 2^{w+1}-1)")
w = 12
print(f"  w=12: max canonical overshoot exponent = (2^12-1)*log3(2) = {(2**w-1)*L2_3:.0f} vs V=8191: "
      f"max margin = {100*(2**w-1)*L2_3/(2**13-1):.2f}%")

print("\n[F3] NAIVE SIZE measured exactly (minimal reps r_e = R_e mod 3^(v+1) in [0,3^(v+1))):")
for j, w in [(7, 8), (7, 12), (2037, 8)]:
    x4 = pow(4, j); xm = pow(4, j, M); tot = 0.0; V = 0
    for i in range(1 << w):
        diff = (xm - root(i, w)) % M
        v = v3(diff); V += v
        r = (root(i, w)) % 3**(v+1)   # minimal rep at certification precision
        tot += math.log(abs(x4 - r) if x4 != r else 1)  # avoid log(0) (never vanishes: u* not in Q)
    print(f"  j={j} w={w}: log3|naive| = {tot/math.log(3):.1f} vs V = {V} (ratio {tot/math.log(3)/V:.2f}x); "
          f"asymptote j*log3(4)*2^w = {j*math.log(4,3)*(1<<w):.1f}")

print("\n[F4] single-factor boundary (champion form): deepest factor at w: 4^j - exp3(3 e*) = 3^{1+w+eta}*u, u in {1,2}")
for j in [7, 21, 63, 2037]:
    D = Dof(j)
    for w in [min(D, 12), D]:
        d = digs(j); e_star = sum(d[a]*3**a for a in range(w))
        diff = (pow(4, j, M) - exp3(3*e_star % M)) % M
        v = v3(diff); u = (diff // 3**v) % 3
        print(f"  j={j:5d} w={w:2d}: deep factor = 3^{v} * {u}  (1+w+eta = {1+w+eta_of(j,w)}) "
              f"{'OK' if v == 1+w+eta_of(j,w) else 'FAIL'}")

print("\n[F5] witness margin growth: if D(j*)=inf, N2(w) >= 2^{w-1-a0} for first zero digit a0 -> inf; but N2 <= 2^w-1:")
print("  eventually-all-1s stream => j*u* = A + 3^K*(-1/2) in Q => u* in Q (banked: u* irrational) => impossible")
