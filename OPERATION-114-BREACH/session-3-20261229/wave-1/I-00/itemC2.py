# I-00 audit, item C bonus: Theorem A (branching law) stated precisely and verified.
# For r in S_eps,t (3∤r, 4^eps r^3 quiet mod 3^t), children r_j = r + j*3^t, j=0,1,2:
#  (a) all-or-nothing at level t+1: 4^eps r_j^3 share digits 0..t, so either all three are in S_eps,t+1 or none;
#  (b) digit_{t+1}(4^eps r_j^3) = (D + j) mod 3 with D = d_{t+1}(4^eps r^3);
#  (c) hence exactly one child has digit t+1 = 2 (the "killed" child j* = (2-D) mod 3): it is NOT in S_eps,t+2,
#      while the other two are in S_eps,t+2 (if the children are in S_eps,t+1 at all);
#  (d) consequently |S_eps,t+1| = 3 * #{fertile parents}, and the perfect-binary law |S_{t+1}| = 2|S_t| (t>=2)
#      is equivalent to: exactly 2/3 of the members of S_t are fertile.
import time
T0 = 10
TAB_N = 3**T0
quiet_tab = bytearray(TAB_N); quiet_tab[0] = 1
for c in range(1, TAB_N):
    quiet_tab[c] = 1 if (quiet_tab[c // 3] and c % 3 != 2) else 0
def quiet_mod(x, t):
    x %= 3**t
    while t > T0:
        x, lo = divmod(x, 3**T0)
        if not quiet_tab[lo]:
            return False
        t -= T0
    return quiet_tab[x] == 1
t0 = time.time()
for eps in (0, 1):
    for t in range(1, 13):
        mod = 3**(t + 2)
        n_par = 0; fertile = 0; viol = 0; nxt = 0
        for r in range(1, 3**t):
            if r % 3 == 0:
                continue
            q0 = 4**eps * pow(r, 3, mod) % mod
            if not quiet_mod(q0 % 3**t, t):
                continue
            n_par += 1
            D = q0 // 3**(t + 1) % 3
            lev1 = [quiet_mod(4**eps * pow(r + j * 3**t, 3, mod) % mod, t + 1) for j in range(3)]
            lev2 = [quiet_mod(4**eps * pow(r + j * 3**t, 3, mod) % mod, t + 2) for j in range(3)]
            digs = [((4**eps * pow(r + j * 3**t, 3, mod)) // 3**(t + 1)) % 3 for j in range(3)]
            fert = all(lev1)
            fertile += fert
            if fert:
                nxt += 3
            jstar = (2 - D) % 3
            if digs != [(D + j) % 3 for j in range(3)]: viol += 1
            elif fert and (lev2 != [j != jstar for j in range(3)]): viol += 1
            elif (not fert) and (any(lev2) or any(lev1)): viol += 1
        pred_next = 3 * fertile
        law = 3 * 2**(t - 1)   # |S_eps,t+1| = 3*2^((t+1)-2)
        print("eps=%d t=%2d: parents=%5d fertile=%5d (|S_{t+1}|=3*fertile=%6d, law 3*2^(t-1)=%6d %s) violations=%d"
              % (eps, t, n_par, fertile, pred_next, law, "MATCH" if pred_next == law else "MISMATCH", viol))
print("t=%.1fs" % (time.time() - t0))
