#!/usr/bin/env python3
"""
KA-01 THEOREM A — full-battery machine verification on EVERY node of S1_t (F1) and S0_t (F0).
Usage: python3 theoA_full.py T_MAX   (default 16; we run 20)
Per node r (canonical rep in [0,3^t)) of each tree, for t = 1..T_MAX-1, checks on all 3 children
r_j = r + j*3^t:
  (a)   4 r_j^3 == 4 r^3            (mod 3^{t+1})     [STRONGER than charter (a) which asks mod 3^t]
  (a')  survival all-or-nothing: [r_j in S_{t+1}] == [d_t(4r^3) != 2] for every j (direct quiet test)
  (b)   d_{t+1}(4 r_j^3) == (D + 4 r^2 j) mod 3,  D = d_{t+1}(4 r^3)   [direct big-int child cube vs formula]
  (b')  exact congruence 4 r_j^3 == 4 r^3 + 4 r^2 j 3^{t+1}  (mod 3^{t+2})
  (c)   exactly one j has digit 2 at column t+1 (the killed child); it equals
        (2-D)*(4r^2)^{-1} mod 3  [== 2-D]; ALSO count bank transcription -D*(4r^2)^{-1}
        and verify it picks the digit-0 child instead (constant slip receipt).
  (iv)  fertility: fertile parent (d_t != 2) has exactly 2 fertile children; count law
        |S_t| = 3*2^{t-2} (t>=2), F_t = 2^{t-1}; level sets built two independent ways agree.
Zero tolerance: first failure raises AssertionError with full context.
"""
import sys, time

T_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
POW3 = [3 ** k for k in range(T_MAX + 4)]

def digit(X, p):
    return (X // POW3[p]) % 3

def quiet_mod(X, t):
    m = X % POW3[t]
    while m:
        if m % 3 == 2:
            return False
        m //= 3
    return True

def inv3(a):
    return 1 if a % 3 == 1 else 2

TREES = [
    ("F1", lambda r: 4 * r * r * r, lambda r: 4 * r * r),
    ("F0", lambda r: r * r * r,     lambda r: r * r),
]

grand = {}
overall0 = time.time()
for name, f, coef in TREES:
    C = dict(nodes=0, child=0, a=0, a_surv=0, b=0, bp=0, bdig_ok=0, coef_unit=0,
             c_one=0, c_mine=0, c_bank=0, c_bank0=0, fert2=0, doom0=0, lev_ok=0, fert_ok=0)
    level = [r for r in range(3) if r % 3 != 0 and quiet_mod(f(r), 1)]
    assert level == [1], (name, level)
    print(f"[{name}] level 1: |S|=1 root r=1, fertile (d_1(f(1))={digit(f(1),1)} != 2)", flush=True)
    for t in range(1, T_MAX):
        M1, M2 = POW3[t + 1], POW3[t + 2]
        nxt_digit, nxt_direct = [], []
        nfert = ndoom = 0
        t0 = time.time()
        for r in level:
            assert 0 <= r < POW3[t] and r % 3 == 1, (name, t, r)   # 3-|r and (all survivors == 1 mod 3)
            assert quiet_mod(f(r), t), (name, t, r)                # membership sanity (quiet prefix)
            fr = f(r)
            cr = coef(r)
            assert cr % 3 == 1, (name, t, r)                       # 4r^2 == 1 (mod 3) resp r^2 == 1
            C['coef_unit'] += 1
            D = digit(fr, t + 1)
            dt = digit(fr, t)
            digs, surv = [], []
            for j in range(3):
                c = r + j * POW3[t]
                fc = f(c)
                C['child'] += 1
                # (a) strong inheritance mod 3^{t+1}
                assert (fc - fr) % M1 == 0, ("a", name, t, r, j, fc, fr)
                C['a'] += 1
                # (b') exact congruence mod 3^{t+2}
                assert (fc - fr - cr * j * POW3[t + 1]) % M2 == 0, ("bp", name, t, r, j)
                C['bp'] += 1
                # (b) digit formula: direct big-int child cube vs parent digit + linear term
                dj = digit(fc, t + 1)
                assert dj == (D + cr * j) % 3, ("b", name, t, r, j, dj, D, cr)
                C['b'] += 1
                # digit well-defined from residue mod 3^{t+2}
                assert digit(fc % M2, t + 1) == dj
                C['bdig_ok'] += 1
                digs.append(dj)
                s = quiet_mod(fc, t + 1)      # direct survival test (independent of parent)
                surv.append(s)
                if s:
                    nxt_direct.append(c)
            C['nodes'] += 1
            # (a') all-or-nothing + death test at column t
            pred = (dt != 2)
            assert all(surv) == pred and any(surv) == pred, ("a'", name, t, r, surv, dt)
            C['a_surv'] += 1
            # (c) exactly one killed child (killing digit 2 at column t+1)
            kills = [j for j in range(3) if digs[j] == 2]
            assert len(kills) == 1, ("c-one", name, t, r, digs)
            C['c_one'] += 1
            jstar = kills[0]
            assert jstar == (2 - D) * inv3(cr) % 3, ("c-mine", name, t, r, D, cr, jstar)
            C['c_mine'] += 1
            if jstar == (-D) * inv3(cr) % 3:
                C['c_bank'] += 1
            zero_child = [j for j in range(3) if digs[j] == 0][0]
            if (-D) * inv3(cr) % 3 == zero_child:
                C['c_bank0'] += 1
            # (iv) fertility structure
            if dt != 2:
                # fertile parent: ALL 3 children are in S_{t+1} (all-or-nothing, digit-t test);
                # of those exactly 2 are fertile (digit t+1 != 2) and 1 is doomed (leaf).
                assert sum(1 for j in range(3) if digs[j] != 2) == 2, ("fert2", name, t, r, digs)
                C['fert2'] += 1
                nfert += 1
                for j in range(3):
                    nxt_digit.append(r + j * POW3[t])
            else:
                C['doom0'] += 1
                ndoom += 1
        # level bookkeeping: two independent constructions must agree
        assert sorted(nxt_digit) == sorted(nxt_direct), (name, t + 1, "construction mismatch")
        assert len(set(nxt_digit)) == len(nxt_digit), (name, t + 1, "duplicate child")
        exp = 3 * 2 ** (t - 1)                    # |S_{t+1}| = 3*2^{t+1-2}
        assert len(nxt_digit) == exp, (name, t + 1, len(nxt_digit), exp)
        C['lev_ok'] += 1
        expf = 2 ** t                              # F_{t+1} = 2^t fertile nodes
        nf = sum(1 for r in nxt_digit if digit(f(r), t + 1) != 2)
        assert nf == expf, (name, t + 1, nf, expf)
        C['fert_ok'] += 1
        print(f"[{name}] level t={t+1}: |S|={len(nxt_digit)}=3·2^{t-1} OK  fertile={nf}=2^{t} OK  "
              f"doomed={len(nxt_digit)-nf}  parents checked at t={t}: {len(level)} "
              f"(fertile {nfert}, doomed {ndoom})  [{time.time()-t0:.1f}s]", flush=True)
        level = nxt_digit
    grand[name] = C
    print(f"[{name}] TOTALS: {C}", flush=True)

print("=== GRAND TOTALS (both trees, t = 1.." + str(T_MAX) + ") ===", flush=True)
tot = 0
for k, C in grand.items():
    print(k, {kk: vv for kk, vv in C.items()})
    tot += C['nodes']
print(f"nodes(parents) checked total = {grand['F1']['nodes']} + {grand['F0']['nodes']} = {tot}; "
      f"children evaluated = {grand['F1']['child'] + grand['F0']['child']}")
print(f"elapsed {time.time()-overall0:.1f}s")
print("ALL CHECKS PASSED: (a) (a') (b) (b') (c) (iv) on every node, both trees — ZERO failures")
