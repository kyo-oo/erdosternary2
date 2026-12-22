# F13 (Wave F FORGER) — pre-forge machine verification of every statement
# destined for swarm/forge/GSTQuietAutomaton.lean, I08/S1,S2,S3,S4,S5,S6,S7,
# S8a-repaired (W6), S8b (W4), S9-repaired (W7), S10a/S10b, S13 +
# the mirror/tile/inverse-transducer receipts. Pure integer arithmetic.
# Receipts cited: I08 [PY] verification + A09 audit (a09_audit.py, 0 failures).

def d3(X, p): return (X // 3**p) % 3
def carry4(X, p): return (4 * (X % 3**p)) // 3**p
def passState(X, p): return (X // 3**p) % 4
def passStep(a, d): return (3*a + d) % 4
def passEmit(a, d): return (3*a + d) // 4
def Quiet(X): return all(d3(X, p) <= 1 for p in range(60))
def passAccepted(X): return all(passState(X, p) <= 1 for p in range(60))
def NoAdjOnes(X): return not any(d3(X, p) == 1 and d3(X, p+1) == 1 for p in range(60))
def onesRunDown(X, j):
    r = 0
    for p in range(j, -1, -1):
        if d3(X, p) == 1: r += 1
        else: break
    return r
def EvenRuns(X):
    for j in range(60):
        if d3(X, j) == 1 and d3(X, j+1) != 1 and onesRunDown(X, j) % 2 != 0:
            return False
    return True

def Tiles01(X, B):  # positions B-1..0 tile roof-down by 0 / 11
    if B == 0: return True
    if B == 1: return d3(X, 0) == 0
    p = B - 1
    return ((d3(X, p) == 0 and Tiles01(X, B-1))
            or (d3(X, p) == 1 and d3(X, p-1) == 1 and Tiles01(X, B-2)))
def Tiled01(X):
    if X == 0: return True
    B = 1
    while 3**B <= X: B += 1   # B = roof+1, digits above roof are 0 (0-tiles)
    # any B >= roof works; test the minimal one plus padding
    return any(X < 3**b and Tiles01(X, b) for b in range(B, B+3))

fails = []
def check(name, ok):
    if not ok: fails.append(name)
    print(("PASS" if ok else "FAIL"), name)

# --- S1: the descent lattice IS the automaton ---
check("S1_pass_state_step",
      all(passState(X, p) == passStep(passState(X, p+1), d3(X, p))
          for X in [0,1,4,16,64,256,1024,4096,3**30,4**25,7,10,28,40,112,328]
          for p in range(12)))

# --- S2: emission law (Bridge B cell) ---
check("S2_pass_emit_quotient",
      all(passEmit(passState(X, p+1), d3(X, p)) == d3(X // 4, p)
          for X in [0,4,16,64,256,1024,4**11,4*10,4*28,4*112,4*91,3**20*4]
          for p in range(12)))

# --- death cell ---
check("death_cell", passStep(0,0)==0 and passStep(0,1)==1 and passStep(1,0)==3
      and passStep(1,1)==0 and passEmit(3,0)==2 and passEmit(3,1)==2)

# --- S4/quiet_pass_language: the {0,11}* characterization (dichotomy) ---
def lone1(X): return d3(X, 0) == 1 and Tiled01(X // 3)
bad = []
for X in range(0, 20000):
    q = Quiet(X)
    a = passAccepted(X)
    t = Tiled01(X)
    if q:
        if a != (t or lone1(X)): bad.append(('dich', X))
    else:
        if t and not a: bad.append(('tiled_imp_acc', X))  # Tiled => accepted, always
check("quiet_pass_language_dichotomy_qX", not bad)
check("tiled_implies_accepted_always",
      all(passAccepted(X) for X in range(0, 20000) if Tiled01(X)))
check("tiled_implies_div4",
      all(X % 4 == 0 for X in range(0, 20000) if Tiled01(X)))

# --- even runs <-> tiled (under quiet); S4 with h4 ---
check("even_runs_iff_tiled_quiet",
      all((EvenRuns(X) == Tiled01(X)) for X in range(0, 20000) if Quiet(X)))
check("S4_even_runs_h4",
      all(passAccepted(X) == EvenRuns(X)
          for X in range(0, 20000) if Quiet(X) and X % 4 == 0))

# --- S5: Bridge B as automaton acceptance ---
check("S5_accept_iff_quiet_quotient",
      all(passAccepted(X) == Quiet(X // 4)
          for X in range(0, 20000) if Quiet(X) and X % 4 == 0))

# --- S6: interface identity ---
check("S6_interface_identity",
      all(passState(4*X, p) == carry4(X, p)
          for X in [0,1,4,10,16,64,256,1024,4**9,3**15,12345,28,40,112]
          for p in range(12)))

# --- mirror: cell laws, tile map (A09 W1'), S7, images ---
check("mirror_cell",
      all(d3(4*X, p) == (carry4(X,p) + 4*d3(X,p)) % 3
          and carry4(X, p+1) == (carry4(X,p) + 4*d3(X,p)) // 3
          for X in [0,1,4,10,16,64,256,1024,4**9,3**13,91]
          for p in range(12)))
check("mirror_tile_map_A09W1p",
      all(d3(4*X, p) == d3(X, p) + (0 if p == 0 else d3(X, p-1))
          for X in range(0, 20000) if Quiet(X) for p in range(14)))
check("S7_mirror_quiet_iff_no_adjacent",
      all((Quiet(4*X) == NoAdjOnes(X)) for X in range(0, 20000) if Quiet(X)))
check("mirror_image_tiled",
      all(Tiled01(4*X) for X in range(0, 20000) if Quiet(X) and NoAdjOnes(X)))
check("division_image_no_adjacent",
      all(NoAdjOnes(X // 4) for X in range(0, 20000)
          if Quiet(X) and X % 4 == 0 and passAccepted(X)))
check("inverse_pair_roundtrip",
      all((4*X)//4 == X and Tiled01(4*X) for X in range(0, 20000)
          if Quiet(X) and NoAdjOnes(X)))  # tile-for-tile: div o mir = id on no-11

# --- D4 ---
def delta(d, a): return (d + 4 - a % 4) % 4
def tau(k, a): return (a + k) % 4
check("passStep_is_reflection",
      all(passStep(a, d) == delta(d, a) for a in range(50) for d in range(4)))
check("D4_involutions",
      all(delta(d, delta(d, a)) == a % 4 for d in range(4) for a in range(50)))
check("D4_delta_delta_tau",
      all(delta(e, delta(d, a)) == tau((e + 4 - d) % 4, a)
          for d in range(4) for e in range(4) for a in range(50)))
check("D4_d01_tau_plus1", all(passStep(passStep(a, 0), 1) == (a + 1) % 4
                              for a in range(50)))
import random
from functools import reduce
def run(w, a):
    for d in w: a = passStep(a, d)
    return a
gens = [ [], [0], [1], [2], [3], [0,1], [0,0], [1,0], [0,1,0,1], [2,3,1],
        [random.randrange(4) for _ in range(9)],
        [random.randrange(4) for _ in range(10)] ]
def is_tau_k(f): return any(all(f(a) == tau(k, a) for a in range(4)) for k in range(4))
def is_delta_d(f): return any(all(f(a) == delta(d, a) for a in range(4)) for d in range(4))
check("D4_closure_8", all(is_tau_k(lambda a, w=w: run(w, a)) or
                          is_delta_d(lambda a, w=w: run(w, a)) for w in gens))
def tau_k_fn(k): return (lambda a: tau(k, a))
def delta_d_fn(d): return (lambda a: delta(d, a))
eight = [tau_k_fn(k) for k in range(4)] + [delta_d_fn(d) for d in range(4)]
def fn_eq(f, g): return all(f(a) == g(a) for a in range(4))
check("D4_eight_distinct",
      all(sum(1 for g in eight if fn_eq(f, g)) == 1 for f in eight)
      and all(any(fn_eq(f, g) for g in eight) for f in
              [lambda a: run(w, a) for w in gens]))
def inv_run(w):
    # reverse: inverse of each digit map (reflections self-inverse; tau via reflection conjugation)
    return list(reversed(w))  # each delta_d is an involution => reversed word is inverse
check("D4_state_reversible",
      all(all(run(inv_run(w), run(w, a)) == a % 4 for a in range(4)) for w in gens))

# --- W6 (S8a repaired), W7 (S9 repaired), W4 (S8b) ---
check("W6_intersection_zero_repaired",
      all(X == 0 for X in range(0, 3**11) if Quiet(X) and X % 4 == 0
          and passAccepted(X) and NoAdjOnes(X)))
check("W6_counterexample_set_unrepaired",
      [X for X in range(0, 3**9) if Quiet(X) and passAccepted(X)
       and NoAdjOnes(X) and X != 0] == [1])   # A09: exactly {1}
acc = [m for m in range(0, 400) if passAccepted(4**m)]
quiet = [m for m in range(0, 400) if Quiet(4**m)]
check("A09_census", acc == [0,1,2,5] and quiet == [0,1,4]
      and [m for m in acc if m in quiet] == [0,1])
check("W7_repaired_no_quiet_accepted_power",
      all(not passAccepted(4**m) for m in range(2, 400) if Quiet(4**m)))
check("W7_boundary_m1", passAccepted(4**1) and Quiet(4**1))  # 2 <= m is TIGHT
check("W4_no_three_consecutive_quiet",
      not any(Quiet(4**m) and Quiet(4**(m+1)) and Quiet(4**(m+2))
              for m in range(0, 400)))

# --- S10a density, S10b bottom third, S13 closed form ---
check("S10a_density",
      all(3*W <= 4**N - 1 for N in range(0, 10) for W in range(4**N)
          if all((W // 4**j) % 4 <= 1 for j in range(N))))
check("S10a_extremal_all_ones",
      all(3*((4**N - 1)//3) <= 4**N - 1 and
          all(((4**N - 1)//3 // 4**j) % 4 <= 1 for j in range(N))
          for N in range(0, 8)))
def stripQuotient(r, M, j): return (4**j * r) // M
check("S10b_bottom_third",
      all((4**m) % 3**p <= 3**(p-1)
          for p in range(1, 7) for m in range(0, 40)
          if all(passState(4**(m+1+j), p) <= 1 for j in range(3**(p-1)))))
check("S13_strip_period_closed_with_bound",
      all(stripQuotient(r, 3**p, 3**(p-1)) == r * (4**(3**(p-1)) - 1) // 3**p
          for p in range(1, 6) for r in range(1, 3**p) if r % 3 != 0))
check("S13_literal_I08_false_without_bound",   # F13 PY catch: needs r < 3^p
      stripQuotient(28, 3**2, 3**1) != 28 * (4**(3**1) - 1) // 3**2)

print()
print("TOTAL FAILURES:", len(fails), fails if fails else "")
