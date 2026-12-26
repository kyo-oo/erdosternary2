#!/usr/bin/env python3
"""
KB-03 MAIN CENSUS ENGINE: joint survivor tree on v for F1-primitive windows p = 0..8.

THE CENSUS OBJECT (per window p):
  (A) first2(4^v) = p: digits 1..p-1 of 4^v in {0,1} AND digit p of 4^v == 2
      (digit 0 of 4^v is always 1, since 4 = 1 mod 3)
  (B) 4^(3v+1) quiet mod 3^(3p+3): digits 2..3p+2 of 4^(3v+1) in {0,1}
      (digits 0,1 of 4^(3v+1) are always 1,1: 4^(3v+1) = 4 mod 9)

CYCLE-LAW DEPENDENCY (ord(4) mod 3^T) = 3^(T-1), from LTE v3(4^n-1)=1+v3(n); receipts below):
  digit c of 4^v       is a function of v mod 3^c
  digit c of 4^(3v+1)  is a function of v mod 3^(c-1)
  => (A) is a function of v mod 3^p ; (B) is a function of v mod 3^(3p+1).

SURVIVOR TREE: S_t = classes a mod 3^t passing every check determined by level t.
  refinement t -> t+1 (children b = a + j*3^t, j in {0,1,2}):
    A-check (active iff t+1 <= p): digit t+1 of 4^v   (in {0,1} if t+1<p, ==2 if t+1==p)
    B-check (active iff t+2 <= 3p+2): digit t+2 of 4^(3v+1) in {0,1}
  (A) fully imposed at level p; (B) fully imposed at level 3p+1; refinements
  3p+1 -> 3p+2 -> 3p+3 impose nothing (counts x3, x9).

E-CHAIN (exact bulk computation): E(a) := 4^(3a+1) mod M, M = 3^(3p+3).
  child:  E(b) = E(a) * 4^(j*3^(t+1)) mod M   [3b+1 = 3a+1 + j*3^(t+1)]
  digit t+2 of 4^(3v+1) for v in class b (v = b mod 3^(t+1)) = digit t+2 of E(b).
  a mod 3^t -> E(a) is injective for t <= 3p+1, so an E-list is a faithful class list.
  Vectorized 3-limb base-3^9 modular multiply keeps int64 safe for M <= 3^27
  (every intermediate product < 3^37 < 2^63).

MODES: joint = (A and B) census [charter]; bonly = (B) only [auxiliary law table].
VERIFICATION: phase A fully pow-grounded (every child's E verified against
pow(4,3b+1,M); class-function offsets sampled); phase B per-level receipts
(E-chain vs pow, limb-mult vs pow, digit vs pow, v-offset class-function,
membership), plus full subtree tracing of sampled roots through phase B by an
independent pure-pow loop.
"""
import sys, os, json, time, random, argparse
import numpy as np

B9 = 3**9
B81 = B9 * B9
CHUNK = 2_000_000

def ip3(k): return 3**k

def mulmod_limb(E, n0, n1, n2, M):
    """E: int64 array with values < M <= 3^27; N given by base-3^9 limbs (n0,n1,n2), N < M.
    Returns (E*N) mod M. All intermediates < 3^37 < 2^63."""
    e0 = E % B9
    e1 = (E // B9) % B9
    e2 = E // B81
    t0 = e0 * n0
    t1 = e0 * n1 + e1 * n0
    t2 = e0 * n2 + e1 * n1 + e2 * n0
    return (t0 + t1 * B9 + t2 * B81) % M

def limbs_of(N):
    return (N % B9, (N // B9) % B9, N // B81)

def run(p, mode="joint", seed=12345, track_classes_until=6, subtree_roots=3,
        ckpt=None, verbose=True):
    rng = random.Random(seed + p)
    t_start = time.time()
    M = ip3(3*p+3)
    R = {"p": p, "mode": mode, "M": str(M), "levels": {}, "kills": {}, "extinct": None,
         "receipts": [], "time_s": None}
    def recv(name, ok, detail=""):
        R["receipts"].append([name, bool(ok), detail])
        if not ok:
            raise AssertionError(f"RECEIPT FAILED: {name} {detail}")
        if verbose: print(f"    [R] {name} {detail}")
    def L(s):
        if verbose: print(s)

    # ---------------- level 0 ----------------
    if mode == "joint" and p == 0:
        ok = all(pow(4, v, 3) == 1 for v in range(1000))
        recv("p0-vacuous", ok, "4^v==1 mod 3 for all sampled v => d_0(4^v)=2 impossible; "
             "indeed any n=2 mod 3 gives 4n^3=2 mod 3 (column-0 forced death)")
        R["levels"] = {0: 0}; R["extinct"] = 0
        R["survivors"] = 0; R["empty"] = True
        R["time_s"] = time.time() - t_start
        return R
    recv("forced-low-digits", all(pow(4, v, 3) == 1 for v in range(50))
         and all(pow(4, 3*v+1, 9) == 4 for v in range(50)),
         "d_0(4^v)=1; d_0=d_1(4^(3v+1))=1 (4^(3v+1)=4 mod 9)")

    joint = (mode == "joint")
    A_a = [0]; A_E = [pow(4, 1, M)]           # class rep a mod 3^t ; E = 4^(3a+1) mod M
    R["levels"][0] = 1

    # ---------------- phase A: refinements t=0..p-1, pure python, fully pow-grounded ----------------
    if joint:
        for t in range(0, p):                  # refinement t -> t+1
            Pt, PA, DA, DB = ip3(t), ip3(t+2), ip3(t+1), ip3(t+2)
            mults = [pow(4, j*ip3(t+1), M) for j in (0, 1, 2)]
            na, nE = [], []
            kAq = kAs = kB = kAB = 0
            for a, E in zip(A_a, A_E):
                for j in (0, 1, 2):
                    b = a + j*Pt
                    E_b = (E * mults[j]) % M
                    if E_b != pow(4, 3*b+1, M):
                        raise AssertionError("phase-A E-chain receipt failed")
                    dA = (pow(4, b, PA) // DA) % 3
                    dB = (E_b // DB) % 3
                    if dB != (pow(4, (3*b+1) % DB, ip3(t+3)) // DB) % 3:
                        raise AssertionError("phase-A B-digit receipt failed")
                    # class-function receipt: same digits for v = b + k*3^(t+1)
                    if rng.random() < 0.02:
                        k = rng.randrange(1, 10000)
                        v = b + k*ip3(t+1)
                        if (pow(4, v, PA) // DA) % 3 != dA:
                            raise AssertionError("A class-function receipt failed")
                        if (pow(4, 3*v+1, ip3(t+3)) // DB) % 3 != dB:
                            raise AssertionError("B class-function receipt failed")
                    okA = (dA != 2) if t+1 < p else (dA == 2)
                    okB = (dB != 2)
                    if okA and okB:
                        na.append(b); nE.append(E_b)
                    elif okA and not okB: kB += 1
                    elif (not okA) and okB:
                        if t+1 < p: kAq += 1
                        else: kAs += 1
                    else: kAB += 1
            R["kills"][t] = {"children": 3*len(A_a), "Aquiet": kAq, "Aseed": kAs,
                             "B": kB, "AB": kAB, "surv": len(na)}
            A_a, A_E = na, nE
            R["levels"][t+1] = len(A_a)
            if not A_a:
                R["extinct"] = t+1
                R["survivors"] = 0; R["empty"] = True
                R["time_s"] = time.time() - t_start
                return R
        L(f"  phase A done: level p={p} count={len(A_a)}")

    # ---------------- subtree tracing roots ----------------
    nroots = min(subtree_roots, len(A_a))
    roots = rng.sample(list(zip(A_a, A_E)), nroots) if nroots else []

    # ---------------- phase B: numpy E-chain, chunked ----------------
    E_arr = np.array(A_E, dtype=np.int64)
    C_arr = np.array(A_a, dtype=np.int64) if (p <= track_classes_until) else None
    track_cls = C_arr is not None
    side = [(a, E) for a, E in roots]
    tB0 = 0 if not joint else p               # bonly: E-tree from level 0
    TOPB = 3*p                                # last refinement with a B-check

    def refine_level(t, E_arr, C_arr):
        """one B-refinement t -> t+1 (digit t+2), chunked; returns (E_next, C_next or None)"""
        Pt, DB = ip3(t), ip3(t+2)
        mults = [pow(4, j*ip3(t+1), M) for j in (0, 1, 2)]
        limbs = [limbs_of(n) for n in mults]
        outE, outC = [], []
        for lo in range(0, len(E_arr), CHUNK):
            Eblk = E_arr[lo:lo+CHUNK]
            Cblk = C_arr[lo:lo+CHUNK] if track_cls else None
            for j in (0, 1, 2):
                Ec = mulmod_limb(Eblk, *limbs[j], M)
                keep = (Ec // DB) % 3 != 2
                outE.append(Ec[keep])
                if track_cls:
                    outC.append(Cblk[keep] + j*Pt)
        En = np.concatenate(outE) if outE else np.array([], dtype=np.int64)
        Cn = np.concatenate(outC) if (track_cls and outC) else None
        return En, Cn

    for t in range(tB0, TOPB+1):
        nchild = 3*len(E_arr)
        E_next, C_next = refine_level(t, E_arr, C_arr)
        surv = len(E_next)
        R["kills"][t] = {"children": nchild, "B": nchild - surv, "surv": surv}

        # ---- receipts: side tracker through the same refinement, pure pow ----
        nside = []
        for (a, E) in side:
            for j in (0, 1, 2):
                b = a + j*ip3(t)
                Epow = pow(4, 3*b+1, M)
                if Epow != (E * pow(4, j*ip3(t+1), M)) % M:
                    raise AssertionError("E-chain receipt failed")
                Enp = int(mulmod_limb(np.array([E], dtype=np.int64),
                                      *limbs_of(pow(4, j*ip3(t+1), M)), M)[0])
                if Enp != Epow:
                    raise AssertionError("limb-mult receipt failed")
                dB_pow = (pow(4, (3*b+1) % ip3(t+2), ip3(t+3)) // ip3(t+2)) % 3
                if (Enp // ip3(t+2)) % 3 != dB_pow:
                    raise AssertionError("B-digit receipt failed")
                if rng.random() < 0.05:  # class-function v-offset receipt
                    k = rng.randrange(1, 100000)
                    v = b + k*ip3(t+1)
                    if (pow(4, 3*v+1, ip3(t+3)) // ip3(t+2)) % 3 != dB_pow:
                        raise AssertionError("B class-function receipt failed")
                if dB_pow != 2:
                    nside.append((b, Epow))
        side = nside if len(nside) <= 60 else rng.sample(nside, 60)
        if side and (len(E_next) <= 5_000_000 or t % 5 == 0 or t >= TOPB):
            want = np.array([E for _, E in side], dtype=np.int64)
            if not np.isin(want, E_next).all():
                raise AssertionError("membership receipt failed")

        E_arr, C_arr = E_next, C_next
        R["levels"][t+1] = int(len(E_arr))
        if len(E_arr) == 0:
            R["extinct"] = t+1
            R["survivors"] = 0; R["empty"] = True
            R["time_s"] = time.time() - t_start
            return R
        if verbose and (len(E_arr) > 200000 or t % 5 == 0 or t >= TOPB-1):
            L(f"  level {t+1}: {len(E_arr)} survivors  [{time.time()-t_start:.1f}s]")
        if ckpt:
            np.save(os.path.join(ckpt, f"E_p{p}_{t+1}.npy"), E_arr)
            if track_cls:
                np.save(os.path.join(ckpt, f"C_p{p}_{t+1}.npy"), C_arr)

    # ---- no-check refinements 3p+1 -> 3p+2 -> 3p+3: all children survive ----
    top_cnt = len(E_arr)
    if top_cnt <= 3_000_000:
        # materialized: run the multiplier machinery, keep all children
        for t in (3*p+1, 3*p+2):
            mults = [pow(4, j*ip3(t+1), M) for j in (0, 1, 2)]
            E2 = np.concatenate([mulmod_limb(E_arr, *limbs_of(mults[j]), M) for j in (0, 1, 2)])
            assert len(E2) == 3*len(E_arr)
            E_arr = E2
            R["levels"][t+1] = int(len(E_arr))
            R["kills"][t] = {"children": 3*(len(E_arr)//3), "B": 0, "surv": len(E_arr)}
    else:
        # arithmetic (no checks active by definition: digit t+2 > 3p+2)
        for t in (3*p+1, 3*p+2):
            R["levels"][t+1] = 3*R["levels"][t]
            R["kills"][t] = {"children": 3*R["levels"][t], "B": 0, "surv": R["levels"][t+1]}

    # ---- subtree tracing: roots' descendants (pure pow) vs the numpy survivor set ----
    if roots:
        frontier = roots
        for t in range(tB0, TOPB+1):
            nxt = []
            for (a, E) in frontier:
                for j in (0, 1, 2):
                    b = a + j*ip3(t)
                    dB = (pow(4, (3*b+1) % ip3(t+2), ip3(t+3)) // ip3(t+2)) % 3
                    if dB != 2:
                        nxt.append((b, pow(4, 3*b+1, M)))
            frontier = nxt
        leafE = np.array([E for _, E in frontier], dtype=np.int64)
        ok = bool(np.isin(leafE, E_arr).all()) and len(frontier) <= len(E_arr)
        recv("subtree-trace", ok,
             f"{len(roots)} roots -> {len(frontier)} traced leaves, all in survivor array; "
             f"survivors={len(E_arr)}")

    R["survivors"] = int(len(E_arr))
    R["empty"] = (len(E_arr) == 0)
    R["levels"] = {int(k): int(v) for k, v in R["levels"].items()}
    R["kills"] = {int(k): v for k, v in R["kills"].items()}
    if track_cls and R["survivors"]:
        R["example_classes"] = [int(x) for x in C_arr[:8]]
    R["time_s"] = time.time() - t_start
    return R


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--p", type=int, nargs="+", required=True)
    ap.add_argument("--mode", default="joint", choices=["joint", "bonly"])
    ap.add_argument("--out", default=None)
    ap.add_argument("--ckpt", default=None)
    ap.add_argument("--roots", type=int, default=3)
    args = ap.parse_args()
    if args.ckpt:
        os.makedirs(args.ckpt, exist_ok=True)
    results = []
    for p in args.p:
        print(f"=== KB-03 census: p={p} mode={args.mode} ===")
        R = run(p, mode=args.mode, ckpt=args.ckpt, subtree_roots=args.roots)
        results.append(R)
        top = 3*p+1
        print(f"  census verdict p={p}: survivors at level {top} (classes mod 3^{top}) = "
              f"{R['survivors']}  EMPTY={R['empty']}  extinct_at={R['extinct']}")
        print(f"  levels: {R['levels']}")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=1)
        print(f"wrote {args.out}")

if __name__ == "__main__":
    main()
