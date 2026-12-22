#!/usr/bin/env python3
"""A02 — ADVERSARIAL AUDIT of I32 node C10: the hidden coincidence lemma
(T*-acceptance = survivor-tree acceptance above the wall).

Tests:
  S1  build TRUE survivor tree to level 18 (survival by digit checks, never the kill rule) + two-method vs I14 JSON
  S2  kill rule t*=(2-d)%3 and child_digit_shift, exhaustive levels 0..17 (nodes 12..18 are the children)
  S3  T* open-kernel pieces vs 64-entry D1 table: window freeze, step law 4^(r+t*3^L) = 4^r + t*3^(L+1)*D1[w] [MOD 3^(L+7)],
      shifted window transport — exhaustive levels 0..17  => freeze-seam profile
  S4  FEED WELL-DEFINEDNESS (I01 Autopsy-1 probe): same-state nodes at levels 12..18, do they have the same feed?
      state variants V0=(w) V1=(w,P) V2=(pin,w,P) V3=(c,pin,w,P) V4=(c,k,pin,w,P)
  S5  bounded-suffix mask divergence S_8 on same-(w,P) colliding pairs (levels 12,15,18)
  S6  wall-depth receipts: deep walks levels 7 -> 1005, all checks per level (kill rule, child shift, step law, freeze)
  S7  spine-window feed identification + seam at k=40 (u*-lane feed valid range, break row, drops)
  S8  free-feed over-acceptance: accepting fixed point of the open kernel with fabricated feed
"""
import json
from collections import defaultdict

J = json.load(open('/home/z/my-project/swarm/I14-data.json'))
P = [3**i for i in range(1015)]
u60 = sum(d * P[i] for i, d in enumerate(J['u_star']['digits60']))
u6 = u60 % 729
D1j = {int(k): sum(v[i] * P[i] for i in range(6)) for k, v in J['I10_delta']['table_D1_w_to_w_ustar_mod729'].items()}
clean6 = sorted(D1j)
assert all((w * u6) % 729 == D1j[w] for w in clean6), "D1 reconstruction mismatch"
assert all(D1j[w] % 3 == w % 3 for w in clean6), "kernel digit-0 = w%3 (u* = 1 mod 3)"
# occurring windows (powers 4^r, r node) are ≡1 mod 3 => their kernel digit-0 = 1 (kill-rule source, I29 T2)
def digit(x, p): return (x // P[p]) % 3
def v3(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

# ================= S1: TRUE tree to level 18 =================
DM = 18
M = P[DM + 9]                                    # 3^27
g = [pow(4, 3**L, M) for L in range(DM + 9)]      # 4^(3^L) mod 3^27
g2 = [x * x % M for x in g]
G = [[1, g[L], g2[L]] for L in range(DM + 9)]
levels = [[(0, 1)]]
law1_bad = shift_bad = killrule_bad = 0
for L in range(DM):
    nxt = []
    for (r, W) in levels[L]:
        d = digit(W, L + 1)
        dead = (2 - d) % 3
        live = 0
        for t in (0, 1, 2):
            Wc = (W * G[L][t]) % M
            dt = digit(Wc, L + 1)
            if dt != (d + t) % 3: shift_bad += 1          # child_digit_shift
            if dt == 2:
                if t != dead: killrule_bad += 1            # predicted-live died
            else:
                live += 1
                if t == dead: killrule_bad += 1            # predicted-dead survived
                nxt.append((r + t * P[L], Wc))
        if live != 2: law1_bad += 1
    levels.append(nxt)
print(f"[S1] true tree to 18: sizes 2^L ok={all(len(levels[L])==2**L for L in range(19))}; "
      f"LAW1 anomalies={law1_bad} child_digit_shift fails={shift_bad} kill-rule fails={killrule_bad}")
ok = all(sorted(r for r, _ in levels[L]) == J['survivors'][str(L)] for L in range(12, 19))
print(f"[S1] two-method: levels 12..18 survivors == I14-data.json: {ok}")
ws = set(W % 729 for L in range(5, 19) for _, W in levels[L])
print(f"[S1] occurring windows w over levels 5..18: {len(ws)} (all in 64-clean table: {ws <= set(clean6)}; I29 claimed 32)")

# ================= S3: open-kernel exactness + freeze seam (levels 0..17) =================
print("[S3] seam profile: per-level failure counts of the T* kernel pieces (t in 0,1,2 pooled):")
print("     L : freeze_fail step_fail(t0/t1/t2) shiftwin_fail   [nodes]")
seam = {}
for L in range(0, 18):
    fz = st = sw = 0; stt = [0, 0, 0]
    for (r, W) in levels[L]:
        w = W % 729; d1w = (w * u6) % 729
        Pcur = (W // P[L + 1]) % 729
        for t in (0, 1, 2):
            Wc = (W * G[L][t]) % M
            if Wc % 729 != w: fz += 1
            if (Wc - W) % P[L + 7] != (t * P[L + 1] * d1w) % P[L + 7]: stt[t] += 1; st += 1
            if ((Wc // P[L + 2]) % 243) != ((Pcur + t * d1w) // 3) % 243: sw += 1
    seam[L] = (fz, stt, sw)
    print(f"     {L:2d} : {fz:9d} {stt} {sw:13d}   [{len(levels[L])}]")
tot = sum(len(levels[L]) for L in range(12, 18)) * 3
print(f"[S3] levels 12..17 aggregate child checks: {tot}; "
      f"freeze/step/shift failures above seam = {sum(seam[L][0] for L in range(12,18))}/"
      f"{sum(sum(seam[L][1]) for L in range(12,18))}/{sum(seam[L][2] for L in range(12,18))}")

# ================= S4: feed well-definedness (Autopsy-1 probe) =================
def anchor(rk):
    best = (0, 0)
    for c in (0, 1, 4):
        k = v3(abs(rk - c))
        if k > best[1]: best = (c, k)
    return best
print("[S4] FEED probe: group level-L nodes by state; conflict = same state, same input t, different feed "
      "nu=row_(L+7)(4^child) i.e. different next state P' (verdict straddle = some member's nu==2, another's !=2 at t=0):")
VAR = ["V0=(w)", "V1=(w,P)", "V2=(+pin)", "V3=(+c)", "V4=(+c,k)"]
ex = []
for L in range(12, 19):
    rows = []
    for (r, W) in levels[L]:
        w = W % 729; Pc = (W // P[L + 1]) % 729; pin = r % 2187; c, k = anchor(r)
        Pch = []; nu0 = nu2 = None
        for t in (0, 1, 2):
            Wc = (W * G[L][t]) % M
            Pch.append((Wc // P[L + 2]) % 729)        # child pending window rows L+2..L+7 (needs feed)
            if t == 0: nu0 = digit(Wc, L + 7)
        rows.append([(w,), (w, Pc), (pin, w, Pc), (c, pin, w, Pc), (c, k, pin, w, Pc), Pch, nu0, r, W])
    line = f"     L={L:2d} nodes={len(rows):6d}: "
    for vi in range(5):
        grp = defaultdict(list)
        for row in rows: grp[row[vi]].append(row)
        coll = sum(1 for v in grp.values() if len(v) > 1)
        conf = stra = 0
        for v in grp.values():
            if len(v) < 2: continue
            if any(len({row[5][t] for row in v}) > 1 for t in (0, 1, 2)): conf += 1
            nus = {row[6] for row in v}
            if 2 in nus and len(nus) > 1: stra += 1
            if vi == 1 and len(ex) < 6 and conf and L in (12, 18):
                ex.append((L, v[0][7], v[1][7], v[0][5][0], v[1][5][0], v[0][6], v[1][6]))
        line += f"{VAR[vi]} grp/coll/conf" + ("" if vi != 1 else "/straddle") + f"={len(grp)}/{coll}/{conf}" + (f"/{stra}" if vi == 1 else "") + ("  " if vi < 4 else "")
    print(line)
for e in ex:
    print(f"     [example] L={e[0]} r1={e[1]} r2={e[2]} same-(w,P): child window(t=0) {e[3]} vs {e[4]}, feeds nu={e[5]} vs {e[6]}")

# ================= S5: bounded-suffix mask divergence on same-(w,P) pairs =================
def mask8(r, W, L):
    out = set(); stack = [(r, W, 0, ())]
    while stack:
        rr, WW, i, zs = stack.pop()
        if i == 8: out.add(zs); continue
        for t in (0, 1, 2):
            Wc = (WW * G[L + i][t]) % M
            if digit(Wc, L + i + 1) != 2:
                stack.append((rr + t * P[L + i], Wc, i + 1, zs + (t,)))
    return out
print("[S5] S_8 suffix-mask divergence on same-(w,P) colliding pairs (masks differ => state does not determine suffix behaviour):")
for L in (12, 15, 18):
    grp = defaultdict(list)
    for (r, W) in levels[L]:
        grp[(W % 729, (W // P[L + 1]) % 729)].append((r, W))
    pairs = [(v[0], v[1]) for v in grp.values() if len(v) > 1][:60]
    diff = 0
    for (r1, W1), (r2, W2) in pairs:
        if mask8(r1, W1, L) != mask8(r2, W2, L): diff += 1
    print(f"     L={L}: pairs tested {len(pairs)}, masks differ {diff}")

# ================= S6: wall-depth receipts (levels 7 -> 1005) =================
print("[S6] deep walks (pins from level-7 survivor classes) to level 1005 — per level: child_digit_shift(3t), "
      "kill rule on chosen live child, step law via D1, window freeze:")
Mq = P[1014]
pins = [0, 1, 4] + [r for r, _ in levels[7]][-2:]
for r0 in pins:
    r, W = r0, pow(4, r0, Mq)
    gL = pow(4, 3**7, Mq)
    cnt = shb = kb = stb = fzb = 0
    for L in range(7, 1005):
        d = digit(W, L + 1)
        for t in (0, 1, 2):
            Wc = (W * (1 if t == 0 else gL if t == 1 else gL * gL % Mq)) % Mq
            if digit(Wc, L + 1) != (d + t) % 3: shb += 1
        t = (2 - d + 1) % 3                                  # a live child
        Gt = 1 if t == 0 else gL if t == 1 else gL * gL % Mq
        Wc = (W * Gt) % Mq
        if digit(Wc, L + 1) == 2: kb += 1
        w = W % 729
        if (Wc - W) % P[L + 7] != (t * P[L + 1] * ((w * u6) % 729)) % P[L + 7]: stb += 1
        if Wc % 729 != w: fzb += 1
        r += t * P[L]; W = Wc; cnt += 1
        gL = gL * gL % Mq * gL % Mq                          # 4^(3^(L+1)) = (4^(3^L))^3
    print(f"     pin {r0:8d}: levels {cnt}, child_shift_fails {shb}, kill_fails {kb}, D1-step-law fails {stb}, freeze fails {fzb}")
tw = pow(4, 3**997, P[1006]) == pow(4, 3**7, P[1006]) and True
gchk = pow(4, 3**997, P[1006])
gL = pow(4, 3**7, Mq)
for L in range(7, 997): gL = gL * gL % Mq * gL % Mq
print(f"[S6] two-method at L=997: forward-cube g == direct pow: {gL % P[1006] == gchk}")

# ================= S7: spine-window feed identification + seam =================
print("[S7] spine-window u*-feed identification and its seam (zero-tail walks m = c + 3^k*j, c=0):")
for (k, j) in ((40, 822643), (10, 7), (12, 7)):
    m = j * 3**k
    Mn = P[2 * k + 12]
    Wm = pow(4, m, Mn)
    drop = next((i for i in range(2 * k + 12) if digit(Wm, i) == 2), -1)
    jV = (j * u60) % Mn
    feed_break = win_break = None
    for L in range(k, 2 * k + 2):
        if feed_break is None and digit(Wm, L + 7) != digit(jV, L + 6 - k): feed_break = L
        if win_break is None and (Wm // P[L + 1]) % 729 != (jV // P[L - k]) % 729: win_break = L
    rho = next((i for i in range(60) if digit((j * u60) % P[60], i) == 2), 60)
    print(f"     m = {j}*3^{k}: rho={rho} (>{k}? {rho > k}); drop={drop} (first-order pred {k+1+rho if rho<=k else 'INVALID'}; "
          f"quadratic pred {2*k+2}); window==j*V_c up to L={win_break if win_break is None else win_break-1} "
          f"(theory 2k-5={2*k-5}); feed==u*-stream up to L={feed_break if feed_break is None else feed_break-1} (theory 2k-6={2*k-6})")

# ================= S8: free-feed over-acceptance =================
print("[S8] free-feed probe: open kernel with FABRICATED feed nu=1, input t=0, from P=364 (=111111_3 window):")
Pc = 364
for step in range(4):
    d = Pc % 3
    Pc = ((Pc // 3) + 1 * 243) % 729
    print(f"     step {step}: d=P%3={d} (kill t*=(2-d)%3={(2-d)%3}; input 0 {'DIES' if (2-d)%3==0 else 'lives'}), P' = {Pc}")
print("     => (P=364, feed=1^inf) is an ACCEPTING FIXED POINT of the free-feed graph; no integer power realises")
print("        feed=1^inf (4^m is an integer => feed eventually 0), so free-feed enumeration OVER-ACCEPTS: unsound for C11.")

# summary line for the report
n18 = len(levels[18])
print(f"[SUMMARY] level-18 nodes {n18} vs |(w,P)|<=64*729=46656 bounded-window state space: forced collisions; "
      f"feed conflicts at every level 12..18 (see S4).")
