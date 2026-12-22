# A14 part 1 — ADVERSARIAL re-verification of the packet lifetime law (I13 receipts)
#   law: packet rows [a,b] born at t0 share deficit delta = pDef t0 a = 3^a - (2^t0 mod 3^a);
#   row r lives exactly while 2^h*delta < 3^r  (alive for all h < h*, dead at h* = min{h: 2^h*delta >= 3^r});
#   peels bottom-first (h* strictly increasing in r), <= 1 row per doubling.
#   Also: inverse-age oracle  t0 = N - v2(3^r - 2^N mod 3^r), window claim v < 2r.
# Exact big-int. Two INDEPENDENT digit implementations cross-checked. Fresh RNG (not I13's).
import random

TMAX = 60            # audit window t <= 60
RMAX = 40            # 2^60 has 38 trits; pad

def mDig(t, r):                      # path A: big-int
    return (2**t // 3**r) % 3
def mDig_mod(t, r):                  # path B: modular, independent
    return (pow(2, t, 3**(r+1)) // 3**r) % 3
def pDef(t, a):
    return 3**a - (2**t % 3**a)
def v2(n):
    return (n & -n).bit_length() - 1 if n else 0

# cross-check the two digit paths on a fresh random sample
random.seed(0xA14)
bad = 0
for _ in range(20000):
    t = random.randint(1, TMAX + 60); r = random.randint(0, RMAX)
    if mDig(t, r) != mDig_mod(t, r): bad += 1
print(f"[1a] digit-path cross-check (20k random (t,r), t<=120): mismatches = {bad}")

# enumerate ALL packet births (exact I13 def isPacketBirth), t0 in 1..60
def packets(t0):
    """maximal runs [a,b] of rows that are 2 at t0 with EVERY row a fresh create
       (mDig(t0-1,r)!=2); boundary rows a-1 (if a>0) and b+1 not 2 at t0."""
    out, stale = [], 0
    r = 0
    while r <= RMAX:
        if mDig(t0, r) == 2:
            a = r
            while r + 1 <= RMAX and mDig(t0, r + 1) == 2:
                r += 1
            b = r
            fresh = all(mDig(t0 - 1, q) != 2 for q in range(a, b + 1))
            if not fresh:
                stale += 1
            else:
                out.append((a, b))
        r += 1
    return out, stale

tot_a1 = 0; tot_pairs = 0; fails = []; peel_fail = []; killrate_fail = []
stale_runs = 0; rebirth = 0
for t0 in range(1, TMAX + 1):
    pks, stale = packets(t0)
    stale_runs += stale
    for (a, b) in pks:
        if a >= 1:
            tot_a1 += 1
        else:
            continue          # row-0 faucet: I13 separates it; law degenerates at a=0
        delta = pDef(t0, a)
        prev_h = None
        for r in range(a, b + 1):
            tot_pairs += 1
            hs = 0
            while 2**hs * delta < 3**r:
                hs += 1
            # live-through + death-visibility (and iff on h in [0, hs])
            for h in range(0, hs):
                if mDig(t0 + h, r) != 2:      # alive: 2^h*delta < 3^r
                    fails.append((t0, a, b, r, h, 'alive-not-2'))
            if mDig(t0 + hs, r) == 2:          # dead at exactly h*
                fails.append((t0, a, b, r, hs, 'dead-at-h*'))
            if (2**(hs - 1) * delta >= 3**r) if hs >= 1 else False:
                fails.append((t0, a, b, r, hs, 'h*-not-minimal'))
            # rebirth observation within +6 of death (new packet, not same life)
            for h in range(hs + 1, hs + 7):
                if mDig(t0 + h, r) == 2:
                    rebirth += 1
                    break
            # peeling: h* strictly increasing in r
            if prev_h is not None and hs <= prev_h:
                peel_fail.append((t0, a, b, r, prev_h, hs))
            prev_h = hs
        # <= 1 row dies per doubling (over rows a..b)
        for h in range(0, (prev_h or 0) + 2):
            dying = [r for r in range(a, b + 1)
                     if 2**h * delta < 3**r <= 2**(h + 1) * delta]
            if len(dying) > 1:
                killrate_fail.append((t0, a, b, h, dying))

print(f"[1b] births (t0<=60): packets a>=1 = {tot_a1}, all packets incl. row-0 = "
      f"{tot_a1 + sum(1 for t0 in range(1,TMAX+1) for (a,b) in packets(t0)[0] if a==0)}, "
      f"(packet,row) pairs a>=1 = {tot_pairs}; stale-2-runs (no certificate) = {stale_runs}")
print(f"[1c] lifetime law 2^h*delta<3^r on ALL certified packets a>=1 (live-through h<h*; "
      f"death exactly at h*; h* minimal): FAILS = {len(fails)}  {fails[:5]}")
print(f"[1d] peels bottom-first (h* strictly increasing): FAILS = {len(peel_fail)}")
print(f"[1e] <=1 row killed per doubling: FAILS = {len(killrate_fail)}")
print(f"[1f] row rebirths within +6 of death (new certificates, informational): {rebirth}")

# row-0 faucet: delta at a=0 is 3^0-0=1; 2^h*1 < 3^0 never -> row 0 lives 0 extra edges
r0 = [(t0,) for t0 in range(1, TMAX + 1) if mDig(t0, 0) == 2]
print(f"[1g] row-0 faucet: creates at odd t (t<=60): {len(r0)} (law degenerates at a=0: delta=1, never <1) "
      f"-> I13 correctly separates row 0")

# inverse-age oracle (I13 stmt inverse_age_oracle + age_window_finite v < 2r)
inv_ok = 0; inv_fail = []; win_fail = []; cnt2 = 0
for N in range(1, TMAX + 1):
    for r in range(1, RMAX + 1):
        if mDig(N, r) == 2:
            cnt2 += 1
            x = 3**r - (2**N % 3**r)
            v = v2(x)
            t0 = N - v
            # claimed: isCreate r t0 and the run is unbroken back to t0; 2^v <= x
            ok = (t0 >= 1 and mDig(t0, r) == 2 and mDig(t0 - 1, r) != 2
                  and all(mDig(tau, r) == 2 for tau in range(t0, N + 1))
                  and 2**v <= x)
            if not ok: inv_fail.append((N, r, v, t0))
            else: inv_ok += 1
            if not (v < 2 * r): win_fail.append((N, r, v))
print(f"[1h] inverse-age oracle: verified {inv_ok}/{cnt2} (digit-2 cells (N,r), N<=60, r>=1); "
      f"fails = {len(inv_fail)} {inv_fail[:3]}")
print(f"[1i] age window v2(3^r - 2^N mod 3^r) < 2r: FAILS = {len(win_fail)} {win_fail[:3]}")

# fresh random spot re-verification (independent draw, modular path only)
random.seed(0xBEEF)
sp = 0; spf = []
for _ in range(5000):
    t0 = random.randint(1, TMAX); a = random.randint(1, 8); b = a + random.randint(0, 3)
    # only test if this really is a packet birth
    if not (all(mDig_mod(t0, q) == 2 and mDig_mod(t0-1, q) != 2 for q in range(a, b+1))
            and mDig_mod(t0, a-1) != 2 and mDig_mod(t0, b+1) != 2):
        continue
    sp += 1
    delta = 3**a - (pow(2, t0, 3**a))
    for r in range(a, b+1):
        hs = 0
        while 2**hs * delta < 3**r: hs += 1
        for h in range(0, hs + 1):            # alive offsets + the death row only
            if (mDig_mod(t0+h, r) == 2) != (h < hs):
                spf.append((t0, a, b, r, h))
print(f"[1j] FRESH random packet spot-checks (modular path): packets hit = {sp}, FAILS = {len(spf)}")
