# Seat S5 exploration of law (a): which exact statement holds?
def dig(x, p): return (x // 3**p) % 3
def H(m): return (64**m - 1) // 63
# jump_q(m) := (E % (252*3^(q+1)) - E % (252*3^q)) / (252*3^q)  (should be digit_q(H))
bad = 0
for m in range(0, 400):
    E = 4**(1 + 3*m); h = H(m)
    for q in range(0, 8):
        j = (E % (252*3**(q+1)) - E % (252*3**q)) // (252*3**q)
        if j != dig(h, q): bad += 1
print("jump_q == digit_q(H) violations:", bad)
# Test candidate relations between digit_r(E) and digit_q(H)
for (r, q) in [(5,3),(5,5),(3,3),(3,1),(5,1),(4,2),(q:=7,3)]:
    viol = [m for m in range(400) if (dig(4**(1+3*m), r) == 2) != (dig(H(m), q) == 2)]
    print(f"digit_{r}(E)=2 <=> digit_{q}(H)=2 : violations {len(viol)} e.g. {viol[:6]}")
# general: for each r, which q make digit_r(E)=2 <=> digit_q(H)=2 hold for m<400?
for r in range(2, 10):
    ok = [q for q in range(0, 10) if all((dig(4**(1+3*m), r) == 2) == (dig(H(m), q) == 2) for m in range(400))]
    print("r", r, "matching q:", ok)
