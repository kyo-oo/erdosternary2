#!/usr/bin/env python3 -I
"""F02 Part 1: carry formula for 4Y = Y + 3Y, quiet-input simplification, and the
classification of quiet Y with 4Y + c quiet for c in {0,1,2,3}.
All decisions on exact integers."""
import sys

def digits(x, n):
    return [(x // 3**p) % 3 for p in range(n)]

def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def shift_add(Y, n):
    """digits of 4Y by the carry recursion, n columns; returns (digits, list of carries C_0..C_n)"""
    d = [(Y // 3**p) % 3 for p in range(n)]
    C = 0
    out = []
    carries = [0]
    for p in range(n):
        prev = d[p-1] if p >= 1 else 0
        T = C + d[p] + prev
        out.append(T % 3)
        C = T // 3
        carries.append(C)
    return out, carries

def lang_pred(w, c):
    """regular-language predicate on LSB-first digit word w (list of 0/1, high zeros implicit)."""
    no11 = all(not (w[i] == 1 and w[i+1] == 1) for i in range(len(w)-1))
    if c == 0:
        return no11
    if c == 1:
        return w[0] == 0 and no11
    if c == 2:
        return False
    if c == 3:
        return w[0] == 0 and w[1] == 0 and no11

def main():
    out = []
    # (A) carry formula, ALL Y < 3^8 (incl. non-quiet), 20 columns
    bad = 0
    for Y in range(3**8):
        sa, car = shift_add(Y, 20)
        if sa != digits(4*Y, 20):
            bad += 1
        if car[-1] != 0:
            bad += 1
    out.append(f"[A] carry formula vs direct 4Y, all Y < 3^8, 20 columns: mismatches = {bad}")
    # (B) quiet-input simplification: all carries vanish, digit_p = d_p + d_{p-1}
    nq = 0; bad = 0
    for Y in range(3**12):
        if not quiet(Y):
            continue
        nq += 1
        sa, car = shift_add(Y, 14)
        d = digits(Y, 14)
        if any(c != 0 for c in car):
            bad += 1
        if sa != [(d[p] + (d[p-1] if p >= 1 else 0)) % 3 for p in range(14)]:
            bad += 1
        # 4Y quiet iff no 11
        if quiet(4*Y) != lang_pred(d, 0):
            bad += 1
    out.append(f"[B] quiet Y < 3^12: count = {nq}, mismatches (carry nonzero / digit / no11) = {bad}")
    # (C) classification for c = 0..3
    for c in range(4):
        cnt = 0; bad = 0
        for Y in range(3**12):
            if not quiet(Y):
                continue
            d = digits(Y, 12)
            q = quiet(4*Y + c)
            lp = lang_pred(d, c)
            if q != lp:
                bad += 1
            if q:
                cnt += 1
        out.append(f"[C] c={c}: quiet Y<3^12 with 4Y+c quiet = {cnt}; language mismatches = {bad}")
    # also check the brief's claim "carry into column p equals d_{p-1}(Y)" for quiet Y
    bad = 0
    for Y in range(3**12):
        if not quiet(Y):
            continue
        sa, car = shift_add(Y, 14)
        d = digits(Y, 14)
        # claim: C_p = d_{p-1} for p>=1
        if any(car[p] != d[p-1] for p in range(1, 13)):
            bad += 1
    out.append(f"[D] brief's claim C_p = d_{{p-1}} for quiet Y: quiet Y (of {nq}) violating it = {bad}; e.g. Y=1: carries={shift_add(1,4)[1]}")
    # (E) 3-adic side note: the unique Y in Z_3 with 4Y+2 quiet is -1/2 = ...1111_3 ; check digits of 4Y+2 for Y_n = (3^n-1)/2
    for n in (6, 9):
        Yn = (3**n - 1)//2
        out.append(f"[E] Y_n=(3^{n}-1)/2 (digits all 1): low {n} digits of 4Y_n+2 quiet? {quiet((4*Yn+2) % 3**n)} ; of 4Y_n+3: {quiet((4*Yn+3) % 3**n)}")
    txt = "\n".join(out)
    print(txt)
    open(sys.argv[1], 'w').write(txt + "\n")

main()
