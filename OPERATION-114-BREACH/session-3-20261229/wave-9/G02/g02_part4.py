"""G02 part 4: Navigation inversion / lift (charter item 5): is the monolith's conditional proposition
GSTPrefixOneNavigationLift true?  Is the full Navigation-witness theorem true?  Is the descent direction true?
Exact integers.  Run: python3 -I g02_part4.py
monolith: gstNavigationConstant s b = (4^(3^s b) - 1)/3^(s+1)  [integer division; exact]
          GSTNavigationWitness R  <->  exists j, digit_j(R) = 2 and gstCarry R j in {0, 3}
"""
def digit(x, p):
    return (x // 3 ** p) % 3

def carry(R, p):
    return (4 * (R % 3 ** p)) // 3 ** p

def Q(s, b):
    return (4 ** (3 ** s * b) - 1) // 3 ** (s + 1)

def witness(R):
    n = 0
    while 3 ** n <= R:
        n += 1
    for j in range(n):
        if digit(R, j) == 2 and carry(R, j) in (0, 3):
            return True
    return False

def first_witness(R):
    n = 0
    while 3 ** n <= R:
        n += 1
    for j in range(n):
        if digit(R, j) == 2 and carry(R, j) in (0, 3):
            return j
    return None

# (L) lift  child -> parent : Witness(Q_{s+1}(n)) => Witness(Q_s(1+3n))
totL = okL = 0; badL = []
# (D) descent parent -> child : Witness(Q_s(1+3n)) => Witness(Q_{s+1}(n))
totD = okD = 0; badD = []
# (W) full witness theorem: s>=1, b>=1, 3 !| b, (s>=2 or b>1) -> Witness(Q_s(b))
totW = okW = 0; badW = []
for s in (1, 2, 3):
    for n in range(1, 121):
        child, parent = Q(s + 1, n), Q(s, 1 + 3 * n)
        wc, wp = witness(child), witness(parent)
        if wc:
            totL += 1; okL += wp
            if not wp and len(badL) < 5:
                badL.append((s, n))
        if wp:
            totD += 1; okD += wc
            if not wc and len(badD) < 5:
                badD.append((s, n, first_witness(parent)))
for s in (1, 2, 3, 4):
    for b in range(1, 61):
        if b % 3 == 0 or (s < 2 and b == 1):
            continue
        totW += 1; okW += witness(Q(s, b))
        if not witness(Q(s, b)) and len(badW) < 5:
            badW.append((s, b))
print("(L) lift  Witness(Q_{s+1}(n)) => Witness(Q_s(1+3n)) : s=1..3, n=1..120 -> %d/%d ; failures %s" % (okL, totL, badL))
print("(D) descent Witness(Q_s(1+3n)) => Witness(Q_{s+1}(n)) : s=1..3, n=1..120 -> %d/%d ; failures (s,n,first parent witness row) %s" % (okD, totD, badD))
print("(W) full witness theorem (s=1..4, b<=60, 3!|b, s>=2 or b>1) -> %d/%d ; failures %s" % (okW, totW, badW))
# the s=0 picture (excluded by the monolith): Q_0(b) = (4^b-1)/3
bad0 = [(b, first_witness(Q(0, b))) for b in range(1, 200) if b % 3 and not witness(Q(0, b))]
print("(W0) scale 0: b<=199, 3!|b, not Witness(Q_0(b)): %d ; least %s" % (len(bad0), bad0[:4]))
