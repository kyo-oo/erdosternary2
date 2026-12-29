import sys, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, no11
# (a) K=1 mod 9, 4^K quiet mod 3^9  =>  4^(3K) mod 81 == 64
a=[K for K in range(1,3**8,9) if quiet(pow(4,K,3**9))]
print("K=1 mod 9 with 4^K quiet mod 3^9 (<3^8):",len(a)," all have 4^(3K)=64 mod 81:",all(pow(4,3*K,81)==64 for K in a))
# (b) K=6 mod 9 => 4^(3K) = 55 mod 81
print("K=6 mod 9 => 4^(3K)=55 mod 81:", all(pow(4,3*K,81)==55 for K in range(6,3**6,9)))
# (c) K=7 mod 9 => 4^K loud mod 81
print("K=7 mod 9 => 4^K mod 81 in {58,67,76}:", sorted(set(pow(4,K,81) for K in range(7,3**6,9))))
# F_0 quiet units: 4Y^3 quiet <=> Y^3 has no adjacent 1s
F0u,F1u=pickle.load(open('F_units.pkl','rb'))
Q=[n for n in F0u if quiet(n)]
print("quiet F_0 units:",len(Q)," with no11(Y^3):",len([n for n in Q if no11(n**3)])," with 4Y^3 quiet:",len([n for n in Q if quiet(4*n**3)]),
      " identical sets:", set(n for n in Q if no11(n**3))==set(n for n in Q if quiet(4*n**3)))
# all F_0 units (loud or quiet): same equivalence?
print("all F_0 units: no11(Y^3) <=> 4Y^3 quiet:", all(no11(n**3)==quiet(4*n**3) for n in F0u))
