import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *
bad = [N for N in range(3, 61) if ustar_mod(N) != ustar_ref(N)]
print('mismatch N in 3..60:', bad)
print('digits:', digits_low(ustar_mod(12), 12))
