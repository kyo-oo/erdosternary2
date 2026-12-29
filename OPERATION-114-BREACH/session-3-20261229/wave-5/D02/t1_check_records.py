import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *
for n in (7, 679, 3495775, 2729236):
    a = digits_low((n * ustar_mod(50)) % 3 ** 50, 50)
    b = digits_low((n * ustar_ref(50)) % 3 ** 50, 50)
    D = a.index(2)
    print('n=%d  D=%d  (series==ref: %s)  digits[0..D+3]=%s' % (n, D, a == b, a[:D + 4]))
