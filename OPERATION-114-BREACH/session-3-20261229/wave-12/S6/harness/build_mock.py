import re, sys
body = open('/tmp/s6work/body.lean').read()
open('/tmp/s6work/S6Mock.lean', 'w').write(open('/tmp/s6work/mock-header.lean').read() + body + open('/tmp/s6work/axioms.lean').read())
