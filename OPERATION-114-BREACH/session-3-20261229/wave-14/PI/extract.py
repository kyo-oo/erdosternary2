#!/usr/bin/env python3
"""Extract theorem/lemma/def statements (no proofs) from a Lean file.
Usage: python3 -I extract.py FILE [MAXLINES_PER_STMT]
For each declaration prints the preceding -- doc comments (1 line), then every line
from the header up to and including the first line containing ':=' (the proof start).
"""
import sys, re

path = sys.argv[1]
maxl = int(sys.argv[2]) if len(sys.argv) > 2 else 16
lines = open(path, encoding='utf-8').read().split('\n')
hdr = re.compile(r'^(theorem|lemma|def|abbrev|instance|structure) ([^\s:(]+)')
starts = []
for i, l in enumerate(lines):
    if hdr.match(l):
        starts.append(i)
starts.append(len(lines))
for a, b in zip(starts, starts[1:]):
    m = hdr.match(lines[a])
    kind, name = m.group(1), m.group(2)
    doc = []
    j = a - 1
    while j >= 0 and lines[j].startswith('--'):
        doc.insert(0, lines[j]); j -= 1
    doc_txt = ' '.join(d.lstrip('/- ').strip() for d in doc)
    doc_txt = re.sub(r'\s+', ' ', doc_txt)
    print(f"L{a+1} {kind} {name}")
    if doc_txt.strip():
        print("   DOC:", doc_txt[:260])
    out = []
    for k in range(a, min(b, a + maxl)):
        out.append(lines[k][:200])
        if ':=' in lines[k]:
            break
    for l in out:
        print("   ", l)
    if a + len(out) < b and ':=' not in lines[a + len(out) - 1]:
        print(f"    ... (statement continues; decl spans {b-a} lines)")
