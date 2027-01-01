#!/usr/bin/env python3
"""run_all_checks.py — run every exact-arithmetic check script of the lane and summarise.

usage: python3 -I run_all_checks.py [script ...]

Every `*_check.py` of this directory (or the scripts named on the command line) is run with
`python3 -I` from a scratch directory, so that no script imports anything from this directory.
For every script one line is printed: the name, the MATCH count, the MISMATCH count and the exit
code, as read from the script's own summary line.  The exit code of this runner is 0 exactly when
every script exits with 0 and reports no mismatch.
"""
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def parse_summary(stdout):
    """The MATCH and MISMATCH counts of a check script's output (None when not reported)."""
    lines = [ln for ln in stdout.splitlines() if ln.strip()]
    match = None
    mismatch = None
    summary = None
    for ln in lines:
        if re.search(r'MISMATCH', ln, re.I) and re.search(r'\d', ln):
            summary = ln
    if summary is not None:
        m = re.search(r'(?<!MIS)MATCH\D{0,8}(\d+)', summary, re.I)
        if m:
            match = int(m.group(1))
        x = re.search(r'MISMATCH\D{0,8}(\d+)', summary, re.I)
        if x:
            mismatch = int(x.group(1))
    if match is None:
        # the summary line carries the mismatch count only: add the per-check MATCH counts
        total = 0
        for ln in lines:
            if ln is summary:
                continue
            m = re.search(r'(?<!MIS)MATCH\D{0,3}(\d+)', ln, re.I)
            if m:
                total += int(m.group(1))
        match = total if total else None
    return match, mismatch


def run_one(path):
    name = os.path.basename(path)
    with tempfile.TemporaryDirectory() as scratch:
        proc = subprocess.run([sys.executable, '-I', path], cwd=scratch, capture_output=True, text=True)
    match, mismatch = parse_summary(proc.stdout)
    if mismatch is None and proc.returncode != 0:
        mismatch = -1
    return name, match, mismatch, proc.returncode


def main(argv):
    if len(argv) > 1:
        scripts = [os.path.abspath(a) for a in argv[1:]]
    else:
        scripts = sorted(os.path.join(HERE, f) for f in os.listdir(HERE) if f.endswith('_check.py'))
    bad = 0
    print('%-18s %12s %10s %6s' % ('script', 'MATCH', 'MISMATCH', 'exit'))
    total_match = 0
    for path in scripts:
        name, match, mismatch, code = run_one(path)
        if match is not None:
            total_match += match
        if code != 0 or (mismatch or 0) != 0:
            bad += 1
        print('%-18s %12s %10s %6d' % (name, match if match is not None else '-', mismatch if mismatch is not None else '-', code))
    print('%d scripts, %d with a nonzero exit code or a mismatch; MATCH total %d' %
          (len(scripts), bad, total_match))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
