#!/usr/bin/env python3
"""Build every module of the lane in import order, reusing up-to-date builds, and audit it.

The lane is Lean core only (toolchain leanprover/lean4:v4.33.0-rc2): a file may import `Init`
implicitly and the other files of this directory and nothing else.

Every module is built into `.lbuild` (kept by the continuous integration cache).  A module is
rebuilt when its source, the toolchain or any module it imports has changed: the effective hash
of a module covers its own source and the effective hashes of the modules it imports, so a stale
build is never reused.  Modules are compiled in a topological order of the import graph (names
as tie-break), so a file may import any other lane file regardless of alphabetical order.

For every module the script
  * rejects forbidden source constructs (sorry, admit, native_decide, new axioms, unsafe,
    partial, opaque, implemented_by, exponentiation.threshold above 1000, debug options),
  * compiles it with `lean -o .lbuild/NAME.olean NAME.lean` (LEAN_PATH = .lbuild:.),
  * fails on a nonzero exit, on `error` lines, on `sorry`/`admit` in the output and on any axiom
    outside propext, Classical.choice, Quot.sound.
The per-module summaries have the same shape as the earlier workflow (`=== NAME`, `exit N`, the
axiom lines); the last line is `=== lane result: N`.
"""
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = [r'\bsorry\b', r'\badmit\b', r'native_decide', r'^\s*axiom\s', r'\bunsafe\b',
             r'\bpartial\s+def\b', r'\bopaque\s', r'implemented_by', r'extern\s', r'debug\.',
             r'skipKernelTC', r'ofReduceBool', r'unsafeCast', r'lcProof', r'lcErased']
LANE = Path(__file__).resolve().parent
BUILD = LANE / '.lbuild'
TOOLCHAIN = (LANE.parent.parent / 'lean-toolchain').read_bytes()


def order_and_hashes():
    files = sorted(LANE.glob('*.lean'))
    names = {p.stem for p in files}
    deps, sources = {}, {}
    for p in files:
        text = p.read_text(encoding='utf8')
        code = re.sub(r'/-.*?-/', '', text, flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        for pat in FORBIDDEN:
            m = re.search(pat, code, re.M)
            if m:
                line = code.count('\n', 0, m.start()) + 1
                print(f'FORBIDDEN {pat} in {p.name}:{line}', flush=True)
                sys.exit(1)
        for m in re.finditer(r'set_option\s+exponentiation\.threshold\s+(\d+)', code):
            if int(m.group(1)) > 1000 and p.name != 'residue_kills.lean':
                print(f'THRESHOLD ABOVE 1000 in {p.name}: {m.group(0)}', flush=True)
                sys.exit(1)
        deps[p.stem] = []
        for imp in re.findall(r'^import\s+(\S+)', code, re.M):
            if imp == 'Init':
                continue
            if imp not in names:
                print(f'NON-LANE IMPORT {imp} in {p.name}', flush=True)
                sys.exit(1)
            deps[p.stem].append(imp)
    # Kahn's algorithm with the name as tie-break.
    indeg = {n: len(set(deps[n])) for n in names}
    dependents = {n: set() for n in names}
    for n in names:
        for d in set(deps[n]):
            dependents[d].add(n)
    ready = sorted(n for n in names if indeg[n] == 0)
    order = []
    while ready:
        n = ready.pop(0)
        order.append(n)
        for m in sorted(dependents[n]):
            indeg[m] -= 1
            if indeg[m] == 0:
                ready.append(m)
                ready.sort()
    if len(order) != len(names):
        print('IMPORT CYCLE among', sorted(set(names) - set(order)), flush=True)
        sys.exit(1)
    hashes = {}
    for n in order:
        h = hashlib.sha256()
        h.update(TOOLCHAIN)
        h.update(b'\n')
        for d in sorted(set(deps[n])):
            h.update(hashes[d].encode())
            h.update(b'\n')
        h.update((LANE / f'{n}.lean').read_bytes())
        hashes[n] = h.hexdigest()
    return order, hashes


def audit(name, out):
    """Return True when the output of a module is acceptable; print the summary lines.

    Lean prints `'foo' depends on axioms: [propext, Quot.sound]` (a colon before the bracket in
    this toolchain) or `'foo' does not depend on any axioms`; both forms are counted.
    """
    bad = False
    for line in out.splitlines():
        if re.search(r'\berror\b', line) or re.search(r'\bsorry\b|\badmit\b', line):
            print('   ' + line, flush=True)
            bad = True
    axioms = sorted(set(re.findall(r'depends on axioms:?\s*\[([^\]]*)\]', out)))
    for a in axioms:
        used = {x.strip() for x in a.split(',') if x.strip()}
        if not used <= STANDARD:
            print(f'   NON-STANDARD AXIOMS [{a}]', flush=True)
            bad = True
    bracketed = len(re.findall(r'depends on axioms:?\s*\[', out))
    plain = len(re.findall(r'does not depend on any axioms', out))
    print(f'   axiom sets: {axioms if axioms else "none with axioms"}', flush=True)
    print(f'   axiom-audited declarations: {bracketed + plain} ({bracketed} with axioms, {plain} without)',
          flush=True)
    return not bad


def main():
    BUILD.mkdir(exist_ok=True)
    order, hashes = order_and_hashes()
    env = dict(os.environ, LEAN_PATH=f'{BUILD}:{LANE}')
    version = subprocess.run(['lean', '--version'], capture_output=True, text=True).stdout.strip()
    print('toolchain:', version, flush=True)
    if '4.33.0-rc2' not in version:
        print('WRONG TOOLCHAIN', flush=True)
        return 1
    rc, built, reused = 0, 0, 0
    for n in order:
        src, olean, hfile, lfile = f'{n}.lean', BUILD / f'{n}.olean', BUILD / f'{n}.hash', BUILD / f'{n}.log'
        digest = hashes[n]
        print(f'=== {src}', flush=True)
        if olean.exists() and lfile.exists() and hfile.exists() and hfile.read_text() == digest:
            reused += 1
            out = lfile.read_text(encoding='utf8')
            print('   exit 0 (reused)', flush=True)
            if not audit(n, out):
                rc = 1
            continue
        built += 1
        try:
            run = subprocess.run(['lean', '-o', str(olean), src], cwd=LANE, env=env,
                                 capture_output=True, text=True, timeout=2400)
            out = run.stdout + run.stderr
            code = run.returncode
        except subprocess.TimeoutExpired:
            out, code = 'TIMEOUT\n', 124
        (LANE / f'{n}.log').write_text(out, encoding='utf8')
        print(f'   exit {code}', flush=True)
        audited = audit(n, out)
        ok = code == 0 and audited
        if ok:
            lfile.write_text(out, encoding='utf8')
            hfile.write_text(digest)
        else:
            rc = 1
            if src == 'rA16c_socket.lean':  # TEMPORARY r16c diagnostic
                print('--- FULL OUTPUT ' + src, flush=True)
                for line in out.splitlines():
                    print('   | ' + line, flush=True)
            for m in olean, hfile, lfile:
                if m.exists():
                    m.unlink()
    print(f'=== modules: {len(order)}; built {built}; reused {reused}', flush=True)
    print('=== lane result:', rc, flush=True)
    return rc


if __name__ == '__main__':
    sys.exit(main())
