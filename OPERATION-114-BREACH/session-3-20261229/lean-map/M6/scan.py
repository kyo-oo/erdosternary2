import subprocess, sys, re, os
root = sys.argv[1]
batch = [l.strip() for l in open(sys.argv[2]) if l.strip()]
pat = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*(theorem|lemma|def|abbrev|structure|inductive|axiom|instance|class|opaque|noncomputable def)\b')
for f in batch:
    txt = open(os.path.join(root, f), encoding='utf-8').read()
    lines = txt.split('\n')
    if lines and lines[-1] == '': lines = lines[:-1]
    imports = [l.strip() for l in lines if l.strip().startswith('import ')]
    decls = [(i+1, l.strip()) for i, l in enumerate(lines) if pat.match(l)]
    sorry = [(i+1) for i, l in enumerate(lines) if re.search(r'\bsorry\b', l)]
    nd = [(i+1) for i, l in enumerate(lines) if 'native_decide' in l]
    so = [l.strip() for l in lines if 'set_option' in l]
    ax = [(i+1) for i, l in enumerate(lines) if re.search(r'^\s*axiom\b', l)]
    print(f"### {f} | {len(lines)} lines | decls={len(decls)} sorry={len(sorry)} native_decide={len(nd)} axiom={len(ax)}")
    print("  imports:", '; '.join(imports))
    for s in so: print("  set_option:", s)
    for ln, l in sorry: print(f"  SORRY L{ln}: {l[:150]}")
    for ln, l in nd: print(f"  NATIVE_DECIDE L{ln}: {l[:150]}")
    for ln, l in decls: print(f"  L{ln}: {l[:230]}")
