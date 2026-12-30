#!/usr/bin/env python3 -I
"""M8 extractor: for every unread distinct snapshot file write stmt/<stem>.<branch>.txt with
each declaration (axiom / theorem / lemma / def / abbrev / instance / structure / inductive):
line, keyword, name, exact statement text (from the keyword up to and excluding the proof
`:= by ...` / `:=` term), plus flags: sorry / axiom / native_decide / admit in code, and imports.
Usage: python3 -I extract.py <path-relative-to-clone> [...]"""
import sys, os, re
CLONE = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone"
OUTDIR = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/lean-map/M8/stmt"
os.makedirs(OUTDIR, exist_ok=True)
KW = re.compile(r"^(axiom|theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)")
FLAGS = re.compile(r"\b(sorry|admit|native_decide)\b")

def strip_comments(line):
    # remove a trailing line comment (naive: no string literals in these files)
    i = line.find("--")
    return line if i < 0 else line[:i]

def process(rel):
    full = os.path.join(CLONE, rel)
    raw = open(full, "rb").read().decode("utf-8", errors="replace").split("\n")
    if raw and raw[-1] == "":
        raw = raw[:-1]
    br = rel.split("/")[2][:6] if rel.count("/") >= 2 else "top"
    stem = os.path.basename(rel)[:-5] + "." + br
    out = []
    imports = []
    decls = []
    i = 0
    n = len(raw)
    while i < n:
        line = raw[i]
        code = strip_comments(line)
        m = re.match(r"^import\s+(\S+)", code)
        if m:
            imports.append(m.group(1))
        k = KW.match(code)
        if k and not code.startswith("  "):
            kw, name = k.group(1), k.group(2)
            start = i + 1
            buf = []
            j = i
            # accumulate until the top-level ':=' that ends the statement
            while j < n:
                c = strip_comments(raw[j])
                # find top-level ':=' outside brackets
                depth = 0
                cut = -1
                for idx, ch in enumerate(c):
                    if ch in "([{":
                        depth += 1
                    elif ch in ")]}":
                        depth -= 1
                    elif depth == 0 and c.startswith(":=", idx):
                        cut = idx
                        break
                if cut >= 0:
                    buf.append(c[:cut].rstrip())
                    break
                buf.append(c)
                j += 1
                if j - i > 60:
                    break
            stmt = " ".join(x.strip() for x in buf if x.strip())
            stmt = re.sub(r"\s+", " ", stmt).strip().rstrip(":").strip()
            decls.append((start, kw, name, stmt))
            i = j + 1
            continue
        i += 1
    flags = []
    for ln, line in enumerate(raw, 1):
        c = strip_comments(line)
        if FLAGS.search(c):
            flags.append((ln, line.strip()[:160]))
        if "set_option" in c and ("maxRecDepth" in c or "maxHeartbeats" in c):
            flags.append((ln, "OPTION " + line.strip()[:120]))
    with open(os.path.join(OUTDIR, stem + ".txt"), "w") as f:
        f.write("FILE %s LINES %d\n" % (rel, n))
        f.write("IMPORTS %s\n" % ", ".join(imports))
        for d in decls:
            f.write("%d\t%s\t%s\t%s\n" % d)
        f.write("FLAGS\n")
        for ln, t in flags:
            f.write("%d\t%s\n" % (ln, t))
    n_thm = sum(1 for d in decls if d[1] in ("theorem", "lemma"))
    n_ax = sum(1 for d in decls if d[1] == "axiom")
    n_def = sum(1 for d in decls if d[1] not in ("theorem", "lemma", "axiom"))
    n_sorry = sum(1 for ln, t in flags if t.startswith("sorry") or " sorry" in t)
    print("%s\tlines=%d\timports=%d\tthm=%d\tdef=%d\taxiom=%d\tflags=%d" % (stem, n, len(imports), n_thm, n_def, n_ax, len(flags)))

if __name__ == "__main__":
    for r in sys.argv[1:]:
        process(r)
