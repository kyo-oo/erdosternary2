# Operation 114, seat RC: check that every stand-in of the PC harness header is a byte-exact
# (whitespace-normalized) copy of the real declaration in erdos-clone.  The real location of each
# stand-in is taken from the citation comment above it in the harness header.
# Run: python3 -I check_standins.py <harness_header.lean> <erdos-clone>
import re
import sys

hdr, clone = sys.argv[1], sys.argv[2]
lines = open(hdr, encoding="utf-8").read().split("\n")
TOP = re.compile(r"^(def|axiom|theorem|instance|namespace|end|--|attribute|open|@\[)")
GST = "OPERATION-114-BREACH/session-3-20261229/gst-new/"
# stand-in name -> (file, first line) of the real declaration
REAL = {
    "GSTCanonicalSevenAxisBridge.digit3": ("GSTCanonicalSevenAxisBridge.lean", 22), "GSTCanonicalSevenAxisBridge.carry4": ("GSTCanonicalSevenAxisBridge.lean", 25),
    "GSTU2DEventTransport.HappyCell": ("GSTU2DEventTransport.lean", 11), "gstDigitS": ("ErdosTernary2.lean", 8993),
    "gstNavigationConstant": ("ErdosTernary2.lean", 5102), "noTernaryTwo": ("ErdosTernary2.lean", 148),
    "hasTernaryTwo": ("ErdosTernary2.lean", 195), "GSTClimbInfiniteFamily.CantorianPower": ("GSTClimbInfiniteFamily.lean", 390),
    "GSTInfiniteFourPowerNavigation.four_power_happy_climb": ("GSTInfiniteFourPowerNavigation.lean", 141),
    "gst_pow4_mod3_oneS": ("ErdosTernary2.lean", 12387), "hasTernaryTwo_of_digit": ("ErdosTernary2.lean", 3414),
    "has_two_imp_not_no_two": ("ErdosTernary2.lean", 661),
    "GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit": ("GSTClimbInfiniteFamily.lean", 405),
    "GSTBladeWave.wave_digit_periodic": ("GSTBladeWave.lean", 252),
    "op114_s4_navigation_digit_is_power_digit": (GST + "S4OdometerCutLaw.lean", 20),
    "op114_s4_odometer_law": (GST + "S4OdometerCutLaw.lean", 43),
    "op114_s4_trit_splitS": (GST + "S4OdometerCutLaw.lean", 59),
    "c": ("ErdosTernary2.lean", 255), "lte_identity": ("ErdosTernary2.lean", 371),
    "c_mod9": ("ErdosTernary2.lean", 424), "c_mod3": ("ErdosTernary2.lean", 435),
}


def block(ls, start):
    out, i = [ls[start]], start + 1
    while i < len(ls) and ls[i].strip() != "" and not TOP.match(ls[i]):
        out.append(ls[i]); i += 1
    return "\n".join(out)


def norm(s, statement_only, name):
    s = "\n".join(l.split("--")[0] for l in s.split("\n"))
    if statement_only:
        s = s.split(":=", 1)[0]
    s = s.replace("GSTCanonicalSevenAxisBridge.", "")
    s = re.sub(r"^(axiom|theorem|def) +[A-Za-z0-9_.]+", lambda m: "def " + name, s, count=1)
    return re.sub(r"\s+", " ", s).strip()


ok = bad = 0
stack = []
for idx, l in enumerate(lines):
    if l.startswith("namespace "):
        stack.append(l[len("namespace "):].strip()); continue
    if l.startswith("end "):
        stack.pop(); continue
    m = re.match(r"^(def|axiom) +([A-Za-z0-9_.]+)", l)
    if not m:
        continue
    kind, name = m.group(1), m.group(2)
    full = f"{'.'.join(stack)}.{name}" if stack else name
    if full not in REAL:
        print(f"NOTABLE   {full}"); bad += 1; continue
    f, ln = REAL[full]
    real_lines = open(f"{clone}/{f}", encoding="utf-8").read().split("\n")
    a = norm(block(lines, idx), kind == "axiom", full)
    b = norm(block(real_lines, ln - 1), kind == "axiom", full)
    if a == b:
        ok += 1; print(f"OK       {full:58s} {f.split('/')[-1]}:{ln}")
    else:
        bad += 1; print(f"DIFF     {full:58s} {f.split('/')[-1]}:{ln}\n   stand-in: {a[:170]}\n   real:     {b[:170]}")
print(f"stand-ins checked: {ok + bad}, exact: {ok}, differing: {bad}")
sys.exit(1 if bad else 0)
