# PG harness generator.  Builds HarnessPG.lean (seat directory only): verbatim definition copies + axiom
# stand-ins whose statements are extracted PROGRAMMATICALLY from the real sources (so they cannot drift).
# Usage: python3 -I mk_harness.py
import re, subprocess, sys
CL = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone"
G = CL + "/OPERATION-114-BREACH/session-3-20261229/gst-new"
def src(path, git=False):
    if git: return subprocess.run(["git", "-C", CL, "show", "HEAD:" + path], capture_output=True, text=True).stdout
    return open(path).read()
MONO = [("ErdosTernary2.lean", src("ErdosTernary2.lean", True))]
def blockany(text, kind, name):
    lines = text.split("\n")
    for i, l in enumerate(lines):
        if re.match(r"^%s %s\b" % (kind, re.escape(name)), l):
            return l
    raise SystemExit("NOT FOUND: %s %s" % (kind, name))
def block(text, kind, name):
    lines = text.split("\n")
    for i, l in enumerate(lines):
        if re.match(r"^%s %s\b" % (kind, re.escape(name)), l):
            out = [l]
            j = i + 1
            while j < len(lines):
                out.append(lines[j])
                if kind == "def":
                    if lines[j].strip() == "" or re.match(r"^(/--|theorem|def|abbrev|noncomputable)", lines[j]):
                        out.pop(); break
                else:
                    if re.search(r":=( by)?\s*$", lines[j]): break
                j += 1
            return "\n".join(out)
    raise SystemExit("NOT FOUND: %s %s" % (kind, name))
def stmt(text, name):   # theorem statement without the proof
    b = block(text, "theorem", name)
    b = re.sub(r"\s*:=\s*(by)?\s*$", "", b)
    return re.sub(r"^theorem\b", "axiom", b)
def vdef(text, name):   # verbatim def (body included)
    return block(text, "def", name)
M = MONO[0][1]
defs = [("def", "gstDigitS"), ("def", "gstCarryS"), ("def", "gstOutputDigit"), ("def", "gstNavigationConstant"),
        ("def", "c"), ("def", "gstInfiniteParadoxEnergy"), ("structure", "GSTOmegaState"), ("inductive", "GSTOmegaEvent"),
        ("def", "gstOmegaParentOutputDigit"), ("def", "gstOmegaEventOfState"),
        ("def", "GSTOmegaEvent.mirror"), ("def", "GSTOmegaEvent.Active"), ("def", "gstParadoxOrigin"),
        ("def", "gstParadoxFuture"), ("def", "gstParadoxPast")]
thm_mono = ["gst_navigation_decomposition", "gst_navigation_constant_b1_recurrence",
            "gst_navigation_constant_general_recurrence", "gstNavigationConstant_one", "lte_identity",
            "gst_infinite_paradox_energy_conservation", "gst_infinite_paradox_energy_split",
            "gst_navigation_constant_mul3", "gst_omega_event_mirror_involutive",
            "gst_omega_active_mirror_fixed_iff_survive", "gst_omega_active_nonfixed_iff_create_or_destroy",
            "gst_carryS_lt_four_allS", "gst_digitS_lt_three_allS", "gst_canonical_origin_cut_multiplier_mod3S"]
pb = open(G + "/PBDivisionBTransformationLaw.lean").read()
s1 = open(G + "/S1NavigationParadox.lean").read()
s2 = open(G + "/S2MirrorLaw.lean").read()
pb_defs = [("def", "pbCell"), ("def", "pbRowEvent"), ("def", "pbMirrorCell"), ("def", "pbRotate")]
pb_thm = ["pb_orbit_survive_iff", "pb_orbit_mirror_create_to_destroy", "pb_orbit_mirror_destroy_to_create",
          "pbMirrorCell_event", "pbMirrorCell_returns_event", "pbRotate_event", "pbRotate_returns_event",
          "pbRotate_realized_create", "pbRotate_realized_destroy"]
s1_thm = ["op114_s1_paradox_past_navigation_power_residueS"]
s2_thm = ["gst_mirror_exchanges_create_destroy", "gst_omega_event_create_iff_raw", "gst_omega_event_destroy_iff_raw"]
wave = src("GSTGraphV2OmegaWaveLaw.lean", True)
out = []
out.append("""-- HARNESS PRELUDE for seat RG (Operation 114, wave 14: repair of the PG deliverable).  NOT A DELIVERABLE, seat directory only (wave-14/RG).
-- Purpose: elaborate + kernel-check PGDivisionGNavigationLaw.lean on core Lean 4.33 WITHOUT Mathlib in
-- this sandbox (the monolith imports Mathlib, so it cannot be built here).  Contents: (1) VERBATIM copies of the
-- repository definitions the file unfolds (line numbers given); (2) the ingredient theorem statements as `axiom`
-- stand-ins, extracted programmatically from the real sources by mk_harness.py (whitespace-normalized verbatim).
-- The harness copy of the deliverable differs from the deliverable ONLY in its import block (see mk_harness.sh).

-- Mathlib (not repository mathematics): the monolith's `Function.Involutive` (L8078) is Mathlib's definition.
def Function.Involutive {α : Type} (f : α → α) : Prop := ∀ x : α, f (f x) = x

-- ===================== (1) verbatim definition copies =====================""")
def vdecl(text, kind, name):   # verbatim def/structure/inductive (body included)
    lines = text.split("\n")
    for i, l in enumerate(lines):
        if re.match(r"^%s %s\b" % (kind, re.escape(name)), l):
            outl = [l]
            j = i + 1
            while j < len(lines) and lines[j].strip() != "":
                outl.append(lines[j]); j += 1
            return "\n".join(outl)
    raise SystemExit("NOT FOUND: %s %s" % (kind, name))
for kind, d in defs:
    ln = M[:M.index("\n" + blockany(M, kind, d))].count("\n") + 2
    out.append("-- ErdosTernary2.lean L%d" % ln + "\n" + vdecl(M, kind, d) + "\n")
out.append("-- PBDivisionBTransformationLaw.lean")
for kind, d in pb_defs:
    ln = pb[:pb.index("\n" + blockany(pb, kind, d))].count("\n") + 2
    out.append("-- L%d" % ln + "\n" + vdecl(pb, kind, d) + "\n")
out.append("""-- ===================== (2) ingredient statements: axiom stand-ins =====================""")
for t in thm_mono:
    ln = M[:M.index("\n" + block(M, "theorem", t))].count("\n") + 2
    out.append("-- ErdosTernary2.lean L%d" % ln + "\n" + stmt(M, t) + "\n")
out.append("""-- GSTGraphV2OmegaWaveLaw.lean L138: `omegaCutWord` is a Mathlib Finset definition; in the harness it is an
-- opaque constant (the deliverable never unfolds it, it reads it only through `omega_cut_factor` below).
namespace GSTGraphV2OmegaWaveLaw
axiom omegaCutWord (a core : Nat) : Nat
""")
out.append("-- GSTGraphV2OmegaWaveLaw.lean\n" + stmt(wave, "omega_cut_factor") + "\n\nend GSTGraphV2OmegaWaveLaw\n\n")
for t in s1_thm:
    ln = s1[:s1.index("\n" + block(s1, "theorem", t))].count("\n") + 2
    out.append("-- S1NavigationParadox.lean L%d" % ln + "\n" + stmt(s1, t) + "\n")
for t in s2_thm:
    ln = s2[:s2.index("\n" + block(s2, "theorem", t))].count("\n") + 2
    out.append("-- S2MirrorLaw.lean L%d" % ln + "\n" + stmt(s2, t) + "\n")
for t in pb_thm:
    ln = pb[:pb.index("\n" + block(pb, "theorem", t))].count("\n") + 2
    out.append("-- PBDivisionBTransformationLaw.lean L%d" % ln + "\n" + stmt(pb, t) + "\n")
open("HarnessPG.lean", "w").write("\n".join(out))
print("wrote HarnessPG.lean:", len(out), "blocks")
