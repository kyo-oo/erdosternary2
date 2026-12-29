#!/bin/bash
# usage: skel.sh <repo> <batch> <out>
R="$1"; B="$2"; O="$3"; : > "$O"
while read f; do
  echo "=== FILE $f lines=$(wc -l < "$R/$f")" >> "$O"
  echo "-- imports:" >> "$O"; grep -n '^import ' "$R/$f" >> "$O"
  echo "-- set_option:" >> "$O"; grep -n 'set_option' "$R/$f" >> "$O"
  echo "-- sorry=$(grep -c 'sorry' "$R/$f") native_decide=$(grep -c 'native_decide' "$R/$f") axiom=$(grep -c '^axiom ' "$R/$f") decl=$(grep -cE '^(private |protected |noncomputable |@\[[^]]*\] )*(theorem|lemma|def|structure|inductive|axiom|abbrev|instance|opaque|partial def) ' "$R/$f")" >> "$O"
  echo "-- decls:" >> "$O"
  grep -nE '^(private |protected |noncomputable |@\[[^]]*\] )*(theorem|lemma|def|structure|inductive|axiom|abbrev|instance|opaque|partial def) ' "$R/$f" | cut -c1-230 >> "$O"
done < "$B"
