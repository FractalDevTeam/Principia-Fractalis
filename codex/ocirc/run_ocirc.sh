#!/bin/bash
# Run the O-CIRC sweep against the real corpus, out-of-tree, read-only.
# Legion WSL only. Does NOT touch any project build: no -o, nothing written
# into the tree, oleans only read.
set -u
export PATH="$HOME/.elan/bin:$PATH"

SCRATCH=/mnt/c/Users/psolo/AppData/Local/Temp/claude/C--Users-psolo/fc6b2a1f-72b8-4046-ac09-3431f5240fa4/scratchpad
WORK=/home/xluxx/ocirc
TREE=/home/xluxx/pf-legion-20261120/PF_Lean4_Code

mkdir -p "$WORK"
cp "$SCRATCH/OCircFamily.lean" "$WORK/" || { echo "COPY FAILED"; exit 1; }

cd "$TREE" || { echo "NO TREE"; exit 1; }
TC=$(cat lean-toolchain)
echo "=== toolchain: $TC"

echo "=== resolving LEAN_PATH from the tree (read-only) ==="
LP=$(lake env printenv LEAN_PATH 2>/dev/null)
if [ -z "$LP" ]; then echo "LEAN_PATH EMPTY — aborting"; exit 1; fi
echo "  entries: $(printf '%s' "$LP" | tr ':' '\n' | wc -l)"

echo "=== confirming the two target oleans exist ==="
for m in PF/PrincipiaFractalisMillenniumSupremeCapstoneUniversal_r301 PF/Analytic/UnifiedClayClosureViaBombieri2000ClayOfficialRH_r294; do
  p=".lake/build/lib/lean/$m.olean"
  if [ -f "$p" ]; then echo "  present: $m.olean"; else echo "  MISSING: $m.olean"; fi
done

echo "=== running the auditor (elaboration only, nothing emitted) ==="
cd "$WORK" || exit 1
LEAN_PATH="$LP" elan run "$TC" lean --root=. OCircFamily.lean 2>&1 > /home/xluxx/ocirc/family_full.txt 2>&1
echo "=== exit: ${PIPESTATUS[0]} ==="
