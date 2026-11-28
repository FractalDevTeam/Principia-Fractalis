#!/bin/bash
# O-CIRC sweep 2 — Unassailable / framework_finishes families.
# READ-ONLY. Invokes `lean` directly, never `lake build`, because Legion's
# panel_grind3_worker.sh aborts on `pgrep -f 'lake build'`.
set -u
export PATH="$HOME/.elan/bin:$PATH"

SCRATCH=/mnt/c/Users/psolo/AppData/Local/Temp/claude/C--Users-psolo/fc6b2a1f-72b8-4046-ac09-3431f5240fa4/scratchpad
WORK=/home/xluxx/ocirc
TREE=/home/xluxx/pf-legion-20261120/PF_Lean4_Code

echo "=== GUARD: is a panel grind running? (must not disturb it) ==="
ps -u xluxx -o pid=,etime=,cmd= | grep -E 'lean|lake' | grep -v grep | cut -c1-110 || echo "  none"

mkdir -p "$WORK"
cp "$SCRATCH/OCircUnassailable.lean" "$WORK/" || { echo "COPY FAILED"; exit 1; }

cd "$TREE" || { echo "NO TREE"; exit 1; }
TC=$(cat lean-toolchain)
LP=$(lake env printenv LEAN_PATH 2>/dev/null)
[ -z "$LP" ] && { echo "LEAN_PATH EMPTY"; exit 1; }

echo "=== confirming every imported olean exists ==="
missing=0
for m in PF/Referee/UnassailableClayClosure_2026_06_18 \
         PF/Referee/UnassailableClayClosure_With_BSD_NamedAnchors_2026_06_19 \
         PF/Referee/SubstrateRigidityCrossDomainSuperCapstone \
         PF/Referee/V3SubstrateForcedDischargeBulletproof \
         PF/Referee/ClayResidualFrontierMetaCapstone_2026_06_18 \
         PF/Referee/ClayResidualFrontier_Wave59_2026_06_18 \
         PF/Referee/ClayResidualFrontier_r121_2026_07_25 \
         PF/Referee/UnifiedClayClosureLinkageBulletproof ; do
  if [ -f ".lake/build/lib/lean/$m.olean" ]; then echo "  ok   $m"; else echo "  MISSING $m"; missing=1; fi
done
[ "$missing" = "1" ] && echo "  >>> some oleans absent; the run will fail on import. Reporting anyway."

echo "=== running sweep 2 ==="
cd "$WORK" || exit 1
LEAN_PATH="$LP" elan run "$TC" lean --root=. OCircUnassailable.lean > /home/xluxx/ocirc/unassailable_full.txt 2>&1
echo "=== exit: $? ==="
echo "=== tallies ==="
grep '═══' /home/xluxx/ocirc/unassailable_full.txt || echo "  (no tally lines — check for errors below)"
echo "=== errors, if any ==="
grep -iE 'error' /home/xluxx/ocirc/unassailable_full.txt | head -10 || echo "  none"
echo "=== distinct theorems that FIRED ==="
grep '^FIRES' /home/xluxx/ocirc/unassailable_full.txt | sed 's/^FIRES //' | sort -u | nl
