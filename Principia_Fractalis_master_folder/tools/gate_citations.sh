#!/bin/bash
# =============================================================================
# gate_citations.sh -- the book<->code agreement gate for Revision 2.
#
# Runs BOTH directions, because they fail differently:
#
#   FORWARD  (book -> code)  every Lean name the revised text cites must exist.
#            These citations are introduced by the revision, so they are the
#            ones most under our control and nothing else checks them.
#
#   REVERSE  (code -> book)  Lean docstrings cite the manuscript as chNN:LLL.
#            Revision 2 inserts thousands of characters per chapter, so every
#            such citation below an insertion point now addresses a different
#            line. This is a KNOWN consequence of revising, measured here, not
#            a surprise -- but it must never go unmeasured.
#
# Read-only on the Lean tree. Safe to run while PFClosure is building.
# =============================================================================
S=/mnt/c/Users/psolo/AppData/Local/Temp/claude/C--Users-psolo/595daa4d-8487-42fb-87e4-d6e33b52bffb/scratchpad

echo "################ FORWARD: every cited Lean name exists ################"
python3 "$S/forward_citation_check.py" 2>/dev/null | tail -24

echo
echo "################ REVERSE: has the revision moved cited lines? ################"
python3 "$S/citation_drift_rev2.py" 2>/dev/null | tail -12
