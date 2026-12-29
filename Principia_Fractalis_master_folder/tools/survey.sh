#!/bin/bash
# Generic per-chapter survey: $1 = chapter basename (e.g. ch04_timeless_field)
CH="$1"
A="/mnt/e/DOWWNLOADS BACK UP/Principia_Fractalis_FINAL_PUBLICATION_2025-11-08/chapters/$CH.tex"
C="$HOME/pf-push-20261120/Principia_Fractalis_master_folder/chapters/$CH.tex"
echo "######## $CH ########"
printf '  original : %5s newlines  %7s bytes\n' "$(wc -l < "$A")" "$(wc -c < "$A")"
printf '  overlay  : %5s newlines  %7s bytes\n' "$(wc -l < "$C")" "$(wc -c < "$C")"
echo
echo "=== furniture in the original ==="
grep -o '\\begin{[a-z]*}' "$A" | sort | uniq -c | sort -rn | head -10
echo "  boxed: $(grep -c 'boxed{' "$A")"
echo
echo "=== overlay bolted blocks ==="
grep -nE 'Verification status|Verification update|manuscriptcorrection|Record of prior|[Cc]orrect(ed|ion) \(?20|WITHDRAWN|REFUTED|[Rr]etract|Honest scope|empiricalclaim|[Ss]cope (note|of)' "$C" | head -24
echo
echo "=== diff ==="
diff -u "$A" "$C" > /tmp/$CH.diff
echo "  lines: $(wc -l < /tmp/$CH.diff)  added: $(grep -c '^+' /tmp/$CH.diff)  removed: $(grep -c '^-' /tmp/$CH.diff)"
grep -n '^@@' /tmp/$CH.diff
