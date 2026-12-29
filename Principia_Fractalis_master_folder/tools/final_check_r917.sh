#!/bin/bash
# Final gate on the R9.17/R9.18 repair. \verb-aware this time.
R="$HOME/pf-rev2-20261213"
CH="$R/chapters/ch09_spectral_unity.tex"; REC="$R/backmatter/revision_record.tex"

strip() { sed 's/\\verb|[^|]*|//g; s/\\texttt{[^}]*}/X/g; s/\\[{}$&%#_]//g' "$1"; }

echo "########## 1. EVERY \\ref in the two touched files resolves ##########"
# build the label universe from the whole tree (excluding .orig backups)
grep -rho 'label{[^}]*}' "$R" --include='*.tex' 2>/dev/null \
  | grep -v '^label{R9' | sed 's/label{//;s/}//' | sort -u > /tmp/_labels.txt
echo "  labels defined corpus-wide: $(wc -l < /tmp/_labels.txt)"
bad=0
for f in "$CH" "$REC"; do
  for r in $(grep -o '\\\(page\)\?ref{[^}]*}' "$f" | sed 's/.*ref{//;s/}//' | sort -u); do
    grep -qx "$r" /tmp/_labels.txt || { echo "  DANGLING in $(basename $f): $r"; bad=1; }
  done
done
[ $bad -eq 0 ] && echo "  all \\ref resolve -- OK"

echo
echo "########## 2. environment balance, \\verb-aware ##########"
for f in "$CH" "$REC"; do
  strip "$f" > /tmp/_s.tex
  for env in equation align itemize enumerate quote theorem definition proof remark; do
    b=$(grep -o "\\\\begin{$env\*\?}" /tmp/_s.tex | wc -l)
    e=$(grep -o "\\\\end{$env\*\?}"   /tmp/_s.tex | wc -l)
    [ "$b" != "$e" ] && printf '  %-26s %-12s begin=%-3d end=%-3d MISMATCH\n' "$(basename $f)" "$env" "$b" "$e"
  done
  ob=$(grep -o '{' /tmp/_s.tex | wc -l); cb=$(grep -o '}' /tmp/_s.tex | wc -l)
  printf '  %-26s braces %d/%d diff %d\n' "$(basename $f)" "$ob" "$cb" "$((ob-cb))"
done

echo
echo "########## 3. nothing deleted: original ch09 lines still all present ##########"
O="$R/chapters/ch09_spectral_unity.tex.orig-20261213"
miss=0; tot=0
while IFS= read -r line; do
  [ -z "$(echo "$line" | tr -d '[:space:]')" ] && continue
  tot=$((tot+1))
  grep -Fqx "$line" "$CH" || grep -Fq "$line" "$REC" || { miss=$((miss+1)); [ $miss -le 5 ] && echo "  NOT FOUND: ${line:0:90}"; }
done < "$O"
echo "  original non-blank lines: $tot   not located in ch09 or record: $miss"

echo
echo "########## 4. markers both ways ##########"
for m in $(grep -o 'revmark{R9\.[0-9]*}' "$CH" | sed 's/revmark{//;s/}//' | sort -u); do
  grep -q "subsection\*{$m " "$REC" || echo "  MISSING RECORD: $m"
done
for m in $(grep -o 'subsection\*{R9\.[0-9]*' "$REC" | sed 's/subsection\*{//' | sort -u); do
  grep -q "revmark{$m}" "$CH" || echo "  no in-text marker: $m"
done
echo "  (silence above = covered both ways)"

echo
echo "########## 5. sizes ##########"
printf '  ch09   %7d bytes  (orig %7d)\n' "$(wc -c < "$CH")" "$(wc -c < "$O")"
printf '  record %7d bytes\n' "$(wc -c < "$REC")"
