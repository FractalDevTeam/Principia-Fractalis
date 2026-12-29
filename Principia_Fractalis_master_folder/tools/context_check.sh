#!/bin/bash
T="$HOME/pf-rev2-20261213"
A="/mnt/e/DOWWNLOADS BACK UP/Principia_Fractalis_FINAL_PUBLICATION_2025-11-08"
echo "===== 1. BASE IS INTACT (the thing everything is measured against) ====="
echo "  original tex files : $(ls "$A"/chapters/*.tex "$A"/appendices/*.tex "$A"/frontmatter/*.tex "$A"/backmatter/*.tex 2>/dev/null | wc -l)"
echo "  ch01 md5           : $(md5sum "$A/chapters/ch01_numbers.tex" | cut -c1-12)  (expect 3328b4ec92fc)"
echo "  sealed zip present : $(ls -la /mnt/i/Principia_Fractalis_FINAL_PUBLICATION_2025-11-08.zip 2>/dev/null | wc -l)"

echo
echo "===== 2. REVISED CHAPTERS: backup exists + differs from original ====="
for f in "$T"/chapters/*.orig-20261213; do
  b=$(basename "$f" .orig-20261213)
  o="$A/chapters/$b"
  printf '  %-26s backup=%-7s vs-original=%s  revised=%s\n' "${b%.tex}" \
    "$(wc -c < "$f")" \
    "$(cmp -s "$f" "$o" && echo IDENTICAL || echo DIFFERS)" \
    "$(wc -c < "$T/chapters/$b")"
done

echo
echo "===== 3. UNREVISED CHAPTERS MUST STILL BE BYTE-IDENTICAL ====="
drift=0
for f in "$T"/chapters/*.tex; do
  b=$(basename "$f")
  [ -f "$T/chapters/$b.orig-20261213" ] && continue
  cmp -s "$f" "$A/chapters/$b" || { echo "  DRIFT: $b"; drift=1; }
done
[ $drift -eq 0 ] && echo "  no drift in the 26 unrevised chapters"

echo
echo "===== 4. RECORD ====="
printf '  %s bytes, %s R-entries, %s chapter sections\n' \
  "$(wc -c < "$T/backmatter/revision_record.tex")" \
  "$(grep -c 'subsection\*{R' "$T/backmatter/revision_record.tex")" \
  "$(grep -c 'section\*{Chapter' "$T/backmatter/revision_record.tex")"
echo "  chapters covered  : $(grep -o 'section\*{Chapter [0-9]*' "$T/backmatter/revision_record.tex" | grep -o '[0-9]*' | tr '\n' ' ')"
echo "  included in main  : $(grep -c revision_record "$T/main.tex")"
echo "  ref note copies   : $(grep -c 'A note on references inside' "$T/backmatter/revision_record.tex")  (expect 1)"

echo
echo "===== 5. MARKERS PER CHAPTER vs RECORD ENTRIES ====="
for f in "$T"/chapters/*.orig-20261213; do
  b=$(basename "$f" .orig-20261213); n="${b%.tex}"; num=$(echo "$n" | grep -o '^ch[0-9]*' | tr -d 'ch')
  m=$(grep -o 'revmark{R[0-9]*\.[0-9]*}' "$T/chapters/$b" | sort -u | wc -l)
  r=$(grep -c "subsection\*{R${num#0}\." "$T/backmatter/revision_record.tex")
  printf '  %-24s distinct markers=%-3s record entries=%s\n' "$n" "$m" "$r"
done

echo
echo "===== 6. BUILD ====="
ps -u xluxx -o pid,etime,cmd 2>/dev/null | grep '[l]ake build' | head -1
L="$HOME/pflogs/pfclosure-t15-20261209.log"
echo "  marker $(grep -o '\[[0-9]*/10483\]' "$L" | tail -1)  panels $(grep -c '\] Built PF\.Analytic\.RiemannXiBox' "$L")  errors $(grep -ci 'error:' "$L")  sorryAx $(grep -c sorryAx "$L")"
[ -f "$HOME/pflogs/pfclosure-t15-20261209.done" ] && echo "  DONE: $(cat "$HOME/pflogs/pfclosure-t15-20261209.done")" || echo "  still running"

echo
echo "===== 7. GIT (nothing touched) ====="
cd "$HOME/pf-push-20261120" && echo "  $(git rev-parse --abbrev-ref HEAD) @ $(git rev-parse --short HEAD)  unpushed=$(git rev-list --count origin/master..HEAD)  dirty=$(git status --porcelain | wc -l)"
