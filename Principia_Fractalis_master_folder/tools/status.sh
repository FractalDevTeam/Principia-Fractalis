#!/bin/bash
L=~/pflogs/pfclosure-t15-20261209.log
echo "===== BUILD ====="
ps -eo pid,etime,args | grep "lake build PFClosure" | grep -v grep | head -1 || echo "*** NOT RUNNING ***"
[ -f ~/pflogs/pfclosure-t15-20261209.done ] && echo "DONE MARKER: $(cat ~/pflogs/pfclosure-t15-20261209.done)"
echo "marker : $(grep -o '\[[0-9]*/10483\]' $L | tail -1)"
echo "panels : $(grep -c '\] Built PF\.Analytic\.RiemannXiBox' $L)"
echo "errors : $(grep -cE '(^|[: ])error(\([^)]*\))?: ' $L)   sorryAx: $(grep -c sorryAx $L)"
echo "family : $(grep -o '\] Built PF\.Analytic\.RiemannXiBox[0-9]*Panels' $L | tail -1 | sed 's/.*Built //')"
echo "written: $(date -r $L '+%H:%M')   now: $(date '+%H:%M %Z')"
free -g | sed -n 2p
echo
echo "===== REV2 TREE ====="
R=~/pf-rev2-20261213
if [ -d "$R" ]; then
  echo "  chapters      : $(ls $R/chapters/*.tex 2>/dev/null | wc -l)"
  echo "  ch01 revised  : $(wc -c < $R/chapters/ch01_numbers.tex) bytes"
  echo "  ch01 original : $(wc -c < $R/chapters/ch01_numbers.tex.orig-20261213) bytes"
  echo "  record        : $(wc -c < $R/backmatter/revision_record.tex 2>/dev/null) bytes"
  echo "  markers       : $(grep -c 'revmark' $R/chapters/ch01_numbers.tex)"
else echo "  *** MISSING ***"; fi
echo
echo "===== GIT (pf-push) ====="
cd ~/pf-push-20261120 2>/dev/null && {
  echo "  unpushed vs origin/master: $(git log origin/master..HEAD --oneline | wc -l)"
  echo "  dirty files: $(git status --porcelain | wc -l)"
  git status --porcelain | head -3
}
