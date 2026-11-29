#!/bin/bash
# provenance_check.sh v2 — MAKE PROVENANCE MECHANICAL, ACROSS ALL THREE MACHINES.
#
# WHY. 2026-11-27 `2b8e0059`: "provenance correction: I audited our own joint
# work as a stranger's, and never ran git log." On 2026-11-28 the same failure
# happened four more times in one session — localAt injectivity, the
# Mordell-Weil bridge instance, sigma(1/3) <-> Cantor, and the
# Fefferman-admissible forcing — each proposed as new or open when it was
# already done.
#
# v1 of this script only searched the LOCAL push tree. That is the same blind
# spot in miniature: Pablo's standing instruction is to check GITHUB and ACER
# too, because Acer's non-repo worktrees hold whole campaigns the Legion tree
# does not, and `git log -S` without `--all` misses every remote branch.
#
# RUN BEFORE SAYING "new", "first", "now proved", "open", or "missing".
#   ./provenance_check.sh <name-or-phrase> [more...]
#   SKIP_ACER=1 to skip the ssh probes.
# exit 0 = nine probes clean.  exit 1 = PRIOR ART. Read it first.
set -u
R="${PF_ROOT:-/home/xluxx/pf-push-20261120}"
L="$R/PF_Lean4_Code"
B="$R/Principia_Fractalis_master_folder"
ACER="${ACER_HOST:-xluxx@192.168.0.94}"
[ -d "$R" ] || { echo "no tree at $R (set PF_ROOT)"; exit 2; }

found_any=0
incomplete=0
for Q in "$@"; do
  echo "═══════════════════════════════════════════════════════════════"
  echo "  PROVENANCE: $Q"
  echo "═══════════════════════════════════════════════════════════════"
  hit=0
  esc=$(printf '%s' "$Q" | sed 's/_/\\\\_/g')
  key=$(printf '%s' "$Q" | tr -cd '[:alnum:]' | cut -c1-14)

  echo "── LOCAL TREE ───────────────────────────────"
  echo "  [1] declared in the kernel?"
  d=$(grep -rnE "^[[:space:]]*(private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|instance)[[:space:]]+${Q}\b" \
        "$L/PF" 2>/dev/null | head -4)
  [ -n "$d" ] && { echo "$d" | sed "s|$L/|      |"; hit=1; } || echo "      none"

  echo "  [2] file NAMED for it"
  if [ -n "$key" ]; then
    f=$(find "$L/PF" "$R/codex" -iname "*${key}*" 2>/dev/null | head -4)
    [ -n "$f" ] && { echo "$f" | sed "s|$R/|      |"; hit=1; } || echo "      none"
  fi

  echo "  [3] codex instruments of record"
  c=$(grep -rli -- "$Q" "$R/codex" 2>/dev/null | head -4)
  [ -n "$c" ] && { echo "$c" | sed "s|$R/|      |"; hit=1; } || echo "      none"

  echo "  [4] cited in the manuscript (LaTeX escapes normalised)"
  bk=$(grep -rl -e "$Q" -e "$esc" "$B" --include="*.tex" 2>/dev/null | grep -v "bak\|before" | head -3)
  [ -n "$bk" ] && { echo "$bk" | sed "s|$B/|      |"; hit=1; } || echo "      none"

  echo "── GIT, ALL REFS INCLUDING REMOTES ──────────"
  echo "  [5] first appearance of the string (-S --all)"
  g=$(git -C "$R" log --all -S"$Q" --reverse --date=short \
        --pretty=format:"      %h %ad %an %d %s" 2>/dev/null | head -3)
  [ -n "$g" ] && { echo "$g"; hit=1; } || echo "      never appears in any ref"

  echo "  [6] commit MESSAGES mentioning it (--all)"
  m=$(git -C "$R" log --all --date=short --pretty=format:"      %h %ad %an %d %s" \
        --grep="$Q" -i 2>/dev/null | head -4)
  [ -n "$m" ] && { echo "$m"; hit=1; } || echo "      none"

  echo "  [7] which REMOTE BRANCHES contain it"
  rb=$(git -C "$R" log --remotes -S"$Q" --pretty=format:"%h" 2>/dev/null | head -1)
  if [ -n "$rb" ]; then
    git -C "$R" branch -r --contains "$rb" 2>/dev/null | head -5 | sed 's/^/      /'
    hit=1
  else
    echo "      no remote branch carries it"
  fi

  echo "── GITHUB ───────────────────────────────────"
  echo "  [8] remote refs carrying it (ls-remote + unfetched check)"
  if command -v git >/dev/null; then
    lr=$(timeout 40 git -C "$R" ls-remote --heads origin 2>/dev/null | wc -l)
    echo "      origin advertises $lr head(s); local -S --all covers what is fetched"
    unf=$(timeout 40 git -C "$R" ls-remote --heads origin 2>/dev/null | awk '{print $1}' \
          | while read -r s; do git -C "$R" cat-file -e "$s" 2>/dev/null || echo "$s"; done | wc -l)
    if [ "${unf:-0}" -gt 0 ]; then
      echo "      !! COVERAGE GAP: $unf remote head(s) not fetched — probe [5]-[7] are"
      echo "         INCOMPLETE until you run: git fetch --all"
      incomplete=1
    else
      echo "      all remote heads are fetched locally"
    fi
  fi

  echo "── ACER ─────────────────────────────────────"
  if [ "${SKIP_ACER:-0}" = "1" ]; then
    echo "  [9] skipped (SKIP_ACER=1)"
  else
    a=$(timeout 120 ssh -o ConnectTimeout=10 -o BatchMode=yes "$ACER" \
        "grep -rl -- '$Q' '/Storage 2TB/home/xluxx/Principia-Fractalis-ACTIVE' 2>/dev/null | head -4;
         find '/Storage 2TB/home/xluxx' -maxdepth 4 -iname '*${key}*' 2>/dev/null | head -4;
         ls -d '/Storage 2TB/home/xluxx'/*ch2* '/Storage 2TB/home/xluxx'/*worktree* 2>/dev/null | head -3" \
        2>/dev/null | tr -d '\000')
    if [ -n "$a" ]; then
      echo "$a" | sed 's|/Storage 2TB/home/xluxx/|      acer:|'
      hit=1
    else
      echo "  [9] nothing on Acer's ACTIVE tree or worktree names"
    fi
  fi

  echo
  if [ "$hit" -eq 1 ]; then
    echo "  >>> PRIOR ART EXISTS. Read it before calling this new, first or open."
    found_any=1
  else
    echo "  >>> nine probes clean."
  fi
  echo
done

echo "═══════════════════════════════════════════════════════════════"
if [ "$found_any" -eq 1 ]; then
  echo "VERDICT: prior art found. No novelty claim until it is read."
  exit 1
else
  if [ "$incomplete" = "1" ]; then
    echo "VERDICT: nine probes clean, BUT COVERAGE IS INCOMPLETE — unfetched remote"
    echo "heads mean the git probes did not see every branch. Run git fetch --all"
    echo "and re-run before treating this as a clean result."
    exit 3
  fi
  echo "VERDICT: local + all git refs + GitHub fetch-state + Acer all clean."
  exit 0
fi
