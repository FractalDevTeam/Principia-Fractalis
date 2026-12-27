# Legion status — 2026-12-20 (post-reboot recovery)

## THE T=15 BUILD WAS KILLED BY WINDOWS UPDATE AND IS RUNNING AGAIN

| | |
|---|---|
| died | **2026-12-20 02:58:18**, marker **9,514 / 10,483** |
| cause | **Windows Update rebooted the host at 02:59:08** — `MoUsoCoreWorker.exe`, System event **ID 1074**, "on behalf of NT AUTHORITY\SYSTEM". Boot 03:00:13. |
| done-marker | **absent** — it did NOT complete. An absent `exit=N` plus a short `uptime` is the signature of a host-side kill. |
| gates at death | **0 errors, 0 `sorryAx`, 0 "declaration uses sorry"** |
| relaunched | **04:25**, `bash ~/pflogs/relaunch-pfclosure-t15.sh`, pid 3327/3329, resumed at 9,511 |
| now | **9,515+**, family `RiemannXiBox116Panels` — the **last numbered family**; only B900 follows |
| remaining | 969 jobs ≈ 55 h at the measured ~17.5/h → **~2026-12-22 evening** |

**It was dead for ~1.5 h and nothing noticed.** Lake replays completed work, so
the reboot cost only the panel in flight — the real cost is the unsupervised
gap. `~/.wslconfig` is still `memory=12GB`; restore to 22GB on green.

### Reboot defense installed (per-user, not a policy change)

`ActiveHoursStart=9 / ActiveHoursEnd=2`, so **02:00–09:00 is a free-reboot
window every night** and this will recur before the pass finishes. Task
Scheduler refused (`Access is denied`, no elevation), so the hook is a
**Startup-folder entry** instead:

    %APPDATA%\Microsoft\Windows\Start Menu\Programs\Startup\PF-T15-relaunch.cmd
      -> wsl.exe -e bash -lc "bash ~/pflogs/boot-relaunch-t15.sh"

Fires at **logon**, not boot. Guarded twice: the wrapper exits if
`pfclosure-t15-20261209.done` exists (the relaunch script does an
unconditional `rm -f $DONE`, so firing it after green would **erase `exit=0`**
and start a pointless replay pass), and the relaunch script itself refuses if
any `lake`/`lean` is running. Tested end-to-end at 04:37 — it refused correctly
against the live build. Log: `~/pflogs/boot-relaunch.log`.

**ON GREEN, DELETE `PF-T15-relaunch.cmd` from the Startup folder.**
**Pausing Windows Update was NOT done** — it defers security patches and that
call is Pablo's.

## THE ON-GREEN PUSH WAS BROKEN AND IS REPAIRED

Every prior entry says `origin/master` is `62a33e31d` and the push is "a clean
fast-forward". **Both were stale.** Master had moved to **`700bfef46`**
("docs: add CLAUDE.md agent orientation"), leaving
`lean/ocirc-mechanical-2026-11-28` **1 behind / 2 ahead — diverged** — so
`git push origin lean/ocirc-mechanical-2026-11-28:master` would have been
**rejected as non-fast-forward on green, after a 13-day build.**

Repaired by `git merge origin/master --no-edit` in `~/pf-push-20261120`
(**never a checkout**). `700bfef46` is **CLAUDE.md-only (110 insertions)**, so
it touches nothing the build certifies and could not conflict with the dirty
tree; all 32 dirty entries survived. Now **0 behind / 3 ahead**, and
`merge-base --is-ancestor origin/master HEAD` passes. Undo is
`git reset --merge ORIG_HEAD` — never `--hard`, which would eat the 32 dirty files.

**A git position is a MEASUREMENT, not a standing fact** — the worktree's own
`origin/master` ref also still read `62a33e31d` until fetched. Re-run
`git fetch` and the ancestor test **at** the push, not from a note.

## THE 12-17 WORKING TREE IS REPAIRED — BUT COMMIT IT ONLY AFTER THE GREEN PUSH

32 dirty entries in `~/pf-push-20261120`, mtimes 2026-12-17 15:37–16:20, with
no handoff anywhere (this file's previous top entry was still 12-09). Two
campaigns were mixed together; one was sound, one was broken and is now fixed.

**Repaired 2026-12-20: 21 distinct citations across 8 files, in 29 edit
operations over three passes, comments-only, 0 declarations renamed.** The
passes overlap: 15 of the 18 orphan-bearing citations were also among the 8
misattributed hints, and only 3 of the 8 had no orphan. Verification: every changed line carries a citation (diff against
`.pre-orphanfix` / `.pre-hintfix` shows 0 non-citation lines); sorted
`theorem|lemma|def|abbrev` name lists identical to `.pre-relabel`; mixed CRLF/LF
endings preserved byte-for-byte. Sweep now reports **0 malformed, 28 `\ref`
citations** all at or inside the environment they name, plus 2 verbatim
historical line citations left exactly as written — 30 accounted for.

### COMMIT ORDER — the constraint that binds

**The warm/build tree `~/pf-legion-20261120` has ZERO `ref{`** — it is pre-12-17.
The 13-day T=15 build is therefore certifying content this work diverges from.
It is comments-only, so there is no proof risk — but **a record is exactly what
those 13 days exist to produce.**

1. T=15 reports green → push the 3 commits (`branch:master` refspec).
2. **Then** commit this repaired 12-17 work as a follow-up.
3. `git add` **by name, never `-A`** — 19+ `.pre-relabel` / `.pre-vacuityfix` /
   `.pre-orphanfix` / `.pre-hintfix` backups sit untracked alongside it.

### THREE MANUSCRIPT TREES EXIST AND THEY DISAGREE BY HUNDREDS OF LINES

For `ch08_field_equations.tex`:

| tree | lines | `thm:modified-einstein` | `prop:dark-energy` |
|---|---|---|---|
| `~/pf-rev2-20261213/chapters` ← **REV2, the submission** | 817 | **242** | **286** |
| `~/pf-push-20261120/.../master_folder/chapters` | 976 | 459 | 480 |
| published 2025-11-08 + `pf-worker` + `pf-rebuild` | 530–540 | 198 | 219 |

The original Lean citations address the **published** tree; the campaign
re-resolved them against **rev2** and was **correct** to do so.
`codex/check_book_citation_drift.sh` defaults to `master_folder`, a **third**
state — **always pass the rev2 chapters dir as `$2`**, or the gate reports
nonsense. (I concluded "all 30 hints are stale" from the default once today.
Check which tree before calling a citation wrong.)

### What was broken

**18 orphaned range ends.** Only the START of each range was converted; the END
was stranded: `(ch08:198-207)` became
`(ch08 \ref{thm:modified-einstein} (line ~242)-207)`. Deleted the orphan — the
campaign's own well-formed outputs are singular `(line ~N)`, which is what the
reverse-citation gate prescribes (*cite the `\label`, keep the line as a hint*).
**Both dash characters occur**; a sweep for one misses the other. Scope sweeps
with `--include='*.lean'` — `grep -r PF/` counts the `.pre-*` backups and will
report the defect as still present after it is fixed.

**8 hints pointed outside the environment their `\ref{}` named**, in three
classes needing three different repairs — a mechanical re-pin would have
repeated the resolver's error in reverse:

- **label right, hint wrong → hint = the label's own line** (4): `parity-rule`
  649→656, `modified-conservation` 151→139 and 169→139, `likelihood-ratio` 448→425.
- **the named THEOREM was wrong; the containing SECTION is the anchor** (2):
  `\begin{level2}[Why Four Dimensions?]` at ch04:561 carries no label of its own,
  and both sentences cite the `dim M⁴ = dim Aut − dim Aut₀` computation there.
  `thm:spacetime-emergence` runs **528–546** and `thm:force-emergence` starts
  **578**, so 561 is inside **neither** — the `force-emergence` tag was wrong. It
  IS inside `\subsection{Spacetime from Automorphisms}`, labelled
  **`sec:spacetime-emergence` (526)**. Re-anchored there. A section label is a
  legitimate stable anchor.
- **verbatim historical record → must not be rewritten at all** (2): one
  sentence lists four **original** citations as dated record and the campaign
  converted only the fourth, leaving three raw; the other is a dated 2026-10-25
  note about a subsection, *"Emergent Locality: The Local Net"*, which **does not
  exist in rev2's ch04**. Restored verbatim (`ch04:521`, `ch04:492`).

**Diagnosis: resolver SCATTER, not line drift.** Drift maps identical inputs
identically and cannot give one label five different hints — `force-emergence`
came out 561/576/578, `modified-conservation` 139/139/142/151/169. The resolver
offset-mapped each old line independently, then tagged it with the **nearest
preceding `\label{}`**, so content sitting near a theorem rather than in it was
silently re-attributed. **A citation rewriter must be range-aware, label-aware,
and must refuse to emit a `\ref{}` for unlabeled content.**

### The sound half, and the untracked files

The vacuity-scope pass — `SCOPE (2026-12-17, vacuity gate)` docstrings and
`VACUITY BANNER` lines — is comments-only with no declaration renamed, so hard
rule 3 is not in play. Also untracked and inspected rather than merely listed:
`PF/TuringEncoding/BetaRealityForcesRationalAlpha_2026_12_16.lean` (247 lines,
12 declarations, **not imported by `PF.lean`**, and its single `sorry` hit is
the phrase "zero `sorry`" inside a docstring — the grep trap, not a real sorry)
and `codex/status/claude_response_to_chatgpt_memo_2026-12-16.md` (240 lines).

---

# Legion status — 2026-12-09 (fourth pass)

## A MULTI-DAY LAKE BUILD IS RUNNING. DO NOT START ANOTHER.

The T=15 endgame is wired into `PF.lean` (G4/G5, authorised by Pablo
2026-12-09) and `lake build PFClosure` is in flight on Legion with a measured
ETA of about **8 days**.

| | |
|---|---|
| tree | `/home/xluxx/pf-legion-20261120/PF_Lean4_Code` |
| log (durable) | `~/pflogs/pfclosure-t15-20261209.log` |
| done marker | `~/pflogs/pfclosure-t15-20261209.done` -> `exit=N` |
| notice | `~/pflogs/PFCLOSURE_IN_FLIGHT.txt` |
| launch | `setsid nohup`, `LEAN_NUM_THREADS=1`, detached (parent chain reaches PID 1) |

**Guards.** Do **not** start a second `lake build` anywhere on this box — a
second build of the same target is what OOM-killed the distro's systemd six
times on 2026-12-06. Do **not** run the book pdflatex gate while this runs; it
OOM-kills Lean builds. Check with `ps -eo pid,etime,cmd | grep -E "lake|bin/lean"
| grep -v grep` — never `pgrep -f`, which self-matches.

**`~/.wslconfig` is temporarily `memory=12GB`** (backup
`.wslconfig.before-t15-run-20261209`). **Restore it to 22GB when the pass
finishes.** At the 22GB cap vmmemWSL was already 10.7GB with Windows down to
5.9GB free; at 12GB, Windows has 14.3GB free, swap is 0, and one ~9GB panel
fits with room. The file's own comment history records why 20GB was a mistake
already made once.

## What the one import line changed

| | before | after |
|---|---|---|
| `PF.lean` imports | 1,391 | 1,392 |
| closure (PF modules) | 1,810 | **6,657** |
| missing oleans in the new closure | — | **0 of 6,657** |
| `PFClosure` jobs | 5,636 | **10,483** |
| panel-like modules inside the closure | — | **4,230** |

Nothing new is being *proved*: every one of the 6,657 already had an olean.
Lake is **re-elaborating the panels rather than replaying them** — 0 of 4,230
replayed, and the first (`RiemannXiBox0Panels.Seg40P1`) took **167 s at ~8 GB
RSS**. That is documented behaviour, not a fault: lake's staleness lives in its
trace metadata under `.lake/build/ir/**`, so oleans written by direct `lean -o`
satisfy nothing on lake's side.

Clean at every check so far: **0 errors, 0 `sorryAx`**, 1,297 modules replayed
from cache.

## The commit is LOCAL-ONLY on purpose

`31489d1b2`, 1 unpushed, `origin/master` still `62a33e31d`. It changes the
aggregate gate and the gate has not reported; push it when the log says
`Build completed successfully`. The edit itself is verified — placed flush with
the last real import (`PF.lean:1580`, after 1579), positional check
`imports after the first ^/-!` == 0, synced to the warm tree under an md5
parity control.

If the build fails on a panel, that is a finding about the panel and not about
the import.

---

# Legion status — 2026-12-09 (third pass)

## THE COQ LAYER COMPILES — 684/684, and the book's Coq figures are exactly right

Full write-up: `codex/COQ_LAYER_COMPILED_2026-12-09.md`. This closes gap 1 of
`codex/CODE_COMPLETENESS_2026-12-08.md` ("never compiled here; a third of the
three-prover parity claim is unverified").

**Built on the ACER, not here, and nothing was installed.** `TOOLCHAIN.md`
says the toolchain was verified on acer 2026-10-07 and it is still there:
opam 2.1.5, switch `default`, **Rocq 9.1.0 + mathcomp 2.5.0**, hierarchy-builder,
elpi. Legion has no `coqc` and no passwordless sudo. Today's tree was shipped
to `~/pf-coq-20261209/` on the acer (its own checkout is at `21f7bf8b`, 11
dirty files, left untouched); ship control was md5-of-md5s over `PF_Real/*.v`,
identical both sides.

| | |
|---|---|
| `_CoqProject` entries built | **684 / 684**, 0 errors, 1.6 min |
| `PF_Real/` from scratch | **5 / 5**, 20.4 s, 0 errors |
| `Print Assumptions` closed under the global context | **27** |
| lines reading `Axioms:` | **0** |

**`eval $(opam env)` is mandatory** — `/usr/bin/coqc` is 8.18.0, has no
mathcomp, and its `.vo` format is mutually unreadable with 9.1.0's.

**A clean compile of `PF/` is NOT mathematical content.** 77.7% of its 9,866
proofs are `exact I.`, which proves `True`. The README rule stands: cite
`PF_Real/` for cross-prover verification, never `PF/`. What the compile buys
is that `PF_Real/`'s 141 theorems are accepted by Rocq 9.1.0 with no axioms
and no `Admitted`, and that no file in the mirror is broken or stale.

**Every one of the six Coq figures in ch34_verification reproduces exactly**
(761 files, 9,866 `Qed.`, 7,668 `exact I` = 77.7%, 5,447 `:= True`, one named
`Axiom`, and PF_Real 5/141/zeroes). **Two of them I first measured wrong and
the book was right both times**: `exact I.` must be counted WITH the
terminating period (a complete proof) -- my 7,856 included 188 non-terminating
uses, 250 of which are `; exact I` inside compound tactics -- and `:= True` is
5,447 on-line occurrences, my 11 extra being line-straddling matches. When a
measurement disagrees with a dated, method-stated figure in this corpus,
suspect the definition first. Nothing in ch34 needed repair.

The single `Axiom` (`P5_holds_LpNatSubstrate_is_open`) is an excluded-middle
instance on an open Prop; Coq, Lean and the book all three call it open. No
repair.

Scope limit unchanged: Rocq/mathcomp has no C*-algebra theory, so the
completion tier is not mirrored and must not be claimed as cross-prover
verified.

---

# Legion status — 2026-12-09 (second pass)

## THE CITATION RESIDUE IS ZERO, and the book builds clean

`codex/chapter_lean_gate.py` is now the single citation gate and it exits non-zero if anything is UNACCOUNTED. Current run:

```
TOTAL 56 files  1413 citations  1141 distinct  PF 846/846 compiled
                VACUOUS 4 (all disclosed)      UNACCOUNTED 0
```

Every citation carries an evidence-backed class: PF 846, STRUCT 78, FILE 70, MLIB 66, **ABSENCE 21** (the book naming a dead symbol to report it is dead -- git confirms each, including that appN's five never existed), TERM 14, STEM 13, FRAGMENT 8, EXTERNAL 6, PY 6, L4L 4, DATA 3, CI 3, COQ 2, CORE 1. 17 controls, three of them NEGATIVE probes that must stay UNACCOUNTED.

**Two more defects, found only by driving it to zero.** (1) The currency note I added to appK this morning was FALSE: those eight module names are not absent, each is the stem of `MinimalRigidityForces<Name>.lean`, which exists. A pickaxe hit plus an index miss is not evidence of removal -- `find -iname` settles it. (2) ch20 was off by one twice: **30** DirichletEta modules in PF.lean's closure, not 31, and **15** under the `_2026_11_18` glob, not 16 (measured over the real transitive closure, which reproduces the committed 1,811 census).

**The negative probe earned its place:** with DATA and STEM added, `Qq_no_such_stem_anywhere_zzz` classified as DATA, because the DATA index scans `.py` and `codex/` holds the gate's own source -- every control-probe name quoted in the script had become a data key. A gate that can read its own source accounts for anything. `codex/` is now excluded.

**`\allowdisplaybreaks` is fixed** (moved below the amsmath load): hard errors **1 -> 0**, pages **1,167 -> 1,163**, overfull vbox 3 -> 2. The book builds with ZERO LaTeX errors for the first time, and the committed gate line "0 LaTeX errors" finally reproduces. Final gate: 1,163 pages, 0 undefined refs, 0 undefined cites, 0 multiply-defined, 0 missing files, 502 overfull hbox (+3 small from the new text, widest added 44.8pt), 2 overfull vbox. `main.pdf` rebuilt and committed.

Write-ups: `codex/BOOK_CODE_AGREEMENT_2026-12-09.md` (pass 1) and `codex/BOOK_CODE_AGREEMENT_2026-12-09_PASS2.md` (this pass).

---

# Legion status — 2026-12-09 (first pass)

## Book-to-code agreement is measured, and twelve citations were wrong

Full write-up: `codex/BOOK_CODE_AGREEMENT_2026-12-09.md`. Nothing is running;
0 `lake`/`lean` processes. Tree parity confirmed with a control (10,928 `.lean`
files on both sides, 0 diffs) before any gate was trusted.

**The gate's name index was blind four ways**, and under that blindness twelve
citations that disagree with the code were hiding among hundreds of false
alarms. The worst: `end` popped the NAMESPACE stack when it closed a
`section`, so every declaration below `PF/SubstrateRigidity.lean:948` was
indexed at the top level -- **including `T_infinity_rigidity` at :1541, the
central theorem**, whose correct citation the gate called unresolved.
Namespaces captured went 11,066 -> 21,212. Also fixed: nested comments scanned
as code, `_root_.`-prefixed mathlib names, dotted `namespace A.B` lines, and
uppercase (type-valued) structure fields.

The scanner now lives in `codex/lean_index.py`, shared by the gate and the
triage, and the gate ABORTS unless the central theorem resolves by all three
routes the book cites it under.

| | 12-08 | 12-09 |
|---|---|---|
| citations | 1,391 | **1,402** |
| resolve to PF / of those compiled | 797 / 797 | **846 / 846** |
| unresolved | 137 | **84** |
| vacuous (all disclosed by the chapter) | 2 | **4** |

**Twelve repairs, each verified against the Lean source first.** Highlights:
ch34A cited the pre-rename `...HonestScope` while the same sentence cited the
renamed inhabitant (the 12-08 reverse-citation check could not catch it -- it
only covered the 33 names the rename waves removed); appL claimed a "literal
mathlib carrier `ProjectiveSpace`" for the Hodge bridge when no such mathlib
declaration exists and the cited file records a framework-defined substrate;
ch24 cited `Int.Fermat42.not_fermat_42` when mathlib declares `not_fermat_42`
in the ROOT namespace; appI cited a `lintegral_sub_right_eq_self` that mathlib
does not have.

**Of the 84 that remain, 22 are the book deliberately citing a dead name to
report that it is dead** -- and appN's claim that five names never existed was
independently confirmed by git pickaxe. 7 name non-Lean artefacts, 14 are Lean
terms rather than names, and 11 are listed individually in the findings doc.

**Book gate: built BOTH the repaired tree and the pristine tree from
`git archive HEAD`**, in the same copy, so the comparison is measured, not
remembered. 1,167 pages both; 0 undefined refs, 0 undefined cites, 0
multiply-defined, 0 missing files; overfull hbox 498 -> 499 (+1 net, three
widest boxes byte-identical and pre-existing); `main.pdf` rebuilt and
committed so it cannot lag the source.

## ONE DECISION FOR PABLO (not a citation) — RESOLVED 2026-12-09, Pablo said move it

`preamble.tex:31` calls `\allowdisplaybreaks`, but `amsmath` loads at
`preamble.tex:36` -- five lines later. The command is undefined when it runs,
errors, and is ignored, so **display math cannot break across pages anywhere
in the 1,167-page book** -- the opposite of what the comment at :29 says the
line is for. This is the build's ONLY hard error and it is present in the
pristine build too, which also means the committed gate line "0 LaTeX errors"
does not reproduce.

Fix: move one line below :36. Left unapplied because it changes page breaking
across the whole submission artifact, and pagination of the publication
candidate is Pablo's call.

---

# Legion status — 2026-12-08

## Master is `240063bfe`. Three commits, all pushed by refspec. 0 unpushed, 0 dirty.

Branch `lean/ocirc-mechanical-2026-11-28` == `origin/master`. The 2026-11-30
sections below remain live — read them for the RH bridge, the anchor set, and
the α-cascade.

**One thing below IS superseded:** "Legion IS still grinding a panel lane" is
no longer true. Nothing is running — 0 `lake`/`lean` processes as of
2026-12-08. The panel lane it refers to, and the 126 closure panels, are all
built. The "do not start a third lean lane on 22 GB" rule still stands on its
own merits.

    e6dbbef1f  Drop the triumphalist names: Bulletproof, plus wave 1's tail
    18d2ac659  Rebuild the book PDF from the wave-2 source
    240063bfe  README: one front door, current numbers, no self-contradiction

## THE AGGREGATE GATE IS GREEN. Do not re-run it to check.

`LEAN_NUM_THREADS=1 lake build PFClosure` →
**`Build completed successfully (5636 jobs)`, exit 0**, 0 `error:`, 0 `sorryAx`,
0 "Some builds failed". Axiom census over every `#print axioms` line:
2,511 at `[propext, Classical.choice, Quot.sound]`, 164 at `[propext]`,
118 at `[propext, Quot.sound]` — all proper subsets, **no empty bars** (an empty
bar is the diagnostic signature of a `Prop := True`, not a stronger result).
Verbatim evidence committed: `codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-12-07.txt`.

**`LEAN_NUM_THREADS` is the lever, not `taskset`.** Lake 5.0.0 has no `--jobs`,
and it sizes its job pool from `LEAN_NUM_THREADS`; it reads `/proc/cpuinfo`, so
affinity is ignored — `taskset -c 0` still spawned **8** concurrent `lean`.
`LEAN_NUM_THREADS=1` gives exactly one. This matters because the
`XiPanels`/`XiPanelsT15` panels inside the closure take **8–10 GB resident and
150–240 s each**; two concurrently needs ~20 GB, and uncapped fan-out
OOM-killed the distro's own `systemd` six times in one session.

## Measured corpus shape (2026-12-07) — supersedes the README's old figures

| | |
|---|---|
| modules under `PF/` | **10,928** |
| inside `PF.lean`'s transitive closure | **1,811** (0 unbuilt) |
| outside the closure | **9,117** — 8,296 panels across 23 families + 821 other |
| panels *inside* the closure | **126** (all built) |

The README previously said "roughly 1,200" panels outside the closure —
understated ~7×, and it was load-bearing for the feasibility paragraph.
Its stale "full = 8,928 jobs" figure is also gone; that was the number people
remembered and could not reconcile with the 5,xxx quoted elsewhere.

## The rename (what `e6dbbef1f` actually did)

Wave 2 of "get rid of the triumphant names": **Bulletproof**, plus wave 1's
tail. Rule: delete the unearned adjective, keep everything else.

- **Lean**: 11 modules moved, 20 declarations, 12 namespaces, 1 structure field.
  Where deleting collided with the existing `UnifiedClayClosureLinkage.lean`,
  the distinguisher came from the file's own header — "the
  conjugate-symmetry-compatible **positive** HP bundle" → `Positive`/`V3Positive`.
- **Coq**: 11 files moved, 43 identifiers, 3 constructors, `_CoqProject`
  updated. The Coq layer mirrors the Lean module names and cites Lean paths in
  its headers, so the Lean rename had left 11 dangling
  `PF_Lean4_Code/PF/....lean` references.
- **PRESERVED on purpose**: the `"BULLETPROOF"` banner quoted as evidence in
  `HodgeMarkerAndAnchorDisclosure_2026_11_23` (a dated disclosure that quotes
  the corpus is a record — it gained a dated note instead);
  `FrameworkAnswer.lean`'s correction note; "The Definitive Textbook" (the
  book's own subtitle); the quoted mandate "no claims until irrefutable"; every
  "ultimately requires"; and all 272 `absolute` occurrences
  (`AbsoluteValue`/`AbsolutelyContinuous`).

**Wave 1 had broken a book citation and it shipped.** It renamed
`substrate_rigidity_ultimate_master_capstone` →
`substrate_rigidity_master_capstone_m6_m9` and left ch34A citing the old name
twice. Repaired. A reverse-citation check over all **1,330** `\texttt` tokens
against the **33** declaration names the two waves removed now returns **zero**
broken citations.

That check first returned zero *falsely*: its `\texttt{...}` matcher was
`[^}|]*`, which stops at the first `}`, and every Lean citation in the book is
written with `\allowbreak{}` between the underscores — so it truncated every
citation and could not see its own subject. **Any citation gate here needs a
known-positive control that must survive the whole pipeline.**

## Book

`Principia_Fractalis_master_folder/main.pdf` **is tracked**, and it had been
stale since `713299823` — the committed PDF still contained "Bulletproof" ×5
and "Unassailable" ×4 while the `.tex` source was clean. Every "working tree
clean" check was true and told us nothing, because the stale PDF was
*committed*, not modified. Rebuilt at `18d2ac659`.

Gate: **1,167 pages**, 0 LaTeX errors, 0 undefined refs, 0 undefined cites,
0 multiply-defined, 292 bibitems, 0 underfull vboxes, 3 benign overfull vboxes,
**498** overfull hboxes (499 before an `\allowbreak` repair in appL).
Rendered-text census on the committed bytes: Bulletproof 0, Unassailable 0,
Supreme 0; `V3-positive` 8.

Build recipe reminder: pdflatex on **Windows** (TeX Live 2025), build **in
place**, `pdflatex → bibtex → pdflatex ×3`. **Do not exclude `*.pdf` from the
build sync** — the figures are PDFs and excluding them silently costs 20 pages
(1,147 instead of 1,167).

## NOT DONE — the honest gaps

1. **Chapter-to-code agreement is UNMEASURED.** What was verified is that
   every Lean name the book cites *exists* — that is existence, not agreement.
   A chapter can cite a real theorem and misdescribe it; that exact defect was
   in ch34A at `713299823` (prose said the antecedents DETERMINE the
   consequences; the kernel discards them). The instrument is
   `codex/chapter_lean_gate.py` and **it was not run**. This is the highest-value
   next measurement.
2. **The Coq layer does not compile here** — no `coqc`, no `~/.opam` on this
   box. Only mechanical checks passed: 813 cited Lean paths resolve, 684
   `_CoqProject` entries exist, `Module`/`End` and `Section`/`End` pair across
   all 766 files, 0 residual identifiers.
3. **One pre-existing dangling reference**, not from the rename:
   `PF/P_NP_Axiom_EliminationCoq.v` cites
   `PF_Lean4_Code/PF/P_NP_Axiom_Elimination.lean`, which is absent at
   `f4e4956ad^` too.
4. **A green build is not a referee-proof claim.** It says the closure
   elaborates and is axiom-clean. It says nothing about whether the theorems
   mean what the book says. The three-joins verdict, the `Prop := True` layer
   (301 occurrences in-tree), the Clay-axis faithfulness status and
   `OPEN_PROBLEMS.md` all still govern.

## `.wslconfig` was changed — know this before any heavy build

`swap` **8 GB → 40 GB** (kept; it is what stops an OOM from killing the
distro's `systemd`). `memory` was moved 22 → 16 → 12 → **back to 22 GB**.

**Size the memory cap to what WINDOWS can spare, not to what Lean needs.**
Linux grows its page cache to fill the VM and never returns it —
`autoMemoryReclaim` is **inert on this build** (WSL logs `Unknown key`). At a
16 GB cap `vmmemWSL` reached 13.3 GB while `free -g` inside showed 4 GB truly
used, leaving Windows 0.8 GB and killing harness background tasks. **Drop the
cap to 12 GB before any panel build**, then restore 22 GB. Backup:
`~/.wslconfig.before-wave2-2026-12-06`.

Also: an OOM inside WSL kills `systemd`, after which every `wsl -e` returns
`Catastrophic failure  Wsl/Service/E_UNEXPECTED` — that is a dead distro, not a
bad command. `wsl --terminate` restores exec but can leave it with **no
network**; `wsl --shutdown` fixes networking. A push failing with
`Could not resolve host: github.com` right after a crash loop is that, not
credentials.

---

# Legion status — 2026-11-30

## Master is `eec18ba5`. Eleven commits merged today, by refspec push.

Branch `lean/ocirc-mechanical-2026-11-28` == `origin/master`, 0 unpushed, 0
tracked-dirty. Pablo authorised the master merges on 11-29, so **the "merge the
branch to public master" item in the 11-29 section below is DONE** — do not
re-raise it.

## Landed late today, AFTER the sections below were written

Two items, both pushed, neither mentioned further down. Read these before
planning anything on the RH axis or the α-cascade.

**1. The external-RH bridge — `PF/Analytic/ExternalRHBridge_2026_11_30.lean`,
nine declarations, one AXIOM-FREE.** Alpöge 2026-11-20 (endorsed by the Lean
FRO and the Mathlib Initiative 11-21) proves **mathlib's**
`RiemannHypothesis`. This corpus has its own `RiemannHypothesis` and **it is a
different, strictly weaker Prop** — mathlib quantifies over the whole plane and
names the trivial zeros; PF restricts to the open strip. `pf_rh_unfolds` and
`mathlib_rh_unfolds` pin both by `rfl`, so the comparison is machine-checked.
**Namespace trap, and it is the whole game:** inside `namespace
PrincipiaTractalis` the bare name resolves to **PF's**, so mathlib's must be
written `_root_.RiemannHypothesis` — get it wrong and the bridge is a tautology
that still compiles. The converse gap is a **named** Prop
(`NoZerosOutsideStrip`), not prose. And the cost is a theorem, not a caveat:
`provable_consequent_is_inert` (axiom-free) gives
`every_rh_conditional_is_inert` — given mathlib's RH, **every** PF theorem
whose conclusion is the strip statement is inert. So the box march,
`rh_below_15_conditional` and the HP-operator route remain valid mathematics
and are no longer contributions to an open problem. **The anchor set is still
ONE**: `entry_rh_external`'s register stays `.external`, never `.proved`.
`SpectralBijection.lean`'s docstring claim that "mathlib does not expose RH as
a named predicate" was FALSE AT THIS PIN and is repaired.

**2. The two-anchor cascade — the retired framing finally reached the Lean
layer, and the α_NS dependence is now localized to ONE value.** The
manuscript retired the "second settled anchor" framing for Navier–Stokes on a
**2026-09-29** audit finding (`codex/TWO_ANCHOR_STRATEGIC_UPDATE_2026-09-25.md`
notice 2: "`hNS` is a hypothesis, not a fact the external NS mathematics
produces"). ch22, ch34 and ch34A all carried the repair. **The four Lean files
`ch34` §`sec:two-anchor-verification` tells a referee to build did not** — they
still said "two settled external anchors" and "Both anchors are settled". A
referee following the book's own instructions would have read the opposite of
the chapter that sent them. Fixed in all four plus
`AlphaCascadeFromTwoAnchors_r339`.

**Nothing was renamed.** Module, theorems and `\label{sec:two-anchor-cascade}`
all keep "two-anchor" — that is **ch34A's own adjudication**, which repaired
the claim and kept the section. Use it as the precedent for this shape of
defect.

Two false sentences in the old header are gone: that
`PerelmanAnchoredAlphaCascade` "already derives every α-value from
α_Poincaré = 1 alone" (it `unfold`s *defined* constants, and α_BSD transports
**from** α_NS there), and that the NS hypothesis "reduces residual
conditionality" (adding a hypothesis strictly increases it).

**The measurement:** `hNS` is used for **exactly one** of the four capstone
outputs. α_YM (`hP,I7`), α_RH (`hP,I7,I9`) and α_QG² (`hP,hQG`) never touch
it; only α_BSD (`hNS,I6`) does. Four new theorems, three-axiom bar:
`perelman_only_cascade` (three outputs from the one Clay-awarded anchor — α_NS
and α_BSD are not even *variables*, so the independence is a property of the
**type**), `bsd_from_ns_leg` (α_BSD = α_NS/2 from I6 alone: a transport, not
structure), `two_anchor_cascade_factors` (the factorization kernel-witnessed),
and **`bsd_free_without_ns_leg`** — the counter-model: keep the anchor and
**all four** identities, I6 included, drop only α_NS = 3π/2, and α_BSD is free
for every real. The framework's entire exposure to its own asserted value is
**one degree of freedom at one node, certified**. Method: `r339` §4's (exhibit
the second solution a dropped condition admits) applied to the *leg* instead of
a branch.

**This is an upgrade, not a softening** — four of the five open-Millennium
falsifiability points now rest on the Clay-awarded anchor plus named
identities. `PvsNPAnchorReduction` turns out never to bind α_NS in any
theorem at all.

**Ledger 72 → 74.** `entry_rh_external_bridge` and
`entry_two_anchor_ns_leg_localized`, both `.proved`, both kernel-linked.
`ledger_coverage` and `ledger_registers` must always be bumped **together**;
the honesty gate now reads ten of twenty-eight. Two existing notes were
repaired for the retired framing.

**Book:** ch20 966→1002, ch34A 2365→2401, ch34 1192→1217. Acer gate on both
landings: 3 passes, 0 fatal, 0 undefined references, 1133 pages, overfull
signature at **zero delta** by WIDTH multiset — compare widths, never line
numbers, because your own insertions renumber later paragraphs.

## ACER FINISHED. DO NOT RESTART IT. (This reverses the 11-29 instruction.)

`acer_grind.sh` **exhausted its own queue and exited at 12:27 today** —
`Build completed successfully (2796 jobs)`, `rc=0`, and **no `HALT:` line**, so
its 4 GiB memory guard never tripped. Acer holds **3,742 of 3,749**
FourierPanels. The 11-29 section below says "DO NOT PULL. KEEP GRINDING" and
that it is "already running" — **both are now false**. Acer is idle.

Its remaining 7 panels are a nameable list, not a campaign, and Acer's oleans
still do not close Legion's gap: that tree is 144 commits behind and a pull
invalidates most of them.

**`pgrep -f <pattern>` through ssh SELF-MATCHES your own command.** I
"confirmed the grind alive" twice with `ssh acer 'pgrep -f acer_grind.sh'` and
both PIDs were my own shells — the check could never fail. Use
`ps -eo pid,etime,cmd | grep -E pat | grep -v grep`, and corroborate with a side
effect (newest olean mtime, a log tail), never a process list alone.

## Legion IS still grinding a panel lane — do not add load

A `lake build PF.Analytic.FourierPanels.Seg32Range_c815_64` lane was live at
the time of writing. The "do not start a third lean lane on 22 GB" rule in the
11-29 section still stands.

## Landed today: the appendix's FOUR-ITEM ORDER IS COMPLETE

Nine new modules under `PF/Grothendieck/`, every declaration on
`[propext, Classical.choice, Quot.sound]`, zero warnings, no `sorryAx`:

| item | verdict |
|---|---|
| (1) define `C_FRO` | done (11-29) |
| (2) `J_fractal`'s axioms | **done, and `fractalJ` IS `J_fractal`** by Kraft equality |
| (3) `A_k ≅ Sh(C_k,J_k)` | **OBSTRUCTED** — the site is dual to `A_k`'s DIAGONAL MASA, `3^k` against `9^k` |
| (4) the limit | **OBSTRUCTED** — `Spec(T_∞) = ∅` was already proved at r217; the site has points, the substrate has none |

Plus `IsSheaf fractalJ cohPresheaf` (no binders), and the observables: the churn
glues at **Ψ = 1/9** for a global pair and at **Ψ = 1** for localized pairs
(additive, because purity and churn are *measures* and subtrees partition), and
`ch_2` is **not** a section — its additivity defect is the universal constant
`2` — while its **0.95 gate IS a sublevel set of a section**, attained at
relative depth 3.

**Two things not to overstate.** None of this refutes `thm:timeless_topos`; it
closes the route its own sketch proposes. And the `ch_2` work is the
**ENTANGLEMENT form only** — the Chern–Weil name form cannot carry a number as
written, and "0.95 is not a free parameter" remains **withdrawn as overstated**.

## The kernel ledger grew 61 -> 72 entries

Fourteen are now Grothendieck entries. Two are `.refuted` (requirements 3 and 4)
and one more `.refuted` records that the appendix's *literal* `J_fractal`
specification forces the discrete topology. `ledger_coverage` and
`ledger_registers` were bumped together each time, as that gate requires.

## The book, and ONE change Pablo should see

`appendices/appendix_grothendieck.tex`, **662 -> 1066 lines** over seven
patches. **I changed the displayed specification of `J_fractal` in
Theorem `thm:timeless_topos`** — it now requires the covers to be pairwise
non-overlapping — because the companion proves the condition *without* that
clause forces the discrete topology, which would make the theorem vacuous. It is
marked as a dated correction immediately after the theorem, with the
counterexample and the Lean name. **A theorem's statement is his call; it is
flagged and reversible.**

**pdflatex is on ACER, not in Legion's WSL.** Tar
`Principia_Fractalis_master_folder` over and gate there. Every patch was gated:
0 fatal, 0 undefined references, 1132 pages, and the overfull-box signature
attributed per input file at **zero delta** against master.

## Still Pablo's, do not cross

1. T=15 release gates **G4** (referee live) and **G5** (go-ahead).
2. mathlib #46607 — needs `gh auth refresh -h github.com -s workflow`, his step.
3. Public replies on GitHub/Zulip, always his keyboard.

# Carried forward from the 2026-11-29 Legion status

Written for the Acer Claude Code instance and any later session. Read this
before planning anything; it is the authoritative record of what landed today.

## Master is `a80dc301`. 13 commits merged today, by refspec push.

Never `git checkout` in `pf-push-20261120` — it reverts the whole tree and then
fails on HEAD. Merge with `git push origin <branch>:master`.

## ACER: DO NOT PULL. KEEP GRINDING.

`acer_grind.sh` is producing and that is exactly the right job. Two hard facts:

* A pull on Acer **invalidates 6,901 of its 10,203 oleans** (tree is 144
  commits behind, 51 master modules absent). The panel work is ~90% durable
  across the master delta — only 98 of its 1,059 entries are touched — so
  grinding is worth far more than syncing.
* Acer **cannot** do the full rev-2 build. Legion's warm tree is the only one
  byte-identical to master.

So: keep `acer_grind.sh` running on FourierPanels. Do not stop it. It has been
stopped twice before on the argument that panels "gate nothing"; they gate
nothing *and* the work is durable, which is why it stays up.

## Panel compute — 93% done, and BOTH machines are grinding

Measured 2026-11-29. The panel universe is **8,384** modules, not the 3,749 of
the FourierPanels family alone -- quoting that family as "the whole gap"
understates how far along this is.

| family | built | total | left |
|---|---|---|---|
| `FourierPanels` | 3,195 | 3,749 | **554** |
| `PilotBoxes` | 166 | 166 | **0 — CLOSED** |
| 20 x `RiemannXiBox*Panels` | 4,560 | 4,560 | **0** |
| `XiPanels` + `XiPanelsT15` | 126 | 126 | **0** |
| **total** | **7,830** | **8,384** | **554** |

Whole Legion PF tree: 10,896 sources, 10,380 oleans. Acer independently:
10,838 sources, 10,377 oleans, `acer_grind.sh` up 22 h and currently on
`Seg40Range_c821_64` with its lean child at 9.1 GB.

Trajectory: the 2026-11-27 note recorded 1,052 panels remaining; it is now 554.
**Do not add load.** Both machines are saturated and a third lean lane does not
fit in 22 GB.

**Acer's tree is NOT under `~`.** It is
`/Storage 2TB/home/xluxx/Principia-Fractalis-ACTIVE/PF_Lean4_Code` -- a 2TB
mount, and **the path contains a space**, which silently breaks
`for d in $(find ...)` word-splitting. A probe of `~/pf-*` finds only logs and
reports an empty tree. Quote the path, or measure with `-print0`/`while read`.

## The remaining build work is ONLY FourierPanels

* **PilotBoxes: 166 / 166 — CLOSED.** All 166 oleans load in ONE environment,
  rc=0, 0 errors, 0 sorries. The two `c829_64` boxes were checked separately:
  29 declarations, all on `[propext, Classical.choice, Quot.sound]`.
* **FourierPanels: ~590 of 3,749 remaining.** This is the whole gap.
* `Box900Bridge_t14p5`: built.

### Build PilotBoxes with DIRECT `lean`, never `lake`

Measured side by side today: a `lake build` of one PilotBox ran **2 h 06 m and
produced no olean**, re-elaborating panel oleans that already existed on disk,
while a dependency walk showed that target had **zero** missing dependencies.
Direct `lean` + explicit `LEAN_PATH` builds the same module in **~30 s**. 47
built that way: 0 failures, mean 29.9 s.

**The trick does NOT transfer to panels.** A direct panel build reached 9.1 GB
at 353 s — real elaboration, not dependency re-checking — consistent with the
lanes' 5–8 min each. The ~400 s/panel figure is REAL, and the CI arithmetic
against a 6 h cap stands.

**Do not start a third lean lane on Legion's 22 GB.** Two panel lanes at
~6–9 GB each already leave under 7 GB, and a panel needs 9+. `ulimit -v` is a
poor fit for Lean: it aborts with **rc=134** or segfaults with **rc=139** and
**zero error output**. That is the cap, not a defect in the module.

## Landed today: the Grothendieck layer (spine's terminal arrow)

Four new modules under `PF/Grothendieck/`, all on the three-axiom bar, all
inside PFClosure (gated via the BookClaimLedger import, so `PF.lean` was never
touched):

1. `TernaryFractalSite_2026_11_29` — `C_FRO` as the poset of ternary words
   under refinement (forced: the 3^inf UHF level-k factor is indexed by exactly
   those), plus a Grothendieck topology with all three axioms discharged by
   hand. Non-vacuous three ways, including that an *incomplete* subdivision does
   NOT cover.
2. `FractalSheafCondition_2026_11_29` — the coherent-weight presheaf is a sheaf
   (`Presieve.IsSheafFor`) for the base-3 subdivision cover; and provably FAILS
   once coherence is dropped. Coherence IS the sheaf axiom for this site.
3. `FractalLevel_2026_11_29` — separatedness at EVERY depth; a coherent
   assignment is determined by its values at depths `>= n`.
4. `FractalLevelSheaf_2026_11_29` — EXISTENCE at every depth, closing the sheaf
   condition for every iterated subdivision cover. Cross-checked: at n = 1 the
   construction reproduces the independently written depth-1 gluing.

**The result worth knowing:** the churn's `3^(-k)` weight is now forced by two
INDEPENDENT routes — the UHF connecting map (operator-side, `ChurnUHFScaling`)
and the gluing arithmetic of the site. Same number, no fitted constant. The
appendix's own verification ledger had recorded that "no chapter or appendix
relates the churn observable to the gluing arrow"; that relation now exists at
the level of the weight.

### What is NOT claimed — do not overstate this layer

* `fractalTopology` (refinement-density) is a **convenience choice** for
  discharging the axioms. It is **not** proved equal to the book's
  `J_fractal`, which is generated by the subdivision covers. Relating them is
  OPEN and claimed in neither direction.
* `IsSheafFor` for presieves, **not** `IsSheaf` for any topology.
* A sheaf of **weights** — nothing about `ch_2`, the churn observable, `A_k`,
  the projective limit, or `T_infinity` being a topos. Items (3) and (4) of the
  appendix's own four-item work order are untouched; `thm:timeless_topos`
  remains ASSERTED.

## The kernel ledger grew 57 -> 61 entries

`PF/Referee/BookClaimLedger_2026_11_21.lean`. Four new Grothendieck entries,
three of them `.proved` and **kernel-linked** (the obligation carries the term,
not a citation). Its two gates are kernel-checked and must be bumped together
when adding an entry: `ledger_coverage : ledger.length = N := rfl`, and
`ledger_registers`, one `rfl` per entry, whose docstring also carries a count.
`.unformalised` is defined IN THAT FILE as "no Lean counterpart at all", so an
entry must move off it the moment a module exists.

## Still Pablo's, do not cross

* **G4 / G5** — the T=15 endgame is finished and waiting on his review and
  go-ahead. `xi_T15_zero_count_identity_unconditional`, no binders, three-axiom
  bar, 43 chain files clean. It is the ARGUMENT PRINCIPLE, not a count, and
  **not RH**.
* **Announcement.** Pushing to GitHub and Acer is routine; telling people to
  come look at the code is his call alone. Nothing has been announced.
* mathlib #46607 has a green-light review; the rebase needs
  `gh auth refresh -h github.com -s workflow`, which is his step.


---

# Carried forward from the 2026-11-27 Legion status

I overwrote this file on 2026-11-29 instead of appending to it, which dropped
the sections below. They are restored verbatim. **Figures in them are from
2026-11-27 and are superseded where today's measurements differ** -- in
particular the panel counts (1,052 remaining then, 554 now), the branch/commit
table, and the closure size (1,769 then, 1,780 now). The *reasoning* in them
stands; only the numbers moved.

## Branch

`lean/ns-faithful-and-vacuity-retirements-2026-11-20`

| | |
|---|---|
| local HEAD | `b78c724b` |
| origin/\<branch\> | `5c98e544` — **4 commits unpushed** |
| origin/master | `bfa02f21` — HEAD is **46 ahead** |

**Correction to an earlier claim of mine**: I reported "43 commits unpushed,
never pushed." That was computed against a *stale remote-tracking ref*. Live
`git ls-remote` puts origin's branch at `5c98e544`; only today's four commits
are unpushed. The repo is PUBLIC and the branch is already on it, so pushing
the branch is not a new publication act. **Merging to master remains
Pablo-only.**

## Gates, measured

| gate | result |
|---|---|
| `lake build PFClosure` (pf-legion) | **exit 0, 5,594 jobs, 0 errors, 0 sorryAx** |
| closure size | **1,769 modules** |
| book (`pf_book_gate.sh`, bibtex + 3 pdflatex) | **1,110 pages, 0 LaTeX errors, 0 undefined citations, 0 undefined refs, 0 multiply-defined labels** |

## The two-tree rule — this bit us

`~/pf-push-20261120` is the **git clone**: 36 PF oleans, 2,452 mathlib. It is
not a build tree.
`~/pf-legion-20261120` is the **build tree**: 9,854 PF oleans, 6,866 mathlib.
Same pin `v4.24.0-rc1`, same mathlib rev `eed770a434`.

**Build in pf-legion, commit in pf-push, and parity-check between them.** On
2026-11-27 `PFClosure` was green while the *committed* source of two closure
modules would not parse at all:

```
PF/PNP_Wave56CrossGaloisLockAttempt.lean:495:43  unexpected token '/-!'; expected 'lemma'
PF/Referee/SevenMillenniumUnification.lean:106:17 unexpected token '#check'; expected 'lemma'
```

Orphaned doc comments of the `35ab64dd` class. `SevenMillenniumUnification` is
a referee capstone. A gate that reads sources differing from the committed ones
is worse than no gate: it reports green. Parity is now verified — PF/ identical
on every real source file, `PF.lean`/`lakefile.toml`/`lean-toolchain`/
`lake-manifest.json` all md5-match, and **0 orphaned doc comments across all
1,769 closure modules**.

To test a committed file without disturbing the build tree:
`cd $LEGION && lake env lean $PUSH/PF/<path>.lean`

Note: WSL git cannot finalize an index write on `/mnt/d`, where this
worktree's gitdir lives. Clear `index.lock` from PowerShell, or commit with
Windows `git.exe` using `GIT_DIR` + `GIT_WORK_TREE=\\wsl.localhost\Ubuntu\...`.

## THE finish-line gap — 12 book files carry no verification-status block

The rigor-ledger spec requires every chapter's central claim to carry a label,
and puts the six Millennium chapters at CONDITIONAL REDUCTION. 40 files comply.
These 12 do not, and six of them are the most referee-exposed in the book:

- **ch20_riemann_hypothesis** · **ch21_p_vs_np** · **ch24_birch_swinnerton_dyer**
  · **ch25_hodge_conjecture** — the Millennium chapters
- **ch34A_substrate_theorem** — the one load-bearing kernel-verified result
- **ch04_timeless_field** — the T_infinity chapter the spine runs through
- ch20_rev2_dirichlet_eta_inserts, appA_zeros, appJ, appL, appM_toe_diagram,
  appN_chapter_diagnostic_sheet

A referee opening ch20 or ch34A finds no ledger while 40 other files have one.
That asymmetry invites exactly the question the ledger exists to answer.
Measurement of the six is in flight; the labels are a judgement call and are
being written by hand, not generated.

## Stale items in PENDING_LEDGER_2026-11-24 — resolved, do not re-chase

- **"ch07 fine-structure retraction, Acer working tree only, NOT on Legion"** —
  it landed. ch07 body now reads "rests on a value of $R_f(1,2)$ that the
  series does not take", with $R_f(1,2)=-\pi^2/12$ machine-checked as
  `dirichletEtaExt_at_two`. The book no longer asserts a claim its author had
  determined false. What had *not* landed was the label; fixed in `b78c724b`.
- **"appL's 109 anchors each axiom-free"** — appL already carries the honest
  caveat at lines 209 and 545 (`Prop := True` is trivially axiom-free).
- **"3 files with undisclosed `Prop := True`"** — measured as **2**, not 3:
  `NumberTheory/AndrewsCurtisFrameworkAttack` and `Referee/FrontierLedger` have
  one each; `Empirical/ProblemClassTriClass_2026_06_22` has **zero**.
- `localAt` injectivity — closed at `e0b4c34d`.

## What is Pablo-only

1. Merging the branch to public `master` (46 commits).
2. mathlib PR replies — #46607 CI red on a stale fork base; #42100 needs an
   `awaiting-author` reply. Public comments are his keyboard, always.
3. Remaining book judgement calls: appB's third mass-gap figure `0.7329 GeV`,
   appC's `Tr(F Fᵀ)` sign, ch25's abelian 4-fold label, appH↔appC scale
   reconciliation, ch03:313-320's `Δ_P` vs `Δ` notation collision.

---

# Legion — 2026-12-26, Revision 2 source is in master

**`origin/master` = `fa85ff7ea02fa40285351034ba19046a3a439a4b`** (verified by
`git ls-remote`). Two commits:

- `042cac377` — Revision 2 source replaces the master manuscript folder
  (172 files, +68,403 / -13,658)
- `fa85ff7ea` — the Grothendieck appendix duplicated every bibliography key
  it declared (RGroth.10)

## What changed, and why it matters to anyone editing the book

`Principia_Fractalis_master_folder/` **no longer holds master's old
manuscript.** It now holds Revision 2's tree — the one with the revision
markers and the per-chapter Record of Revisions. Before this commit that folder
had **zero** revmarks while `README:252` called it "revision 2", and Revision
2's source existed only on Legion's WSL at `/home/xluxx/pf-rev2-20261213`,
never in git. The repository shipped a revision-2 PDF beside source that could
not produce it.

The folder's own build now reproduces the committed `main.pdf` exactly:
**1,453 pages, 14,297,384 bytes, 0 errors, 0 undefined control sequences,
0 undefined citations, 0 undefined references.**

**Build recipe changed — the index was empty for every build ever run.** The
manuscript loads `makeidx`, calls `\makeindex`, prints `\printindex`, and
carries 127 live `\index` entries, but no recipe had a `makeindex` pass, so
`main.ind` never existed. The recipe is now:

    pdflatex main && bibtex main && makeindex main \
      && pdflatex main && pdflatex main && pdflatex main

Four pdflatex passes, not three. README has it.

## Checked against Acer before pushing

Acer (`xluxx-Nitro-AN515-58`, up 5 days, idle) had 29 uncommitted files, of
which 27 are `.pre-*` / `.before-*` backups or vendored directories and one is
`verify_l4l.sh`. Two branches carried unpushed manuscript commits —
`lean/hygiene-tokens-2026-12-19` and `lean/acer-runner-switch-2026-11-20`,
touching `ch07_constants.tex` (+95/-20) and `ch09_spectral_unity.tex`.

**Both are subsumed by Revision 2 and nothing was lost.** Acer's ch07 work
marked the fine-structure theorem "SUPERSEDED" and reconciled the heuristic
`R_f(1,2) ~ 0.0233812` against the Lean-proved `-pi^2/12`; Revision 2's R7.11
does the same reconciliation, **retitles** the theorem to "Resonance at
alpha = 1", marks it refuted, and withdraws the downstream "Fine Structure
Running" prediction. Acer's ch09 edit removed the phrase "complete resolution";
Revision 2 removes it and adds "*It does not prove P != NP*" with the withdrawn
gap figure and a pointer to R9.7.

Acer's local `master` is **283 behind** `origin/master` with nothing ahead.
Rebase before touching the manuscript.

## Deliberate retentions — do not "fix" these

The build reports **4 multiply-defined labels and 2 duplicate destinations**,
and all of them are decisions the book made on purpose:

- `cor:real-eigenvalues` is declared twice. `appJ_riemann_convergence.tex`
  states in its own text that "the duplicate is recorded and the published label
  is not renamed" (RJ.9).
- Chapter 9's local `thebibliography` is "retained as printed" (R9.15), which is
  where `odlyzko1987` and `riemann1859` come from.

The Grothendieck appendix's local bibliography **was** removed in `fa85ff7ea`
(RGroth.10) on Pablo's instruction: all twelve of its keys already existed in
`bibliography.bib`, and under `gehry2001` the two lists named **different
books** — local "Conversations with Frank Gehry, Knopf" versus central
"Friedman, Gehry Talks, Thames & Hudson" — while the appendix quotes Gehry,
a living author, through that entry. The full list is reproduced inside
RGroth.10 so nothing is hidden.

## Still owed

- The Gehry and Kiefer quotations have no located page and no in-text citation
  (RGroth.4 owes "locating all five"). **Do not add a citation to close this** —
  RGroth.4's own reasoning is that writing an unverified page number "would be
  the same defect in a smaller font", and adding an unverified `\cite` is that
  same class.
- Indexing stops after chapter 6: 102 of the 127 `\index` entries are in
  ch01-ch06. Authoring gap, not a defect.
- `ch32` has had one revision pass, not an exhaustive one; its own record says so.
- Two sites were left as published because they have more than one reading, and
  are named in RF0.18 rather than guessed at.
