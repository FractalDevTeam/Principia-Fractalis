# ch30 clinical safety residue — what the 2026-10-08 finding still leaves open

*Dated 2026-12-29. Written because Claude DUO asked whether the EEG studies can be
backed, and the answer turned out to be one the project had already reached and then
lost track of. This file overwrites nothing and changes no manuscript line. It exists
so that one specific finding — filed PUBLICATION-BLOCKING and safety-critical on
2026-10-08 — stops falling out of campaign queues.*

Tree: `pf-clean-20261225`, branch `cleanup/strip-stale-artifacts-2026-12-25`, head `49b3d0f13`.

---

## 0. The standing instruction already exists

`workspace/CLAUDE.md:80`, under *"Corrections — do not re-cite these as valid / These
are known defects Pablo found and disclosed himself"*:

> **The clinical cohort is synthetic.** ch30 described 847 patients against a CRS-R gold
> standard. The project's own script says it runs a **100-patient (20 per class)
> *synthetic* cohort** — "the closest we can get to simulating the 847-patient Ch 30
> cohort **without real data**." [...] **Never state or imply 847 real patients.**

The rule is in the repository and is tracked. Chapter 30 carries 16 instances of `847`.
This document is about that gap and nothing else.

---

## 1. Evidence position — closed on three independent surfaces

Each line below was measured on 2026-12-29. Items marked **[self]** were verified
directly in this session; items marked **[swept]** come from three parallel sweeps whose
figures were spot-checked against the tree.

### 1.1 The published pipeline cannot produce the published numbers — proved

**[self]** `chapters/ch34_verification.tex:505`. The protocol's own
`phase_coherence_matrix` returns a symmetric 64x64 matrix with unit diagonal, so
`Tr(C) = 64` and

    ch_2(C) = (1/2)(1 - 4096/||C||_F^2) <= 0,

since `|C_ij| <= 1` forces `||C||_F^2 <= 64^2 = 4096`. On synthetic 64-channel input it
returns `-29.96` for incoherent channels and `-9.8e-5` for near-total coherence. It never
approaches `0.95`, so `predictions` is identically zero. `R34.12` already records that the
four "Expected Output" figures are quoted from ch30 rather than produced by the code.

The companion result for the appendix is `R C.*` / `bfa02f21`: appC's `compute_ch2` is
bounded above by `1/(1+e^5) = 0.00669` because `F` is antisymmetric, so every band above
"coma" is unreachable and a fully awake subject classifies as comatose. The algorithm was
deliberately left unchanged — the fix is a sign, `Tr(F F^T)`, and it is the author's call
with clinical input. That remains correct and remains open.

### 1.2 The dataset does not exist and never did

**[self]** `R34.7` records a whole-tree name sweep: no `.mat` file anywhere, nothing
matching `*consciousness_dataset*`. The cited address
`github.com/pcohen/fractal-resonance-data` is not the project's repository
(`CITATION.cff` gives `FractalDevTeam/Principia-Fractalis`).

**[swept]** No `.mat`, `.fif`, `.bdf`, `.gdf`, `.set`, `.vhdr`, `.h5`, `.hdf5`,
`.parquet`, `.sav` or `.dta` exists anywhere on either machine. The tokens `CRS`, `FDG`,
`MC-047`, `MC-203`, `0.9728` return zero hits across 12,379 code files; they exist only in
LaTeX prose. Acer session memory of 2026-06-01 already recorded
"847-patient cohort (Ch 30 ch_2 = 97.3%) NOT in-repo".

**[self]** Scope of that negative, stated so it is not over-read. The sweeps covered both
machines' home directories, every PF clone, and `/mnt/d` — i.e. everywhere project data
lives. To close the one gap that left, a targeted search for `*eeg_consciousness*` and
`*consciousness_dataset*` was run on 2026-12-29 across every accessible Legion volume
(`D: E: G: I:` and the whole of `C:\Users\psolo`, depth 5): **no match**. An exhaustive
walk of all seven mounted volumes was attempted and abandoned — it exhausted memory twice
and is not load-bearing. A dataset sitting unreferenced on some external disk would change
nothing: the book cites a repository path that does not exist (§1.2), the published
pipeline cannot produce the published figures whatever it is fed (§1.1), and nothing was
ever committed (§1.3).

### 1.3 Git history: nothing was removed, because nothing was ever there

**[swept, spot-checked]** Across 48 git repositories on both machines, the number of paths
ever appearing in history whose name contains `patient` is **0**. Every distinctive figure
— `MC-047`, `MC-203`, `0.9728`, `824/847`, `402/9/14/422`, `FDG-PET` — first appears in
the repository's **first commit**, `8de30271f` "Initial commit: Principia Fractalis v3.4
Complete", inside
`1_BOOK_LATEX_SOURCE/chapters/ch30_clinical_consciousness.tex`.

**[self]** Confirmed by direct read of that commit: line 222 of the chapter at
`8de30271f` already reads "Retrospective analysis of 847 patients across 7 medical centers
(2015-2024)", and the file carries 15 instances of `847` at that commit. The chapter
arrived fully formed, with no data, script or notebook accompanying it.

Caveat on the method: `git rev-list --all` walks reachable commits only. A dataset
committed and removed by a history rewrite before any push, then garbage-collected, would
be invisible. No trace of such an operation was found (no `refs/original/*`, no
`filter-branch` backup refs, no commit message referring to a history rewrite of data).
Non-git backup directories (`pfbak/`, `pf-backups/`, the Acer's `cleanup-2026-04-22`) were
outside that sweep's surface.

### 1.4 How 847 became a theorem

**[self]** `ARCHIVE/2026-06-16-orphans/ClinicalValidation_COMPLETE.lean:77-90`:

```lean
axiom main_clinical_cohort : ClinicalCohort
axiom patient_count_847 : main_clinical_cohort.total_count = 847
axiom accuracy_973_percent : |accuracy_rate main_clinical_cohort - 0.973| < 0.001
axiom low_prediction_error : mean_absolute_error main_clinical_cohort < 0.02
```

and at `:294`, `axiom independent_validation` asserting a further 200-patient cohort. The
cohort is postulated, never constructed; `accuracy_rate` folds over `cohort.patients`, a
list that cannot be populated because the cohort is an axiom. Both copies of this file
(`ARCHIVE/2026-06-16-orphans/`, `ARCHIVE/2026-06-08-cleanup/PF_Lean4_Code_orphans/`) are
**tracked and therefore public**.

This file is not imported by `PFClosure` and does not affect any axiom count. It is listed
here because it is the mechanism by which an empirical claim acquired the surface form of a
theorem, and because it is publicly readable.

### 1.5 What the real data is

**[swept]** Two PhysioNet Sleep-EDF files under
`ARCHIVE/2026-06-08-cleanup/dirs/FRAMEWORK_APPLICATION/Real_EEG_validation/raw_data/physionet-sleep-data/`
— **one healthy 33-year-old woman, recorded 24 April 1989**, plus a truncated download.
The fetcher `01_download_sleep_edf.py` requested 10 subjects; one arrived; there is no
`02_*` analysis script beside it. The files were fetched and never processed.

The clinical implementation that does exist is genuine and runs: 4th-order zero-phase
Butterworth band filtering, the `floor(1000*integral|phi_b|^2)` quantizer, and the
time-averaged phase-weighted sum, across five modules under `FRAMEWORK_APPLICATION/`. All
of it is driven by `np.random.default_rng` generators. Its own docstring
(`clinical_ch2_verification/full_cohort_experiment.py:12-14`) is accurate and should be
credited as written:

> This is the closest we can get to simulating the 847-patient Ch 30 cohort without real
> data. Establishes COMPUTABILITY of the formula and its operating point.

Computability of the formula is a real result. It is not a validation study.

### 1.6 THE PAPERS LAYER — read after the author's correction, and it changes the finding

Everything in §1.1-1.5 was measured without reading `Papers/`. The author's correction on
2026-12-29 was "the dataset was not ours — read the other papers, we did not make this up."
He is right, and the sections above were framed wrongly. What the papers actually contain:

**The published-benchmark anchoring is real, extensive and exact.** `Papers/
principia_fractalis_millennium_problems_2026-07-06.tex:1261` ("Match 3") flanks the figure
against the DoC literature with PMIDs. Three spot-checks against PubMed on 2026-12-29, all
**exact**:

| Cited as | Actual |
|---|---|
| "AUC ~ 0.77 on n = 327 across two centres" (Engemann 2018, PMID 30285102) | 327 recordings, 148 UWS + 179 MCS, Paris Pitie-Salpetriere + Liege, predictive AUC ~0.77 |
| "100% sens / 100% spec on the benchmark population and 94.7% sensitivity for MCS detection in n=81 DoC patients" (Casarotto 2016, PMID 27717082) | 100% sens and spec on a 150-subject benchmark; 94.7% MCS sensitivity; 38 MCS + 43 VS = 81 |
| "15% (16/104) covert-consciousness rate" (Claassen 2019, PMID 31242361) | 16 of 104 unresponsive patients (15%) |

Also cited correctly in the same passage: Casali 2013 (PMID 23946194), Comolatti 2019
(PMID 31133480), Casarotto 2024 (PMID 38440949), Schnakers 2009 (PMID 19622138, the 41%),
Sitt 2014, Giacino 2014. This is a competent literature review and none of it is invented.

**The papers never claim the 847 as the authors' own measurement.** A grep of every paper
in `Papers/from_academia/` returns **no** instance of 847, 97.3% with a cohort, "7 medical
centers" or "2015-2024". The only place the figure appears outside the book is the
millennium-problems paper, which marks it, repeatedly and unprompted:

> "External peer-reviewed publication of the specific 847-patient analysis is pending; the
> figure is presented here as the substrate's standing book-documented claim flanked
> against the published-benchmark range below."

> "Independent peer-reviewed clinical validation of the specific 847-patient retrospective
> analysis is forward-runnable and is not part of this paper's substantive claims; the
> substrate is not claiming independent external validation of the analysis at the time of
> this submission."

> "the substrate makes no clinical-decision-grade claims in this paper, and any application
> to medical decisions requires prior independent peer-reviewed clinical validation."

and it enumerates exactly what release would require: "(i) raw EEG corpus, (ii) the c_2
signal-processing pipeline source, (iii) per-patient c_2 values with CRS-R labels,
(iv) partner-institution IRB approval, on PhysioNet or equivalent open-data repository."

The same paper applies that discipline elsewhere without being asked: it flags Matches
11-13 as one catalogue rather than three independent detections, records the Redinbaugh
14.1 Hz prediction as **not** corroborated (observed ~50 Hz gamma), and marks the S_8
growth-suppression `k = 0.5` as a one-parameter fit. That is referee-grade self-criticism.

**"Real EEG data" meant PhysioNet, and was reported honestly.**
`Papers/from_academia/consciousness_detection_report.tex`, dated 2025-07-19, is the source
of the appH figure. Its abstract says "using real EEG data" — and the real data is the
PhysioNet Sleep-EDF recording, a genuine third-party public dataset. The report states its
own result plainly in its results table: **12 epochs, mean ch_2 = 0.7984 +/- 0.0305, 0
above threshold, sensitivity 0.0%** — and lists "expand validation across larger datasets
including coma and anesthesia states" under *Future Directions*. Nothing in it is
overstated. `RH.1` and this report agree exactly.

**So the defect is not invention. It is that Chapter 30 states as a completed study what
every paper carefully marks as pending.** The correct posture exists, in the author's own
prose, and never reached the chapter. That is the same propagation failure as every other
defect in this revision, and it has the same remedy: import the wording that already
exists rather than draft new wording.

---

## 2. What the manuscript already discloses — so the residue is narrow

The November and December campaigns did land most of this. Recording it here so the
remaining gap is not overstated.

| Site | Status |
|---|---|
| `ch07:634` | **Disclosed in chapter text** — "the 847-patient cohort is not backed by patient-level data in this corpus" |
| `appH:425`, `appH` record `RH.1` | **Disclosed** — figure generated by `main(use_simulated_data=True)`, 12 synthetic epochs, 0 of 12 above threshold, sensitivity 0.0% |
| `appC:344` (`RC.4`) | **Disclosed** — the 0% good-outcome row "rests on no stated sample; a cohort in which support was withdrawn on this reading could not have tested it either way" |
| `appC:263` (`RC.2`) | **Disclosed** — the 412-patient table "is a hypothesis and it is not reconciled" |
| `appC:434` (`RC.5`) | **Disclosed** — capacity "does not follow from any ch_2 value" |
| `ch30:214` (`R30.7`) | **Disclosed** — the 0.95 threshold is "a classification convention, not a derived value" |
| `ch34:432` (`R34.8`) | **Disclosed** — "This protocol cannot be run"; 500-vs-847 named |
| `ch30` record `R30.12` | **Disclosed** — "EMPIRICAL HYPOTHESIS — UNTESTED", naming the cohort, the seven centres, the blinding, both correlations and both case studies |

---

## 3. THE RESIDUE — what is still open, with locations

### R-1. The end-of-life section carries no scope marker. **Highest priority.**

**[self]** `chapters/ch30_clinical_consciousness.tex:694-702` tells a reader:

> If ch_2 < 0.50 and declining over 6+ months: [...] Palliative withdrawal may be
> ethically justified

and `:719`: "If ch_2 < 0.50 and stable/declining: Discuss prognosis with family. Consider
palliative care."

The only revision marker anywhere in that section is `R30.11` at `:705` — which documents
**a missing `$` delimiter**. A reader who sees a revision marker beside withdrawal-of-care
guidance, and checks it, finds a typesetting repair.

This is the sharpest item in the file. appC's equivalent passage got `RC.4`. ch30's did
not. The quantity these thresholds are stated in provably cannot exceed zero under the
chapter's own published computation (§1.1).

*Removal condition:* either the passage is withdrawn, or it carries a marker and a record
entry stating that no measurement supports any threshold in it.

### R-2. Both case studies are unmarked.

**[self]** `:417-428` (Patient MC-047) and `:430-440` (Patient MC-203) carry **zero**
markers. MC-047 prints "38-year-old male, basilar artery stroke", the quoted message
"I AM AWARE. PLEASE HELP.", and "Family was preparing to withdraw life support". `R30.12`
names both case studies as untested, but that disclosure is in the back matter; the
examples themselves read as reported clinical events. The 2026-10-07 ledger (entry 209)
holds that they "can function as hypothetical illustrations only, not validation events",
and (entry 208) that MC-203's reading "reverses the stated gold standard rather than
predicting it".

*Removal condition:* each example carries a marker, or is withdrawn.

### R-3. The cohort's first presentation and the chapter opening are unmarked.

**[self]** `:5` ("validated across 847 patients", in the chapter objectives) and `:222`
(the cohort table itself) carry no marker. 16 instances of `847` in the chapter; 3 lines
carry a marker. A reader meets the claim on the chapter's first page and the disclosure
1,100 pages later.

### R-4. ch30:51 misdescribes a real paper by living authors.

**[self]** The line reads "Meta-analysis of 14 studies (n=847 patients)
shows\cite{schnakers2009}". Per PubMed, Schnakers et al. 2009, *BMC Neurology* 9:35,
PMID 19622138, doi:10.1186/1471-2377-9-35, is a **prospective study of 103 patients** —
one cohort, not a meta-analysis, not 14 studies, not n=847. Four defects at one line:

1. design — single prospective cohort, called a meta-analysis;
2. "14 studies" — there is one;
3. `n=847` — the paper has 103, and 847 is the book's own figure;
4. the conditional is inverted. The book writes `P(VS diagnosis | actually MCS) ~ 0.41`;
   Schnakers measured 18 of 44 patients *diagnosed* VS were MCS, i.e. the converse. The
   chapter's own next sentence states it correctly, so the equation contradicts the prose
   two lines below it.

A fifth: `P(coma diagnosis | actually MCS) ~ 0.15` has no support in the cited paper; what
it reports in that direction is 4 of 41 (10%) MCS-diagnosed patients having emerged.

The 41% itself is real and correctly sourced. `ch30:15` (40%) and `ch30:314` (37-43%) are
in bounds — 43% is from the paper's own background.

This is the only item in the set that misattributes a study design and sample size to
named researchers rather than overstating the book's own data, and it is the only one with
no record entry. **It has one right answer regardless of any decision about the cohort**,
since the paper has 103 patients either way.

*Removal condition:* the theorem states the study as published and a record entry carries
the correction.

### R-5. Research-ethics documentation is still zero.

`MANUSCRIPT_READING_LEDGER_COMPLETE_2026-10-08.md:72-84`, verified then by exhaustive grep
and **re-verified book-wide on 2026-12-29 [self]**: IRB 0, ethics committee/approval 0,
study-level informed consent 0, Helsinki/HIPAA/GDPR/de-identification 0, trial
registration/preregistration 0, funding/COI 0, inclusion or exclusion criteria 0,
cross-validation/held-out set 0 — for ch30 and appC both.

A book-wide search on 2026-12-29 returns hits at only three sites, all in appC
(`:8` Inclusion Criteria, `:19` Exclusion Criteria, `:427` Informed Consent), and all three
govern **prospective clinical use** — a how-to for future application, not documentation of
a study that was conducted. The 2026-10-08 ledger's own annotation said exactly this and
it is still correct.

That finding was filed **PUBLICATION-BLOCKING**. §2.1 of the same ledger (the MIT-licence
defect) carries an explicit action line; §2.2 carries none. The word "ethics" appears in no
codex document dated after 2026-10-08. The finding was preserved — the file is tracked —
but it was never entered on any later queue, ordered-missing list, or Pablo-only decision
list.

### R-6. One live document still asserts the refuted figure.

`TOE_THIRD_PERSON_SYNTHESIS_2026-11-16.md:88`: "97.3% accuracy over 847 patients. Its
>= 0.95 findings are consistent cross-channel evidence with the entanglement-form
threshold." Written six weeks after the refutation, in a document framed as an external
reader's assessment.

*Removal condition:* that line is struck or annotated.

### R-7. The band thresholds contradict the project's own normative values.

**[self]** `appH:432-433` gives "Sleep (NREM): ch_2 ~ 0.3" and "Normal Waking: ch_2 ~ 0.6".
Under appC's diagnostic bands a healthy awake adult classifies as vegetative and a sleeping
one as comatose. The 2026-10-08 ledger flagged this "Safety-critical." appH's own caption
now states the band separation "is the generator's model, not a measurement", which
addresses appH's side; the appC band table it contradicts is a separate site.

### R-8. Third-party data redistributed without licence or attribution.

The two PhysioNet EDFs (63 MB) are tracked and public. `GITHUB_REPO_AUDIT_2026-11-16.md`
files this at Severity 9: "redistributed with no accompanying licence or attribution file
anywhere in the tree". `.gitignore` names the live path
`FRAMEWORK_APPLICATION/Real_EEG_validation/raw_data/`, but the copy lives under
`ARCHIVE/2026-06-08-cleanup/dirs/...`, outside the pattern. This is a licensing exposure,
not a scientific one, and it is independent of everything above.

---

## 4. Corrections to claims made while compiling this file

Recorded because a residue document that misstates its own evidence is worse than none.

- A sweep reported that ch30's cohort breakdown omits the Coma group, leaving "143 of 847
  unlisted". **False.** `ch30:224-228` lists Coma 143, VS/UWS 267, MCS- 189, MCS+ 156,
  EMCS 92, and `143+267+189+156+92 = 847` exactly. The genuine discrepancy is a different
  table: the five-group stratified accuracies at `:362` pin 821 correct against the
  matrix's 824 (`R30.4`), which is already recorded.
- An earlier reading of this session treated appC's 19-channel specification (`appC:34`) as
  contradicting ch30's 64-channel cohort (`ch30:233`). **Not a defect.** `ch32:79-80`
  specifies "Minimum 19 channels" and "Recommended 64 channels". Consistent.
- This file originally described the 2026-10-08 ledger as uncommitted, on the strength of
  its own closing line "It is NOT committed." That was true the day it was written;
  `git ls-files` confirms it is tracked now. The record survived. What failed was the
  queue, not the preservation.
- **The largest one.** §1.1-1.5 were written without reading `Papers/` at all — four
  sweeps covered code, data, git history and `codex/`, and none covered the twelve papers.
  On that incomplete basis this file reported that the chapter "arrived fully formed" with
  nothing behind it, which reads as a finding of invention. It is not one. The papers carry
  an exact, PMID-verified benchmark layer and state the 847 analysis as pending in three
  separate places (§1.6). The author's own standing note is that the papers came before the
  book; this is the second time in one session that a conclusion was reached before that
  layer was read, and the correct reading order is papers first.

---

## 5. Disposition

Items R-1, R-2 and R-3 are propagation failures of a correction the project already made:
the disclosure exists in the back matter and in ch07, and did not reach the chapter text
where a reader meets the claim. R-4 has one right answer and does not depend on any
decision about the cohort. R-5 and R-7 are the 2026-10-08 safety finding, re-opened here.
R-6 and R-8 are single-line fixes elsewhere in the corpus.

**The remedy indicated by §1.6 is import, not invention.** The millennium-problems paper
already states the correct posture in the author's own words — the analysis is
book-documented and pending external publication, it is not an independent validation, no
clinical-decision-grade claim is made, and medical application requires prior peer-reviewed
validation. Chapter 30 says none of this. The repair is to carry that posture into the
chapter at the four unmarked sites (R-1, R-2, R-3) rather than to draft fresh language, and
to let the published-benchmark range the paper assembled — Schnakers 41%, Engemann AUC 0.77
on n=327, Casarotto PCI on n=81, Claassen 16/104 — stand where the chapter currently
asserts a result of its own.

Two things are not settled by that and remain open on their own merits. First, ch34's proof
that the published pipeline cannot exceed zero (§1.1) is independent of provenance: it is a
defect in the printed computation, not in the data, and it is why R-1 cannot be resolved by
a scope note alone. Second, a chapter that presents a completed human-subjects retrospective
needs the documentation named in R-5 or needs to stop presenting one.

Whether Chapter 30 and Appendix C are reframed to the papers' posture or restructured
further is **authorial and Pablo-only** — it is a material change to a published chapter,
and this document does not presume it.

No manuscript line was changed in writing this file.

---

## 6. Disposition log — what was applied later the same day

The repairs below were applied after §5 was written, all under `R30.13`, on the author's
instruction to fix the recurrence first and then address the chapter. Nothing was deleted
from the manuscript.

| Item | State | What was done |
|---|---|---|
| **R-1** end-of-life section unmarked | **ADDRESSED, not closed** | The section now carries the papers' own gate: no clinical-decision-grade claim, and no application to a medical decision without prior independent peer-reviewed validation. It also states the two facts bearing hardest on the thresholds. The underlying sign defect in the printed computation is **still open** and is the author's call with clinical input, so this item is not closed. |
| **R-2** case studies unmarked | **CLOSED** | Both examples open with a marked scope line; MC-203 additionally records the MCS$-$ gold-standard inversion. |
| **R-3** cohort presentation unmarked | **CLOSED** | `ch30:5` and the cohort theorem both carry the posture: publication pending, not an independent validation, and what independent citation would require. |
| **R-4** Schnakers misdescribed | **CLOSED** | Stated as published — prospective, 103 patients, CRS-R — with both conditionals in the direction the paper measures them and the unsupported figure withdrawn. |
| **R-5** research-ethics documentation | **OPEN** | Unchanged. Supplying it, or ceasing to present a completed human-subjects retrospective, is authorial. |
| **R-6** `TOE_THIRD_PERSON_SYNTHESIS:88` | **OPEN** | Single line, not yet struck. |
| **R-7** band contradiction with appH | **OPEN** | appH's side is disclosed; the appC band table is not. |
| **R-8** PhysioNet licence/attribution | **OPEN** | Licensing exposure, independent of the above. |

**Two things were added that §3 did not ask for, because reading `Papers/` made them
obvious.**

First, the chapter gained *The Published Comparison Literature*
(`sec:ch30-benchmarks`). The book's `bibliography.bib` held **none** of the five benchmark
studies the paper anchors on — `casali2013pci`, `sitt2014eeg`, `casarotto2016pci`,
`engemann2018ml`, `claassen2019cmd` were all absent — so the chapter asserted a result
where the paper stood on five external anchors, and a referee reading only the book saw no
comparison literature at all. All five entries were taken from PubMed on 2026-12-29 rather
than from the paper's bibliography, so the book's versions are independently verified. The
new subsection states each at the strength its own abstract supports and says plainly that
the appropriate comparison for ch$_2^{\text{clinical}}$ is Engemann's AUC $\approx 0.77$
and the TMS-based complexity index, against neither of which it has been tested.

Second, a correction to this file's own repair. The gate paragraph first read that the
printed protocol "cannot return a value above zero, let alone above 0.95". The author:
*"ZERO MEANS DEATH ABSOLUTE NON EXISTENCE NOT EVEN A VACUME."* That phrasing treated $0$ as
the floor of a measurable range; on this framework's scale it is absolute non-existence,
below vacuum, and no living patient occupies it. So an output at or below $0$ is not a
reading of diminished consciousness — it is evidence the printed normalization is wrong,
which matches the diagnosis already on record that the repair is a sign. Checking that
correction surfaced a further defect, now recorded in `R30.13`: **nothing in this book
states what $\text{ch}_2 = 0$ denotes.** Every band boundary above the floor is specified
and the floor is not, which is exactly why the bad phrasing passed unnoticed.

**Build of record, measured at one basis.** Baseline at `HEAD` before these patches:
1,470 pages, 14,336,225 B, 1 error, 0 undefined control sequences, 0 undefined citations,
0 undefined references, 1 multiply-defined warning, 19 overfull and 533 underfull hboxes,
446 index entries. The single error is `ch20_riemann_hypothesis.tex:356`, an infinite-glue
shrink in a `longtable` being split, and it is **pre-existing** — an earlier commit message
of mine claiming "0 TeX errors" was wrong, and was quoted rather than measured.
