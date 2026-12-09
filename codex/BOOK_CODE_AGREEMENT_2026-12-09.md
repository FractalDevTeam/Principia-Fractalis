# Book-to-code agreement: the index was blind four ways, and twelve citations were wrong

Date 2026-12-09. Master at start `5e01dd50f`. Instruments:
`codex/lean_index.py` (new, shared), `codex/chapter_lean_gate.py` (v6),
`codex/citation_triage.py`, `codex/citation_evidence.py`,
`codex/citation_residue_disclosed.py`.

## Headline

| | 2026-12-08 | 2026-12-09 |
|---|---|---|
| citations scanned | 1,391 | **1,402** |
| resolving to a PF declaration | 797 | **846** |
| of those, in a COMPILED module | 797 | **846** |
| PF citations whose module did not compile | 0 | **0** |
| VACUOUS flags | 2 | **4** (all four disclosed by the citing chapter) |
| UNRESOLVED | 137 | **84** |
| residue with no account | — | **11**, and each is named below |

**The gate's 137 was not a defect count and the 84 is not either.** What the
day actually found: the gate's name index could not see four whole classes of
Lean declaration, and under that blindness **twelve citations that disagree
with the code were hiding among hundreds of false alarms.** All twelve are
repaired.

## The four index defects

Each made real declarations invisible, so correct citations read UNRESOLVED
and wrong ones were indistinguishable from them.

**(1) `end` popped the NAMESPACE stack even when it closed a `section`.**
`PF/SubstrateRigidity.lean` opens `namespace PrincipiaTractalis` (:98) and
`namespace SubstrateRigidity` (:99), then uses named sections --
`section C3_CompletionUniversalProperty` (:556) / `end` (:948), and
`section C4_Elliott` (:957) / `end` (:1520). The scanner pushed no frame for
`section`, so those two `end` lines popped the two real namespaces. **Every
declaration below line 948 was indexed at the top level -- including
`T_infinity_rigidity` at :1541, the central theorem.** The book cites it
correctly as `PrincipiaTractalis.SubstrateRigidity.T_infinity_rigidity`, and
the gate called that citation unresolved. Corpus-wide effect: namespaces
captured went from 11,066 to 21,212.

**(2) Comments were scanned as code.** Lean block comments nest, and this
corpus writes long prose docstrings containing the words `end`, `namespace`
and `theorem`. Comment spans are now blanked with newlines preserved, so line
numbers and the vacuity slice still line up.

**(3) `_root_.`-prefixed names, and dotted declaration names.** mathlib
declares into the root namespace explicitly: `theorem
_root_.DifferentiableOn.analyticOnNhd` (Analysis/Complex/CauchyIntegral.lean:581),
`lemma _root_.riemannZeta_ne_zero_of_one_le_re`
(NumberTheory/LSeries/Nonvanishing.lean:407). Held verbatim, the name the book
cites never appeared. Dotted suffixes of the declaration name are now indexed
too, not only suffixes of the namespace stack.

**(4) A dotted `namespace A.B` line, and uppercase structure fields.**
`namespace PrincipiaTractalis.TuringEncoding` held as one stack entry never
generated the intermediate `TuringEncoding.ClassP`, which is the form ch21 and
appJ cite. And the field matcher accepted only lowercase initials, so the
type-valued fields of the Clay encodings -- `SmoothThreeManifold : Type`
(PF/Referee/StandardPoincareStatement.lean:44), `GaugeGroup`, `EllipticCurve`,
`Velocity`, `SmoothProjectiveComplexVariety` -- were invisible, and every
`Encoding.Field` citation in ch34A and appI read UNRESOLVED.

**Controls, so this cannot rot.** The gate now aborts unless the central
theorem resolves by all three routes it is cited under: bare leaf,
namespace-qualified below a named section, and module-path-qualified. The
triage carries a known positive per corpus (PF, Lean4Lean, mathlib, Lean core,
Python) and a probe that must be reported MISSING. Both printed 3/3 and 6/6 on
the run that produced the numbers above.

## The twelve citations repaired

Every replacement was read out of the Lean source first; the file and line are
in the repair script's comments.

1. **ch34A cited a pre-rename name.** `PrincipiaFractalisSubstrateTheoremHonestScope`
   does not exist: commit `bae780657` renamed honestScope to refereeScope, and
   the structure is `PrincipiaFractalisSubstrateTheoremRefereeScope`
   (PF/Referee/PrincipiaFractalisSubstrateTheorem.lean:492). **The same
   sentence already cited the renamed inhabitant**
   `principiaFractalisSubstrateTheorem_referee_scope`, so the passage
   contradicted itself. This is the defect class that shipped once before --
   and the 2026-12-08 reverse-citation check missed it because that check only
   covered the 33 names the two rename waves removed.
2. **appI mixed a file name into a namespace.** `PF.Ch24Descent2TorsionRatBridge20261017.*`
   -> `PrincipiaTractalis.Ch24DescentRatBridge20261017.Ecurve_rank_eq_zero`,
   which is what the file's own `#print axioms` line says (:180).
3. **ch34_verification dropped a module component.** The namespace is
   `PF.Referee.PrincipiaFractalisSubstrateTheorem` (:63), theorem at :481.
4. **ch24 cited a mathlib name mathlib does not have.** `not_fermat_42` is
   declared in the ROOT namespace -- Mathlib/NumberTheory/FLT/Four.lean:258,
   which is *after* `end Fermat42` at :256, and that file has no
   `namespace Int`. So `Int.Fermat42.not_fermat_42` was wrong by two
   components.
5. **ch20 invented a namespace.** There is no `XiPositive` module or
   namespace. `Xi_Positive_At_15` is declared at
   PF/Analytic/UnifiedClayClosureViaRouteBSpecificXiAndFullPinning_r288.lean:124
   inside `namespace PrincipiaTractalis.UnifiedClayClosureViaRouteBSpecificXiAndFullPinning` (:96).
6. **appL's RH bridge named two things that do not exist.**
   `ZetaCriticalLineFramework` appears in no revision of this corpus (git
   pickaxe over PF_Lean4_Code, PF_Coq_Code, PF_Lean4Lean), and
   `Complex.riemannZeta` in no revision of mathlib -- the declaration is
   `riemannZeta`, root namespace. The file's actual RH bridge is
   `RH_substrate_bridge_to_literal`
   (PF/Referee/SemanticBridgeAuditTrail_2026_06_19.lean:146).
7. **appL's Hodge bridge claimed a literal mathlib carrier that does not
   exist.** This is the substantive one. The bullet read "literal mathlib
   carrier `ProjectiveSpace` C (Fin 5)". `ProjectiveSpace` is not a mathlib
   declaration at this pin -- the type is `Projectivization`
   (Mathlib/LinearAlgebra/Projectivization/Basic.lean:43) -- the cited file
   records the Hodge substrate as the framework-defined
   `HodgeGeneralSurfaceSubstrate` under `PF_HodgeEncoding` (:65--73), and the
   refinement-pass appendix's own carrier table lists the Hodge carrier as
   framework-defined. **The P-vs-NP bullet in that same list had already been
   corrected the same way**, which is how the defect was recognisable.
8. **appL's intro counted six bridges** when two of the six claims do not
   stand. Now: four stand, two withdrawn, "six claims, not six bridges".
9. **appI named a mathlib lemma that is not there.** There is no
   `lintegral_sub_right_eq_self` at this pin (mathlib's translation lemma is
   `lintegral_add_right_eq_self`), and the residual appI describes is the
   Fubini--Tonelli swap, for which the proving file names the real lemma in its
   own words: "Mathlib has `MeasureTheory.lintegral_lintegral_swap`"
   (PF/Analytic/YoungConvolutionL1L2_2026_11_15.lean:53, theorem at :157).
10./11. **appL dropped a word from a predicate, twice.**
   `PositiveOnLineZetaOrdinates` is declared nowhere. The cited file's atomic
   facts are `PositiveOnLineZetaZeroOrdinatesCountable` and
   `...Nonempty` (:5, :13--14) -- ordinates OF ZEROS -- and the discharge is
   `positive_on_line_zeta_zero_ordinates_countable_discharged` (:150).
12. **appK's module names are a dated record.** Eight names from the
   2026-06-15/16 session; each is present in the history of `PF_Lean4_Code`
   and absent at HEAD, so those modules were renamed or absorbed by later
   waves. A dated record that quotes the corpus stays a record, so it gained a
   dated currency note rather than a rewrite -- the treatment ch34A's own
   adjudication established.

## The 84 unresolved, accounted for

Of 54 distinct tokens: **22 are the book deliberately citing a dead name to
report that it is dead**, 7 name a non-Lean artefact, 14 are Lean *terms*
rather than declaration names, and 11 are listed below.

The 22 are correct practice and must never be counted as defects. ch23 names
six deleted Yang--Mills axioms with their deletion dates. appN names five and
says "no such declaration exists in the corpus, under any of" them -- **an
independent git pickaxe confirms all five never existed**, so the book's
measurement is right. ch34_verification names five pre-2026-04-28 symbols
"that no longer exist at HEAD". ch24 states "`hasseWeil` occurs nowhere in
mathlib". Two of the 22 are today's own corrections, which quote the dead
names they retire.

The 11 with no automated account, each adjudicated by hand:

* **7 appK session-log names** -- covered by the currency note added today,
  which sits further from the citation than the detector's 300-character
  window reaches. Recorded here rather than tuned away.
* **`DirichletEta`, `OmegaTailBound`** -- module-family prefixes in prose
  ("Thirty-one `DirichletEta` modules sit in `PF.lean`'s import closure"),
  not single declarations.
* **`DeepSubstantiveCore`** -- a conjunct label inside a bundle name.

## The four vacuity flags

Two are long-standing and disclosed: `BSD_equality_holds` (ch24 leads with the
gravestone) and `scope_tensor_carrier_untouched` (ch04 cites it as the scope
marker it is). **Two are newly visible because the index fixes let them
resolve at all:** `BochnerMinlosOnNuclearSpaces` and
`WightmanReconstructionTheorem`, both `def ... : Prop := True` at
PF/YM_Wave56ContinuumLiftAttempt.lean:322 and :335. appJ cites them inside a
`\paragraph{Scope.}` that calls them "Wave 56 typed-open tier" anchors -- open,
not results -- and the Lean file calls them "`True`-shaped" in its own
comments. No overclaim; no repair needed.

## Book gate

Built on Windows TeX Live 2025, in place, pdflatex -> bibtex -> pdflatex x3,
**both the repaired tree and the pristine tree from `git archive HEAD`**, in
the same copy, so the comparison is measured rather than remembered.

| | before | after |
|---|---|---|
| pages | 1,167 | 1,167 |
| undefined refs | 0 | 0 |
| undefined cites | 0 | 0 |
| multiply-defined | 0 | 0 |
| missing files | 0 | 0 |
| overfull vbox | 3 | 3 |
| hard errors | **1** | **1** |

The logs differ (310,240 vs 309,204 bytes), so the gate saw different input.
Overfull hboxes went 498 -> 500 on the first pass; the four widest new boxes
were all unbreakable `\texttt` runs in text added today, so `\allowbreak`
points were added and the book rebuilt.

## ONE DECISION FOR PABLO, and it is not a citation

**The build's single hard error is pre-existing, and it means a typesetting
instruction has been silently dead.** `preamble.tex:31` calls
`\allowdisplaybreaks`, but `amsmath` is not loaded until `preamble.tex:36` --
five lines later. The command is therefore undefined when it runs, errors, and
is ignored, so **display math cannot break across pages anywhere in the
1,167-page book**, which is the exact opposite of what the comment at
`preamble.tex:29` says the line is for.

The fix is to move one line below :36. It is left unapplied because enabling
it changes page breaking across the whole submission artifact, and pagination
of the publication candidate is Pablo's call, not mine.

It also means the committed gate line "0 LaTeX errors" does not reproduce: a
pristine build of the committed source has exactly one.
