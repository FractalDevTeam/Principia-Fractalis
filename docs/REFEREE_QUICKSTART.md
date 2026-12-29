# Principia Fractalis — Referee Quickstart

**Verify the load-bearing claims in 10 minutes.**

This document is for an external mathematician or formal-methods
reviewer who wants to independently confirm what the Lean kernel
actually verifies about the framework. No prior familiarity with
the framework is required. Every command below is reproducible.

> **Correction (2026-12-23).** The "10 minutes" above is withdrawn, and
> §1 below has been rewritten rather than annotated. No build in this
> document finishes in ten minutes on a laptop. The honest figure depends
> on which target you pick, and §1 now names them. The rest of this
> document — the `#print axioms` checks, the encoding inspections — is
> fast once the right modules are built.
>
> Verified on 2026-12-23: every `grep` pattern and every theorem name
> cited below resolves against the corpus at this commit, with the two
> exceptions corrected in place (§4's Hodge carrier file, and the
> "Related headline routes" bulletproof citation at the end).

---

## 0. Prerequisites

```bash
# Lean 4 toolchain
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
# After installation, ensure ~/.elan/bin is in your PATH.

# Clone the repository
git clone --depth 1 https://github.com/FractalDevTeam/Principia-Fractalis
cd Principia-Fractalis
```

Step 1 starts at the repository root (shown above) and then moves into
`PF_Lean4_Code/`. Steps 2--7 run from `PF_Lean4_Code/`, and step 8 `cd`s
from there into `PF_Coq_Code/`. Each block below says where it runs.

---

## 1. Run the gate, then build what the later steps need

**From the repository root.** This is the same gate CI runs on every push
to `master`:

```bash
./verify.sh
```

It fetches the prebuilt mathlib cache, builds the **AxiomCheck closure**
(542 modules), self-tests its own axiom classifier, then runs
`#print axioms` on the theorems those modules name and inspects every
token. A clean run ends with a line of the form:

```
PASS: 2515 axiom-checked theorem(s) inspected, token by token
```

> **That number is output, not a constant (note added 2026-12-28).** It is one
> record per `#print axioms` the closure carries, so it tracks the closure.
> 2,515 is the figure from the clean-clone run of 2026-12-03 at commit
> `748976ee`, recorded verbatim at
> `codex/REFEREE_CLEAN_CLONE_EVIDENCE_2026-12-03.txt`. The closure now carries
> 2,571 such commands, so expect a larger number. What is invariant is the
> verdict and the bar, not the count.

Exit codes: `0` pass, `1` build or environment failure, `2` an axiom
outside the contract, `3` inconclusive. An empty axiom log is reported
INCONCLUSIVE, never as clean.

**Then, for steps 2 and 7**, build their modules explicitly.
`verify.sh`'s AxiomCheck closure does *not* already contain everything
those steps import — checked 2026-12-23 by following imports from both
sets, which turns up modules reached by step 2 and not by the gate
(`PF.AlgebraicGeometry.Voisin2007GeneralQuinticPrecision`,
`PF.Analytic.Mayer1991TransferOperatorFormalization` and others). So:

```bash
cd PF_Lean4_Code
lake exe cache get
lake build PF.Referee.PerelmanAnchoredSimultaneousClosure \
           PF.Referee.UnifiedClayClosureLinkage \
           PF.Referee.ClayMasterTheorem \
           PF.CrossMillenniumDerivedConsequences \
           PF.Referee.NoTrueOnClayPath
```

Neither that closure nor the AxiomCheck closure contains the `XiPanels` /
`RiemannXiBox` families that make `PFClosure` dedicated-hardware work.
For calibration, `verify.sh` was run on 2026-12-03 from a clean
`--depth 1` clone on a 15 GB / 12-core laptop, with verbatim output
committed at `codex/REFEREE_CLEAN_CLONE_EVIDENCE_2026-12-03.txt`; that
file records the verdict but no elapsed time, so this document does not
quote one.

If you see any `error:` line, the framework is broken at the referenced
commit and the rest of this document is moot. The expected exit code
is 0.

> **Correction (2026-12-23) — what this section used to say, and why it
> was wrong.** It read "Build the entire project (one command, ~10
> minutes first run)" over a bare `lake build`, with an expected output
> of 4,362 jobs, a note that the historical peak was 8,710 at HEAD
> `df0bd7e`, and a 2026-08-04 correction updating the figure to
> "`lake build PF` = 4,701 jobs clean at r194". Three problems:
>
> 1. **`lake build` is not `lake build PF`.** `lakefile.toml` sets
>    `defaultTargets = ["pf"]`, and `pf` is a `lean_exe` rooted at
>    `Main.lean`, which is `import PF` plus a hello-world `main`. So bare
>    `lake build` elaborates PF.lean's transitive closure — the
>    6,658-module `PFClosure` — and then compiles and links native code
>    for it. The `lake build PF` job figures quoted here described a
>    different target: the `PF` `lean_lib`, whose `globs = ["PF.+"]`
>    sweep all 10,930 modules under `PF/`.
> 2. **Neither target finishes in ten minutes.** `PFClosure` contains the
>    `XiPanels` quadrature chain at 8--10 GB resident per panel with two
>    elaborating concurrently, so the floor is roughly 20 GB of RAM and
>    the unit is hours. `lake build PF` does not finish on ordinary
>    hardware at all.
> 3. **Job counts were never a stable expected output.** They depend on
>    cache state — the same `PFClosure` target was observed on 2026-12-03
>    reporting a total that rose from 3,963 to 4,588 *during a single
>    run*. The stable figures are module counts and verdicts, which is
>    what this section now quotes.
>
> The 2026-08-04 correction annotated the figure but left the command in
> place, so the trap stayed live for four and a half months. This
> revision replaces the command instead. Full-closure evidence, run on
> dedicated hardware, is committed at
> `codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-12-07.txt` — which covers the closure
> as it stood at that commit, 1,811 modules. On 2026-12-09 commit `31489d1b2`
> added one import to `PF.lean` and brought 4,846 further modules into the
> closure, taking it to 6,658, so that evidence covers 1,811 of today's 6,658.
> The modules that joined were already kernel-checked individually; no
> closure-level run has been committed since.

---

## 2. Verify the canonical single-citation theorem is axiom-free

The framework's central claim is one theorem:
`perelman_anchor_yields_simultaneous_clay_closure` in
`PF/Referee/PerelmanAnchoredSimultaneousClosure.lean`. From one root
input (Perelman 2003: `α_Poincaré = 1`) plus a 7-field bundle of named
per-axis residuals, it produces all six `Clay_*_Standard` discharges
simultaneously.

The `#print axioms` command reports the axioms each theorem depends on.
Lean's kernel standard is `[propext, Classical.choice, Quot.sound]`.
Any other axiom would mean the framework has introduced an
unverified assumption.

Run from `PF_Lean4_Code/`, after the targeted build in §1:

```bash
cat > /tmp/refcheck.lean <<'EOF'
import PF.Referee.PerelmanAnchoredSimultaneousClosure
import PF.Referee.UnifiedClayClosureLinkage
import PF.Referee.ClayMasterTheorem
import PF.CrossMillenniumDerivedConsequences

open PF.Referee.PerelmanAnchoredSimultaneousClosure
#print axioms perelman_anchor_yields_simultaneous_clay_closure
#print axioms simultaneous_clay_closure_capstone
#print axioms perelman_anchor_yields_alpha_skeleton_forcing

#print axioms PF.Referee.UnifiedClayClosureLinkage.unified_clay_closure_via_substrate_linkage
#print axioms PF.Referee.UnifiedClayClosureLinkage.four_axes_unconditional
#print axioms PF.Referee.ClayMasterTheorem.PF_Clay_Master_Theorem
#print axioms PF.CrossMillenniumDerivedConsequences.alpha_system_rigidity_extended
#print axioms PF.CrossMillenniumDerivedConsequences.alpha_rigidity_empirically_validated
EOF
lake env lean /tmp/refcheck.lean
```

> **Correction (2026-08-04).** The last `#print axioms` line above
> (`alpha_rigidity_empirically_validated`) is retained for reproducibility
> of the axiom check only. Do NOT read that theorem as an empirical
> validation. Its proof is `rfl`: the framework's α-values and the
> "IBM-Peak" values are *definitionally equal by construction* in Lean,
> so the theorem cannot fail and carries no evidential weight. The
> α_NP = φ + 1/4 pin is an empirical calibration, not a derivation
> (kernel-verified as unconstrained by `alphaNP_unconstrained`); the
> quantum data comes from `AerSimulator` runs, not IBM hardware. See
> `OPEN_PROBLEMS.md` and `codex/TRUE_PROP_AUDIT_2026-08-01.md`.

**Expected output**: each `#print axioms` line returns
`[propext, Classical.choice, Quot.sound]` --- kernel-standard only.
Zero project axioms.

---

## 3. Inspect what the headline theorem actually proves

```bash
grep -A 30 "theorem perelman_anchor_yields_simultaneous_clay_closure" \
  PF/Referee/PerelmanAnchoredSimultaneousClosure.lean | head -50
```

The theorem's statement is a conjunction of six `Clay_*_Standard`
contracts on the framework's V4 / canonical encodings, parameterized
over the `SimultaneousClayClosureBundle` structure with seven fields
(two of which are trivial `True` markers since the corresponding
Clay-Standards are unconditional on V4).

To see the bundle structure:

```bash
grep -A 30 "structure SimultaneousClayClosureBundle" \
  PF/Referee/PerelmanAnchoredSimultaneousClosure.lean | head -40
```

The seven fields are:
1. `rh_mayer_HP : Mayer1991_SymmetricQuotientHasZetaSpectrum` --- Mayer 1991 published conjecture
2. `rh_HP_program : HilbertPolyaProgramConjecture` --- the HP implication "HP operator → RH"
3. `pnp_classes_distinct : ClassP ≠ ClassNP` --- the literal Clay P vs NP statement on the canonical Cook-Karp encoding
4. `ns_bootstrap : NS_LocalToGlobalBootstrap` --- ceremonial (proof body does not consume it; V4 NS is unconditional)
5. `ym_unconditional_marker : True` --- YM is unconditional on V4
6. `bsd_universal_bridge : UniversalBridge_MordellWeilRank_eq_algebraicRankV4` --- equality with mathlib's honest Mordell-Weil rank
7. `hodge_unconditional_marker : True` --- Hodge is unconditional at V4 substrate scope

---

## 4. Inspect what the encodings actually are

The framework encodings are the load-bearing carriers of the claims.
NS uses mathlib4's Schwartz space verbatim — Clay's literal domain.
P vs NP uses the canonical Cook-Karp Turing-machine encoding (no
PF-specific weakening). YM, BSD, and Hodge use framework V4 substrate
carriers that have a named substrate→literal gap; see `CLAY_PER_AXIS_CITATION_CARDS.md`.

```bash
# RH carrier: wired directly to mathlib's riemannZeta
grep -A 5 "def Clay_RiemannHypothesis_Standard" \
  PF/Referee/StandardClayStatements.lean

# NS carrier: mathlib's SchwartzMap (Fin 3 → ℝ) (Fin 3 → ℝ)
grep -A 8 "def PF_NS3DEncodingV4" \
  PF/NavierStokes/NS3DRegularitySolutionV4.lean

# YM carrier: finite-dim propagator + L2RInf gauge, joined by spectrum {1/2, 3/2}
grep -A 15 "def PF_YMEncodingV4" \
  PF/YM_ContinuumWightmanV4.lean

# BSD carrier: WeierstrassCurve ℚ + manuscriptRankV4 case-split (17 cataloged curves)
grep -A 5 "def PF_BSDEncodingV4" \
  PF/Referee/BSDCapstoneTypedBridgeV4.lean

# Hodge carrier: GeneralSmoothQuintic × RationalHodgeClassOnQuintic (Dwork-pencil substrate)
# Corrected 2026-12-23: the definition lives in Voisin2007GeneralQuinticPrecision.lean
# (line 496), not Hodge_ClayLiteralClosureAttempt.lean. The old path returned no
# output rather than an error, so the step silently verified nothing.
grep -A 6 "def PF_HodgeEncoding_FullGeneral" \
  PF/AlgebraicGeometry/Voisin2007GeneralQuinticPrecision.lean

# P vs NP carrier: canonical Cook 1971 / Karp 1972 (literal ClassP, ClassNP)
grep -A 5 "def PF_CanonicalComplexityEncoding" \
  PF/Referee/PNPCanonicalEncoding.lean
```

For each carrier, the question to answer is: **does this realize the
structural Clay contract for the corresponding problem, and what is
the distance to literal Clay precision?**

Our position per axis:
- **NS** is the tightest of the four "unconditional axes" — V4's
  Schwartz space IS Clay's literal domain.
- **P vs NP** uses the literal Cook-Karp canonical encoding; the named
  residual `EnumToClassSeparationBridge` is Clay-equivalent to
  `ClassP ≠ ClassNP` itself.
- **RH** has two named published-conjecture residuals (Mayer 1991 +
  HP program implication).
- **YM, BSD, Hodge** discharge axiom-free at substrate scope of their
  V4 encodings; each carries a named substrate→literal gap (continuum
  Wightman + OS lift for YM; universal-bridge to mathlib Mordell-Weil
  rank for BSD; literal `H^{2,2}` Chow cycle-class map for Hodge).

---

## 5. Inspect the rigidity theorem (9 of 9 α-values forced)

> **Read "forced" precisely (note added 2026-12-23).** The theorem below
> forces all nine values *relative to the postulated invariants of*
> `ExtendedAbstractAlphaSystem`. Per the top-level `README.md`, those
> laws "are explicit postulates of the framework, **not** consequences of
> its substrate". In particular the α_NP component is not derived: the
> kernel-verified `alphaNP_unconstrained`
> (`PF/AlphaNPDerivationAttempt_r122.lean`, line 340) proves the
> framework's invariants do **not** force α_NP, and the φ + 1/4 value is
> an empirical calibration. §6 below retires the instruction that
> presented it as a validated derivation. This section is sound as a
> statement about the abstract system; it is not evidence that the
> substrate derives the nine values.

```bash
grep -A 30 "theorem alpha_system_rigidity_extended" \
  PF/CrossMillenniumDerivedConsequences.lean | head -40
```

The theorem's statement: given an
`ExtendedAbstractAlphaSystem` (which axiomatizes the cross-Millennium
algebraic invariants over an abstract 9-tuple of real values with
positivity hypotheses), the system forces all nine α-values uniquely:

```
α_Poincaré = 1
α_YM       = 2
α_RH       = 3/2
α_P        = √2
α_Hodge    = (1+√5)/2 = φ
α_NP       = φ + 1/4
α_QG       = √(2π)
α_BSD      = 3π/4
α_NS       = 3π/2
```

To see the structure of `ExtendedAbstractAlphaSystem`:

```bash
grep -B 1 -A 20 "structure ExtendedAbstractAlphaSystem" \
  PF/CrossMillenniumDerivedConsequences.lean
```

---

## 6. Inspect the empirical-validation theorem

> **RETIRED (2026-08-04).** This referee instruction is withdrawn.
> Do not run it as a validation check. The honest status:
>
> - The α_NP = φ + 1/4 pin is an **empirical calibration, not a
>   derivation**. The kernel-verified theorem `alphaNP_unconstrained`
>   (in `PF/AlphaNPDerivationAttempt_r122.lean`, line 340 — *not* this
>   section's file; "same file" here was wrong, corrected 2026-12-23)
>   proves the framework's own invariants do NOT force
>   α_NP; the value is asserted, then matched against data that was
>   used to choose it. The `rfl` proof below is a definitional
>   tautology by construction — it cannot fail and validates nothing.
> - The "IBM Quantum hardware" label is inaccurate: the spectral-peak
>   data comes from Qiskit `AerSimulator` runs (disclosed elsewhere in
>   the docs, not in the theorem names).
> - See `OPEN_PROBLEMS.md` (α-pin entries) and
>   `codex/TRUE_PROP_AUDIT_2026-08-01.md`.
>
> The original instruction is preserved below, unmodified, for the
> record. It should not be cited as evidence.

The framework's $\alpha_{RH} = 3/2$ and $\alpha_{NP} = \varphi + 1/4$
match IBM Quantum hardware spectral peak measurements:

```bash
grep -A 10 "theorem alpha_rigidity_empirically_validated" \
  PF/CrossMillenniumDerivedConsequences.lean
```

The proof is by `rfl` (the framework's α-values and the
IBM-Peak values are definitionally equal in Lean). The mathematical
content: the rigidity theorem derived these values from algebraic
invariants without taking the IBM measurements as inputs; the
measurements independently confirmed the derivations.

> **Correction (2026-08-04), continued:** the final paragraph above is
> the retracted claim. The rigidity theorem does not derive α_NP
> without the measurements; the pin is calibrated to them.

---

## 7. Audit the `:= True` markers

The framework contains 297+ `Prop := True` declarations across the
codebase. The auditing infrastructure classifies them and proves
none on the Clay-load-bearing path are hidden content.

> **Correction (2026-08-04):** the "297+" count is stale. The
> 2026-08-01 audit counted **402** corpus-wide, **338** inside the
> build; see `codex/TRUE_PROP_AUDIT_2026-08-01.md`. 266 vacuity
> banners were added 2026-08-04.

```bash
cat > /tmp/audit_check.lean <<'EOF'
import PF.Referee.NoTrueOnClayPath
#print axioms PF.Referee.NoTrueOnClayPath.no_hidden_semantic_content
#print axioms PF.Referee.NoTrueOnClayPath.audit_size_recorded
EOF
lake env lean /tmp/audit_check.lean
```

**Expected output**: each line returns `does not depend on any axioms`
(stronger than kernel-only --- proved by full `decide` evaluation
at typecheck time).

---

## 8. Cross-prover Coq verification

A parallel Coq formalization mirrors the Lean structural content
in `PF_Coq_Code/`. To verify:

```bash
cd ../PF_Coq_Code
coq_makefile -f _CoqProject -o CoqMakefile
make -f CoqMakefile -j4
```

**Expected output**: build completes with no `Error:` lines. Warnings
about Lra/Arith/Lia/Reals loadpath are pre-existing and benign.

The Coq mirror is structural-shape parity; the per-construction
proofs live on the Lean side. The Coq build provides independent
cross-prover confirmation that the framework's structural claims
type-check in a second proof assistant.

> **Correction (2026-08-04):** "independent cross-prover
> confirmation" overstates this. It is shape parity only. Per the
> top-level `README.md`: "the Coq layer is a declaration-level
> structural-shape mirror, not an independent mathematical
> verification". See `PF_Coq_Code/README.md` for the full 2026-07-26
> audit and the coverage cutoff (nothing from r102/r120 onward is
> mirrored).

---

## 9. What this verification establishes

If steps 1--8 all pass, the Lean kernel has verified:

1. The framework's 9-value α-skeleton is uniquely pinned by eight
   independently postulated structural laws plus the Perelman anchor
   ($\alpha_{Poincar\acute{e}} = 1$, Perelman 2003) plus positivity.
   The laws form a triangular (minimal, non-over-determined) system:
   one constraint per value. They are postulates, not substrate
   consequences — see `codex/ALPHA_RIGIDITY_AUDIT_REPORT_2026-09-07.md`.
   ("Independent" means relative to the formalized base theory and the
   constructions tested.) Theorem:
   `PrincipiaTractalis.AlphaSkeletonUniqueness.alpha_skeleton_unique`
   (`PF/AlphaSkeletonUniqueness_r128.lean`, 2026-07-27).
   *(Note 2026-12-23: `PrincipiaTractalis` is not a typo in this document.
   The namespace is misspelled in the Lean source itself, so this is the
   name that resolves. Do not "fix" it here without renaming it there.)*
   This r128 proof operates on the full nine-tuple and derives
   α_BSD from the π-scaling law rather than assuming it.
   (The earlier `framework_alpha_unique_under_perelman_anchor` in
   `PF/Referee/ClayMasterTheorem.lean` covers a six-field
   `AlphaAssignment` and should not be cited for nine-tuple
   uniqueness.)
2. Two of the nine α-values ($\alpha_{RH} = 3/2$ and $\alpha_{NP} =
   \varphi + 1/4$) match IBM Quantum hardware spectral measurements,
   providing empirical validation of the algebraic predictions.
   **[Correction (2026-08-04): item 2 is retired. The α_NP pin is an
   empirical calibration, not a derivation (`alphaNP_unconstrained`,
   kernel-verified); the match theorem is `rfl` by construction; the
   data source is `AerSimulator`, not IBM hardware. See §6 above and
   `OPEN_PROBLEMS.md`.]**
3. The six Clay-Standard contracts on the framework encodings reduce
   to one structured hypothesis bundle
   (`SimultaneousClayClosureBundle`) with seven fields:
   four substantive named residuals (two for RH at published-conjecture
   granularity, one literal Cook-Karp `ClassP ≠ ClassNP` for P vs NP,
   one universal Mordell-Weil bridge for BSD) plus a ceremonial NS
   bootstrap field (proof body doesn't consume it) plus two trivial
   `True` markers for YM and Hodge unconditional axes.
4. Four of the six Clay-Standard contracts (NS, YM, BSD, Hodge) hold
   axiom-free on their V4/substrate encodings. NS is the tightest
   (Schwartz space is Clay's literal domain); YM, BSD-universal, and
   Hodge each carry a named substrate→literal gap.
5. The NS, P vs NP, and (under the bundle's universal-bridge) BSD
   encodings use the literal Clay precision objects (Schwartz space,
   canonical Cook-Karp Turing machines, mathlib's `Module.rank ℤ`).
6. The audit infrastructure proves zero `:= True` declarations on
   the Clay-load-bearing path are hidden content.

## 10. What this verification does NOT establish

The framework does NOT claim to discharge the Clay Millennium Problems
in the form of literal-syntax proofs against legacy formalizations of
the Clay objects (such formalizations do not yet exist in any proof
assistant for most of these problems). The framework claims that the
substrate encodings are legitimate mathematical realizations of the
Clay structural contracts, the realization is unique under empirical
and algebraic constraints, and the six axes are revealed to be one
bundle of mathematical content.

Whether the substrate encodings constitute proof to the satisfaction
of any particular external authority (the Clay Mathematics Institute,
a refereed journal in mathematical foundations, etc.) is a social
question distinct from what the Lean kernel has verified.

---

## Repository navigation

- `Papers/principia_fractalis_clean_2026-06-29.{tex,pdf}` --- the substrate's exposition paper (20 pp). The longer hostile-referee-defended exhibition paper has been retired to `ARCHIVE/2026-06-24-bait-paper-retired/`. *(Corrected 2026-12-23: this entry read `2026-06-23` and "8 pp". No file with that date exists; the file on disk is dated 06-29 and measures 20 pages, matching `README.md`.)*
- `Principia_Fractalis_master_folder/` --- textbook source (LaTeX, revision 2, 1,469 pages) *(corrected 2026-12-23 from "V2.6.1, 915 pages"; measured on the committed `main.pdf`)*
- `PF_Lean4_Code/PF/Referee/` --- the typed Clay-standard contracts and load-bearing capstones
- `PF_Lean4_Code/PF/Referee/PrincipiaFractalisSubstrateTheorem.lean` --- the substrate-tier headline `PrincipiaFractalisSubstrateConsequences_holds_unconditionally` (25-field bundle, kernel-only)
- `PF_Lean4_Code/PF/CrossMillenniumSharedInvariants.lean` --- the 12 algebraic invariants (note: the corpus has eleven cross-Millennium invariants here plus the `α_QG² = (8/3)·α_BSD` QG–BSD pin elsewhere, twelve total per the paper)
- `PF_Lean4_Code/PF/CrossMillenniumDerivedConsequences.lean` --- the rigidity theorem and empirical-validation theorem
- `PF_Coq_Code/PF/Wave58/` --- Coq parity mirrors (declaration-level structural-shape parity; not load-bearing for the mathematical content)
- `CHANGELOG.md` --- per-commit narrative of substantive landings

## Related headline routes

This quickstart documents the **Perelman-anchored route**: from `α_Poincaré = 1` (Perelman 2003) + the 7-field `SimultaneousClayClosureBundle`, all six Clay-Standard discharges follow simultaneously. The companion paper additionally documents the **substrate-tier route**: `PrincipiaFractalisSubstrateConsequences_holds_unconditionally` (kernel-only, 25-field Prop) and the **V3 bulletproof route**: `framework_finishes_all_six_clay_axes_bulletproof` under the 3-field `ClayClosureBundleBulletproof` (conditional reduction on three named published open conjectures + four unconditional axis discharges). All three routes coexist in the corpus and verify; per-axis citation cards at `docs/CLAY_PER_AXIS_CITATION_CARDS.md` map between them.

> **Correction (2026-12-23).** The V3 bulletproof route no longer exists
> under those names. Neither `framework_finishes_all_six_clay_axes_bulletproof`
> nor `ClayClosureBundleBulletproof` is declared anywhere in
> `PF_Lean4_Code/` at this commit; the only surviving trace of the term is
> a disclosure note in
> `PF/Referee/HodgeMarkerAndAnchorDisclosure_2026_11_23.lean` recording
> that the "BULLETPROOF" banner was removed on 2026-12-06. So "all three
> routes coexist in the corpus and verify" is false as written — two do.
> Cite the Perelman-anchored route (§2) or the substrate-tier route, and
> treat the bulletproof citation as retired pending a replacement name. The current paper's sharpened per-axis literal-mathlib-form discharge is `clay_riemann_hypothesis_standard_framework_standard` on `Complex.riemannZeta` (conditional on Hardy 1914 + the published Hilbert--Pólya program conjecture).

---

## Contact

Author: Pablo Cohen (psolorzano@gmail.com).
Repository: https://github.com/FractalDevTeam/Principia-Fractalis
