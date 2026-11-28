# O-CIRC MADE MECHANICAL — 2026-11-28

Discharges the next decisive step of `codex/UNIFIED_THEORY_PROOF_PROGRAM.md` §5b.

That section states the obligation and names the defect in how it was being met:

> "every premise of any candidate central theorem must be checked against every
> conjunct of its conclusion for definitional containment, and the check must be
> **mechanical, not editorial**. It is currently editorial. r337 is the proof
> that this matters: a dead hypothesis sat in the project's central theorem, and
> it was found by one person reading 2467 lines, not by a tool. **There is no
> reason to believe it is the only one.**"

It was not the only one. Measured below: **26**.

---

## 1. What the tool checks

`codex/ocirc/OCircAuditor.lean` — standalone, self-testing.
`codex/ocirc/OCircFamily.lean` — the corpus sweep.
`codex/ocirc/run_ocirc.sh` — out-of-tree runner.

Of the three checks §5b asks for, two need no rebuild and are implemented:

| # | check | implemented |
|---|---|---|
| 2 | **CONTAINED premise** — a hypothesis, or a `Prop` field reachable by projection through nested structures, that is `isDefEq` to a conclusion conjunct | **yes** |
| 3 | **VACUOUS premise / conjunct** — unfolds to `True` | **yes** |
| 1 | **DEAD premise** — drop the field, rebuild; if it compiles it was dead | **not yet** — needs a build-driver, one build per field |

Two deliberate design choices, both load-bearing:

* **Default transparency, not `reducible`.** The defects hide behind plain
  `def`s — `Clay_RiemannHypothesis_Standard := RiemannHypothesis`,
  `Riemann1859_CriticalLineHypothesis := RiemannHypothesis`. A `withReducible`
  check does not unfold those and reports clean. Using default transparency *is*
  the instrument.
* **Structure fields, recursively.** r337's dead hypothesis was a *field* of
  `Substrate3Inf`; the r301 circularity lives in fields of
  `ClayClosureBundleBulletproof`, itself a *field* of `ClayClosureBundleUniversal`.
  An auditor reading only binder types sees neither. Expansion is recursive to
  depth 4.

## 2. How to run it — no project build is touched

Legion WSL. Reads oleans; writes nothing into the tree; no `-o`.

```sh
cd PF_Lean4_Code
LP=$(lake env printenv LEAN_PATH)
cd /some/workdir
LEAN_PATH="$LP" elan run "$(cat .../lean-toolchain)" lean --root=. OCircFamily.lean
```

Pin `v4.24.0-rc1`. Do **not** run it on Acer while `acer_grind.sh` holds the box.

## 3. Validation — it reproduces a known answer, and it caught itself failing

`PF/UnifiedTheoryPremiseAudit_r333.lean` hand-proves that r301's capstone returns
its own input `hardy1914`. The auditor finds that **independently**: 26 flattened
premises, 23 conclusion conjuncts, and it names
`Hardy1914_published_theorem_substrate_citation`.

**Draft 2 of the auditor reported 0/0/0 on that same theorem — a silent blind
pass.** Three defects in the auditor, each found by validating against the known
answer rather than trusting a clean verdict:

1. conjunct-split depth 6 could not split a 23-conjunct conclusion — the
   contained conjunct was never compared. Now 128.
2. field expansion was one level, so the nested `bulletproof` field was invisible.
   Now recursive.
3. structure **field accessors** were counted as findings. A projection
   `(h : S) → S.field h` trivially contains its conclusion — that is what a
   projection *is*. Now excluded via `getProjectionFnInfo?` plus a
   structure-field-name test; **90 accessors skipped** in the sweep below.

**Rule for anyone quoting this tool: never report a clean O-CIRC verdict without
showing the instrument firing on a positive control in the same run.**

## 4. What it found

| sweep | examined | FIRED | accessors skipped |
|---|---|---|---|
| `UnifiedClayClosure` | 76 | **25** | 90 |
| `MillenniumSupremeCapstone` | 4 | **1** | 4 |
| `MillenniumPosition` (r302/r303) | 4 | **0 — CLEAN** | 11 |
| `T_infinity_rigidity` (the central theorem) | 1 | **0 — CLEAN** (39 premises, 1 conjunct) | — |

The central theorem is clean, post-r337. The Position theorems are clean. The
closure family is not.

### Three independent RH-containment routes, where r333 documents one

`r333` names the Hilbert–Pólya pair (§1) and `hardy1914` (§2). Two more Props,
each **literally defined as RH**, are carried as hypothesis fields:

| Prop | defined at | carried as field in |
|---|---|---|
| `Riemann1859_CriticalLineHypothesis` | `...ViaRouteBSpecificXiAndRiemann1859AndFullPinning_r289.lean:144` | `riemann1859_hypothesis` — r289, r290, r291, r292, r293 |
| `Bombieri2000_ClayOfficialRH_Hypothesis` | `...ViaBombieri2000ClayOfficialRH_r294.lean:136` | `bombieri2000_clay_official_rh` — r294, r295, r296, r297, r298 |

Both are `: Prop := PrincipiaTractalis.RiemannHypothesis`.

**`r285` is the barest form:** its bundle field is
`rh : PrincipiaTractalis.RiemannHypothesis` (`..._r285.lean:121`), unwrapped,
while conclusion conjunct 1 is `Clay_RiemannHypothesis_Standard`.

**`B-N51` is now audited.** The dependency ledger's last unaudited premise
bundle, `ClayClosureBundleDualCitationAggregate` (r299), **fires**, and carries
*both* new Props. All five r299 theorems fire.

## 5. What this does and does not say

**Does not:** say any of the 26 is false. Every one is **valid**. Nor that
anything is concealed — the in-file docstrings are candid, and
`COMPLETION_THEOREM_DRAFT.md` §6.4 records that carrying a named citation or open
conjecture as an explicit hypothesis is **correct practice**.

**Does:** each is shaped `RH → (… ∧ RH ∧ …)`, so it carries **no information on
that conjunct**. §6.4's condition is that such a hypothesis must *travel with*
the result. These are named `UnifiedClayClosure…` and `…_consequences_capstone`,
so the headline says closure while a premise supplies the conclusion. That is
the r216 / r333 headline defect — now measured at 26 instances rather than the 3
that were known.

`r333` disclosed the class; its own words: *"Nothing here is deleted, weakened,
renamed or edited. Every declaration cited is imported by exact name and left
exactly as it stands."* Disclosure was the decision taken. It is scaffolding with
a removal condition, not a finished state.

## 6. THE REPAIR — work order, with blast radius measured

**Shape, and it is not deletion:** for each firing theorem, drop the contained
conjunct from the **conclusion** — it is returned, not derived — keeping every
other conjunct and the premise intact. For r285 that is: conclusion loses
`Clay_RiemannHypothesis_Standard ∧`, proof becomes `(… ).2`. Nothing is renamed,
nothing weakened, no content lost; what is removed is a false impression.

**Why this was not executed in one pass on 2026-11-28 — measured, not assumed:**

* **The family is a composition chain.** r285 is consumed by r286 at
  `...ViaRouteBAndPPinning_r286.lean:223`; r286 feeds r287 → … → r301. A
  conclusion edit propagates to all 26, so they must land in one commit.
* **The book cites it in five places.** `appJ_refinement_pass_2026-06-07.tex:195`
  ("discharges all six Clay-Standard"), `frontmatter/version_history.tex:668`,
  and per `PF.lean:1119`'s own record: **Ch 20 §20.4, Ch 21 §4.1–4.2,
  Ch 34A §34A.5, Paper §6 Corollary 6.3.** Each claims six; each would claim
  five-under-RH.
* **It needs a verifying full build**, and on 2026-11-28 Acer was 3.5 days into
  `acer_grind.sh` and Legion can only run attended windows. Landing an
  unverified 26-theorem cascade would not meet the certainty bar.

**So the regression gate lands first.** `codex/ocirc/BASELINE_2026-11-28.txt`
lists the 26 known instances. Re-running the sweep and diffing against the
baseline makes any **new** containment a visible failure, which stops the class
growing while the backlog is cleared. Wiring it into `verify.sh` narrows the
published gate's scope and is therefore Pablo's call, not the tool's.

## 7. Next, in order

1. Build-driver for check (1), dead premises — the drop-and-rebuild test. r337
   would have been found automatically by it.
2. The 26-theorem conclusion repair plus the five book locations, in one commit,
   against a full build.
3. Widen the sweep past the `UnifiedClayClosure` family to the whole closure.
