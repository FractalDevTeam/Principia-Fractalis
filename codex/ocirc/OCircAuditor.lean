/-
  O-CIRC MECHANICAL AUDITOR  —  draft 2, 2026-11-28

  Discharges the obligation `codex/UNIFIED_THEORY_PROOF_PROGRAM.md` §5b names
  as the next decisive step:

    "every premise of any candidate central theorem must be checked against
     every conjunct of its conclusion for definitional containment, and the
     check must be MECHANICAL, not editorial."

  r337 is the argument for it: a dead `trace_unique` field sat inside the
  project's central theorem and was found by one person reading 2,467 lines.

  Implements the two checks that need NO rebuild:

    (2) CONTAINED premises — a hypothesis that definitionally unfolds to a
        conjunct of the conclusion. The X1/X2/X3 family of
        COMPLETION_THEOREM_DRAFT §6.1; X3 is an outright identity (r301
        returns `PositiveOnLineZetaZeroOrdinatesNonempty` as conclusion (E2)
        while requiring it as hypothesis field `hardy1914`).

    (3) VACUOUS premises and conjuncts — type `True`, or a `def _ : Prop :=
        True`. X5 is live: three of YM `satisfiesClayAxioms`' fifteen
        conjuncts are literally `Prop := True`.

  Check (1) DEAD premises is the drop-the-field-and-rebuild test: mechanical
  but one build per field, so it is driven by a separate script.

  DESIGN POINT — structure FIELDS, not just binders. r337's dead hypothesis
  was a field of `Substrate3Inf`; X1's circularity lives in fields of
  `ClayClosureBundleBulletproof`. An auditor reading only binder types sees
  neither. So structure-valued hypotheses are expanded via real projections.

  TRANSPARENCY — deliberately DEFAULT, not `reducible`. The defects we are
  hunting hide behind plain `def`s (`Clay_RiemannHypothesis_Standard :=
  RiemannHypothesis`). A `withReducible` check would not unfold those and
  would report clean. That choice is the whole point of the instrument.
-/

import Lean

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

namespace OCirc

/-- Split a `Prop` into top-level conjuncts, unfolding on the way in so a
    conjunction hidden behind a `def` is still split — which is how
    `satisfiesClayAxioms`' fifteen conjuncts become visible. An `Iff` is kept
    alongside both of its directions, since a premise often contains one half
    of an advertised equivalence. -/
partial def conjunctsOf (e : Expr) (depth : Nat := 6) : MetaM (Array Expr) := do
  if depth == 0 then return #[e]
  let e' ← whnf e
  match e'.app2? ``And with
  | some (a, b) =>
      return (← conjunctsOf a (depth - 1)) ++ (← conjunctsOf b (depth - 1))
  | none =>
      match e'.app2? ``Iff with
      | some (a, b) => return #[e', a, b]
      | none => return #[e']

/-- `Prop`-valued field types of a structure-valued term, obtained by real
    projections so that parameters are already instantiated. `#[]` when the
    term's type is not a structure. -/
def structureFieldTypes (x : Expr) : MetaM (Array Expr) := do
  let t ← whnf (← inferType x)
  let .const nm _ := t.getAppFn | return #[]
  let env ← getEnv
  unless isStructure env nm do return #[]
  let mut out : Array Expr := #[]
  for f in getStructureFields env nm do
    try
      let ft ← inferType (← mkProjection x f)
      if (← isProp ft) then out := out.push ft
    catch _ => pure ()
  return out

/-- Every premise, flattened: `Prop` binders plus the `Prop` fields of any
    structure-valued binder (whether or not that binder is itself a `Prop`). -/
def flattenPremises (xs : Array Expr) : MetaM (Array (Expr × String)) := do
  let mut out : Array (Expr × String) := #[]
  for x in xs do
    let t ← inferType x
    if (← isProp t) then
      out := out.push (t, "binder")
    for ft in (← structureFieldTypes x) do
      out := out.push (ft, "field")
  return out

/-- Vacuous: unfolds to `True`. -/
def isVacuous (e : Expr) : MetaM Bool := do
  return (← whnfD e).isConstOf ``True

/-- Audit one named declaration. Returns the three counts so a driver can
    gate on them. -/
def auditCore (nm : Name) : MetaM (Nat × Nat × Nat) := do
  let info ← getConstInfo nm
  forallTelescopeReducing info.type fun xs concl => do
    let prem ← flattenPremises xs
    let cs ← conjunctsOf concl
    logInfo m!"── O-CIRC audit: {nm}"
    logInfo m!"   premises (incl. structure fields): {prem.size} · conclusion conjuncts: {cs.size}"
    let mut vac : Nat := 0
    let mut contained : Nat := 0
    let mut vacConcl : Nat := 0
    for (p, origin) in prem do
      if (← isVacuous p) then
        vac := vac + 1
        logInfo m!"   VACUOUS premise [{origin}]: {p}"
    for (p, origin) in prem do
      for c in cs do
        -- DEFAULT transparency on purpose: see the header note.
        if (← isDefEq p c) then
          contained := contained + 1
          logInfo m!"   CONTAINED premise [{origin}]: {p}  ≡  a conclusion conjunct"
    for c in cs do
      if (← isVacuous c) then
        vacConcl := vacConcl + 1
        logInfo m!"   VACUOUS conclusion conjunct: {c}"
    logInfo m!"   ⇒ vacuous premises {vac} · contained premises {contained} · vacuous conjuncts {vacConcl}"
    if vac == 0 && contained == 0 && vacConcl == 0 then
      logInfo m!"   ⇒ clean on checks (2) and (3). Check (1) dead premises needs the rebuild driver."
    return (vac, contained, vacConcl)

elab "#ocirc " id:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverload id
  let _ ← liftTermElabM <| auditCore nm

end OCirc

/-!
## SELF-TEST — the auditor must PROVE it can fire before a clean verdict means anything

`feedback_verification_harness_can_lie`: a passing check can be blind to the
defect it was built for. These three cases exercise both directions.
-/
section SelfTest

/-- A citation-shaped vacuous Prop, exactly the `X5` pattern. -/
def FrameworkAnchor : Prop := True

/-- Vacuous premise AND vacuous conjunct AND containment, all at once. -/
theorem ocirc_selftest_vacuous (h : FrameworkAnchor) : True ∧ FrameworkAnchor :=
  ⟨trivial, h⟩

/-- The `X3` pattern: the theorem returns one of its own inputs. -/
theorem ocirc_selftest_contained (h : 2 + 2 = 4) : 2 + 2 = 4 := h

/-- Containment hidden behind a plain `def`, which a `reducible`-only check
    would miss. This is the `Clay_RiemannHypothesis_Standard := RiemannHypothesis`
    shape. -/
def StandardTarget : Prop := 2 + 2 = 4
theorem ocirc_selftest_contained_behind_def (h : 2 + 2 = 4) : StandardTarget := h

/-- Genuinely clean: premise is strictly stronger than, and not equal to, the
    conclusion. Must report 0/0/0 or the auditor over-fires. -/
theorem ocirc_selftest_clean (n : Nat) (h : 2 ≤ n) : 1 ≤ n :=
  Nat.le_of_succ_le h

#ocirc ocirc_selftest_vacuous
#ocirc ocirc_selftest_contained
#ocirc ocirc_selftest_contained_behind_def
#ocirc ocirc_selftest_clean

end SelfTest
