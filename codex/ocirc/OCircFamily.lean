/-
  O-CIRC — ENUMERATE THE CLAY-CLOSURE FAMILY, 2026-11-28

  Pablo's instruction: "There should be no circularities whatsoever."

  The auditor is validated (it reproduces r333's `hardy1914` finding by
  machine, and reports `T_infinity_rigidity` clean). Draft 3 found two Props
  r333 does not name — `Riemann1859_CriticalLineHypothesis` and
  `Bombieri2000_ClayOfficialRH_Hypothesis`, both `:= RiemannHypothesis` — each
  carried as a hypothesis field across five modules (r289–r298).

  This run enumerates the whole family instead of patching the two instances
  that happened to surface. Nothing is edited; this reads.
-/

import PF.PrincipiaFractalisMillenniumSupremeCapstoneUniversal_r301
import PF.PrincipiaFractalisMillenniumPositionAtHEAD_r302
import PF.PrincipiaFractalisMillenniumPositionUniqueness_r303
import PF.Analytic.UnifiedClayClosureViaRouteBSpecificXiAndRiemann1859AndFullPinning_r289
import PF.Analytic.UnifiedClayClosureViaRouteBRefinedDirichlet1858AndFullPinning_r290
import PF.Analytic.UnifiedClayClosureViaRefinedDirichlet1858AndCanonicalPair_r291
import PF.Analytic.UnifiedClayClosureViaCohen2025Ch21CanonicalPair_r292
import PF.Analytic.UnifiedClayClosureViaOdlyzkoNamedXi_r293
import PF.Analytic.UnifiedClayClosureViaBombieri2000ClayOfficialRH_r294
import PF.Analytic.UnifiedClayClosureViaTitchmarsh1951DirichletBoundary_r295
import PF.Analytic.UnifiedClayClosureViaIBMQuantumEmpiricalCanonicalPair_r296
import PF.Analytic.UnifiedClayClosureViaPlatt2011RigorousXi_r297
import PF.Analytic.UnifiedClayClosureViaDirichlet1858OriginalLectures_r298

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

namespace OCirc

partial def conjunctsOf (e : Expr) (depth : Nat := 128) : MetaM (Array Expr) := do
  if depth == 0 then return #[e]
  let e' ← whnf e
  match e'.app2? ``And with
  | some (a, b) => return (← conjunctsOf a (depth-1)) ++ (← conjunctsOf b (depth-1))
  | none =>
      match e'.app2? ``Iff with
      | some (a, b) => return #[e', a, b]
      | none => return #[e']

def fieldsOf (x : Expr) : MetaM (Array Expr) := do
  let t ← whnf (← inferType x)
  let .const nm _ := t.getAppFn | return #[]
  let env ← getEnv
  unless isStructure env nm do return #[]
  let mut out : Array Expr := #[]
  for f in getStructureFields env nm do
    try out := out.push (← mkProjection x f) catch _ => pure ()
  return out

partial def flattenFrom (x : Expr) (depth : Nat) : MetaM (Array Expr) := do
  let t ← inferType x
  let mut out : Array Expr := #[]
  if (← isProp t) then out := out.push t
  if depth > 0 then
    for fx in (← fieldsOf x) do out := out ++ (← flattenFrom fx (depth-1))
  return out

def isVacuous (e : Expr) : MetaM Bool := do
  return (← whnfD e).isConstOf ``True

/-- Distinct containing premises, as head-constant names where available, so
    the report counts PREMISES not (premise × conjunct) pairs. -/
def auditDistinct (nm : Name) : MetaM (Array Name × Nat × Nat) := do
  let info ← getConstInfo nm
  forallTelescopeReducing info.type fun xs concl => do
    let mut prem : Array Expr := #[]
    for x in xs do prem := prem ++ (← flattenFrom x 4)
    let cs ← conjunctsOf concl
    let mut hits : Array Name := #[]
    let mut vac : Nat := 0
    for p in prem do
      if (← isVacuous p) then vac := vac + 1
      for c in cs do
        if (← isDefEq p c) then
          let key := p.getAppFn.constName?.getD `anonymous
          unless hits.contains key do hits := hits.push key
          break
    return (hits, vac, cs.size)

/-- A structure field accessor has type `(h : S) → S.field h`, so its premise
    trivially contains its conclusion — that is what a projection IS, not a
    circularity. Draft 3 reported these as findings; they are false positives
    and must be excluded before any count is quoted. -/
def isFieldAccessor (nm : Name) : MetaM Bool := do
  if (← getProjectionFnInfo? nm).isSome then return true
  -- auto-generated structure lemmas live under the structure's namespace with
  -- a field name as the final component
  let env ← getEnv
  match nm with
  | .str p f =>
      if isStructure env p then
        return (getStructureFields env p).contains (Name.mkSimple f)
      else return false
  | _ => return false

elab "#ocirc_family " pat:str : command => do
  let needle := pat.getString
  liftTermElabM do
    let env ← getEnv
    let mut examined : Nat := 0
    let mut fired : Nat := 0
    let mut skipped : Nat := 0
    for (nm, ci) in env.constants.toList do
      unless ci.isTheorem do continue
      let s := nm.toString
      unless (s.splitOn needle).length > 1 do continue
      if (s.splitOn "._").length > 1 then continue
      if (← isFieldAccessor nm) then
        skipped := skipped + 1
        continue
      examined := examined + 1
      try
        let (hits, vac, nc) ← auditDistinct nm
        if hits.size + vac > 0 then
          fired := fired + 1
          logInfo m!"FIRES {nm}\n   conjuncts {nc} · vacuous premises {vac} · CONTAINING premises:\n   {hits.toList}"
      catch _ => pure ()
    logInfo m!"═══ «{needle}»: examined {examined} theorems, FIRED on {fired}, skipped {skipped} field accessors"

end OCirc

#ocirc_family "UnifiedClayClosure"
#ocirc_family "MillenniumSupremeCapstone"
#ocirc_family "MillenniumPosition"
