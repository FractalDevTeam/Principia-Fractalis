/-
  O-CIRC SWEEP 2 — the UNASSAILABLE / framework_finishes families, 2026-11-28

  The first sweep used the pattern "UnifiedClayClosure", so it never saw these.
  Pablo: "There should be no circularities whatsoever." Enumerating the rest.

  `framework_finishes_all_six_clay_axes_bulletproof` is the theorem the paper's
  §6 Corollary 6.3 cites by name.

  Read-only. No `lake build` is invoked anywhere — Legion's panel_grind3 worker
  aborts if it sees one.
-/

import PF.Referee.UnassailableClayClosure_2026_06_18
import PF.Referee.UnassailableClayClosure_With_BSD_NamedAnchors_2026_06_19
import PF.Referee.SubstrateRigidityCrossDomainSuperCapstone
import PF.Referee.V3SubstrateForcedDischargeBulletproof
import PF.Referee.ClayResidualFrontierMetaCapstone_2026_06_18
import PF.Referee.ClayResidualFrontier_Wave59_2026_06_18
import PF.Referee.ClayResidualFrontier_r121_2026_07_25
import PF.Referee.UnifiedClayClosureLinkageBulletproof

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


#ocirc_family "Unassailable"
#ocirc_family "framework_finishes"
#ocirc_family "SuperCapstone"
#ocirc_family "ClayResidualFrontier"
#ocirc_family "Bulletproof"
