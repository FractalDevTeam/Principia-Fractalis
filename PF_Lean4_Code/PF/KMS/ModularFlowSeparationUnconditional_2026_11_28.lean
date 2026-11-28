/-
# The region separation loses its last hypothesis

**Date**: 2026-11-28 (Legion). Discharges the removal condition that
`PF/KMS/LocalAtInjective_2026_11_25.lean` wrote for itself.

## The hypothesis this removes

`ModularFlowSeparatesRegions_2026_11_24` proved the separation with **two**
hypotheses: a non-commuting pair inside the region, and invertibility of the
weight's matrix image. `LocalAtInjective_2026_11_25` discharged the first via
simplicity of `M_3(C)` and then named what was left, verbatim:

> **Invertibility is still a hypothesis.** The separation now needs only
> `IsUnit (netAlgEquivLevel k w).det`, taken at matrix level exactly as r374
> takes it. That is the one hypothesis left, down from two.

This file discharges it, so `modular_flow_separates_regions_at_site` has no
hypothesis binders at all.

## The proof, and why it needs no tensor-determinant formula

The tempting route is to compute the determinant. Under the matrix
identification `localAt i w` is a Kronecker product with `w` in slot `i` and
identities elsewhere, so its determinant is a power of `det w` --- here a power
of `2`. That route needs a Kronecker-determinant formula over the tower, and it
is **not taken**, because none is needed: the statement is `IsUnit`, not a
value.

Four steps, each one line.

1. `witnessWeight = diag(1,2,1)` is a **unit** in `Site = M_3(C)`, because r370
   already proves `IsUnit (det witnessWeight)` (its determinant is `2`), and a
   square matrix over a commutative ring is a unit exactly when its determinant
   is (`Matrix.isUnit_iff_isUnit_det`).
2. `localAt (Fin k) i` is a **unital algebra homomorphism**, and monoid
   homomorphisms carry units to units (`IsUnit.map`). So `localAt i
   witnessWeight` is a unit in `Net k`.
3. `netAlgEquivLevel k` is an **algebra equivalence**, so the same step again
   puts a unit in `Level k`.
4. Read `Matrix.isUnit_iff_isUnit_det` the other way to get `IsUnit` of the
   determinant, which is the hypothesis.

Nothing about the tensor structure, the tower, or the index set is used, which
is why §1 and §2 are stated for an arbitrary weight rather than only for the
witness.

## What is proved

* `isUnit_det_iff_isUnit_net` --- the hypothesis `IsUnit (netAlgEquivLevel k
  w).det` is **equivalent** to `w` being invertible in `Net k`. So it was never
  a matrix-level artefact: it is exactly invertibility of the weight, which is
  what a modular automorphism needs. Both directions, since an algebra
  equivalence preserves and reflects units.
* `isUnit_localAt_of_isUnit` --- localisation carries an invertible site
  observable to an invertible net observable, for any index type.
* `isUnit_det_localAt_witnessWeight` --- the hypothesis of
  `modular_flow_separates_regions_at_site`, proved, at every level and site.
* `modular_flow_separates_regions_at_site_unconditional` --- **the separation
  with no hypothesis binders.** The only binders are the level `k` and the site
  `i`, which are parameters and not assumptions.
* `modular_flow_moves_an_observable` --- the content of the first clause on its
  own: at every site the flow genuinely *moves* an observable of that site's
  region. This is the half that is not a fixed-point statement, isolated so it
  can be cited without the quantifier tail.
* `modular_flow_separates_every_region_containing_a_site` --- the same
  separation for an **arbitrary** region `S`, not just a one-site one, with no
  extra hypothesis. `LocalAtInjective_2026_11_25`'s scope note disclaimed any
  statement "about `regionAlgebra` for `|S| > 1`"; that restriction was not
  needed, because r354's `localAt_mem_regionAlgebra` is already stated for an
  arbitrary region and needs only `i ∈ S`, and a region disjoint from `S` is in
  particular disjoint from `{i}`.
* `every_nonempty_region_is_separated` --- the quantifier-correct headline: for
  **every nonempty region** there *exists* a weight whose modular flow moves
  some observable of that region's algebra while fixing every observable of
  every region index-disjoint from it. This is the Haag--Kastler-shaped
  statement: the modular flow of a region is non-trivial on the region and
  trivial on everything index-disjoint from it. Nonemptiness is genuinely
  needed --- the empty region's algebra is the scalars, which every inner
  automorphism fixes, so there is nothing to move.

## Scope --- carried forward unchanged, and not widened

The parent files' scope notes apply verbatim and nothing here relaxes them:

* **No `M^4`, no spacetime, no metric, no dimension.** A "region" is a subset of
  the site index set and "disjoint" means disjoint index sets. **Sites are not
  spacetime points**, and removing a hypothesis does not make them so.
* **Disjoint regions only.** The flow separates `S` from regions disjoint from
  `S`. Nothing here separates overlapping regions.
* **The determinant's value is not claimed**, only that it is a unit; see
  above.
* At `k = 0` there is no site, so `Fin k` is empty and the statement is
  vacuously true there. It has content at every `k >= 1`, and the content is an
  inequality, not a marker. Likewise the empty region is excluded by hypothesis
  in `every_nonempty_region_is_separated` rather than silently included.
* This says nothing about the image of `localAt` being a proper subalgebra.
* **Not Haag duality.** The region's algebra is shown to be *moved* by a flow
  that *fixes* the disjoint complement; nothing here says the fixed-point
  algebra of that flow **equals** the complement's algebra, nor that
  `𝒜(S)' = 𝒜(S^c)`. The separation is one-directional, and the converse
  inclusion is open.

**Negative control.** Replacing `witnessWeight` by a singular weight must break
the discharge: `IsUnit (det E01) = IsUnit 0` is false in `C`, and `E01` is
exactly the nilpotent witness r350 used and `LocalAtInjective_2026_11_25`
rejected for this reason.

SPDX-License-Identifier: Apache-2.0
Author: Pablo Cohen.  2026-11-28.
-/

import PF.KMS.LocalAtInjective_2026_11_25
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace PF.KMS

open Matrix
open PrincipiaTractalis.TernaryLocalNet
open PrincipiaTractalis.TernaryNetIsotony
open PrincipiaTractalis.TernaryNetCompleteness
open PrincipiaTractalis.TernaryNetMatrixBridge
open PrincipiaTractalis.TernaryNetMatrixAlgBridge

/-! ## §1 — The hypothesis is exactly invertibility of the weight

Stated for an arbitrary net element, so this is reusable for any future weight
and not tied to the witness. -/

/-- An algebra equivalence carries units to units, and a matrix is a unit
    exactly when its determinant is. -/
theorem isUnit_det_of_isUnit_net {k : ℕ} {w : Net k} (hw : IsUnit w) :
    IsUnit (netAlgEquivLevel k w).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hw.map (netAlgEquivLevel k))

/-- The converse: an algebra equivalence also *reflects* units, via its
    inverse. -/
theorem isUnit_net_of_isUnit_det {k : ℕ} {w : Net k}
    (h : IsUnit (netAlgEquivLevel k w).det) : IsUnit w := by
  have h2 := ((Matrix.isUnit_iff_isUnit_det _).mpr h).map (netAlgEquivLevel k).symm
  rwa [AlgEquiv.symm_apply_apply] at h2

/-- **★ The matrix-level hypothesis was never a matrix-level artefact.**

    `IsUnit (netAlgEquivLevel k w).det` --- the hypothesis carried by r374, by
    `modular_flow_separates_regions` and by
    `modular_flow_separates_regions_at_site` --- is *equivalent* to `w` being
    invertible in `Net k`. That is exactly what a modular automorphism requires
    of its weight, so the hypothesis is the right one; it simply happens to be
    dischargeable at the witness, which is what §3 does. -/
theorem isUnit_det_iff_isUnit_net {k : ℕ} (w : Net k) :
    IsUnit (netAlgEquivLevel k w).det ↔ IsUnit w :=
  ⟨isUnit_net_of_isUnit_det, isUnit_det_of_isUnit_net⟩

/-! ## §2 — Localisation carries units to units -/

/-- `localAt ι i` is a unital algebra homomorphism, so it carries an invertible
    site observable to an invertible net observable. No hypothesis on `ι`. -/
theorem isUnit_localAt_of_isUnit {ι : Type*} [DecidableEq ι] (i : ι) {w : Site}
    (hw : IsUnit w) : IsUnit (localAt ι i w) :=
  hw.map (localAt ι i)

/-! ## §3 — The discharge at the witness -/

/-- `witnessWeight = diag(1,2,1)` is a unit in `Site`, from r370's
    `witnessWeight_isUnit_det` (its determinant is `2`). -/
theorem witnessWeight_isUnit : IsUnit witnessWeight :=
  (Matrix.isUnit_iff_isUnit_det _).mpr witnessWeight_isUnit_det

/-- **★ The hypothesis of `modular_flow_separates_regions_at_site`, proved.**

    At every level `k` and every site `i`. Chain: `witnessWeight` is a unit;
    `localAt` preserves units; `netAlgEquivLevel` preserves units; a matrix unit
    has unit determinant. The determinant's *value* is not computed and is not
    needed. -/
theorem isUnit_det_localAt_witnessWeight (k : ℕ) (i : Fin k) :
    IsUnit (netAlgEquivLevel k (localAt (Fin k) i witnessWeight)).det :=
  isUnit_det_of_isUnit_net (isUnit_localAt_of_isUnit i witnessWeight_isUnit)

/-! ## §3b — The hypothesis is a real condition, not an automatic one

The discharge above used a specific property of `witnessWeight`. That property
is not shared by every site observable: r370's other witness, `witnessElem =
E_01`, is nilpotent and is **not** a unit. This is exactly why
`LocalAtInjective_2026_11_25` rejected `E_01` as a *weight* while keeping it as
the moved observable, and it is the in-kernel control for §3 --- had the unit
condition been vacuous, this theorem would be unprovable. -/

theorem witnessElem_det : witnessElem.det = 0 := by
  simp [witnessElem, Matrix.det_fin_three]

/-- **★ `witnessElem` is not a unit**, so §3's hypothesis is not free. -/
theorem witnessElem_not_isUnit : ¬ IsUnit witnessElem := by
  rw [Matrix.isUnit_iff_isUnit_det, witnessElem_det]
  simp

/-- The two witnesses are therefore genuinely different in kind: one is an
    admissible weight, the other is not. -/
theorem witnessWeight_isUnit_witnessElem_is_not :
    IsUnit witnessWeight ∧ ¬ IsUnit witnessElem :=
  ⟨witnessWeight_isUnit, witnessElem_not_isUnit⟩

/-! ## §4 — The separation, with no hypothesis binders -/

/-- **★★★ THE MODULAR FLOW SEPARATES A ONE-SITE REGION FROM EVERY DISJOINT
    REGION — UNCONDITIONALLY.**

    The flow of `witnessWeight` localised at site `i`:

    * **moves** an observable of that site's own region, namely `witnessElem`
      at site `i`;
    * **fixes every** observable of **every** region disjoint from `{i}`.

    `modular_flow_separates_regions_at_site` carried one hypothesis,
    invertibility of the weight's matrix image; §3 discharges it. The only
    binders left are `k` and `i`, which are the level and the site, not
    assumptions.

    **This is not a map to a spacetime point** --- see the header's scope, which
    is carried forward unchanged. A region is a subset of the site index set. -/
theorem modular_flow_separates_regions_at_site_unconditional (k : ℕ) (i : Fin k) :
    (localAt (Fin k) i witnessElem ∈ regionAlgebra (Fin k) ({i} : Set (Fin k)) ∧
       netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight))
         (localAt (Fin k) i witnessElem) ≠ localAt (Fin k) i witnessElem) ∧
    ∀ T : Set (Fin k), (∀ p ∈ ({i} : Set (Fin k)), ∀ q ∈ T, p ≠ q) →
      ∀ v : Net k, v ∈ regionAlgebra (Fin k) T →
        netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight)) v = v :=
  modular_flow_separates_regions_at_site k i (isUnit_det_localAt_witnessWeight k i)

/-- **★ The moving half on its own.** The first clause is the one that is not a
    fixed-point statement: at every site the flow genuinely *moves* an
    observable of that site's region. Isolated so it can be cited without the
    quantifier tail, and unconditional. -/
theorem modular_flow_moves_an_observable (k : ℕ) (i : Fin k) :
    netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight))
      (localAt (Fin k) i witnessElem) ≠ localAt (Fin k) i witnessElem :=
  (modular_flow_separates_regions_at_site_unconditional k i).1.2

/-! ## §4b — And it extends from one-site regions to EVERY region

`LocalAtInjective_2026_11_25`'s scope note says it claims nothing "about
`regionAlgebra` for `|S| > 1`". That restriction turns out not to be needed, and
no new mathematics is required to lift it: r354's `localAt_mem_regionAlgebra`
is already stated for an arbitrary region `S`, needing only `i ∈ S`, so the
moved observable lies in `𝒜(S)` for every region containing the site. The
fixed-point clause transfers because a region disjoint from `S` is in particular
disjoint from `{i}` whenever `i ∈ S`.

This is the Haag--Kastler-shaped statement: **the modular flow of a region is
non-trivial on that region and trivial on everything index-disjoint from it.**
Still no spacetime --- see the header. -/

/-- **★★★ The separation for EVERY region containing a site, unconditionally.**

    For any region `S` and any site `i ∈ S`, the flow of `witnessWeight` at `i`:

    * **moves** an observable of `𝒜(S)`, and
    * **fixes every** observable of **every** region index-disjoint from `S`.

    Generalises `modular_flow_separates_regions_at_site_unconditional` from
    `S = {i}` to arbitrary `S`, with no extra hypothesis. -/
theorem modular_flow_separates_every_region_containing_a_site
    (k : ℕ) (i : Fin k) (S : Set (Fin k)) (hi : i ∈ S) :
    (localAt (Fin k) i witnessElem ∈ regionAlgebra (Fin k) S ∧
       netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight))
         (localAt (Fin k) i witnessElem) ≠ localAt (Fin k) i witnessElem) ∧
    ∀ T : Set (Fin k), (∀ p ∈ S, ∀ q ∈ T, p ≠ q) →
      ∀ v : Net k, v ∈ regionAlgebra (Fin k) T →
        netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight)) v = v := by
  refine ⟨⟨localAt_mem_regionAlgebra (Fin k) hi _,
           modular_flow_moves_an_observable k i⟩, ?_⟩
  intro T hST v hv
  refine (modular_flow_separates_regions_at_site_unconditional k i).2 T ?_ v hv
  intro p hp q hq
  have hpi : p = i := Set.mem_singleton_iff.mp hp
  rw [hpi]
  exact hST i hi q hq

/-- **★★★ Every nonempty region is separated from its disjoint complement.**

    The quantifier-correct form: for every nonempty region `S` there **exists** a
    weight whose modular flow moves some observable of `𝒜(S)` while fixing every
    observable of every region index-disjoint from `S`.

    No hypothesis binders beyond `k` and the nonemptiness of `S`, which is
    genuinely needed: the empty region's algebra is the scalars, on which every
    inner automorphism acts trivially, so there is nothing to move. -/
theorem every_nonempty_region_is_separated (k : ℕ) (S : Set (Fin k))
    (hS : S.Nonempty) :
    ∃ X : Level k,
      (∃ a : Net k, a ∈ regionAlgebra (Fin k) S ∧ netModularAut k X a ≠ a) ∧
      ∀ T : Set (Fin k), (∀ p ∈ S, ∀ q ∈ T, p ≠ q) →
        ∀ v : Net k, v ∈ regionAlgebra (Fin k) T → netModularAut k X v = v := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨⟨hmem, hmove⟩, hfix⟩ :=
    modular_flow_separates_every_region_containing_a_site k i S hi
  exact ⟨netAlgEquivLevel k (localAt (Fin k) i witnessWeight),
         ⟨localAt (Fin k) i witnessElem, hmem, hmove⟩, hfix⟩

/-! ## §5 — One citable bundle -/

/-- **`modular_flow_separation_unconditional_bundle`** — the four facts.

    (1) The matrix-level hypothesis is equivalent to invertibility of the
        weight, so nothing was being assumed beyond what a modular automorphism
        needs.
    (2) That hypothesis is discharged at the witness, at every level and site.
    (3) The flow moves an observable of the site's own region.
    (4) It fixes every observable of every disjoint region.

    No hypothesis binders. Scope unchanged: sites are not spacetime points, and
    only disjoint regions are separated. -/
theorem modular_flow_separation_unconditional_bundle (k : ℕ) (i : Fin k) :
    (∀ w : Net k, IsUnit (netAlgEquivLevel k w).det ↔ IsUnit w)
      ∧ IsUnit (netAlgEquivLevel k (localAt (Fin k) i witnessWeight)).det
      ∧ netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight))
          (localAt (Fin k) i witnessElem) ≠ localAt (Fin k) i witnessElem
      ∧ ∀ T : Set (Fin k), (∀ p ∈ ({i} : Set (Fin k)), ∀ q ∈ T, p ≠ q) →
          ∀ v : Net k, v ∈ regionAlgebra (Fin k) T →
            netModularAut k (netAlgEquivLevel k (localAt (Fin k) i witnessWeight)) v = v :=
  ⟨fun w => isUnit_det_iff_isUnit_net w,
   isUnit_det_localAt_witnessWeight k i,
   modular_flow_moves_an_observable k i,
   (modular_flow_separates_regions_at_site_unconditional k i).2⟩

end PF.KMS

/-! ## §Axiom audit

`#check @` on the two headline results must show no hypothesis binders: the only
binders are `(k : ℕ)` and `(i : Fin k)`. -/

#check @PF.KMS.isUnit_det_iff_isUnit_net
#check @PF.KMS.isUnit_localAt_of_isUnit
#check @PF.KMS.isUnit_det_localAt_witnessWeight
#check @PF.KMS.modular_flow_separates_regions_at_site_unconditional
#check @PF.KMS.modular_flow_moves_an_observable
#check @PF.KMS.modular_flow_separates_every_region_containing_a_site
#check @PF.KMS.every_nonempty_region_is_separated
#check @PF.KMS.modular_flow_separation_unconditional_bundle

#print axioms PF.KMS.isUnit_det_of_isUnit_net
#print axioms PF.KMS.isUnit_net_of_isUnit_det
#print axioms PF.KMS.isUnit_det_iff_isUnit_net
#print axioms PF.KMS.isUnit_localAt_of_isUnit
#print axioms PF.KMS.witnessWeight_isUnit
#print axioms PF.KMS.witnessElem_det
#print axioms PF.KMS.witnessElem_not_isUnit
#print axioms PF.KMS.witnessWeight_isUnit_witnessElem_is_not
#print axioms PF.KMS.isUnit_det_localAt_witnessWeight
#print axioms PF.KMS.modular_flow_separates_regions_at_site_unconditional
#print axioms PF.KMS.modular_flow_moves_an_observable
#print axioms PF.KMS.modular_flow_separates_every_region_containing_a_site
#print axioms PF.KMS.every_nonempty_region_is_separated
#print axioms PF.KMS.modular_flow_separation_unconditional_bundle
