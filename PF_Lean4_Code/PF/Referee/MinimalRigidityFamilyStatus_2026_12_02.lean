/-
# Verification status for the `MinimalRigidityForces*` family

**Date**: 2026-12-02 (Legion). Companion to
`AlphaIdentityFamilyStatus_2026_12_02`, for the other family of claim-making
modules that mostly lacks a scope declaration.

## The measurement, tiered — and my own two wrong figures first

The family is **46 modules** in `PF/Referee/`. Each proves a
`*_substrate_capstone` under one standard hypothesis set.

I reported this family twice and wrongly. First inside a "223 modules declare
no scope" figure, which over-counted. Then as "**46 of 46** self-declaring,
nothing to fix" — which was worse, because it counted `parametric` (45 of 46)
and `ZERO project axioms` (46 of 46) as declarations. Hygiene is not scope, and
`parametric` is not a limit either. §2 below shows it is not even a
strengthening.

| tier | count |
|---|---|
| an audit adjudication (`#audit_premises` / `CONTAINED` / `DECLARED REDUNDANCY`) | **3** |
| labels a conjunct *re-exported* or *α-independent* | **8** |
| explicit limit language (not-a-discharge / does-not-prove / remains-open) | **4** |
| **at least one of those — genuinely declared** | **13** |
| only `parametric` and/or hygiene — **not** declared | **33** |

The 33 are named in `codex/LEAN_MODULE_STATUS_COVERAGE_2026-12-02.md` rather
than described here.

## What reading the proofs found, which the docstrings do not say

Take `MinimalRigidityForcesBSDConcordance` — one of the 13, and one of the
better-declared ones. Its capstone advertises six conjuncts, four of them
labelled *parametric*:

```
  (B1) `bsd_distinguished_eigenvalue < u.sector1.a_RH` parametric.
  …
  Rank-blind bracket (re-exported, α-independent):
  (B5) `0.595 < bsd_distinguished_eigenvalue < 0.596`.
```

**The proof's first move is to eliminate the parameter.** It destructures
`unified_alpha_skeleton_forced_by_minimal_invariants`, obtains
`u.sector1.a_RH = 3/2`, builds `h_RH_match`, and then discharges every
*parametric* clause as `rw [h_RH_match]; exact <an unconditional lemma>`.

That is the family's real scope, and it is not what *parametric* suggests:
**the standard hypothesis set pins all ten α-axes to named constants**
(`unified_alpha_skeleton_forced_by_minimal_invariants`, 2026 — sector 1's six
axes and sector 2's four). So a clause written over `u` is not a general
statement about assignments satisfying the invariants; the parameter ranges over
a singleton, and the clause is **provably equivalent to its constant instance**.
§2 proves exactly that, for an arbitrary predicate, once.

## What is proved below

* §1 the pinning, re-exported per axis from the existing skeleton theorem.
* §2 **the law: `parametric` is cosmetic.** For *any* ten-place predicate `Q`,
  the parametric clause and its constant instance are equivalent under the
  standard hypotheses. This covers every clause in all 46 modules.
* §3 the law **instantiated on the real capstone clauses** (B1) and (B3), with
  the constant instance then proved unconditionally from the α-independent
  bracket alone — so the clause's content does not come from the hypothesis.
* §4 the re-export case: a conjunct that holds unconditionally is not forced by
  any hypothesis. Instantiated on (B5).
* §5 **the CONTAINED case, by projection.** Three clauses in these bundles are
  literally fields of the hypothesis; the one-line proofs *are* the
  demonstration that they are returned rather than derived.

## What this does NOT say

It does **not** say the family is empty, wrong, or unproved. Every capstone is a
real theorem on the three-axiom bar, and the pinning it rests on
(`framework_alpha_unique_under_perelman_anchor_minimal`, the sector-1 uniqueness
result) is substantial mathematics that this file neither touches nor claims
credit for. The point is narrower and it is about **reporting**: a clause stated
over `u` reads as more general than it is, because `u` is pinned.

It does **not** withdraw any clause. Per the exemplar's own reasoning — quoted in
§5 — dropping true clauses to quiet an instrument would be the wrong trade.

It does **not** assert a formal link between `UnifiedMinimalInvariants` (ten
axes) and the eleven-invariant `AlphaWeb` of `AlphaWebDegreesOfFreedom_r124`.
They are related but distinct objects, and conflating them to borrow that file's
rank-8-in-nine-unknowns result would be exactly the overreach this record exists
to prevent. What *is* worth stating and is not proved here: the pinning is
relative to a postulate set, and `α_BSD` is not pinned within the α-web.

ADDITIVE ONLY. No module in the family is renamed, reproved or weakened.
-/
import PF.Referee.MinimalSubstrateRigidityUnified
import PF.MillenniumSixReductions

namespace PF.Referee.MinimalRigidityFamilyStatus

open PF.Referee.MinimalSubstrateRigidityUnified
open PrincipiaTractalis.MillenniumSix

/-! ## §1 — The pinning, per axis

Re-exported from `unified_alpha_skeleton_forced_by_minimal_invariants`. Nothing
new is proved here; these are the projections §2 and §3 need, named so a reader
can see that the hypothesis set leaves no freedom on these axes. -/

variable (u : UnifiedAlphaAssignment)

theorem pinned_a_RH (hM : UnifiedMinimalInvariants u)
    (h_P : u.sector1.a_Poincare = 1) (h_P_pos : 0 < u.sector2.a_P)
    (h_Hodge_pos : 0 < u.sector2.a_Hodge) (h_QG_pos : 0 < u.sector2.a_QG) :
    u.sector1.a_RH = 3/2 :=
  (unified_alpha_skeleton_forced_by_minimal_invariants
    u hM h_P h_P_pos h_Hodge_pos h_QG_pos).2.1

theorem pinned_a_NP (hM : UnifiedMinimalInvariants u)
    (h_P : u.sector1.a_Poincare = 1) (h_P_pos : 0 < u.sector2.a_P)
    (h_Hodge_pos : 0 < u.sector2.a_Hodge) (h_QG_pos : 0 < u.sector2.a_QG) :
    u.sector2.a_NP = (1 + Real.sqrt 5) / 2 + 1/4 :=
  (unified_alpha_skeleton_forced_by_minimal_invariants
    u hM h_P h_P_pos h_Hodge_pos h_QG_pos).2.2.2.2.2.2.2.2.1

/-! ## §2 — The law: `parametric` is cosmetic

The general statement, proved once for an arbitrary ten-place predicate. Under
the standard hypothesis set, a clause built from the ten α-axis projections of
`u` is **equivalent** to the same clause with the ten forced constants
substituted. There is no generality in the parameter: it ranges over a
singleton.

This is the one theorem the other 33 modules can cite in place of the word
*parametric*. -/

theorem parametric_clause_is_its_constant_instance
    (Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hM : UnifiedMinimalInvariants u)
    (h_P : u.sector1.a_Poincare = 1) (h_P_pos : 0 < u.sector2.a_P)
    (h_Hodge_pos : 0 < u.sector2.a_Hodge) (h_QG_pos : 0 < u.sector2.a_QG) :
    Q u.sector1.a_Poincare u.sector1.a_RH u.sector1.a_YM u.sector1.a_BSD
      u.sector1.a_NS u.sector1.a_PvNP u.sector2.a_P u.sector2.a_Hodge
      u.sector2.a_NP u.sector2.a_QG
    ↔ Q 1 (3/2) 2 ((3/4) * Real.pi) ((3/2) * Real.pi) (5/4) (Real.sqrt 2)
        ((1 + Real.sqrt 5) / 2) ((1 + Real.sqrt 5) / 2 + 1/4)
        (Real.sqrt (2 * Real.pi)) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    unified_alpha_skeleton_forced_by_minimal_invariants
      u hM h_P h_P_pos h_Hodge_pos h_QG_pos
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-! ## §3 — The law instantiated on real capstone clauses

`MinimalRigidityForcesBSDConcordance`'s (B1) and (B3), the two clauses its
docstring labels *parametric* on the `a_RH` axis. Each is shown equivalent to a
closed statement about `3/2`; the closed statement is then proved with no
substrate hypothesis at all, from the α-independent bracket alone. So the
hypothesis contributes the substitution and nothing else. -/

/-- (B1) is a closed numeric fact about `3/2`. -/
theorem b1_is_a_closed_numeric_fact (hM : UnifiedMinimalInvariants u)
    (h_P : u.sector1.a_Poincare = 1) (h_P_pos : 0 < u.sector2.a_P)
    (h_Hodge_pos : 0 < u.sector2.a_Hodge) (h_QG_pos : 0 < u.sector2.a_QG) :
    (bsd_distinguished_eigenvalue < u.sector1.a_RH)
      ↔ (bsd_distinguished_eigenvalue < 3/2) := by
  rw [pinned_a_RH u hM h_P h_P_pos h_Hodge_pos h_QG_pos]

/-- (B3) likewise. -/
theorem b3_is_a_closed_numeric_fact (hM : UnifiedMinimalInvariants u)
    (h_P : u.sector1.a_Poincare = 1) (h_P_pos : 0 < u.sector2.a_P)
    (h_Hodge_pos : 0 < u.sector2.a_Hodge) (h_QG_pos : 0 < u.sector2.a_QG) :
    (bsd_distinguished_eigenvalue ≠ u.sector1.a_RH)
      ↔ (bsd_distinguished_eigenvalue ≠ 3/2) := by
  rw [pinned_a_RH u hM h_P h_P_pos h_Hodge_pos h_QG_pos]

/-- And the closed instance needs **no substrate hypothesis**: it follows from
    the rank-blind bracket, which is itself α-independent. This is the step that
    shows (B1)'s content does not come from the rigidity hypothesis. -/
theorem b1_closed_instance_is_unconditional :
    bsd_distinguished_eigenvalue < 3/2 := by
  have h := bsd_distinguished_eigenvalue_bracket.2
  linarith

/-- Same for (B3): `φ/e` is bracketed below `0.596`, hence distinct from `3/2`,
    with no hypothesis in sight. -/
theorem b3_closed_instance_is_unconditional :
    bsd_distinguished_eigenvalue ≠ 3/2 :=
  ne_of_lt b1_closed_instance_is_unconditional

/-! ## §4 — The re-export case

A conjunct that holds unconditionally is not forced by any hypothesis: implying
it is equivalent to `True`, whatever the hypothesis says. The conjunct form of
`provable_consequent_is_inert`; stated here so this file's instantiation is
self-contained.

**On the axiom bar.** `unconditional_conjunct_is_not_forced` prints an
EMPTY axiom bar. That is correct and expected — it is pure propositional
logic with no `ℝ` in its statement — and it is *not* the diagnostic signal
of a `Prop := True` marker, which is an empty bar on a declaration whose
statement mentions `ℝ`. Every other theorem in this file carries the
three-axiom bar. -/

theorem unconditional_conjunct_is_not_forced {H C : Prop} (hC : C) :
    (H → C) ↔ True :=
  ⟨fun _ => trivial, fun _ _ => hC⟩

/-- (B5), the clause `MinimalRigidityForcesBSDConcordance` itself labels
    "re-exported, α-independent", and discharges with `exact
    bsd_distinguished_eigenvalue_bracket` — the hypothesis unused. -/
theorem bsd_rank_blind_bracket_is_not_forced_by_rigidity :
    (UnifiedMinimalInvariants u →
      ((595 : ℝ)/1000 < bsd_distinguished_eigenvalue
        ∧ bsd_distinguished_eigenvalue < (596 : ℝ)/1000))
      ↔ True :=
  unconditional_conjunct_is_not_forced bsd_distinguished_eigenvalue_bracket

/-! ## §5 — The CONTAINED case, by projection

`MinimalRigidityForcesAlphaPowerTowers` carries a `⚠ DECLARED REDUNDANCY`
section which names this finding, accepts it, and states a removal condition:

> "Under the new substrate statements they are hypotheses, and
> `#audit_premises` reports them CONTAINED. **That report is correct.** They are
> kept, not deleted, for one reason: the clauses are true, and these bundles are
> cited elsewhere as complete layer enumerations, so dropping two of nine
> squares would shrink published content to quiet an instrument. … **Removal
> condition.** Either (a) the bundles are re-cut so that each layer states only
> what is *downstream* of the invariants, with the invariant clauses cited
> separately, or (b) `#audit_premises` grows a notion of `DECLARED` … Until one
> of those lands, this note is the declaration — it is not a resolution."

**That is the model**, and this file does not improve on it. It makes the
mechanism provable instead of asserted: each proof below is a single field
access, which is the demonstration. -/

/-- The golden-ratio quadratic is a **field** of the hypothesis
    (`inv_Hodge_quad`), hence returned, not derived. -/
theorem hodge_quadratic_is_returned_not_derived
    (hM : UnifiedMinimalInvariants u) :
    u.sector2.a_Hodge ^ 2 = u.sector2.a_Hodge + 1 :=
  hM.sector2_minimal.inv_Hodge_quad

/-- The QG anchor is a **field** of the hypothesis (`inv_QG_sq_two_pi`). -/
theorem qg_anchor_is_returned_not_derived (hM : UnifiedMinimalInvariants u) :
    u.sector2.a_QG ^ 2 = 2 * Real.pi :=
  hM.sector2_minimal.inv_QG_sq_two_pi

/-- The P-from-YM rigidity, the same way (`inv_P_sq_YM`). -/
theorem p_from_ym_is_returned_not_derived (hM : UnifiedMinimalInvariants u) :
    u.sector2.a_P ^ 2 = u.sector1.a_YM :=
  hM.sector2_minimal.inv_P_sq_YM

/-! ## §6 — The family's status as one citable statement

Three mechanisms at once, so a reader knows what a `*_substrate_capstone` does
and does not establish without reading 46 files: a *parametric* clause is its
constant instance, a re-exported conjunct is inert, and an invariant-valued
clause is a projection. -/

theorem minimal_rigidity_family_status (hM : UnifiedMinimalInvariants u)
    (h_P : u.sector1.a_Poincare = 1) (h_P_pos : 0 < u.sector2.a_P)
    (h_Hodge_pos : 0 < u.sector2.a_Hodge) (h_QG_pos : 0 < u.sector2.a_QG) :
    -- parametric is cosmetic: the clause is its constant instance,
    ((bsd_distinguished_eigenvalue < u.sector1.a_RH)
        ↔ (bsd_distinguished_eigenvalue < 3/2))
    -- and that instance needs no hypothesis,
    ∧ bsd_distinguished_eigenvalue < 3/2
    -- the re-exported conjunct is inert,
    ∧ ((UnifiedMinimalInvariants u →
        ((595 : ℝ)/1000 < bsd_distinguished_eigenvalue
          ∧ bsd_distinguished_eigenvalue < (596 : ℝ)/1000)) ↔ True)
    -- and the invariant-valued clauses are projections.
    ∧ (u.sector2.a_Hodge ^ 2 = u.sector2.a_Hodge + 1)
    ∧ (u.sector2.a_QG ^ 2 = 2 * Real.pi) :=
  ⟨b1_is_a_closed_numeric_fact u hM h_P h_P_pos h_Hodge_pos h_QG_pos,
   b1_closed_instance_is_unconditional,
   bsd_rank_blind_bracket_is_not_forced_by_rigidity u,
   hodge_quadratic_is_returned_not_derived u hM,
   qg_anchor_is_returned_not_derived u hM⟩

#print axioms parametric_clause_is_its_constant_instance
#print axioms pinned_a_RH
#print axioms pinned_a_NP
#print axioms b1_is_a_closed_numeric_fact
#print axioms b3_is_a_closed_numeric_fact
#print axioms b1_closed_instance_is_unconditional
#print axioms b3_closed_instance_is_unconditional
#print axioms unconditional_conjunct_is_not_forced
#print axioms bsd_rank_blind_bracket_is_not_forced_by_rigidity
#print axioms hodge_quadratic_is_returned_not_derived
#print axioms qg_anchor_is_returned_not_derived
#print axioms p_from_ym_is_returned_not_derived
#print axioms minimal_rigidity_family_status

end PF.Referee.MinimalRigidityFamilyStatus
