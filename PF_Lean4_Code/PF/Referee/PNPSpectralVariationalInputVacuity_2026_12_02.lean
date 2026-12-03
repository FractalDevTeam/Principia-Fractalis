/-
# The P-vs-NP spectral axis: the "named open variational input" is provable

**Date**: 2026-12-02 (Legion). Third in the sequence with
`AlphaIdentityFamilyStatus_2026_12_02` and
`MinimalRigidityFamilyStatus_2026_12_02`; this one came out of reading the
last 13 modules that carry no scope declaration, and it is not a reporting
finding. It is a content finding.

## What was already honest, and is not restated here

Three records already cover this axis and nothing below replaces them:

* **`PF/Operators/VAlphaExplicit.lean` is AMENDED (2026-10-24)** and says so in
  its own header: "that closed form is not `λ_0(H_α)` … identifying that
  expression with the operator's ground-state energy is the part that fails."
  It carries a `SCOPE.` paragraph and names the repair direction (state the
  claims about `min diag V_α` on the computational sector, where they hold).
* **`r347`** (`VAlphaGroundStateUpperBound_r347`) refutes the arxiv Ground State
  Formula `λ₀(H_α) = π/(10·α)` by a two-state variational witness, and **`r348`**
  (`VAlphaNotConfining_r348`) refutes the *form* of the claim: `V_α` has a
  bounded infinite level set, so there is no ground state attained by an
  eigenvector.
* **`ClayAxisSubstratePositionMarkerDisclosure_2026_11_27`** proves the seven
  `Cohen2026_*_Anchor` are each `True`, hence all one proposition — so
  "the spectral gap Δ is positive" and "42,293 Lean jobs machine-checked" are
  interchangeable by `rfl`.

## What none of them records, and §1 proves

`VAlphaExplicit` names two remaining gaps as open `Prop`s. One of them is not a
gap.

```lean
def GroundStateVariationalInput (α : ℝ) : Prop :=
  1/2 < α → ∀ (H : EllTwoNat →ₗ[ℂ] EllTwoNat),
    (∀ ψ φ, ⟪H ψ, φ⟫_ℂ = ⟪ψ, H φ⟫_ℂ) →
    (∀ n m, ⟪H (lp.single 2 n 1), lp.single 2 m 1⟫_ℂ = ((h_alpha_basis α n m : ℝ) : ℂ)) →
    ∃ (lam0 : ℝ), lam0 = groundStateValue α ∧ 0 < lam0
```

Its docstring says it packages the arxiv's variational analysis:
"the variational infimum over unit vectors equals `groundStateValue α`,
`inf_{‖ψ‖=1} re ⟨H ψ, ψ⟩ = π/(10·α)`".

**The Prop does not state that.** The conclusion `∃ lam0, lam0 = groundStateValue
α ∧ 0 < lam0` never mentions `H`. Take `lam0 := groundStateValue α`; the
equation is `rfl` and the positivity is `π/(10α) > 0`. So the operator
quantifiers are inert and the whole `Prop` reduces to *"π/(10α) is positive"*,
which is true for every `α > 0`.

§1 proves it. The docstring and the `Prop` disagree, and the `Prop` is what the
kernel checks.

## The three consequences, each proved below

1. **The conditional capstone is not conditional on the variational analysis.**
   `H_alpha_ground_state_eq_pi_10_alpha` takes `hGS : GroundStateVariationalInput
   α` as a hypothesis. A provable hypothesis is inert — O-DET's
   `provable_antecedent_is_inert` — so §2 re-derives the capstone's full
   conclusion from `KatoRellichInput` **alone**. **CORRECTED 2026-12-02 (same
   day): `KatoRellichInput` is not a gap either — it is PROVED FALSE.** I first
   wrote here that it "is *not* provable and is a real gap". That was wrong, and
   the corpus had already settled it:
   `PF/Operators/KatoRellichDischarge.lean` proves `KatoRellichInput_false` for
   **every** `α > 1/2` by Hellinger-Toeplitz — a symmetric map on a complete
   space is continuous, hence bounded, while the diagonal coefficients are
   unbounded — with named instances at both P-vs-NP α-values
   (`KatoRellichInput_false_sqrt2`, `KatoRellichInput_false_phi_quarter`) and
   `KatoRellichInput_iff_alpha_nonpos` showing it holds only when its own
   antecedent is vacuous. §2b records this in the kernel. So the two named
   "open inputs" are closed in OPPOSITE directions — one provable, one refuted —
   and **neither leaves a live conditional**: the capstone has no content at any
   `α > 1/2`.
2. **The conclusion never links `lam0` to `H`.** §3 proves the conclusion is
   equivalent to `(∃ H, matrix coefficients agree) ∧ 0 < groundStateValue α` —
   a conjunction, with the `lam0` clause separable. The theorem named
   `H_alpha_ground_state_eq_pi_10_alpha` does not say that `π/(10α)` is `H`'s
   ground-state energy; it says such an `H` exists, and separately that
   `π/(10α) > 0`.
3. **The "spectral-gap consequence" needs no hypotheses at all.** §4 derives
   `H_alpha_spectral_gap_positive`'s conclusion with its four named open inputs
   removed. What survives is the arithmetic `π/(10√2) − π/(10(φ+1/4)) > 0`.

## And the intended claim is refuted at exactly the two values cited

§5 instantiates `r347` at `α_P = √2` and `α_NP = φ + 1/4`. Both exceed `1/2`, so
both sit inside r347's refuted range: at each, an explicit unit vector has
Rayleigh quotient strictly below `π/(10α)` **and strictly negative**, while
`π/(10α) > 0`.

§6 is the reason this matters rather than being bookkeeping. The anchor
`Cohen2026_GroundStateLambdaHP_Anchor` names `λ_0(H_P) = π/(10√2)` as "Main
Theorem clause (a)", and it is `def _ : Prop := True`. So the anchor and the
refutation of its own content **hold simultaneously** — proved in §6. A vacuous
citation cannot be falsified by refuting what it cites. That is the hazard the
2026-11-27 disclosure identified in general; this is it biting on a specific
claim that this corpus has since refuted.

## What this does NOT say

It does **not** claim P ≠ NP is unproved *because* of this — the corpus already
settles that independently and far more strongly:
`PF/TuringEncoding/AlphaRealizationNoGo.lean` makes `alpha_of_class` opaque and
`VAlphaExplicit`'s own header states "only a proof of P ≠ NP itself could"
discharge the conjecture.

It does **not** add anything to the `KatoRellichInput` verdict, which is the
corpus's own and predates this file: that Prop is **refuted**, not open, and the
repaired form `KatoRellichInputPMap` is discharged by
`KatoRellichInputPMap_proven`. Anything needing the operator should cite the
repaired form. §2 keeps the refuted Prop as a hypothesis only to mirror the
capstone's own shape; §2b states what that hypothesis is worth.

It does **not** rename, reprove or weaken anything upstream, and it withdraws no
theorem. `VAlphaExplicit`'s amendment already states the mathematical verdict;
what is added here is the in-kernel statement of **which hypothesis carries it**,
so the named-gap list cannot be read as two gaps when it is one.

ADDITIVE ONLY.
-/
import PF.Operators.VAlphaExplicit
import PF.VAlphaGroundStateUpperBound_r347
import PF.Operators.KatoRellichDischarge
import PF.TuringEncoding.Cohen2025_PNeqNP_Spectral_NamedAnchors_2026_06_19
import PF.Referee.ODetImpossibility_2026_11_29

namespace PF.Referee.PNPSpectralVariationalInput

open PrincipiaTractalis
open PrincipiaTractalis.Operators
open PrincipiaTractalis.ODetImpossibility
open scoped InnerProductSpace

/-! ## §1 — The named "open" variational input is provable -/

/-- **★ `GroundStateVariationalInput` is not an open problem.** For every
    positive `α` it is provable: its conclusion
    `∃ lam0, lam0 = groundStateValue α ∧ 0 < lam0` does not mention the operator
    `H`, so the symmetry and matrix-coefficient hypotheses are discharged
    without being used, and what remains is `π/(10α) > 0`. -/
theorem groundStateVariationalInput_is_provable {α : ℝ} (hα : 0 < α) :
    GroundStateVariationalInput α := by
  intro _ _ _ _
  refine ⟨groundStateValue α, rfl, ?_⟩
  unfold groundStateValue
  positivity

/-- The same fact as an equivalence, which is the citable form. -/
theorem groundStateVariationalInput_iff_True {α : ℝ} (hα : 0 < α) :
    GroundStateVariationalInput α ↔ True :=
  ⟨fun _ => trivial, fun _ => groundStateVariationalInput_is_provable hα⟩

/-! ## §2 — Hence inert, and the capstone needs only Kato–Rellich

The inertness law is O-DET's; it is cited rather than restated, so that deleting
`PF.Referee.ODetImpossibility_2026_11_29` breaks this file. -/

/-- **The variational input contributes nothing to any conclusion.** Direct
    instance of O-DET's `provable_antecedent_is_inert`. -/
theorem variational_input_is_inert {α : ℝ} (hα : 0 < α) (Q : Prop) :
    (GroundStateVariationalInput α → Q) ↔ Q :=
  provable_antecedent_is_inert (groundStateVariationalInput_is_provable hα) Q

/-- **★ The conditional spectral capstone, re-derived from `KatoRellichInput`
    alone.** `H_alpha_ground_state_eq_pi_10_alpha` lists two named open inputs;
    this is its full conclusion with the variational one deleted. The
    remaining hypothesis is kept to mirror the capstone's shape — but see §2b:
    it is refuted, so this implication is vacuous, not conditional. -/
theorem ground_state_capstone_needs_only_kato_rellich
    {α : ℝ} (hα : 1/2 < α) (hKR : KatoRellichInput α) :
    ∃ (H : EllTwoNat →ₗ[ℂ] EllTwoNat) (lam0 : ℝ),
      (∀ n m : ℕ,
        ⟪H (lp.single 2 n (1 : ℂ)), lp.single 2 m (1 : ℂ)⟫_ℂ =
          ((h_alpha_basis α n m : ℝ) : ℂ)) ∧
      lam0 = groundStateValue α ∧
      0 < lam0 := by
  obtain ⟨H, _, hmat⟩ := hKR hα
  refine ⟨H, groundStateValue α, hmat, rfl, ?_⟩
  unfold groundStateValue
  have : (0 : ℝ) < α := by linarith
  positivity

/-! ## §2b — CORRECTION: the remaining hypothesis is refuted, not open

A provable antecedent is inert, `(A → Q) ↔ Q`. A **refuted** antecedent is
worse: `(A → Q) ↔ True`, for every `Q`. Both of `VAlphaExplicit`'s two named
open inputs land in one of those two cases, so the conditional spectral capstone
has no content at any `α > 1/2`. -/

/-- A refuted antecedent makes its implication vacuous, not conditional. -/
theorem refuted_antecedent_is_vacuous {A : Prop} (hA : ¬ A) (Q : Prop) :
    (A → Q) ↔ True :=
  ⟨fun _ => trivial, fun _ a => absurd a hA⟩

/-- **★ `KatoRellichInput` is refuted, not open.** The corpus's own theorem,
    re-exported so the dependency is real. -/
theorem kato_rellich_input_is_refuted {α : ℝ} (hα : 1/2 < α) :
    ¬ KatoRellichInput α :=
  KatoRellichInput_false hα

/-- **★ Therefore §2's implication is vacuous.** Not "conditional on a real
    gap" — conditioned on a false Prop, hence equivalent to `True` whatever the
    conclusion. -/
theorem kato_rellich_hypothesis_is_vacuous {α : ℝ} (hα : 1/2 < α) (Q : Prop) :
    (KatoRellichInput α → Q) ↔ True :=
  refuted_antecedent_is_vacuous (kato_rellich_input_is_refuted hα) Q

/-- **Both named inputs, side by side at the two canonical α-values.** One
    provable (hence inert), one refuted (hence vacuous). -/
theorem the_two_named_inputs_at_alpha_P :
    GroundStateVariationalInput (Real.sqrt 2)
    ∧ ¬ KatoRellichInput (Real.sqrt 2) := by
  have h : (1 : ℝ)/2 < Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
      rwa [Real.sqrt_one] at this
    linarith
  exact ⟨groundStateVariationalInput_is_provable (by positivity),
         kato_rellich_input_is_refuted h⟩

/-! ## §3 — The conclusion does not link `lam0` to `H`

The statement splits into a conjunction: operator existence on one side, a
positivity fact about `π/(10α)` on the other. Nothing in it says that
`groundStateValue α` is the ground-state energy of that `H`.

No hypothesis at all is needed for the split — not even `α > 0`. -/

theorem capstone_conclusion_splits (α : ℝ) :
    (∃ (H : EllTwoNat →ₗ[ℂ] EllTwoNat) (lam0 : ℝ),
        (∀ n m : ℕ,
          ⟪H (lp.single 2 n (1 : ℂ)), lp.single 2 m (1 : ℂ)⟫_ℂ =
            ((h_alpha_basis α n m : ℝ) : ℂ)) ∧
        lam0 = groundStateValue α ∧
        0 < lam0)
      ↔ ((∃ H : EllTwoNat →ₗ[ℂ] EllTwoNat,
            ∀ n m : ℕ,
              ⟪H (lp.single 2 n (1 : ℂ)), lp.single 2 m (1 : ℂ)⟫_ℂ =
                ((h_alpha_basis α n m : ℝ) : ℂ))
          ∧ 0 < groundStateValue α) := by
  constructor
  · rintro ⟨H, lam0, hmat, rfl, hpos⟩
    exact ⟨⟨H, hmat⟩, hpos⟩
  · rintro ⟨⟨H, hmat⟩, hpos⟩
    exact ⟨H, groundStateValue α, hmat, rfl, hpos⟩

/-! ## §4 — The spectral-gap consequence is unconditional

`H_alpha_spectral_gap_positive` takes four named open inputs — Kato–Rellich and
variational, at each of `√2` and `φ + 1/4`. Here is its conclusion with all four
removed. -/

theorem spectral_gap_consequence_is_unconditional :
    ∃ (lam_P lam_NP : ℝ),
      lam_P = groundStateValue (Real.sqrt 2) ∧
      lam_NP = groundStateValue (phi + 1/4) ∧
      lam_P - lam_NP > 0 :=
  ⟨groundStateValue (Real.sqrt 2), groundStateValue (phi + 1/4), rfl, rfl,
   groundStateValue_gap_positive⟩

/-! ## §5 — `r347` instantiated at the two canonical values -/

theorem alpha_P_exceeds_half : (1 : ℝ)/2 < Real.sqrt 2 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    rwa [Real.sqrt_one] at this
  linarith

theorem alpha_NP_exceeds_half : (1 : ℝ)/2 < phi + 1/4 := by
  have := phi_plus_quarter_gt_sqrt2
  have := alpha_P_exceeds_half
  linarith

/-- **At `α_P = √2` the Ground State Formula is false**: a unit vector has
    Rayleigh quotient strictly below `π/(10√2)` and strictly negative, while
    `π/(10√2) > 0`. -/
theorem ground_state_formula_refuted_at_alpha_P :
    VAlphaGroundStateUpperBound.twoStateRayleigh (Real.sqrt 2)
        < groundStateValue (Real.sqrt 2)
    ∧ VAlphaGroundStateUpperBound.twoStateRayleigh (Real.sqrt 2) < 0
    ∧ 0 < groundStateValue (Real.sqrt 2) :=
  let h := VAlphaGroundStateUpperBound.ground_state_formula_refuted alpha_P_exceeds_half
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- The same at `α_NP = φ + 1/4`. -/
theorem ground_state_formula_refuted_at_alpha_NP :
    VAlphaGroundStateUpperBound.twoStateRayleigh (phi + 1/4)
        < groundStateValue (phi + 1/4)
    ∧ VAlphaGroundStateUpperBound.twoStateRayleigh (phi + 1/4) < 0
    ∧ 0 < groundStateValue (phi + 1/4) :=
  let h := VAlphaGroundStateUpperBound.ground_state_formula_refuted alpha_NP_exceeds_half
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## §6 — A vacuous anchor survives the refutation of its own content

`Cohen2026_GroundStateLambdaHP_Anchor`'s docstring names "Main Theorem clause
(a): `λ_0(H_P) = π/(10√2)`" — the value §5 refutes. The anchor is
`def _ : Prop := True`, so it and the refutation hold at the same time. That is
the hazard: refuting the cited claim does not disturb the citation.

`groundStateLambdaHP_anchor_iff_True` prints an EMPTY axiom bar, and here that
is the finding rather than a footnote: the anchor's statement mentions no real
number because the anchor *is* `True`. Compare §1, whose equivalence carries the
three axioms because `GroundStateVariationalInput` really is about `ℝ` and
operators — it is provable, but it is not `True` by definition. -/

open PF.TuringEncoding.Cohen2025_PNeqNP_Spectral_NamedAnchors_2026_06_19

theorem groundStateLambdaHP_anchor_iff_True :
    Cohen2026_GroundStateLambdaHP_Anchor ↔ True :=
  ⟨fun _ => trivial, fun _ => trivial⟩

/-- **★ The anchor and the refutation of what it names both hold.** -/
theorem anchor_survives_refutation_of_its_own_content :
    Cohen2026_GroundStateLambdaHP_Anchor
    ∧ VAlphaGroundStateUpperBound.twoStateRayleigh (Real.sqrt 2)
        < groundStateValue (Real.sqrt 2) :=
  ⟨trivial, ground_state_formula_refuted_at_alpha_P.1⟩

/-! ## §7 — One citable statement -/

theorem pnp_spectral_variational_input_status {α : ℝ} (hα : 1/2 < α) :
    (GroundStateVariationalInput α ↔ True)
    ∧ ((GroundStateVariationalInput α → False) ↔ False)
    ∧ (∃ lam_P lam_NP : ℝ,
        lam_P = groundStateValue (Real.sqrt 2) ∧
        lam_NP = groundStateValue (phi + 1/4) ∧
        lam_P - lam_NP > 0)
    ∧ (VAlphaGroundStateUpperBound.twoStateRayleigh (Real.sqrt 2)
        < groundStateValue (Real.sqrt 2)) :=
  have hα0 : (0 : ℝ) < α := by linarith
  ⟨groundStateVariationalInput_iff_True hα0,
   variational_input_is_inert hα0 False,
   spectral_gap_consequence_is_unconditional,
   ground_state_formula_refuted_at_alpha_P.1⟩

#print axioms groundStateVariationalInput_is_provable
#print axioms groundStateVariationalInput_iff_True
#print axioms variational_input_is_inert
#print axioms ground_state_capstone_needs_only_kato_rellich
#print axioms refuted_antecedent_is_vacuous
#print axioms kato_rellich_input_is_refuted
#print axioms kato_rellich_hypothesis_is_vacuous
#print axioms the_two_named_inputs_at_alpha_P
#print axioms capstone_conclusion_splits
#print axioms spectral_gap_consequence_is_unconditional
#print axioms alpha_P_exceeds_half
#print axioms alpha_NP_exceeds_half
#print axioms ground_state_formula_refuted_at_alpha_P
#print axioms ground_state_formula_refuted_at_alpha_NP
#print axioms groundStateLambdaHP_anchor_iff_True
#print axioms anchor_survives_refutation_of_its_own_content
#print axioms pnp_spectral_variational_input_status

end PF.Referee.PNPSpectralVariationalInput
