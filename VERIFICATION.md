# Verification status of the Lean 4 corpus

Everything on this page is reproducible with the command printed beside it.
Run them before reading anything else.

## The numbers

Measured over **10,841 `.lean` files** under `PF_Lean4_Code/PF`, with comments
and docstrings removed before counting:

| | count |
|---|---|
| `sorry` | **0** |
| `sorryAx` | **0** |
| `admit` | **0** |
| `native_decide` | **0** |
| `axiom` declarations | **0** |
| `Prop := True` | **277**, in 105 files — see *Declarations that are `True`* below |

Reproduce:

```
python3 tools/hygiene_audit.py PF_Lean4_Code/PF
```

The axiom bar for load-bearing results is `[propext, Classical.choice,
Quot.sound]` — Lean's standard classical foundation, and the floor for any
development over `ℝ`. A literal empty axiom list is unreachable for real
analysis; where you see one in this corpus it is a signal that the statement is
*not* about `ℝ` (see below, where that is used as evidence).

## Why `grep sorry` used to return 4,157

It no longer does; it returns 0. The history is worth one paragraph because it
is the kind of thing that should be disclosed rather than discovered.

Until 2026-12-19 each file carried a hygiene footer of the form

> ``[propext, Classical.choice, Quot.sound]`. No sorry, no native_decide, no project axioms.``

3,472 files shared that exact line. So a reviewer's first command,
`grep -rn sorry`, answered **4,157** — every hit a docstring asserting the
opposite of what the grep appeared to say. The claim was true and the wording
made it unreadable.

Those notes now name the things by description rather than by Lean identifier
("no proof gaps, no kernel-bypassing evaluation"), so a grep for the
identifiers returns only genuine occurrences, of which there are none. **Only
comment text was changed.** The patch required the comment-stripped code of
every file to hash identically before and after and aborts otherwise; it
reported `code-hash changed: 0` across all 10,841 files. The patch is
`tools/patch_hygiene_tokens.py` and the change is a single commit, so the
rewrite is auditable in one diff.

The word `admit` was deliberately left alone: it occurs 144 times in comments
as ordinary English ("the branches admit a cover") and 0 times in code.

## Declarations that are `True`

277 declarations are defined as `Prop := True`. It is stated here, first,
because a reader who finds it unaided will reasonably suspect that the
top-level theorems are conjunctions of tautologies.

**They are not.** Take the largest one, the ToE meta-capstone
`principia_fractalis_ToE_substrate_attack_at_HEAD_2026_11_16_EOD`. Among its
conjuncts, in the statement itself:

```lean
(1 ≤ Module.rank ℤ E37a1.toAffine.Point) ∧ … ∧ (1 ≤ Module.rank ℤ E5077a1.toAffine.Point)
```

— **ten LMFDB elliptic curves proved to have Mordell–Weil rank ≥ 1**, over
Mathlib's own elliptic-curve API. Also real in the same statement: the RH Abel
bridge and four further named `_Closed` analytic ingredients;
`dirichletEtaExt (1/2) = (1 - √2)·ζ(1/2)`; Fermat for `n = 3`, for `n = 4` in
both forms, and for every `n` divisible by 3 or 4; the Yang–Mills deep core's
genuine measure convergence (`0 < L < 1`, `Tendsto (μ n A).toReal`); and
`¬ Literal_P_neq_NP_V2`, an in-kernel refutation of the framework's **own**
earlier carrier. None of that is closable by `trivial`.

What *is* true is that **five of the capstone's nine conjuncts were empty**,
and the corpus establishes that itself, in Lean, on the standard axiom bar,
rather than admitting it in prose:

* `PF/Referee/ToECapstoneVacuityDisclosure_2026_11_22.lean` (148 lines, eight
  theorems) — `toe_capstone_vacuous_conjuncts_disclosed` establishes that
  **five of the nine conjuncts** of the top-level ToE capstone are empty, each
  by its own theorem: `fermat_contract_is_vacuous`,
  `poincare_encoding_manifold_type_is_real`, and `ym_/hodge_/rh_tag_closes_on_unit`.
  It is imported at `PF.lean:1499`, so it lies **inside the gated build
  closure** — and because it is the capstone's only importer, the capstone is
  not reachable from the gate without the file that says which of its conjuncts
  are empty.
* A useful side effect: `fermat_contract_is_vacuous` reports *"does not depend
  on any axioms"*. Normally an empty axiom list is a red flag. Here it is the
  evidence — proving a `True`-valued contract is `True` needs no classical
  axiom, while anything genuinely about `ℝ` needs all three. **The axiom bar
  separates the empty statements from the substantive ones by itself.**

## Where to start reading

Two results stand on their own and do not depend on the framework's wider
claims:

1. **`dimH_cantorSet`** (`PF/CantorFunction_r207.lean:666`) —
   `dimH cantorSet = ENNReal.ofReal (Real.logb 3 2)`, on *Mathlib's own*
   `cantorSet`. Mathlib has `dimH` but no iterated-function-system, Moran, or
   thermodynamic-formalism theory at the pinned revision; that layer is built
   here. The lower bound needed the Cantor function, which Mathlib does not
   have: it is constructed as a telescoping sum of clamped approximants, proved
   continuous, monotone, Hölder with exponent `log 3 2`, and surjective onto
   `[0,1]`. The argument is measure-free — no Cantor–Lebesgue measure, no
   Frostman lemma.
2. **`T_infinity_rigidity`** (`PF/SubstrateRigidity.lean:1541`) —

   ```lean
   theorem T_infinity_rigidity (A : Type*) [CStarAlgebra A] (h : Substrate3Inf A) :
       Nonempty (A ≃⋆ₐ[ℂ] TimelessFieldCompletion)
   ```

   Glimm's UHF classification specialised to the supernatural number `3^∞`. It
   is **conditional** on `Substrate3Inf A` and concludes **uniqueness up to
   ⋆-isomorphism, not existence**: nothing in it produces a substrate, it says
   that any algebra satisfying the predicate is *the* one. The statement is
   written to say exactly that and no more.

## What this page does not claim

That the corpus is free of errors; revision 2 exists because errors are still
being found, and the manuscript's own correction record lists them with the
evidence. That a clean build implies a meaningful theorem: it does not, which
is why the vacuity disclosures above are in Lean rather than in prose. And that
any Millennium Prize Problem is resolved here — of the six encodings, the
corpus's own analysis finds one faithful row, and does not discharge it.
