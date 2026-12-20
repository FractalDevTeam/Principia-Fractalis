/-
Copyright (c) 2026 Pablo Cohen. All rights reserved.
Released under Apache 2.0 license.

# The sheaf condition on the fractal site

`TernaryFractalSite_2026_11_29` carried out items (1) and (2) of
`appendix_grothendieck.tex`'s own four-item work order: `C_FRO` as a category,
and a Grothendieck topology in which the base-3 subdivision families are
covering sieves. This file is the next honest step: an actual **sheaf**.

**THE RESULT.** The presheaf of *coherent weight assignments* is a sheaf for the
base-3 subdivision cover (`isSheafFor_subdivision`, mathlib's
`Presieve.IsSheafFor`). Sections over `w` are the real-valued assignments on the
subtree below `w` that satisfy the appendix's coherence condition at `Psi = 1`,
i.e. exact additivity across subdivision.

**WHY IT IS A SHEAF, AND WHAT DOES THE WORK.** The two halves of the sheaf
condition come from two different places, and separating them is the point:

* *Gluing* is free. Any family of child sections glues, because the three
  children of `w` are **disjoint** -- no object refines two of them -- so the
  compatibility hypothesis carries no information. `glue` builds the
  amalgamation for an arbitrary family; the `Compatible` hypothesis is never
  used, and that is recorded in `isSheafFor_subdivision_of_any_family`.
* *Uniqueness* is exactly **additivity**. A section's value at the root `w` is
  not free: coherence forces it to be the sum of the three child values. This is
  the whole content.

And the converse is proved, not asserted: drop the coherence condition and the
sheaf property **fails**. `not_isSheafFor_allPresheaf` exhibits two distinct
amalgamations of the *same* family for the presheaf of all functions -- they
differ only at the root, precisely the value additivity would have pinned. So
the appendix's coherence condition is not decoration; it is the sheaf axiom for
this site.

**SCOPE -- what this is NOT.**

* This is `IsSheafFor` for the **subdivision presieve**, not `IsSheaf` for the
  whole topology `fractalTopology`. mathlib's `isSheafFor_iff_generate` moves
  between a presieve and the sieve it generates, but a full `IsSheaf J` would
  require every refinement-dense sieve, which is not proved here.
* Nothing here says `T_infinity` is a topos, and nothing identifies `A_k` with a
  sheaf category -- items (3) and (4) of the appendix's order remain untouched.
* The appendix's assertion that "consciousness is a sheaf" is about `ch_2`. What
  is proved here is a sheaf of **weights**. That is the structure the
  `3^(-k)`-weighted churn lives in, not the churn observable itself.

No proof gaps, no kernel-bypassing evaluation, no project axioms.
-/
import PF.Grothendieck.TernaryFractalSite_2026_11_29
import Mathlib.CategoryTheory.Sites.IsSheafFor

namespace PrincipiaTractalis.FractalSite

open CategoryTheory Opposite

namespace TWord

/-! ## 1. Coherent assignments, indexed by the relative path -/

/-- A **coherent weight assignment**, indexed by the path *below* a base object:
`val t` is the weight at the refinement reached from the base by the digits `t`,
and `additive` is the appendix's coherence condition at `Psi = 1`. Indexing
relatively rather than absolutely makes the type the same at every object, so
restriction is reindexing. -/
structure Coh where
  /-- The weight at relative path `t`. -/
  val : List (Fin 3) → ℝ
  /-- Exact additivity across one base-3 subdivision. -/
  additive : ∀ t : List (Fin 3), val t = ∑ i : Fin 3, val (t ++ [i])

theorem Coh.ext' {s t : Coh} (h : s.val = t.val) : s = t := by
  cases s; cases t; cases h; rfl

/-- Restriction is reindexing by a relative path. -/
def Coh.shift (r : List (Fin 3)) (s : Coh) : Coh where
  val t := s.val (r ++ t)
  additive t := by
    have h := s.additive (r ++ t)
    simpa [List.append_assoc] using h

@[simp] theorem Coh.shift_val (r : List (Fin 3)) (s : Coh) (t : List (Fin 3)) :
    (Coh.shift r s).val t = s.val (r ++ t) := rfl

@[simp] theorem Coh.shift_nil (s : Coh) : Coh.shift [] s = s := by
  apply Coh.ext'; funext t; simp

theorem Coh.shift_shift (r r' : List (Fin 3)) (s : Coh) :
    Coh.shift r' (Coh.shift r s) = Coh.shift (r ++ r') s := by
  apply Coh.ext'; funext t; simp [List.append_assoc]

/-- The substrate weight `3 ^ (-k)` as a coherent assignment. `Coh` is therefore
nonempty and the sheaf statement below is not about an empty type. -/
noncomputable def cohUniform : Coh where
  val t := (3 : ℝ) ^ (-(t.length : ℤ))
  additive := by
    intro t
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    have hch : ∀ i : Fin 3,
        (3 : ℝ) ^ (-(((t ++ [i]).length : ℕ) : ℤ)) = (3 : ℝ) ^ (-((t.length : ℤ) + 1)) := by
      intro i
      have : (((t ++ [i]).length : ℕ) : ℤ) = (t.length : ℤ) + 1 := by simp
      rw [this]
    rw [Finset.sum_congr rfl (fun i _ => hch i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp : (3 : ℝ) ^ (-((t.length : ℤ) + 1)) * 3 = (3 : ℝ) ^ (-(t.length : ℤ)) := by
      have hk : (-(t.length : ℤ)) = -((t.length : ℤ) + 1) + 1 := by ring
      rw [hk, zpow_add₀ h3, zpow_one]
    rw [← hexp]
    push_cast
    ring

/-! ## 2. The relative path of a refinement -/

private theorem drop_len_append (l t : List (Fin 3)) : (l ++ t).drop l.length = t := by
  induction l with
  | nil => simp
  | cons a l _ => simp

/-- The canonical relative path from `w` down to a refinement `u`. Canonical, so
it can be used to define a functor without choosing a witness from a proof. -/
def rel (u w : TWord) : List (Fin 3) := u.digits.drop w.len

theorem digits_eq_append_rel {u w : TWord} (h : u ≤ w) :
    u.digits = w.digits ++ rel u w := by
  obtain ⟨t, ht⟩ := h
  rw [rel, len, ht, drop_len_append]

@[simp] theorem rel_self (w : TWord) : rel w w = [] := by
  simp [rel, len]

@[simp] theorem rel_child (w : TWord) (i : Fin 3) : rel (w.child i) w = [i] := by
  simp [rel, len, child]

theorem rel_trans {v u w : TWord} (hvu : v ≤ u) (huw : u ≤ w) :
    rel v w = rel u w ++ rel v u := by
  have h1 : v.digits = u.digits ++ rel v u := digits_eq_append_rel hvu
  have h2 : u.digits = w.digits ++ rel u w := digits_eq_append_rel huw
  have h3 : v.digits = w.digits ++ rel v w := digits_eq_append_rel (le_trans hvu huw)
  have hcat : w.digits ++ rel v w = w.digits ++ (rel u w ++ rel v u) := by
    rw [← h3, h1, h2, List.append_assoc]
  exact List.append_cancel_left hcat

/-! ## 3. The presheaf of coherent assignments -/

/-- **The presheaf of coherent weight assignments** on `C_FRO`. Restriction along
a refinement is reindexing by its relative path; functoriality is exactly
`rel_trans` plus associativity of `++`. -/
def cohPresheaf : TWordᵒᵖ ⥤ Type where
  obj _ := Coh
  map {A B} g s := Coh.shift (rel B.unop A.unop) s
  map_id A := by funext s; simp
  map_comp {A B C} g h := by
    funext s
    have hBA : B.unop ≤ A.unop := leOfHom g.unop
    have hCB : C.unop ≤ B.unop := leOfHom h.unop
    show Coh.shift (rel C.unop A.unop) s
        = Coh.shift (rel C.unop B.unop) (Coh.shift (rel B.unop A.unop) s)
    rw [Coh.shift_shift, rel_trans hCB hBA]

@[simp] theorem cohPresheaf_obj (A : TWordᵒᵖ) : cohPresheaf.obj A = Coh := rfl

theorem cohPresheaf_map_apply {u w : TWord} (f : u ⟶ w) (s : Coh) :
    cohPresheaf.map f.op s = Coh.shift (rel u w) s := rfl

/-! ## 4. Gluing: free, because the children are disjoint -/

/-- **Glue three coherent assignments into one.** Below the root the `i`-th
branch is `f i`; at the root the value is *forced* to be the sum. No
compatibility hypothesis is needed, because no object refines two children. -/
def glue (f : Fin 3 → Coh) : Coh where
  val := fun t => match t with
    | [] => ∑ i : Fin 3, (f i).val []
    | i :: u => (f i).val u
  additive := by
    intro t
    cases t with
    | nil => simp
    | cons i u => simpa using (f i).additive u

@[simp] theorem glue_nil (f : Fin 3 → Coh) :
    (glue f).val [] = ∑ i : Fin 3, (f i).val [] := rfl

@[simp] theorem glue_cons (f : Fin 3 → Coh) (i : Fin 3) (u : List (Fin 3)) :
    (glue f).val (i :: u) = (f i).val u := rfl

@[simp] theorem shift_single_glue (f : Fin 3 → Coh) (i : Fin 3) :
    Coh.shift [i] (glue f) = f i := by
  apply Coh.ext'; funext u; simp

/-- **Uniqueness, and additivity is what gives it.** A coherent assignment whose
three single-digit restrictions are prescribed is completely determined: below
the root by the prescription, and *at* the root by additivity. -/
theorem eq_glue_of_shift_eq {t : Coh} {f : Fin 3 → Coh}
    (h : ∀ i : Fin 3, Coh.shift [i] t = f i) : t = glue f := by
  apply Coh.ext'
  funext u
  cases u with
  | nil =>
      have hroot := t.additive []
      simp only [List.nil_append] at hroot
      rw [hroot, glue_nil]
      refine Finset.sum_congr rfl ?_
      intro i _
      have := congrArg Coh.val (h i)
      have hv : t.val ([i] ++ []) = (f i).val [] := by
        rw [← Coh.shift_val [i] t []]; rw [this]
      simpa using hv
  | cons i u =>
      have := congrArg Coh.val (h i)
      have hv : t.val ([i] ++ u) = (f i).val u := by
        rw [← Coh.shift_val [i] t u]; rw [this]
      simpa using hv

/-! ## 5. The sheaf condition -/

/-- The three child sections carried by a family of elements. -/
noncomputable def childElems {w : TWord}
    (x : Presieve.FamilyOfElements cohPresheaf (subdivision w)) : Fin 3 → Coh :=
  fun i => x (homOfLE (child_le w i)) ⟨i, rfl⟩

/-- **THE SHEAF CONDITION, and it holds for an ARBITRARY family.** The
`Compatible` hypothesis of `IsSheafFor` is not used: the three children of `w`
admit no common refinement, so compatibility is vacuous and the whole content is
the forced root value. Stated separately from `isSheafFor_subdivision` so that
this is visible rather than buried. -/
theorem isSheafFor_subdivision_of_any_family (w : TWord)
    (x : Presieve.FamilyOfElements cohPresheaf (subdivision w)) :
    ∃! t : Coh, x.IsAmalgamation t := by
  refine ⟨glue (childElems x), ?_, ?_⟩
  · intro Y f hf
    obtain ⟨j, hj⟩ := hf
    subst hj
    have hfe : f = homOfLE (child_le w j) := Subsingleton.elim _ _
    subst hfe
    show Coh.shift (rel (w.child j) w) (glue (childElems x)) = _
    rw [rel_child, shift_single_glue]
    rfl
  · intro y hy
    refine (eq_glue_of_shift_eq ?_)
    intro i
    have := hy (homOfLE (child_le w i)) ⟨i, rfl⟩
    rw [cohPresheaf_map_apply, rel_child] at this
    exact this

/-- **The presheaf of coherent weight assignments is a sheaf for the base-3
subdivision cover.** -/
theorem isSheafFor_subdivision (w : TWord) :
    Presieve.IsSheafFor cohPresheaf (subdivision w) :=
  fun x _ => isSheafFor_subdivision_of_any_family w x

/-- The same statement for the covering **sieve** generated by the subdivision
family -- the sieve that `subdivision_mem` places in `fractalTopology`. -/
theorem isSheafFor_generate_subdivision (w : TWord) :
    Presieve.IsSheafFor cohPresheaf (Sieve.generate (subdivision w)).arrows :=
  (Presieve.isSheafFor_iff_generate (subdivision w)).1 (isSheafFor_subdivision w)

/-! ## 6. Drop coherence and it is NOT a sheaf -/

/-- The presheaf of **all** real-valued assignments, with the same restriction.
Identical to `cohPresheaf` except that the coherence condition is gone. -/
def allPresheaf : TWordᵒᵖ ⥤ Type where
  obj _ := List (Fin 3) → ℝ
  map {A B} g s := fun t => s (rel B.unop A.unop ++ t)
  map_id A := by funext s; funext t; simp
  map_comp {A B C} g h := by
    funext s; funext t
    have hBA : B.unop ≤ A.unop := leOfHom g.unop
    have hCB : C.unop ≤ B.unop := leOfHom h.unop
    show s (rel C.unop A.unop ++ t) = s (rel B.unop A.unop ++ (rel C.unop B.unop ++ t))
    rw [rel_trans hCB hBA, List.append_assoc]

/-- **Without additivity the sheaf property fails.** For the zero family, both
the zero assignment and the root-indicator are amalgamations: they agree
everywhere below the root and differ exactly at the root -- the one value
additivity would have forced. So the appendix's coherence condition is the sheaf
  axiom for this site, not decoration. -/
theorem not_isSheafFor_allPresheaf (w : TWord) :
    ¬ Presieve.IsSheafFor allPresheaf (subdivision w) := by
  intro hsheaf
  set x : Presieve.FamilyOfElements allPresheaf (subdivision w) :=
    fun _ _ _ => (fun _ => (0 : ℝ)) with hx
  have hcompat : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    funext t
    rfl
  obtain ⟨t, _, huniq⟩ := hsheaf x hcompat
  -- the zero assignment amalgamates
  have hzero : x.IsAmalgamation (fun _ => (0 : ℝ)) := by
    intro Y f hf
    funext u
    rfl
  -- so does the root indicator
  have hind : x.IsAmalgamation (fun u => if u = ([] : List (Fin 3)) then (1 : ℝ) else 0) := by
    intro Y f hf
    obtain ⟨j, hj⟩ := hf
    subst hj
    funext u
    show (if (rel (w.child j) w ++ u) = ([] : List (Fin 3)) then (1 : ℝ) else 0) = 0
    rw [rel_child]
    simp
  -- both amalgamate, and uniqueness says each EQUALS `t`, so they are equal to
  -- each other -- but they differ at the root
  have h1 := huniq _ hzero
  have h2 := huniq _ hind
  have hEq : (fun _ => (0 : ℝ)) = (fun u => if u = ([] : List (Fin 3)) then (1 : ℝ) else 0) :=
    h1.trans h2.symm
  have hbad := congrFun hEq ([] : List (Fin 3))
  simp at hbad

/-! ### Non-triviality: sections are not a one-point type -/

/-- The zero assignment is coherent. -/
def cohZero : Coh where
  val := fun _ => 0
  additive := by intro t; simp

/-- **Sections are not a singleton.** The zero assignment and the substrate
weight are both coherent and differ, so the uniqueness clause of
`isSheafFor_subdivision` is a real constraint and not a remark about a one-point
type -- the way to make a sheaf statement vacuous. -/
theorem cohUniform_ne_cohZero : cohUniform ≠ cohZero := by
  intro h
  have hval := congrArg (fun s => Coh.val s []) h
  simp [cohUniform, cohZero] at hval

/-- A concrete instance of the gluing, and a check on the formula: cutting the
substrate weight into its three branch restrictions and gluing them back
recovers it exactly. Note the restrictions are NOT the original -- each carries
an extra factor `1/3` -- so the root value really is being reconstructed by the
sum. -/
theorem glue_shift_cohUniform :
    glue (fun i => Coh.shift [i] cohUniform) = cohUniform :=
  (eq_glue_of_shift_eq (fun _ => rfl)).symm

/-- The branch restrictions genuinely differ from the section they came from:
`shift [i]` scales the substrate weight by `1/3`. Without this the previous
theorem could be read as gluing a section to itself. -/
theorem shift_cohUniform_ne (i : Fin 3) : Coh.shift [i] cohUniform ≠ cohUniform := by
  intro h
  have hval := congrArg (fun s => Coh.val s []) h
  simp [Coh.shift, cohUniform] at hval

/-! ## 7. What this file establishes, assembled -/

/-- **The sheaf condition on the fractal site, with both directions.** The
coherent-weight presheaf is a sheaf for the base-3 subdivision cover; dropping
coherence breaks it; and the substrate weight `3 ^ (-k)` is an actual section, so
none of this is about an empty type.

NOT claimed: `IsSheaf` for the whole of `fractalTopology`; any identification of
`A_k` with a sheaf category; that `T_infinity` is a topos; or anything about the
churn observable as opposed to its weight. -/
theorem sheaf_condition_established (w : TWord) :
    Presieve.IsSheafFor cohPresheaf (subdivision w)
      ∧ Presieve.IsSheafFor cohPresheaf (Sieve.generate (subdivision w)).arrows
      ∧ ¬ Presieve.IsSheafFor allPresheaf (subdivision w)
      ∧ (∀ t : List (Fin 3), cohUniform.val t = (3 : ℝ) ^ (-(t.length : ℤ))) :=
  ⟨isSheafFor_subdivision w, isSheafFor_generate_subdivision w,
   not_isSheafFor_allPresheaf w, fun _ => rfl⟩

end TWord

end PrincipiaTractalis.FractalSite

/-! ## Verification -/
#print axioms PrincipiaTractalis.FractalSite.TWord.cohPresheaf
#print axioms PrincipiaTractalis.FractalSite.TWord.isSheafFor_subdivision_of_any_family
#print axioms PrincipiaTractalis.FractalSite.TWord.isSheafFor_subdivision
#print axioms PrincipiaTractalis.FractalSite.TWord.isSheafFor_generate_subdivision
#print axioms PrincipiaTractalis.FractalSite.TWord.not_isSheafFor_allPresheaf
#print axioms PrincipiaTractalis.FractalSite.TWord.eq_glue_of_shift_eq
#print axioms PrincipiaTractalis.FractalSite.TWord.cohUniform
#print axioms PrincipiaTractalis.FractalSite.TWord.sheaf_condition_established
#print axioms PrincipiaTractalis.FractalSite.TWord.cohUniform_ne_cohZero
#print axioms PrincipiaTractalis.FractalSite.TWord.glue_shift_cohUniform
#print axioms PrincipiaTractalis.FractalSite.TWord.shift_cohUniform_ne
