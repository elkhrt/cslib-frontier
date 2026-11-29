/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Formula.NodeCount
public import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Multilinear polynomials, syntactic multilinear formulas and circuits, and complexity classes

This module defines multilinear polynomials supported on a finite variable set
(`Cslib.Circuits.Arithmetic.IsMultilinearOn`), syntactic multilinearity for binary arithmetic
formulas (`Cslib.Circuits.Formula.IsSyntacticMultilinear`), straight-line programs
(`Cslib.Circuits.Program.IsSyntacticMultilinear`), and circuits
(`Cslib.Circuits.Circuit.IsSyntacticMultilinear`), and the complexity classes
`MultilinearFormulaPoly`, `MultilinearNC1`, and `MultilinearNC2`.

## Main definitions

* `Cslib.Circuits.Arithmetic.multilinearMonomial`: indicator exponent vector of a finite set of
  variables.
* `Cslib.Circuits.Arithmetic.IsMultilinearOn`: multilinear polynomials supported on a finite set
  of variables.
* `Cslib.Circuits.Arithmetic.partialEvalX`: scalar substitution on variables outside a set `X`.
* `Cslib.Circuits.Formula.arithPoly`, `Cslib.Circuits.Formula.varSet`,
  `Cslib.Circuits.Formula.IsSyntacticMultilinear`: formal polynomial, syntactic variable set, and
  syntactic multilinearity of binary arithmetic formulas.
* `Cslib.Circuits.Program.wireVarSet`, `Cslib.Circuits.Program.IsSyntacticMultilinear`,
  `Cslib.Circuits.Circuit.IsSyntacticMultilinear`: syntactic multilinearity of arithmetic
  programs and circuits.
* `Cslib.Circuits.Arithmetic.MultilinearFormulaPoly`,
  `Cslib.Circuits.Arithmetic.MultilinearNC1`,
  `Cslib.Circuits.Arithmetic.MultilinearNC2`: multilinear formula and low-depth multilinear
  circuit classes.

## Main results

* `Cslib.Circuits.Arithmetic.coeff_mul_multilinearMonomial`: coefficient factorization for
  products of variable-disjoint multilinear polynomials.
* `Cslib.Circuits.Formula.IsSyntacticMultilinear.isMultilinearOn`: syntactically multilinear
  formulas compute multilinear polynomials supported on their syntactic variable set.
* `Cslib.Circuits.Circuit.IsSyntacticMultilinear.toFormula`: unfolding a syntactically
  multilinear circuit yields a syntactically multilinear formula of node count at most
  `2 * 2 ^ C.depth`.
* `Cslib.Circuits.Arithmetic.multilinearNC1_subset_multilinearFormulaPoly`,
  `Cslib.Circuits.Arithmetic.multilinearNC1_subset_multilinearNC2`: complexity-class inclusions.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Filter

universe u

/-! ### Multilinear monomials and polynomials supported on a variable set -/

section MultilinearPoly

variable {σ : Type*} {K : Type u}

/-- The indicator exponent vector of a finite set `S` of variables: exponent `1` on every variable
in `S` and `0` elsewhere. -/
noncomputable def multilinearMonomial [DecidableEq σ] (S : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

/-- The exponent of `x` in `multilinearMonomial S` is `1` if `x ∈ S` and `0` otherwise. -/
@[simp] theorem multilinearMonomial_apply [DecidableEq σ] (S : Finset σ) (x : σ) :
    multilinearMonomial S x = if x ∈ S then 1 else 0 := by
  simp only [multilinearMonomial, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]
  by_cases hx : x ∈ S
  · have hfilter : S.filter (fun i => i = x) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hx, rfl⟩⟩
    simp [hx, hfilter]
  · have hfilter : S.filter (fun i => i = x) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hy rfl
      exact hx hy
    simp [hx, hfilter]

/-- The support of `multilinearMonomial S` is `S`. -/
@[simp] theorem support_multilinearMonomial [DecidableEq σ] (S : Finset σ) :
    (multilinearMonomial S).support = S := by
  ext x
  simp

/-- `multilinearMonomial` sends the empty set to `0`. -/
@[simp] theorem multilinearMonomial_empty [DecidableEq σ] :
    multilinearMonomial (∅ : Finset σ) = 0 := by
  simp [multilinearMonomial]

/-- `multilinearMonomial` is injective on finite sets of variables. -/
theorem multilinearMonomial_injective [DecidableEq σ] :
    Function.Injective (multilinearMonomial (σ := σ)) := by
  intro S T h
  have := congrArg Finsupp.support h
  simpa using this

/-- On disjoint variable sets, `multilinearMonomial` converts union into addition. -/
theorem multilinearMonomial_union [DecidableEq σ] {S T : Finset σ} (h : Disjoint S T) :
    multilinearMonomial (S ∪ T) = multilinearMonomial S + multilinearMonomial T := by
  ext x
  by_cases hxS : x ∈ S
  · have hxT : x ∉ T := Finset.disjoint_left.mp h hxS
    simp [hxS, hxT]
  · by_cases hxT : x ∈ T <;> simp [hxS, hxT]

/-- A polynomial `f` is *multilinear on `V`* when every monomial in its support has exponent at
most `1` in every variable and uses only variables in `V`. -/
def IsMultilinearOn [CommSemiring K] (V : Finset σ) (f : MvPolynomial σ K) : Prop :=
  ∀ m ∈ f.support, (∀ x, m x ≤ 1) ∧ m.support ⊆ V

section BasicProps

variable [CommSemiring K]

/-- The zero polynomial is multilinear on every variable set. -/
theorem isMultilinearOn_zero (V : Finset σ) : IsMultilinearOn V (0 : MvPolynomial σ K) := by
  intro m hm
  simp at hm

/-- Every constant polynomial is multilinear on every variable set. -/
theorem isMultilinearOn_C (V : Finset σ) (c : K) : IsMultilinearOn V (C c : MvPolynomial σ K) := by
  classical
  intro m hm
  have hm0 : m = 0 := by
    by_contra h
    rw [mem_support_iff, coeff_C, ite_eq_right (Ne.symm h)] at hm
    exact hm rfl
  subst hm0
  simp

/-- The constant polynomial `1` is multilinear on every variable set. -/
theorem isMultilinearOn_one (V : Finset σ) : IsMultilinearOn V (1 : MvPolynomial σ K) := by
  simpa only [map_one] using isMultilinearOn_C (K := K) V 1

/-- A variable `X i` is multilinear on any set containing `i`. -/
theorem isMultilinearOn_X {V : Finset σ} {i : σ} (hi : i ∈ V) :
    IsMultilinearOn V (X i : MvPolynomial σ K) := by
  classical
  intro m hm
  have hmeq : m = Finsupp.single i 1 := by
    by_contra h
    rw [mem_support_iff, coeff_X, ite_eq_right (Ne.symm h)] at hm
    exact hm rfl
  subst hmeq
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : i = x <;> simp [hx]
  · intro x hx
    have hxi : x = i := by
      simpa using hx
    exact hxi ▸ hi

/-- Multilinearity on `V` is monotone in `V`. -/
theorem IsMultilinearOn.mono {V W : Finset σ} {f : MvPolynomial σ K} (hVW : V ⊆ W)
    (hf : IsMultilinearOn V f) : IsMultilinearOn W f := fun m hm =>
  ⟨(hf m hm).1, (hf m hm).2.trans hVW⟩

/-- Multilinear polynomials on `V` are closed under addition. -/
theorem IsMultilinearOn.add {V : Finset σ} {f g : MvPolynomial σ K}
    (hf : IsMultilinearOn V f) (hg : IsMultilinearOn V g) : IsMultilinearOn V (f + g) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

/-- Multilinear polynomials on `V` are closed under scalar multiplication. -/
theorem IsMultilinearOn.smul {V : Finset σ} {f : MvPolynomial σ K} (c : K)
    (hf : IsMultilinearOn V f) : IsMultilinearOn V (c • f) := by
  intro m hm
  exact hf m (MvPolynomial.support_smul hm)

/-- Multilinear polynomials on `V` are closed under finite sums. -/
theorem IsMultilinearOn.sum {ι : Type*} {V : Finset σ} {s : Finset ι}
    {f : ι → MvPolynomial σ K} (hf : ∀ i ∈ s, IsMultilinearOn V (f i)) :
    IsMultilinearOn V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultilinearOn_zero (K := K) V
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The product of multilinear polynomials on disjoint variable sets is multilinear on their
union. -/
theorem IsMultilinearOn.mul [DecidableEq σ] {V W : Finset σ} {f g : MvPolynomial σ K}
    (hf : IsMultilinearOn V f) (hg : IsMultilinearOn W g) (hVW : Disjoint V W) :
    IsMultilinearOn (V ∪ W) (f * g) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hf m₁ hm₁
  have h2 := hg m₂ hm₂
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx₁ : m₁ x = 0
    · simp only [Finsupp.add_apply, hx₁, zero_add]
      exact h2.1 x
    · have hxV : x ∈ V := h1.2 (Finsupp.mem_support_iff.mpr hx₁)
      have hxW : x ∉ W := Finset.disjoint_left.mp hVW hxV
      have hx₂ : m₂ x = 0 := by
        by_contra hne
        exact hxW (h2.2 (Finsupp.mem_support_iff.mpr hne))
      simp only [Finsupp.add_apply, hx₂, add_zero]
      exact h1.1 x
  · intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
    by_cases hx₁ : m₁ x = 0
    · rw [hx₁, zero_add] at hx
      exact Finset.mem_union_right _ (h2.2 (Finsupp.mem_support_iff.mpr hx))
    · exact Finset.mem_union_left _ (h1.2 (Finsupp.mem_support_iff.mpr hx₁))

/-- A finite product of multilinear polynomials on pairwise disjoint variable sets is multilinear
on the union of their variable sets. -/
theorem IsMultilinearOn.prod [DecidableEq σ] {ι : Type*} {s : Finset ι}
    {V : ι → Finset σ} {f : ι → MvPolynomial σ K}
    (hdisj : (s : Set ι).PairwiseDisjoint V) (hf : ∀ i ∈ s, IsMultilinearOn (V i) (f i)) :
    IsMultilinearOn (s.biUnion V) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultilinearOn_one (K := K) ∅
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    have hdisj_a : Disjoint (V a) (s.biUnion V) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (hdisj.subset (Finset.subset_insert a s))
        fun i hi => hf i (Finset.mem_insert_of_mem hi)) hdisj_a

/-- A list product of multilinear polynomials on pairwise disjoint variable sets is multilinear on
the union of their variable sets. -/
theorem IsMultilinearOn.list_prod [DecidableEq σ]
    {fs : List (Finset σ × MvPolynomial σ K)}
    (hdisj : (fs.map Prod.fst).Pairwise Disjoint)
    (hml : ∀ p ∈ fs, IsMultilinearOn p.1 p.2) :
    IsMultilinearOn ((fs.map Prod.fst).foldr (· ∪ ·) ∅) (fs.map Prod.snd).prod := by
  induction fs with
  | nil => simpa using isMultilinearOn_one (K := K) ∅
  | cons p fs ih =>
    rw [List.map_cons, List.pairwise_cons] at hdisj
    simp only [List.map_cons, List.foldr_cons, List.prod_cons]
    have hdisj_fold : Disjoint p.1 ((fs.map Prod.fst).foldr (· ∪ ·) ∅) := by
      clear ih hml
      induction fs with
      | nil => simp
      | cons q fs ihf =>
        simp only [List.map_cons, List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨hdisj.1 q.1 (List.mem_cons_self),
          ihf ⟨fun W hW => hdisj.1 W (List.mem_cons_of_mem _ hW),
            (List.pairwise_cons.mp hdisj.2).2⟩⟩
    exact (hml p List.mem_cons_self).mul
      (ih hdisj.2 fun q hq => hml q (List.mem_cons_of_mem _ hq)) hdisj_fold

/-- Every monomial in a polynomial multilinear on `V` equals `multilinearMonomial m.support`. -/
theorem IsMultilinearOn.eq_multilinearMonomial [DecidableEq σ] {V : Finset σ}
    {f : MvPolynomial σ K} (hf : IsMultilinearOn V f) {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    m = multilinearMonomial m.support := by
  ext x
  rw [multilinearMonomial_apply]
  have hle := (hf m hm).1 x
  by_cases hx : x ∈ m.support
  · rw [ite_eq_left hx]
    have hne := Finsupp.mem_support_iff.mp hx
    omega
  · rw [ite_eq_right hx]
    exact not_not.mp (mt Finsupp.mem_support_iff.mpr hx)

/-- A polynomial multilinear on `V` has degree at most `1` in every variable. -/
theorem IsMultilinearOn.degreeOf_le_one {V : Finset σ} {f : MvPolynomial σ K}
    (hf : IsMultilinearOn V f) (x : σ) : f.degreeOf x ≤ 1 := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_le fun m hm => (hf m hm).1 x

/-- A polynomial multilinear on `V` has zero coefficient on any monomial using a variable
outside `V`. -/
theorem IsMultilinearOn.coeff_eq_zero_of_not_subset {V : Finset σ} {f : MvPolynomial σ K}
    (hf : IsMultilinearOn V f) {m : σ →₀ ℕ} (hm : ¬ m.support ⊆ V) : f.coeff m = 0 := by
  by_contra hne
  exact hm (hf m (mem_support_iff.mpr hne)).2

/-- **Disjoint-product coefficient factorization**: for polynomials multilinear on disjoint sets
`V` and `W`, the coefficient of `multilinearMonomial S` in `f * g` vanishes unless `S ⊆ V ∪ W`,
and otherwise equals the product of the coefficients of `S ∩ V` in `f` and `S ∩ W` in `g`. -/
theorem coeff_mul_multilinearMonomial [DecidableEq σ] {V W : Finset σ}
    {f g : MvPolynomial σ K} (hf : IsMultilinearOn V f) (hg : IsMultilinearOn W g)
    (hVW : Disjoint V W) (S : Finset σ) :
    (f * g).coeff (multilinearMonomial S) =
      if S ⊆ V ∪ W then
        f.coeff (multilinearMonomial (S ∩ V)) * g.coeff (multilinearMonomial (S ∩ W))
      else 0 := by
  by_cases hS : S ⊆ V ∪ W
  · rw [ite_eq_left hS, MvPolynomial.coeff_mul]
    have hdisjSVW : Disjoint (S ∩ V) (S ∩ W) :=
      hVW.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsplit : multilinearMonomial (S ∩ V) + multilinearMonomial (S ∩ W) =
        multilinearMonomial S := by
      rw [← multilinearMonomial_union hdisjSVW,
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
    rw [Finset.sum_eq_single (multilinearMonomial (S ∩ V), multilinearMonomial (S ∩ W))]
    · rintro ⟨m₁, m₂⟩ hmem hne
      by_cases h1 : f.coeff m₁ = 0
      · simp [h1]
      · by_cases h2 : g.coeff m₂ = 0
        · simp [h2]
        · exfalso
          have hm₁ : m₁ ∈ f.support := mem_support_iff.mpr h1
          have hm₂ : m₂ ∈ g.support := mem_support_iff.mpr h2
          have hadd : m₁ + m₂ = multilinearMonomial S :=
            Finset.mem_antidiagonal.mp hmem
          have hm₁_eq : m₁ = multilinearMonomial (S ∩ V) := by
            ext x
            have hsumx : m₁ x + m₂ x = multilinearMonomial S x := by
              simpa [Finsupp.add_apply] using congrArg (fun u : σ →₀ ℕ => u x) hadd
            rw [multilinearMonomial_apply] at hsumx ⊢
            by_cases hxV : x ∈ V
            · have hxW : x ∉ W := Finset.disjoint_left.mp hVW hxV
              have hm₂x : m₂ x = 0 := by
                by_contra h0
                exact hxW ((hg m₂ hm₂).2 (Finsupp.mem_support_iff.mpr h0))
              rw [hm₂x, add_zero] at hsumx
              by_cases hxS : x ∈ S <;> simpa [hxS, hxV] using hsumx
            · have hm₁x : m₁ x = 0 := by
                by_contra h0
                exact hxV ((hf m₁ hm₁).2 (Finsupp.mem_support_iff.mpr h0))
              simp [hxV, hm₁x]
          have hm₂_eq : m₂ = multilinearMonomial (S ∩ W) := by
            ext x
            have hsumx : m₁ x + m₂ x = multilinearMonomial S x := by
              simpa [Finsupp.add_apply] using congrArg (fun u : σ →₀ ℕ => u x) hadd
            rw [multilinearMonomial_apply] at hsumx ⊢
            by_cases hxW : x ∈ W
            · have hxV : x ∉ V := Finset.disjoint_right.mp hVW hxW
              have hm₁x : m₁ x = 0 := by
                by_contra h0
                exact hxV ((hf m₁ hm₁).2 (Finsupp.mem_support_iff.mpr h0))
              rw [hm₁x, zero_add] at hsumx
              by_cases hxS : x ∈ S <;> simpa [hxS, hxW] using hsumx
            · have hm₂x : m₂ x = 0 := by
                by_contra h0
                exact hxW ((hg m₂ hm₂).2 (Finsupp.mem_support_iff.mpr h0))
              simp [hxW, hm₂x]
          exact hne (Prod.ext hm₁_eq hm₂_eq)
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hsplit) hnot
  · rw [ite_eq_right hS]
    exact (hf.mul hg hVW).coeff_eq_zero_of_not_subset (by simpa using hS)

/-- Substituting scalars for all variables outside `X` (`partialEvalX X α`) fixes the variables
in `X` and evaluates every variable outside `X` at `α`. -/
noncomputable def partialEvalX [DecidableEq σ] (X : Finset σ) (α : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval fun i => if i ∈ X then MvPolynomial.X i else MvPolynomial.C (α i)

/-- On variables in `X`, `partialEvalX` acts as the identity. -/
@[simp] theorem partialEvalX_X_of_mem [DecidableEq σ] (X : Finset σ) (α : σ → K) {i : σ}
    (hi : i ∈ X) : partialEvalX X α (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [partialEvalX, hi]

/-- On variables outside `X`, `partialEvalX` evaluates at `α`. -/
@[simp] theorem partialEvalX_X_of_notMem [DecidableEq σ] (X : Finset σ) (α : σ → K) {i : σ}
    (hi : i ∉ X) : partialEvalX X α (MvPolynomial.X i) = MvPolynomial.C (α i) := by
  simp [partialEvalX, hi]

/-- `partialEvalX` fixes every constant polynomial. -/
@[simp] theorem partialEvalX_C [DecidableEq σ] (X : Finset σ) (α : σ → K) (c : K) :
    partialEvalX X α (MvPolynomial.C c) = MvPolynomial.C c :=
  aeval_C _ c

/-- `partialEvalX` preserves multilinearity and restricts the variable support to `V ∩ X`. -/
theorem IsMultilinearOn.map_partialEvalX [DecidableEq σ] {X V : Finset σ} (α : σ → K)
    {f : MvPolynomial σ K} (hf : IsMultilinearOn V f) :
    IsMultilinearOn (V ∩ X) (partialEvalX X α f) := by
  classical
  rw [f.as_sum, map_sum]
  refine IsMultilinearOn.sum fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, partialEvalX_C, Finsupp.prod, map_prod]
  have h1 := (hf m hm).1
  have h2 := (hf m hm).2
  have hprod : IsMultilinearOn (m.support ∩ X)
      (∏ i ∈ m.support, partialEvalX X α (MvPolynomial.X i) ^ m i) := by
    have hdisj : (m.support : Set σ).PairwiseDisjoint
        (fun i => if i ∈ X then ({i} : Finset σ) else ∅) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj, hij]
    have hbiUnion : m.support.biUnion (fun i => if i ∈ X then ({i} : Finset σ) else ∅) =
        m.support ∩ X := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, hix⟩
        by_cases hiX : i ∈ X
        · simp only [hiX, ↓reduceIte, Finset.mem_singleton] at hix
          exact hix ▸ ⟨hi, hiX⟩
        · simp [hiX] at hix
      · rintro ⟨hx, hxX⟩
        exact ⟨x, hx, by simp [hxX]⟩
    rw [← hbiUnion]
    refine IsMultilinearOn.prod hdisj fun i hi => ?_
    have hmi : m i = 1 := by
      have hpos := Finsupp.mem_support_iff.mp hi
      have hle := h1 i
      omega
    rw [hmi, pow_one]
    by_cases hiX : i ∈ X
    · simp only [hiX, ↓reduceIte, partialEvalX_X_of_mem X α hiX]
      exact isMultilinearOn_X (Finset.mem_singleton_self i)
    · simp only [hiX, ↓reduceIte, partialEvalX_X_of_notMem X α hiX]
      exact isMultilinearOn_C ∅ (α i)
  have hsub : m.support ∩ X ⊆ V ∩ X := Finset.inter_subset_inter_right h2
  rw [← smul_eq_C_mul]
  simpa only [map_pow] using (hprod.mono hsub).smul (f.coeff m)

end BasicProps

end MultilinearPoly

end Cslib.Circuits.Arithmetic

/-! ### Syntactic multilinear arithmetic formulas and circuits -/

namespace Cslib.Circuits

open MvPolynomial Finset Cslib.Circuits.Arithmetic

universe u

section SyntacticMultilinear

variable {K : Type u} {n : ℕ}

/-- The formal polynomial computed by a binary arithmetic formula over `arithSignature K`. -/
noncomputable def Formula.arithPoly [CommSemiring K] (F : Formula (arithSignature K) n) :
    MvPolynomial (Fin n) K :=
  F.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X

/-- An input leaf computes its variable. -/
@[simp] theorem Formula.arithPoly_input [CommSemiring K] (i : Fin n) :
    (Formula.input i : Formula (arithSignature K) n).arithPoly = MvPolynomial.X i :=
  rfl

/-- A constant gate computes its constant polynomial. -/
@[simp] theorem Formula.arithPoly_const [CommSemiring K] (c : K)
    (args : Fin 0 → Formula (arithSignature K) n) :
    (Formula.gate (ArithOp.const c) args).arithPoly = MvPolynomial.C c :=
  rfl

/-- An addition gate computes the sum of its two children. -/
@[simp] theorem Formula.arithPoly_add [CommSemiring K]
    (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate ArithOp.add args).arithPoly = (args 0).arithPoly + (args 1).arithPoly :=
  rfl

/-- A multiplication gate computes the product of its two children. -/
@[simp] theorem Formula.arithPoly_mul [CommSemiring K]
    (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate ArithOp.mul args).arithPoly = (args 0).arithPoly * (args 1).arithPoly :=
  rfl

/-- A formula's formal polynomial agrees with that of its compiled circuit. -/
@[simp] theorem Formula.arithPoly_eq_toCircuit_polynomial [CommSemiring K]
    (F : Formula (arithSignature K) n) :
    F.toCircuit.polynomial 0 = F.arithPoly :=
  F.eval_toCircuit (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X 0

/-- The formal polynomial of an unfolded circuit output agrees with the circuit's polynomial. -/
@[simp] theorem Circuit.arithPoly_toFormula [CommSemiring K] {m : ℕ}
    (C : Circuit (arithSignature K) n m) (j : Fin m) :
    (C.toFormula j).arithPoly = C.polynomial j :=
  C.eval_toFormula j (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X

/-- The syntactic set of input variables occurring in a formula. -/
def Formula.varSet {σ : Signature} : Formula σ n → Finset (Fin n)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun j => (args j).varSet

/-- An input leaf's variable set is the singleton `{i}`. -/
@[simp] theorem Formula.varSet_input {σ : Signature} (i : Fin n) :
    (Formula.input i : Formula σ n).varSet = {i} :=
  rfl

/-- A gate's variable set is the union of its children's variable sets. -/
@[simp] theorem Formula.varSet_gate {σ : Signature} (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (Formula.gate op args).varSet = Finset.univ.biUnion fun j => (args j).varSet :=
  rfl

/-- A constant gate has empty variable set. -/
@[simp] theorem Formula.varSet_const (c : K) (args : Fin 0 → Formula (arithSignature K) n) :
    (Formula.gate (σ := arithSignature K) (ArithOp.const c) args).varSet = ∅ := by
  simp

/-- A binary addition gate's variable set is the union of its two children's variable sets. -/
@[simp] theorem Formula.varSet_add (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate (σ := arithSignature K) ArithOp.add args).varSet =
      (args 0).varSet ∪ (args 1).varSet := by
  ext x
  simp [Fin.exists_fin_two]

/-- A binary multiplication gate's variable set is the union of its two children's variable
sets. -/
@[simp] theorem Formula.varSet_mul (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate (σ := arithSignature K) ArithOp.mul args).varSet =
      (args 0).varSet ∪ (args 1).varSet := by
  ext x
  simp [Fin.exists_fin_two]

/-- A variable lies in `F.varSet` if and only if it occurs at some input leaf of `F`. -/
theorem Formula.mem_varSet_iff_leafSizeIn_pos {σ : Signature} (F : Formula σ n) (i : Fin n) :
    i ∈ F.varSet ↔ 0 < F.leafSizeIn {i} := by
  induction F with
  | input j =>
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  | gate op args ih =>
    simp only [Formula.varSet_gate, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Formula.leafSizeIn_gate, ih]
    constructor
    · rintro ⟨j, hj⟩
      exact lt_of_lt_of_le hj
        (Finset.single_le_sum (f := fun k => (args k).leafSizeIn {i})
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    · intro hpos
      by_contra hall
      push Not at hall
      have hzero : ∑ j, (args j).leafSizeIn {i} = 0 :=
        Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
      omega

/-- The number of distinct `X`-variables in `F` is at most the number of `X`-leaves of `F`. -/
theorem Formula.card_varSet_inter_le_leafSizeIn {σ : Signature} (X : Finset (Fin n))
    (F : Formula σ n) : (F.varSet ∩ X).card ≤ F.leafSizeIn X := by
  rw [← Formula.sum_leafSizeIn_singleton X F]
  calc (F.varSet ∩ X).card = ∑ _i ∈ F.varSet ∩ X, 1 := by simp
    _ ≤ ∑ i ∈ F.varSet ∩ X, F.leafSizeIn {i} := Finset.sum_le_sum fun i hi =>
        (Formula.mem_varSet_iff_leafSizeIn_pos F i).mp (Finset.mem_inter.mp hi).1
    _ ≤ ∑ i ∈ X, F.leafSizeIn {i} :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- An arithmetic formula is *syntactically multilinear* when every multiplication gate multiplies
subformulas with disjoint syntactic variable sets. -/
def Formula.IsSyntacticMultilinear : Formula (arithSignature K) n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate .add args => (args 0).IsSyntacticMultilinear ∧ (args 1).IsSyntacticMultilinear
  | .gate .mul args => (args 0).IsSyntacticMultilinear ∧ (args 1).IsSyntacticMultilinear ∧
      Disjoint (args 0).varSet (args 1).varSet

@[simp] theorem Formula.isSyntacticMultilinear_input (i : Fin n) :
    (Formula.input i : Formula (arithSignature K) n).IsSyntacticMultilinear :=
  trivial

@[simp] theorem Formula.isSyntacticMultilinear_const (c : K)
    (args : Fin 0 → Formula (arithSignature K) n) :
    (Formula.gate (ArithOp.const c) args).IsSyntacticMultilinear :=
  trivial

@[simp] theorem Formula.isSyntacticMultilinear_add (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate ArithOp.add args).IsSyntacticMultilinear ↔
      (args 0).IsSyntacticMultilinear ∧ (args 1).IsSyntacticMultilinear :=
  Iff.rfl

@[simp] theorem Formula.isSyntacticMultilinear_mul (args : Fin 2 → Formula (arithSignature K) n) :
    (Formula.gate ArithOp.mul args).IsSyntacticMultilinear ↔
      (args 0).IsSyntacticMultilinear ∧ (args 1).IsSyntacticMultilinear ∧
        Disjoint (args 0).varSet (args 1).varSet :=
  Iff.rfl

/-- Every syntactically multilinear formula computes a multilinear polynomial supported on its
syntactic variable set. -/
theorem Formula.IsSyntacticMultilinear.isMultilinearOn [CommSemiring K]
    {F : Formula (arithSignature K) n} (hF : F.IsSyntacticMultilinear) :
    IsMultilinearOn F.varSet F.arithPoly := by
  induction F with
  | input i => exact isMultilinearOn_X (Finset.mem_singleton_self i)
  | gate op args ih =>
    cases op with
    | const c => exact isMultilinearOn_C ∅ c
    | add =>
      obtain ⟨h0, h1⟩ := hF
      rw [Formula.arithPoly_add, Formula.varSet_add]
      exact ((ih 0 h0).mono Finset.subset_union_left).add
        ((ih 1 h1).mono Finset.subset_union_right)
    | mul =>
      obtain ⟨h0, h1, hdisj⟩ := hF
      rw [Formula.arithPoly_mul, Formula.varSet_mul]
      exact (ih 0 h0).mul (ih 1 h1) hdisj

/-- The syntactic variable set of every wire in a straight-line program: an input wire reads only
itself, and a gate wire reads the union of the variable sets of its argument wires. -/
def Program.wireVarSet {σ : Signature} {g : ℕ} (p : Program σ n g) (w : Wire n g) :
    Finset (Fin n) :=
  (p.wireFormula w).varSet

@[simp] theorem Program.wireVarSet_input {σ : Signature} {g : ℕ} (p : Program σ n g)
    (i : Fin n) : p.wireVarSet (.input i) = {i} :=
  rfl

@[simp] theorem Program.wireVarSet_gate_last {σ : Signature} {g : ℕ} (p : Program σ n g)
    (line : Line σ n g) :
    (p.gate line).wireVarSet (.gate (Fin.last g)) =
      Finset.univ.biUnion fun j => p.wireVarSet (line.wires j) := by
  simp [Program.wireVarSet]

@[simp] theorem Program.wireVarSet_gate_castSucc {σ : Signature} {g : ℕ} (p : Program σ n g)
    (line : Line σ n g) (w : Wire n g) :
    (p.gate line).wireVarSet w.castSucc = p.wireVarSet w := by
  simp [Program.wireVarSet]

/-- An arithmetic straight-line program is *syntactically multilinear* when every multiplication
gate multiplies wires with disjoint syntactic variable sets. -/
def Program.IsSyntacticMultilinear : {g : ℕ} → Program (arithSignature K) n g → Prop
  | _, .empty => True
  | _, .gate p line =>
    p.IsSyntacticMultilinear ∧
      match line with
      | ⟨.mul, wires⟩ => Disjoint (p.wireVarSet (wires 0)) (p.wireVarSet (wires 1))
      | ⟨.add, _⟩ | ⟨.const _, _⟩ => True

/-- The empty arithmetic program is syntactically multilinear. -/
@[simp] theorem Program.isSyntacticMultilinear_empty :
    (Program.empty : Program (arithSignature K) n 0).IsSyntacticMultilinear :=
  trivial

/-- Appending a constant gate preserves syntactic multilinearity. -/
theorem Program.isSyntacticMultilinear_gate_const {g : ℕ} {p : Program (arithSignature K) n g}
    (hp : p.IsSyntacticMultilinear) (c : K) (wires : Fin 0 → Wire n g) :
    (p.gate ⟨.const c, wires⟩).IsSyntacticMultilinear :=
  ⟨hp, trivial⟩

/-- Appending an addition gate preserves syntactic multilinearity. -/
theorem Program.isSyntacticMultilinear_gate_add {g : ℕ} {p : Program (arithSignature K) n g}
    (hp : p.IsSyntacticMultilinear) (wires : Fin 2 → Wire n g) :
    (p.gate ⟨.add, wires⟩).IsSyntacticMultilinear :=
  ⟨hp, trivial⟩

/-- Appending a multiplication gate on wires with disjoint variable sets preserves syntactic
multilinearity. -/
theorem Program.isSyntacticMultilinear_gate_mul {g : ℕ} {p : Program (arithSignature K) n g}
    (hp : p.IsSyntacticMultilinear) (wires : Fin 2 → Wire n g)
    (hdisj : Disjoint (p.wireVarSet (wires 0)) (p.wireVarSet (wires 1))) :
    (p.gate ⟨.mul, wires⟩).IsSyntacticMultilinear :=
  ⟨hp, hdisj⟩

/-- Every wire of a syntactically multilinear program unfolds to a syntactically multilinear
formula. -/
theorem Program.IsSyntacticMultilinear.wireFormula {g : ℕ}
    {p : Program (arithSignature K) n g} (hp : p.IsSyntacticMultilinear) :
    ∀ w : Wire n g, (p.wireFormula w).IsSyntacticMultilinear := by
  induction p with
  | empty =>
    rintro (i | k)
    · exact trivial
    · exact k.elim0
  | gate p line ih =>
    obtain ⟨hp', hline⟩ := hp
    rintro (i | k)
    · exact trivial
    · induction k using Fin.lastCases with
      | last =>
        rw [Program.wireFormula_gate, Program.gateFormula_gate_last]
        cases line with
        | mk op wires =>
          cases op with
          | const c => exact trivial
          | add => exact ⟨ih hp' (wires 0), ih hp' (wires 1)⟩
          | mul => exact ⟨ih hp' (wires 0), ih hp' (wires 1), hline⟩
      | cast k =>
        rw [Program.wireFormula_gate, Program.gateFormula_gate_castSucc]
        exact ih hp' (.gate k)

/-- A program is syntactically multilinear if and only if every gate unfolds to a syntactically
multilinear formula. -/
theorem Program.isSyntacticMultilinear_iff_forall_gateFormula {g : ℕ}
    (p : Program (arithSignature K) n g) :
    p.IsSyntacticMultilinear ↔ ∀ k : Fin g, (p.gateFormula k).IsSyntacticMultilinear := by
  refine ⟨fun hp k => hp.wireFormula (.gate k), fun h => ?_⟩
  induction p with
  | empty => exact trivial
  | gate p line ih =>
    refine ⟨ih fun k => by simpa using h k.castSucc, ?_⟩
    have hlast := h (Fin.last _)
    rw [Program.gateFormula_gate_last] at hlast
    cases line with
    | mk op wires =>
      cases op with
      | const _ | add => exact trivial
      | mul => exact hlast.2.2

/-- An arithmetic circuit is *syntactically multilinear* when its underlying program is
syntactically multilinear. -/
def Circuit.IsSyntacticMultilinear {m : ℕ} (C : Circuit (arithSignature K) n m) : Prop :=
  C.program.IsSyntacticMultilinear

/-- Unfolding any output of a syntactically multilinear circuit gives a syntactically multilinear
formula. -/
theorem Circuit.IsSyntacticMultilinear.toFormula {m : ℕ} {C : Circuit (arithSignature K) n m}
    (hC : C.IsSyntacticMultilinear) (j : Fin m) :
    (C.toFormula j).IsSyntacticMultilinear :=
  hC.wireFormula (C.outputs j)

/-- Every output of a syntactically multilinear circuit computes a multilinear polynomial. -/
theorem Circuit.IsSyntacticMultilinear.isMultilinearOn [CommSemiring K] {m : ℕ}
    {C : Circuit (arithSignature K) n m} (hC : C.IsSyntacticMultilinear) (j : Fin m) :
    IsMultilinearOn (C.toFormula j).varSet (C.polynomial j) := by
  rw [← Circuit.arithPoly_toFormula]
  exact (hC.toFormula j).isMultilinearOn

/-- Unfolding an output of a binary arithmetic circuit of depth `d` yields a formula of node count
at most `2 * 2 ^ d`. -/
theorem Circuit.nodeCount_toFormula_le {m : ℕ} (C : Circuit (arithSignature K) n m) (j : Fin m) :
    (C.toFormula j).nodeCount ≤ 2 * 2 ^ C.depth := by
  have hfan : C.FanInAtMost 2 := Circuit.fanInAtMost_two_arith C
  have hsize : (C.toFormula j).size < 2 ^ C.depth :=
    C.size_toFormula_lt j hfan le_rfl
  have hleaf : (C.toFormula j).leafSize ≤ 2 ^ C.depth :=
    (Formula.leafSize_le_pow_depth (C.fanInAtMost_toFormula j hfan)).trans
      (Nat.pow_le_pow_right (by omega) (C.depth_toFormula_le j))
  rw [Formula.nodeCount]
  omega

/-- Compiling a syntactically multilinear formula into a circuit preserves syntactic
multilinearity. -/
theorem Formula.IsSyntacticMultilinear.toCircuit {F : Formula (arithSignature K) n}
    (hF : F.IsSyntacticMultilinear) : F.toCircuit.IsSyntacticMultilinear :=
  (Program.isSyntacticMultilinear_iff_forall_gateFormula _).mpr fun k =>
    Formula.gateFormula_toCircuit_of_closed Formula.IsSyntacticMultilinear
      (fun op args j hgate => by
        cases op with
        | const c => exact j.elim0
        | add => fin_cases j <;> [exact hgate.1; exact hgate.2]
        | mul => fin_cases j <;> [exact hgate.1; exact hgate.2.1])
      hF k

end SyntacticMultilinear

end Cslib.Circuits

/-! ### Multilinear formula and circuit complexity classes -/

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Filter

universe u

section ComplexityClasses

variable (K : Type u) [CommSemiring K]

/-- Polynomial families computed by polynomial-size syntactically multilinear formulas. -/
def MultilinearFormulaPoly : Set (PolynomialFamily K) :=
  {f | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ F : Formula (arithSignature K) (f.vars n),
      F.IsSyntacticMultilinear ∧ F.arithPoly = f.poly n ∧ F.nodeCount ≤ s n}

/-- Polynomial families in `multilinear-NC^1`: computed by polynomial-size, `O(log n)`-depth
syntactically multilinear arithmetic circuits. -/
def MultilinearNC1 : Set (PolynomialFamily K) :=
  {f | ∃ (s : ℕ → ℕ) (c d : ℕ), PolynomiallyBounded s ∧
    ∀ n, ∃ C : Circuit (arithSignature K) (f.vars n) 1,
      C.IsSyntacticMultilinear ∧ C.polynomial 0 = f.poly n ∧
        C.size ≤ s n ∧ C.depth ≤ c * Nat.log 2 (n + 2) + d}

/-- Polynomial families in `multilinear-NC^2`: computed by polynomial-size, `O((log n)^2)`-depth
syntactically multilinear arithmetic circuits. -/
def MultilinearNC2 : Set (PolynomialFamily K) :=
  {f | ∃ (s : ℕ → ℕ) (c d : ℕ), PolynomiallyBounded s ∧
    ∀ n, ∃ C : Circuit (arithSignature K) (f.vars n) 1,
      C.IsSyntacticMultilinear ∧ C.polynomial 0 = f.poly n ∧
        C.size ≤ s n ∧ C.depth ≤ c * (Nat.log 2 (n + 2)) ^ 2 + d}

variable {K}

/-- Every `multilinear-NC^1` family has polynomial-size syntactically multilinear formulas, by
unfolding each logarithmic-depth circuit into a tree. -/
theorem multilinearNC1_subset_multilinearFormulaPoly :
    MultilinearNC1 K ⊆ MultilinearFormulaPoly K := by
  rintro f ⟨s, c, d, _, hC⟩
  refine ⟨fun n => 2 * 2 ^ (c * Nat.log 2 (n + 2) + d), ?_, fun n => ?_⟩
  · rw [polynomiallyBounded_iff_le]
    refine ⟨2 * 2 ^ (d + c), c, fun n => ?_⟩
    have hlog : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hpow : (2 ^ Nat.log 2 (n + 2)) ^ c ≤ (2 * (n + 1)) ^ c :=
      Nat.pow_le_pow_left (by omega) c
    calc 2 * 2 ^ (c * Nat.log 2 (n + 2) + d)
        = 2 * 2 ^ d * (2 ^ Nat.log 2 (n + 2)) ^ c := by rw [pow_add, mul_comm c, pow_mul]; ring
      _ ≤ 2 * 2 ^ d * (2 * (n + 1)) ^ c := Nat.mul_le_mul_left _ hpow
      _ = 2 * 2 ^ (d + c) * (n + 1) ^ c := by rw [mul_pow, pow_add]; ring
  · obtain ⟨C, hml, hpoly, _, hdepth⟩ := hC n
    refine ⟨C.toFormula 0, hml.toFormula 0, by rw [Circuit.arithPoly_toFormula, hpoly], ?_⟩
    exact (C.nodeCount_toFormula_le 0).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hdepth))

/-- Every `multilinear-NC^1` family belongs to `multilinear-NC^2`. -/
theorem multilinearNC1_subset_multilinearNC2 :
    MultilinearNC1 K ⊆ MultilinearNC2 K := by
  rintro f ⟨s, c, d, hs, hC⟩
  refine ⟨s, c, d, hs, fun n => ?_⟩
  obtain ⟨C, hml, hpoly, hsize, hdepth⟩ := hC n
  refine ⟨C, hml, hpoly, hsize, hdepth.trans ?_⟩
  have hlog : Nat.log 2 (n + 2) ≤ (Nat.log 2 (n + 2)) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c hlog) d

end ComplexityClasses

end Cslib.Circuits.Arithmetic
