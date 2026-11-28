module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Formula.NodeCount
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Multilinear Arithmetic Formulas, Circuits, and Partial-Derivatives Matrices

This module develops foundational theory for multilinear algebraic computation over
`Cslib.Circuits.Formula` and `Cslib.Circuits.Circuit` with the arithmetic signature
`Cslib.Circuits.arithSignature`:

* **Multilinear polynomials** (`Cslib.Circuits.IsMultilinearPoly`): every variable has degree at
  most `1` in every monomial in the support, with closure under ring operations, disjoint products,
  ring homomorphisms, injective renamings, and disjoint-variable decomposition over integral
  domains.
* **Semantic and syntactic multilinearity** for arithmetic formulas and circuits
  (`FormulaIsMultilinear`, `FormulaIsSyntacticMultilinear`, `CircuitIsMultilinear`,
  `CircuitIsSyntacticMultilinear`), together with size-preserving syntactic normalization of
  multilinear arithmetic formulas over any field (`exists_syntactic_multilinear_formula`).
* **Partial-derivatives matrix** (`Cslib.Circuits.partialDerivMatrix`) for polynomials over a
  bipartite variable set `α ⊕ β`, with additivity, rank subadditivity, and exact rank
  multiplicativity under disjoint-variable products.

## Main definitions

* `Cslib.Circuits.IsMultilinearPoly`: multilinearity predicate on `MvPolynomial σ R`.
* `Cslib.Circuits.formulaPoly`, `Cslib.Circuits.formulaVars`: formal polynomial and syntactic
  variable set of an arithmetic formula.
* `Cslib.Circuits.FormulaIsMultilinear`, `Cslib.Circuits.FormulaIsSyntacticMultilinear`: semantic
  and syntactic multilinearity for arithmetic formulas.
* `Cslib.Circuits.CircuitIsMultilinear`, `Cslib.Circuits.CircuitIsSyntacticMultilinear`: semantic
  and syntactic multilinearity for arithmetic circuits.
* `Cslib.Circuits.partialDerivMatrix`: the partial-derivatives matrix `M_f` of a polynomial over
  `α ⊕ β`.

## Main results

* `Cslib.Circuits.IsMultilinearPoly.disjoint_vars_of_mul`: over an integral domain, if `f * g` is
  multilinear then `f` and `g` have disjoint variable sets.
* `Cslib.Circuits.FormulaIsSyntacticMultilinear.isMultilinear`,
  `Cslib.Circuits.CircuitIsSyntacticMultilinear.isMultilinear`: syntactic multilinearity implies
  semantic multilinearity.
* `Cslib.Circuits.exists_syntactic_multilinear_formula`: every multilinear arithmetic formula over
  a field admits an equivalent syntactic multilinear formula of identical node count.
* `Cslib.Circuits.partialDerivMatrix_add`: `M_{f₁ + f₂} = M_{f₁} + M_{f₂}`.
* `Cslib.Circuits.rank_partialDerivMatrix_add_le`: subadditivity of partial-derivatives rank.
* `Cslib.Circuits.rank_partialDerivMatrix_mul_of_disjoint`: exact multiplicativity
  `rank M_{f₁ · f₂} = rank M_{f₁} · rank M_{f₂}` for polynomials on disjoint variable sets.
-/

public section

open scoped Kronecker

namespace Cslib.Circuits

open MvPolynomial

/-! ### Multilinear polynomials -/

section MultilinearPoly

variable {σ τ R S : Type*}

/-- A multivariate polynomial is **multilinear** if every variable has degree at most `1` in every
monomial appearing in its support. -/
@[expose] def IsMultilinearPoly [CommSemiring R] (f : MvPolynomial σ R) : Prop :=
  ∀ d ∈ f.support, ∀ i : σ, d i ≤ 1

@[simp] theorem isMultilinearPoly_zero [CommSemiring R] :
    IsMultilinearPoly (0 : MvPolynomial σ R) := by
  intro d hd; simp at hd

@[simp] theorem isMultilinearPoly_C [CommSemiring R] (c : R) :
    IsMultilinearPoly (C c : MvPolynomial σ R) := by
  classical
  intro d hd i
  have h0 : d = 0 := by
    by_contra hne
    rw [mem_support_iff, coeff_C, ite_eq_right (Ne.symm hne)] at hd
    exact hd rfl
  simp [h0]

@[simp] theorem isMultilinearPoly_one [CommSemiring R] :
    IsMultilinearPoly (1 : MvPolynomial σ R) := by
  simpa using isMultilinearPoly_C (σ := σ) (1 : R)

@[simp] theorem isMultilinearPoly_X [CommSemiring R] (i : σ) :
    IsMultilinearPoly (X i : MvPolynomial σ R) := by
  classical
  intro d hd j
  rw [mem_support_iff, coeff_X] at hd
  have hEq : Finsupp.single i 1 = d := by
    by_contra hne
    exact hd (by simp [hne])
  rw [← hEq, Finsupp.single_apply]
  split_ifs <;> omega

theorem IsMultilinearPoly.add [CommSemiring R] {f g : MvPolynomial σ R}
    (hf : IsMultilinearPoly f) (hg : IsMultilinearPoly g) :
    IsMultilinearPoly (f + g) := by
  classical
  intro d hd i
  rcases Finset.mem_union.mp (support_add hd) with h1 | h2
  · exact hf d h1 i
  · exact hg d h2 i

theorem IsMultilinearPoly.smul [CommSemiring R] (c : R) {f : MvPolynomial σ R}
    (hf : IsMultilinearPoly f) : IsMultilinearPoly (c • f) := by
  intro d hd i
  rw [mem_support_iff, coeff_smul, smul_eq_mul] at hd
  exact hf d (mem_support_iff.mpr (right_ne_zero_of_mul hd)) i

theorem IsMultilinearPoly.sum [CommSemiring R] {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsMultilinearPoly (f i)) :
    IsMultilinearPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem vars_X_subset [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).vars ⊆ {i} := by
  classical
  intro x hx
  rw [vars_def, Multiset.mem_toFinset] at hx
  exact Finset.mem_singleton.mpr
    (Multiset.mem_singleton.mp (Multiset.subset_of_le (degrees_X' i) hx))

private theorem mem_vars_of_mem_support_of_ne_zero [CommSemiring R] {f : MvPolynomial σ R}
    {d : σ →₀ ℕ} (hd : d ∈ f.support) {i : σ} (hi : d i ≠ 0) : i ∈ f.vars :=
  (mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hi⟩

/-- The product of two multilinear polynomials on disjoint variable sets is multilinear. -/
theorem IsMultilinearPoly.mul_of_disjoint_vars [CommSemiring R] {f g : MvPolynomial σ R}
    (hf : IsMultilinearPoly f) (hg : IsMultilinearPoly g) (hdisj : Disjoint f.vars g.vars) :
    IsMultilinearPoly (f * g) := by
  classical
  intro d hd i
  rw [mem_support_iff, coeff_mul] at hd
  obtain ⟨⟨df, dg⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hadd : df + dg = d := Finset.mem_antidiagonal.mp hmem
  have hdf : df ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hdg : dg ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← hadd, Finsupp.add_apply]
  have hfi : df i ≤ 1 := hf df hdf i
  have hgi : dg i ≤ 1 := hg dg hdg i
  by_cases h1 : df i = 0
  · omega
  · have h2 : dg i = 0 := by
      by_contra hne2
      exact Finset.disjoint_left.mp hdisj
        (mem_vars_of_mem_support_of_ne_zero hdf h1)
        (mem_vars_of_mem_support_of_ne_zero hdg hne2)
    omega

/-- Mapping coefficients along a ring homomorphism preserves multilinearity. -/
theorem IsMultilinearPoly.map [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {f : MvPolynomial σ R} (hf : IsMultilinearPoly f) :
    IsMultilinearPoly (MvPolynomial.map φ f) := by
  intro d hd i
  rw [mem_support_iff, coeff_map] at hd
  exact hf d (mem_support_iff.mpr fun h0 => hd (by rw [h0, map_zero])) i

/-- Injective variable renaming preserves multilinearity. -/
theorem IsMultilinearPoly.rename_of_injective [CommSemiring R] {e : σ → τ}
    (he : Function.Injective e) {f : MvPolynomial σ R} (hf : IsMultilinearPoly f) :
    IsMultilinearPoly (rename e f) := by
  classical
  have hsum : rename e f = ∑ d₀ ∈ f.support, monomial (Finsupp.mapDomain e d₀) (f.coeff d₀) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [rename_monomial]
  rw [hsum]
  refine IsMultilinearPoly.sum _ fun d₀ hd₀ => ?_
  intro d hd i
  rw [mem_support_iff, coeff_monomial] at hd
  have hEq : Finsupp.mapDomain e d₀ = d := by
    by_contra hne
    exact hd (by simp [hne])
  subst hEq
  by_cases hi : ∃ j : σ, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.mapDomain_apply_of_injective he d₀ j]
    exact hf d₀ hd₀ j
  · have h0 : Finsupp.mapDomain e d₀ i = 0 := Finsupp.mapDomain_of_notMem_range d₀ i hi
    omega

/-- Over an integral domain, if `f * g` is multilinear then `f` and `g` have disjoint variable
sets. -/
theorem IsMultilinearPoly.disjoint_vars_of_mul [CommRing R] [IsDomain R] {f g : MvPolynomial σ R}
    (hfg : IsMultilinearPoly (f * g)) : Disjoint f.vars g.vars := by
  classical
  rw [Finset.disjoint_left]
  intro i hif hig
  let e : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {j : σ // j ≠ i} R) :=
    (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans
      (optionEquivLeft R {j : σ // j ≠ i})
  have hnotmem_val : i ∉ Set.range (Subtype.val : {j : σ // j ≠ i} → σ) := by
    rintro ⟨⟨y, hy⟩, h⟩; exact hy h
  have hcoeff_e (p : MvPolynomial σ R) (k : ℕ) (d' : {j : σ // j ≠ i} →₀ ℕ) :
      ((e p).coeff k).coeff d' =
        p.coeff (Finsupp.single i k + Finsupp.mapDomain Subtype.val d') := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | monomial d c =>
      have hm : e (monomial d c) =
          Polynomial.monomial ((Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d) none)
            (monomial (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d).some c) := by
        simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial,
          optionEquivLeft_monomial]
      rw [hm, Polynomial.coeff_monomial]
      have hnone : (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d) none = d i := by
        have hsym : (Equiv.optionSubtypeNe i).symm i = none := Equiv.optionSubtypeNe_symm_self i
        rw [← hsym, Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe i).symm.injective]
      rw [hnone]
      have heq_iff : d = Finsupp.single i k + Finsupp.mapDomain Subtype.val d' ↔
          d i = k ∧ (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d).some = d' := by
        constructor
        · intro h
          subst h
          refine ⟨?_, ?_⟩
          · rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
          · ext ⟨x, hx⟩
            simp only [Finsupp.some_apply]
            have hsym : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ :=
              Equiv.optionSubtypeNe_symm_of_ne hx
            rw [← hsym, Finsupp.mapDomain_apply_of_injective
              (Equiv.optionSubtypeNe i).symm.injective, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hx, zero_add,
              Finsupp.mapDomain_apply_of_injective Subtype.val_injective d' ⟨x, hx⟩]
        · rintro ⟨hk, hsome⟩
          ext x
          by_cases hx : x = i
          · subst hx
            rw [hk, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
          · have hsym : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ :=
              Equiv.optionSubtypeNe_symm_of_ne hx
            have h1 : d' ⟨x, hx⟩ = d x := by
              rw [← hsome, Finsupp.some_apply, ← hsym,
                Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe i).symm.injective]
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, zero_add,
              Finsupp.mapDomain_apply_of_injective Subtype.val_injective d' ⟨x, hx⟩, h1]
      rw [Finsupp.single_apply]
      split_ifs with hk
      · rw [coeff_monomial, coeff_monomial]
        split_ifs with hs hd hd
        · rfl
        · exact absurd (heq_iff.mpr ⟨hk, hs⟩) hd
        · exact absurd (heq_iff.mp hd).2 hs
        · rfl
      · rw [coeff_monomial]
        split_ifs with hd
        · exact absurd (heq_iff.mp hd).1 hk
        · simp
  have hdeg_pos (p : MvPolynomial σ R) (hp : i ∈ p.vars) : 1 ≤ (e p).natDegree := by
    rw [mem_vars_iff_mem_support] at hp
    obtain ⟨d, hd, hdi⟩ := hp
    have hd_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
    let d' : {j : σ // j ≠ i} →₀ ℕ := (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d).some
    have hdecomp : Finsupp.single i (d i) + Finsupp.mapDomain Subtype.val d' = d := by
      ext x
      by_cases hx : x = i
      · subst hx
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
      · have hsym : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ :=
          Equiv.optionSubtypeNe_symm_of_ne hx
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, zero_add,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective d' ⟨x, hx⟩]
        simp only [d', Finsupp.some_apply, ← hsym,
          Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe i).symm.injective]
    have hne : (e p).coeff (d i) ≠ 0 := by
      intro h0
      have hc := hcoeff_e p (d i) d'
      rw [h0, hdecomp] at hc
      have hcz : ((0 : MvPolynomial {j : σ // j ≠ i} R).coeff d') = 0 := by simp
      rw [hcz] at hc
      exact (mem_support_iff.mp hd) hc.symm
    exact le_trans hd_pos (Polynomial.le_natDegree_of_ne_zero hne)
  have hf0 : e f ≠ 0 := by
    intro h0; have := hdeg_pos f hif; simp [h0] at this
  have hg0 : e g ≠ 0 := by
    intro h0; have := hdeg_pos g hig; simp [h0] at this
  have hdeg_mul : 2 ≤ (e (f * g)).natDegree := by
    rw [map_mul, Polynomial.natDegree_mul hf0 hg0]
    have := hdeg_pos f hif
    have := hdeg_pos g hig
    omega
  have hcoeff_ne : (e (f * g)).coeff (e (f * g)).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (by rw [map_mul]; exact mul_ne_zero hf0 hg0)
  obtain ⟨d', hd'⟩ := MvPolynomial.support_nonempty.mpr hcoeff_ne
  set k := (e (f * g)).natDegree
  set d : σ →₀ ℕ := Finsupp.single i k + Finsupp.mapDomain Subtype.val d'
  have hd_mem : d ∈ (f * g).support := by
    rw [mem_support_iff, ← hcoeff_e (f * g) k d']
    exact mem_support_iff.mp hd'
  have hdi : d i = k := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
  have hle1 : d i ≤ 1 := hfg d hd_mem i
  omega

end MultilinearPoly

/-! ### Multilinear arithmetic formulas and circuits -/

section FormulaAndCircuit

variable {F : Type*} {n m : ℕ}

/-- The formal polynomial computed by an arithmetic formula. -/
noncomputable def formulaPoly [CommSemiring F] (Φ : Formula (arithSignature F) n) :
    MvPolynomial (Fin n) F :=
  Φ.eval (arithInterpretationWith F C) X

@[simp] theorem formulaPoly_input [CommSemiring F] (i : Fin n) :
    formulaPoly (Formula.input i : Formula (arithSignature F) n) = X i := by rfl

@[simp] theorem formulaPoly_const [CommSemiring F] (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    formulaPoly (Formula.gate (.const c) args) = C c := by rfl

@[simp] theorem formulaPoly_add [CommSemiring F] (args : Fin 2 → Formula (arithSignature F) n) :
    formulaPoly (Formula.gate .add args) = formulaPoly (args 0) + formulaPoly (args 1) := by rfl

@[simp] theorem formulaPoly_mul [CommSemiring F] (args : Fin 2 → Formula (arithSignature F) n) :
    formulaPoly (Formula.gate .mul args) = formulaPoly (args 0) * formulaPoly (args 1) := by rfl

/-- The syntactic set of input variables appearing in an arithmetic formula. -/
def formulaVars : Formula (arithSignature F) n → Finset (Fin n)
  | .input i => {i}
  | .gate .add args => formulaVars (args 0) ∪ formulaVars (args 1)
  | .gate .mul args => formulaVars (args 0) ∪ formulaVars (args 1)
  | .gate (.const _) _ => ∅

@[simp] theorem formulaVars_input (i : Fin n) :
    formulaVars (Formula.input i : Formula (arithSignature F) n) = {i} := by rfl

@[simp] theorem formulaVars_const (c : F) (args : Fin 0 → Formula (arithSignature F) n) :
    formulaVars (Formula.gate (.const c) args) = ∅ := by rfl

@[simp] theorem formulaVars_add (args : Fin 2 → Formula (arithSignature F) n) :
    formulaVars (Formula.gate .add args) = formulaVars (args 0) ∪ formulaVars (args 1) := by rfl

@[simp] theorem formulaVars_mul (args : Fin 2 → Formula (arithSignature F) n) :
    formulaVars (Formula.gate .mul args) = formulaVars (args 0) ∪ formulaVars (args 1) := by rfl

/-- Every variable appearing in `formulaPoly Φ` appears syntactically in `formulaVars Φ`. -/
theorem vars_formulaPoly_subset [CommSemiring F] (Φ : Formula (arithSignature F) n) :
    (formulaPoly Φ).vars ⊆ formulaVars Φ := by
  classical
  induction Φ with
  | input i => exact vars_X_subset i
  | gate op args ih =>
    cases op with
    | const c => simp [formulaPoly_const]
    | add => exact (vars_add_subset _ _).trans (Finset.union_subset_union (ih 0) (ih 1))
    | mul => exact (vars_mul _ _).trans (Finset.union_subset_union (ih 0) (ih 1))

/-- Semantic multilinearity of an arithmetic formula: every subformula computes a multilinear
polynomial. -/
@[expose] def FormulaIsMultilinear [CommSemiring F] : Formula (arithSignature F) n → Prop
  | .input _ => True
  | .gate op args =>
      IsMultilinearPoly (formulaPoly (.gate op args)) ∧ ∀ j, FormulaIsMultilinear (args j)

/-- Syntactic multilinearity of an arithmetic formula: at every product gate, the syntactic
variable sets of its two children are disjoint. -/
@[expose] def FormulaIsSyntacticMultilinear : Formula (arithSignature F) n → Prop
  | .input _ => True
  | .gate .mul args =>
      Disjoint (formulaVars (args 0)) (formulaVars (args 1)) ∧
        ∀ j, FormulaIsSyntacticMultilinear (args j)
  | .gate .add args => ∀ j, FormulaIsSyntacticMultilinear (args j)
  | .gate (.const _) _ => True

/-- A semantically multilinear formula computes a multilinear polynomial. -/
theorem FormulaIsMultilinear.isMultilinearPoly [CommSemiring F]
    {Φ : Formula (arithSignature F) n} (h : FormulaIsMultilinear Φ) :
    IsMultilinearPoly (formulaPoly Φ) := by
  cases Φ with
  | input i => exact isMultilinearPoly_X i
  | gate op args => exact h.1

/-- Every syntactic multilinear formula is semantically multilinear. -/
theorem FormulaIsSyntacticMultilinear.isMultilinear [CommSemiring F]
    {Φ : Formula (arithSignature F) n} (h : FormulaIsSyntacticMultilinear Φ) :
    FormulaIsMultilinear Φ := by
  induction Φ with
  | input i => trivial
  | gate op args ih =>
    cases op with
    | const c => exact ⟨isMultilinearPoly_C c, fun j => j.elim0⟩
    | add =>
      have hch : ∀ j, FormulaIsMultilinear (args j) := fun j => ih j (h j)
      exact ⟨(hch 0).isMultilinearPoly.add (hch 1).isMultilinearPoly, hch⟩
    | mul =>
      have hch : ∀ j, FormulaIsMultilinear (args j) := fun j => ih j (h.2 j)
      have hdisj : Disjoint (formulaPoly (args 0)).vars (formulaPoly (args 1)).vars :=
        h.1.mono (vars_formulaPoly_subset (args 0)) (vars_formulaPoly_subset (args 1))
      exact ⟨(hch 0).isMultilinearPoly.mul_of_disjoint_vars (hch 1).isMultilinearPoly hdisj, hch⟩

/-- Semantic multilinearity of an arithmetic circuit: every wire computes a multilinear
polynomial. -/
@[expose] def CircuitIsMultilinear [CommSemiring F] (c : Circuit (arithSignature F) n m) : Prop :=
  ∀ w : Wire n c.size,
    IsMultilinearPoly (c.program.trace (arithInterpretationWith F C) X w)

/-- Syntactic multilinearity of an arithmetic circuit: at every product gate, the input-variable
supports of its two input wires are disjoint. -/
@[expose] def CircuitIsSyntacticMultilinear (c : Circuit (arithSignature F) n m) : Prop :=
  ∀ k : Fin c.size,
    match c.program.lines k with
    | ⟨.mul, wires⟩ =>
        Disjoint (c.program.wireSupport (wires 0)) (c.program.wireSupport (wires 1))
    | _ => True

/-- Every variable in the polynomial carried by wire `w` lies in `p.wireSupport w`. -/
theorem vars_trace_subset_wireSupport [CommSemiring F] {g : ℕ}
    (p : Program (arithSignature F) n g) (w : Wire n g) :
    (p.trace (arithInterpretationWith F C) X w).vars ⊆ p.wireSupport w := by
  classical
  refine p.wire_induction (P := fun w =>
      (p.trace (arithInterpretationWith F C) X w).vars ⊆ p.wireSupport w)
    (input := fun i => ?_) (gate := fun k ih => ?_) w
  · rw [Program.trace_input, Program.wireSupport_input]
    exact vars_X_subset i
  · rw [Program.trace_gate]
    have hsup : p.wireSupport (.gate k) =
        Finset.univ.biUnion fun a => p.wireSupport ((p.lines k).wires a) :=
      p.trace_gate (supportInterpretation (arithSignature F) n) (fun i => {i}) k
    rw [hsup]
    generalize p.lines k = line at ih ⊢
    rcases line with ⟨op, wires⟩
    cases op with
    | const c => simp [arithInterpretationWith]
    | add =>
      simp only [arithInterpretationWith]
      refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · exact (ih 0).trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (0 : Fin 2)))
      · exact (ih 1).trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (1 : Fin 2)))
    | mul =>
      simp only [arithInterpretationWith]
      refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · exact (ih 0).trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (0 : Fin 2)))
      · exact (ih 1).trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (1 : Fin 2)))

/-- Every syntactic multilinear circuit is semantically multilinear. -/
theorem CircuitIsSyntacticMultilinear.isMultilinear [CommSemiring F]
    {c : Circuit (arithSignature F) n m} (h : CircuitIsSyntacticMultilinear c) :
    CircuitIsMultilinear c := by
  intro w
  refine c.program.wire_induction (P := fun w =>
      IsMultilinearPoly (c.program.trace (arithInterpretationWith F C) X w))
    (input := fun i => isMultilinearPoly_X i) (gate := fun k ih => ?_) w
  rw [Program.trace_gate]
  have hk := h k
  generalize c.program.lines k = line at ih hk ⊢
  rcases line with ⟨op, wires⟩
  cases op with
  | const c' => exact isMultilinearPoly_C c'
  | add =>
    simp only [arithInterpretationWith]
    exact (ih 0).add (ih 1)
  | mul =>
    simp only [arithInterpretationWith]
    have hdisj : Disjoint
        (c.program.trace (arithInterpretationWith F C) X (wires 0)).vars
        (c.program.trace (arithInterpretationWith F C) X (wires 1)).vars :=
      hk.mono (vars_trace_subset_wireSupport c.program (wires 0))
        (vars_trace_subset_wireSupport c.program (wires 1))
    exact (ih 0).mul_of_disjoint_vars (ih 1) hdisj

private def formulaReplaceZero [Zero F] (S : Finset (Fin n)) :
    Formula (arithSignature F) n → Formula (arithSignature F) n
  | .input i => if i ∈ S then .input i else .gate (.const 0) Fin.elim0
  | .gate .add args => .gate .add fun j => formulaReplaceZero S (args j)
  | .gate .mul args => .gate .mul fun j => formulaReplaceZero S (args j)
  | .gate (.const c) _ => .gate (.const c) Fin.elim0

private theorem nodeCount_formulaReplaceZero [Zero F] (S : Finset (Fin n))
    (Φ : Formula (arithSignature F) n) :
    (formulaReplaceZero S Φ).nodeCount = Φ.nodeCount := by
  induction Φ with
  | input i => dsimp [formulaReplaceZero]; split_ifs <;> simp
  | gate op args ih =>
    cases op with
    | add => simp [formulaReplaceZero, Fin.sum_univ_two, ih]
    | mul => simp [formulaReplaceZero, Fin.sum_univ_two, ih]
    | const c => simp [formulaReplaceZero]

private theorem formulaVars_formulaReplaceZero [Zero F] (S : Finset (Fin n))
    (Φ : Formula (arithSignature F) n) :
    formulaVars (formulaReplaceZero S Φ) = formulaVars Φ ∩ S := by
  classical
  induction Φ with
  | input i => dsimp [formulaReplaceZero]; split_ifs with h <;> simp [h]
  | gate op args ih =>
    cases op with
    | add => simp [formulaReplaceZero, ih, Finset.union_inter_distrib_right]
    | mul => simp [formulaReplaceZero, ih, Finset.union_inter_distrib_right]
    | const c => simp [formulaReplaceZero]

private theorem formulaIsSyntacticMultilinear_formulaReplaceZero [Zero F] (S : Finset (Fin n))
    {Φ : Formula (arithSignature F) n} (h : FormulaIsSyntacticMultilinear Φ) :
    FormulaIsSyntacticMultilinear (formulaReplaceZero S Φ) := by
  induction Φ with
  | input i => dsimp [formulaReplaceZero]; split_ifs <;> trivial
  | gate op args ih =>
    cases op with
    | const c => trivial
    | add => exact fun j => ih j (h j)
    | mul =>
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      rw [formulaVars_formulaReplaceZero, formulaVars_formulaReplaceZero]
      exact h.1.mono Finset.inter_subset_left Finset.inter_subset_left

private theorem formulaPoly_formulaReplaceZero [CommSemiring F] (S : Finset (Fin n))
    (Φ : Formula (arithSignature F) n) :
    formulaPoly (formulaReplaceZero S Φ) =
      MvPolynomial.aeval (fun i => if i ∈ S then (X i : MvPolynomial (Fin n) F) else 0)
        (formulaPoly Φ) := by
  induction Φ with
  | input i => dsimp [formulaReplaceZero]; split_ifs with h <;> simp [h]
  | gate op args ih =>
    cases op with
    | add => simp [formulaReplaceZero, ih, map_add]
    | mul => simp [formulaReplaceZero, ih, map_mul]
    | const c => simp [formulaReplaceZero]

private theorem formulaPoly_formulaReplaceZero_eq [CommSemiring F] {S : Finset (Fin n)}
    {Φ : Formula (arithSignature F) n} (hsub : (formulaPoly Φ).vars ⊆ S) :
    formulaPoly (formulaReplaceZero S Φ) = formulaPoly Φ := by
  rw [formulaPoly_formulaReplaceZero]
  have hEq : aeval (fun i => if i ∈ S then (X i : MvPolynomial (Fin n) F) else 0)
      (formulaPoly Φ) = aeval (X (R := F)) (formulaPoly Φ) := by
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    simp [hsub hi]
  rw [hEq, aeval_X_left_apply]

private theorem exists_syntactic_multilinear_strong [Field F]
    (Φ : Formula (arithSignature F) n) (hΦ : FormulaIsMultilinear Φ) :
    ∃ Φ' : Formula (arithSignature F) n,
      FormulaIsSyntacticMultilinear Φ' ∧
      Φ'.nodeCount = Φ.nodeCount ∧
      formulaPoly Φ' = formulaPoly Φ ∧
      formulaVars Φ' ⊆ (formulaPoly Φ).vars := by
  classical
  induction Φ with
  | input i =>
    refine ⟨.input i, trivial, rfl, rfl, ?_⟩
    simp [vars_X]
  | gate op args ih =>
    cases op with
    | const c =>
      refine ⟨.gate (.const c) Fin.elim0, trivial, by simp, ?_, by simp⟩
      rw [formulaPoly_const, formulaPoly_const]
    | add =>
      obtain ⟨f₀, hs₀, hc₀, hp₀, hv₀⟩ := ih 0 (hΦ.2 0)
      obtain ⟨f₁, hs₁, hc₁, hp₁, hv₁⟩ := ih 1 (hΦ.2 1)
      let Ψ : Formula (arithSignature F) n := .gate .add ![f₀, f₁]
      have hΨ_syn : FormulaIsSyntacticMultilinear Ψ := fun j => by
        fin_cases j <;> assumption
      have hΨ_cnt : Ψ.nodeCount = (Formula.gate (σ := arithSignature F) .add args).nodeCount := by
        simp [Ψ, Fin.sum_univ_two, hc₀, hc₁]
      have hΨ_poly : formulaPoly Ψ = formulaPoly (.gate .add args) := by
        simp [Ψ, hp₀, hp₁]
      let Φ' := formulaReplaceZero (formulaPoly (.gate .add args)).vars Ψ
      refine ⟨Φ', formulaIsSyntacticMultilinear_formulaReplaceZero _ hΨ_syn, ?_, ?_, ?_⟩
      · rw [nodeCount_formulaReplaceZero, hΨ_cnt]
      · rw [formulaPoly_formulaReplaceZero_eq (hΨ_poly ▸ Finset.Subset.rfl), hΨ_poly]
      · rw [formulaVars_formulaReplaceZero]
        exact Finset.inter_subset_right
    | mul =>
      obtain ⟨f₀, hs₀, hc₀, hp₀, hv₀⟩ := ih 0 (hΦ.2 0)
      obtain ⟨f₁, hs₁, hc₁, hp₁, hv₁⟩ := ih 1 (hΦ.2 1)
      have hmul_ml : IsMultilinearPoly (formulaPoly (args 0) * formulaPoly (args 1)) := by
        have h1 := hΦ.1
        rwa [formulaPoly_mul] at h1
      have hdisj_poly : Disjoint (formulaPoly (args 0)).vars (formulaPoly (args 1)).vars :=
        IsMultilinearPoly.disjoint_vars_of_mul hmul_ml
      have hdisj : Disjoint (formulaVars f₀) (formulaVars f₁) := hdisj_poly.mono hv₀ hv₁
      let Ψ : Formula (arithSignature F) n := .gate .mul ![f₀, f₁]
      have hΨ_syn : FormulaIsSyntacticMultilinear Ψ := ⟨hdisj, fun j => by
        fin_cases j <;> assumption⟩
      have hΨ_cnt : Ψ.nodeCount = (Formula.gate (σ := arithSignature F) .mul args).nodeCount := by
        simp [Ψ, Fin.sum_univ_two, hc₀, hc₁]
      have hΨ_poly : formulaPoly Ψ = formulaPoly (.gate .mul args) := by
        simp [Ψ, hp₀, hp₁]
      let Φ' := formulaReplaceZero (formulaPoly (.gate .mul args)).vars Ψ
      refine ⟨Φ', formulaIsSyntacticMultilinear_formulaReplaceZero _ hΨ_syn, ?_, ?_, ?_⟩
      · rw [nodeCount_formulaReplaceZero, hΨ_cnt]
      · rw [formulaPoly_formulaReplaceZero_eq (hΨ_poly ▸ Finset.Subset.rfl), hΨ_poly]
      · rw [formulaVars_formulaReplaceZero]
        exact Finset.inter_subset_right

/-- **Syntactic normalization of multilinear formulas**: over any field, every semantically
multilinear arithmetic formula can be converted into a syntactic multilinear formula of identical
node count computing the same formal polynomial. -/
theorem exists_syntactic_multilinear_formula [Field F] {Φ : Formula (arithSignature F) n}
    (hΦ : FormulaIsMultilinear Φ) :
    ∃ Φ' : Formula (arithSignature F) n,
      FormulaIsSyntacticMultilinear Φ' ∧
      Φ'.nodeCount = Φ.nodeCount ∧
      formulaPoly Φ' = formulaPoly Φ := by
  obtain ⟨Φ', hsyn, hcnt, hpoly, _⟩ := exists_syntactic_multilinear_strong Φ hΦ
  exact ⟨Φ', hsyn, hcnt, hpoly⟩

end FormulaAndCircuit

/-! ### Partial-derivatives matrix -/

section PartialDerivMatrix

/-- The multilinear monomial in `α ⊕ β` corresponding to subsets `S ⊆ α` and `T ⊆ β`. -/
@[expose] noncomputable def sumMonomial {α β : Type*} (S : Finset α) (T : Finset β) :
    (α ⊕ β) →₀ ℕ :=
  S.sum (fun i => Finsupp.single (Sum.inl i) 1) + T.sum (fun j => Finsupp.single (Sum.inr j) 1)

/-- The **partial-derivatives matrix** `M_f` of a polynomial `f` over a bipartite variable set
`α ⊕ β`: rows are indexed by subsets of `α`, columns by subsets of `β`, and entry `(S, T)` is the
coefficient of `∏_{i ∈ S} x_i · ∏_{j ∈ T} y_j` in `f`. -/
@[expose] noncomputable def partialDerivMatrix {α β R : Type*} [CommSemiring R]
    (f : MvPolynomial (α ⊕ β) R) : Matrix (Finset α) (Finset β) R :=
  Matrix.of fun S T => f.coeff (sumMonomial S T)

/-- Additivity of the partial-derivatives matrix. -/
theorem partialDerivMatrix_add {α β R : Type*} [CommSemiring R]
    (f₁ f₂ : MvPolynomial (α ⊕ β) R) :
    partialDerivMatrix (f₁ + f₂) = partialDerivMatrix f₁ + partialDerivMatrix f₂ := by
  ext S T
  simp [partialDerivMatrix]

/-- Subadditivity of partial-derivatives matrix rank. -/
theorem rank_partialDerivMatrix_add_le {α β F : Type*} [Fintype β] [Field F]
    (f₁ f₂ : MvPolynomial (α ⊕ β) F) :
    (partialDerivMatrix (f₁ + f₂)).rank ≤
      (partialDerivMatrix f₁).rank + (partialDerivMatrix f₂).rank := by
  rw [partialDerivMatrix_add]
  exact Matrix.rank_add_le _ _

private theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private theorem sumMonomial_inl {α β : Type*} [DecidableEq α] (S : Finset α) (T : Finset β)
    (i : α) : sumMonomial S T (.inl i) = if i ∈ S then 1 else 0 := by
  classical
  rw [sumMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply]
  have hT : ∑ j ∈ T, Finsupp.single (Sum.inr j : α ⊕ β) 1 (.inl i) = 0 :=
    Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by simp)
  rw [hT, add_zero]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; exact Finsupp.single_eq_of_ne (fun h => hai (Sum.inl.inj h).symm)
    · intro h; exact absurd hi h
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun a ha =>
      Finsupp.single_eq_of_ne (fun h => hi (Sum.inl.inj h ▸ ha))

private theorem sumMonomial_inr {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (j : β) : sumMonomial S T (.inr j) = if j ∈ T then 1 else 0 := by
  classical
  rw [sumMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply]
  have hS : ∑ i ∈ S, Finsupp.single (Sum.inl i : α ⊕ β) 1 (.inr j) = 0 :=
    Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by simp)
  rw [hS, zero_add]
  by_cases hj : j ∈ T
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact Finsupp.single_eq_of_ne (fun h => hbj (Sum.inr.inj h).symm)
    · intro h; exact absurd hj h
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb =>
      Finsupp.single_eq_of_ne (fun h => hj (Sum.inr.inj h ▸ hb))

private noncomputable def restrictedPDM {α β R : Type*} [CommSemiring R]
    (Y : Finset α) (Z : Finset β) (f : MvPolynomial (α ⊕ β) R) :
    Matrix {S : Finset α // S ⊆ Y} {T : Finset β // T ⊆ Z} R :=
  Matrix.of fun S T => f.coeff (sumMonomial S.1 T.1)

private theorem coeff_sumMonomial_eq_zero_of_not_subset {α β R : Type*}
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    {Y : Finset α} {Z : Finset β} {f : MvPolynomial (α ⊕ β) R}
    (hf : f.vars ⊆ Y.image Sum.inl ∪ Z.image Sum.inr)
    {S : Finset α} {T : Finset β} (hnot : ¬ (S ⊆ Y ∧ T ⊆ Z)) :
    f.coeff (sumMonomial S T) = 0 := by
  by_contra hne
  have hmem : sumMonomial S T ∈ f.support := mem_support_iff.mpr hne
  apply hnot
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h1 : sumMonomial S T (.inl i) ≠ 0 := by
      rw [sumMonomial_inl, ite_eq_left hi]; exact one_ne_zero
    have hv := hf (mem_vars_of_mem_support_of_ne_zero hmem h1)
    simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
      exists_false, or_false] at hv
    obtain ⟨i', hi', rfl⟩ := hv
    exact hi'
  · have h1 : sumMonomial S T (.inr j) ≠ 0 := by
      rw [sumMonomial_inr, ite_eq_left hj]; exact one_ne_zero
    have hv := hf (mem_vars_of_mem_support_of_ne_zero hmem h1)
    simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, false_or] at hv
    obtain ⟨j', hj', rfl⟩ := hv
    exact hj'

private theorem rank_partialDerivMatrix_eq_restricted {α β F : Type*}
    [Finite α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Field F] {Y : Finset α} {Z : Finset β} {f : MvPolynomial (α ⊕ β) F}
    (hf : f.vars ⊆ Y.image Sum.inl ∪ Z.image Sum.inr) :
    (partialDerivMatrix f).rank = (restrictedPDM Y Z f).rank := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine le_antisymm ?_ ?_
  · let P : Matrix (Finset α) {S : Finset α // S ⊆ Y} F :=
      Matrix.of fun S S' => if S = S'.1 then 1 else 0
    let Q : Matrix {T : Finset β // T ⊆ Z} (Finset β) F :=
      Matrix.of fun T' T => if T'.1 = T then 1 else 0
    have hfac : partialDerivMatrix f = P * restrictedPDM Y Z f * Q := by
      ext S T
      rw [Matrix.mul_apply]
      by_cases hT : T ⊆ Z
      · rw [Finset.sum_eq_single (⟨T, hT⟩ : {T' : Finset β // T' ⊆ Z})]
        · simp only [Q, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
          by_cases hS : S ⊆ Y
          · rw [Finset.sum_eq_single (⟨S, hS⟩ : {S' : Finset α // S' ⊆ Y})]
            · simp [P, partialDerivMatrix, restrictedPDM]
            · intro S' _ hne
              have : S ≠ S'.1 := fun h => hne (Subtype.ext h.symm)
              simp [P, this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hzero : ∑ S' : {S' : Finset α // S' ⊆ Y},
                P S S' * restrictedPDM Y Z f S' ⟨T, hT⟩ = 0 :=
              Finset.sum_eq_zero fun S' _ => by
                have : S ≠ S'.1 := fun h => hS (h ▸ S'.2)
                simp [P, this]
            rw [hzero]
            exact coeff_sumMonomial_eq_zero_of_not_subset hf fun h => hS h.1
        · intro T' _ hne
          have : T'.1 ≠ T := fun h => hne (Subtype.ext h)
          simp [Q, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : ∑ T' : {T' : Finset β // T' ⊆ Z},
            (P * restrictedPDM Y Z f) S T' * Q T' T = 0 :=
          Finset.sum_eq_zero fun T' _ => by
            have : T'.1 ≠ T := fun h => hT (h ▸ T'.2)
            simp [Q, this]
        rw [hzero]
        exact coeff_sumMonomial_eq_zero_of_not_subset hf fun h => hT h.2
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hsub : restrictedPDM Y Z f = (partialDerivMatrix f).submatrix Subtype.val Subtype.val :=
    rfl
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _

private def subsetUnionEquiv {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : Disjoint A B) :
    {S : Finset α // S ⊆ A ∪ B} ≃ {S₁ : Finset α // S₁ ⊆ A} × {S₂ : Finset α // S₂ ⊆ B} where
  toFun S := (⟨S.1 ∩ A, Finset.inter_subset_right⟩, ⟨S.1 ∩ B, Finset.inter_subset_right⟩)
  invFun p := ⟨p.1.1 ∪ p.2.1, Finset.union_subset_union p.1.2 p.2.2⟩
  left_inv S := by
    apply Subtype.ext
    dsimp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr S.2]
  right_inv p := by
    rcases p with ⟨⟨S₁, h₁⟩, ⟨S₂, h₂⟩⟩
    ext1 <;> apply Subtype.ext
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left h₂), Finset.union_empty]
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₂,
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left h₁), Finset.empty_union]

private theorem sumMonomial_union {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ S₂ : Finset α} {T₁ T₂ : Finset β} (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) :
    sumMonomial (S₁ ∪ S₂) (T₁ ∪ T₂) = sumMonomial S₁ T₁ + sumMonomial S₂ T₂ := by
  simp only [sumMonomial, Finset.sum_union hS, Finset.sum_union hT]
  ac_rfl

/-- **Exact rank multiplicativity of partial-derivatives matrices**: for polynomials `f₁, f₂` over
`α ⊕ β` with disjoint variable sets, `rank M_{f₁ · f₂} = rank M_{f₁} · rank M_{f₂}`. -/
theorem rank_partialDerivMatrix_mul_of_disjoint {α β F : Type*} [Finite α] [Fintype β] [Field F]
    {f₁ f₂ : MvPolynomial (α ⊕ β) F} (hdisj : Disjoint f₁.vars f₂.vars) :
    (partialDerivMatrix (f₁ * f₂)).rank =
      (partialDerivMatrix f₁).rank * (partialDerivMatrix f₂).rank := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let Y₁ : Finset α := Finset.univ.filter fun i => Sum.inl i ∈ f₁.vars
  let Z₁ : Finset β := Finset.univ.filter fun j => Sum.inr j ∈ f₁.vars
  let Y₂ : Finset α := Finset.univ.filter fun i => Sum.inl i ∈ f₂.vars
  let Z₂ : Finset β := Finset.univ.filter fun j => Sum.inr j ∈ f₂.vars
  have hY : Disjoint Y₁ Y₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Y₁, Y₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact Finset.disjoint_left.mp hdisj hi1 hi2
  have hZ : Disjoint Z₁ Z₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Z₁, Z₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact Finset.disjoint_left.mp hdisj hj1 hj2
  have hf₁ : f₁.vars ⊆ Y₁.image Sum.inl ∪ Z₁.image Sum.inr := by
    intro v hv
    cases v with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [Y₁, hv], rfl⟩)
    | inr j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [Z₁, hv], rfl⟩)
  have hf₂ : f₂.vars ⊆ Y₂.image Sum.inl ∪ Z₂.image Sum.inr := by
    intro v hv
    cases v with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [Y₂, hv], rfl⟩)
    | inr j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [Z₂, hv], rfl⟩)
  have hf₁₂ : (f₁ * f₂).vars ⊆ (Y₁ ∪ Y₂).image Sum.inl ∪ (Z₁ ∪ Z₂).image Sum.inr := by
    refine (vars_mul f₁ f₂).trans ?_
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_union.mp (hf₁ h1) with hY1 | hZ1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hY1
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_union_left _ hi, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hZ1
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_union_left _ hj, rfl⟩)
    · rcases Finset.mem_union.mp (hf₂ h2) with hY2 | hZ2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hY2
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_union_right _ hi, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hZ2
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_union_right _ hj, rfl⟩)
  have hkron : restrictedPDM (Y₁ ∪ Y₂) (Z₁ ∪ Z₂) (f₁ * f₂) =
      (restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).submatrix
        (subsetUnionEquiv hY) (subsetUnionEquiv hZ) := by
    ext S T
    simp only [restrictedPDM, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      subsetUnionEquiv, Equiv.coe_fn_mk]
    set S₁ := S.1 ∩ Y₁
    set S₂ := S.1 ∩ Y₂
    set T₁ := T.1 ∩ Z₁
    set T₂ := T.1 ∩ Z₂
    have hSunion : S.1 = S₁ ∪ S₂ := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr S.2]
    have hTunion : T.1 = T₁ ∪ T₂ := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr T.2]
    have hSdisj : Disjoint S₁ S₂ := hY.mono Finset.inter_subset_right Finset.inter_subset_right
    have hTdisj : Disjoint T₁ T₂ := hZ.mono Finset.inter_subset_right Finset.inter_subset_right
    have hm : sumMonomial S.1 T.1 = sumMonomial S₁ T₁ + sumMonomial S₂ T₂ := by
      rw [hSunion, hTunion, sumMonomial_union hSdisj hTdisj]
    rw [hm, coeff_mul]
    rw [Finset.sum_eq_single (sumMonomial S₁ T₁, sumMonomial S₂ T₂)]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : f₁.coeff p.1 = 0
      · simp [h1]
      · by_cases h2 : f₂.coeff p.2 = 0
        · simp [h2]
        · exfalso
          apply hne
          have hsupp1 : p.1 ∈ f₁.support := mem_support_iff.mpr h1
          have hsupp2 : p.2 ∈ f₂.support := mem_support_iff.mpr h2
          have hp1_zero : ∀ v, v ∉ Y₁.image Sum.inl ∪ Z₁.image Sum.inr → p.1 v = 0 := by
            intro v hv; by_contra hv0
            exact hv (hf₁ (mem_vars_of_mem_support_of_ne_zero hsupp1 hv0))
          have hp2_zero : ∀ v, v ∉ Y₂.image Sum.inl ∪ Z₂.image Sum.inr → p.2 v = 0 := by
            intro v hv; by_contra hv0
            exact hv (hf₂ (mem_vars_of_mem_support_of_ne_zero hsupp2 hv0))
          have hm1_zero : ∀ v, v ∉ Y₁.image Sum.inl ∪ Z₁.image Sum.inr →
              sumMonomial S₁ T₁ v = 0 := by
            intro v hv
            cases v with
            | inl i =>
              rw [sumMonomial_inl]
              have hi : i ∉ S₁ := fun h => hv (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hi]
            | inr j =>
              rw [sumMonomial_inr]
              have hj : j ∉ T₁ := fun h => hv (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hj]
          have hm2_zero : ∀ v, v ∉ Y₂.image Sum.inl ∪ Z₂.image Sum.inr →
              sumMonomial S₂ T₂ v = 0 := by
            intro v hv
            cases v with
            | inl i =>
              rw [sumMonomial_inl]
              have hi : i ∉ S₂ := fun h => hv (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hi]
            | inr j =>
              rw [sumMonomial_inr]
              have hj : j ∉ T₂ := fun h => hv (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hj]
          have hdisj_img : Disjoint (Y₁.image Sum.inl ∪ Z₁.image Sum.inr)
              (Y₂.image Sum.inl ∪ Z₂.image Sum.inr) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            cases v with
            | inl i =>
              simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, reduceCtorEq,
                and_false, exists_false, or_false] at hv1 hv2
              obtain ⟨i1, hi1, rfl⟩ := hv1
              obtain ⟨i2, hi2, hEq⟩ := hv2
              exact Finset.disjoint_left.mp hY hi1 (hEq ▸ hi2)
            | inr j =>
              simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
                exists_false, Sum.inr.injEq, false_or] at hv1 hv2
              obtain ⟨j1, hj1, rfl⟩ := hv1
              obtain ⟨j2, hj2, hEq⟩ := hv2
              exact Finset.disjoint_left.mp hZ hj1 (hEq ▸ hj2)
          ext1
          · ext v
            have hv := congrArg (fun d : (α ⊕ β) →₀ ℕ => d v) hp
            simp only [Finsupp.add_apply] at hv
            by_cases h1v : v ∈ Y₁.image Sum.inl ∪ Z₁.image Sum.inr
            · have h2v : v ∉ Y₂.image Sum.inl ∪ Z₂.image Sum.inr :=
                Finset.disjoint_left.mp hdisj_img h1v
              rw [hp2_zero v h2v, hm2_zero v h2v, add_zero, add_zero] at hv
              exact hv
            · rw [hp1_zero v h1v, hm1_zero v h1v]
          · ext v
            have hv := congrArg (fun d : (α ⊕ β) →₀ ℕ => d v) hp
            simp only [Finsupp.add_apply] at hv
            by_cases h2v : v ∈ Y₂.image Sum.inl ∪ Z₂.image Sum.inr
            · have h1v : v ∉ Y₁.image Sum.inl ∪ Z₁.image Sum.inr :=
                Finset.disjoint_right.mp hdisj_img h2v
              rw [hp1_zero v h1v, hm1_zero v h1v, zero_add, zero_add] at hv
              exact hv
            · rw [hp2_zero v h2v, hm2_zero v h2v]
    · intro hnot
      rw [Finset.mem_antidiagonal] at hnot
      exact absurd rfl hnot
  have hsub_rank :
      ((restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).submatrix
        (subsetUnionEquiv hY) (subsetUnionEquiv hZ)).rank =
      (restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).rank := by
    refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
    have hback := Matrix.rank_submatrix_le
      ((restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).submatrix
        (subsetUnionEquiv hY) (subsetUnionEquiv hZ))
      (subsetUnionEquiv hY).symm (subsetUnionEquiv hZ).symm
    have hcompY : (subsetUnionEquiv hY) ∘ (subsetUnionEquiv hY).symm = id :=
      funext (subsetUnionEquiv hY).apply_symm_apply
    have hcompZ : (subsetUnionEquiv hZ) ∘ (subsetUnionEquiv hZ).symm = id :=
      funext (subsetUnionEquiv hZ).apply_symm_apply
    rw [Matrix.submatrix_submatrix, hcompY, hcompZ, Matrix.submatrix_id_id] at hback
    exact hback
  rw [rank_partialDerivMatrix_eq_restricted hf₁₂, hkron, hsub_rank,
    Matrix.rank_kronecker,
    rank_partialDerivMatrix_eq_restricted hf₁,
    rank_partialDerivMatrix_eq_restricted hf₂]

end PartialDerivMatrix

end Cslib.Circuits
