module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superpolynomial Lower Bound for Syntactically Multilinear Formulas

This module proves an explicit `n ^ (Ω(log n))` size lower bound for syntactically multilinear
binary arithmetic formulas computing full-rank multilinear polynomials over any field `F`. The
proof decomposes any syntactically multilinear formula into a sum of log-product polynomials
supported on pairwise disjoint blocks, bounds the partial-derivative matrix rank of each block
product via Kronecker factorization, and applies Littlewood–Offord anti-concentration to find a
balanced variable partition on which every summand has exponentially deficient rank.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.ArithFormula`: binary arithmetic formulas over
  variables `X` and ring `F`, with evaluation, variable set, leaf count, size, and syntactic
  multilinearity.
* `CslibFrontier.Computability.Circuit.Arithmetic.coeffMatrix`: partial-derivative / coefficient
  matrix `M_f(P)` for a 2-partition `f : X → Bool`.
* `CslibFrontier.Computability.Circuit.Arithmetic.IsFullRank`: multilinear polynomials whose
  coefficient matrix has full rank `2 ^ (|X| / 2)` for every balanced partition `f`.
* `CslibFrontier.Computability.Circuit.Arithmetic.IsBlockProd`: `t`-level log-product polynomials
  over pairwise disjoint blocks.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.formula_eq_sum_blockProd`: decomposition of any
  syntactically multilinear formula into at most `Φ.leaves` log-product polynomials.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_coeffMatrix_blockProd_le`: multi-block
  Kronecker rank upper bound for log-product polynomials under a balanced partition.
* `CslibFrontier.Computability.Circuit.Arithmetic.multilinear_formula_superpolynomial_lower_bound`:
  explicit `n ^ (c * Real.log n) ≤ Φ.size` lower bound (`c = 1/100`, `N₀ = 3 ^ 200`) for
  syntactically multilinear formulas computing full-rank polynomials over any field.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset MvPolynomial
open scoped Kronecker

/-! ### 0. Balanced Partitions, Coefficient Matrices, and Multilinear Formulas -/

/-- Map a Boolean label to `{-1, 1} ⊆ ℤ`. -/
@[expose] def signVal (b : Bool) : ℤ := if b then 1 else -1

/-- Discrepancy `∑ x ∈ S, signVal (f x)` of a 2-partition `f` on `S`. -/
@[expose] def partSum {X : Type*} (f : X → Bool) (S : Finset X) : ℤ := ∑ x ∈ S, signVal (f x)

private theorem partSum_eq_sum {X : Type*} (f : X → Bool) (S : Finset X) :
    partSum f S = ∑ x ∈ S, signVal (f x) := rfl

private theorem partSum_eq_two_mul_filter_sub_card {X : Type*} (f : X → Bool) (S : Finset X) :
    partSum f S = 2 * ((S.filter fun x => f x = true).card : ℤ) - (S.card : ℤ) := by
  unfold partSum; rw [← Finset.sum_filter_add_sum_filter_not S (fun x => f x = true)]
  have h1 : ∑ x ∈ S.filter (fun x => f x = true), signVal (f x) =
      ((S.filter (fun x => f x = true)).card : ℤ) := by
    have hfn : ∀ x ∈ S.filter (fun x => f x = true), signVal (f x) = 1 := fun x hx => by
      simp [(Finset.mem_filter.mp hx).2, signVal]
    rw [Finset.sum_congr rfl hfn]; simp
  have h2 : ∑ x ∈ S.filter (fun x => ¬ f x = true), signVal (f x) =
      -((S.filter (fun x => ¬ f x = true)).card : ℤ) := by
    have hfn : ∀ x ∈ S.filter (fun x => ¬ f x = true), signVal (f x) = -1 := fun x hx => by
      simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2, signVal]
    rw [Finset.sum_congr rfl hfn]; simp
  have hcard := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => f x = true)
  rw [h1, h2]; omega

/-- A partition `f : X → Bool` is balanced if its total discrepancy vanishes. -/
@[expose] def IsBalanced {X : Type*} [Fintype X] (f : X → Bool) : Prop := partSum f Finset.univ = 0

instance instDecidablePredIsBalanced {X : Type*} [Fintype X] :
    DecidablePred (IsBalanced (X := X)) := fun _ => inferInstanceAs (Decidable (_ = 0))

private theorem isBalanced_iff_card_filter {X : Type*} [Fintype X] (f : X → Bool) :
    IsBalanced f ↔ 2 * (Finset.univ.filter fun x => f x = true).card = Fintype.card X := by
  unfold IsBalanced; rw [partSum_eq_two_mul_filter_sub_card, Finset.card_univ]; omega

/-- The finite set of all balanced partitions of `X`. -/
@[expose] def balancedPartitions (X : Type*) [Fintype X] [DecidableEq X] : Finset (X → Bool) :=
  Finset.univ.filter IsBalanced

private theorem mem_balancedPartitions {X : Type*} [Fintype X] [DecidableEq X] {f : X → Bool} :
    f ∈ balancedPartitions X ↔ IsBalanced f := by simp [balancedPartitions]

private theorem balancedPartitions_nonempty_of_even {X : Type*} [Fintype X] [DecidableEq X]
    (heven : Even (Fintype.card X)) : (balancedPartitions X).Nonempty := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X))
    (n := m) (by rw [Finset.card_univ]; omega)
  refine ⟨fun x => decide (x ∈ S), mem_balancedPartitions.mpr ?_⟩
  rw [isBalanced_iff_card_filter]
  have : (Finset.univ.filter fun x : X => decide (x ∈ S) = true) = S := by ext x; simp
  rw [this, hScard]; omega

/-- A multivariate polynomial is multilinear if every variable has individual degree at most `1`. -/
@[expose] def IsMultilinear {X F : Type*} [CommSemiring F] (P : MvPolynomial X F) : Prop :=
  ∀ x : X, P.degreeOf x ≤ 1

/-- The multilinear monomial `∏ x ∈ S, X x` as an exponent vector in `X →₀ ℕ`. -/
@[expose] noncomputable def subsetMonomial {X : Type*} (S : Finset X) : X →₀ ℕ :=
  ∑ x ∈ S, Finsupp.single x 1

private theorem subsetMonomial_apply {X : Type*} [DecidableEq X] (S : Finset X) (x : X) :
    subsetMonomial S x = if x ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [subsetMonomial]
  | @insert a s ha ih =>
    rw [subsetMonomial, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      ← subsetMonomial, ih]
    by_cases hax : a = x <;> [subst hax; skip] <;> simp_all [Ne.symm]

/-- The partial-derivative / coefficient matrix `M_f(P)` for a partition `f : X → Bool`. -/
noncomputable def coeffMatrix {X F : Type*} [CommSemiring F]
    (f : X → Bool) (P : MvPolynomial X F) :
    Matrix (Finset {x : X // f x = true}) (Finset {x : X // f x = false}) F :=
  Matrix.of fun A B =>
    P.coeff (subsetMonomial (A.map (Function.Embedding.subtype _)) +
      subsetMonomial (B.map (Function.Embedding.subtype _)))

private theorem coeffMatrix_apply {X F : Type*} [CommSemiring F] (f : X → Bool)
    (P : MvPolynomial X F) (A : Finset {x : X // f x = true}) (B : Finset {x : X // f x = false}) :
    coeffMatrix f P A B = P.coeff (subsetMonomial (A.map (Function.Embedding.subtype _)) +
      subsetMonomial (B.map (Function.Embedding.subtype _))) := rfl

private theorem coeffMatrix_sum {ι X F : Type*} [CommSemiring F] (f : X → Bool) (s : Finset ι)
    (g : ι → MvPolynomial X F) : coeffMatrix f (∑ i ∈ s, g i) = ∑ i ∈ s, coeffMatrix f (g i) := by
  ext A B; simp [coeffMatrix_apply, Matrix.sum_apply]

/-- A multilinear polynomial `P ∈ F[X]` is full-rank if `M_f(P)` has rank `2 ^ (|X| / 2)` for
every balanced partition `f` of `X`. -/
@[expose] def IsFullRank {X F : Type*} [Fintype X] [Field F] (P : MvPolynomial X F) : Prop :=
  IsMultilinear P ∧
    ∀ f : X → Bool, IsBalanced f → (coeffMatrix f P).rank = 2 ^ (Fintype.card X / 2)

/-- Binary arithmetic formula over variables `X` and constants `F`. -/
inductive ArithFormula (X F : Type*) : Type _
  /-- A field constant leaf. -/
  | const (c : F) : ArithFormula X F
  /-- A variable leaf. -/
  | var (x : X) : ArithFormula X F
  /-- Sum gate. -/
  | add (f g : ArithFormula X F) : ArithFormula X F
  /-- Product gate. -/
  | mul (f g : ArithFormula X F) : ArithFormula X F

namespace ArithFormula

section API
variable {X F : Type*}

/-- Formal polynomial computed by an arithmetic formula. -/
@[expose] noncomputable def eval [CommSemiring F] : ArithFormula X F → MvPolynomial X F
  | const c => MvPolynomial.C c
  | var x => MvPolynomial.X x
  | add f g => f.eval + g.eval
  | mul f g => f.eval * g.eval

@[simp] theorem eval_const [CommSemiring F] (c : F) :
    (const c : ArithFormula X F).eval = MvPolynomial.C c := rfl
@[simp] theorem eval_var [CommSemiring F] (x : X) :
    (var x : ArithFormula X F).eval = MvPolynomial.X x := rfl
@[simp] theorem eval_add [CommSemiring F] (f g : ArithFormula X F) :
    (add f g).eval = f.eval + g.eval := rfl
@[simp] theorem eval_mul [CommSemiring F] (f g : ArithFormula X F) :
    (mul f g).eval = f.eval * g.eval := rfl

/-- Set of variables occurring syntactically in an arithmetic formula. -/
@[expose] def vars [DecidableEq X] : ArithFormula X F → Finset X
  | const _ => ∅
  | var x => {x}
  | add f g => f.vars ∪ g.vars
  | mul f g => f.vars ∪ g.vars

@[simp] theorem vars_const [DecidableEq X] (c : F) : (const c : ArithFormula X F).vars = ∅ := rfl
@[simp] theorem vars_var [DecidableEq X] (x : X) : (var x : ArithFormula X F).vars = {x} := rfl
@[simp] theorem vars_add [DecidableEq X] (f g : ArithFormula X F) :
    (add f g).vars = f.vars ∪ g.vars := rfl
@[simp] theorem vars_mul [DecidableEq X] (f g : ArithFormula X F) :
    (mul f g).vars = f.vars ∪ g.vars := rfl

/-- Number of nodes (size) of an arithmetic formula. -/
@[expose] def size : ArithFormula X F → ℕ
  | const _ | var _ => 1
  | add f g | mul f g => f.size + g.size + 1

/-- Number of leaves of an arithmetic formula. -/
@[expose] def leaves : ArithFormula X F → ℕ
  | const _ | var _ => 1
  | add f g | mul f g => f.leaves + g.leaves

@[simp] theorem leaves_const (c : F) : (const c : ArithFormula X F).leaves = 1 := rfl
@[simp] theorem leaves_var (x : X) : (var x : ArithFormula X F).leaves = 1 := rfl
@[simp] theorem leaves_add (f g : ArithFormula X F) : (add f g).leaves = f.leaves + g.leaves := rfl
@[simp] theorem leaves_mul (f g : ArithFormula X F) : (mul f g).leaves = f.leaves + g.leaves := rfl

theorem leaves_pos (Φ : ArithFormula X F) : 1 ≤ Φ.leaves := by induction Φ <;> simp <;> omega
theorem leaves_le_size (Φ : ArithFormula X F) : Φ.leaves ≤ Φ.size := by
  induction Φ <;> simp [size] <;> omega

/-- Syntactic multilinearity: at every multiplication gate, children have disjoint variables. -/
@[expose] def IsSyntacticMultilinear [DecidableEq X] : ArithFormula X F → Prop
  | const _ | var _ => True
  | add f g => f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear
  | mul f g => f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear ∧ Disjoint f.vars g.vars

@[simp] theorem isSyntacticMultilinear_const [DecidableEq X] (c : F) :
    (const c : ArithFormula X F).IsSyntacticMultilinear := trivial
@[simp] theorem isSyntacticMultilinear_var [DecidableEq X] (x : X) :
    (var x : ArithFormula X F).IsSyntacticMultilinear := trivial
theorem isSyntacticMultilinear_add_iff [DecidableEq X] (f g : ArithFormula X F) :
    (add f g).IsSyntacticMultilinear ↔ f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear :=
  Iff.rfl
theorem isSyntacticMultilinear_mul_iff [DecidableEq X] (f g : ArithFormula X F) :
    (mul f g).IsSyntacticMultilinear ↔
      f.IsSyntacticMultilinear ∧ g.IsSyntacticMultilinear ∧ Disjoint f.vars g.vars := Iff.rfl

theorem eval_mem_supported [DecidableEq X] [CommSemiring F] (Φ : ArithFormula X F) :
    Φ.eval ∈ MvPolynomial.supported F (Φ.vars : Set X) := by
  induction Φ with
  | const c => exact Subalgebra.algebraMap_mem _ c
  | var x =>
    rw [eval_var, MvPolynomial.supported_eq_adjoin_X]
    exact Algebra.subset_adjoin ⟨x, by simp, rfl⟩
  | add f g ihf ihg =>
    exact Subalgebra.add_mem _ (MvPolynomial.supported_mono (by simp) ihf)
      (MvPolynomial.supported_mono (by simp) ihg)
  | mul f g ihf ihg =>
    exact Subalgebra.mul_mem _ (MvPolynomial.supported_mono (by simp) ihf)
      (MvPolynomial.supported_mono (by simp) ihg)

end API
end ArithFormula

/-! ### 1. Option-Formula Helpers and Balanced Subtree Extraction -/

section SubtreeExtraction
variable {X F : Type*}

private noncomputable def optEval [CommSemiring F] : Option (ArithFormula X F) → MvPolynomial X F
  | none => 0 | some Φ => Φ.eval
private def optVars [DecidableEq X] : Option (ArithFormula X F) → Finset X
  | none => ∅ | some Φ => Φ.vars
private def optLeaves : Option (ArithFormula X F) → ℕ
  | none => 0 | some Φ => Φ.leaves
private def optML [DecidableEq X] : Option (ArithFormula X F) → Prop
  | none => True | some Φ => Φ.IsSyntacticMultilinear
private def optAdd : Option (ArithFormula X F) → Option (ArithFormula X F) →
    Option (ArithFormula X F)
  | none, b => b | a, none => a | some f, some g => some (.add f g)
private def optMul : Option (ArithFormula X F) → Option (ArithFormula X F) →
    Option (ArithFormula X F)
  | some f, some g => some (.mul f g) | _, _ => none

private theorem optEval_optAdd [CommSemiring F] (a b : Option (ArithFormula X F)) :
    optEval (optAdd a b) = optEval a + optEval b := by
  cases a <;> cases b <;> simp [optAdd, optEval]
private theorem optEval_optMul [CommSemiring F] (a b : Option (ArithFormula X F)) :
    optEval (optMul a b) = optEval a * optEval b := by
  cases a <;> cases b <;> simp [optMul, optEval]
private theorem optVars_optAdd [DecidableEq X] (a b : Option (ArithFormula X F)) :
    optVars (optAdd a b) ⊆ optVars a ∪ optVars b := by
  cases a <;> cases b <;> simp [optAdd, optVars]
private theorem optVars_optMul [DecidableEq X] (a b : Option (ArithFormula X F)) :
    optVars (optMul a b) ⊆ optVars a ∪ optVars b := by
  cases a <;> cases b <;> simp [optMul, optVars]
private theorem optLeaves_optAdd (a b : Option (ArithFormula X F)) :
    optLeaves (optAdd a b) = optLeaves a + optLeaves b := by
  cases a <;> cases b <;> simp [optAdd, optLeaves]
private theorem optLeaves_optMul (a b : Option (ArithFormula X F)) :
    optLeaves (optMul a b) ≤ optLeaves a + optLeaves b := by
  cases a <;> cases b <;> simp [optMul, optLeaves]
private theorem optML_optAdd [DecidableEq X] {a b : Option (ArithFormula X F)}
    (ha : optML a) (hb : optML b) : optML (optAdd a b) := by
  cases a <;> cases b <;> simp_all [optAdd, optML, ArithFormula.isSyntacticMultilinear_add_iff]
private theorem optML_optMul [DecidableEq X] {a b : Option (ArithFormula X F)}
    (ha : optML a) (hb : optML b) (hd : Disjoint (optVars a) (optVars b)) :
    optML (optMul a b) := by
  cases a <;> cases b <;>
    simp_all [optMul, optML, optVars, ArithFormula.isSyntacticMultilinear_mul_iff]

/-- Balanced subtree extraction: if a syntactically multilinear formula `Φ` uses strictly more than
`2m / 3` variables (with `3 ≤ m`), it splits as `Φ.eval = optEval R + Ψ.eval * Q` where
`m / 3 ≤ |Ψ.vars| ≤ 2m / 3`, `Q` is supported on `Φ.vars \ Ψ.vars`, and
`optLeaves R + Ψ.leaves ≤ Φ.leaves`. -/
private theorem extract_balanced_subtree {X F : Type*} [DecidableEq X] [CommSemiring F]
    {m : ℕ} (hm : 3 ≤ m) (Φ : ArithFormula X F)
    (hML : Φ.IsSyntacticMultilinear) (hgt : 2 * m / 3 < Φ.vars.card) :
    ∃ (Ψ : ArithFormula X F) (R : Option (ArithFormula X F)) (Q : MvPolynomial X F),
      Ψ.IsSyntacticMultilinear ∧
      Ψ.vars ⊆ Φ.vars ∧
      m / 3 ≤ Ψ.vars.card ∧
      Ψ.vars.card ≤ 2 * m / 3 ∧
      optML R ∧
      optVars R ⊆ Φ.vars ∧
      Q ∈ MvPolynomial.supported F ((Φ.vars \ Ψ.vars : Finset X) : Set X) ∧
      Φ.eval = optEval R + Ψ.eval * Q ∧
      optLeaves R + Ψ.leaves ≤ Φ.leaves := by
  induction Φ with
  | const c => simp at hgt
  | var x => simp at hgt; omega
  | add f g ihf ihg =>
    have hfML : f.IsSyntacticMultilinear := hML.1
    have hgML : g.IsSyntacticMultilinear := hML.2
    have hunion : (f.vars ∪ g.vars).card ≤ f.vars.card + g.vars.card := Finset.card_union_le _ _
    rw [ArithFormula.vars_add] at hgt
    have hor : m / 3 < f.vars.card ∨ m / 3 < g.vars.card := by omega
    rcases hor with hf_big | hg_big
    · by_cases hf_le : f.vars.card ≤ 2 * m / 3
      · refine ⟨f, some g, 1, hfML, Finset.subset_union_left, by omega, hf_le, hgML,
          Finset.subset_union_right, Subalgebra.one_mem _, ?_, ?_⟩
        · simp [optEval, add_comm]
        · simp [optLeaves, add_comm]
      · push Not at hf_le
        obtain ⟨Ψ, Rf, Qf, hΨML, hΨsub, hΨlo, hΨhi, hRfML, hRfsub, hQf, heval, hleaves⟩ :=
          ihf hfML hf_le
        refine ⟨Ψ, optAdd Rf (some g), Qf, hΨML, hΨsub.trans Finset.subset_union_left, hΨlo, hΨhi,
          optML_optAdd hRfML hgML,
          (optVars_optAdd Rf (some g)).trans
            (Finset.union_subset_union_left (by simpa [optVars] using hRfsub)),
          MvPolynomial.supported_mono ?_ hQf, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_add,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inl hx.1, hx.2⟩
        · rw [ArithFormula.eval_add, heval, optEval_optAdd, optEval]; ring
        · rw [optLeaves_optAdd, optLeaves, ArithFormula.leaves_add]; omega
    · by_cases hg_le : g.vars.card ≤ 2 * m / 3
      · refine ⟨g, some f, 1, hgML, Finset.subset_union_right, by omega, hg_le, hfML,
          Finset.subset_union_left, Subalgebra.one_mem _, ?_, ?_⟩
        · simp [optEval]
        · simp [optLeaves]
      · push Not at hg_le
        obtain ⟨Ψ, Rg, Qg, hΨML, hΨsub, hΨlo, hΨhi, hRgML, hRgsub, hQg, heval, hleaves⟩ :=
          ihg hgML hg_le
        refine ⟨Ψ, optAdd (some f) Rg, Qg, hΨML, hΨsub.trans Finset.subset_union_right, hΨlo, hΨhi,
          optML_optAdd hfML hRgML,
          (optVars_optAdd (some f) Rg).trans
            (Finset.union_subset_union_right (by simpa [optVars] using hRgsub)),
          MvPolynomial.supported_mono ?_ hQg, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_add,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inr hx.1, hx.2⟩
        · rw [ArithFormula.eval_add, heval, optEval_optAdd, optEval]; ring
        · rw [optLeaves_optAdd, optLeaves, ArithFormula.leaves_add]; omega
  | mul f g ihf ihg =>
    have hfML : f.IsSyntacticMultilinear := hML.1
    have hgML : g.IsSyntacticMultilinear := hML.2.1
    have hdisj : Disjoint f.vars g.vars := hML.2.2
    have hunion : (f.vars ∪ g.vars).card ≤ f.vars.card + g.vars.card := Finset.card_union_le _ _
    rw [ArithFormula.vars_mul] at hgt
    have hor : m / 3 < f.vars.card ∨ m / 3 < g.vars.card := by omega
    rcases hor with hf_big | hg_big
    · by_cases hf_le : f.vars.card ≤ 2 * m / 3
      · refine ⟨f, none, g.eval, hfML, Finset.subset_union_left, by omega, hf_le, trivial,
          Finset.empty_subset _, MvPolynomial.supported_mono ?_ g.eval_mem_supported, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_mul,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inr hx, Finset.disjoint_right.mp hdisj hx⟩
        · simp [optEval]
        · simp [optLeaves]
      · push Not at hf_le
        obtain ⟨Ψ, Rf, Qf, hΨML, hΨsub, hΨlo, hΨhi, hRfML, hRfsub, hQf, heval, hleaves⟩ :=
          ihf hfML hf_le
        refine ⟨Ψ, optMul Rf (some g), Qf * g.eval, hΨML, hΨsub.trans Finset.subset_union_left,
          hΨlo, hΨhi,
          optML_optMul hRfML hgML (Finset.disjoint_of_subset_left hRfsub hdisj),
          (optVars_optMul Rf (some g)).trans
            (Finset.union_subset_union_left (by simpa [optVars] using hRfsub)),
          Subalgebra.mul_mem _ (MvPolynomial.supported_mono ?_ hQf)
            (MvPolynomial.supported_mono ?_ g.eval_mem_supported),
          ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_mul,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inl hx.1, hx.2⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_mul,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inr hx, fun hxΨ => Finset.disjoint_right.mp hdisj hx (hΨsub hxΨ)⟩
        · rw [ArithFormula.eval_mul, heval, optEval_optMul, optEval]; ring
        · have hmul := optLeaves_optMul Rf (some g)
          change optLeaves (optMul Rf (some g)) ≤ optLeaves Rf + g.leaves at hmul
          change optLeaves (optMul Rf (some g)) + Ψ.leaves ≤ f.leaves + g.leaves
          omega
    · by_cases hg_le : g.vars.card ≤ 2 * m / 3
      · refine ⟨g, none, f.eval, hgML, Finset.subset_union_right, by omega, hg_le, trivial,
          Finset.empty_subset _, MvPolynomial.supported_mono ?_ f.eval_mem_supported, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_mul,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inl hx, Finset.disjoint_left.mp hdisj hx⟩
        · simp [optEval, mul_comm]
        · simp [optLeaves]
      · push Not at hg_le
        obtain ⟨Ψ, Rg, Qg, hΨML, hΨsub, hΨlo, hΨhi, hRgML, hRgsub, hQg, heval, hleaves⟩ :=
          ihg hgML hg_le
        refine ⟨Ψ, optMul (some f) Rg, f.eval * Qg, hΨML, hΨsub.trans Finset.subset_union_right,
          hΨlo, hΨhi,
          optML_optMul hfML hRgML (Finset.disjoint_of_subset_right hRgsub hdisj),
          (optVars_optMul (some f) Rg).trans
            (Finset.union_subset_union_right (by simpa [optVars] using hRgsub)),
          Subalgebra.mul_mem _ (MvPolynomial.supported_mono ?_ f.eval_mem_supported)
            (MvPolynomial.supported_mono ?_ hQg),
          ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_mul,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inl hx, fun hxΨ => Finset.disjoint_left.mp hdisj hx (hΨsub hxΨ)⟩
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sdiff, ArithFormula.vars_mul,
            Finset.mem_union] at hx ⊢
          exact ⟨Or.inr hx.1, hx.2⟩
        · rw [ArithFormula.eval_mul, heval, optEval_optMul, optEval]; ring
        · have hmul := optLeaves_optMul (some f) Rg
          change optLeaves (optMul (some f) Rg) ≤ f.leaves + optLeaves Rg at hmul
          change optLeaves (optMul (some f) Rg) + Ψ.leaves ≤ f.leaves + g.leaves
          omega

/-- A `t`-level log-product polynomial on variable set `S`: a product of `t + 1` polynomials
supported on pairwise disjoint blocks `B 0, ..., B t` partitioning `S`, where block `i` has size
at least `|S| / 3 ^ (i + 1)`. -/
@[expose] def IsBlockProd {X F : Type*} [DecidableEq X] [CommSemiring F]
    (S : Finset X) (t : ℕ) (P : MvPolynomial X F) : Prop :=
  ∃ (B : Fin (t + 1) → Finset X) (Q : Fin (t + 1) → MvPolynomial X F),
    (Pairwise fun i j => Disjoint (B i) (B j)) ∧
    Finset.univ.biUnion B = S ∧
    (∀ i : Fin (t + 1), S.card / 3 ^ (i.val + 1) ≤ (B i).card) ∧
    (∀ i : Fin (t + 1), Q i ∈ MvPolynomial.supported F (B i : Set X)) ∧
    P = ∏ i : Fin (t + 1), Q i

private theorem isBlockProd_cons {X F : Type*} [DecidableEq X] [CommSemiring F]
    {S A : Finset X} {t : ℕ} {P Q : MvPolynomial X F}
    (hAS : A ⊆ S) (hAlo : S.card / 3 ≤ A.card) (hAhi : A.card ≤ 2 * S.card / 3)
    (hP : IsBlockProd A t P)
    (hQ : Q ∈ MvPolynomial.supported F ((S \ A : Finset X) : Set X)) :
    IsBlockProd S (t + 1) (P * Q) := by
  obtain ⟨B, Qs, hdisj, hunion, hcard, hsupp, hPeq⟩ := hP
  let B' : Fin (t + 2) → Finset X := Fin.cons (S \ A) B
  let Q' : Fin (t + 2) → MvPolynomial X F := Fin.cons Q Qs
  refine ⟨B', Q', ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
      simp only [B', Fin.cons_zero, Fin.cons_succ]
      have hsub : B j' ⊆ A := by
        rw [← hunion]; exact Finset.subset_biUnion_of_mem B (Finset.mem_univ j')
      exact Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint
    · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
      · simp only [B', Fin.cons_zero, Fin.cons_succ]
        have hsub : B i' ⊆ A := by
          rw [← hunion]; exact Finset.subset_biUnion_of_mem B (Finset.mem_univ i')
        exact (Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint).symm
      · simp only [B', Fin.cons_succ]
        exact hdisj (fun heq => h (congrArg Fin.succ heq))
  · ext x
    simp only [B', Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun hi0 => ?_) (fun i' hi' => ?_) i hi
      · simp only [Fin.cons_zero] at hi0; exact (Finset.mem_sdiff.mp hi0).1
      · simp only [Fin.cons_succ] at hi'
        exact hAS (hunion ▸ Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hi'⟩)
    · intro hx
      by_cases hxA : x ∈ A
      · rw [← hunion, Finset.mem_biUnion] at hxA
        obtain ⟨i', _, hi'⟩ := hxA
        exact ⟨i'.succ, by simpa using hi'⟩
      · exact ⟨0, by simp [Finset.mem_sdiff, hx, hxA]⟩
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [B', Fin.cons_zero, Fin.val_zero, zero_add, pow_one]
      rw [Finset.card_sdiff_of_subset hAS]; omega
    · simp only [B', Fin.cons_succ, Fin.val_succ]
      have h1 : S.card / 3 ^ (i'.val + 1 + 1) = (S.card / 3) / 3 ^ (i'.val + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [h1]
      exact (Nat.div_le_div_right hAlo).trans (hcard i')
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B', Q'] using hQ
    · simpa [B', Q'] using hsupp i'
  · rw [Fin.prod_univ_succ]
    simp only [Q', Fin.cons_zero, Fin.cons_succ]
    rw [hPeq, mul_comm]

/-- **Log-product decomposition**: if `Φ` is a syntactically multilinear formula with
`Φ.vars ⊆ S` and `3 ^ (t + 1) ≤ S.card`, then `Φ.eval` is a sum of at most `Φ.leaves`
`t`-level log-product polynomials on `S`. -/
theorem formula_eq_sum_blockProd {X F : Type*} [DecidableEq X] [CommSemiring F] :
    ∀ (t : ℕ) (S : Finset X), 3 ^ (t + 1) ≤ S.card →
      ∀ (Φ : ArithFormula X F), Φ.IsSyntacticMultilinear → Φ.vars ⊆ S →
        ∃ (k : ℕ) (P : Fin k → MvPolynomial X F),
          k ≤ Φ.leaves ∧ (∀ j, IsBlockProd S t (P j)) ∧ Φ.eval = ∑ j, P j := by
  intro t
  induction t with
  | zero =>
    intro S _ Φ _ hsub
    refine ⟨1, fun _ => Φ.eval, Φ.leaves_pos, fun _ => ?_, by simp⟩
    refine ⟨fun _ => S, fun _ => Φ.eval, fun i j h => absurd (Fin.ext (by omega)) h,
      by ext x; simp, fun i => by simp; omega,
      fun _ => MvPolynomial.supported_mono (Finset.coe_subset.mpr hsub) Φ.eval_mem_supported,
      by simp⟩
  | succ t ih_t =>
    intro S hS Φ
    -- Inner strong induction on `Φ.leaves`.
    have haux : ∀ L : ℕ, ∀ Φ : ArithFormula X F, Φ.leaves ≤ L →
        Φ.IsSyntacticMultilinear → Φ.vars ⊆ S →
        ∃ (k : ℕ) (P : Fin k → MvPolynomial X F),
          k ≤ Φ.leaves ∧ (∀ j, IsBlockProd S (t + 1) (P j)) ∧ Φ.eval = ∑ j, P j := by
      intro L
      induction L with
      | zero => intro Φ hL; have := Φ.leaves_pos; omega
      | succ L ih_L =>
        intro Φ hL hML hsub
        have hS3 : 3 ≤ S.card := by
          have : 3 ^ 1 ≤ 3 ^ (t + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          simp only [pow_one] at this
          omega
        by_cases hsmall : Φ.vars.card ≤ 2 * S.card / 3
        · -- Extend `Φ.vars` to a subset `A ⊆ S` of size `2 * S.card / 3`.
          have hneed : 2 * S.card / 3 - Φ.vars.card ≤ (S \ Φ.vars).card := by
            rw [Finset.card_sdiff_of_subset hsub]; omega
          obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hneed
          let A : Finset X := Φ.vars ∪ E
          have hdisjE : Disjoint Φ.vars E :=
            Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
          have hAS : A ⊆ S := Finset.union_subset hsub (hEsub.trans Finset.sdiff_subset)
          have hAcard : A.card = 2 * S.card / 3 := by
            rw [Finset.card_union_of_disjoint hdisjE, hEcard]; omega
          have hAlo : S.card / 3 ≤ A.card := by omega
          have hAhi : A.card ≤ 2 * S.card / 3 := by omega
          have hA_pow : 3 ^ (t + 1) ≤ A.card := by
            have h1 : 3 ^ (t + 1) * 3 ≤ S.card := by simpa [pow_succ] using hS
            have h2 : 3 ^ (t + 1) ≤ S.card / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr h1
            omega
          obtain ⟨k, P, hk, hP, hsum⟩ :=
            ih_t A hA_pow Φ hML Finset.subset_union_left
          refine ⟨k, fun j => P j * 1, hk, fun j =>
            isBlockProd_cons hAS hAlo hAhi (hP j) (Subalgebra.one_mem _), ?_⟩
          simp [hsum]
        · push Not at hsmall
          obtain ⟨Ψ, R, Q, hΨML, hΨsub, hΨlo, hΨhi, hRML, hRsub, hQ, heval, hleaves⟩ :=
            extract_balanced_subtree hS3 Φ hML hsmall
          have hΨS : Ψ.vars ⊆ S := hΨsub.trans hsub
          have hΨ_pow : 3 ^ (t + 1) ≤ Ψ.vars.card := by
            have h1 : 3 ^ (t + 1) * 3 ≤ S.card := by simpa [pow_succ] using hS
            have h2 : 3 ^ (t + 1) ≤ S.card / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr h1
            omega
          obtain ⟨k₁, P₁, hk₁, hP₁, hsum₁⟩ := ih_t Ψ.vars hΨ_pow Ψ hΨML Subset.rfl
          have hQS : Q ∈ MvPolynomial.supported F ((S \ Ψ.vars : Finset X) : Set X) :=
            MvPolynomial.supported_mono (by
              intro x hx
              simp only [Finset.mem_coe, Finset.mem_sdiff] at hx ⊢
              exact ⟨hsub hx.1, hx.2⟩) hQ
          -- Decompose `R`.
          have hR_decomp : ∃ (k₂ : ℕ) (P₂ : Fin k₂ → MvPolynomial X F),
              k₂ ≤ optLeaves R ∧ (∀ j, IsBlockProd S (t + 1) (P₂ j)) ∧ optEval R = ∑ j, P₂ j := by
            cases R with
            | none => exact ⟨0, Fin.elim0, le_rfl, fun j => j.elim0, by simp [optEval]⟩
            | some R' =>
              have hR'L : R'.leaves ≤ L := by
                have := Ψ.leaves_pos; simp only [optLeaves] at hleaves; omega
              exact ih_L R' hR'L hRML (hRsub.trans hsub)
          obtain ⟨k₂, P₂, hk₂, hP₂, hsum₂⟩ := hR_decomp
          refine ⟨k₂ + k₁, Fin.append P₂ (fun j => P₁ j * Q), by omega, ?_, ?_⟩
          · intro j
            refine Fin.addCases (fun j₂ => ?_) (fun j₁ => ?_) j
            · simpa using hP₂ j₂
            · simpa using isBlockProd_cons hΨS hΨlo hΨhi (hP₁ j₁) hQS
          · rw [heval, hsum₂, hsum₁, Finset.sum_mul, Fin.sum_univ_add]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by simp
    exact haux Φ.leaves Φ le_rfl

end SubtreeExtraction

/-! ### 2. Multi-Block Kronecker Rank Bound and Anti-Concentration -/

section MultiBlockRank

/-- Multi-block Kronecker rank bound: if `P` is a product of polynomials supported on pairwise
disjoint blocks `B 0, ..., B t` partitioning `Finset.univ`, then for any balanced partition `f`,
`rank(M_f(P)) ≤ 2 ^ (|X| / 2 - (∑ i, |f(B i)|) / 2)`. -/
theorem rank_coeffMatrix_blockProd_le {X F : Type*} [Fintype X] [DecidableEq X] [Field F]
    {t : ℕ} {B : Fin (t + 1) → Finset X} {Q : Fin (t + 1) → MvPolynomial X F}
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hunion : Finset.univ.biUnion B = Finset.univ)
    (hsupp : ∀ i, Q i ∈ MvPolynomial.supported F (B i : Set X))
    {f : X → Bool} (hf : IsBalanced f) :
    (coeffMatrix f (∏ i : Fin (t + 1), Q i)).rank ≤
      2 ^ (Fintype.card X / 2 - (∑ i : Fin (t + 1), (partSum f (B i)).natAbs) / 2) := by
  classical
  -- Prove by induction on `k ≤ t + 1` using `rank_coeffMatrix_mul_le`-style splitting?
  -- Even simpler: prove for any `P₁, P₂` supported on `S₁, S₂` with `S₁ ∪ S₂ = univ`, `Disjoint S₁
  -- S₂`,
  -- Wait: we can induct on `k` directly on `coeffMatrixOn`! Actually `rank_coeffMatrix_mul_le`
  -- already
  -- exists in `Defs.lean` for 2 blocks; let's prove a clean recursive Kronecker bound for `k`
  -- blocks
  -- by defining `coeffMatrixOnS` on a finset `S : Finset X`!
  let coeffOn (S : Finset X) (R : MvPolynomial X F) :
      Matrix (Finset {x : X // x ∈ S ∧ f x = true}) (Finset {x : X // x ∈ S ∧ f x = false}) F :=
    Matrix.of fun A B =>
      R.coeff (subsetMonomial (A.map (Function.Embedding.subtype _)) +
        subsetMonomial (B.map (Function.Embedding.subtype _)))
  have hcard : ∀ (S : Finset X) (b : Bool),
      Fintype.card (Finset {x : X // x ∈ S ∧ f x = b}) = 2 ^ (S.filter fun x => f x = b).card := by
    intro S b
    rw [Fintype.card_finset]
    congr 1
    rw [← Fintype.card_coe (S.filter fun x => f x = b)]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrank_single : ∀ (S : Finset X) (R : MvPolynomial X F),
      (coeffOn S R).rank ≤
        2 ^ min (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card := by
    intro S R
    rcases le_total (S.filter fun x => f x = true).card (S.filter fun x => f x = false).card
      with hle | hle
    · rw [min_eq_left hle, ← hcard S true]; exact Matrix.rank_le_card_height _
    · rw [min_eq_right hle, ← hcard S false]; exact Matrix.rank_le_card_width _
  have hcoeff_mul : ∀ {S₁ S₂ : Finset X} {R₁ R₂ : MvPolynomial X F},
      Disjoint S₁ S₂ →
      R₁ ∈ MvPolynomial.supported F (S₁ : Set X) →
      R₂ ∈ MvPolynomial.supported F (S₂ : Set X) →
      (coeffOn (S₁ ∪ S₂) (R₁ * R₂)).rank ≤ (coeffOn S₁ R₁).rank * (coeffOn S₂ R₂).rank := by
    intro S₁ S₂ R₁ R₂ hdj hR₁ hR₂
    let eRow : Finset {x : X // x ∈ S₁ ∪ S₂ ∧ f x = true} →
        Finset {x : X // x ∈ S₁ ∧ f x = true} × Finset {x : X // x ∈ S₂ ∧ f x = true} :=
      fun A =>
        (Finset.univ.filter fun x =>
          (⟨x.1, Finset.mem_union_left S₂ x.2.1, x.2.2⟩ : {x : X // x ∈ S₁ ∪ S₂ ∧ f x = true}) ∈ A,
         Finset.univ.filter fun x =>
          (⟨x.1, Finset.mem_union_right S₁ x.2.1, x.2.2⟩ : {x : X // x ∈ S₁ ∪ S₂ ∧ f x = true}) ∈ A)
    let eCol : Finset {x : X // x ∈ S₁ ∪ S₂ ∧ f x = false} →
        Finset {x : X // x ∈ S₁ ∧ f x = false} × Finset {x : X // x ∈ S₂ ∧ f x = false} :=
      fun B =>
        (Finset.univ.filter fun x =>
          (⟨x.1, Finset.mem_union_left S₂ x.2.1, x.2.2⟩ : {x : X // x ∈ S₁ ∪ S₂ ∧ f x = false}) ∈ B,
         Finset.univ.filter fun x =>
          (⟨x.1, Finset.mem_union_right S₁ x.2.1, x.2.2⟩ : {x : X // x ∈ S₁ ∪ S₂ ∧
            f x = false}) ∈ B)
    have hsub : coeffOn (S₁ ∪ S₂) (R₁ * R₂) =
        (coeffOn S₁ R₁ ⊗ₖ coeffOn S₂ R₂).submatrix eRow eCol := by
      ext A B
      simp only [coeffOn, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
      set mA1 := subsetMonomial ((eRow A).1.map (Function.Embedding.subtype _))
      set mA2 := subsetMonomial ((eRow A).2.map (Function.Embedding.subtype _))
      set mB1 := subsetMonomial ((eCol B).1.map (Function.Embedding.subtype _))
      set mB2 := subsetMonomial ((eCol B).2.map (Function.Embedding.subtype _))
      have hsplit : subsetMonomial (A.map (Function.Embedding.subtype _)) +
          subsetMonomial (B.map (Function.Embedding.subtype _)) = (mA1 + mB1) + (mA2 + mB2) := by
        ext x
        simp only [Finsupp.add_apply, subsetMonomial_apply, Finset.mem_map,
          Function.Embedding.coe_subtype, eRow, eCol, mA1, mA2, mB1, mB2, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases hx1 : x ∈ S₁
        · have hx2 : x ∉ S₂ := Finset.disjoint_left.mp hdj hx1
          by_cases hfx : f x = true <;> simp [hx1, hx2, hfx]
        · by_cases hx2 : x ∈ S₂
          · by_cases hfx : f x = true <;> simp [hx1, hx2, hfx]
          · have hnot : x ∉ S₁ ∪ S₂ := by simp [hx1, hx2]
            have hA : ¬ ∃ a ∈ A, a.1 = x := by rintro ⟨a, _, rfl⟩; exact hnot a.2.1
            have hB : ¬ ∃ b ∈ B, b.1 = x := by rintro ⟨b, _, rfl⟩; exact hnot b.2.1
            simp [hx1, hx2, hA, hB]
      rw [hsplit]
      -- Compute `(R₁ * R₂).coeff ((mA1 + mB1) + (mA2 + mB2))` via `as_sum` without `antidiagonal`.
      have hR₁_zero : ∀ d ∈ R₁.support, ∀ x, d x ≠ 0 → x ∈ S₁ := by
        intro d hd x hdx
        exact MvPolynomial.mem_supported.mp hR₁ (Finset.mem_coe.mpr
          ((MvPolynomial.mem_vars_iff_mem_support x).mpr
            ⟨d, hd, Finsupp.mem_support_iff.mpr hdx⟩))
      have hR₂_zero : ∀ e ∈ R₂.support, ∀ x, e x ≠ 0 → x ∈ S₂ := by
        intro e he x hex
        exact MvPolynomial.mem_supported.mp hR₂ (Finset.mem_coe.mpr
          ((MvPolynomial.mem_vars_iff_mem_support x).mpr
            ⟨e, he, Finsupp.mem_support_iff.mpr hex⟩))
      have hm1 : ∀ x, (mA1 + mB1) x ≠ 0 → x ∈ S₁ := by
        intro x hx
        simp only [Finsupp.add_apply, subsetMonomial_apply, mA1, mB1, Finset.mem_map,
          Function.Embedding.coe_subtype] at hx
        by_contra hnot
        have h1 : ¬ ∃ a ∈ (eRow A).1, a.1 = x := by rintro ⟨a, _, rfl⟩; exact hnot a.2.1
        have h2 : ¬ ∃ b ∈ (eCol B).1, b.1 = x := by rintro ⟨b, _, rfl⟩; exact hnot b.2.1
        simp [h1, h2] at hx
      have hm2 : ∀ x, (mA2 + mB2) x ≠ 0 → x ∈ S₂ := by
        intro x hx
        simp only [Finsupp.add_apply, subsetMonomial_apply, mA2, mB2, Finset.mem_map,
          Function.Embedding.coe_subtype] at hx
        by_contra hnot
        have h1 : ¬ ∃ a ∈ (eRow A).2, a.1 = x := by rintro ⟨a, _, rfl⟩; exact hnot a.2.1
        have h2 : ¬ ∃ b ∈ (eCol B).2, b.1 = x := by rintro ⟨b, _, rfl⟩; exact hnot b.2.1
        simp [h1, h2] at hx
      conv_lhs => rw [R₁.as_sum, R₂.as_sum]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      have huniq : ∀ d ∈ R₁.support, ∀ e ∈ R₂.support,
          d + e = (mA1 + mB1) + (mA2 + mB2) ↔ d = mA1 + mB1 ∧ e = mA2 + mB2 := by
        intro d hd e he
        constructor
        · intro heq
          have hd1 : d = mA1 + mB1 := by
            ext x
            have hsum : d x + e x = (mA1 + mB1) x + (mA2 + mB2) x := by
              simpa only [Finsupp.add_apply] using congrArg (fun g : X →₀ ℕ => g x) heq
            by_cases hx1 : x ∈ S₁
            · have hx2 : x ∉ S₂ := Finset.disjoint_left.mp hdj hx1
              have he0 : e x = 0 := by by_contra h; exact hx2 (hR₂_zero e he x h)
              have hm20 : (mA2 + mB2) x = 0 := by by_contra h; exact hx2 (hm2 x h)
              omega
            · have hd0 : d x = 0 := by by_contra h; exact hx1 (hR₁_zero d hd x h)
              have hm10 : (mA1 + mB1) x = 0 := by by_contra h; exact hx1 (hm1 x h)
              omega
          exact ⟨hd1, add_left_cancel (hd1 ▸ heq)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      calc ∑ d ∈ R₁.support, ∑ e ∈ R₂.support,
            (if d + e = (mA1 + mB1) + (mA2 + mB2) then R₁.coeff d * R₂.coeff e else 0)
          = ∑ d ∈ R₁.support, ∑ e ∈ R₂.support,
              (if d = mA1 + mB1 ∧ e = mA2 + mB2 then R₁.coeff d * R₂.coeff e else 0) :=
            Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => by
              rw [if_congr (huniq d hd e he) rfl rfl]
        _ = ∑ d ∈ R₁.support, if d = mA1 + mB1 then
              (∑ e ∈ R₂.support, if e = mA2 + mB2 then R₁.coeff d * R₂.coeff e else 0) else 0 :=
            Finset.sum_congr rfl fun d _ => by by_cases hd : d = mA1 + mB1 <;> simp [hd]
        _ = R₁.coeff (mA1 + mB1) * R₂.coeff (mA2 + mB2) := by
            by_cases h1 : mA1 + mB1 ∈ R₁.support
            · rw [Finset.sum_ite_eq']; simp only [h1, ↓reduceIte]
              by_cases h2 : mA2 + mB2 ∈ R₂.support
              · rw [Finset.sum_ite_eq']; simp only [h2, ↓reduceIte]
              · rw [Finset.sum_ite_eq']; simp only [h2, ↓reduceIte]
                rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
            · rw [Finset.sum_ite_eq']; simp only [h1, ↓reduceIte]
              rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    calc (coeffOn (S₁ ∪ S₂) (R₁ * R₂)).rank
        = ((coeffOn S₁ R₁ ⊗ₖ coeffOn S₂ R₂).submatrix eRow eCol).rank := by rw [hsub]
      _ ≤ (coeffOn S₁ R₁ ⊗ₖ coeffOn S₂ R₂).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ (coeffOn S₁ R₁).rank * (coeffOn S₂ R₂).rank := Matrix.rank_kronecker_le _ _
  -- Induct over subsets `I : Finset (Fin (t + 1))`.
  have hind : ∀ I : Finset (Fin (t + 1)),
      (coeffOn (I.biUnion B) (∏ i ∈ I, Q i)).rank ≤
        ∏ i ∈ I, 2 ^ min ((B i).filter fun x => f x = true).card
          ((B i).filter fun x => f x = false).card := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.biUnion_empty, Finset.prod_empty]
      exact (hrank_single ∅ 1).trans_eq (by simp)
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert ha, Finset.prod_insert ha]
      have hdj : Disjoint (B a) (s.biUnion B) := by
        rw [Finset.disjoint_right]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_right.mp (hdisj (show a ≠ j from fun heq => ha (heq ▸ hj))) hxj
      have hprod_supp : ∏ i ∈ s,
        Q i ∈ MvPolynomial.supported F ((s.biUnion B : Finset X) : Set X) :=
        Subalgebra.prod_mem _ fun i hi =>
          MvPolynomial.supported_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem B hi))
            (hsupp i)
      calc (coeffOn (B a ∪ s.biUnion B) (Q a * ∏ i ∈ s, Q i)).rank
          ≤ (coeffOn (B a) (Q a)).rank * (coeffOn (s.biUnion B) (∏ i ∈ s, Q i)).rank :=
            hcoeff_mul hdj (hsupp a) hprod_supp
        _ ≤ 2 ^ min ((B a).filter fun x => f x = true).card ((B a).filter fun x => f x =
          false).card *
              ∏ i ∈ s, 2 ^ min ((B i).filter fun x => f x = true).card
                ((B i).filter fun x => f x = false).card :=
            Nat.mul_le_mul (hrank_single (B a) (Q a)) ih
  have hall := hind Finset.univ
  rw [hunion] at hall
  -- Relate `coeffMatrix f P` to `coeffOn Finset.univ P` via a bijection on indices.
  let eR : Finset {x : X // f x = true} →
    Finset {x : X // x ∈ (Finset.univ : Finset X) ∧ f x = true} :=
    fun A => A.map ⟨fun x => ⟨x.1, Finset.mem_univ _, x.2⟩,
      fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let eC : Finset {x : X // f x = false} →
    Finset {x : X // x ∈ (Finset.univ : Finset X) ∧ f x = false} :=
    fun B => B.map ⟨fun x => ⟨x.1, Finset.mem_univ _, x.2⟩,
      fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have heq_mat : coeffMatrix f (∏ i : Fin (t + 1), Q i) =
      (coeffOn Finset.univ (∏ i : Fin (t + 1), Q i)).submatrix eR eC := by
    ext A B
    simp only [coeffMatrix_apply, Matrix.submatrix_apply, coeffOn, Matrix.of_apply]
    have hmapR : A.map (Function.Embedding.subtype fun x => f x = true) =
        (eR A).map
          (Function.Embedding.subtype fun x => x ∈ (Finset.univ : Finset X) ∧ f x = true) := by
      ext x
      simp only [eR, Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨a, ha, hax⟩ => ⟨⟨a.1, Finset.mem_univ _, a.2⟩, ⟨a, ha, rfl⟩, hax⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ => ⟨a, ha, hax⟩⟩
    have hmapC : B.map (Function.Embedding.subtype fun x => f x = false) =
        (eC B).map
          (Function.Embedding.subtype fun x => x ∈ (Finset.univ : Finset X) ∧ f x = false) := by
      ext x
      simp only [eC, Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨b, hb, hbx⟩ => ⟨⟨b.1, Finset.mem_univ _, b.2⟩, ⟨b, hb, rfl⟩, hbx⟩,
        fun ⟨_, ⟨b, hb, rfl⟩, hbx⟩ => ⟨b, hb, hbx⟩⟩
    rw [hmapR, hmapC]
  have hrank_le : (coeffMatrix f (∏ i : Fin (t + 1), Q i)).rank ≤
      2 ^ ∑ i : Fin (t + 1),
        min ((B i).filter fun x => f x = true).card ((B i).filter fun x => f x = false).card := by
    calc (coeffMatrix f (∏ i : Fin (t + 1), Q i)).rank
        = ((coeffOn Finset.univ (∏ i : Fin (t + 1), Q i)).submatrix eR eC).rank := by rw [heq_mat]
      _ ≤ (coeffOn Finset.univ (∏ i : Fin (t + 1), Q i)).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ ∏ i : Fin (t + 1), 2 ^ min ((B i).filter fun x => f x = true).card
            ((B i).filter fun x => f x = false).card := hall
      _ = 2 ^ ∑ i : Fin (t + 1), min ((B i).filter fun x => f x = true).card
            ((B i).filter fun x => f x = false).card := Finset.prod_pow_eq_pow_sum _ _ _
  refine hrank_le.trans (Nat.pow_le_pow_right (by decide) ?_)
  -- Show `2 * ∑ i, min a_i b_i + ∑ i, |partSum f (B i)| = |X|`.
  have hblock : ∀ i : Fin (t + 1),
      2 * min ((B i).filter fun x => f x = true).card ((B i).filter fun x => f x = false).card +
        (partSum f (B i)).natAbs = (B i).card := by
    intro i
    have hsum_card : ((B i).filter fun x => f x = true).card +
        ((B i).filter fun x => f x = false).card = (B i).card := by
      have h := Finset.card_filter_add_card_filter_not (s := B i) (p := fun x => f x = true)
      have hne : ((B i).filter fun x => ¬ f x = true) = ((B i).filter fun x => f x = false) := by
        ext x; simp
      rwa [hne] at h
    have hps := partSum_eq_two_mul_filter_sub_card f (B i)
    omega
  have htot_card : ∑ i : Fin (t + 1), (B i).card = Fintype.card X := by
    rw [← Finset.card_biUnion (fun i _ j _ hne => hdisj hne), hunion, Finset.card_univ]
  have hsum_eq : 2 * (∑ i : Fin (t + 1),
        min ((B i).filter fun x => f x = true).card ((B i).filter fun x => f x = false).card) +
      ∑ i : Fin (t + 1), (partSum f (B i)).natAbs = Fintype.card X := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← htot_card]
    exact Finset.sum_congr rfl fun i _ => hblock i
  have hbal_even : Even (Fintype.card X) := by
    have := (isBalanced_iff_card_filter f).mp hf
    exact ⟨(Finset.univ.filter fun x : X => f x = true).card, by omega⟩
  omega

/-- Single-block anti-concentration: at most `(2r + 1) · 2^|S| / √(|S| + 1)` Boolean assignments
on `S` satisfy `|partSum g S| < 2r`. -/
private theorem card_partSum_lt_le {S : Type*} [Fintype S] [DecidableEq S] (r : ℕ) :
    ((Finset.univ.filter fun g : S → Bool => (partSum g Finset.univ).natAbs < 2 * r).card : ℝ) ≤
      ((2 * r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ Fintype.card S / Real.sqrt (Fintype.card S + 1) := by
  classical
  set m := Fintype.card S
  let K : Finset ℕ := (Finset.range (m + 1)).filter fun k => (2 * (k : ℤ) - (m : ℤ)).natAbs < 2 * r
  have hK_card : K.card ≤ 2 * r + 1 := by
    have hsub : K ⊆ Finset.Icc ((m + 1 - 2 * r) / 2) ((m + 2 * r) / 2) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hpart : (Finset.univ.filter fun g : S → Bool =>
        (partSum g Finset.univ).natAbs < 2 * r) ⊆
      K.biUnion fun k =>
        Finset.univ.filter fun g : S → Bool =>
          (Finset.univ.filter fun x => g x = true).card = k := by
    intro g hg
    rw [Finset.mem_filter] at hg
    rw [Finset.mem_biUnion]
    set k := (Finset.univ.filter fun x : S => g x = true).card
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · have : k ≤ m := (Finset.card_le_univ _).trans_eq (Finset.card_univ)
      omega
    · have hps := partSum_eq_two_mul_filter_sub_card g Finset.univ
      rw [Finset.card_univ] at hps
      have := hg.2
      rwa [← hps]
  have hfiber : ∀ k, (Finset.univ.filter fun g : S → Bool =>
        (Finset.univ.filter fun x => g x = true).card = k).card ≤ m.choose (m / 2) := by
    intro k
    have h1 : (Finset.univ.filter fun g : S → Bool =>
          (Finset.univ.filter fun x => g x = true).card = k).card = m.choose k := by
      rw [show m.choose k = ((Finset.univ : Finset S).powersetCard k).card by simp [m]]
      refine Finset.card_bij (fun g _ => Finset.univ.filter fun x => g x = true)
        (fun g hg => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩)
        (fun g₁ _ g₂ _ heq => by
          funext x
          have hx : x ∈ Finset.univ.filter (fun y => g₁ y = true) ↔
              x ∈ Finset.univ.filter (fun y => g₂ y = true) := by rw [heq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          cases h1 : g₁ x <;> cases h2 : g₂ x <;> simp_all)
        (fun T hT => ⟨fun x => decide (x ∈ T),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : (Finset.univ.filter fun x : S => decide (x ∈ T) = true) = T := by ext; simp
            rw [this]; exact (Finset.mem_powersetCard.mp hT).2⟩, by ext; simp⟩)
    rw [h1]
    exact Nat.choose_le_middle k m
  have hnat : (Finset.univ.filter fun g : S → Bool => (partSum g Finset.univ).natAbs < 2 * r).card ≤
      (2 * r + 1) * m.choose (m / 2) := by
    calc _ ≤ (K.biUnion fun k =>
            Finset.univ.filter fun g : S → Bool =>
              (Finset.univ.filter fun x => g x = true).card = k).card := Finset.card_le_card hpart
      _ ≤ ∑ k ∈ K, (Finset.univ.filter fun g : S → Bool =>
            (Finset.univ.filter fun x => g x = true).card = k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ K, m.choose (m / 2) := Finset.sum_le_sum fun k _ => hfiber k
      _ = K.card * m.choose (m / 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * r + 1) * m.choose (m / 2) := Nat.mul_le_mul_right _ hK_card
  have hcb := Cslib.Combinatorics.LittlewoodOfford.choose_half_le_two_pow_div_sqrt m
  calc ((Finset.univ.filter fun g : S → Bool => (partSum g Finset.univ).natAbs < 2 * r).card : ℝ)
      ≤ ((2 * r + 1 : ℕ) : ℝ) * (m.choose (m / 2) : ℝ) := by exact_mod_cast hnat
    _ ≤ ((2 * r + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m / Real.sqrt (m + 1)) :=
        mul_le_mul_of_nonneg_left hcb (Nat.cast_nonneg _)
    _ = ((2 * r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m / Real.sqrt (m + 1) := by ring

/-- Factoring the count of `f : X → Bool` satisfying independent predicates across pairwise
disjoint blocks `B : Fin k → Finset X`. -/
private theorem card_filter_disjoint_blocks {X : Type*} [Fintype X] [DecidableEq X]
    {k : ℕ} (B : Fin k → Finset X) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (P : (i : Fin k) → (B i → Bool) → Prop) [∀ i, DecidablePred (P i)] :
    (Finset.univ.filter fun f : X → Bool =>
        ∀ i : Fin k, P i (fun x : B i => f x.1)).card =
      2 ^ (Fintype.card X - ∑ i : Fin k, (B i).card) *
        ∏ i : Fin k, (Finset.univ.filter fun g : B i → Bool => P i g).card := by
  classical
  let U : Finset X := Finset.univ.biUnion B
  have hU_card : U.card = ∑ i : Fin k, (B i).card :=
    Finset.card_biUnion fun i _ j _ hne => hdisj hne
  let R : Finset X := Uᶜ
  have hR_card : R.card = Fintype.card X - ∑ i : Fin k, (B i).card := by
    rw [Finset.card_compl, hU_card]
  -- Equivalence `(X → Bool) ≃ (R → Bool) × (∀ i : Fin k, B i → Bool)`.
  have hmem_uniq : ∀ x ∈ U, ∃! i : Fin k, x ∈ B i := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, hi, fun j hj => by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hj hi⟩
  let splitF : (X → Bool) → (R → Bool) × (∀ i : Fin k, B i → Bool) :=
    fun f => (fun x => f x.1, fun i x => f x.1)
  let target : Finset ((R → Bool) × (∀ i : Fin k, B i → Bool)) :=
    Finset.univ ×ˢ Fintype.piFinset (fun i : Fin k => Finset.univ.filter fun g : B i →
      Bool => P i g)
  have htarget_card : target.card =
      2 ^ (Fintype.card X - ∑ i : Fin k, (B i).card) *
        ∏ i : Fin k, (Finset.univ.filter fun g : B i → Bool => P i g).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hR_card, Fintype.card_piFinset]
  rw [← htarget_card]
  refine Finset.card_bij (fun f _ => splitF f) (fun f hf => ?_) (fun f₁ _ f₂ _ heq => ?_)
    (fun p hp => ?_)
  · rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2 i⟩
  · funext x
    by_cases hxU : x ∈ U
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxU
      have h := congrFun (congrFun (congrArg Prod.snd heq) i) ⟨x, hi⟩
      exact h
    · have hxR : x ∈ R := Finset.mem_compl.mpr hxU
      exact congrFun (congrArg Prod.fst heq) ⟨x, hxR⟩
  · rw [Finset.mem_product] at hp
    let f : X → Bool := fun x =>
      if hxU : x ∈ U then
        let i := Classical.choose (Finset.mem_biUnion.mp hxU)
        have hi : x ∈ B i := (Classical.choose_spec (Finset.mem_biUnion.mp hxU)).2
        p.2 i ⟨x, hi⟩
      else
        p.1 ⟨x, Finset.mem_compl.mpr hxU⟩
    have hsplit_f : splitF f = p := by
      refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_)
      · have hxnot : x.1 ∉ U := Finset.mem_compl.mp x.2
        simp [splitF, f, hxnot]
      · have hxU : x.1 ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩
        simp only [splitF, f, hxU, ↓reduceDIte]
        have hi_spec := (Classical.choose_spec (Finset.mem_biUnion.mp hxU)).2
        have hgen : ∀ (i' : Fin k) (hi' : x.1 ∈ B i'), p.2 i' ⟨x.1, hi'⟩ = p.2 i x := by
          intro i' hi'
          have hii : i' = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) hi' x.2
          subst hii
          rfl
        exact hgen (Classical.choose (Finset.mem_biUnion.mp hxU)) hi_spec
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, hsplit_f⟩
    have hpi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp.2 i)).2
    have hfi : (fun x : B i => f x.1) = p.2 i := congrFun (congrArg Prod.snd hsplit_f) i
    rwa [hfi]

/-- Elementary central binomial lower bound: `16^b ≤ 4 b · C(2b, b)^2` for `b ≥ 1`. -/
private theorem centralBinom_sq_lower {b : ℕ} (hb : 1 ≤ b) :
    16 ^ b ≤ 4 * b * (2 * b).choose b ^ 2 := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos b)
    have hrec : (b + 1) * (2 * (b + 1)).choose (b + 1) = 2 * (2 * b + 1) * (2 * b).choose b := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ b
    have hsq : (b + 1) ^ 2 * (2 * (b + 1)).choose (b + 1) ^ 2 =
        4 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2 := by
      have := congrArg (· ^ 2) hrec
      nlinarith
    calc (b + 1) * 16 ^ (b + 1)
        = 16 * (b + 1) * 16 ^ b := by rw [pow_succ]; ring
      _ ≤ 16 * (b + 1) * (4 * b * (2 * b).choose b ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 64 * b * (b + 1) * (2 * b).choose b ^ 2 := by ring
      _ ≤ 16 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4 * (4 * (2 * b + 1) ^ 2 * (2 * b).choose b ^ 2) := by ring
      _ = 4 * ((b + 1) ^ 2 * (2 * (b + 1)).choose (b + 1) ^ 2) := by rw [← hsq]
      _ = (b + 1) * (4 * (b + 1) * (2 * (b + 1)).choose (b + 1) ^ 2) := by ring

/-- Lower bound on the number of balanced partitions: `2^n / (2 √n) ≤ |balancedPartitions X|` for
even `n = |X| ≥ 2`. -/
private theorem card_balancedPartitions_ge {X : Type*} [Fintype X] [DecidableEq X]
    (heven : Even (Fintype.card X)) (hn : 2 ≤ Fintype.card X) :
    (2 : ℝ) ^ Fintype.card X / (2 * Real.sqrt (Fintype.card X : ℝ)) ≤
      ((balancedPartitions X).card : ℝ) := by
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hcardX : Fintype.card X = 2 * m := by omega
  have hcard_bal : (balancedPartitions X).card = (2 * m).choose m := by
    have hpow : ((Finset.univ : Finset X).powersetCard m).card = (2 * m).choose m := by
      simp [hcardX]
    rw [← hpow]
    refine Finset.card_bij (fun f _ => Finset.univ.filter fun x => f x = true)
      (fun f hf => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        have := (isBalanced_iff_card_filter f).mp (mem_balancedPartitions.mp hf); omega⟩)
      (fun f₁ _ f₂ _ heq => by
        funext x
        have hx : x ∈ Finset.univ.filter (fun y => f₁ y = true) ↔
            x ∈ Finset.univ.filter (fun y => f₂ y = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all)
      (fun S hS => ⟨fun x => decide (x ∈ S),
        mem_balancedPartitions.mpr ((isBalanced_iff_card_filter _).mpr (by
          have : (Finset.univ.filter fun x : X => decide (x ∈ S) = true) = S := by ext; simp
          rw [this, (Finset.mem_powersetCard.mp hS).2]; omega)),
        by ext; simp⟩)
  rw [hcard_bal, hcardX]
  have hcb := centralBinom_sq_lower hm1
  have hcbR : (16 : ℝ) ^ m ≤ 4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by exact_mod_cast hcb
  have hsq : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤
      (2 * Real.sqrt ((2 * m : ℕ) : ℝ) * ((2 * m).choose m : ℝ)) ^ 2 := by
    have h16 : ((2 : ℝ) ^ (2 * m)) ^ 2 = (16 : ℝ) ^ m := by
      rw [← pow_mul, show 2 * m * 2 = 4 * m by ring, pow_mul]; norm_num
    have hr : (2 * Real.sqrt ((2 * m : ℕ) : ℝ) * ((2 * m).choose m : ℝ)) ^ 2 =
        8 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    rw [h16, hr]
    nlinarith [sq_nonneg ((2 * m).choose m : ℝ)]
  have hle : (2 : ℝ) ^ (2 * m) ≤ 2 * Real.sqrt ((2 * m : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
    have h := (sq_le_sq).mp hsq
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Matrix rank is subadditive over finite sums. -/
private theorem rank_sum_le {m n ι F : Type*} [Fintype n] [Field F]
    (s : Finset ι) (M : ι → Matrix m n F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end MultiBlockRank

/-! ### 3. Superpolynomial `n^{Ω(log n)}` Lower Bound for Multilinear Formulas -/

/-- **Superpolynomial lower bound for syntactically multilinear formulas**: there exist universal
constants `c > 0` and `N₀ : ℕ` such that
for every finite variable set `X` of even size `n ≥ N₀`, every field `F`, and every syntactically
multilinear arithmetic formula `Φ` over `F` computing a full-rank polynomial on `X`, the size of
`Φ` satisfies `n ^ (c * log n) ≤ Φ.size`. -/
theorem multilinear_formula_superpolynomial_lower_bound :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {X F : Type*} [Fintype X] [DecidableEq X] [Field F],
        Even (Fintype.card X) → N₀ ≤ Fintype.card X →
        ∀ (Φ : ArithFormula X F),
        Φ.IsSyntacticMultilinear → IsFullRank Φ.eval →
        (Fintype.card X : ℝ) ^ (c * Real.log (Fintype.card X)) ≤ (Φ.size : ℝ) := by
  -- Use `c = 1 / 100` and `N₀ = 3 ^ 200` (so `log₃ n ≥ 200`, `t = log₃ n / 4 ≥ 50`).
  refine ⟨1 / 100, 3 ^ 200, by norm_num, ?_⟩
  intro X F _ _ _ heven hn Φ hML hFull
  classical
  set n := Fintype.card X
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : 2 ≤ n := le_trans (by decide) hn
  -- Choose `t = Nat.log 3 n / 4` and `r = Nat.sqrt (Nat.sqrt (Nat.sqrt n))`.
  set t := Nat.log 3 n / 4
  have hlog3_ge : 200 ≤ Nat.log 3 n := by
    have h1 : Nat.log 3 (3 ^ 200) ≤ Nat.log 3 n := Nat.log_mono_right hn
    rwa [Nat.log_pow (by decide : 1 < 3) 200] at h1
  have ht_ge : 50 ≤ t := by omega
  have h3t_pow : 3 ^ (t + 1) ≤ n := by
    have hle : t + 1 ≤ Nat.log 3 n := by omega
    exact (Nat.pow_le_pow_right (by decide) hle).trans (Nat.pow_log_le_self 3 (by omega))
  have h3_4t : (3 ^ t) ^ 4 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : t * 4 ≤ Nat.log 3 n)).trans
      (Nat.pow_log_le_self 3 (by omega))
  set r := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
  have hr8_le : r ^ 8 ≤ n := by
    have h1 : r ^ 2 ≤ Nat.sqrt (Nat.sqrt n) := by
      simpa [sq] using Nat.sqrt_le (Nat.sqrt (Nat.sqrt n))
    have h2 : (r ^ 2) ^ 2 ≤ Nat.sqrt n := by
      have hm : (r ^ 2) ^ 2 ≤ Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) := by
        simpa [sq] using Nat.mul_le_mul h1 h1
      exact hm.trans (Nat.sqrt_le (Nat.sqrt n))
    have h3 : ((r ^ 2) ^ 2) ^ 2 ≤ n := by
      have hm : ((r ^ 2) ^ 2) ^ 2 ≤ Nat.sqrt n * Nat.sqrt n := by
        simpa [sq] using Nat.mul_le_mul h2 h2
      exact hm.trans (Nat.sqrt_le n)
    calc r ^ 8 = ((r ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ n := h3
  have hr_gt : (n : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (r : ℝ) := by
    have hn_ge_2_8 : 2 ^ 8 ≤ n := le_trans (by decide : 2 ^ 8 ≤ 3 ^ 200) hn
    have h2_le_r : 2 ≤ r := by
      have h1 : 2 ^ 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have h2 : 2 ^ 2 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hlt : n < (r + 1) ^ 8 := by
      have h1 : Nat.sqrt (Nat.sqrt n) < (r + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt (Nat.sqrt n))
      have h2 : Nat.sqrt n < ((r + 1) ^ 2) ^ 2 := by
        have hlt2 := Nat.lt_succ_sqrt (Nat.sqrt n)
        have : (Nat.sqrt (Nat.sqrt n) + 1) ≤ (r + 1) ^ 2 := h1
        have := Nat.mul_le_mul this this
        calc Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) := hlt2
          _ ≤ (r + 1) ^ 2 * (r + 1) ^ 2 := this
          _ = ((r + 1) ^ 2) ^ 2 := by ring
      have hlt3 := Nat.lt_succ_sqrt n
      have : Nat.sqrt n + 1 ≤ ((r + 1) ^ 2) ^ 2 := h2
      have := Nat.mul_le_mul this this
      calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := hlt3
        _ ≤ ((r + 1) ^ 2) ^ 2 * ((r + 1) ^ 2) ^ 2 := this
        _ = (r + 1) ^ 8 := by ring
    have h2r : r + 1 ≤ 2 * r := by omega
    have hlt2 : (n : ℝ) ≤ (2 * (r : ℝ)) ^ 8 := by
      have : n ≤ (2 * r) ^ 8 := (le_of_lt hlt).trans (Nat.pow_le_pow_left h2r 8)
      exact_mod_cast this
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hlt2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    linarith
  -- Decompose `Φ.eval` into `k ≤ Φ.leaves` `t`-level block-product polynomials.
  obtain ⟨k, P, hk_le, hP_block, hsum_eq⟩ :=
    formula_eq_sum_blockProd t (Finset.univ : Finset X) (by simpa [n] using h3t_pow)
      Φ hML (Finset.subset_univ _)
  choose B Q hB_disj hB_union hB_card hQ_supp hP_eq using hP_block
  -- Assume for contradiction that `Φ.size < n ^ (1 / 100 * log n)`.
  by_contra hlt_size
  push Not at hlt_size
  have hk_lt : (k : ℝ) < (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n) := by
    have h1 : k ≤ Φ.size := hk_le.trans Φ.leaves_le_size
    exact lt_of_le_of_lt (by exact_mod_cast h1) hlt_size
  -- Define bad balanced partitions for term `j`: all first `t` blocks have `|partSum| < 2 * r`.
  let bad (j : Fin k) : Finset (X → Bool) :=
    (balancedPartitions X).filter fun f =>
      ∀ i : Fin t, (partSum f (B j i.castSucc)).natAbs < 2 * r
  -- Upper bound `(bad j).card` for each `j : Fin k`.
  have hbad_card : ∀ j : Fin k,
      ((bad j).card : ℝ) ≤
        2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t *
          ((balancedPartitions X).card : ℝ) := by
    intro j
    -- Bound `(bad j).card` by the count over ALL `f : X → Bool`.
    let Bj : Fin t → Finset X := fun i => B j i.castSucc
    have hBj_disj : Pairwise fun i₁ i₂ => Disjoint (Bj i₁) (Bj i₂) :=
      fun i₁ i₂ hne => hB_disj j (fun h => hne (Fin.castSucc_inj.mp h))
    have hsub_all : bad j ⊆ Finset.univ.filter fun f : X → Bool =>
        ∀ i : Fin t, (partSum (fun x : Bj i => f x.1) Finset.univ).natAbs < 2 * r := by
      intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      have hps : partSum (fun x : Bj i => f x.1) Finset.univ = partSum f (Bj i) := by
        rw [partSum_eq_sum, partSum_eq_sum]
        exact Finset.sum_coe_sort (Bj i) (fun x => signVal (f x))
      rw [hps]; exact hf.2 i
    have hfact := card_filter_disjoint_blocks Bj hBj_disj
      (fun i g => (partSum g Finset.univ).natAbs < 2 * r)
    have hsum_le_n : ∑ i : Fin t, (Bj i).card ≤ n := by
      rw [← Finset.card_biUnion (fun i _ i' _ hne => hBj_disj hne)]
      exact (Finset.card_le_univ _).trans_eq (Finset.card_univ)
    have hall_le : ((bad j).card : ℝ) ≤
        (2 : ℝ) ^ n * ∏ i : Fin t,
          (((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (((Bj i).card : ℝ) + 1)) := by
      have h1 : ((bad j).card : ℝ) ≤
          (2 : ℝ) ^ (n - ∑ i : Fin t, (Bj i).card) *
            ∏ i : Fin t,
              ((Finset.univ.filter fun g : Bj i → Bool =>
                (partSum g Finset.univ).natAbs < 2 * r).card : ℝ) := by
        have := (Finset.card_le_card hsub_all).trans_eq hfact
        exact_mod_cast this
      have h2 : ∏ i : Fin t,
            ((Finset.univ.filter fun g : Bj i → Bool =>
              (partSum g Finset.univ).natAbs < 2 * r).card : ℝ) ≤
          ∏ i : Fin t,
            (((2 * r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Bj i).card /
              Real.sqrt (((Bj i).card : ℝ) + 1)) := by
        gcongr with i _
        simpa [Fintype.card_coe] using card_partSum_lt_le (S := Bj i) r
      have h3 : (2 : ℝ) ^ (n - ∑ i : Fin t, (Bj i).card) *
            ∏ i : Fin t,
              (((2 * r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Bj i).card /
                Real.sqrt (((Bj i).card : ℝ) + 1)) =
          (2 : ℝ) ^ n * ∏ i : Fin t,
            (((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (((Bj i).card : ℝ) + 1)) := by
        have hsplit : ∀ i : Fin t,
            ((2 * r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (Bj i).card / Real.sqrt (((Bj i).card : ℝ) + 1) =
            (2 : ℝ) ^ (Bj i).card * (((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (((Bj i).card : ℝ) +
              1)) := by
          intro i; ring
        rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hsum_le_n]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq h3)
    -- Bound each factor `(2r + 1) / √(|Bj i| + 1) ≤ n ^ (-1/8)`.
    have hfactor_le : ∀ i : Fin t,
        ((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (((Bj i).card : ℝ) + 1) ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      intro i
      -- `|Bj i| ≥ n / 3^(i+1) ≥ n / 3^t`, so `(|Bj i| + 1) * 3^t ≥ n`, hence `(|Bj i| + 1)^4 ≥
      -- n^3`.
      have hBi_ge : n / 3 ^ t ≤ (Bj i).card := by
        have h1 : n / 3 ^ (i.val + 1) ≤ (Bj i).card := by
          simpa [Bj, n] using hB_card j i.castSucc
        have h2 : 3 ^ (i.val + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.div_le_div_left h2 (by positivity)).trans h1
      have hBi_mul : n ≤ ((Bj i).card + 1) * 3 ^ t := by
        have hlt := Nat.lt_mul_div_succ n (show 0 < 3 ^ t by positivity)
        have hle : n / 3 ^ t + 1 ≤ (Bj i).card + 1 := Nat.add_le_add_right hBi_ge 1
        have := Nat.mul_le_mul_left (3 ^ t) hle
        nlinarith
      have hBi4 : (n : ℝ) ^ 3 ≤ (((Bj i).card : ℝ) + 1) ^ 4 := by
        have hnat : n ^ 4 ≤ ((Bj i).card + 1) ^ 4 * (3 ^ t) ^ 4 := by
          calc n ^ 4 ≤ (((Bj i).card + 1) * 3 ^ t) ^ 4 := Nat.pow_le_pow_left hBi_mul 4
            _ = ((Bj i).card + 1) ^ 4 * (3 ^ t) ^ 4 := mul_pow _ _ 4
        have hnat2 : n ^ 3 * n ≤ ((Bj i).card + 1) ^ 4 * n := by
          calc n ^ 3 * n = n ^ 4 := by ring
            _ ≤ ((Bj i).card + 1) ^ 4 * (3 ^ t) ^ 4 := hnat
            _ ≤ ((Bj i).card + 1) ^ 4 * n := Nat.mul_le_mul_left _ h3_4t
        have hnat3 : n ^ 3 ≤ ((Bj i).card + 1) ^ 4 :=
          Nat.le_of_mul_le_mul_right hnat2 (by omega)
        exact_mod_cast hnat3
      -- Also `(2r + 1)^8 ≤ (3r)^8 = 3^8 * r^8 ≤ 3^8 * n`, and `3^8 * n * n ≤ n^3` (for `n ≥ 3^40`)!
      have h2r_le : ((2 * r + 1 : ℕ) : ℝ) ^ 8 ≤ (n : ℝ) ^ 2 := by
        have h1 : 2 * r + 1 ≤ 3 * r := by
          have : 1 ≤ r := by
            have h1' : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
            have h2' : 1 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (by omega)
            exact Nat.le_sqrt.mpr (by omega)
          omega
        have h2 : (2 * r + 1) ^ 8 ≤ 3 ^ 8 * n := by
          calc (2 * r + 1) ^ 8 ≤ (3 * r) ^ 8 := Nat.pow_le_pow_left h1 8
            _ = 3 ^ 8 * r ^ 8 := mul_pow 3 r 8
            _ ≤ 3 ^ 8 * n := Nat.mul_le_mul_left _ hr8_le
        have h3 : 3 ^ 8 ≤ n := le_trans (by decide : 3 ^ 8 ≤ 3 ^ 200) hn
        have h4 : (2 * r + 1) ^ 8 ≤ n ^ 2 := by
          calc (2 * r + 1) ^ 8 ≤ 3 ^ 8 * n := h2
            _ ≤ n * n := Nat.mul_le_mul_right n h3
            _ = n ^ 2 := by ring
        exact_mod_cast h4
      -- Combine: `((2r + 1) / √(|Bj i| + 1))^8 = (2r + 1)^8 / (|Bj i| + 1)^4 ≤ n^2 / n^3 = n⁻¹`!
      have h8 : (((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (((Bj i).card : ℝ) + 1)) ^ 8 ≤
          ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ 8 := by
        rw [div_pow, show (Real.sqrt (((Bj i).card : ℝ) + 1)) ^ 8 = (((Bj i).card : ℝ) + 1) ^ 4 by
          have : (8 : ℕ) = 2 * 4 := rfl
          rw [this, pow_mul, Real.sq_sqrt (by positivity)]]
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
        rw [Real.rpow_neg_one, div_le_iff₀ (by positivity)]
        have h1 : (2 * (r : ℝ) + 1) ^ 8 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
          have h2r' : (2 * (r : ℝ) + 1) ^ 8 ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2r_le
          calc (2 * (r : ℝ) + 1) ^ 8 * (n : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
                mul_le_mul_of_nonneg_right h2r' hn_pos.le
            _ = (n : ℝ) ^ 3 := by ring
        calc (2 * (r : ℝ) + 1) ^ 8
            = (2 * (r : ℝ) + 1) ^ 8 * (n : ℝ) * (n : ℝ)⁻¹ := by field_simp
          _ ≤ (n : ℝ) ^ 3 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hn_pos.le)
          _ ≤ (((Bj i).card : ℝ) + 1) ^ 4 * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hBi4 (inv_nonneg.mpr hn_pos.le)
          _ = (n : ℝ)⁻¹ * (((Bj i).card : ℝ) + 1) ^ 4 := by ring
      have hpow1 := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hn_pos.le _)] at hpow1
      norm_num at hpow1
      push_cast; exact hpow1
    have hbal_lb := card_balancedPartitions_ge heven hn_ge2
    have h2n_le : (2 : ℝ) ^ n ≤ 2 * Real.sqrt (n : ℝ) * ((balancedPartitions X).card : ℝ) := by
      have := (div_le_iff₀ (by positivity)).mp hbal_lb
      dsimp only [n]; linarith
    calc ((bad j).card : ℝ)
        ≤ (2 : ℝ) ^ n * ∏ i : Fin t, (((2 * r + 1 : ℕ) : ℝ) / Real.sqrt (((Bj i).card : ℝ) + 1)) :=
          hall_le
      _ ≤ (2 : ℝ) ^ n * ∏ _i : Fin t, (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          gcongr with i _
          exact hfactor_le i
      _ = (2 : ℝ) ^ n * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t := by simp
      _ ≤ (2 * Real.sqrt (n : ℝ) * ((balancedPartitions X).card : ℝ)) *
            ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t :=
          mul_le_mul_of_nonneg_right h2n_le (by positivity)
      _ = 2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t *
            ((balancedPartitions X).card : ℝ) := by ring
  -- Union bound: `k * 2 √n * n^(-t / 8) < 1`, so there exists a balanced `f` outside `⋃ j, bad j`.
  have hlog3_lt : Real.log 3 < 3 / 2 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h3 : (3 : ℝ) < Real.exp (3 / 2) := by
      have hcube : (3 / 2 : ℝ) ^ 3 ≤ (Real.exp (1 / 2)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at hcube
      norm_num at hcube ⊢
      linarith
    calc Real.log 3 < Real.log (Real.exp (3 / 2)) := Real.log_lt_log (by norm_num) h3
      _ = 3 / 2 := Real.log_exp _
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have he : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
  have hlogn_ge : (200 : ℝ) < Real.log n := by
    have h1 : (3 : ℝ) ^ 200 ≤ (n : ℝ) := by exact_mod_cast hn
    calc (200 : ℝ) < 200 * Real.log 3 := by linarith
      _ = Real.log ((3 : ℝ) ^ 200) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log n := Real.log_le_log (by positivity) h1
  have ht_lb : Real.log n / 7 ≤ (t : ℝ) := by
    have hlt_pow : n < 3 ^ (Nat.log 3 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
    have hlt_powR : (n : ℝ) < (3 : ℝ) ^ (Nat.log 3 n + 1) := by exact_mod_cast hlt_pow
    have hlog_lt : Real.log n < ((Nat.log 3 n + 1 : ℕ) : ℝ) * Real.log 3 := by
      calc Real.log n < Real.log ((3 : ℝ) ^ (Nat.log 3 n + 1)) := Real.log_lt_log hn_pos hlt_powR
        _ = ((Nat.log 3 n + 1 : ℕ) : ℝ) * Real.log 3 := Real.log_pow 3 _
    have hnat_t : 10 * (Nat.log 3 n + 1) ≤ 44 * t := by omega
    have hreal_t : ((Nat.log 3 n + 1 : ℕ) : ℝ) ≤ (44 / 10 : ℝ) * (t : ℝ) := by
      have : (10 : ℝ) * ((Nat.log 3 n + 1 : ℕ) : ℝ) ≤ 44 * (t : ℝ) := by exact_mod_cast hnat_t
      linarith
    have hlog_lt2 : Real.log n < (44 / 10 : ℝ) * (t : ℝ) * (3 / 2) := by
      have : ((Nat.log 3 n + 1 : ℕ) : ℝ) * Real.log 3 ≤ ((Nat.log 3 n + 1 : ℕ) : ℝ) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hlog3_lt.le (Nat.cast_nonneg _)
      nlinarith
    linarith
  have h2sqrt_le : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have h4n : (4 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 4 ≤ 3 ^ 200) hn)
    nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg (n : ℝ),
      sq_nonneg (2 * Real.sqrt (n : ℝ) - n)]
  have hunion_lt : (((Finset.univ : Finset (Fin k)).biUnion bad).card : ℝ) <
      ((balancedPartitions X).card : ℝ) := by
    have hbal_pos : (0 : ℝ) < ((balancedPartitions X).card : ℝ) := by
      exact_mod_cast (balancedPartitions_nonempty_of_even heven).card_pos
    have hprod_lt1 : (k : ℝ) * (2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t) < 1 := by
      have hpow_t : ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t = (n : ℝ) ^ (-(t : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      rw [hpow_t]
      have h1 : (k : ℝ) * (2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8)) <
          (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n) * ((n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8)) := by
        have hpos_rhs : 0 < 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8) := by positivity
        calc (k : ℝ) * (2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8))
            < (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n) *
                (2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8)) :=
              mul_lt_mul_of_pos_right hk_lt hpos_rhs
          _ ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n) * ((n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8)) := by
              gcongr
      refine h1.trans_le ?_
      have hcomb : (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n) *
            ((n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8)) =
          (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n + 1 - (t : ℝ) / 8) := by
        have hmul1 : (n : ℝ) * (n : ℝ) ^ (-(t : ℝ) / 8) = (n : ℝ) ^ ((1 : ℝ) + -(t : ℝ) / 8) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one]
        rw [hmul1, ← Real.rpow_add hn_pos]
        congr 1; ring
      rw [hcomb]
      have hexp_neg : (1 / 100 : ℝ) * Real.log n + 1 - (t : ℝ) / 8 ≤ 0 := by linarith
      calc (n : ℝ) ^ ((1 / 100 : ℝ) * Real.log n + 1 - (t : ℝ) / 8)
          ≤ (n : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_neg
        _ = 1 := Real.rpow_zero _
    calc (((Finset.univ : Finset (Fin k)).biUnion bad).card : ℝ)
        ≤ ∑ j : Fin k, ((bad j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, (2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t *
            ((balancedPartitions X).card : ℝ)) := Finset.sum_le_sum fun j _ => hbad_card j
      _ = (k : ℝ) * (2 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ t) *
            ((balancedPartitions X).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 * ((balancedPartitions X).card : ℝ) := mul_lt_mul_of_pos_right hprod_lt1 hbal_pos
      _ = ((balancedPartitions X).card : ℝ) := one_mul _
  -- Pick a balanced partition `f` not in any `bad j`.
  have hex_good : ∃ f ∈ balancedPartitions X, f ∉ (Finset.univ : Finset (Fin k)).biUnion bad := by
    by_contra hall
    push Not at hall
    have hle : (balancedPartitions X).card ≤ ((Finset.univ : Finset (Fin k)).biUnion bad).card :=
      Finset.card_le_card hall
    have : ((balancedPartitions X).card : ℝ) ≤
        (((Finset.univ : Finset (Fin k)).biUnion bad).card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨f, hf_mem, hf_good⟩ := hex_good
  have hf_bal : IsBalanced f := mem_balancedPartitions.mp hf_mem
  -- For every `j : Fin k`, some block `i < t` has `|partSum f (B j i)| ≥ 2 * r`,
  -- hence `rank(M_f(P j)) ≤ 2 ^ (n / 2 - r)`.
  have hrank_each : ∀ j : Fin k, (coeffMatrix f (P j)).rank ≤ 2 ^ (n / 2 - r) := by
    intro j
    have hnot : f ∉ bad j := fun hj => hf_good (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp only [bad, Finset.mem_filter, hf_mem, true_and, not_forall, not_lt] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hsum_ge : 2 * r ≤ ∑ i : Fin (t + 1), (partSum f (B j i)).natAbs :=
      hi₀.trans (Finset.single_le_sum (f := fun i => (partSum f (B j i)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀.castSucc))
    have hrb := rank_coeffMatrix_blockProd_le (hB_disj j) (hB_union j) (hQ_supp j) hf_bal
    rw [← hP_eq j] at hrb
    exact hrb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  -- Also `k < 2 ^ r` for `n ≥ 3 ^ 200`.
  have hk_lt_2r : k < 2 ^ r := by
    suffices hR : (k : ℝ) < (2 : ℝ) ^ r by exact_mod_cast hR
    refine hk_lt.trans_le ?_
    rw [Real.rpow_def_of_pos hn_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    -- `log n ≤ 32 * n^(1/32)`, so `(1/100) * (log n)^2 ≤ 11 * n^(1/16) ≤ (1/4) * n^(1/8) ≤ r * log
    -- 2`.
    have hlog_rpow : Real.log n ≤ 32 * (n : ℝ) ^ (1 / 32 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 32 : ℝ))
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hsq_log : (Real.log n) ^ 2 ≤ 1024 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : (Real.log n) ^ 2 ≤ (32 * (n : ℝ) ^ (1 / 32 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_rpow 2
      have h2 : (32 * (n : ℝ) ^ (1 / 32 : ℝ)) ^ 2 = 1024 * (n : ℝ) ^ (1 / 16 : ℝ) := by
        rw [mul_pow]
        have hpow : ((n : ℝ) ^ (1 / 32 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [hpow]; norm_num
      linarith
    have hn16 : (44 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h44 : (44 : ℝ) ^ 16 ≤ (n : ℝ) := by
        have h1 : 44 ^ 16 ≤ 3 ^ 64 := by
          have : 44 ≤ 3 ^ 4 := by decide
          calc 44 ^ 16 ≤ (3 ^ 4) ^ 16 := Nat.pow_le_pow_left this 16
            _ = 3 ^ 64 := by rw [← pow_mul]
        have h2 : 3 ^ 64 ≤ 3 ^ 200 := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast (h1.trans (h2.trans hn))
      have hpow := Real.rpow_le_rpow (by positivity) h44 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      exact hpow
    have hn8 : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : (11 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← hn8]
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 16 : ℝ)]
    have hrl : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) ≤ Real.log 2 * (r : ℝ) := by
      nlinarith [hr_gt, hlog2]
    have hleft : Real.log n * ((1 / 100 : ℝ) * Real.log n) ≤ 11 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have : Real.log n * ((1 / 100 : ℝ) * Real.log n) = (1 / 100 : ℝ) * (Real.log n) ^ 2 := by ring
      rw [this]; nlinarith [hsq_log]
    linarith
  -- Sum the ranks and contradict `IsFullRank Φ.eval`.
  have hfull_f := hFull.2 f hf_bal
  have hrank_total : (coeffMatrix f Φ.eval).rank ≤ k * 2 ^ (n / 2 - r) := by
    rw [hsum_eq, coeffMatrix_sum]
    calc (∑ j : Fin k, coeffMatrix f (P j)).rank
        ≤ ∑ j : Fin k, (coeffMatrix f (P j)).rank := rank_sum_le _ _
      _ ≤ ∑ _j : Fin k, 2 ^ (n / 2 - r) := Finset.sum_le_sum fun j _ => hrank_each j
      _ = k * 2 ^ (n / 2 - r) := by simp
  have hr_le_half : r ≤ n / 2 := by
    have hr2 : 2 ≤ r := by
      have h2_8 : 2 ^ 8 ≤ n := le_trans (by decide : 2 ^ 8 ≤ 3 ^ 200) hn
      have h1 : 2 ^ 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have h2 : 2 ^ 2 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have h2r : 2 * r ≤ r ^ 8 := by
      calc 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
        _ = r ^ 2 := by ring
        _ ≤ r ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hstrict : k * 2 ^ (n / 2 - r) < 2 ^ (n / 2) := by
    calc k * 2 ^ (n / 2 - r)
        < 2 ^ r * 2 ^ (n / 2 - r) := Nat.mul_lt_mul_of_pos_right hk_lt_2r (by positivity)
      _ = 2 ^ (r + (n / 2 - r)) := (pow_add 2 _ _).symm
      _ = 2 ^ (n / 2) := by rw [Nat.add_sub_of_le hr_le_half]
  rw [hfull_f] at hrank_total
  dsimp only [n] at hstrict hrank_total
  omega

end CslibFrontier.Computability.Circuit.Arithmetic
