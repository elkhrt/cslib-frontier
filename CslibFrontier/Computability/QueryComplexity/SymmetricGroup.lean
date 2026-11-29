module

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query Complexity Measures on the Symmetric Group

This module develops classical query complexity measures for Boolean functions on the finite
symmetric group `Equiv.Perm (Fin n)`:

* **Degree and low-degree representations**: indicator monomials (`permMonomial`), low-degree
  submodules (`permLowDegree`), junta spans (`permJuntaSpan`), polynomial representations in
  permutation matrix indicators (`permPolyLowDegree`), their three-way equivalence
  (`permLowDegree_eq_permJuntaSpan`, `permLowDegree_eq_permPolyLowDegree`), exact degree
  (`permDegree`), and `ε`-approximate degree (`permApproxDegree`).
* **Combinatorial query measures**: deterministic decision trees with row and column queries
  (`PermDecisionTree`, `permDecisionTreeComplexity`), certificates (`permCertificateComplexity`),
  unambiguous certificate covers (`permUnambiguousCertificateComplexity`), transposition
  sensitivity (`permSensitivity`), block sensitivity (`permBlockSensitivity`), and fractional
  block sensitivity (`permFractionalBlockSensitivity`).
* **Measure hierarchy**: `s(f) ≤ bs(f) ≤ fbs(f) ≤ C(f) ≤ UC(f) ≤ D(f)` and
  `adeg_ε(f) ≤ deg(f) ≤ UC(f) ≤ D(f)`.
* **Hypercube embedding and Nisan–Szegedy bounds**: embedding disjoint sensitive blocks into the
  Boolean hypercube (`cubeEmbed`) preserves polynomial degree (`comp_cubeEmbed_mem_lowDegree`) and
  yields `bs(f) ≤ 2 deg(f)²` (`permBlockSensitivity_le_two_mul_permDegree_sq`) and
  `bs(f) ≤ 6 adeg_{1/3}(f)²` (`permBlockSensitivity_le_six_mul_permApproxDegree_sq`).
-/

public section

namespace CslibFrontier.Computability.QueryComplexity.SymmetricGroup

open Finset

/-! ## Degree and low-degree functions on `S_n` -/

/-- The indicator monomial of a set `S` of row-column pairs on `Equiv.Perm (Fin n)`:
evaluates to `1` if `π i = j` for every `(i, j) ∈ S`, and `0` otherwise. -/
@[expose] def permMonomial (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : R :=
  if ∀ p ∈ S, π p.1 = p.2 then 1 else 0

/-- The `R`-submodule of functions on `Equiv.Perm (Fin n)` of degree at most `d`,
defined as the linear span of indicator monomials `permMonomial R S` with `|S| ≤ d`. -/
@[expose] def permLowDegree (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Equiv.Perm (Fin n) → R) :=
  Submodule.span R (permMonomial R '' {S : Finset (Fin n × Fin n) | S.card ≤ d})

/-- The permutation matrix indicator `X_{i,j}(π) = 1[π(i) = j]` in a commutative ring `R`. -/
@[expose] def permMatrix (R : Type*) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : R :=
  if π p.1 = p.2 then 1 else 0

/-- A function `g : Equiv.Perm (Fin n) → R` is a `d`-junta if it depends only on the values
of `π` on a set `I` of at most `d` indices. -/
@[expose] def IsPermJunta {R : Type*} {n : ℕ} (d : ℕ) (g : Equiv.Perm (Fin n) → R) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ d ∧ ∀ π σ, (∀ i ∈ I, π i = σ i) → g π = g σ

/-- The `R`-submodule spanned by `d`-juntas on `Equiv.Perm (Fin n)`. -/
@[expose] def permJuntaSpan (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Equiv.Perm (Fin n) → R) :=
  Submodule.span R {g : Equiv.Perm (Fin n) → R | IsPermJunta d g}

/-- Evaluating a multivariate polynomial in the `n²` matrix variables at permutation matrices. -/
@[expose] def evalPermPoly (R : Type*) [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n × Fin n) R) (π : Equiv.Perm (Fin n)) : R :=
  MvPolynomial.eval (permMatrix R π) P

/-- The `R`-submodule of functions on `Equiv.Perm (Fin n)` represented by multivariate
polynomials of total degree at most `d` in the permutation matrix indicators. -/
@[expose] def permPolyLowDegree (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Equiv.Perm (Fin n) → R) :=
  Submodule.span R (evalPermPoly R '' {P : MvPolynomial (Fin n × Fin n) R | P.totalDegree ≤ d})

section LowDegreeBasics

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The empty monomial is the constant function `1`. -/
@[simp] theorem permMonomial_empty :
    permMonomial R (∅ : Finset (Fin n × Fin n)) = 1 := by
  funext π
  simp [permMonomial]

/-- A singleton monomial is the corresponding permutation matrix indicator. -/
theorem permMonomial_singleton (p : Fin n × Fin n) :
    permMonomial R {p} = fun π ↦ permMatrix R π p := by
  funext π
  simp [permMonomial, permMatrix]

/-- The product of two indicator monomials is the monomial of their union. -/
theorem permMonomial_mul (S T : Finset (Fin n × Fin n)) :
    permMonomial R S * permMonomial R T = permMonomial R (S ∪ T) := by
  funext π
  simp only [Pi.mul_apply, permMonomial]
  have hiff : (∀ p ∈ S ∪ T, π p.1 = p.2) ↔
      (∀ p ∈ S, π p.1 = p.2) ∧ (∀ p ∈ T, π p.1 = p.2) :=
    ⟨fun h ↦ ⟨fun p hp ↦ h p (mem_union_left T hp), fun p hp ↦ h p (mem_union_right S hp)⟩,
      fun ⟨h1, h2⟩ p hp ↦ (mem_union.mp hp).elim (h1 p) (h2 p)⟩
  by_cases h1 : ∀ p ∈ S, π p.1 = p.2
  · by_cases h2 : ∀ p ∈ T, π p.1 = p.2
    · simp only [hiff, eq_true h1, eq_true h2, and_self, ↓reduceIte, mul_one]
    · simp only [hiff, eq_true h1, eq_false h2, and_false, ↓reduceIte, mul_zero]
  · simp only [hiff, eq_false h1, false_and, ↓reduceIte, zero_mul]

/-- Any monomial of size at most `d` lies in `permLowDegree R n d`. -/
theorem permMonomial_mem_permLowDegree {S : Finset (Fin n × Fin n)} {d : ℕ} (hS : S.card ≤ d) :
    permMonomial R S ∈ permLowDegree R n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- `permLowDegree` is monotone in the degree bound. -/
theorem permLowDegree_mono {d e : ℕ} (hde : d ≤ e) :
    permLowDegree R n d ≤ permLowDegree R n e :=
  Submodule.span_mono (Set.image_mono fun _ hS ↦ hS.trans hde)

/-- The constant function `1` has degree at most `d` for any `d`. -/
theorem one_mem_permLowDegree (d : ℕ) :
    (1 : Equiv.Perm (Fin n) → R) ∈ permLowDegree R n d :=
  permMonomial_empty (R := R) (n := n) ▸ permMonomial_mem_permLowDegree (Nat.zero_le d)

/-- Every constant function has degree at most `d` for any `d`. -/
theorem const_mem_permLowDegree (d : ℕ) (c : R) :
    (fun _ : Equiv.Perm (Fin n) ↦ c) ∈ permLowDegree R n d := by
  convert Submodule.smul_mem (permLowDegree R n d) c (one_mem_permLowDegree (R := R) d) using 1
  funext π
  simp

/-- The permutation matrix indicator `π ↦ permMatrix R π p` has degree at most `1`. -/
theorem permMatrix_mem_permLowDegree (p : Fin n × Fin n) :
    (fun π : Equiv.Perm (Fin n) ↦ permMatrix R π p) ∈ permLowDegree R n 1 := by
  rw [← permMonomial_singleton]
  exact permMonomial_mem_permLowDegree (by simp)

/-- Products of low-degree functions have degree bounded by the sum of their degrees. -/
theorem mul_mem_permLowDegree {f g : Equiv.Perm (Fin n) → R} {d e : ℕ}
    (hf : f ∈ permLowDegree R n d) (hg : g ∈ permLowDegree R n e) :
    f * g ∈ permLowDegree R n (d + e) := by
  induction hf using Submodule.span_induction with
  | mem f₀ hf₀ =>
    obtain ⟨S, hS, rfl⟩ := hf₀
    induction hg using Submodule.span_induction with
    | mem g₀ hg₀ =>
      obtain ⟨T, hT, rfl⟩ := hg₀
      rw [permMonomial_mul]
      exact permMonomial_mem_permLowDegree
        ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c g₁ _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c f₁ _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

/-- A finite product of functions of degree at most `1` has degree at most the cardinality of
the index set. -/
theorem prod_mem_permLowDegree {ι : Type*} (s : Finset ι)
    {f : ι → Equiv.Perm (Fin n) → R} (hf : ∀ i ∈ s, f i ∈ permLowDegree R n 1) :
    (∏ i ∈ s, f i) ∈ permLowDegree R n s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_permLowDegree (R := R) (n := n) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
    exact mul_mem_permLowDegree (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Composing a monomial with right multiplication by `σ` yields another monomial of the same
cardinality. -/
theorem permMonomial_comp_mul_right (S : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ permMonomial R S (π * σ)) =
      permMonomial R (S.image fun p ↦ (σ p.1, p.2)) := by
  funext π
  simp only [permMonomial, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Equiv.Perm.mul_apply]
  rfl

/-- `permLowDegree` is invariant under right multiplication by any permutation `σ`. -/
theorem comp_mul_right_mem_permLowDegree {f : Equiv.Perm (Fin n) → R} {d : ℕ}
    (hf : f ∈ permLowDegree R n d) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ f (π * σ)) ∈ permLowDegree R n d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [permMonomial_comp_mul_right]
    exact permMonomial_mem_permLowDegree (Finset.card_image_le.trans hS)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih => exact Submodule.smul_mem _ c ih

/-- Composing a monomial with left multiplication by `σ` yields another monomial of the same
cardinality. -/
theorem permMonomial_comp_mul_left (S : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ permMonomial R S (σ * π)) =
      permMonomial R (S.image fun p ↦ (p.1, σ.symm p.2)) := by
  funext π
  simp only [permMonomial, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Equiv.Perm.mul_apply]
  refine if_congr ?_ rfl rfl
  constructor <;> intro h p hp
  · rw [← h p hp, Equiv.symm_apply_apply]
  · rw [h p hp, Equiv.apply_symm_apply]

/-- `permLowDegree` is invariant under left multiplication by any permutation `σ`. -/
theorem comp_mul_left_mem_permLowDegree {f : Equiv.Perm (Fin n) → R} {d : ℕ}
    (hf : f ∈ permLowDegree R n d) (σ : Equiv.Perm (Fin n)) :
    (fun π ↦ f (σ * π)) ∈ permLowDegree R n d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [permMonomial_comp_mul_left]
    exact permMonomial_mem_permLowDegree (Finset.card_image_le.trans hS)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih => exact Submodule.smul_mem _ c ih

/-- Every function on `Equiv.Perm (Fin n)` has degree at most `n - 1`. -/
theorem mem_permLowDegree_sub_one (f : Equiv.Perm (Fin n) → R) :
    f ∈ permLowDegree R n (n - 1) := by
  classical
  cases n with
  | zero =>
    have hconst : f = fun _ ↦ f 1 := by
      funext π
      exact congrArg f (Subsingleton.elim π 1)
    rw [hconst]
    exact const_mem_permLowDegree 0 (f 1)
  | succ m =>
    have hdecomp : f = ∑ σ : Equiv.Perm (Fin (m + 1)),
        f σ • permMonomial R ((Finset.univ.erase (0 : Fin (m + 1))).image fun i ↦ (i, σ i)) := by
      funext π
      rw [Finset.sum_apply, Finset.sum_eq_single π]
      · simp [permMonomial]
      · intro σ _ hσ
        simp only [Pi.smul_apply, smul_eq_mul, permMonomial, mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        have hnot : ¬∀ i ∈ Finset.univ.erase (0 : Fin (m + 1)), π i = σ i := by
          intro hall
          apply hσ
          refine Equiv.ext fun i ↦ ?_
          by_cases hi : i = 0
          · subst hi
            by_contra hne
            obtain ⟨j, hj⟩ := σ.surjective (π 0)
            have hj0 : j ≠ 0 := fun h0 ↦ hne (by rw [← hj, h0])
            have hπj : π j = σ j := hall j (mem_erase.mpr ⟨hj0, mem_univ j⟩)
            exact hj0 (π.injective (hπj.trans hj))
          · exact (hall i (mem_erase.mpr ⟨hi, mem_univ i⟩)).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      · intro h; exact absurd (mem_univ π) h
    rw [hdecomp]
    refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ (f σ) ?_
    refine permMonomial_mem_permLowDegree ?_
    refine Finset.card_image_le.trans ?_
    simp

/-- Every `d`-junta lies in `permLowDegree R n d`. -/
theorem mem_permLowDegree_of_isPermJunta {d : ℕ} {g : Equiv.Perm (Fin n) → R}
    (hg : IsPermJunta d g) : g ∈ permLowDegree R n d := by
  classical
  obtain ⟨I, hI, hdep⟩ := hg
  have hdecomp : g = ∑ τ : I → Fin n,
      (if h : ∃ π : Equiv.Perm (Fin n), ∀ i : I, π i.1 = τ i
        then g h.choose
        else 0) • permMonomial R (I.attach.image fun i ↦ (i.1, τ i)) := by
    funext π
    rw [Finset.sum_apply]
    let τ₀ : I → Fin n := fun i ↦ π i.1
    rw [Finset.sum_eq_single τ₀]
    · have hex : ∃ σ : Equiv.Perm (Fin n), ∀ i : I, σ i.1 = τ₀ i := ⟨π, fun _ ↦ rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, hex, ↓reduceDIte, permMonomial, mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hcond : ∀ i ∈ I.attach, π i.1 = τ₀ i := fun _ _ ↦ rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), mul_one]
      exact (hdep hex.choose π fun i hi ↦ hex.choose_spec ⟨i, hi⟩).symm
    · intro τ _ hτ
      simp only [Pi.smul_apply, smul_eq_mul, permMonomial, mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      have hnot : ¬∀ i ∈ I.attach, π i.1 = τ i := by
        intro hall
        apply hτ
        funext i
        exact (hall i (mem_attach I i)).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    · intro h; exact absurd (mem_univ τ₀) h
  rw [hdecomp]
  refine Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ ?_
  refine permMonomial_mem_permLowDegree ?_
  exact Finset.card_image_le.trans (by simpa using hI)

/-- Equivalence of degree definitions (1): the span of size-`≤ d` indicator monomials equals
the span of `d`-juntas on `Equiv.Perm (Fin n)`. -/
theorem permLowDegree_eq_permJuntaSpan (d : ℕ) :
    permLowDegree R n d = permJuntaSpan R n d := by
  apply le_antisymm
  · rw [permLowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨S.image Prod.fst, Finset.card_image_le.trans hS, fun π σ hπσ ↦ ?_⟩
    simp only [permMonomial]
    refine if_congr ?_ rfl rfl
    exact forall₂_congr fun p hp ↦ by rw [hπσ p.1 (mem_image_of_mem Prod.fst hp)]
  · rw [permJuntaSpan, Submodule.span_le]
    rintro g hg
    exact mem_permLowDegree_of_isPermJunta hg

/-- Every multivariate polynomial of total degree at most `d` evaluates on permutation matrices
to a function in `permLowDegree R n d`. -/
theorem evalPermPoly_mem_permLowDegree {P : MvPolynomial (Fin n × Fin n) R} {d : ℕ}
    (hP : P.totalDegree ≤ d) : evalPermPoly R P ∈ permLowDegree R n d := by
  classical
  have hsum : evalPermPoly R P =
      ∑ s ∈ P.support, P.coeff s • permMonomial R s.support := by
    funext π
    simp only [evalPermPoly, MvPolynomial.eval_eq', Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, permMonomial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ s.support) fun p _ hp ↦ by
      have h0 : s p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [h0, pow_zero]]
    have hpow : ∏ p ∈ s.support, permMatrix R π p ^ s p =
        ∏ p ∈ s.support, if π p.1 = p.2 then (1 : R) else 0 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpos : s p ≠ 0 := Finsupp.mem_support_iff.mp hp
      simp only [permMatrix]
      split_ifs <;> simp [hpos]
    rw [hpow, Finset.prod_boole]
    convert rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ (P.coeff s) ?_
  have hcard : s.support.card ≤ d := by
    have hle1 : s.support.card ≤ s.sum fun _ e ↦ e := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun p hp ↦
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    exact hle1.trans ((MvPolynomial.le_totalDegree hs).trans hP)
  exact permMonomial_mem_permLowDegree hcard

/-- Equivalence of degree definitions (2): the span of size-`≤ d` indicator monomials equals
the space of evaluations of multivariate polynomials of total degree at most `d` in the
permutation matrix indicators. -/
theorem permLowDegree_eq_permPolyLowDegree (d : ℕ) :
    permLowDegree R n d = permPolyLowDegree R n d := by
  classical
  apply le_antisymm
  · rw [permLowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    let P : MvPolynomial (Fin n × Fin n) R := ∏ p ∈ S, MvPolynomial.X p
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd S _).trans ?_
      have h1 : ∀ p ∈ S,
          (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R).totalDegree ≤ 1 := fun p _ ↦
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (Finset.sum_le_sum h1).trans (by simpa using hS)
    · funext π
      simp only [P, evalPermPoly, map_prod, MvPolynomial.eval_X, permMatrix, permMonomial]
      rw [Finset.prod_boole]
      convert rfl
  · rw [permPolyLowDegree, Submodule.span_le]
    rintro _ ⟨P, hP, rfl⟩
    exact evalPermPoly_mem_permLowDegree hP

end LowDegreeBasics


/-- The degree `deg(f)` of a Boolean function `f : Equiv.Perm (Fin n) → Bool`. -/
@[expose] noncomputable def permDegree {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {d | (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n d}

/-- `f` lies in `permLowDegree ℝ n (permDegree f)`. -/
theorem bitVal_mem_permLowDegree_permDegree {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n (permDegree f) :=
  Nat.sInf_mem (s := {d | (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n d})
    ⟨n - 1, mem_permLowDegree_sub_one _⟩

/-- `permDegree f ≤ d` iff `bitVal ℝ ∘ f ∈ permLowDegree ℝ n d`. -/
theorem permDegree_le_iff {n d : ℕ} {f : Equiv.Perm (Fin n) → Bool} :
    permDegree f ≤ d ↔ (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) ∈ permLowDegree ℝ n d :=
  ⟨fun h ↦ permLowDegree_mono h (bitVal_mem_permLowDegree_permDegree f), fun h ↦ Nat.sInf_le h⟩

/-- Every Boolean function on `S_n` has degree at most `n - 1`. -/
theorem permDegree_le_sub_one {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    permDegree f ≤ n - 1 :=
  permDegree_le_iff.mpr (mem_permLowDegree_sub_one _)

/-- The `ε`-approximate degree `adeg_ε(f)` of a Boolean function on `S_n`. -/
@[expose] noncomputable def permApproxDegree {n : ℕ} (ε : ℝ)
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {d | ∃ p ∈ permLowDegree ℝ n d,
    ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε}

/-- Existence of a real low-degree approximant attaining `permApproxDegree ε f` for `ε ≥ 0`. -/
theorem exists_mem_permLowDegree_permApproxDegree {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Equiv.Perm (Fin n) → Bool) :
    ∃ p ∈ permLowDegree ℝ n (permApproxDegree ε f),
      ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε :=
  Nat.sInf_mem
    (s := {d | ∃ p ∈ permLowDegree ℝ n d, ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε})
    ⟨permDegree f, fun π ↦ Cslib.BitString.bitVal ℝ (f π),
      bitVal_mem_permLowDegree_permDegree f, fun π ↦ by simpa using hε⟩

/-- `permApproxDegree ε f ≤ d` whenever some `p ∈ permLowDegree ℝ n d` approximates `f`
within `ε`. -/
theorem permApproxDegree_le_of_exists {n d : ℕ} {ε : ℝ} {f : Equiv.Perm (Fin n) → Bool}
    {p : Equiv.Perm (Fin n) → ℝ} (hp : p ∈ permLowDegree ℝ n d)
    (hpf : ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε) :
    permApproxDegree ε f ≤ d :=
  Nat.sInf_le ⟨p, hp, hpf⟩

/-! ## Decision tree complexity on `S_n` -/

/-- A deterministic decision tree on `Equiv.Perm (Fin n)` with both row queries `π(i) = ?`
and column queries `π⁻¹(j) = ?`. -/
inductive PermDecisionTree (n : ℕ) (β : Type*) where
  /-- A leaf outputting a constant value. -/
  | leaf (val : β) : PermDecisionTree n β
  /-- A row query branching on the value of `π(i)`. -/
  | queryRow (i : Fin n) (children : Fin n → PermDecisionTree n β) : PermDecisionTree n β
  /-- A column query branching on the value of `π⁻¹(j)`. -/
  | queryCol (j : Fin n) (children : Fin n → PermDecisionTree n β) : PermDecisionTree n β

/-- Evaluation of a `PermDecisionTree` on a permutation `π`. -/
@[expose] def PermDecisionTree.eval {n : ℕ} {β : Type*} :
    PermDecisionTree n β → Equiv.Perm (Fin n) → β
  | .leaf b, _ => b
  | .queryRow i c, π => (c (π i)).eval π
  | .queryCol j c, π => (c (π.symm j)).eval π

/-- Depth (worst-case number of queries) of a `PermDecisionTree`. -/
@[expose] def PermDecisionTree.depth {n : ℕ} {β : Type*} : PermDecisionTree n β → ℕ
  | .leaf _ => 0
  | .queryRow _ c => 1 + Finset.univ.sup fun k ↦ (c k).depth
  | .queryCol _ c => 1 + Finset.univ.sup fun k ↦ (c k).depth

/-- Build a decision tree querying rows `0, 1, …, k - 1` and evaluating `f` on the uniquely
determined permutation at the leaves. -/
private noncomputable def permTreeAux {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    (k : ℕ) → (Fin n → Option (Fin n)) → PermDecisionTree n Bool
  | 0, partialMap =>
    letI := Classical.dec
    .leaf (if h : ∃ π : Equiv.Perm (Fin n), ∀ i, ∀ v, partialMap i = some v → π i = v
      then f h.choose else false)
  | k + 1, partialMap =>
    if hk : k < n then
      .queryRow ⟨k, hk⟩ fun v ↦
        permTreeAux f k (Function.update partialMap ⟨k, hk⟩ (some v))
    else
      permTreeAux f k partialMap

private theorem permTreeAux_depth_le {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (k : ℕ)
    (partialMap : Fin n → Option (Fin n)) :
    (permTreeAux f k partialMap).depth ≤ k := by
  induction k generalizing partialMap with
  | zero => simp [permTreeAux, PermDecisionTree.depth]
  | succ k ih =>
    simp only [permTreeAux]
    split_ifs with hk
    · simp only [PermDecisionTree.depth]
      have hsup : (Finset.univ.sup fun v : Fin n ↦
          (permTreeAux f k (Function.update partialMap ⟨k, hk⟩ (some v))).depth) ≤ k :=
        Finset.sup_le fun v _ ↦ ih (Function.update partialMap ⟨k, hk⟩ (some v))
      omega
    · exact (ih _).trans (Nat.le_succ k)

private theorem permTreeAux_eval {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (k : ℕ)
    (partialMap : Fin n → Option (Fin n)) (π : Equiv.Perm (Fin n))
    (hagree : ∀ i : Fin n, ∀ v, partialMap i = some v → π i = v)
    (hdom : ∀ i : Fin n, k ≤ i.val → partialMap i = some (π i)) :
    (permTreeAux f k partialMap).eval π = f π := by
  induction k generalizing partialMap with
  | zero =>
    simp only [permTreeAux, PermDecisionTree.eval]
    have hex : ∃ σ : Equiv.Perm (Fin n), ∀ i, ∀ v, partialMap i = some v → σ i = v :=
      ⟨π, hagree⟩
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = π :=
      Equiv.ext fun i ↦ hex.choose_spec i (π i) (hdom i (Nat.zero_le _))
    rw [heq]
  | succ k ih =>
    simp only [permTreeAux]
    split_ifs with hk
    · simp only [PermDecisionTree.eval]
      refine ih (Function.update partialMap ⟨k, hk⟩ (some (π ⟨k, hk⟩))) ?_ ?_
      · intro i v hv
        by_cases hi : i = ⟨k, hk⟩
        · subst hi
          simp only [Function.update_self, Option.some.injEq] at hv
          exact hv
        · rw [Function.update_of_ne hi] at hv
          exact hagree i v hv
      · intro i hi
        by_cases hi' : i = ⟨k, hk⟩
        · subst hi'; simp
        · rw [Function.update_of_ne hi']
          have hlt : k + 1 ≤ i.val := by
            have : i.val ≠ k := fun h ↦ hi' (Fin.ext h)
            omega
          exact hdom i hlt
    · refine ih partialMap hagree fun i hi ↦ hdom i ?_
      omega

/-- Every Boolean function on `S_n` is computed by a decision tree of depth at most `n`. -/
theorem exists_permDecisionTree {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ t : PermDecisionTree n Bool, (∀ π, t.eval π = f π) ∧ t.depth ≤ n := by
  refine ⟨permTreeAux f n (fun _ ↦ none), fun π ↦ ?_, permTreeAux_depth_le f n _⟩
  exact permTreeAux_eval f n (fun _ ↦ none) π (fun _ _ h ↦ by cases h)
    (fun i hi ↦ absurd hi (not_le_of_gt i.isLt))

/-- Deterministic decision tree complexity `D(f)` on `S_n`. -/
@[expose] noncomputable def permDecisionTreeComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {d | ∃ t : PermDecisionTree n Bool, (∀ π, t.eval π = f π) ∧ t.depth ≤ d}

/-- Existence of an optimal decision tree attaining `permDecisionTreeComplexity f`. -/
theorem exists_permDecisionTree_optimal {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ t : PermDecisionTree n Bool,
      (∀ π, t.eval π = f π) ∧ t.depth ≤ permDecisionTreeComplexity f :=
  Nat.sInf_mem
    (s := {d | ∃ t : PermDecisionTree n Bool, (∀ π, t.eval π = f π) ∧ t.depth ≤ d})
    ⟨n, exists_permDecisionTree f⟩

/-- Upper-bound rule for `permDecisionTreeComplexity`. -/
theorem permDecisionTreeComplexity_le {n d : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    (t : PermDecisionTree n Bool) (heval : ∀ π, t.eval π = f π) (hdepth : t.depth ≤ d) :
    permDecisionTreeComplexity f ≤ d :=
  Nat.sInf_le ⟨t, heval, hdepth⟩

/-! ## Certificate complexity and unambiguous certificate complexity on `S_n` -/

/-- A subset `S ⊆ Fin n` is a certificate for `f` at `π` if fixing `σ i = π i` for all
`i ∈ S` forces `f σ = f π`. -/
@[expose] def IsPermCertificate {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i ∈ S, σ i = π i) → f σ = f π

/-- The full set `Finset.univ` is always a certificate for `f` at `π`. -/
theorem isPermCertificate_univ {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : IsPermCertificate f π Finset.univ := by
  intro σ hσ
  have : σ = π := Equiv.ext fun i ↦ hσ i (mem_univ i)
  rw [this]

/-- Certificate complexity of `f` at input `π`, `C(f, π)`. -/
@[expose] noncomputable def permCertificateComplexityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n), IsPermCertificate f π S ∧ S.card ≤ k}

/-- Existence of a certificate at `π` of size at most `permCertificateComplexityAt f π`. -/
theorem exists_isPermCertificate_at {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n),
      IsPermCertificate f π S ∧ S.card ≤ permCertificateComplexityAt f π :=
  Nat.sInf_mem (s := {k | ∃ S : Finset (Fin n), IsPermCertificate f π S ∧ S.card ≤ k})
    ⟨n, Finset.univ, isPermCertificate_univ f π, by simp⟩

/-- Certificate complexity `C(f)` on `S_n`. -/
@[expose] noncomputable def permCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (permCertificateComplexityAt f)

/-- Value-specific certificate complexity `C_b(f)` on `S_n`. -/
@[expose] noncomputable def permCertificateComplexityOn {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun π ↦ f π = b).sup (permCertificateComplexityAt f)

/-- `C(f, π) ≤ C_b(f)` whenever `f π = b`. -/
theorem permCertificateComplexityAt_le_on {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    {π : Equiv.Perm (Fin n)} {b : Bool} (h : f π = b) :
    permCertificateComplexityAt f π ≤ permCertificateComplexityOn f b :=
  Finset.le_sup (mem_filter.mpr ⟨mem_univ π, h⟩)

/-- `C_b(f) ≤ C(f)`. -/
theorem permCertificateComplexityOn_le {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (b : Bool) :
    permCertificateComplexityOn f b ≤ permCertificateComplexity f :=
  Finset.sup_le fun π _ ↦ Finset.le_sup (mem_univ π)

/-- A collection `C` of partial-permutation certificates forms an unambiguous certificate
cover for `f` if each `p ∈ C` is monochromatic for `f` and every `π ∈ S_n` satisfies a
unique `p ∈ C`. -/
@[expose] def IsPermUnambiguousCertCover {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (C : Finset (Finset (Fin n × Fin n))) : Prop :=
  (∀ p ∈ C, ∀ π σ : Equiv.Perm (Fin n),
    (∀ x ∈ p, π x.1 = x.2) → (∀ x ∈ p, σ x.1 = x.2) → f π = f σ) ∧
  (∀ π : Equiv.Perm (Fin n), ∃! p, p ∈ C ∧ ∀ x ∈ p, π x.1 = x.2)

/-- Every function on `S_n` has the trivial unambiguous cover consisting of full graphs of
all permutations. -/
theorem exists_isPermUnambiguousCertCover {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ C : Finset (Finset (Fin n × Fin n)),
      IsPermUnambiguousCertCover f C ∧ ∀ p ∈ C, p.card ≤ n := by
  classical
  let graph (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.image fun i ↦ (i, σ i)
  refine ⟨Finset.univ.image graph, ⟨?_, ?_⟩, ?_⟩
  · intro p hp π σ hπ hσ
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hp
    have h1 : π = τ := Equiv.ext fun i ↦ hπ (i, τ i) (mem_image_of_mem _ (mem_univ i))
    have h2 : σ = τ := Equiv.ext fun i ↦ hσ (i, τ i) (mem_image_of_mem _ (mem_univ i))
    rw [h1, h2]
  · intro π
    refine ⟨graph π, ⟨mem_image_of_mem _ (mem_univ π), fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      rfl
    · rintro p ⟨hp, hπp⟩
      obtain ⟨τ, -, rfl⟩ := mem_image.mp hp
      have hτ : τ = π := Equiv.ext fun i ↦ (hπp (i, τ i) (mem_image_of_mem _ (mem_univ i))).symm
      rw [hτ]
  · intro p hp
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hp
    exact Finset.card_image_le.trans (by simp)

/-- Unambiguous certificate complexity `UC(f)` on `S_n`. -/
@[expose] noncomputable def permUnambiguousCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  sInf {w | ∃ C : Finset (Finset (Fin n × Fin n)),
    IsPermUnambiguousCertCover f C ∧ ∀ p ∈ C, p.card ≤ w}

/-- Existence of an optimal unambiguous certificate cover attaining `UC(f)`. -/
theorem exists_isPermUnambiguousCertCover_optimal {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    ∃ C : Finset (Finset (Fin n × Fin n)),
      IsPermUnambiguousCertCover f C ∧
        ∀ p ∈ C, p.card ≤ permUnambiguousCertificateComplexity f :=
  Nat.sInf_mem
    (s := {w | ∃ C : Finset (Finset (Fin n × Fin n)),
      IsPermUnambiguousCertCover f C ∧ ∀ p ∈ C, p.card ≤ w})
    ⟨n, exists_isPermUnambiguousCertCover f⟩

/-! ## Sensitivity, block sensitivity, and fractional block sensitivity on `S_n` -/

/-- A 2-element subset `e = {a, b} ⊆ Fin n` is a sensitive transposition for `f` at `π`
if swapping `a` and `b` flips `f`. -/
@[expose] def IsPermSensitiveSwap {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (e : Finset (Fin n)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ e = {a, b} ∧ f (π * Equiv.swap a b) ≠ f π

/-- The family of pairwise disjoint sets of sensitive transpositions at `π`. -/
@[expose] noncomputable def permSensitiveSwapFamilies {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : Finset (Finset (Finset (Fin n))) :=
  letI := Classical.dec
  Finset.univ.filter fun F ↦
    (∀ e ∈ F, IsPermSensitiveSwap f π e) ∧
      (F : Set (Finset (Fin n))).Pairwise Disjoint

/-- Sensitivity of `f` at `π`, `s(f, π)`: the maximum number of pairwise disjoint sensitive
transpositions at `π`. -/
@[expose] noncomputable def permSensitivityAt {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (permSensitiveSwapFamilies f π).sup Finset.card

/-- Sensitivity `s(f)` on `S_n`. -/
@[expose] noncomputable def permSensitivity {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (permSensitivityAt f)

/-- A subset `B ⊆ Fin n` is a sensitive block for `f` at `π` if some permutation `σ`
agreeing with `π` outside `B` satisfies `f σ ≠ f π`. -/
@[expose] def IsPermSensitiveBlock {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ i ∉ B, σ i = π i) ∧ f σ ≠ f π

/-- The family of pairwise disjoint collections of sensitive blocks at `π`. -/
@[expose] noncomputable def permSensitiveBlockFamilies {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : Finset (Finset (Finset (Fin n))) :=
  letI := Classical.dec
  Finset.univ.filter fun F ↦
    (∀ B ∈ F, IsPermSensitiveBlock f π B) ∧
      (F : Set (Finset (Fin n))).Pairwise Disjoint

/-- Block sensitivity of `f` at `π`, `bs(f, π)`. -/
@[expose] noncomputable def permBlockSensitivityAt {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (permSensitiveBlockFamilies f π).sup Finset.card

/-- Block sensitivity `bs(f)` on `S_n`. -/
@[expose] noncomputable def permBlockSensitivity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℕ :=
  Finset.univ.sup (permBlockSensitivityAt f)

/-- Value-specific block sensitivity `bs_b(f)` on `S_n`. -/
@[expose] noncomputable def permBlockSensitivityOn {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun π ↦ f π = b).sup (permBlockSensitivityAt f)

/-- `bs(f, π) ≤ bs_b(f)` whenever `f π = b`. -/
theorem permBlockSensitivityAt_le_on {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    {π : Equiv.Perm (Fin n)} {b : Bool} (h : f π = b) :
    permBlockSensitivityAt f π ≤ permBlockSensitivityOn f b :=
  Finset.le_sup (mem_filter.mpr ⟨mem_univ π, h⟩)

/-- `bs_b(f) ≤ bs(f)`. -/
theorem permBlockSensitivityOn_le {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) (b : Bool) :
    permBlockSensitivityOn f b ≤ permBlockSensitivity f :=
  Finset.sup_le fun π _ ↦ Finset.le_sup (mem_univ π)

/-- A valid fractional block weight function at `π`: nonnegative weights supported on
sensitive blocks whose total weight covering any coordinate `i` is at most `1`. -/
@[expose] def IsPermFractionalBlockWeight {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧
  (∀ B, ¬IsPermSensitiveBlock f π B → w B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B ≤ 1)

/-- Fractional block sensitivity of `f` at `π`, `fbs(f, π)`. -/
@[expose] noncomputable def permFractionalBlockSensitivityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) : ℝ :=
  sSup {v : ℝ | ∃ w : Finset (Fin n) → ℝ,
    IsPermFractionalBlockWeight f π w ∧ v = ∑ B : Finset (Fin n), w B}

/-- Fractional block sensitivity `fbs(f)` on `S_n`. -/
@[expose] noncomputable def permFractionalBlockSensitivity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (permFractionalBlockSensitivityAt f)


/-! ## Elementary chain: `s ≤ bs ≤ fbs ≤ C ≤ UC ≤ D` and `adeg ≤ deg ≤ UC` -/

/-- Every sensitive transposition is a sensitive block. -/
theorem isPermSensitiveBlock_of_swap {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {e : Finset (Fin n)} (he : IsPermSensitiveSwap f π e) :
    IsPermSensitiveBlock f π e := by
  obtain ⟨a, b, -, rfl, hne⟩ := he
  refine ⟨π * Equiv.swap a b, fun i hi ↦ ?_, hne⟩
  have hia : i ≠ a := fun h ↦ hi (by simp [h])
  have hib : i ≠ b := fun h ↦ hi (by simp [h])
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]

/-- Sensitivity is at most block sensitivity at every input: `s(f, π) ≤ bs(f, π)`. -/
theorem permSensitivityAt_le_permBlockSensitivityAt {n : ℕ} (f : Equiv.Perm (Fin n) → Bool)
    (π : Equiv.Perm (Fin n)) :
    permSensitivityAt f π ≤ permBlockSensitivityAt f π := by
  classical
  refine Finset.sup_le fun F hF ↦ ?_
  have hF' : F ∈ permSensitiveBlockFamilies f π := by
    simp only [permSensitiveSwapFamilies, mem_filter, mem_univ, true_and] at hF
    simp only [permSensitiveBlockFamilies, mem_filter, mem_univ, true_and]
    exact ⟨fun e he ↦ isPermSensitiveBlock_of_swap (hF.1 e he), hF.2⟩
  exact Finset.le_sup (f := Finset.card) hF'

/-- Sensitivity is at most block sensitivity: `s(f) ≤ bs(f)`. -/
theorem permSensitivity_le_permBlockSensitivity {n : ℕ} (f : Equiv.Perm (Fin n) → Bool) :
    permSensitivity f ≤ permBlockSensitivity f :=
  Finset.sup_le fun π _ ↦
    (permSensitivityAt_le_permBlockSensitivityAt f π).trans (Finset.le_sup (mem_univ π))

/-- Every sensitive block meets every certificate at `π`. -/
theorem exists_mem_inter_of_isPermCertificate {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {S B : Finset (Fin n)}
    (hS : IsPermCertificate f π S) (hB : IsPermSensitiveBlock f π B) :
    ∃ i ∈ S, i ∈ B := by
  by_contra h
  push Not at h
  obtain ⟨σ, hσ, hne⟩ := hB
  exact hne (hS σ fun i hi ↦ hσ i (h i hi))

/-- Any fractional block weight at `π` has total weight bounded above by any certificate size. -/
theorem sum_le_card_of_isPermFractionalBlockWeight {n : ℕ} {f : Equiv.Perm (Fin n) → Bool}
    {π : Equiv.Perm (Fin n)} {w : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    (hw : IsPermFractionalBlockWeight f π w) (hS : IsPermCertificate f π S) :
    ∑ B : Finset (Fin n), w B ≤ (S.card : ℝ) := by
  classical
  have hle1 : ∑ B : Finset (Fin n), w B ≤
      ∑ B : Finset (Fin n), ∑ i ∈ S, if i ∈ B then w B else 0 := by
    refine Finset.sum_le_sum fun B _ ↦ ?_
    by_cases hB : IsPermSensitiveBlock f π B
    · obtain ⟨i₀, hi₀S, hi₀B⟩ := exists_mem_inter_of_isPermCertificate hS hB
      calc w B = (fun i ↦ if i ∈ B then w B else 0) i₀ := by simp [hi₀B]
        _ ≤ ∑ i ∈ S, (fun i ↦ if i ∈ B then w B else 0) i :=
          Finset.single_le_sum (f := fun i ↦ if i ∈ B then w B else 0)
            (fun i _ ↦ by split_ifs <;> linarith [hw.1 B]) hi₀S
    · rw [hw.2.1 B hB]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs <;> linarith [hw.1 B]
  have hswap : ∑ B : Finset (Fin n), ∑ i ∈ S, (if i ∈ B then w B else 0) =
      ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have hle2 : ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B ≤
      (S.card : ℝ) := by
    calc ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B
        ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw.2.2 i
      _ = (S.card : ℝ) := by simp
  linarith

/-- Fractional block sensitivity at `π` is at least block sensitivity at `π`. -/
theorem permBlockSensitivityAt_le_permFractionalBlockSensitivityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) :
    (permBlockSensitivityAt f π : ℝ) ≤ permFractionalBlockSensitivityAt f π := by
  classical
  have hne : (permSensitiveBlockFamilies f π).Nonempty := ⟨∅, by simp [permSensitiveBlockFamilies]⟩
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [permBlockSensitivityAt, hFcard]
  simp only [permSensitiveBlockFamilies, mem_filter, mem_univ, true_and] at hF
  let w : Finset (Fin n) → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hw : IsPermFractionalBlockWeight f π w := by
    refine ⟨fun B ↦ by simp only [w]; split_ifs <;> norm_num, ?_, ?_⟩
    · intro B hB
      have hnot : B ∉ F := fun h ↦ hB (hF.1 B h)
      simp [w, hnot]
    · intro i
      have hcard_le : (F.filter fun B ↦ i ∈ B).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro B₁ hB₁ B₂ hB₂
        by_contra hneB
        have h1 := mem_filter.mp hB₁
        have h2 := mem_filter.mp hB₂
        exact Finset.disjoint_left.mp (hF.2 h1.1 h2.1 hneB) h1.2 h2.2
      have hset : (Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B)).filter (fun B ↦ B ∈ F) =
          F.filter fun B ↦ i ∈ B := by
        ext B
        simp [and_comm]
      have hsum : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i ∈ B), w B =
          ((F.filter fun B ↦ i ∈ B).card : ℝ) := by
        simp only [w, Finset.sum_boole, hset]
      rw [hsum]
      exact_mod_cast hcard_le
  have hsumF : ∑ B : Finset (Fin n), w B = (F.card : ℝ) := by simp [w]
  have hbdd : BddAbove {v : ℝ | ∃ w' : Finset (Fin n) → ℝ,
      IsPermFractionalBlockWeight f π w' ∧ v = ∑ B : Finset (Fin n), w' B} := by
    refine ⟨(n : ℝ), ?_⟩
    rintro v ⟨w', hw', rfl⟩
    simpa using sum_le_card_of_isPermFractionalBlockWeight hw' (isPermCertificate_univ f π)
  exact le_csSup hbdd ⟨w, hw, hsumF.symm⟩

/-- Block sensitivity is at most fractional block sensitivity: `bs(f) ≤ fbs(f)`. -/
theorem permBlockSensitivity_le_permFractionalBlockSensitivity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    (permBlockSensitivity f : ℝ) ≤ permFractionalBlockSensitivity f := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (permBlockSensitivityAt f)
  rw [permBlockSensitivity, hπ]
  exact (permBlockSensitivityAt_le_permFractionalBlockSensitivityAt f π).trans
    (Finset.le_sup' (permFractionalBlockSensitivityAt f) (mem_univ π))

/-- Fractional block sensitivity at `π` is at most certificate complexity at `π`. -/
theorem permFractionalBlockSensitivityAt_le_permCertificateComplexityAt {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) (π : Equiv.Perm (Fin n)) :
    permFractionalBlockSensitivityAt f π ≤ (permCertificateComplexityAt f π : ℝ) := by
  obtain ⟨S, hS, hScard⟩ := exists_isPermCertificate_at f π
  have hne : {v : ℝ | ∃ w : Finset (Fin n) → ℝ,
      IsPermFractionalBlockWeight f π w ∧ v = ∑ B : Finset (Fin n), w B}.Nonempty :=
    ⟨0, fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ by simp⟩, by simp⟩
  refine csSup_le hne ?_
  rintro v ⟨w, hw, rfl⟩
  exact (sum_le_card_of_isPermFractionalBlockWeight hw hS).trans (by exact_mod_cast hScard)

/-- Fractional block sensitivity is at most certificate complexity: `fbs(f) ≤ C(f)`. -/
theorem permFractionalBlockSensitivity_le_permCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permFractionalBlockSensitivity f ≤ (permCertificateComplexity f : ℝ) := by
  refine Finset.sup'_le _ _ fun π _ ↦ ?_
  exact (permFractionalBlockSensitivityAt_le_permCertificateComplexityAt f π).trans
    (by exact_mod_cast Finset.le_sup (f := permCertificateComplexityAt f) (mem_univ π))

/-- Block sensitivity is at most certificate complexity: `bs(f) ≤ C(f)`. -/
theorem permBlockSensitivity_le_permCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permBlockSensitivity f ≤ permCertificateComplexity f := by
  have h := (permBlockSensitivity_le_permFractionalBlockSensitivity f).trans
    (permFractionalBlockSensitivity_le_permCertificateComplexity f)
  exact_mod_cast h

/-- Certificate complexity is at most unambiguous certificate complexity: `C(f) ≤ UC(f)`. -/
theorem permCertificateComplexity_le_permUnambiguousCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permCertificateComplexity f ≤ permUnambiguousCertificateComplexity f := by
  classical
  obtain ⟨C, ⟨hmono, huniq⟩, hwidth⟩ := exists_isPermUnambiguousCertCover_optimal f
  refine Finset.sup_le fun π _ ↦ ?_
  obtain ⟨p, ⟨hpC, hπp⟩, -⟩ := huniq π
  refine Nat.sInf_le ⟨p.image Prod.fst, ?_, Finset.card_image_le.trans (hwidth p hpC)⟩
  intro σ hσ
  refine hmono p hpC σ π (fun x hx ↦ ?_) hπp
  rw [hσ x.1 (mem_image_of_mem Prod.fst hx), hπp x hx]

/-- Degree is at most unambiguous certificate complexity: `deg(f) ≤ UC(f)`. -/
theorem permDegree_le_permUnambiguousCertificateComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permDegree f ≤ permUnambiguousCertificateComplexity f := by
  classical
  obtain ⟨C, ⟨hmono, huniq⟩, hwidth⟩ := exists_isPermUnambiguousCertCover_optimal f
  rw [permDegree_le_iff]
  let val (p : Finset (Fin n × Fin n)) : ℝ :=
    if h : ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ p, σ x.1 = x.2
    then Cslib.BitString.bitVal ℝ (f h.choose)
    else 0
  have hdecomp : (fun π ↦ Cslib.BitString.bitVal ℝ (f π)) =
      ∑ p ∈ C, val p • permMonomial ℝ p := by
    funext π
    rw [Finset.sum_apply]
    obtain ⟨p₀, ⟨hp₀C, hπp₀⟩, hp₀uniq⟩ := huniq π
    rw [Finset.sum_eq_single p₀]
    · simp only [Pi.smul_apply, smul_eq_mul, permMonomial, val]
      have hex : ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ p₀, σ x.1 = x.2 := ⟨π, hπp₀⟩
      simp only [hex, ↓reduceDIte, eq_true hπp₀, ↓reduceIte, mul_one]
      rw [hmono p₀ hp₀C hex.choose π hex.choose_spec hπp₀]
    · intro p hpC hpne
      simp only [Pi.smul_apply, smul_eq_mul, permMonomial]
      have hnot : ¬∀ x ∈ p, π x.1 = x.2 := fun h ↦ hpne (hp₀uniq p ⟨hpC, h⟩)
      simp only [eq_false hnot, ↓reduceIte, mul_zero]
    · intro h; exact absurd hp₀C h
  rw [hdecomp]
  exact Submodule.sum_mem _ fun p hpC ↦
    Submodule.smul_mem _ (val p) (permMonomial_mem_permLowDegree (hwidth p hpC))

/-- Approximate degree is at most exact degree for every `ε ≥ 0`. -/
theorem permApproxDegree_le_permDegree {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : Equiv.Perm (Fin n) → Bool) :
    permApproxDegree ε f ≤ permDegree f :=
  permApproxDegree_le_of_exists (bitVal_mem_permLowDegree_permDegree f)
    (fun π ↦ by simpa using hε)

/-- Unambiguous partial-permutation cover induced by the leaves of a `PermDecisionTree`. -/
private def treeCertCover {n : ℕ} :
    PermDecisionTree n Bool → Finset (Finset (Fin n × Fin n))
  | .leaf _ => {∅}
  | .queryRow i c => Finset.univ.biUnion fun v ↦ (treeCertCover (c v)).image (insert (i, v))
  | .queryCol j c => Finset.univ.biUnion fun u ↦ (treeCertCover (c u)).image (insert (u, j))

private theorem treeCertCover_spec {n : ℕ} (t : PermDecisionTree n Bool) :
    IsPermUnambiguousCertCover t.eval (treeCertCover t) ∧
      ∀ p ∈ treeCertCover t, p.card ≤ t.depth := by
  induction t with
  | leaf b =>
    refine ⟨⟨fun _ _ _ _ _ _ ↦ rfl, fun π ↦ ?_⟩, fun p hp ↦ ?_⟩
    · refine ⟨∅, ⟨by simp [treeCertCover], fun _ hx ↦ absurd hx (notMem_empty _)⟩, ?_⟩
      rintro q ⟨hq, -⟩
      simpa [treeCertCover] using hq
    · simp only [treeCertCover, mem_singleton] at hp
      subst hp
      simp [PermDecisionTree.depth]
  | queryRow i c ih =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp π σ hπ hσ
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨v, q, hq, rfl⟩ := hp
      have hπi : π i = v := hπ (i, v) (mem_insert_self _ _)
      have hσi : σ i = v := hσ (i, v) (mem_insert_self _ _)
      simp only [PermDecisionTree.eval, hπi, hσi]
      exact (ih v).1.1 q hq π σ
        (fun x hx ↦ hπ x (mem_insert_of_mem hx))
        (fun x hx ↦ hσ x (mem_insert_of_mem hx))
    · intro π
      obtain ⟨q, ⟨hq, hπq⟩, hquniq⟩ := (ih (π i)).1.2 π
      refine ⟨insert (i, π i) q, ⟨?_, ?_⟩, ?_⟩
      · simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨π i, q, hq, rfl⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · rfl
        · exact hπq x hx'
      · rintro p ⟨hp, hπp⟩
        simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
        obtain ⟨v, q', hq', rfl⟩ := hp
        have hv : v = π i := (hπp (i, v) (mem_insert_self _ _)).symm
        subst hv
        have hqq' : q' = q := hquniq q' ⟨hq', fun x hx ↦ hπp x (mem_insert_of_mem hx)⟩
        rw [hqq']
    · intro p hp
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨v, q, hq, rfl⟩ := hp
      have h1 : (insert (i, v) q).card ≤ q.card + 1 := Finset.card_insert_le _ _
      have h2 : q.card ≤ (c v).depth := (ih v).2 q hq
      have h3 : (c v).depth ≤ Finset.univ.sup fun k ↦ (c k).depth :=
        Finset.le_sup (f := fun k ↦ (c k).depth) (mem_univ v)
      simp only [PermDecisionTree.depth]
      omega
  | queryCol j c ih =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp π σ hπ hσ
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨u, q, hq, rfl⟩ := hp
      have hπuj : π u = j := hπ (u, j) (mem_insert_self _ _)
      have hσuj : σ u = j := hσ (u, j) (mem_insert_self _ _)
      have hπj : π.symm j = u := by rw [← hπuj, Equiv.symm_apply_apply]
      have hσj : σ.symm j = u := by rw [← hσuj, Equiv.symm_apply_apply]
      simp only [PermDecisionTree.eval, hπj, hσj]
      exact (ih u).1.1 q hq π σ
        (fun x hx ↦ hπ x (mem_insert_of_mem hx))
        (fun x hx ↦ hσ x (mem_insert_of_mem hx))
    · intro π
      obtain ⟨q, ⟨hq, hπq⟩, hquniq⟩ := (ih (π.symm j)).1.2 π
      refine ⟨insert (π.symm j, j) q, ⟨?_, ?_⟩, ?_⟩
      · simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨π.symm j, q, hq, rfl⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · simp
        · exact hπq x hx'
      · rintro p ⟨hp, hπp⟩
        simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
        obtain ⟨u, q', hq', rfl⟩ := hp
        have hπuj : π u = j := hπp (u, j) (mem_insert_self _ _)
        have hu : u = π.symm j := by rw [← hπuj, Equiv.symm_apply_apply]
        subst hu
        have hqq' : q' = q := hquniq q' ⟨hq', fun x hx ↦ hπp x (mem_insert_of_mem hx)⟩
        rw [hqq']
    · intro p hp
      simp only [treeCertCover, mem_biUnion, mem_univ, true_and, mem_image] at hp
      obtain ⟨u, q, hq, rfl⟩ := hp
      have h1 : (insert (u, j) q).card ≤ q.card + 1 := Finset.card_insert_le _ _
      have h2 : q.card ≤ (c u).depth := (ih u).2 q hq
      have h3 : (c u).depth ≤ Finset.univ.sup fun k ↦ (c k).depth :=
        Finset.le_sup (f := fun k ↦ (c k).depth) (mem_univ u)
      simp only [PermDecisionTree.depth]
      omega

/-- Unambiguous certificate complexity is at most decision tree complexity: `UC(f) ≤ D(f)`. -/
theorem permUnambiguousCertificateComplexity_le_permDecisionTreeComplexity {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permUnambiguousCertificateComplexity f ≤ permDecisionTreeComplexity f := by
  obtain ⟨t, ht, hdepth⟩ := exists_permDecisionTree_optimal f
  have hspec := treeCertCover_spec t
  have hcov : IsPermUnambiguousCertCover f (treeCertCover t) := by
    have heq : t.eval = f := funext ht
    rw [← heq]
    exact hspec.1
  exact Nat.sInf_le ⟨treeCertCover t, hcov, fun p hp ↦ (hspec.2 p hp).trans hdepth⟩

/-! ## Cube embedding and Nisan–Szegedy bounds on `S_n` -/

/-- Product of a family of permutations selected by a Boolean vector `y : Fin m → Bool`. -/
@[expose] def disjointProd {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n))
    (y : Cslib.BitString m) : Equiv.Perm (Fin n) :=
  (List.ofFn fun k : Fin m ↦ if y k then τ k else 1).prod

/-- Embedding of the `m`-dimensional Boolean cube into `S_n` via `π` and `m` pairwise
disjoint permutations `τ`. -/
@[expose] def cubeEmbed {n m : ℕ} (π : Equiv.Perm (Fin n))
    (τ : Fin m → Equiv.Perm (Fin n)) (y : Cslib.BitString m) : Equiv.Perm (Fin n) :=
  π * disjointProd τ y

private theorem list_prod_apply_of_forall_fix {α : Type*}
    (L : List (Equiv.Perm α)) (i : α) (hfix : ∀ σ ∈ L, σ i = i) :
    L.prod i = i := by
  induction L with
  | nil => simp
  | cons σ L ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih (fun τ hτ ↦ hfix τ (List.mem_cons_of_mem σ hτ)),
      hfix σ (List.mem_cons_self ..)]

private theorem list_prod_apply_of_unique_move {n : ℕ}
    (L : List (Equiv.Perm (Fin n))) (σ₀ : Equiv.Perm (Fin n)) (i : Fin n)
    (hmem : ∀ τ ∈ L, τ = σ₀ ∨ (τ i = i ∧ τ (σ₀ i) = σ₀ i))
    (hcount : (L.filter fun τ ↦ decide (τ = σ₀)).length = 1) :
    L.prod i = σ₀ i := by
  induction L with
  | nil => simp at hcount
  | cons τ L ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply]
    by_cases hτ : τ = σ₀
    · subst hτ
      have hcnt0 : (L.filter fun ρ ↦ decide (ρ = τ)).length = 0 := by
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hcount
        omega
      have hfixL : ∀ ρ ∈ L, ρ i = i := by
        intro ρ hρ
        rcases hmem ρ (List.mem_cons_of_mem τ hρ) with rfl | hfix
        · have hmemf : ρ ∈ L.filter fun x ↦ decide (x = ρ) :=
            List.mem_filter.mpr ⟨hρ, by simp⟩
          have hpos : 0 < (L.filter fun x ↦ decide (x = ρ)).length :=
            List.length_pos_of_mem hmemf
          omega
        · exact hfix.1
      rw [list_prod_apply_of_forall_fix L i hfixL]
    · have hcnt1 : (L.filter fun ρ ↦ decide (ρ = σ₀)).length = 1 := by
        simp only [List.filter_cons, decide_eq_false hτ, Bool.false_eq_true, ↓reduceIte] at hcount
        exact hcount
      have hfixτ : τ i = i ∧ τ (σ₀ i) = σ₀ i := by
        rcases hmem τ (List.mem_cons_self ..) with h | h
        · exact absurd h hτ
        · exact h
      rw [ih (fun ρ hρ ↦ hmem ρ (List.mem_cons_of_mem τ hρ)) hcnt1, hfixτ.2]

/-- Action of `disjointProd τ y` on a point outside all supports. -/
theorem disjointProd_apply_of_notMem {n m : ℕ} {τ : Fin m → Equiv.Perm (Fin n)}
    (y : Cslib.BitString m) {i : Fin n} (hi : ∀ k, i ∉ (τ k).support) :
    disjointProd τ y i = i := by
  refine list_prod_apply_of_forall_fix _ i fun σ hσ ↦ ?_
  rw [List.mem_ofFn] at hσ
  obtain ⟨k, rfl⟩ := hσ
  split_ifs
  · exact Equiv.Perm.notMem_support.mp (hi k)
  · rfl

/-- Action of `disjointProd τ y` on a point in the support of `τ k` when the `τ` have
pairwise disjoint supports. -/
theorem disjointProd_apply_of_mem {n m : ℕ} {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    (y : Cslib.BitString m) {k : Fin m} {i : Fin n} (hi : i ∈ (τ k).support) :
    disjointProd τ y i = if y k then τ k i else i := by
  by_cases hyk : y k = true
  · simp only [hyk, ↓reduceIte]
    have hdisj : ∀ l : Fin m, l ≠ k → τ l i = i ∧ τ l (τ k i) = τ k i := by
      intro l hlk
      have hnot1 : i ∉ (τ l).support := Finset.disjoint_left.mp (hτ (Ne.symm hlk)) hi
      have hmem2 : τ k i ∈ (τ k).support := Equiv.Perm.apply_mem_support.mpr hi
      have hnot2 : τ k i ∉ (τ l).support := Finset.disjoint_left.mp (hτ (Ne.symm hlk)) hmem2
      exact ⟨Equiv.Perm.notMem_support.mp hnot1, Equiv.Perm.notMem_support.mp hnot2⟩
    have hne1 : τ k ≠ 1 := by
      intro h1
      rw [h1, Equiv.Perm.support_one] at hi
      exact notMem_empty i hi
    have hcount :
        ((List.ofFn fun l : Fin m ↦ if y l then τ l else 1).filter
          fun σ ↦ decide (σ = τ k)).length = 1 := by
      have hsub : ∀ l : Fin m, decide ((if y l then τ l else 1) = τ k) = (l == k) := by
        intro l
        by_cases hlk : l = k
        · subst hlk; simp [hyk]
        · simp only [beq_eq_false_iff_ne.mpr hlk, decide_eq_false_iff_not]
          split_ifs
          · intro heq
            have hfix : τ l i = i := (hdisj l hlk).1
            rw [heq] at hfix
            exact (Equiv.Perm.mem_support.mp hi) hfix
          · exact hne1.symm
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      have hfilt : (List.finRange m).filter
          ((fun σ ↦ decide (σ = τ k)) ∘ fun l : Fin m ↦ if y l then τ l else 1) =
          (List.finRange m).filter (fun l ↦ l == k) :=
        List.filter_congr fun l _ ↦ hsub l
      rw [hfilt, ← List.count_eq_length_filter]
      exact List.count_finRange k
    refine list_prod_apply_of_unique_move _ (τ k) i (fun σ hσ ↦ ?_) hcount
    rw [List.mem_ofFn] at hσ
    obtain ⟨l, rfl⟩ := hσ
    by_cases hlk : l = k
    · subst hlk; left; simp [hyk]
    · right
      split_ifs
      · exact hdisj l hlk
      · simp
  · have hyf : y k = false := Bool.eq_false_iff.mpr hyk
    simp only [hyf, Bool.false_eq_true, ↓reduceIte]
    refine list_prod_apply_of_forall_fix _ i fun σ hσ ↦ ?_
    rw [List.mem_ofFn] at hσ
    obtain ⟨l, rfl⟩ := hσ
    by_cases hlk : l = k
    · subst hlk; simp [hyf]
    · split_ifs
      · exact Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp (hτ (Ne.symm hlk)) hi)
      · rfl

/-- `disjointProd τ` at the all-`false` vector is `1`. -/
theorem disjointProd_false {n m : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) :
    disjointProd τ (fun _ ↦ false) = 1 := by
  refine Equiv.ext fun i ↦ ?_
  refine list_prod_apply_of_forall_fix _ i fun σ hσ ↦ ?_
  rw [List.mem_ofFn] at hσ
  obtain ⟨k, rfl⟩ := hσ
  simp

/-- `disjointProd τ` at the `k`-th unit vector is `τ k`. -/
theorem disjointProd_single {n m : ℕ} {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support) (k : Fin m) :
    disjointProd τ (Function.update (fun _ ↦ false) k true) = τ k := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hi : ∃ l, i ∈ (τ l).support
  · obtain ⟨l, hl⟩ := hi
    rw [disjointProd_apply_of_mem hτ _ hl]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp only [Function.update_of_ne hlk, Bool.false_eq_true, ↓reduceIte]
      exact (Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp (hτ hlk) hl)).symm
  · push Not at hi
    rw [disjointProd_apply_of_notMem _ hi]
    exact (Equiv.Perm.notMem_support.mp (hi k)).symm

/-- Flipping coordinate `k` in `cubeEmbed π τ y` multiplies on the right by `τ k` when
`τ k` is an involution (e.g., a transposition). -/
theorem cubeEmbed_update_of_involutive {n m : ℕ} (π : Equiv.Perm (Fin n))
    {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    {k : Fin m} (hinv : Function.Involutive (τ k)) (y : Cslib.BitString m) :
    cubeEmbed π τ (Function.update y k (!y k)) = cubeEmbed π τ y * τ k := by
  refine Equiv.ext fun i ↦ ?_
  simp only [cubeEmbed, Equiv.Perm.mul_apply]
  congr 1
  by_cases hi : ∃ l, i ∈ (τ l).support
  · obtain ⟨l, hl⟩ := hi
    by_cases hlk : l = k
    · subst hlk
      have hmem : τ l i ∈ (τ l).support := Equiv.Perm.apply_mem_support.mpr hl
      rw [disjointProd_apply_of_mem hτ _ hl, disjointProd_apply_of_mem hτ _ hmem]
      cases hy : y l <;> simp [hinv i]
    · have hnotk : i ∉ (τ k).support := Finset.disjoint_left.mp (hτ hlk) hl
      rw [Equiv.Perm.notMem_support.mp hnotk]
      rw [disjointProd_apply_of_mem hτ _ hl, disjointProd_apply_of_mem hτ _ hl,
        Function.update_of_ne hlk]
  · push Not at hi
    rw [Equiv.Perm.notMem_support.mp (hi k)]
    rw [disjointProd_apply_of_notMem _ hi, disjointProd_apply_of_notMem _ hi]

/-- Each permutation matrix entry composed with `cubeEmbed π τ` has Boolean degree at most `1`. -/
theorem permMatrix_cubeEmbed_mem_lowDegree {R : Type*} [CommRing R] {n m : ℕ}
    (π : Equiv.Perm (Fin n)) {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    (p : Fin n × Fin n) :
    (fun y : Cslib.BitString m ↦ permMatrix R (cubeEmbed π τ y) p) ∈
      Cslib.BitString.lowDegree R (Fin m) 1 := by
  by_cases hi : ∃ k, p.1 ∈ (τ k).support
  · obtain ⟨k, hk⟩ := hi
    let c₀ : R := if π p.1 = p.2 then 1 else 0
    let c₁ : R := if π (τ k p.1) = p.2 then 1 else 0
    have heq : (fun y : Cslib.BitString m ↦ permMatrix R (cubeEmbed π τ y) p) =
        (fun _ ↦ c₀) + (c₁ - c₀) •
          (fun y : Cslib.BitString m ↦ Cslib.BitString.bitVal R (y k)) := by
      funext y
      simp only [permMatrix, cubeEmbed, Equiv.Perm.mul_apply, disjointProd_apply_of_mem hτ y hk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases hy : y k
      · simp [c₀]
      · simp [c₀, c₁]
    rw [heq]
    exact Submodule.add_mem _ (Cslib.BitString.const_mem_lowDegree 1 c₀)
      (Submodule.smul_mem _ (c₁ - c₀) (Cslib.BitString.bitVal_mem_lowDegree (R := R) k))
  · push Not at hi
    have heq : (fun y : Cslib.BitString m ↦ permMatrix R (cubeEmbed π τ y) p) =
        fun _ ↦ permMatrix R π p := by
      funext y
      simp [permMatrix, cubeEmbed, Equiv.Perm.mul_apply, disjointProd_apply_of_notMem y hi]
    rw [heq]
    exact Cslib.BitString.const_mem_lowDegree 1 _

/-- Restricting a degree-`≤ d` function on `S_n` along `cubeEmbed π τ` yields a Boolean
function of degree at most `d` on `{0, 1}^m`. -/
theorem comp_cubeEmbed_mem_lowDegree {R : Type*} [CommRing R] {n m d : ℕ}
    (π : Equiv.Perm (Fin n)) {τ : Fin m → Equiv.Perm (Fin n)}
    (hτ : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support)
    {g : Equiv.Perm (Fin n) → R} (hg : g ∈ permLowDegree R n d) :
    (fun y : Cslib.BitString m ↦ g (cubeEmbed π τ y)) ∈
      Cslib.BitString.lowDegree R (Fin m) d := by
  induction hg using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨S, hS, rfl⟩ := hh
    have hprod : (fun y : Cslib.BitString m ↦ permMonomial R S (cubeEmbed π τ y)) =
        ∏ p ∈ S, (fun y ↦ permMatrix R (cubeEmbed π τ y) p) := by
      funext y
      simp only [Finset.prod_apply, permMonomial, permMatrix]
      rw [Finset.prod_boole]
      convert rfl
    rw [hprod]
    exact Cslib.BitString.lowDegree_mono (by simpa using hS)
      (Cslib.BitString.prod_mem_lowDegree S fun p _ ↦
        permMatrix_cubeEmbed_mem_lowDegree π hτ p)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih => exact Submodule.smul_mem _ c ih

/-- **Nisan–Szegedy on `S_n`**: if `p ∈ permLowDegree ℝ n D` approximates `f` within `ε`,
then `(1 - 2ε) bs(f) ≤ 2 D²`. -/
theorem one_sub_two_mul_mul_permBlockSensitivity_le_of_mem {n D : ℕ}
    {f : Equiv.Perm (Fin n) → Bool} {p : Equiv.Perm (Fin n) → ℝ}
    (hp : p ∈ permLowDegree ℝ n D) {ε : ℝ}
    (hpf : ∀ π, |p π - Cslib.BitString.bitVal ℝ (f π)| ≤ ε) :
    (1 - 2 * ε) * (permBlockSensitivity f : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
  classical
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (permBlockSensitivityAt f)
  have hne : (permSensitiveBlockFamilies f π).Nonempty :=
    ⟨∅, by simp [permSensitiveBlockFamilies]⟩
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [permBlockSensitivity, hπ, permBlockSensitivityAt, hFcard]
  simp only [permSensitiveBlockFamilies, mem_filter, mem_univ, true_and] at hF
  set m := F.card
  let B : Fin m → Finset (Fin n) := fun k ↦ (F.equivFin.symm k).1
  have hBF (k : Fin m) : B k ∈ F := (F.equivFin.symm k).2
  have hBinj : Function.Injective B := fun k l h ↦ F.equivFin.symm.injective (Subtype.ext h)
  have hBdisj : Pairwise fun k l ↦ Disjoint (B k) (B l) := fun k l hkl ↦
    hF.2 (hBF k) (hBF l) (hBinj.ne hkl)
  have hwit (k : Fin m) : ∃ τ : Equiv.Perm (Fin n), τ.support ⊆ B k ∧ f (π * τ) ≠ f π := by
    obtain ⟨σ, hσ, hne⟩ := hF.1 (B k) (hBF k)
    refine ⟨π⁻¹ * σ, ?_, by simpa using hne⟩
    intro i hi
    by_contra hnot
    have hfix : (π⁻¹ * σ) i = i := by simp [Equiv.Perm.mul_apply, hσ i hnot]
    exact (Equiv.Perm.mem_support.mp hi) hfix
  choose τ hτsupp hτflip using hwit
  have hτdisj : Pairwise fun k l ↦ Disjoint (τ k).support (τ l).support := fun k l hkl ↦
    (hBdisj hkl).mono (hτsupp k) (hτsupp l)
  let g : Cslib.BooleanFunction m := fun y ↦ f (cubeEmbed π τ y)
  let q : Cslib.BitString m → ℝ := fun y ↦ p (cubeEmbed π τ y)
  have hq : q ∈ Cslib.BitString.lowDegree ℝ (Fin m) D :=
    comp_cubeEmbed_mem_lowDegree π hτdisj hp
  have hqg : ∀ y, |q y - Cslib.BitString.bitVal ℝ (g y)| ≤ ε := fun y ↦ hpf (cubeEmbed π τ y)
  have hns := Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree
    (f := g) hq hqg
  have hsens : m ≤ Cslib.QueryComplexity.blockSensitivity g := by
    have hle1 : Cslib.BitString.sensitivityAt g (fun _ ↦ false) ≤
        Cslib.QueryComplexity.blockSensitivity g :=
      (Cslib.BitString.sensitivityAt_le_sensitivity g _).trans
        (Cslib.QueryComplexity.sensitivity_le_blockSensitivity g)
    refine le_trans ?_ hle1
    have hcard : (Finset.univ : Finset (Fin m)).card ≤
        Cslib.BitString.sensitivityAt g (fun _ ↦ false) := by
      refine Cslib.BitString.card_le_sensitivityAt fun k _ ↦ ?_
      change f (cubeEmbed π τ (Function.update (fun _ ↦ false) k true)) ≠
        f (cubeEmbed π τ (fun _ ↦ false))
      simp only [cubeEmbed, disjointProd_single hτdisj k, disjointProd_false, mul_one]
      exact hτflip k
    simpa using hcard
  rcases le_or_gt (1 - 2 * ε) 0 with hε | hε
  · exact (mul_nonpos_of_nonpos_of_nonneg hε (Nat.cast_nonneg _)).trans (by positivity)
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hsens) hε.le).trans hns

/-- **Nisan–Szegedy for exact degree on `S_n`**: `bs(f) ≤ 2 deg(f)²`. -/
theorem permBlockSensitivity_le_two_mul_permDegree_sq {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permBlockSensitivity f ≤ 2 * permDegree f ^ 2 := by
  have h := one_sub_two_mul_mul_permBlockSensitivity_le_of_mem (f := f)
    (bitVal_mem_permLowDegree_permDegree f) (ε := 0) (fun π ↦ by simp)
  rw [mul_zero, sub_zero, one_mul] at h
  exact_mod_cast h

/-- **Nisan–Szegedy for approximate degree on `S_n`**: `bs(f) ≤ 6 adeg_{1/3}(f)²`. -/
theorem permBlockSensitivity_le_six_mul_permApproxDegree_sq {n : ℕ}
    (f : Equiv.Perm (Fin n) → Bool) :
    permBlockSensitivity f ≤ 6 * permApproxDegree (1 / 3) f ^ 2 := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_permLowDegree_permApproxDegree (ε := 1 / 3) (by norm_num) f
  have h := one_sub_two_mul_mul_permBlockSensitivity_le_of_mem (f := f) hp hpf
  have h' : (permBlockSensitivity f : ℝ) ≤ 6 * (permApproxDegree (1 / 3) f : ℝ) ^ 2 := by
    linarith
  exact_mod_cast h'


end CslibFrontier.Computability.QueryComplexity.SymmetricGroup

end
