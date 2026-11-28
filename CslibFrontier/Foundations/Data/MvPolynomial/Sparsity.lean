module

public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Sparsity, Monomial Support, Degree Separation, and Substitution Bounds

This module develops foundational algebraic tools for sparsity and monomial-support analysis of
multivariate polynomials under linear, affine, and shift transformations over commutative semirings
and integral domains of arbitrary characteristic.

## Main definitions

* `CslibFrontier.MvPolynomial.polySparsity`: number of monomials with nonzero coefficient.
* `CslibFrontier.MvPolynomial.monomialSupport`: number of variables occurring in a monomial.
* `CslibFrontier.MvPolynomial.polySupport`: maximum monomial support size of a polynomial.
* `CslibFrontier.MvPolynomial.degreeSet`, `CslibFrontier.MvPolynomial.DegreeSeparated`:
  set of total degrees occurring in a polynomial and total-degree disjointness.
* `CslibFrontier.MvPolynomial.varDegreeSet`, `CslibFrontier.MvPolynomial.VarDegreeSeparated`:
  set of individual variable degrees occurring in a polynomial and variable-degree disjointness.
* `CslibFrontier.MvPolynomial.IsLinearForm`: homogeneous polynomials of total degree `1`.
* `CslibFrontier.MvPolynomial.affineSubst`: affine variable substitution `f ↦ f (A x + b)`.
* `CslibFrontier.MvPolynomial.GoodBinomDeg`: exponents whose binomial coefficients are all nonzero
  in characteristic `0` or prime characteristic `p` (`d < p` or `d = p ^ k - 1`).

## Main results

* `CslibFrontier.MvPolynomial.degreeSet_linearSubst`: invertible linear substitutions preserve
  the set of total degrees.
* `CslibFrontier.MvPolynomial.polySparsity_add_of_degreeSeparated`,
  `CslibFrontier.MvPolynomial.polySparsity_add_of_varDegreeSeparated`: additivity of sparsity for
  degree-separated sums.
* `CslibFrontier.MvPolynomial.polySparsity_mul_of_disjoint_vars`,
  `CslibFrontier.MvPolynomial.polySupport_mul_of_disjoint_vars`: multiplicativity of sparsity and
  additivity of support for variable-disjoint products over integral domains.
* `CslibFrontier.MvPolynomial.polySparsity_linearSubst_le_affineSubst_of_isHomogeneous`:
  translations cannot reduce the sparsity of a homogeneous polynomial.
* `CslibFrontier.MvPolynomial.polySupport_shift_eq`: variable shifts preserve polynomial support.
* `CslibFrontier.MvPolynomial.polySparsity_pow_prime_pow_mul_of_totalDegree_lt`: Frobenius
  sparsity multiplicativity in prime characteristic.
* `CslibFrontier.MvPolynomial.polySparsity_linearForm_pow_charZero`,
  `CslibFrontier.MvPolynomial.polySparsity_linearForm_pow_charP`,
  `CslibFrontier.MvPolynomial.polySparsity_linearForm_ge_two_pow`,
  `CslibFrontier.MvPolynomial.polySparsity_affineForm_pow_ge`: exact formulas and lower bounds for
  powers of linear and affine forms over integral domains in arbitrary characteristic.
-/

public section

namespace CslibFrontier.MvPolynomial

open _root_.MvPolynomial Finset
open scoped Nat

/-! ### Core metrics, degree separation, and affine substitutions -/

section CoreDefs

variable {σ τ R : Type*} [CommSemiring R]

/-- The **sparsity** of a multivariate polynomial `f`: the number of monomials with nonzero
coefficient. -/
@[expose] noncomputable def polySparsity (f : MvPolynomial σ R) : ℕ :=
  f.support.card

/-- The **support size** of a monomial exponent vector `m`: the number of variables with nonzero
exponent. -/
@[expose] noncomputable def monomialSupport (m : σ →₀ ℕ) : ℕ :=
  m.support.card

/-- The **support** of a polynomial `f`: the maximum monomial support size over all nonzero
monomials of `f`, and `0` for the zero polynomial. -/
@[expose] noncomputable def polySupport (f : MvPolynomial σ R) : ℕ :=
  f.support.sup monomialSupport

/-- The set of total degrees of all monomials appearing with nonzero coefficient in `f`. -/
@[expose] noncomputable def degreeSet (f : MvPolynomial σ R) : Finset ℕ :=
  f.support.image fun m => m.sum fun _ e => e

/-- Two polynomials are **degree separated** if their sets of total degrees are disjoint. -/
@[expose] def DegreeSeparated (f g : MvPolynomial σ R) : Prop :=
  Disjoint (degreeSet f) (degreeSet g)

/-- The set of `x`-degrees of all monomials appearing with nonzero coefficient in `f`. -/
@[expose] noncomputable def varDegreeSet (x : σ) (f : MvPolynomial σ R) : Finset ℕ :=
  f.support.image fun m => m x

/-- Two polynomials are **degree separated in `x`** if their sets of `x`-degrees are disjoint. -/
@[expose] def VarDegreeSeparated (x : σ) (f g : MvPolynomial σ R) : Prop :=
  Disjoint (varDegreeSet x f) (varDegreeSet x g)

/-- A **linear form** is a homogeneous multivariate polynomial of total degree `1`. -/
@[expose] def IsLinearForm (ℓ : MvPolynomial σ R) : Prop :=
  ℓ.IsHomogeneous 1

/-- The affine substitution `f ↦ f (A x + b)`, sending `X i` to `∑ j, C (A i j) * X j + C (b i)`. -/
@[expose] noncomputable def affineSubst [Fintype τ] (A : Matrix σ τ R) (b : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => (∑ j, C (A i j) * X j) + C (b i)

theorem affineSubst_eq_linearSubst_shift [Fintype τ] (A : Matrix σ τ R) (b : σ → R)
    (f : MvPolynomial σ R) :
    affineSubst A b f = linearSubst A (shift b f) := by
  rw [affineSubst, shift, comp_aeval_apply]
  refine congrArg (fun L => aeval L f) (funext fun i => ?_)
  simp [linearSubst]

@[simp]
theorem polySparsity_zero : polySparsity (0 : MvPolynomial σ R) = 0 := by
  simp [polySparsity]

@[simp]
theorem polySparsity_C_of_ne_zero {a : R} (ha : a ≠ 0) :
    polySparsity (C a : MvPolynomial σ R) = 1 := by
  classical
  simp [polySparsity, MvPolynomial.support_C, ha]

@[simp]
theorem polySparsity_one [Nontrivial R] : polySparsity (1 : MvPolynomial σ R) = 1 := by
  classical
  simpa using polySparsity_C_of_ne_zero (σ := σ) (one_ne_zero (α := R))

@[simp]
theorem polySparsity_monomial_of_ne_zero (m : σ →₀ ℕ) {a : R} (ha : a ≠ 0) :
    polySparsity (monomial m a : MvPolynomial σ R) = 1 := by
  classical
  simp [polySparsity, MvPolynomial.support_monomial, ha]

theorem polySparsity_pos_iff {f : MvPolynomial σ R} :
    0 < polySparsity f ↔ f ≠ 0 := by
  simp [polySparsity, Finset.card_pos]

@[simp]
theorem polySupport_zero : polySupport (0 : MvPolynomial σ R) = 0 := by
  simp [polySupport]

theorem monomialSupport_le_polySupport {f : MvPolynomial σ R} {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    monomialSupport m ≤ polySupport f :=
  Finset.le_sup (f := monomialSupport) hm

theorem polySupport_le_iff {f : MvPolynomial σ R} {k : ℕ} :
    polySupport f ≤ k ↔ ∀ m ∈ f.support, monomialSupport m ≤ k :=
  Finset.sup_le_iff

theorem polySparsity_add_of_disjoint_support {f g : MvPolynomial σ R}
    (hfg : Disjoint f.support g.support) :
    polySparsity (f + g) = polySparsity f + polySparsity g := by
  classical
  have hsupp : (f + g).support = f.support ∪ g.support := Finsupp.support_add_eq hfg
  rw [polySparsity, hsupp, Finset.card_union_of_disjoint hfg]
  rfl

theorem polySupport_add_eq_max_of_disjoint {f g : MvPolynomial σ R}
    (hfg : Disjoint f.support g.support) :
    polySupport (f + g) = max (polySupport f) (polySupport g) := by
  classical
  have hsupp : (f + g).support = f.support ∪ g.support := Finsupp.support_add_eq hfg
  simp only [polySupport, hsupp, Finset.sup_union]

theorem DegreeSeparated.disjoint_support {f g : MvPolynomial σ R} (h : DegreeSeparated f g) :
    Disjoint f.support g.support := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  exact Finset.disjoint_left.1 h (Finset.mem_image.2 ⟨m, hm₁, rfl⟩)
    (Finset.mem_image.2 ⟨m, hm₂, rfl⟩)

theorem VarDegreeSeparated.disjoint_support {x : σ} {f g : MvPolynomial σ R}
    (h : VarDegreeSeparated x f g) : Disjoint f.support g.support := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  exact Finset.disjoint_left.1 h (Finset.mem_image.2 ⟨m, hm₁, rfl⟩)
    (Finset.mem_image.2 ⟨m, hm₂, rfl⟩)

/-- Sparsity adds for total-degree-separated polynomials. -/
theorem polySparsity_add_of_degreeSeparated {f g : MvPolynomial σ R}
    (h : DegreeSeparated f g) :
    polySparsity (f + g) = polySparsity f + polySparsity g :=
  polySparsity_add_of_disjoint_support h.disjoint_support

/-- Sparsity adds for polynomials separated in the degree of a single variable. -/
theorem polySparsity_add_of_varDegreeSeparated {x : σ} {f g : MvPolynomial σ R}
    (h : VarDegreeSeparated x f g) :
    polySparsity (f + g) = polySparsity f + polySparsity g :=
  polySparsity_add_of_disjoint_support h.disjoint_support

/-- Sparsity adds over any finite sum of polynomials with pairwise disjoint supports. -/
theorem polySparsity_sum_of_pairwise_disjoint {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).Pairwise fun i j => Disjoint (f i).support (f j).support) :
    polySparsity (∑ i ∈ s, f i) = ∑ i ∈ s, polySparsity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      rw [Finset.disjoint_left]
      intro m hma hms
      obtain ⟨b, hbs, hmb⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hms)
      exact Finset.disjoint_left.1
        (h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs) fun heq => ha (heq ▸ hbs))
        hma hmb
    rw [polySparsity_add_of_disjoint_support hdisj]
    exact congrArg (polySparsity (f a) + ·)
      (ih (h.mono (Finset.coe_subset.2 (Finset.subset_insert a s))))

/-- Support of a finite sum of polynomials with pairwise disjoint supports is the supremum of their
supports. -/
theorem polySupport_sum_of_pairwise_disjoint {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).Pairwise fun i j => Disjoint (f i).support (f j).support) :
    polySupport (∑ i ∈ s, f i) = s.sup fun i => polySupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      rw [Finset.disjoint_left]
      intro m hma hms
      obtain ⟨b, hbs, hmb⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hms)
      exact Finset.disjoint_left.1
        (h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs) fun heq => ha (heq ▸ hbs))
        hma hmb
    rw [polySupport_add_eq_max_of_disjoint hdisj,
      ih (h.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))]

end CoreDefs

/-! ### Linear forms, homogeneity, and degree-set invariance -/

section LinearAndHomogeneous

variable {σ τ R : Type*}

private theorem exists_single_one_of_weight_eq_one {m : σ →₀ ℕ} (hm : Finsupp.weight 1 m = 1) :
    ∃ i, m = Finsupp.single i 1 := by
  classical
  have hsum_eq : (m.sum fun _ e => e) = 1 := by
    have hd : Finsupp.degree m = 1 := by rwa [Finsupp.degree_eq_weight_one]
    rwa [Finsupp.degree_apply] at hd
  have hne : m.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [Finsupp.sum, h] at hsum_eq
  obtain ⟨i, hi⟩ := hne
  have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
  have hsum : m i + ∑ j ∈ m.support.erase i, m j = 1 := by
    rw [Finset.add_sum_erase _ _ hi]; exact hsum_eq
  have hmi_eq : m i = 1 := by omega
  have hrest : ∑ j ∈ m.support.erase i, m j = 0 := by omega
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with hj
  · subst hj; exact hmi_eq
  · by_contra hmj
    have hj_mem : j ∈ m.support.erase i :=
      Finset.mem_erase.2 ⟨Ne.symm hj, Finsupp.mem_support_iff.2 hmj⟩
    have hle : m j ≤ ∑ k ∈ m.support.erase i, m k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_mem
    have : 1 ≤ m j := Nat.pos_of_ne_zero hmj
    omega

/-- Every variable occurring in a linear form has a nonzero degree-1 coefficient. -/
theorem IsLinearForm.coeff_single_ne_zero [CommSemiring R] {ℓ : MvPolynomial σ R}
    (hℓ : IsLinearForm ℓ) {i : σ} (hi : i ∈ ℓ.vars) :
    ℓ.coeff (Finsupp.single i 1) ≠ 0 := by
  classical
  obtain ⟨m, hm, him⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
  obtain ⟨j, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm))
  have hij : i = j := by simpa [Finsupp.support_single] using him
  rw [hij]
  exact mem_support_iff.1 hm

/-- Every linear form expands as the sum over its variables of its degree-1 terms. -/
theorem IsLinearForm.eq_sum_vars [CommSemiring R] {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) :
    ℓ = ∑ i ∈ ℓ.vars, C (ℓ.coeff (Finsupp.single i 1)) * X i := by
  classical
  conv_lhs => rw [ℓ.as_sum]
  have hsupp : ℓ.support = ℓ.vars.image (fun i => Finsupp.single i 1) := by
    ext m
    simp only [Finset.mem_image, MvPolynomial.mem_vars_iff_mem_support]
    constructor
    · intro hm
      obtain ⟨i, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm))
      exact ⟨i, ⟨Finsupp.single i 1, hm, by simp⟩, rfl⟩
    · rintro ⟨i, ⟨m', hm', him'⟩, rfl⟩
      obtain ⟨j, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm'))
      have hij : i = j := by simpa [Finsupp.support_single] using him'
      rwa [hij]
  rw [hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul_X_eq_monomial]
  · intro i _ j _ hij
    have h1 := congrArg (fun f : σ →₀ ℕ => f i) hij
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    split_ifs at h1 with hji
    exact hji.symm

/-- Linear substitutions preserve homogeneity of every degree `d`. -/
theorem linearSubst_isHomogeneous [CommSemiring R] [Fintype τ] (A : Matrix σ τ R)
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) :
    (linearSubst A f).IsHomogeneous d := by
  classical
  have hsum1 : ∀ i : σ, (∑ j : τ, C (A i j) * X j : MvPolynomial τ R).IsHomogeneous 1 := fun i =>
    MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ => by
      simpa [zero_add] using (isHomogeneous_C τ (A i j)).mul (isHomogeneous_X R j)
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [linearSubst, aeval_monomial, algebraMap_eq]
  have hdeg : (m.sum fun _ e => e) = d := by
    have hd : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.1 hm)
    rwa [Finsupp.degree_apply] at hd
  have hprod : (m.prod fun i e => (∑ j, C (A i j) * X j) ^ e).IsHomogeneous d := by
    rw [Finsupp.prod, ← hdeg, Finsupp.sum]
    refine MvPolynomial.IsHomogeneous.prod m.support _ _ fun i _ => ?_
    simpa [mul_one] using (hsum1 i).pow (m i)
  simpa [zero_add] using (isHomogeneous_C _ (f.coeff m)).mul hprod

/-- Linear substitutions commute with `homogeneousComponent`. -/
theorem homogeneousComponent_linearSubst [CommSemiring R] [Fintype τ] (A : Matrix σ τ R) (d : ℕ)
    (f : MvPolynomial σ R) :
    homogeneousComponent d (linearSubst A f) = linearSubst A (homogeneousComponent d f) := by
  classical
  have hdecomp : linearSubst A f =
      ∑ k ∈ Finset.range (f.totalDegree + 1), linearSubst A (homogeneousComponent k f) := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    rw [map_sum]
  rw [hdecomp, map_sum]
  have hterm : ∀ k ∈ Finset.range (f.totalDegree + 1),
      homogeneousComponent d (linearSubst A (homogeneousComponent k f)) =
        if k = d then linearSubst A (homogeneousComponent k f) else 0 := by
    intro k _
    have hk : (linearSubst A (homogeneousComponent k f)).IsHomogeneous k :=
      linearSubst_isHomogeneous A (homogeneousComponent_isHomogeneous k f)
    split_ifs with hkd
    · subst hkd; simpa using homogeneousComponent_of_mem (m := k) hk
    · exact homogeneousComponent_eq_zero' d _ fun m hm => by
        rw [Finsupp.degree_eq_weight_one]
        change Finsupp.weight 1 m ≠ d
        rw [hk (mem_support_iff.1 hm)]
        exact hkd
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d < f.totalDegree + 1
  · simp [Finset.mem_range.2 hd]
  · have hzero : homogeneousComponent d f = 0 := homogeneousComponent_eq_zero d f (by omega)
    rw [hzero, map_zero, Finset.sum_eq_zero]
    intro k hk
    have hne : k ≠ d := by have := Finset.mem_range.1 hk; omega
    simp [hne]

/-- Invertible linear substitutions preserve the set of total degrees of any polynomial. -/
theorem degreeSet_linearSubst [CommRing R] [Fintype τ] [DecidableEq τ]
    {A : Matrix τ τ R} (hA : IsUnit A.det) (g : MvPolynomial τ R) :
    degreeSet (linearSubst A g) = degreeSet g := by
  classical
  have hmem : ∀ (f : MvPolynomial τ R) (d : ℕ), d ∈ degreeSet f ↔ homogeneousComponent d f ≠ 0 := by
    intro f d
    simp only [degreeSet, Finset.mem_image, ne_eq, MvPolynomial.ext_iff,
      AddMonoidAlgebra.coeff_zero, coeff_homogeneousComponent]
    constructor
    · rintro ⟨m, hm, rfl⟩ hall
      have := hall m
      have hdeg : Finsupp.degree m = m.sum fun _ e => e := Finsupp.degree_apply m
      simp [hdeg, mem_support_iff.1 hm] at this
    · intro hne
      push Not at hne
      obtain ⟨m, hm⟩ := hne
      split_ifs at hm with hd
      · exact ⟨m, mem_support_iff.2 hm, (Finsupp.degree_apply m).symm.trans hd⟩
      · exact absurd rfl hm
  ext d
  rw [hmem, hmem, homogeneousComponent_linearSubst]
  have hinj := linearSubst_injective hA
  exact ⟨fun h h0 => h (by rw [h0, map_zero]),
    fun h h0 => h (hinj (h0.trans (map_zero _).symm))⟩

end LinearAndHomogeneous

/-! ### Disjoint-variable products, homogeneous translation elimination, and shift support -/

section ProductsAndShifts

variable {σ τ R : Type*}

/-- Over an integral domain, if exponent addition is injective on `f.support × g.support`, then
`(f * g).support` is the image of addition. -/
theorem support_mul_of_injOn_add [CommRing R] [IsDomain R] [DecidableEq σ]
    {f g : MvPolynomial σ R}
    (hinj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      ((f.support ×ˢ g.support : Finset _) : Set _)) :
    (f * g).support = (f.support ×ˢ g.support).image (fun p => p.1 + p.2) := by
  classical
  ext m
  simp only [mem_support_iff, Finset.mem_image, Finset.mem_product]
  constructor
  · intro hm
    rw [MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    exact ⟨(a, b), ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩,
      Finset.mem_antidiagonal.1 hab⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (a, b)]
    · exact mul_ne_zero ha hb
    · intro p hp hne
      by_contra h0
      exact hne (hinj (by simp [mem_support_iff.2 (left_ne_zero_of_mul h0),
          mem_support_iff.2 (right_ne_zero_of_mul h0)])
        (by simp [mem_support_iff.2 ha, mem_support_iff.2 hb]) (Finset.mem_antidiagonal.1 hp))
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.2 rfl) hnot

/-- Over an integral domain, if exponent addition is injective on `f.support × g.support`, then
sparsity is multiplicative: `polySparsity (f * g) = polySparsity f * polySparsity g`. -/
theorem polySparsity_mul_of_injOn_add [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R}
    (hinj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      ((f.support ×ˢ g.support : Finset _) : Set _)) :
    polySparsity (f * g) = polySparsity f * polySparsity g := by
  classical
  rw [polySparsity, support_mul_of_injOn_add hinj, Finset.card_image_of_injOn hinj,
    Finset.card_product]
  rfl

/-- Over an integral domain, multiplying by a nonzero monomial preserves sparsity. -/
theorem polySparsity_monomial_mul [CommRing R] [IsDomain R] (m : σ →₀ ℕ) {c : R} (hc : c ≠ 0)
    (f : MvPolynomial σ R) :
    polySparsity (monomial m c * f) = polySparsity f := by
  classical
  refine (polySparsity_mul_of_injOn_add ?_).trans (by rw [polySparsity_monomial_of_ne_zero m hc,
    one_mul])
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, MvPolynomial.support_monomial, hc,
    ↓reduceIte, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with ⟨rfl, _⟩; rcases h₂ with ⟨rfl, _⟩
  exact Prod.ext rfl (add_left_cancel heq)

private theorem injOn_add_of_disjoint_vars [CommSemiring R] {f g : MvPolynomial σ R}
    (hdisj : Disjoint f.vars g.vars) :
    Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      ((f.support ×ˢ g.support : Finset _) : Set _) := by
  classical
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  have ha : a₁ = a₂ := Finsupp.ext fun v => by
    by_cases hv : v ∈ f.vars
    · have hb1 : b₁ v = 0 := by
        by_contra h0
        exact Finset.disjoint_left.1 hdisj hv
          ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b₁, h₁.2, Finsupp.mem_support_iff.2 h0⟩)
      have hb2 : b₂ v = 0 := by
        by_contra h0
        exact Finset.disjoint_left.1 hdisj hv
          ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b₂, h₂.2, Finsupp.mem_support_iff.2 h0⟩)
      have hv_eq := congrArg (fun m : σ →₀ ℕ => m v) heq
      simp only [Finsupp.add_apply, hb1, hb2, add_zero] at hv_eq
      exact hv_eq
    · have ha1 : a₁ v = 0 := by
        by_contra h0
        exact hv ((MvPolynomial.mem_vars_iff_mem_support v).2
          ⟨a₁, h₁.1, Finsupp.mem_support_iff.2 h0⟩)
      have ha2 : a₂ v = 0 := by
        by_contra h0
        exact hv ((MvPolynomial.mem_vars_iff_mem_support v).2
          ⟨a₂, h₂.1, Finsupp.mem_support_iff.2 h0⟩)
      rw [ha1, ha2]
  exact Prod.ext ha (add_left_cancel (ha ▸ heq))

/-- Over an integral domain, sparsity is multiplicative on products of polynomials in disjoint sets
of variables. -/
theorem polySparsity_mul_of_disjoint_vars [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} (hdisj : Disjoint f.vars g.vars) :
    polySparsity (f * g) = polySparsity f * polySparsity g :=
  polySparsity_mul_of_injOn_add (injOn_add_of_disjoint_vars hdisj)

/-- Over an integral domain, support is additive on products of nonzero polynomials in disjoint sets
of variables. -/
theorem polySupport_mul_of_disjoint_vars [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) (hdisj : Disjoint f.vars g.vars) :
    polySupport (f * g) = polySupport f + polySupport g := by
  classical
  have hinj := injOn_add_of_disjoint_vars hdisj
  have hcard_add : ∀ a ∈ f.support, ∀ b ∈ g.support,
      monomialSupport (a + b) = monomialSupport a + monomialSupport b := by
    intro a ha b hb
    have hdab : Disjoint a.support b.support := by
      rw [Finset.disjoint_left]
      intro v hva hvb
      exact Finset.disjoint_left.1 hdisj
        ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨a, ha, hva⟩)
        ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b, hb, hvb⟩)
    rw [monomialSupport, Finsupp.support_add_eq hdab, Finset.card_union_of_disjoint hdab]
    rfl
  apply le_antisymm
  · rw [polySupport_le_iff, support_mul_of_injOn_add hinj]
    intro m hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    rw [hcard_add a ha b hb]
    exact Nat.add_le_add (monomialSupport_le_polySupport ha) (monomialSupport_le_polySupport hb)
  · obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.2 hf) monomialSupport
    obtain ⟨b, hb, hgb⟩ := Finset.exists_mem_eq_sup g.support
      (MvPolynomial.support_nonempty.2 hg) monomialSupport
    rw [polySupport, polySupport, hfa, hgb, ← hcard_add a ha b hb]
    refine monomialSupport_le_polySupport ?_
    rw [support_mul_of_injOn_add hinj]
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩

private theorem homogeneousComponent_add_mul_of_totalDegree_le [CommSemiring R]
    {p q : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    homogeneousComponent (d₁ + d₂) (p * q) =
      homogeneousComponent d₁ p * homogeneousComponent d₂ q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hdeg : Finsupp.degree u + Finsupp.degree v = d₁ + d₂ := by
      rw [← map_add, Finset.mem_antidiagonal.1 huv, hm]
    by_cases hu : p.coeff u = 0
    · simp [hu]
    · by_cases hv : q.coeff v = 0
      · simp [hv]
      · have hu_le : Finsupp.degree u ≤ d₁ := by
          rw [Finsupp.degree_apply]; exact (le_totalDegree (mem_support_iff.2 hu)).trans hp
        have hv_le : Finsupp.degree v ≤ d₂ := by
          rw [Finsupp.degree_apply]; exact (le_totalDegree (mem_support_iff.2 hv)).trans hq
        have hu_eq : Finsupp.degree u = d₁ := by omega
        have hv_eq : Finsupp.degree v = d₂ := by omega
        simp [hu_eq, hv_eq]
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with hu hv
    · exfalso; apply hm; rw [← Finset.mem_antidiagonal.1 huv, map_add, hu, hv]
    · simp
    · simp
    · simp

private theorem homogeneousComponent_shift_X_pow [CommSemiring R] (b : σ → R) (i : σ) (e : ℕ) :
    homogeneousComponent e ((X i + C (b i) : MvPolynomial σ R) ^ e) = X i ^ e := by
  classical
  rw [add_pow, map_sum, Finset.sum_eq_single e]
  · simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    have hX : ((X i : MvPolynomial σ R) ^ e).IsHomogeneous e := by
      simpa [mul_one] using (isHomogeneous_X R i).pow e
    simpa using homogeneousComponent_of_mem (m := e) hX
  · intro k hk hne
    have hlt : k < e := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.1 hk) hne
    have hhom : ((X i : MvPolynomial σ R) ^ k * C (b i) ^ (e - k) *
        (e.choose k : MvPolynomial σ R)).IsHomogeneous k := by
      have h1 : ((X i : MvPolynomial σ R) ^ k).IsHomogeneous k := by
        simpa [mul_one] using (isHomogeneous_X R i).pow k
      have h2 : (C (b i) ^ (e - k) * (e.choose k : MvPolynomial σ R)).IsHomogeneous 0 := by
        rw [← map_pow, ← map_natCast C, ← map_mul]; exact isHomogeneous_C _ _
      simpa [mul_assoc, add_zero] using h1.mul h2
    exact homogeneousComponent_eq_zero' e _ fun m hm => by
      rw [Finsupp.degree_eq_weight_one]
      change Finsupp.weight 1 m ≠ e
      rw [hhom (mem_support_iff.1 hm)]
      exact hlt.ne
  · intro hnot; exact absurd (Finset.self_mem_range_succ e) hnot

private theorem totalDegree_shift_X_pow_le [CommSemiring R] (b : σ → R) (i : σ) (e : ℕ) :
    ((X i + C (b i) : MvPolynomial σ R) ^ e).totalDegree ≤ e := by
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (X i + C (b i) : MvPolynomial σ R).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
  exact (Nat.mul_le_mul_left e h1).trans_eq (mul_one e)

/-- For a homogeneous polynomial `f` of degree `D`, the degree-`D` homogeneous component of
`affineSubst A b f` equals `linearSubst A f`. -/
theorem homogeneousComponent_affineSubst_of_isHomogeneous [CommSemiring R] [Fintype τ]
    {f : MvPolynomial σ R} {D : ℕ} (hf : f.IsHomogeneous D)
    (A : Matrix σ τ R) (b : σ → R) :
    homogeneousComponent D (affineSubst A b f) = linearSubst A f := by
  classical
  rw [affineSubst_eq_linearSubst_shift, homogeneousComponent_linearSubst]
  congr 1
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ e => e) = D := by
    have hd : Finsupp.degree m = D := by
      rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hm)
    rwa [Finsupp.degree_apply] at hd
  rw [← hdeg, shift, aeval_monomial, algebraMap_eq]
  have hprod : homogeneousComponent (m.sum fun _ e => e)
      (m.prod fun i e => (X i + C (b i) : MvPolynomial σ R) ^ e) = monomial m 1 := by
    rw [Finsupp.prod, Finsupp.sum]
    have hsub : ∀ s : Finset σ,
        homogeneousComponent (∑ i ∈ s, m i)
          (∏ i ∈ s, (X i + C (b i) : MvPolynomial σ R) ^ m i) =
        ∏ i ∈ s, (X i : MvPolynomial σ R) ^ m i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
        have htot : (∏ i ∈ s, (X i + C (b i) : MvPolynomial σ R) ^ m i).totalDegree ≤
            ∑ i ∈ s, m i :=
          (totalDegree_finsetProd _ _).trans
            (Finset.sum_le_sum fun i _ => totalDegree_shift_X_pow_le b i (m i))
        rw [homogeneousComponent_add_mul_of_totalDegree_le
          (totalDegree_shift_X_pow_le b a (m a)) htot,
          homogeneousComponent_shift_X_pow, ih]
    rw [hsub m.support, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [MvPolynomial.homogeneousComponent_C_mul, hprod, C_mul_monomial, mul_one]

/-- Translations cannot decrease the sparsity of a homogeneous polynomial:
`polySparsity (linearSubst A f) ≤ polySparsity (affineSubst A b f)`. -/
theorem polySparsity_linearSubst_le_affineSubst_of_isHomogeneous [CommSemiring R] [Fintype τ]
    {f : MvPolynomial σ R} {D : ℕ} (hf : f.IsHomogeneous D)
    (A : Matrix σ τ R) (b : σ → R) :
    polySparsity (linearSubst A f) ≤ polySparsity (affineSubst A b f) := by
  rw [← homogeneousComponent_affineSubst_of_isHomogeneous hf A b]
  refine Finset.card_le_card fun m hm => ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hd
  · exact mem_support_iff.2 hm
  · exact absurd rfl hm

/-- Variable shifts preserve the monomial support size of any polynomial. -/
theorem polySupport_shift_eq [CommRing R] (b : σ → R) (f : MvPolynomial σ R) :
    polySupport (shift b f) = polySupport f := by
  have hle : ∀ (v : σ → R) (p : MvPolynomial σ R), polySupport (shift v p) ≤ polySupport p := by
    classical
    intro v p
    rw [polySupport_le_iff]
    intro m hm
    have hp : shift v p = ∑ m' ∈ p.support,
        C (p.coeff m') * m'.prod fun i e => (X i + C (v i) : MvPolynomial σ R) ^ e := by
      rw [shift, aeval_def, eval₂_eq]; rfl
    rw [hp] at hm
    obtain ⟨m', hm', hmm'⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    have hsub : m.support ⊆ m'.support := by
      intro x hx
      by_contra hnot
      have hdeg0 : (C (p.coeff m') * m'.prod fun i e =>
          (X i + C (v i) : MvPolynomial σ R) ^ e).degreeOf x = 0 := by
        refine Nat.le_zero.1 ((degreeOf_mul_le x _ _).trans ?_)
        rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le x _ _).trans ?_
        rw [Finset.sum_eq_zero]
        intro i hi
        have hix : i ≠ x := fun h => hnot (h ▸ hi)
        refine Nat.le_zero.1 ((degreeOf_pow_le x _ _).trans ?_)
        have h1 : degreeOf x (X i + C (v i) : MvPolynomial σ R) ≤ 0 :=
          (degreeOf_add_le x _ _).trans (max_le
            (by rw [degreeOf_X_of_ne hix.symm]) (by rw [degreeOf_C]))
        rw [Nat.le_zero.1 h1, mul_zero]
      have hmx : m x ≤ 0 := (monomial_le_degreeOf x hmm').trans_eq hdeg0
      exact (Finsupp.mem_support_iff.1 hx) (Nat.le_zero.1 hmx)
    exact (Finset.card_le_card hsub).trans (monomialSupport_le_polySupport hm')
  exact le_antisymm (hle b f) (by simpa [shift_neg_shift] using hle (fun i => -b i) (shift b f))

end ProductsAndShifts

/-! ### Frobenius sparsity multiplicativity in prime characteristic -/

section FrobeniusSparsity

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- In prime characteristic `p` over an integral domain, the support of `P ^ (p ^ r)` is the image
of `P.support` under scaling exponents by `p ^ r`. -/
theorem support_pow_prime_pow [DecidableEq σ] {p : ℕ} [Fact p.Prime] [CharP R p]
    (P : MvPolynomial σ R) (r : ℕ) :
    (P ^ (p ^ r)).support = P.support.image (fun m => p ^ r • m) := by
  have hppos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hinj : Function.Injective (fun m : σ →₀ ℕ => p ^ r • m) := by
    intro m₁ m₂ h; ext v
    have hv := congrArg (fun f : σ →₀ ℕ => f v) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at hv
    exact Nat.eq_of_mul_eq_mul_left hppos hv
  have : CharP (MvPolynomial σ R) p :=
    ⟨fun k => by rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_eq_zero, CharP.cast_eq_zero_iff R]⟩
  have hpow : P ^ (p ^ r) = ∑ m ∈ P.support, monomial (p ^ r • m) (P.coeff m ^ (p ^ r)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [sum_pow_char_pow]
    exact Finset.sum_congr rfl fun m _ => MvPolynomial.monomial_pow
  rw [hpow]
  ext d
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.mem_image]
  constructor
  · intro hd
    have hex : ∃ m ∈ P.support, (monomial (p ^ r • m) (P.coeff m ^ (p ^ r))).coeff d ≠ 0 := by
      by_contra hall; push Not at hall; exact hd (Finset.sum_eq_zero hall)
    obtain ⟨m, hm, hcm⟩ := hex
    rw [MvPolynomial.coeff_monomial] at hcm
    split_ifs at hcm with hmeq
    · exact ⟨m, hm, hmeq⟩
    · exact absurd rfl hcm
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial]; simp only [↓reduceIte]
      exact pow_ne_zero _ (MvPolynomial.mem_support_iff.1 hm)
    · intro m' _ hm'
      rw [MvPolynomial.coeff_monomial]
      have hne : p ^ r • m' ≠ p ^ r • m := fun h => hm' (hinj h)
      simp only [hne, ↓reduceIte]
    · intro hnot; exact absurd hm hnot

/-- In prime characteristic `p` over an integral domain, `polySparsity (P ^ (p ^ r))` equals
`polySparsity P`. -/
theorem polySparsity_pow_prime_pow {p : ℕ} [Fact p.Prime] [CharP R p]
    (P : MvPolynomial σ R) (r : ℕ) :
    polySparsity (P ^ (p ^ r)) = polySparsity P := by
  classical
  have hppos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hinj : Function.Injective (fun m : σ →₀ ℕ => p ^ r • m) := by
    intro m₁ m₂ h; ext v
    have hv := congrArg (fun f : σ →₀ ℕ => f v) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at hv
    exact Nat.eq_of_mul_eq_mul_left hppos hv
  rw [polySparsity, polySparsity, support_pow_prime_pow, Finset.card_image_of_injective _ hinj]

/-- **Frobenius sparsity multiplicativity**: in prime characteristic `p` over an integral domain, if
`Q.totalDegree < p ^ r`, then `polySparsity (P ^ (p ^ r) * Q) = polySparsity P * polySparsity Q`. -/
theorem polySparsity_pow_prime_pow_mul_of_totalDegree_lt {p : ℕ} [Fact p.Prime] [CharP R p]
    (P Q : MvPolynomial σ R) (r : ℕ) (hQ : Q.totalDegree < p ^ r) :
    polySparsity (P ^ (p ^ r) * Q) = polySparsity P * polySparsity Q := by
  classical
  have hppos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hinj : Set.InjOn (fun t : (σ →₀ ℕ) × (σ →₀ ℕ) => t.1 + t.2)
      ↑((P ^ (p ^ r)).support ×ˢ Q.support) := by
    rintro ⟨m₁, m₂⟩ h₁ ⟨m₁', m₂'⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, support_pow_prime_pow, Finset.mem_image] at h₁ h₂
    obtain ⟨⟨k₁, _, rfl⟩, hm₂⟩ := h₁
    obtain ⟨⟨k₁', _, rfl⟩, hm₂'⟩ := h₂
    have hlt_v : ∀ (m : σ →₀ ℕ) (_ : m ∈ Q.support) (v : σ), m v < p ^ r := fun m hm v => by
      have hle : m v ≤ m.sum fun _ e => e := by
        by_cases hv : v ∈ m.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        · simp [Finsupp.notMem_support_iff.1 hv]
      exact (hle.trans (le_totalDegree hm)).trans_lt hQ
    have hpair : k₁ = k₁' ∧ m₂ = m₂' := by
      have hv : ∀ v : σ, k₁ v = k₁' v ∧ m₂ v = m₂' v := fun v => by
        have heqv := congrArg (fun f : σ →₀ ℕ => f v) heq
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heqv
        have hlt₂ := hlt_v m₂ hm₂ v
        have hlt₂' := hlt_v m₂' hm₂' v
        have hmod : m₂ v = m₂' v := by
          have := congrArg (· % p ^ r) heqv
          simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt₂, Nat.mod_eq_of_lt hlt₂'] using this
        have hmul : p ^ r * k₁ v = p ^ r * k₁' v := by omega
        exact ⟨Nat.eq_of_mul_eq_mul_left hppos hmul, hmod⟩
      exact ⟨Finsupp.ext fun v => (hv v).1, Finsupp.ext fun v => (hv v).2⟩
    rcases hpair with ⟨rfl, rfl⟩
    rfl
  rw [polySparsity_mul_of_injOn_add hinj, polySparsity_pow_prime_pow]

end FrobeniusSparsity

/-! ### Sparsity of powers of linear and affine forms -/

section LinearAndAffinePowers

variable {σ R : Type*}

/-- Exponent condition ensuring every binomial coefficient `d.choose i` (`i ≤ d`) is nonzero in `R`:
either `CharZero R`, or `CharP R p` (`p` prime) with `d < p` or `d = p ^ k - 1`. -/
@[expose] def GoodBinomDeg (R : Type*) [CommRing R] (d : ℕ) : Prop :=
  CharZero R ∨ ∃ p : ℕ, CharP R p ∧ p.Prime ∧ (d < p ∨ ∃ k : ℕ, d = p ^ k - 1)

private theorem coeff_sum_C_mul_X_pow [CommSemiring R] [DecidableEq σ] (s : Finset σ) (c : σ → R)
    (d : ℕ) (m : σ →₀ ℕ) :
    ((∑ i ∈ s, C (c i) * X i) ^ d).coeff m =
      if m ∈ s.finsuppAntidiag d then
        (Nat.multinomial s m : R) * ∏ i ∈ s, c i ^ m i
      else 0 := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ s.piAntidiag d,
      ((Nat.multinomial s k : MvPolynomial σ R) * ∏ i ∈ s, (C (c i) * X i) ^ k i).coeff m =
        if (∀ j, k j = m j) then (Nat.multinomial s k : R) * ∏ i ∈ s, c i ^ k i else 0 := by
    intro k hk
    have hk_out : ∀ j, j ∉ s → k j = 0 := fun j hj => by
      by_contra h0; exact hj ((Finset.mem_piAntidiag.1 hk).2 j h0)
    have hprod : (∏ i ∈ s, (C (c i) * X i : MvPolynomial σ R) ^ k i) =
        monomial (∑ i ∈ s, Finsupp.single i (k i)) (∏ i ∈ s, c i ^ k i) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        MvPolynomial.X_pow_eq_monomial]
      have hmp : ∀ t : Finset σ, (∏ i ∈ t, (monomial (Finsupp.single i (k i)) (1 : R))) =
          monomial (∑ i ∈ t, Finsupp.single i (k i)) 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmp s, C_mul_monomial, mul_one]
    rw [hprod, ← map_natCast C, C_mul_monomial, MvPolynomial.coeff_monomial]
    have heq : (∑ i ∈ s, Finsupp.single i (k i) = m) ↔ (∀ j, k j = m j) := by
      have hsum_apply : ∀ (t : Finset σ) (j : σ),
          (∑ i ∈ t, Finsupp.single i (k i)) j = if j ∈ t then k j else 0 := by
        intro t j
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja, Ne.symm hja]
      rw [Finsupp.ext_iff]
      refine forall_congr' fun j => ?_
      rw [hsum_apply s j]
      split_ifs with hj
      · rfl
      · rw [hk_out j hj]
    split_ifs <;> first | rfl | exact absurd (heq.1 ‹_›) ‹_› | exact absurd (heq.2 ‹_›) ‹_›
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hm
  · have hm_pi : (m : σ → ℕ) ∈ s.piAntidiag d := by
      rw [Finset.mem_piAntidiag]
      obtain ⟨hsum, hsupp⟩ := Finset.mem_finsuppAntidiag.1 hm
      exact ⟨hsum, fun i hi => hsupp (Finsupp.mem_support_iff.2 hi)⟩
    rw [Finset.sum_eq_single (m : σ → ℕ)]
    · simp
    · intro k _ hne; have hnot : ¬ ∀ j, k j = m j := fun hall => hne (funext hall); simp [hnot]
    · intro hnot; exact absurd hm_pi hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hnot : ¬ ∀ j, k j = m j := by
      intro hall; apply hm
      rw [Finset.mem_finsuppAntidiag]
      obtain ⟨hsum, hout⟩ := Finset.mem_piAntidiag.1 hk
      refine ⟨hsum.symm ▸ Finset.sum_congr rfl fun i _ => (hall i).symm,
        fun i hi => hout i (by rw [hall i]; exact Finsupp.mem_support_iff.1 hi)⟩
    simp [hnot]

private theorem support_sum_C_mul_X_pow_of_multinomial_ne_zero [CommRing R] [IsDomain R]
    [DecidableEq σ] {s : Finset σ} {c : σ → R} (hc : ∀ i ∈ s, c i ≠ 0) {d : ℕ}
    (hmult : ∀ m ∈ s.finsuppAntidiag d, (Nat.multinomial s m : R) ≠ 0) :
    ((∑ i ∈ s, C (c i) * X i) ^ d).support = s.finsuppAntidiag d := by
  ext m
  rw [mem_support_iff, coeff_sum_C_mul_X_pow]
  split_ifs with hm
  · exact iff_of_true (mul_ne_zero (hmult m hm)
      (Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hc i hi))) hm
  · simp [hm]

private theorem card_finsuppAntidiag_choose [DecidableEq σ] {s : Finset σ} (hs : 0 < s.card)
    (d : ℕ) : (s.finsuppAntidiag d).card = (d + s.card - 1).choose (s.card - 1) := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  have hle : d ≤ s.card + d - 1 := by omega
  rw [← Nat.choose_symm hle]
  congr 1 <;> omega

/-- Exact sparsity of a power of a linear form in characteristic `0`:
`polySparsity (ℓ ^ d) = (d + ℓ.vars.card - 1).choose (ℓ.vars.card - 1)`. -/
theorem polySparsity_linearForm_pow_charZero [CommRing R] [IsDomain R] [CharZero R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (hpos : 0 < ℓ.vars.card) (d : ℕ) :
    polySparsity (ℓ ^ d) = (d + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
  classical
  conv_lhs => rw [hℓ.eq_sum_vars]
  rw [polySparsity, support_sum_C_mul_X_pow_of_multinomial_ne_zero
    (fun i hi => hℓ.coeff_single_ne_zero hi)
    (fun m _ => Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne')]
  exact card_finsuppAntidiag_choose hpos d

/-- Exact sparsity of `ℓ ^ d` in prime characteristic `p` when `d < p`. -/
theorem polySparsity_linearForm_pow_lt_charP [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ)
    (hpos : 0 < ℓ.vars.card) {d : ℕ} (hd : d < p) :
    polySparsity (ℓ ^ d) = (d + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
  classical
  have hp : p.Prime := Fact.out
  conv_lhs => rw [hℓ.eq_sum_vars]
  rw [polySparsity, support_sum_C_mul_X_pow_of_multinomial_ne_zero
    (fun i hi => hℓ.coeff_single_ne_zero hi)]
  · exact card_finsuppAntidiag_choose hpos d
  · intro m hm
    rw [ne_eq, CharP.cast_eq_zero_iff R p]
    intro hdvd
    have hspec : (∏ i ∈ ℓ.vars, (m i)!) * Nat.multinomial ℓ.vars m = d ! := by
      have hsum : ∑ i ∈ ℓ.vars, m i = d := (Finset.mem_finsuppAntidiag.1 hm).1
      simpa [hsum] using Nat.multinomial_spec ℓ.vars m
    have hdvd_fac : p ∣ d ! := by rw [← hspec]; exact dvd_mul_of_dvd_right hdvd _
    exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)

private theorem polySparsity_sum_C_mul_X_pow_charP [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    [Fact p.Prime] (s : Finset σ) (hs : 0 < s.card) (k : ℕ) :
    ∀ (c : σ → R) (_ : ∀ i ∈ s, c i ≠ 0) (d : ℕ) (_ : d < p ^ k),
      polySparsity ((∑ i ∈ s, C (c i) * X i) ^ d) =
        ∏ i ∈ Finset.range k, (((d / p ^ i) % p) + s.card - 1).choose (s.card - 1) := by
  classical
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    intro c _ d hd
    have hd0 : d = 0 := by simpa using hd
    subst hd0; simp
  | succ k ih =>
    intro c hc d hd
    have hsplit : d = d % p + p * (d / p) := (Nat.mod_add_div d p).symm
    have hdp_lt : d / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hd
    let P := (∑ i ∈ s, C (c i) * X i) ^ (d % p)
    let Q := (∑ i ∈ s, C (c i) * X i) ^ (d / p)
    have hPQ : (∑ i ∈ s, C (c i) * X i) ^ d = Q ^ (p ^ 1) * P := by
      rw [pow_one, mul_comm]
      conv_lhs => rw [hsplit, pow_add, mul_comm p, pow_mul]
    have hP_deg : P.totalDegree < p ^ 1 := by
      rw [pow_one]
      have h1 : (∑ i ∈ s, C (c i) * X i : MvPolynomial σ R).totalDegree ≤ 1 := by
        refine totalDegree_finsetSum_le fun i _ => ?_
        rw [C_mul_X_eq_monomial]; exact (totalDegree_monomial_le _ _).trans (by simp)
      exact ((totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _))).trans_lt (Nat.mod_lt d hp.pos)
    rw [hPQ, polySparsity_pow_prime_pow_mul_of_totalDegree_lt Q P 1 hP_deg]
    have hP_card : polySparsity P = ((d % p) + s.card - 1).choose (s.card - 1) := by
      rw [polySparsity, support_sum_C_mul_X_pow_of_multinomial_ne_zero hc]
      · exact card_finsuppAntidiag_choose hs (d % p)
      · intro m hm
        rw [ne_eq, CharP.cast_eq_zero_iff R p]
        intro hdvd
        have hspec : (∏ i ∈ s, (m i)!) * Nat.multinomial s m = (d % p)! := by
          have hsum : ∑ i ∈ s, m i = d % p := (Finset.mem_finsuppAntidiag.1 hm).1
          simpa [hsum] using Nat.multinomial_spec s m
        have hdvd_fac : p ∣ (d % p)! := by rw [← hspec]; exact dvd_mul_of_dvd_right hdvd _
        exact absurd (hp.dvd_factorial.1 hdvd_fac) (not_le.2 (Nat.mod_lt d hp.pos))
    rw [ih c hc (d / p) hdp_lt, hP_card, Finset.prod_range_succ']
    simp only [pow_zero, Nat.div_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ']

/-- Exact base-`p` digit product formula for the sparsity of a power of a linear form over an
integral domain of prime characteristic `p`. -/
theorem polySparsity_linearForm_pow_charP [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ)
    (hpos : 0 < ℓ.vars.card) {d k : ℕ} (hd : d < p ^ k) :
    polySparsity (ℓ ^ d) =
      ∏ i ∈ Finset.range k, (((d / p ^ i) % p) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
  conv_lhs => rw [hℓ.eq_sum_vars]
  exact polySparsity_sum_C_mul_X_pow_charP ℓ.vars hpos k _
    (fun i hi => hℓ.coeff_single_ne_zero hi) d hd

private theorem digit_pow_sub_one {p : ℕ} (hp : 1 < p) {k i : ℕ} (hi : i < k) :
    ((p ^ k - 1) / p ^ i) % p = p - 1 := by
  have hp0 : 0 < p := by omega
  have hpi : 0 < p ^ i := pow_pos hp0 i
  have hdiv : (p ^ k - 1) / p ^ i = p ^ (k - i) - 1 := by
    have hk : k = i + (k - i) := (Nat.add_sub_cancel' hi.le).symm
    have hpos_diff : 1 ≤ p ^ (k - i) := Nat.one_le_pow _ _ hp0
    have h1 : p ^ k - 1 = (p ^ i - 1) + (p ^ (k - i) - 1) * p ^ i := by
      have : p ^ k = p ^ (k - i) * p ^ i := by conv_lhs => rw [hk, pow_add, mul_comm]
      rw [this, Nat.sub_mul, one_mul]
      have hle : p ^ i ≤ p ^ (k - i) * p ^ i := Nat.le_mul_of_pos_left _ hpos_diff
      omega
    rw [h1, Nat.add_mul_div_right _ _ hpi, Nat.div_eq_of_lt (by omega : p ^ i - 1 < p ^ i),
      zero_add]
  rw [hdiv]
  have hki : 1 ≤ k - i := by omega
  have hpow : p ^ (k - i) = p * p ^ (k - i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hki, pow_succ, mul_comm]
  have h2 : p ^ (k - i) - 1 = p * (p ^ (k - i - 1) - 1) + (p - 1) := by
    have hle : 1 ≤ p ^ (k - i - 1) := Nat.one_le_pow _ _ hp0
    rw [hpow, Nat.mul_sub, mul_one]
    have : p ≤ p * p ^ (k - i - 1) := Nat.le_mul_of_pos_right _ hle
    omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Under `GoodBinomDeg R d`, every binomial coefficient `d.choose i` (`i ≤ d`) is nonzero in
`R`. -/
theorem natCast_choose_ne_zero_of_goodBinomDeg [CommRing R] {d : ℕ} (hd : GoodBinomDeg R d)
    {i : ℕ} (hi : i ≤ d) : (d.choose i : R) ≠ 0 := by
  rcases hd with h0 | ⟨p, hcp, hp, hdp | ⟨k, rfl⟩⟩
  · exact Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
  · have : CharP R p := hcp
    rw [ne_eq, CharP.cast_eq_zero_iff R p]
    intro hdvd
    have hfac : i ! * (d - i)! * d.choose i = d ! := by
      have := Nat.choose_mul_factorial_mul_factorial hi; linarith
    have hdvd_fac : p ∣ d ! := by rw [← hfac]; exact dvd_mul_of_dvd_right hdvd _
    exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    rw [ne_eq, CharP.cast_eq_zero_iff R p]
    have hlt1 : p ^ k - 1 < p ^ k := Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos
    have hlt2 : i < p ^ k := hi.trans_lt hlt1
    have hluc := Choose.choose_modEq_prod_range_choose_nat (p := p) hlt1 hlt2
    intro hdvd
    have h0 : (∏ j ∈ Finset.range k, ((p ^ k - 1) / p ^ j % p).choose (i / p ^ j % p)) % p = 0 := by
      rw [← hluc, Nat.mod_eq_zero_of_dvd hdvd]
    have hdvd_prod : p ∣ ∏ j ∈ Finset.range k,
        ((p ^ k - 1) / p ^ j % p).choose (i / p ^ j % p) := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨j, hj, hjdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd_prod
    rw [digit_pow_sub_one hp.one_lt (Finset.mem_range.1 hj)] at hjdvd
    have hij : i / p ^ j % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)
    have hfac : (i / p ^ j % p)! * (p - 1 - i / p ^ j % p)! *
        (p - 1).choose (i / p ^ j % p) = (p - 1)! := by
      have := Nat.choose_mul_factorial_mul_factorial hij; linarith
    have hdvd_fac : p ∣ (p - 1)! := by rw [← hfac]; exact dvd_mul_of_dvd_right hjdvd _
    have hp1 : 1 < p := hp.one_lt
    exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)

private theorem succ_le_choose_of_two_le (e : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    e + 1 ≤ (e + m - 1).choose (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp [Nat.choose_one_right]
  | succ m hm ih =>
    have h1 : e + (m + 1) - 1 = (e + m - 1) + 1 := by omega
    have h2 : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    have hpos : 0 < (e + m - 1).choose (m - 1) := Nat.choose_pos (by omega)
    omega

/-- A `d`-th power of a linear form in at least 2 variables has sparsity at least `d + 1` under
`GoodBinomDeg R d`. -/
theorem polySparsity_linearForm_ge_two_pow [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card)
    {d : ℕ} (hd : GoodBinomDeg R d) :
    d + 1 ≤ polySparsity (ℓ ^ d) := by
  rcases hd with h0 | ⟨p, hcp, hp, hdp | ⟨k, rfl⟩⟩
  · have : CharZero R := h0
    rw [polySparsity_linearForm_pow_charZero hℓ (by omega) d]
    exact succ_le_choose_of_two_le d h2
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    rw [polySparsity_linearForm_pow_lt_charP hℓ (by omega) hdp]
    exact succ_le_choose_of_two_le d h2
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    have hlt : p ^ k - 1 < p ^ k := Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos
    rw [polySparsity_linearForm_pow_charP hℓ (by omega) hlt]
    have hterm : ∀ i ∈ Finset.range k,
        p ≤ (((p ^ k - 1) / p ^ i % p) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
      intro i hi
      rw [digit_pow_sub_one hp.one_lt (Finset.mem_range.1 hi)]
      have hge := succ_le_choose_of_two_le (p - 1) h2
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      omega
    calc (p ^ k - 1) + 1 = p ^ k := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
      _ = ∏ _i ∈ Finset.range k, p := by simp
      _ ≤ _ := Finset.prod_le_prod hterm

/-- Binomial expansion of `(ℓ + C c₀) ^ d` splits into degree-separated homogeneous components, so
its sparsity equals the sum of the sparsities of its binomial layers. -/
theorem polySparsity_affineForm_pow_eq_sum [CommRing R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (c₀ : R) (d : ℕ) :
    polySparsity ((ℓ + C c₀) ^ d) =
      ∑ i ∈ Finset.range (d + 1),
        polySparsity (C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i) := by
  classical
  rw [add_pow]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      ℓ ^ i * C c₀ ^ (d - i) * (d.choose i : MvPolynomial σ R) =
        C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i := by
    intro i _
    rw [← map_pow, ← map_natCast C, mul_assoc, ← map_mul, mul_comm (c₀ ^ (d - i)),
      mul_comm (ℓ ^ i)]
  rw [Finset.sum_congr rfl hterm]
  refine polySparsity_sum_of_pairwise_disjoint _ _ ?_
  intro i _ j _ hij
  have hi : (C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i).IsHomogeneous i := by
    have hpow : (ℓ ^ i).IsHomogeneous i := by
      simpa [mul_one] using MvPolynomial.IsHomogeneous.pow hℓ i
    simpa [zero_add] using (isHomogeneous_C σ ((d.choose i : R) * c₀ ^ (d - i))).mul hpow
  have hj : (C ((d.choose j : R) * c₀ ^ (d - j)) * ℓ ^ j).IsHomogeneous j := by
    have hpow : (ℓ ^ j).IsHomogeneous j := by
      simpa [mul_one] using MvPolynomial.IsHomogeneous.pow hℓ j
    simpa [zero_add] using (isHomogeneous_C σ ((d.choose j : R) * c₀ ^ (d - j))).mul hpow
  rw [Finset.disjoint_left]
  intro m hmi hmj
  exact hij ((hi (mem_support_iff.1 hmi)).symm.trans (hj (mem_support_iff.1 hmj)))

/-- A `d`-th power of an affine form `ℓ + C c₀` with `ℓ ≠ 0`, `c₀ ≠ 0`, and `GoodBinomDeg R d` has
sparsity at least `d + 1`. -/
theorem polySparsity_affineForm_pow_ge [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (hℓ0 : ℓ ≠ 0) {c₀ : R} (hc₀ : c₀ ≠ 0)
    {d : ℕ} (hd : GoodBinomDeg R d) :
    d + 1 ≤ polySparsity ((ℓ + C c₀) ^ d) := by
  rw [polySparsity_affineForm_pow_eq_sum hℓ c₀ d]
  calc d + 1 = ∑ _i ∈ Finset.range (d + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have hle : i ≤ d := Finset.mem_range_succ_iff.1 hi
        have hcoef : (d.choose i : R) * c₀ ^ (d - i) ≠ 0 :=
          mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hd hle) (pow_ne_zero _ hc₀)
        have hC : (C ((d.choose i : R) * c₀ ^ (d - i)) : MvPolynomial σ R) ≠ 0 :=
          fun h => hcoef (MvPolynomial.C_eq_zero.1 h)
        exact polySparsity_pos_iff.2 (mul_ne_zero hC (pow_ne_zero i hℓ0))

end LinearAndAffinePowers

end CslibFrontier.MvPolynomial
