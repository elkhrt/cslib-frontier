module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Depth-4 $\Sigma^3 \Pi \Sigma \Pi^d$ Arithmetic Circuits and High-Degree Edelstein-Kelly
Configurations

This module develops polynomial homogenization and dehomogenization over fields, defines
high-degree Edelstein-Kelly configurations in graded commutative algebras and depth-4
$\Sigma^3 \Pi \Sigma \Pi^d$ arithmetic circuits, and proves the structural reduction from simple
minimal $\Sigma^3 \Pi \Sigma \Pi^d$ circuit identities to high-degree Edelstein-Kelly
configurations together with the sharp combinatorial circuit-rank bound in terms of the
configuration rank.

## Main definitions

- `homogenize`, `dehomogenize`: polynomial homogenization with respect to a fresh variable
  `X none` and its left-inverse dehomogenization `K`-algebra homomorphism.
- `IsHighDegreeEK`: high-degree `(d, z, R)`-Edelstein-Kelly configurations in a graded `K`-algebra.
- `Sigma3PiSigmaPiD`: depth-4 $\Sigma^3 \Pi \Sigma \Pi^d$ arithmetic circuits with product gates,
  evaluated polynomial, simplicity, minimality, gate span, circuit rank, and homogenized irreducible
  gate-factor sets.

## Main results

- `homogenize_isHomogeneous`, `dehomogenize_homogenize`, `homogenize_mul`, `homogenize_pow`,
  `associated_homogenize_iff`, `irreducible_homogenize`, `X_none_mul_homogenize_mem_radical`:
  algebraic homogenization API preserving products, associate classes, irreducibility, and radical
  ideal membership.
- `tspsps_is_highDegreeEK`: every simple minimal $\Sigma^3 \Pi \Sigma \Pi^d$ arithmetic circuit
  computing the zero polynomial induces a high-degree Edelstein-Kelly configuration on its three
  sets of homogenized irreducible gate factors.
- `circuitRank_le_choose_ekRank`, `choose_add_le_succ_pow`, `circuitRank_le_succ_pow`: for every
  $\Sigma^3 \Pi \Sigma \Pi^d$ circuit `T`, if `λ` is the linear rank of its homogenized irreducible
  gate factors, then `T.circuitRank ≤ Nat.choose (λ + d) d ≤ (λ + 1) ^ d`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.DepthFour

open scoped BigOperators

/-! ### Homogenization and Dehomogenization -/

/-- Homogenization of a multivariate polynomial `f ∈ K[x₁, ..., x_N]` with respect to a fresh
variable `z = X none` in `K[z, x₁, ..., x_N]`. Each monomial `m` in the support of `f` is
multiplied by `z^{totalDegree f - m.degree}`. -/
noncomputable def homogenize {K : Type*} [CommSemiring K] {σ : Type*}
    (f : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ m ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.single none (f.totalDegree - m.degree) + m.mapDomain some)
      (f.coeff m)

/-- Dehomogenization `K[z, x₁, ..., x_N] →ₐ[K] K[x₁, ..., x_N]` setting `z ↦ 1` and
`x_i ↦ x_i`. -/
noncomputable def dehomogenize (K : Type*) [CommSemiring K] (σ : Type*) :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval (Option.elim' (1 : MvPolynomial σ K) MvPolynomial.X)

@[simp]
theorem dehomogenize_X_none {K : Type*} [CommSemiring K] (σ : Type*) :
    dehomogenize K σ (MvPolynomial.X none) = 1 := by
  simp [dehomogenize]

@[simp]
theorem dehomogenize_X_some {K : Type*} [CommSemiring K] {σ : Type*} (i : σ) :
    dehomogenize K σ (MvPolynomial.X (some i)) = MvPolynomial.X i := by
  simp [dehomogenize]

theorem dehomogenize_C {K : Type*} [CommSemiring K] {σ : Type*} (c : K) :
    dehomogenize K σ (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [dehomogenize]

section HomogenizationAPI

variable {K : Type*} [Field K] {σ : Type*}

/-- Homogenizing the zero polynomial yields zero. -/
@[simp]
theorem homogenize_zero : homogenize (0 : MvPolynomial σ K) = 0 := by
  simp [homogenize]

private theorem weight_one_eq_degree {τ : Type*} (s : τ →₀ ℕ) :
    Finsupp.weight (1 : τ → ℕ) s = s.degree := by
  change (Finsupp.linearCombination ℕ (1 : τ → ℕ)) s = s.degree
  rw [Finsupp.linearCombination_apply, Finsupp.degree_apply]
  simp [Finsupp.sum]

private theorem degree_mapDomain_some (m : σ →₀ ℕ) :
    (m.mapDomain (some : σ → Option σ)).degree = m.degree := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, ihf, ihg]
  | single i k =>
    rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]

private theorem degree_single_none_add_mapDomain (k : ℕ) (m : σ →₀ ℕ) :
    (Finsupp.single (none : Option σ) k + m.mapDomain some).degree = k + m.degree := by
  rw [map_add, Finsupp.degree_single, degree_mapDomain_some]

private theorem mapDomain_some_apply (m : σ →₀ ℕ) (i : σ) :
    (m.mapDomain (some : σ → Option σ)) (some i) = m i := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.add_apply, ihf, ihg]
  | single j k =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    simp

private theorem mapDomain_some_injective_aux (k₁ k₂ : ℕ) (m₁ m₂ : σ →₀ ℕ)
    (h : Finsupp.single (none : Option σ) k₁ + m₁.mapDomain some =
      Finsupp.single (none : Option σ) k₂ + m₂.mapDomain some) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  constructor
  · have h0 := congrArg (fun f : Option σ →₀ ℕ ↦ f none) h
    simpa [Finsupp.mapDomain_of_notMem_range] using h0
  · ext i
    have hi := congrArg (fun f : Option σ →₀ ℕ ↦ f (some i)) h
    simpa [mapDomain_some_apply] using hi

/-- The homogenization of `f` is homogeneous of degree `f.totalDegree`. -/
theorem homogenize_isHomogeneous (f : MvPolynomial σ K) :
    (homogenize f).IsHomogeneous f.totalDegree := by
  change (∑ m ∈ f.support,
      MvPolynomial.monomial
        (Finsupp.single none (f.totalDegree - m.degree) + m.mapDomain some) (f.coeff m)) ∈
    MvPolynomial.homogeneousSubmodule (Option σ) K f.totalDegree
  refine (MvPolynomial.homogeneousSubmodule (Option σ) K f.totalDegree).sum_mem fun m hm ↦ ?_
  refine MvPolynomial.isHomogeneous_monomial (R := K) (f.coeff m) ?_
  rw [degree_single_none_add_mapDomain]
  exact Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)

private theorem dehomogenize_monomial (s : Option σ →₀ ℕ) (c : K) :
    dehomogenize K σ (MvPolynomial.monomial s c) = MvPolynomial.monomial s.some c := by
  classical
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, dehomogenize_C]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, map_prod]
  have hsub : s.support ⊆ insert none (s.some.support.image some) := by
    intro o ho
    cases o with
    | none => exact Finset.mem_insert_self _ _
    | some j =>
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      simpa [Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp ho
  rw [Finset.prod_subset hsub]
  · rw [Finset.prod_insert (by simp)]
    simp only [map_pow, dehomogenize_X_none, one_pow, one_mul,
      Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective _ h), dehomogenize_X_some]
    rfl
  · intro o _ hno
    simp [Finsupp.notMem_support_iff.mp hno]

private theorem option_finsupp_some_single_add (k : ℕ) (m : σ →₀ ℕ) :
    (Finsupp.single (none : Option σ) k + m.mapDomain some).some = m := by
  ext i
  simp [mapDomain_some_apply]

private theorem option_finsupp_decomp (s : Option σ →₀ ℕ) :
    s = Finsupp.single none (s none) + s.some.mapDomain some := by
  ext o
  cases o with
  | none => simp [Finsupp.mapDomain_of_notMem_range]
  | some i => simp [mapDomain_some_apply]

/-- Dehomogenizing the homogenization of `f` recovers `f`. -/
@[simp]
theorem dehomogenize_homogenize (f : MvPolynomial σ K) :
    dehomogenize K σ (homogenize f) = f := by
  rw [homogenize, map_sum]
  calc
    ∑ m ∈ f.support,
        dehomogenize K σ
          (MvPolynomial.monomial
            (Finsupp.single none (f.totalDegree - m.degree) + m.mapDomain some) (f.coeff m))
      = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [dehomogenize_monomial, option_finsupp_some_single_add]
    _ = f := (MvPolynomial.as_sum f).symm

/-- `homogenize f = 0` if and only if `f = 0`. -/
@[simp]
theorem homogenize_eq_zero_iff {f : MvPolynomial σ K} : homogenize f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← dehomogenize_homogenize (K := K) f, h, map_zero]
  · rintro rfl
    exact homogenize_zero

/-- The homogenization of a nonzero polynomial is nonzero. -/
theorem homogenize_ne_zero {f : MvPolynomial σ K} (hf : f ≠ 0) : homogenize f ≠ 0 :=
  mt homogenize_eq_zero_iff.mp hf

/-- The homogenization of `f` has the same total degree as `f`. -/
@[simp]
theorem homogenize_totalDegree (f : MvPolynomial σ K) :
    (homogenize f).totalDegree = f.totalDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact (homogenize_isHomogeneous f).totalDegree (homogenize_ne_zero hf)

/-- The homogenizing variable `z = X none` never divides `homogenize f` for `f ≠ 0`. -/
theorem not_X_none_dvd_homogenize {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ¬ (MvPolynomial.X none ∣ homogenize f) := by
  classical
  rintro ⟨q, hq⟩
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image f.support Finsupp.degree hne
  have hdeg_eq : m₀.degree = f.totalDegree := by
    refine le_antisymm (MvPolynomial.le_totalDegree hm₀) ?_
    exact Finset.sup_le fun m hm ↦ hmax m hm
  have hcoeff_lhs : (homogenize f).coeff (m₀.mapDomain some) = f.coeff m₀ := by
    rw [homogenize, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m₀]
    · rw [hdeg_eq, Nat.sub_self, Finsupp.single_zero, zero_add, MvPolynomial.coeff_monomial]
      simp
    · intro m _ hmne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have h1 : m = m₀ := by
          have := (mapDomain_some_injective_aux (f.totalDegree - m.degree) 0 m m₀
            (by simpa using heq)).2
          exact this
        exact (hmne h1).elim
      · rfl
    · intro hnot; exact (hnot hm₀).elim
  have hcoeff_rhs : (MvPolynomial.X none * q).coeff (m₀.mapDomain some) = 0 := by
    rw [MvPolynomial.as_sum q, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have h0 := congrArg (fun g : Option σ →₀ ℕ ↦ g none) heq
      simp [Finsupp.mapDomain_of_notMem_range] at h0
    · rfl
  have hf_ne : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  rw [hq] at hcoeff_lhs
  exact hf_ne (hcoeff_lhs.symm.trans hcoeff_rhs)

/-- Every homogeneous polynomial `F` of degree `k` factors as
`F = z ^ (k - (dehomogenize F).totalDegree) * homogenize (dehomogenize F)`. -/
theorem eq_X_none_pow_mul_homogenize_of_isHomogeneous {k : ℕ}
    {F : MvPolynomial (Option σ) K} (hF : F.IsHomogeneous k) :
    (dehomogenize K σ F).totalDegree ≤ k ∧
      F = (MvPolynomial.X none) ^ (k - (dehomogenize K σ F).totalDegree) *
        homogenize (dehomogenize K σ F) := by
  classical
  let f := dehomogenize K σ F
  have hcoeff_f : ∀ m : σ →₀ ℕ,
      f.coeff m =
        if m.degree ≤ k then
          F.coeff (Finsupp.single none (k - m.degree) + m.mapDomain some)
        else 0 := by
    intro m
    have hFsum : f = ∑ s ∈ F.support, MvPolynomial.monomial s.some (F.coeff s) := by
      dsimp only [f]
      conv_lhs => rw [MvPolynomial.as_sum F]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ dehomogenize_monomial s (F.coeff s)
    rw [hFsum, MvPolynomial.coeff_sum]
    split_ifs with hmk
    · let s₀ : Option σ →₀ ℕ := Finsupp.single none (k - m.degree) + m.mapDomain some
      by_cases hs₀ : s₀ ∈ F.support
      · rw [Finset.sum_eq_single s₀]
        · rw [option_finsupp_some_single_add, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte]
          rfl
        · intro s hs hne
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hsm
          · exfalso
            apply hne
            have hsdeg : s.degree = k :=
              (weight_one_eq_degree s).symm.trans (hF (MvPolynomial.mem_support_iff.mp hs))
            have hdecomp := option_finsupp_decomp s
            have hsum_deg : s none + s.some.degree = k := by
              rw [← hsdeg]
              conv_rhs => rw [hdecomp]
              exact (degree_single_none_add_mapDomain (s none) s.some).symm
            have hs_none : s none = k - m.degree := by rw [hsm] at hsum_deg; omega
            rw [hdecomp, hs_none, hsm]
          · rfl
        · intro hnot; exact (hnot hs₀).elim
      · have h0 : F.coeff s₀ = 0 := MvPolynomial.notMem_support_iff.mp hs₀
        rw [h0]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hsm
        · exfalso
          apply hs₀
          have hsdeg : s.degree = k :=
            (weight_one_eq_degree s).symm.trans (hF (MvPolynomial.mem_support_iff.mp hs))
          have hdecomp := option_finsupp_decomp s
          have hsum_deg : s none + s.some.degree = k := by
            rw [← hsdeg]
            conv_rhs => rw [hdecomp]
            exact (degree_single_none_add_mapDomain (s none) s.some).symm
          have hs_none : s none = k - m.degree := by rw [hsm] at hsum_deg; omega
          have heq : s = s₀ := by rw [hdecomp, hs_none, hsm]
          rwa [← heq]
        · rfl
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hsm
      · exfalso
        have hsdeg : s.degree = k :=
          (weight_one_eq_degree s).symm.trans (hF (MvPolynomial.mem_support_iff.mp hs))
        have hdecomp := option_finsupp_decomp s
        have hsum_deg : s none + s.some.degree = k := by
          rw [← hsdeg]
          conv_rhs => rw [hdecomp]
          exact (degree_single_none_add_mapDomain (s none) s.some).symm
        rw [hsm] at hsum_deg
        omega
      · rfl
  have hdeg_le : f.totalDegree ≤ k := by
    refine Finset.sup_le fun m hm ↦ ?_
    by_contra hgt
    have h0 := hcoeff_f m
    have hnot : ¬ m.degree ≤ k := hgt
    simp only [hnot, ↓reduceIte] at h0
    exact MvPolynomial.mem_support_iff.mp hm h0
  refine ⟨hdeg_le, ?_⟩
  apply MvPolynomial.ext
  intro s
  have hpow : (MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (k - f.totalDegree) =
      MvPolynomial.monomial (Finsupp.single none (k - f.totalDegree)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hpow, homogenize, Finset.mul_sum, MvPolynomial.coeff_sum]
  by_cases hsdeg : s.degree = k
  · have hdecomp := option_finsupp_decomp s
    have hsum_deg : s none + s.some.degree = k := by
      rw [← hsdeg]
      conv_rhs => rw [hdecomp]
      exact (degree_single_none_add_mapDomain (s none) s.some).symm
    have hsm_le : s.some.degree ≤ k := by omega
    have hs_none : s none = k - s.some.degree := by omega
    have hFcoeff : F.coeff s = f.coeff s.some := by
      rw [hcoeff_f s.some]
      simp only [hsm_le, ↓reduceIte, ← hs_none, ← hdecomp]
    rw [hFcoeff]
    by_cases hmem : s.some ∈ f.support
    · rw [Finset.sum_eq_single s.some]
      · rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        have hm_le : s.some.degree ≤ f.totalDegree := MvPolynomial.le_totalDegree hmem
        have hexp : Finsupp.single (none : Option σ) (k - f.totalDegree) +
            (Finsupp.single none (f.totalDegree - s.some.degree) + s.some.mapDomain some) = s := by
          rw [← add_assoc, ← Finsupp.single_add,
            show (k - f.totalDegree) + (f.totalDegree - s.some.degree) = k - s.some.degree by omega,
            ← hs_none, ← hdecomp]
        rw [hexp]
        simp
        rfl
      · intro m _ hmne
        rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hmne
          have h1 : (Finsupp.single (none : Option σ) (k - f.totalDegree) +
              (Finsupp.single none (f.totalDegree - m.degree) + m.mapDomain some)).some = s.some :=
            congrArg Finsupp.some heq
          rw [← add_assoc, ← Finsupp.single_add, option_finsupp_some_single_add] at h1
          exact h1
        · rfl
      · intro hnot; exact (hnot hmem).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have h1 : (Finsupp.single (none : Option σ) (k - f.totalDegree) +
            (Finsupp.single none (f.totalDegree - m.degree) + m.mapDomain some)).some = s.some :=
          congrArg Finsupp.some heq
        rw [← add_assoc, ← Finsupp.single_add, option_finsupp_some_single_add] at h1
        exact hmem (h1 ▸ hm)
      · rfl
  · have hF0 : F.coeff s = 0 := by
      by_contra hne
      exact hsdeg ((weight_one_eq_degree s).symm.trans (hF hne))
    rw [hF0]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      apply hsdeg
      rw [← heq, ← add_assoc, ← Finsupp.single_add, degree_single_none_add_mapDomain]
      have hm_le : m.degree ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
      change (k - f.totalDegree) + (f.totalDegree - m.degree) + m.degree = k
      omega
    · rfl

/-- Two homogeneous polynomials of the same degree with the same dehomogenization are equal. -/
theorem eq_of_isHomogeneous_of_dehomogenize_eq {k : ℕ}
    {F G : MvPolynomial (Option σ) K} (hF : F.IsHomogeneous k) (hG : G.IsHomogeneous k)
    (heq : dehomogenize K σ F = dehomogenize K σ G) : F = G := by
  have h1 := (eq_X_none_pow_mul_homogenize_of_isHomogeneous hF).2
  have h2 := (eq_X_none_pow_mul_homogenize_of_isHomogeneous hG).2
  rw [h1, h2, heq]

/-- Homogenization is multiplicative over a field. -/
theorem homogenize_mul (f g : MvPolynomial σ K) :
    homogenize (f * g) = homogenize f * homogenize g := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  have hdeg : (f * g).totalDegree = f.totalDegree + g.totalDegree :=
    MvPolynomial.totalDegree_mul_of_isDomain hf hg
  have hhom_lhs : (homogenize (f * g)).IsHomogeneous (f.totalDegree + g.totalDegree) :=
    hdeg ▸ homogenize_isHomogeneous (f * g)
  have hhom_rhs : (homogenize f * homogenize g).IsHomogeneous (f.totalDegree + g.totalDegree) :=
    (homogenize_isHomogeneous f).mul (homogenize_isHomogeneous g)
  refine eq_of_isHomogeneous_of_dehomogenize_eq hhom_lhs hhom_rhs ?_
  rw [dehomogenize_homogenize, map_mul, dehomogenize_homogenize, dehomogenize_homogenize]

/-- Homogenization commutes with powers. -/
theorem homogenize_pow (f : MvPolynomial σ K) (n : ℕ) :
    homogenize (f ^ n) = (homogenize f) ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : MvPolynomial σ K).totalDegree = 0 := MvPolynomial.totalDegree_one
    have hhom1 : (homogenize (1 : MvPolynomial σ K)).IsHomogeneous 0 :=
      h1 ▸ homogenize_isHomogeneous 1
    simpa only [pow_zero] using
      eq_of_isHomogeneous_of_dehomogenize_eq hhom1 (MvPolynomial.isHomogeneous_one (Option σ) K)
        (by simp)
  | succ n ih =>
    rw [pow_succ, pow_succ, homogenize_mul, ih]

/-- Homogenization of a constant polynomial is the same constant polynomial. -/
@[simp]
theorem homogenize_C (c : K) : homogenize (MvPolynomial.C c : MvPolynomial σ K) =
    MvPolynomial.C c := by
  have hc : (MvPolynomial.C c : MvPolynomial σ K).totalDegree = 0 := MvPolynomial.totalDegree_C c
  exact eq_of_isHomogeneous_of_dehomogenize_eq (hc ▸ homogenize_isHomogeneous _)
    (MvPolynomial.isHomogeneous_C _ c) (by simp)

/-- Homogenization preserves associate classes of polynomials. -/
theorem associated_homogenize_iff {f g : MvPolynomial σ K} :
    Associated (homogenize f) (homogenize g) ↔ Associated f g := by
  constructor
  · rintro ⟨u, hu⟩
    have h := congrArg (dehomogenize K σ) hu
    rw [map_mul, dehomogenize_homogenize, dehomogenize_homogenize] at h
    exact ⟨Units.map (dehomogenize K σ).toRingHom.toMonoidHom u, h⟩
  · rintro ⟨u, hu⟩
    have huC : ∃ c : Kˣ, u.val = MvPolynomial.C (c : K) := by
      have hdeg0 : u.val.totalDegree = 0 := by
        have h1 : (u.val * u.inv).totalDegree = u.val.totalDegree + u.inv.totalDegree :=
          MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹)
        rw [u.val_inv, MvPolynomial.totalDegree_one] at h1
        omega
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : u.val.coeff 0 ≠ 0 := by
        intro h0
        apply u.ne_zero
        rw [hc, h0, map_zero]
      exact ⟨Units.mk0 _ hc0, hc⟩
    rcases huC with ⟨c, hc⟩
    refine ⟨Units.map MvPolynomial.C.toMonoidHom c, ?_⟩
    rw [← hu, homogenize_mul, hc, homogenize_C]
    rfl

private theorem isHomogeneous_of_mul_isHomogeneous {τ : Type*} {k : ℕ}
    {A B : MvPolynomial τ K} (hAB : (A * B).IsHomogeneous k) (hAB0 : A * B ≠ 0) :
    A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree := by
  classical
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
  have hAsupp : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA0
  have hBsupp : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB0
  obtain ⟨mA, hmA, hminA⟩ := Finset.exists_min_image A.support Finsupp.degree hAsupp
  obtain ⟨mB, hmB, hminB⟩ := Finset.exists_min_image B.support Finsupp.degree hBsupp
  let bA := mA.degree
  let bB := mB.degree
  let A_low : MvPolynomial τ K := MvPolynomial.homogeneousComponent bA A
  let B_low : MvPolynomial τ K := MvPolynomial.homogeneousComponent bB B
  have hA_low0 : A_low ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial τ K ↦ p.coeff mA) h0
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    simp only [bA, ↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hmA (by simpa using hc)
  have hB_low0 : B_low ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial τ K ↦ p.coeff mB) h0
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    simp only [bB, ↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hmB (by simpa using hc)
  have hAB_low_eq : MvPolynomial.homogeneousComponent (bA + bB) (A * B) = A_low * B_low := by
    apply MvPolynomial.ext
    intro s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hpq_eq : pq.1 + pq.2 = s := Finset.mem_antidiagonal.mp hpq
      have hdeg_sum : pq.1.degree + pq.2.degree = bA + bB := by
        rw [← map_add, hpq_eq, hs]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hp : pq.1 ∈ A.support
      · by_cases hq : pq.2 ∈ B.support
        · have h1 : bA ≤ pq.1.degree := hminA pq.1 hp
          have h2 : bB ≤ pq.2.degree := hminB pq.2 hq
          have hp_eq : pq.1.degree = bA := by omega
          have hq_eq : pq.2.degree = bB := by omega
          simp only [hp_eq, hq_eq, ↓reduceIte]
        · have hq0 : B.coeff pq.2 = 0 := MvPolynomial.notMem_support_iff.mp hq
          simp [hq0]
      · have hp0 : A.coeff pq.1 = 0 := MvPolynomial.notMem_support_iff.mp hp
        simp [hp0]
    · symm
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hpq_eq : pq.1 + pq.2 = s := Finset.mem_antidiagonal.mp hpq
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso
        apply hs
        rw [← hpq_eq, map_add, h1, h2]
      · simp
      · simp
      · simp
  have hlow_ne : MvPolynomial.homogeneousComponent (bA + bB) (A * B) ≠ 0 := by
    rw [hAB_low_eq]
    exact mul_ne_zero hA_low0 hB_low0
  have hb_eq_k : bA + bB = k := by
    by_contra hne
    apply hlow_ne
    apply MvPolynomial.ext
    intro s
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hs
    · by_contra hcoeff
      have := (weight_one_eq_degree s).symm.trans (hAB hcoeff)
      omega
    · simp
  have htop_eq_k : A.totalDegree + B.totalDegree = k := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0]
    exact hAB.totalDegree hAB0
  have hbA_le : bA ≤ A.totalDegree := MvPolynomial.le_totalDegree hmA
  have hbB_le : bB ≤ B.totalDegree := MvPolynomial.le_totalDegree hmB
  have hbA_eq : bA = A.totalDegree := by omega
  have hbB_eq : bB = B.totalDegree := by omega
  constructor
  · intro s hs
    rw [weight_one_eq_degree]
    have h1 : bA ≤ s.degree := hminA s (MvPolynomial.mem_support_iff.mpr hs)
    have h2 : s.degree ≤ A.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
    omega
  · intro s hs
    rw [weight_one_eq_degree]
    have h1 : bB ≤ s.degree := hminB s (MvPolynomial.mem_support_iff.mpr hs)
    have h2 : s.degree ≤ B.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
    omega

/-- Homogenizing an irreducible polynomial produces an irreducible homogeneous polynomial. -/
theorem irreducible_homogenize {f : MvPolynomial σ K} (hf : Irreducible f) :
    Irreducible (homogenize f) := by
  constructor
  · intro hu
    exact hf.not_isUnit (by simpa only [dehomogenize_homogenize] using hu.map (dehomogenize K σ))
  · intro A B hAB
    have hne : A * B ≠ 0 := hAB ▸ homogenize_ne_zero hf.ne_zero
    obtain ⟨hA_hom, hB_hom⟩ :=
      isHomogeneous_of_mul_isHomogeneous (hAB ▸ homogenize_isHomogeneous f) hne
    have hdehom : f = dehomogenize K σ A * dehomogenize K σ B := by
      have := congrArg (dehomogenize K σ) hAB
      rwa [dehomogenize_homogenize, map_mul] at this
    rcases hf.isUnit_or_isUnit hdehom with huA | huB
    · left
      have hdeg0 : (dehomogenize K σ A).totalDegree = 0 := by
        rcases huA with ⟨u, hu⟩
        have h1 : (u.val * u.inv).totalDegree = u.val.totalDegree + u.inv.totalDegree :=
          MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹)
        rw [u.val_inv, MvPolynomial.totalDegree_one] at h1
        rw [← hu]
        omega
      obtain ⟨_, hA_eq⟩ := eq_X_none_pow_mul_homogenize_of_isHomogeneous hA_hom
      rw [hdeg0, Nat.sub_zero] at hA_eq
      have hAdeg0 : A.totalDegree = 0 := by
        by_contra hpos
        have hdvd : MvPolynomial.X none ∣ A := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          rw [hA_eq, hr, pow_succ']
          exact ⟨(MvPolynomial.X none) ^ r * homogenize (dehomogenize K σ A), by ring⟩
        exact not_X_none_dvd_homogenize hf.ne_zero (hAB ▸ dvd_mul_of_dvd_left hdvd B)
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAdeg0
      have hc0 : A.coeff 0 ≠ 0 := fun h0 ↦ left_ne_zero_of_mul hne (by rw [hc, h0, map_zero])
      rw [hc]
      exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    · right
      have hdeg0 : (dehomogenize K σ B).totalDegree = 0 := by
        rcases huB with ⟨u, hu⟩
        have h1 : (u.val * u.inv).totalDegree = u.val.totalDegree + u.inv.totalDegree :=
          MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹)
        rw [u.val_inv, MvPolynomial.totalDegree_one] at h1
        rw [← hu]
        omega
      obtain ⟨_, hB_eq⟩ := eq_X_none_pow_mul_homogenize_of_isHomogeneous hB_hom
      rw [hdeg0, Nat.sub_zero] at hB_eq
      have hBdeg0 : B.totalDegree = 0 := by
        by_contra hpos
        have hdvd : MvPolynomial.X none ∣ B := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          rw [hB_eq, hr, pow_succ']
          exact ⟨(MvPolynomial.X none) ^ r * homogenize (dehomogenize K σ B), by ring⟩
        exact not_X_none_dvd_homogenize hf.ne_zero (hAB ▸ dvd_mul_of_dvd_right hdvd A)
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hBdeg0
      have hc0 : B.coeff 0 ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hne (by rw [hc, h0, map_zero])
      rw [hc]
      exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- Ideal-radical homogenization: if `h ∈ √(a, b)`, then
`X none * homogenize h ∈ √(homogenize a, homogenize b)`. -/
theorem X_none_mul_homogenize_mem_radical {a b h : MvPolynomial σ K}
    (hh : h ∈ (Ideal.span ({a, b} : Set (MvPolynomial σ K))).radical) :
    MvPolynomial.X none * homogenize h ∈
      (Ideal.span ({homogenize a, homogenize b} : Set (MvPolynomial (Option σ) K))).radical := by
  rcases hh with ⟨e, he⟩
  rw [Ideal.mem_span_pair] at he
  rcases he with ⟨u, v, huv⟩
  let M : ℕ := max ((u * a).totalDegree) ((v * b).totalDegree)
  have hua_le : (u * a).totalDegree ≤ M := le_max_left _ _
  have hvb_le : (v * b).totalDegree ≤ M := le_max_right _ _
  have hhe_le : (h ^ e).totalDegree ≤ M := by
    rw [← huv]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hua_le hvb_le)
  have hhom_lhs :
      ((MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (h ^ e).totalDegree) *
        homogenize (h ^ e)).IsHomogeneous M := by
    have h1 : ((MvPolynomial.X none : MvPolynomial (Option σ) K) ^
        (M - (h ^ e).totalDegree)).IsHomogeneous (M - (h ^ e).totalDegree) := by
      simpa using (MvPolynomial.isHomogeneous_X K (none : Option σ)).pow (M - (h ^ e).totalDegree)
    have h2 := h1.mul (homogenize_isHomogeneous (h ^ e))
    rwa [Nat.sub_add_cancel hhe_le] at h2
  have hhom_ua :
      ((MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (u * a).totalDegree) *
        homogenize (u * a)).IsHomogeneous M := by
    have h1 : ((MvPolynomial.X none : MvPolynomial (Option σ) K) ^
        (M - (u * a).totalDegree)).IsHomogeneous (M - (u * a).totalDegree) := by
      simpa using (MvPolynomial.isHomogeneous_X K (none : Option σ)).pow (M - (u * a).totalDegree)
    have h2 := h1.mul (homogenize_isHomogeneous (u * a))
    rwa [Nat.sub_add_cancel hua_le] at h2
  have hhom_vb :
      ((MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (v * b).totalDegree) *
        homogenize (v * b)).IsHomogeneous M := by
    have h1 : ((MvPolynomial.X none : MvPolynomial (Option σ) K) ^
        (M - (v * b).totalDegree)).IsHomogeneous (M - (v * b).totalDegree) := by
      simpa using (MvPolynomial.isHomogeneous_X K (none : Option σ)).pow (M - (v * b).totalDegree)
    have h2 := h1.mul (homogenize_isHomogeneous (v * b))
    rwa [Nat.sub_add_cancel hvb_le] at h2
  have hhom_eq :
      (MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (h ^ e).totalDegree) *
        homogenize (h ^ e) =
      (MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (u * a).totalDegree) *
        homogenize (u * a) +
      (MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (v * b).totalDegree) *
        homogenize (v * b) := by
    refine eq_of_isHomogeneous_of_dehomogenize_eq hhom_lhs (hhom_ua.add hhom_vb) ?_
    simp [map_add, map_mul, map_pow, huv]
  have hmem_span :
      (MvPolynomial.X none : MvPolynomial (Option σ) K) ^ (M - (h ^ e).totalDegree) *
        (homogenize h) ^ e ∈
      Ideal.span ({homogenize a, homogenize b} : Set (MvPolynomial (Option σ) K)) := by
    rw [← homogenize_pow, hhom_eq, homogenize_mul, homogenize_mul, Ideal.mem_span_pair]
    refine ⟨(MvPolynomial.X none) ^ (M - (u * a).totalDegree) * homogenize u,
      (MvPolynomial.X none) ^ (M - (v * b).totalDegree) * homogenize v, ?_⟩
    ring
  let r := max (M - (h ^ e).totalDegree) e
  refine ⟨r, ?_⟩
  have hpow_eq : (MvPolynomial.X none * homogenize h) ^ r =
      ((MvPolynomial.X none) ^ (r - (M - (h ^ e).totalDegree)) * (homogenize h) ^ (r - e)) *
      ((MvPolynomial.X none) ^ (M - (h ^ e).totalDegree) * (homogenize h) ^ e) := by
    rw [mul_pow]
    have h1 : r - (M - (h ^ e).totalDegree) + (M - (h ^ e).totalDegree) = r :=
      Nat.sub_add_cancel (le_max_left _ _)
    have h2 : r - e + e = r := Nat.sub_add_cancel (le_max_right _ _)
    calc
      (MvPolynomial.X none : MvPolynomial (Option σ) K) ^ r * (homogenize h) ^ r
        = (MvPolynomial.X none) ^ (r - (M - (h ^ e).totalDegree) + (M - (h ^ e).totalDegree)) *
            (homogenize h) ^ (r - e + e) := by rw [h1, h2]
      _ = ((MvPolynomial.X none) ^ (r - (M - (h ^ e).totalDegree)) * (homogenize h) ^ (r - e)) *
            ((MvPolynomial.X none) ^ (M - (h ^ e).totalDegree) * (homogenize h) ^ e) := by
          rw [pow_add, pow_add]; ring
  rw [hpow_eq]
  exact Ideal.mul_mem_left _ _ hmem_span

end HomogenizationAPI

/-! ### High-Degree EK Configurations and Depth-4 $\Sigma^3 \Pi \Sigma \Pi^d$ Circuits -/

/-- A high-degree `(d, z, R)`-Edelstein-Kelly configuration in a graded `K`-algebra `R` with
grading `𝒜`. -/
def IsHighDegreeEK {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (d : ℕ) (z : R) (A B C : Finset R) : Prop :=
  let all : Set R := (A : Set R) ∪ (B : Set R) ∪ (C : Set R)
  z ∈ 𝒜 1 ∧ z ≠ 0 ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
  z ∉ all ∧
  (∀ F ∈ all, Irreducible F ∧ ∃ k ≤ d, F ∈ 𝒜 k) ∧
  (∀ F ∈ insert z all, ∀ G ∈ insert z all, F ≠ G → ¬ Associated F G) ∧
  (∀ a ∈ A, ∀ b ∈ B, z * (∏ c ∈ C, c) ∈ (Ideal.span ({a, b} : Set R)).radical) ∧
  (∀ a ∈ A, ∀ c ∈ C, z * (∏ b ∈ B, b) ∈ (Ideal.span ({a, c} : Set R)).radical) ∧
  (∀ b ∈ B, ∀ c ∈ C, z * (∏ a ∈ A, a) ∈ (Ideal.span ({b, c} : Set R)).radical)

/-- A depth-4 $\Sigma^3 \Pi \Sigma \Pi^d$ arithmetic circuit computing
`T = ∑_{i=1}^3 ∏_j P_{ij}` where every bottom polynomial `P_{ij}` has total degree at most `d`. -/
@[ext]
structure Sigma3PiSigmaPiD (K : Type*) [Field K] (N d : ℕ) where
  /-- Number of multiplicative factors feeding into each of the three top product gates. -/
  fanin : Fin 3 → ℕ
  /-- The bottom $\Sigma\Pi^d$ polynomials `P_{ij}` for each gate `i` and index `j`. -/
  gate : ∀ i : Fin 3, Fin (fanin i) → MvPolynomial (Fin N) K
  /-- Every bottom polynomial has total degree at most `d`. -/
  degree_le : ∀ (i : Fin 3) (j : Fin (fanin i)), (gate i j).totalDegree ≤ d

namespace Sigma3PiSigmaPiD

variable {K : Type*} [Field K] {N d : ℕ}

/-- The `i`-th product gate `T_i = ∏_j P_{ij}`. -/
noncomputable def prodGate (T : Sigma3PiSigmaPiD K N d) (i : Fin 3) :
    MvPolynomial (Fin N) K :=
  ∏ j : Fin (T.fanin i), T.gate i j

/-- The polynomial `T = T_0 + T_1 + T_2` computed by the circuit. -/
noncomputable def evalPoly (T : Sigma3PiSigmaPiD K N d) : MvPolynomial (Fin N) K :=
  T.prodGate 0 + T.prodGate 1 + T.prodGate 2

/-- A $\Sigma^3\Pi\Sigma\Pi^d$ circuit is simple if its three product gates share no common
irreducible factor. -/
def IsSimple (T : Sigma3PiSigmaPiD K N d) : Prop :=
  ∀ q : MvPolynomial (Fin N) K, Irreducible q →
    ¬ (q ∣ T.prodGate 0 ∧ q ∣ T.prodGate 1 ∧ q ∣ T.prodGate 2)

/-- A $\Sigma^3\Pi\Sigma\Pi^d$ circuit is minimal if no nonempty proper subset of its three
product gates sums to zero. -/
def IsMinimal (T : Sigma3PiSigmaPiD K N d) : Prop :=
  ∀ J : Finset (Fin 3), J.Nonempty → J ≠ Finset.univ → ∑ i ∈ J, T.prodGate i ≠ 0

/-- The `K`-linear span of all bottom polynomials `{P_{ij}}` of the circuit. -/
noncomputable def gateSpan (T : Sigma3PiSigmaPiD K N d) : Submodule K (MvPolynomial (Fin N) K) :=
  Submodule.span K { p | ∃ (i : Fin 3) (j : Fin (T.fanin i)), T.gate i j = p }

/-- The rank of a $\Sigma^3\Pi\Sigma\Pi^d$ circuit is the dimension of the linear span of all
its bottom polynomials `P_{ij}`. -/
noncomputable def circuitRank (T : Sigma3PiSigmaPiD K N d) : ℕ :=
  Module.finrank K T.gateSpan

/-- The homogenized canonical irreducible factors of the `i`-th gate's bottom polynomials. -/
noncomputable def gateFactors (T : Sigma3PiSigmaPiD K N d) (i : Fin 3) :
    Finset (MvPolynomial (Option (Fin N)) K) :=
  let _ := Classical.decEq (Associates (MvPolynomial (Fin N) K))
  let _ := Classical.decEq (MvPolynomial (Option (Fin N)) K)
  ((Finset.univ : Finset (Fin (T.fanin i))).biUnion fun j ↦
    (Associates.factors' (T.gate i j)).toFinset).image fun p ↦
      homogenize (Quotient.out p.1)

end Sigma3PiSigmaPiD

/-! ### Reduction from $\Sigma^3 \Pi \Sigma \Pi^d$ Identities to High-Degree EK Configurations -/

section DepthFourReduction

variable {K : Type*} [Field K] {N d : ℕ}

private theorem mem_gateFactors_iff (T : Sigma3PiSigmaPiD K N d) (i : Fin 3)
    (F : MvPolynomial (Option (Fin N)) K) :
    F ∈ T.gateFactors i ↔
      ∃ (j : Fin (T.fanin i)) (q : {p : Associates (MvPolynomial (Fin N) K) // Irreducible p}),
        q ∈ Associates.factors' (T.gate i j) ∧ homogenize (Quotient.out q.1) = F := by
  classical
  rw [Sigma3PiSigmaPiD.gateFactors]
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset]
  constructor
  · rintro ⟨q, ⟨j, hj⟩, rfl⟩
    exact ⟨j, q, hj, rfl⟩
  · rintro ⟨j, q, hj, rfl⟩
    exact ⟨q, ⟨j, hj⟩, rfl⟩

private theorem mem_factors'_iff_dvd {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a p : R} (ha : a ≠ 0) (hp : Irreducible p) :
    (⟨Associates.mk p, Associates.irreducible_mk.mpr hp⟩ : {q : Associates R // Irreducible q}) ∈
      Associates.factors' a ↔ p ∣ a := by
  constructor
  · intro hmem
    have h1 : Associates.mk p ∈ (Associates.factors' a).map Subtype.val :=
      Multiset.mem_map.mpr ⟨_, hmem, rfl⟩
    rw [Associates.map_subtype_coe_factors', Multiset.mem_map] at h1
    rcases h1 with ⟨q, hq, hqp⟩
    have hass : Associated q p := Associates.mk_eq_mk_iff_associated.mp hqp
    exact hass.symm.dvd.trans ((Multiset.dvd_prod hq).trans
      (UniqueFactorizationMonoid.factors_prod ha).dvd)
  · intro hdvd
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hdvd' : p ∣ (UniqueFactorizationMonoid.factors a).prod :=
      hdvd.trans (UniqueFactorizationMonoid.factors_prod ha).symm.dvd
    obtain ⟨q, hq, hpq⟩ := hprime.exists_mem_multiset_dvd hdvd'
    have hqirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
    have hass : Associated p q := hp.associated_of_dvd hqirr hpq
    have hmk : Associates.mk q = Associates.mk p :=
      Associates.mk_eq_mk_iff_associated.mpr hass.symm
    rw [Associates.factors']
    refine Multiset.mem_pmap.mpr ⟨q, hq, ?_⟩
    exact Subtype.ext hmk

private theorem prodGate_ne_zero_of_isMinimal {T : Sigma3PiSigmaPiD K N d} (hmin : T.IsMinimal)
    (i : Fin 3) : T.prodGate i ≠ 0 := by
  have h := hmin {i} (Finset.singleton_nonempty i) (by
    intro heq
    have hcard := congrArg Finset.card heq
    simp at hcard)
  simpa using h

private theorem gate_ne_zero_of_isMinimal {T : Sigma3PiSigmaPiD K N d} (hmin : T.IsMinimal)
    (i : Fin 3) (j : Fin (T.fanin i)) : T.gate i j ≠ 0 := by
  intro h0
  apply prodGate_ne_zero_of_isMinimal hmin i
  exact Finset.prod_eq_zero (Finset.mem_univ j) h0

private theorem irreducible_quotient_out {R : Type*} [CommRing R]
    (q : {p : Associates R // Irreducible p}) : Irreducible (Quotient.out q.1) := by
  have hmk : Associates.mk (Quotient.out q.1) = q.1 := Quotient.out_eq q.1
  exact Associates.irreducible_mk.mp (hmk.symm ▸ q.2)

private theorem quotient_out_dvd_of_mem_factors' {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a : R} (ha : a ≠ 0)
    {q : {p : Associates R // Irreducible p}} (hq : q ∈ Associates.factors' a) :
    Quotient.out q.1 ∣ a := by
  have hirr : Irreducible (Quotient.out q.1) := irreducible_quotient_out q
  have hmk : (⟨Associates.mk (Quotient.out q.1), Associates.irreducible_mk.mpr hirr⟩ :
      {p : Associates R // Irreducible p}) = q := Subtype.ext (Quotient.out_eq q.1)
  exact (mem_factors'_iff_dvd ha hirr).mp (hmk.symm ▸ hq)

private theorem prod_gateFactors_mem_radical {T : Sigma3PiSigmaPiD K N d}
    (hmin : T.IsMinimal) (hzero : T.evalPoly = 0)
    {i₁ i₂ i₃ : Fin 3} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a b : MvPolynomial (Option (Fin N)) K}
    (ha : a ∈ T.gateFactors i₁) (hb : b ∈ T.gateFactors i₂) :
    MvPolynomial.X none * (∏ c ∈ T.gateFactors i₃, c) ∈
      (Ideal.span ({a, b} : Set (MvPolynomial (Option (Fin N)) K))).radical := by
  classical
  rcases (mem_gateFactors_iff T i₁ a).mp ha with ⟨j₁, q₁, hq₁, rfl⟩
  rcases (mem_gateFactors_iff T i₂ b).mp hb with ⟨j₂, q₂, hq₂, rfl⟩
  let a' := Quotient.out q₁.1
  let b' := Quotient.out q₂.1
  have ha'_dvd : a' ∣ T.prodGate i₁ :=
    (quotient_out_dvd_of_mem_factors' (gate_ne_zero_of_isMinimal hmin i₁ j₁) hq₁).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₁))
  have hb'_dvd : b' ∣ T.prodGate i₂ :=
    (quotient_out_dvd_of_mem_factors' (gate_ne_zero_of_isMinimal hmin i₂ j₂) hq₂).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₂))
  have hsum3 : T.prodGate i₁ + T.prodGate i₂ + T.prodGate i₃ = 0 := by
    have huniv : ({i₁, i₂, i₃} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      rfl
    have hsum : ∑ i : Fin 3, T.prodGate i = T.prodGate i₁ + T.prodGate i₂ + T.prodGate i₃ := by
      rw [← huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton, add_assoc]
    have hsum0 : ∑ i : Fin 3, T.prodGate i = 0 := by
      rw [Fin.sum_univ_three]
      exact hzero
    exact hsum.symm.trans hsum0
  have hT3_mem : T.prodGate i₃ ∈ Ideal.span ({a', b'} : Set (MvPolynomial (Fin N) K)) := by
    rcases ha'_dvd with ⟨u, hu⟩
    rcases hb'_dvd with ⟨v, hv⟩
    rw [Ideal.mem_span_pair]
    refine ⟨-u, -v, ?_⟩
    linear_combination -hsum3 + hu + hv
  have hprod_hom : ∏ c ∈ T.gateFactors i₃, c = homogenize (∏ c ∈ T.gateFactors i₃,
      dehomogenize K (Fin N) c) := by
    have h1 : ∀ s : Finset (MvPolynomial (Option (Fin N)) K),
        (∀ c ∈ s, homogenize (dehomogenize K (Fin N) c) = c) →
        ∏ c ∈ s, c = homogenize (∏ c ∈ s, dehomogenize K (Fin N) c) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.prod_empty, Finset.prod_empty]
        have h1' : (1 : MvPolynomial (Fin N) K) = MvPolynomial.C 1 := rfl
        rw [h1', homogenize_C]
        rfl
      | @insert x t hx ih =>
        intro hs
        rw [Finset.prod_insert hx, Finset.prod_insert hx, homogenize_mul,
          hs x (Finset.mem_insert_self x t),
          ih fun c hc ↦ hs c (Finset.mem_insert_of_mem hc)]
    refine h1 (T.gateFactors i₃) fun c hc ↦ ?_
    rcases (mem_gateFactors_iff T i₃ c).mp hc with ⟨_, _, _, rfl⟩
    rw [dehomogenize_homogenize]
  let P₃ : MvPolynomial (Fin N) K := ∏ c ∈ T.gateFactors i₃, dehomogenize K (Fin N) c
  have hP₃_rad : P₃ ∈ (Ideal.span ({a', b'} : Set (MvPolynomial (Fin N) K))).radical := by
    have hdvd_pow : ∃ e : ℕ, T.prodGate i₃ ∣ P₃ ^ e := by
      have hT30 : T.prodGate i₃ ≠ 0 := prodGate_ne_zero_of_isMinimal hmin i₃
      have hfac : ∀ q ∈ UniqueFactorizationMonoid.factors (T.prodGate i₃), q ∣ P₃ := by
        intro q hq
        have hqirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
        have hqprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqirr
        have hqdvd : q ∣ ∏ j : Fin (T.fanin i₃), T.gate i₃ j :=
          (Multiset.dvd_prod hq).trans (UniqueFactorizationMonoid.factors_prod hT30).dvd
        obtain ⟨j, _, hqgate⟩ := hqprime.exists_mem_finset_dvd hqdvd
        let qA : {p : Associates (MvPolynomial (Fin N) K) // Irreducible p} :=
          ⟨Associates.mk q, Associates.irreducible_mk.mpr hqirr⟩
        have hqA_mem : qA ∈ Associates.factors' (T.gate i₃ j) :=
          (mem_factors'_iff_dvd (gate_ne_zero_of_isMinimal hmin i₃ j) hqirr).mpr hqgate
        have hc_mem : homogenize (Quotient.out qA.1) ∈ T.gateFactors i₃ :=
          (mem_gateFactors_iff T i₃ _).mpr ⟨j, qA, hqA_mem, rfl⟩
        have hass : Associated q (Quotient.out qA.1) :=
          Associates.mk_eq_mk_iff_associated.mp (Quotient.out_eq qA.1).symm
        have hdehom_c : dehomogenize K (Fin N) (homogenize (Quotient.out qA.1)) =
            Quotient.out qA.1 := dehomogenize_homogenize _
        exact hass.dvd.trans (hdehom_c ▸ Finset.dvd_prod_of_mem _ hc_mem)
      refine ⟨(UniqueFactorizationMonoid.factors (T.prodGate i₃)).card, ?_⟩
      have hprod_dvd : (UniqueFactorizationMonoid.factors (T.prodGate i₃)).prod ∣
          P₃ ^ (UniqueFactorizationMonoid.factors (T.prodGate i₃)).card := by
        have hgen : ∀ s : Multiset (MvPolynomial (Fin N) K),
            (∀ q ∈ s, q ∣ P₃) → s.prod ∣ P₃ ^ s.card := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons q s ih =>
            intro hs
            rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
            exact mul_dvd_mul (hs q (Multiset.mem_cons_self q s))
              (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
        exact hgen _ hfac
      exact (UniqueFactorizationMonoid.factors_prod hT30).symm.dvd.trans hprod_dvd
    rcases hdvd_pow with ⟨e, k, hk⟩
    refine ⟨e, ?_⟩
    rw [hk]
    exact Ideal.mul_mem_right k _ hT3_mem
  rw [hprod_hom]
  exact X_none_mul_homogenize_mem_radical hP₃_rad

/-- Every simple minimal $\Sigma^3 \Pi \Sigma \Pi^d$ arithmetic circuit computing zero produces a
high-degree `(d, X none, K[z, x₁, ..., x_N])`-Edelstein-Kelly configuration on its three sets of
homogenized irreducible gate factors. -/
theorem tspsps_is_highDegreeEK (T : Sigma3PiSigmaPiD K N d)
    (hsimp : T.IsSimple) (hmin : T.IsMinimal) (hzero : T.evalPoly = 0) :
    IsHighDegreeEK (MvPolynomial.homogeneousSubmodule (Option (Fin N)) K) d
      (MvPolynomial.X none) (T.gateFactors 0) (T.gateFactors 1) (T.gateFactors 2) := by
  classical
  have hXnone_hom : (MvPolynomial.X none : MvPolynomial (Option (Fin N)) K) ∈
      MvPolynomial.homogeneousSubmodule (Option (Fin N)) K 1 :=
    MvPolynomial.isHomogeneous_X K none
  have hXnone_ne : (MvPolynomial.X none : MvPolynomial (Option (Fin N)) K) ≠ 0 :=
    MvPolynomial.X_ne_zero none
  have hnonass_diff : ∀ {i₁ i₂ : Fin 3}, i₁ ≠ i₂ →
      ∀ F ∈ T.gateFactors i₁, ∀ G ∈ T.gateFactors i₂, ¬ Associated F G := by
    intro i₁ i₂ hne F hF G hG hass
    rcases (mem_gateFactors_iff T i₁ F).mp hF with ⟨j₁, q₁, hq₁, rfl⟩
    rcases (mem_gateFactors_iff T i₂ G).mp hG with ⟨j₂, q₂, hq₂, rfl⟩
    have hass' : Associated (Quotient.out q₁.1) (Quotient.out q₂.1) :=
      associated_homogenize_iff.mp hass
    have hq₁_irr : Irreducible (Quotient.out q₁.1) := irreducible_quotient_out q₁
    have h1 : Quotient.out q₁.1 ∣ T.prodGate i₁ :=
      (quotient_out_dvd_of_mem_factors' (gate_ne_zero_of_isMinimal hmin i₁ j₁) hq₁).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₁))
    have h2 : Quotient.out q₁.1 ∣ T.prodGate i₂ :=
      hass'.dvd.trans
        ((quotient_out_dvd_of_mem_factors' (gate_ne_zero_of_isMinimal hmin i₂ j₂) hq₂).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₂)))
    have h3 : ∀ i : Fin 3, Quotient.out q₁.1 ∣ T.prodGate i := by
      intro i
      by_cases hi1 : i = i₁
      · exact hi1 ▸ h1
      by_cases hi2 : i = i₂
      · exact hi2 ▸ h2
      have huniv : ({i₁, i₂, i} : Finset (Fin 3)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hi1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hi2]), Finset.card_singleton]
        rfl
      have hsum : T.prodGate i₁ + T.prodGate i₂ + T.prodGate i = 0 := by
        have hsum1 : ∑ k : Fin 3, T.prodGate k = T.prodGate i₁ + T.prodGate i₂ + T.prodGate i := by
          rw [← huniv, Finset.sum_insert (by simp [hne, Ne.symm hi1]),
            Finset.sum_insert (by simp [Ne.symm hi2]), Finset.sum_singleton, add_assoc]
        have hsum0 : ∑ k : Fin 3, T.prodGate k = 0 := by
          rw [Fin.sum_univ_three]
          exact hzero
        exact hsum1.symm.trans hsum0
      have hneg : T.prodGate i = -(T.prodGate i₁ + T.prodGate i₂) := by linear_combination hsum
      rw [hneg]
      exact (dvd_add h1 h2).neg_right
    exact hsimp (Quotient.out q₁.1) hq₁_irr ⟨h3 0, h3 1, h3 2⟩
  have hnonass_same : ∀ (i : Fin 3), ∀ F ∈ T.gateFactors i, ∀ G ∈ T.gateFactors i,
      F ≠ G → ¬ Associated F G := by
    intro i F hF G hG hne hass
    rcases (mem_gateFactors_iff T i F).mp hF with ⟨_, q₁, _, rfl⟩
    rcases (mem_gateFactors_iff T i G).mp hG with ⟨_, q₂, _, rfl⟩
    have hass' : Associated (Quotient.out q₁.1) (Quotient.out q₂.1) :=
      associated_homogenize_iff.mp hass
    have hqeq : q₁.1 = q₂.1 := by
      rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1]
      exact Associates.mk_eq_mk_iff_associated.mpr hass'
    exact hne (by rw [hqeq])
  have hdisj : ∀ {i₁ i₂ : Fin 3}, i₁ ≠ i₂ → Disjoint (T.gateFactors i₁) (T.gateFactors i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    exact hnonass_diff hne F hF1 F hF2 Associated.rfl
  have hnot_ass_z : ∀ (i : Fin 3), ∀ F ∈ T.gateFactors i,
      ¬ Associated (MvPolynomial.X none) F := by
    intro i F hF hass
    rcases (mem_gateFactors_iff T i F).mp hF with ⟨_, q, _, rfl⟩
    exact not_X_none_dvd_homogenize (irreducible_quotient_out q).ne_zero hass.dvd
  have hmem_info : ∀ (i : Fin 3), ∀ F ∈ T.gateFactors i,
      Irreducible F ∧ ∃ k ≤ d, F ∈ MvPolynomial.homogeneousSubmodule (Option (Fin N)) K k := by
    intro i F hF
    rcases (mem_gateFactors_iff T i F).mp hF with ⟨j, q, hq, rfl⟩
    have hqirr : Irreducible (Quotient.out q.1) := irreducible_quotient_out q
    have hqdvd : Quotient.out q.1 ∣ T.gate i j :=
      quotient_out_dvd_of_mem_factors' (gate_ne_zero_of_isMinimal hmin i j) hq
    have hdeg_le : (Quotient.out q.1).totalDegree ≤ d := by
      rcases hqdvd with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h0 ↦
        gate_ne_zero_of_isMinimal hmin i j (by rw [hr, h0, mul_zero])
      have htot := MvPolynomial.totalDegree_mul_of_isDomain hqirr.ne_zero hr0
      have hle := T.degree_le i j
      rw [hr, htot] at hle
      omega
    exact ⟨irreducible_homogenize hqirr, (Quotient.out q.1).totalDegree, hdeg_le,
      homogenize_isHomogeneous _⟩
  refine ⟨hXnone_hom, hXnone_ne,
    hdisj (by decide), hdisj (by decide), hdisj (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    rcases hz with (hz | hz) | hz
    · exact hnot_ass_z 0 _ hz Associated.rfl
    · exact hnot_ass_z 1 _ hz Associated.rfl
    · exact hnot_ass_z 2 _ hz Associated.rfl
  · intro F hF
    rcases hF with (hF | hF) | hF
    · exact hmem_info 0 F hF
    · exact hmem_info 1 F hF
    · exact hmem_info 2 F hF
  · intro F hF G hG hne
    rcases hF with rfl | ((hF | hF) | hF) <;> rcases hG with rfl | ((hG | hG) | hG)
    · exact (hne rfl).elim
    · exact hnot_ass_z 0 G hG
    · exact hnot_ass_z 1 G hG
    · exact hnot_ass_z 2 G hG
    · exact fun hass ↦ hnot_ass_z 0 F hF hass.symm
    · exact hnonass_same 0 F hF G hG hne
    · exact hnonass_diff (by decide) F hF G hG
    · exact hnonass_diff (by decide) F hF G hG
    · exact fun hass ↦ hnot_ass_z 1 F hF hass.symm
    · exact hnonass_diff (by decide) F hF G hG
    · exact hnonass_same 1 F hF G hG hne
    · exact hnonass_diff (by decide) F hF G hG
    · exact fun hass ↦ hnot_ass_z 2 F hF hass.symm
    · exact hnonass_diff (by decide) F hF G hG
    · exact hnonass_diff (by decide) F hF G hG
    · exact hnonass_same 2 F hF G hG hne
  · intro a ha b hb
    exact prod_gateFactors_mem_radical hmin hzero (by decide) (by decide) (by decide) ha hb
  · intro a ha c hc
    exact prod_gateFactors_mem_radical hmin hzero (by decide) (by decide) (by decide) ha hc
  · intro b hb c hc
    exact prod_gateFactors_mem_radical hmin hzero (by decide) (by decide) (by decide) hb hc

/-- Sharp combinatorial circuit-rank bound in terms of the rank `λ` of the span of all homogenized
irreducible gate factors: `T.circuitRank ≤ Nat.choose (λ + d) d`. -/
theorem circuitRank_le_choose_ekRank (T : Sigma3PiSigmaPiD K N d) :
    let W : Submodule K (MvPolynomial (Option (Fin N)) K) :=
      Submodule.span K
        ((T.gateFactors 0 : Set _) ∪ (T.gateFactors 1 : Set _) ∪ (T.gateFactors 2 : Set _))
    T.circuitRank ≤ Nat.choose (Module.finrank K W + d) d := by
  classical
  intro W
  have hWfin : Module.Finite K W := by
    refine Module.Finite.span_of_finite K ?_
    exact ((T.gateFactors 0).finite_toSet.union (T.gateFactors 1).finite_toSet).union
      (T.gateFactors 2).finite_toSet
  let r : ℕ := Module.finrank K W
  let b := Module.finBasis K W
  let basisProd : Sym (Option (Fin r)) d → MvPolynomial (Option (Fin N)) K := fun s ↦
    (s.1.map (Option.elim' (1 : MvPolynomial (Option (Fin N)) K) (fun t ↦ (b t).1))).prod
  let Mspan : Submodule K (MvPolynomial (Option (Fin N)) K) :=
    Submodule.span K (Set.range basisProd)
  have hprod_in_Mspan : ∀ (m : ℕ), m ≤ d → ∀ (f : Fin m → MvPolynomial (Option (Fin N)) K),
      (∀ t : Fin m, f t ∈ W) → (∏ t : Fin m, f t) ∈ Mspan := by
    intro m hm f hf
    have hcoeff : ∀ t : Fin m, ∃ c : Fin r → K, f t = ∑ k : Fin r, c k • (b k).1 := by
      intro t
      refine ⟨fun k ↦ b.repr ⟨f t, hf t⟩ k, ?_⟩
      have h1 := congrArg Subtype.val (b.sum_repr ⟨f t, hf t⟩)
      change (⟨f t, hf t⟩ : W).1 = _
      rw [← h1, Submodule.coe_sum]
      rfl
    choose c hc using hcoeff
    have hexpand : ∏ t : Fin m, f t =
        ∑ φ : Fin m → Fin r, (∏ t : Fin m, c t (φ t)) • (∏ t : Fin m, (b (φ t)).1) := by
      calc
        ∏ t : Fin m, f t = ∏ t : Fin m, ∑ k : Fin r, c t k • (b k).1 :=
          Finset.prod_congr rfl fun t _ ↦ hc t
        _ = ∑ φ ∈ Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin r))),
              ∏ t : Fin m, c t (φ t) • (b (φ t)).1 :=
            Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset (Fin r)))
              (fun t k ↦ c t k • (b k).1)
        _ = ∑ φ : Fin m → Fin r,
              (∏ t : Fin m, c t (φ t)) • (∏ t : Fin m, (b (φ t)).1) := by
            have huniv : Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin r))) =
                Finset.univ := by ext φ; simp
            rw [huniv]
            refine Finset.sum_congr rfl fun φ _ ↦ ?_
            simp_rw [Algebra.smul_def]
            rw [Finset.prod_mul_distrib, map_prod]
    rw [hexpand]
    refine Mspan.sum_mem fun φ _ ↦ Mspan.smul_mem _ ?_
    let sList : Multiset (Option (Fin r)) :=
      ((Finset.univ : Finset (Fin m)).val.map fun t ↦ some (φ t)) +
        Multiset.replicate (d - m) none
    have hsCard : Multiset.card sList = d := by
      simp [sList, hm]
    let s : Sym (Option (Fin r)) d := ⟨sList, hsCard⟩
    have hbp : basisProd s = ∏ t : Fin m, (b (φ t) : MvPolynomial (Option (Fin N)) K) := by
      dsimp only [basisProd, s, sList]
      rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Option.elim'_none,
        Multiset.prod_replicate, one_pow, mul_one, Multiset.map_map]
      rfl
    rw [← hbp]
    exact Submodule.subset_span (Set.mem_range.mpr ⟨s, rfl⟩)
  have hhom_mem : ∀ (i : Fin 3) (j : Fin (T.fanin i)), homogenize (T.gate i j) ∈ Mspan := by
    intro i j
    by_cases h0 : T.gate i j = 0
    · rw [h0, homogenize_zero]
      exact Mspan.zero_mem
    · have hass := UniqueFactorizationMonoid.factors_prod h0
      rcases hass with ⟨u, hu⟩
      have huC : ∃ c : K, u.val = MvPolynomial.C c := by
        have hdeg0 : u.val.totalDegree = 0 := by
          have h1 : (u.val * u.inv).totalDegree = u.val.totalDegree + u.inv.totalDegree :=
            MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero (Units.ne_zero u⁻¹)
          rw [u.val_inv, MvPolynomial.totalDegree_one] at h1
          omega
        exact ⟨u.val.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0⟩
      rcases huC with ⟨cu, hcu⟩
      let facList := (UniqueFactorizationMonoid.factors (T.gate i j)).toList
      have hfac_prod : facList.prod = (UniqueFactorizationMonoid.factors (T.gate i j)).prod :=
        Multiset.prod_toList _
      have hfac_len : facList.length ≤ d := by
        have hdeg_ge : ∀ s : Multiset (MvPolynomial (Fin N) K),
            (∀ q ∈ s, Irreducible q) → s.card ≤ s.prod.totalDegree := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons q s ih =>
            intro hs
            rw [Multiset.card_cons, Multiset.prod_cons]
            have hq := hs q (Multiset.mem_cons_self q s)
            have hs' := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
            have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0' ↦ (hs' 0 h0').ne_zero rfl
            rw [MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hs0]
            have hq_pos : 1 ≤ q.totalDegree := by
              by_contra hlt
              have h0q : q.totalDegree = 0 := by omega
              have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0q
              have hc0 : q.coeff 0 ≠ 0 := fun hz ↦ hq.ne_zero (by rw [hc, hz, map_zero])
              exact hq.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
            have ihs := ih hs'
            omega
        have h1 := hdeg_ge (UniqueFactorizationMonoid.factors (T.gate i j))
          fun q hq ↦ UniqueFactorizationMonoid.irreducible_of_factor q hq
        have hdeg_eq : (T.gate i j).totalDegree =
            (UniqueFactorizationMonoid.factors (T.gate i j)).prod.totalDegree := by
          have hprod0 : (UniqueFactorizationMonoid.factors (T.gate i j)).prod ≠ 0 :=
            Multiset.prod_ne_zero fun h0' ↦
              (UniqueFactorizationMonoid.irreducible_of_factor 0 h0').ne_zero rfl
          conv_lhs => rw [← hu]
          rw [MvPolynomial.totalDegree_mul_of_isDomain hprod0 u.ne_zero, hcu,
            MvPolynomial.totalDegree_C, add_zero]
        have hlen_eq : facList.length = (UniqueFactorizationMonoid.factors (T.gate i j)).card :=
          Multiset.length_toList _
        have hle := T.degree_le i j
        omega
      have hfactor_in_W : ∀ t : Fin facList.length, homogenize (facList.get t) ∈ W := by
        intro t
        have hmem_fac : facList.get t ∈ UniqueFactorizationMonoid.factors (T.gate i j) := by
          rw [← Multiset.mem_toList]
          exact List.get_mem _ _
        have hqirr : Irreducible (facList.get t) :=
          UniqueFactorizationMonoid.irreducible_of_factor _ hmem_fac
        let qA : {p : Associates (MvPolynomial (Fin N) K) // Irreducible p} :=
          ⟨Associates.mk (facList.get t), Associates.irreducible_mk.mpr hqirr⟩
        have hqA_mem : qA ∈ Associates.factors' (T.gate i j) := by
          rw [Associates.factors']
          exact Multiset.mem_pmap.mpr ⟨facList.get t, hmem_fac, rfl⟩
        have hrep_mem : homogenize (Quotient.out qA.1) ∈ T.gateFactors i :=
          (mem_gateFactors_iff T i _).mpr ⟨j, qA, hqA_mem, rfl⟩
        have hrep_W : homogenize (Quotient.out qA.1) ∈ W := by
          refine Submodule.subset_span ?_
          fin_cases i
          · exact Or.inl (Or.inl hrep_mem)
          · exact Or.inl (Or.inr hrep_mem)
          · exact Or.inr hrep_mem
        have hass : Associated (Quotient.out qA.1) (facList.get t) :=
          Associates.mk_eq_mk_iff_associated.mp (Quotient.out_eq qA.1)
        rcases hass with ⟨v, hv⟩
        have hvC : ∃ cv : K, v.val = MvPolynomial.C cv := by
          have hdeg0 : v.val.totalDegree = 0 := by
            have h1 : (v.val * v.inv).totalDegree = v.val.totalDegree + v.inv.totalDegree :=
              MvPolynomial.totalDegree_mul_of_isDomain v.ne_zero (Units.ne_zero v⁻¹)
            rw [v.val_inv, MvPolynomial.totalDegree_one] at h1
            omega
          exact ⟨v.val.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0⟩
        rcases hvC with ⟨cv, hcv⟩
        have heq : homogenize (facList.get t) = cv • homogenize (Quotient.out qA.1) := by
          rw [← hv, homogenize_mul, hcv, homogenize_C, mul_comm, MvPolynomial.C_mul']
        rw [heq]
        exact W.smul_mem cv hrep_W
      have hgate_eq : homogenize (T.gate i j) =
          cu • ∏ t : Fin facList.length, homogenize (facList.get t) := by
        have hprod_hom : homogenize facList.prod =
            ∏ t : Fin facList.length, homogenize (facList.get t) := by
          have hlist : ∀ l : List (MvPolynomial (Fin N) K),
              homogenize l.prod = ∏ t : Fin l.length, homogenize (l.get t) := by
            intro l
            induction l with
            | nil =>
              simp only [List.prod_nil, List.length_nil, Finset.univ_eq_empty, Finset.prod_empty]
              have h1 : (1 : MvPolynomial (Fin N) K) = MvPolynomial.C 1 := rfl
              rw [h1, homogenize_C]
              rfl
            | cons a l ih =>
              rw [List.prod_cons, homogenize_mul, ih]
              symm
              simpa [List.length_cons] using Fin.prod_univ_succ
                (fun t : Fin (l.length + 1) ↦ homogenize ((a :: l).get t))
          exact hlist facList
        rw [← hu, homogenize_mul, hcu, homogenize_C, mul_comm, MvPolynomial.C_mul', ← hfac_prod,
          hprod_hom]
      rw [hgate_eq]
      exact Mspan.smul_mem cu (hprod_in_Mspan facList.length hfac_len _ hfactor_in_W)
  have hgateSpan_le : T.gateSpan ≤ Mspan.map (dehomogenize K (Fin N)).toLinearMap := by
    rw [Sigma3PiSigmaPiD.gateSpan, Submodule.span_le]
    rintro p ⟨i, j, rfl⟩
    exact ⟨homogenize (T.gate i j), hhom_mem i j, dehomogenize_homogenize _⟩
  have hMspan_fin : Module.Finite K Mspan :=
    Module.Finite.span_of_finite K (Set.finite_range basisProd)
  have hMspan_dim : Module.finrank K Mspan ≤ Nat.choose (r + d) d := by
    have h1 : Module.finrank K Mspan ≤ Fintype.card (Sym (Option (Fin r)) d) := by
      let Simg : Finset (MvPolynomial (Option (Fin N)) K) := Finset.univ.image basisProd
      have hsub : Mspan = Submodule.span K (Simg : Set (MvPolynomial (Option (Fin N)) K)) := by
        dsimp only [Mspan, Simg]
        congr 1
        ext x
        simp
      rw [hsub]
      have ha : Module.finrank K (Submodule.span K (Simg : Set (MvPolynomial (Option (Fin N)) K))) ≤
          Simg.card := by
        simpa using finrank_span_le_card (R := K) (Simg : Set (MvPolynomial (Option (Fin N)) K))
      exact ha.trans (Finset.card_image_le.trans (by simp))
    have hcard : Fintype.card (Sym (Option (Fin r)) d) = Nat.choose (r + d) d := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
      congr 1
      omega
    omega
  have hmap_fin : Module.Finite K (Mspan.map (dehomogenize K (Fin N)).toLinearMap) := inferInstance
  exact (Submodule.finrank_mono hgateSpan_le).trans
    ((Submodule.finrank_map_le _ _).trans hMspan_dim)

private theorem succ_mul_choose_eq_aux (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      nlinarith

/-- Elementary binomial upper bound `Nat.choose (r + d) d ≤ (r + 1) ^ d`. -/
theorem choose_add_le_succ_pow (r d : ℕ) : Nat.choose (r + d) d ≤ (r + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := succ_mul_choose_eq_aux (r + d) d
    have hlin : r + d + 1 ≤ (r + 1) * (d + 1) := by nlinarith
    have h1 : (d + 1) * Nat.choose (r + d + 1) (d + 1) ≤
        (d + 1) * ((r + 1) * Nat.choose (r + d) d) := by
      calc
        (d + 1) * Nat.choose (r + d + 1) (d + 1)
          = Nat.choose (r + d + 1) (d + 1) * (d + 1) := mul_comm _ _
        _ = (r + d + 1) * Nat.choose (r + d) d := hstep.symm
        _ ≤ ((r + 1) * (d + 1)) * Nat.choose (r + d) d := Nat.mul_le_mul_right _ hlin
        _ = (d + 1) * ((r + 1) * Nat.choose (r + d) d) := by ring
    have h2 : Nat.choose (r + d + 1) (d + 1) ≤ (r + 1) * Nat.choose (r + d) d :=
      Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos d)
    have h3 : (r + 1) * Nat.choose (r + d) d ≤ (r + 1) * (r + 1) ^ d :=
      Nat.mul_le_mul_left _ ih
    calc
      Nat.choose (r + (d + 1)) (d + 1) = Nat.choose (r + d + 1) (d + 1) := rfl
      _ ≤ (r + 1) * (r + 1) ^ d := h2.trans h3
      _ = (r + 1) ^ (d + 1) := by rw [pow_succ']

/-- Power-form circuit-rank bound `T.circuitRank ≤ (λ + 1) ^ d` for every
$\Sigma^3 \Pi \Sigma \Pi^d$ arithmetic circuit `T`. -/
theorem circuitRank_le_succ_pow (T : Sigma3PiSigmaPiD K N d) :
    let W : Submodule K (MvPolynomial (Option (Fin N)) K) :=
      Submodule.span K
        ((T.gateFactors 0 : Set _) ∪ (T.gateFactors 1 : Set _) ∪ (T.gateFactors 2 : Set _))
    T.circuitRank ≤ (Module.finrank K W + 1) ^ d :=
  (circuitRank_le_choose_ekRank T).trans (choose_add_le_succ_pow _ d)

end DepthFourReduction

end CslibFrontier.Computability.Circuit.Arithmetic.DepthFour

end
