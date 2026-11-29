module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multilinear Extensions, Random-Restriction Derivatives, and Randomized Rounding

This module develops the multilinear polynomial extension `multilinearEval` of real-valued
functions on the Boolean cube `{-1, 1}^ι`, together with its iterated partial derivatives
`multilinearPartialDeriv`, smooth Fréchet and Hessian derivative formulas on
`EuclideanSpace ℝ ι`, a random-restriction representation of higher-order partial derivatives on
any subcube `[-r, r]^ι` (`r < 1`), an `L₁` level-`m` partial-derivative bound from uniform Fourier
`L₁` bounds under restrictions, and expectation invariance of multilinear extensions under
independent coordinatewise randomized rounding (`roundingPMF`).

## Main results

* `multilinearEval_signVal`: the multilinear extension agrees with `f` on `{-1, 1}^ι`.
* `hasFDerivAt_multilinearPartialDeriv`, `fderiv_fderiv_multilinearEval_single`: exact first
  Fréchet derivatives of `∂_S f` and exact Hessian of the multilinear extension.
* `fourierCoeff_restrictFun`: exact Fourier expansion of a partial-assignment restriction `f_ρ`.
* `multilinearPartialDeriv_eq_expect_randomRestriction`: for any `r < 1` and `x ∈ [-r, r]^ι`,
  `∂_S f(x) = (1 - r)⁻¹ ^ |S| * E_{ρ ~ R_{x, r}}[f̂_ρ(S)]`.
* `sum_abs_multilinearPartialDeriv_le_of_levelL1`: uniform level-`m` Fourier `L₁` bounds under
  restrictions control `∑_{|S| = m} |∂_S f(x)|` uniformly on `[-r, r]^ι`.
* `expect_roundingPMF_eq_multilinearEval`: independent randomized rounding of `z ∈ [-1, 1]^ι` to
  `{-1, 1}^ι` preserves the expectation of `f` as `multilinearEval f z`.
-/

public section

noncomputable section

open Finset Cslib.BitString
open scoped BigOperators ENNReal

namespace CslibFrontier.Foundations.BooleanAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Multilinear extension and iterated partial derivatives -/

/-- The unique multilinear polynomial extension of `f : (ι → Bool) → ℝ` to `ι → ℝ`, matching `f`
on the `{-1, 1}` Boolean cube (`false ↦ 1`, `true ↦ -1`). -/
def multilinearEval (f : (ι → Bool) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, x i

/-- The iterated partial derivative `∂_S f(x)` of the multilinear extension of `f` with respect
to the coordinate subset `S`. -/
def multilinearPartialDeriv (f : (ι → Bool) → ℝ) (S : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ T with S ⊆ T, fourierCoeff f T * ∏ i ∈ T \ S, x i

/-- The empty partial derivative is the multilinear extension itself. -/
@[simp]
theorem multilinearPartialDeriv_empty (f : (ι → Bool) → ℝ) (x : ι → ℝ) :
    multilinearPartialDeriv f ∅ x = multilinearEval f x := by
  simp [multilinearPartialDeriv, multilinearEval]

/-- The multilinear extension agrees with `f` on `{-1, 1}^ι` via `Cslib.BitString.signVal`. -/
theorem multilinearEval_signVal (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    multilinearEval f (fun i ↦ signVal (x i)) = f x := by
  simp only [multilinearEval, ← chi_eq_prod_signVal]
  exact sum_fourierCoeff_mul_chi f x

/-- Evaluating `∂_S f` at the origin recovers the Fourier coefficient `f̂(S)`. -/
@[simp]
theorem multilinearPartialDeriv_zero (f : (ι → Bool) → ℝ) (S : Finset ι) :
    multilinearPartialDeriv f S 0 = fourierCoeff f S := by
  unfold multilinearPartialDeriv
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    rw [Finset.mem_filter] at hT
    have hne : (T \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hSub
      exact hTS (Finset.Subset.antisymm hSub hT.2)
    obtain ⟨i, hi⟩ := hne
    have hprod : (∏ j ∈ T \ S, (0 : ι → ℝ) j) = 0 :=
      Finset.prod_eq_zero hi rfl
    rw [hprod, mul_zero]
  · intro hS
    simp at hS

/-- Linearity of `multilinearPartialDeriv` in `f`. -/
theorem multilinearPartialDeriv_add (f g : (ι → Bool) → ℝ) (S : Finset ι) (x : ι → ℝ) :
    multilinearPartialDeriv (fun b ↦ f b + g b) S x =
      multilinearPartialDeriv f S x + multilinearPartialDeriv g S x := by
  simp only [multilinearPartialDeriv, fourierCoeff_add, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `multilinearPartialDeriv` in `f`. -/
theorem multilinearPartialDeriv_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι)
    (x : ι → ℝ) :
    multilinearPartialDeriv (fun b ↦ c * f b) S x = c * multilinearPartialDeriv f S x := by
  simp only [multilinearPartialDeriv, fourierCoeff_const_mul, mul_assoc, ← Finset.mul_sum]

/-! ### Smoothness, Fréchet derivatives, and Hessian on `EuclideanSpace ℝ ι` -/

/-- Exact Fréchet derivative of `multilinearPartialDeriv f S` on `EuclideanSpace ℝ ι`. -/
theorem hasFDerivAt_multilinearPartialDeriv (f : (ι → Bool) → ℝ) (S : Finset ι)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ multilinearPartialDeriv f S y)
      (∑ i : ι, (if i ∈ S then (0 : ℝ) else multilinearPartialDeriv f (insert i S) x) •
        EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ multilinearPartialDeriv f S y)
      (∑ T with S ⊆ T, fourierCoeff f T •
        ∑ i ∈ T \ S, (∏ j ∈ (T \ S).erase i, x j) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    unfold multilinearPartialDeriv
    refine HasFDerivAt.fun_sum fun T _ ↦ ?_
    exact (HasFDerivAt.finsetProd (u := T \ S)
      (g := fun i (y : EuclideanSpace ℝ ι) ↦ y i)
      (g' := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i)
      (fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)).const_mul (fourierCoeff f T)
  convert h1 using 1
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  have hswap :
      ∑ T with S ⊆ T, fourierCoeff f T *
        ∑ i ∈ T \ S, (∏ j ∈ (T \ S).erase i, x j) * v i =
      ∑ i : ι, (∑ T with S ⊆ T, if i ∈ T \ S then
        fourierCoeff f T * (∏ j ∈ (T \ S).erase i, x j) else 0) * v i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hite :
        ∑ i : ι,
          (if i ∈ T \ S then fourierCoeff f T * ∏ j ∈ (T \ S).erase i, x j else 0) * v i =
        ∑ i : ι,
          if i ∈ T \ S then fourierCoeff f T * ((∏ j ∈ (T \ S).erase i, x j) * v i) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    have : i ∉ T \ S := fun h ↦ (Finset.mem_sdiff.1 h).2 hi
    simp [this]
  · simp only [hi, ↓reduceIte, multilinearPartialDeriv]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun T hT ↦ ?_
    · ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hi,
        not_false_eq_true, and_true, Finset.insert_subset_iff]
      tauto
    · rw [Finset.mem_filter] at hT
      have hsdiff : T \ insert i S = (T \ S).erase i := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hsdiff]

/-- Evaluating the Fréchet derivative of `∂_S f` on a standard basis vector `e_i`. -/
theorem fderiv_multilinearPartialDeriv_single (f : (ι → Bool) → ℝ) (S : Finset ι)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ multilinearPartialDeriv f S y) x
      (EuclideanSpace.single i 1) =
    if i ∈ S then 0 else multilinearPartialDeriv f (insert i S) x := by
  rw [(hasFDerivAt_multilinearPartialDeriv f S x).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [EuclideanSpace.single, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every `multilinearPartialDeriv f S` is infinitely smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_multilinearPartialDeriv (f : (ι → Bool) → ℝ) (S : Finset ι) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ ι ↦ multilinearPartialDeriv f S y) := by
  unfold multilinearPartialDeriv
  refine ContDiff.sum fun T _ ↦ contDiff_const.mul ?_
  have hprod : ∀ U : Finset ι,
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ ι ↦ ∏ i ∈ U, y i) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const (c := (1 : ℝ)))
    | insert a s ha ih =>
      have hfun : (fun y : EuclideanSpace ℝ ι ↦ ∏ i ∈ insert a s, y i) =
          fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) a y) * ∏ i ∈ s, y i := by
        ext y; simp [Finset.prod_insert ha]
      rw [hfun]
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.mul ih
  exact hprod (T \ S)

/-- The multilinear extension `multilinearEval f` is infinitely smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_multilinearEval (f : (ι → Bool) → ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ ι ↦ multilinearEval f y) := by
  simpa only [← multilinearPartialDeriv_empty] using contDiff_multilinearPartialDeriv f ∅

/-- Exact second Fréchet derivative (Hessian) of `multilinearEval f` on standard basis vectors:
diagonal entries vanish and off-diagonal entries equal `∂_{i, j} f(x)`. -/
theorem fderiv_fderiv_multilinearEval_single (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι)
    (i j : ι) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ multilinearEval f y)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    if i = j then 0 else multilinearPartialDeriv f {i, j} x := by
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ multilinearEval f y) =
      fun y : EuclideanSpace ℝ ι ↦
        ∑ k : ι, multilinearPartialDeriv f {k} y • EuclideanSpace.proj (𝕜 := ℝ) k := by
    ext y v
    have h := (hasFDerivAt_multilinearPartialDeriv f ∅ y).fderiv
    simp only [multilinearPartialDeriv_empty, Finset.notMem_empty, ↓reduceIte] at h
    rw [h]
    rfl
  rw [hf1]
  have hfd : HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦
        ∑ k : ι, multilinearPartialDeriv f {k} y • EuclideanSpace.proj (𝕜 := ℝ) k)
      (∑ k : ι,
        ((∑ l : ι, (if l ∈ ({k} : Finset ι) then (0 : ℝ)
            else multilinearPartialDeriv f (insert l {k}) x) •
          EuclideanSpace.proj (𝕜 := ℝ) l).smulRight (EuclideanSpace.proj (𝕜 := ℝ) k))) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    exact (hasFDerivAt_multilinearPartialDeriv f {k} x).smul_const
      (EuclideanSpace.proj (𝕜 := ℝ) k)
  rw [hfd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, Finset.mem_singleton]
  rw [Finset.sum_eq_single j]
  · simp only [PiLp.single_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
    · intro l _ hli
      simp [hli]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj
    simp [PiLp.single_apply, hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-! ### Partial-assignment restrictions and random-restriction derivative identity -/

/-- The restriction `f_ρ` of a Boolean function `f : (ι → Bool) → ℝ` by a partial assignment
`ρ : ι → Option Bool` (`none` leaves the coordinate free, `some b` fixes it to `b`). -/
def restrictFun (f : (ι → Bool) → ℝ) (ρ : ι → Option Bool) (x : ι → Bool) : ℝ :=
  f (fun i ↦ (ρ i).getD (x i))

/-- The set of coordinates left free (`none`) by a restriction `ρ`. -/
def freeCoords (ρ : ι → Option Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ (ρ i).isNone

/-- Exact Fourier coefficient of a restricted function `f_ρ`. -/
theorem fourierCoeff_restrictFun (f : (ι → Bool) → ℝ) (ρ : ι → Option Bool) (S : Finset ι) :
    fourierCoeff (restrictFun f ρ) S =
      if S ⊆ freeCoords ρ then
        ∑ T with S ⊆ T ∧ T \ S ⊆ (freeCoords ρ)ᶜ,
          fourierCoeff f T * ∏ i ∈ T \ S, signVal ((ρ i).getD false)
      else 0 := by
  let z : ι → Bool := fun i ↦ (ρ i).getD false
  have hpw : restrictFun f ρ = fun x ↦ f ((freeCoords ρ).piecewise x z) := by
    funext x
    unfold restrictFun
    congr 1
    funext i
    simp only [Finset.piecewise, freeCoords, Finset.mem_filter, Finset.mem_univ, true_and, z]
    cases h : ρ i <;> simp
  rw [hpw, fourierCoeff_piecewise]
  by_cases hSJ : S ⊆ freeCoords ρ
  · simp only [hSJ, ↓reduceIte]
    refine Finset.sum_congr ?_ fun T hT ↦ ?_
    · ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.subset_compl_iff_disjoint_right]
      constructor
      · intro hTJ
        refine ⟨hTJ ▸ Finset.inter_subset_left, ?_⟩
        rw [Finset.disjoint_left]
        intro i hiT hiJ
        rw [Finset.mem_sdiff] at hiT
        exact hiT.2 (hTJ ▸ Finset.mem_inter.2 ⟨hiT.1, hiJ⟩)
      · rintro ⟨hST, hdisj⟩
        ext i
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hiT, hiJ⟩
          by_contra hiS
          exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨hiT, hiS⟩) hiJ
        · intro hiS
          exact ⟨hST hiS, hSJ hiS⟩
    · rw [Finset.mem_filter] at hT
      have hsdiff : T \ freeCoords ρ = T \ S := by
        ext j
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hjT, hjNotFree⟩
          exact ⟨hjT, fun hjS ↦ hjNotFree (hSJ hjS)⟩
        · rintro ⟨hjT, hjNotS⟩
          have hjCompl := hT.2.2 (Finset.mem_sdiff.2 ⟨hjT, hjNotS⟩)
          exact ⟨hjT, by simpa using hjCompl⟩
      rw [hsdiff, chi_eq_prod_signVal]
  · simp only [hSJ, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [Finset.mem_filter] at hT
    exact absurd (hT.2 ▸ Finset.inter_subset_right) hSJ

/-- Single-coordinate weight of the random restriction distribution `R_{x, r}` for `|a| ≤ r ≤ 1`:
`none` gets probability `1 - r`, `some false` (`+1`) gets `(r + a) / 2`, and `some true` (`-1`)
gets `(r - a) / 2`. -/
def coordRestrictionWeight (r a : ℝ) : Option Bool → ℝ
  | none => 1 - r
  | some false => (r + a) / 2
  | some true => (r - a) / 2

theorem coordRestrictionWeight_nonneg {r a : ℝ} (hr1 : r ≤ 1) (ha : |a| ≤ r) (o : Option Bool) :
    0 ≤ coordRestrictionWeight r a o := by
  have ⟨h1, h2⟩ := abs_le.1 ha
  cases o with
  | none => dsimp [coordRestrictionWeight]; linarith
  | some b => cases b <;> dsimp [coordRestrictionWeight] <;> linarith

theorem sum_coordRestrictionWeight (r a : ℝ) :
    ∑ o : Option Bool, coordRestrictionWeight r a o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  dsimp [coordRestrictionWeight]
  ring

theorem sum_coordRestrictionWeight_fixed_sign (r a : ℝ) :
    ∑ o : Option Bool,
      (if o.isNone then (0 : ℝ)
        else coordRestrictionWeight r a o * signVal (o.getD false)) = a := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [coordRestrictionWeight]
  ring

/-- Product probability weight of a restriction `ρ : ι → Option Bool` under `R_{x, r}`. -/
def restrictionWeight (r : ℝ) (x : ι → ℝ) (ρ : ι → Option Bool) : ℝ :=
  ∏ i : ι, coordRestrictionWeight r (x i) (ρ i)

omit [DecidableEq ι] in
theorem restrictionWeight_nonneg {r : ℝ} (hr1 : r ≤ 1) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r)
    (ρ : ι → Option Bool) :
    0 ≤ restrictionWeight r x ρ :=
  Finset.prod_nonneg fun i _ ↦ coordRestrictionWeight_nonneg hr1 (hx i) (ρ i)

theorem sum_restrictionWeight (r : ℝ) (x : ι → ℝ) :
    ∑ ρ : ι → Option Bool, restrictionWeight r x ρ = 1 := by
  unfold restrictionWeight
  rw [← Fintype.prod_sum (fun i o ↦ coordRestrictionWeight r (x i) o)]
  simp_rw [sum_coordRestrictionWeight]
  simp

/-- The random restriction distribution `R_{x, r}` as a `PMF (ι → Option Bool)`. -/
def randomRestrictionPMF (r : ℝ) (hr1 : r ≤ 1) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ r) :
    PMF (ι → Option Bool) :=
  PMF.ofFintype (fun ρ ↦ ENNReal.ofReal (restrictionWeight r x ρ)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ρ _ ↦ restrictionWeight_nonneg hr1 hx ρ),
      sum_restrictionWeight, ENNReal.ofReal_one]

@[simp]
theorem randomRestrictionPMF_apply_toReal (r : ℝ) (hr1 : r ≤ 1) (x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ r) (ρ : ι → Option Bool) :
    (randomRestrictionPMF r hr1 x hx ρ).toReal = restrictionWeight r x ρ := by
  simp [randomRestrictionPMF, ENNReal.toReal_ofReal (restrictionWeight_nonneg hr1 hx ρ)]

/-- **Random-restriction derivative identity**: for any Boolean function `f : (ι → Bool) → ℝ`,
box radius `r < 1`, point `x ∈ [-r, r]^ι`, and subset `S : Finset ι`,
`∂_S f(x) = (1 - r)⁻¹ ^ |S| * E_{ρ ~ R_{x, r}}[f̂_ρ(S)]`. -/
theorem multilinearPartialDeriv_eq_expect_randomRestriction (f : (ι → Bool) → ℝ)
    {r : ℝ} (hr1 : r < 1) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) (S : Finset ι) :
    multilinearPartialDeriv f S x =
      (1 - r)⁻¹ ^ #S *
        ∑ ρ : ι → Option Bool,
          (randomRestrictionPMF r hr1.le x hx ρ).toReal * fourierCoeff (restrictFun f ρ) S := by
  have h1r : (1 - r) ≠ 0 := by linarith
  let factor : Finset ι → ι → Option Bool → ℝ := fun T i o ↦
    if i ∈ S then
      (if o.isNone then coordRestrictionWeight r (x i) o else 0)
    else if i ∈ T \ S then
      (if o.isNone then 0 else coordRestrictionWeight r (x i) o * signVal (o.getD false))
    else
      coordRestrictionWeight r (x i) o
  have hsum :
      ∑ ρ : ι → Option Bool, restrictionWeight r x ρ * fourierCoeff (restrictFun f ρ) S =
        (1 - r) ^ #S * multilinearPartialDeriv f S x := by
    simp_rw [fourierCoeff_restrictFun, mul_ite, mul_zero, Finset.mul_sum]
    have hsplit :
        ∀ ρ : ι → Option Bool,
          (if S ⊆ freeCoords ρ then
            ∑ T with S ⊆ T ∧ T \ S ⊆ (freeCoords ρ)ᶜ,
              restrictionWeight r x ρ *
                (fourierCoeff f T * ∏ i ∈ T \ S, signVal ((ρ i).getD false))
          else 0) =
          ∑ T with S ⊆ T, fourierCoeff f T * ∏ i : ι, factor T i (ρ i) := by
      intro ρ
      by_cases hS : S ⊆ freeCoords ρ
      · simp only [hS, ↓reduceIte]
        have hflt : (Finset.univ.filter fun T ↦ S ⊆ T ∧ T \ S ⊆ (freeCoords ρ)ᶜ) =
            (Finset.univ.filter fun T ↦ S ⊆ T).filter (fun T ↦ T \ S ⊆ (freeCoords ρ)ᶜ) := by
          ext T; simp
        rw [hflt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hTS : T \ S ⊆ (freeCoords ρ)ᶜ
        · simp only [hTS, ↓reduceIte]
          have hprod :
              (∏ i : ι, factor T i (ρ i)) =
              (∏ i : ι, coordRestrictionWeight r (x i) (ρ i)) *
                (∏ i ∈ T \ S, signVal ((ρ i).getD false)) := by
            have hsign : (∏ i ∈ T \ S, signVal ((ρ i).getD false)) =
                ∏ i : ι, if i ∈ T \ S then signVal ((ρ i).getD false) else 1 := by
              rw [Finset.prod_ite_mem, Finset.univ_inter]
            rw [hsign, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases hiS : i ∈ S
            · have hiNone : ρ i = none := by
                have := hS hiS
                simpa [freeCoords] using this
              have hiNotDiff : i ∉ T \ S := fun h ↦ (Finset.mem_sdiff.1 h).2 hiS
              simp [factor, hiS, hiNone, hiNotDiff]
            · by_cases hiDiff : i ∈ T \ S
              · have hiT : i ∈ T := (Finset.mem_sdiff.1 hiDiff).1
                have hiNeNone : ρ i ≠ none := by
                  have := hTS hiDiff
                  simpa [freeCoords] using this
                simp [factor, hiS, hiT, hiNeNone]
              · have hiNotT : i ∉ T := fun hiT ↦ hiDiff (Finset.mem_sdiff.2 ⟨hiT, hiS⟩)
                simp [factor, hiS, hiNotT]
          unfold restrictionWeight
          rw [hprod]
          ring
        · simp only [hTS, ↓reduceIte]
          rw [Finset.not_subset] at hTS
          obtain ⟨i, hiDiff, hiNotCompl⟩ := hTS
          have hiNone : ρ i = none := by
            simpa [freeCoords] using hiNotCompl
          have hiT : i ∈ T := (Finset.mem_sdiff.1 hiDiff).1
          have hiNotS : i ∉ S := (Finset.mem_sdiff.1 hiDiff).2
          have hzero : (∏ j : ι, factor T j (ρ j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor, hiNotS, hiT, hiNone])
          rw [hzero, mul_zero]
      · simp only [hS, ↓reduceIte]
        rw [Finset.not_subset] at hS
        obtain ⟨i, hiS, hiNotFree⟩ := hS
        have hiNeNone : ρ i ≠ none := by
          simpa [freeCoords] using hiNotFree
        symm
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        have hzero : (∏ j : ι, factor T j (ρ j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor, hiS, hiNeNone])
        rw [hzero, mul_zero]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    unfold multilinearPartialDeriv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum (factor T)]
    have hprod_eval :
        (∏ i : ι, ∑ o : Option Bool, factor T i o) = (1 - r) ^ #S * ∏ i ∈ T \ S, x i := by
      have hfactor : ∀ i : ι,
          (∑ o : Option Bool, factor T i o) =
          if i ∈ S then (1 - r) else if i ∈ T \ S then x i else 1 := by
        intro i
        by_cases hiS : i ∈ S
        · simp [factor, hiS, coordRestrictionWeight]
        · by_cases hiDiff : i ∈ T \ S
          · simp only [factor, hiS, hiDiff, ↓reduceIte]
            exact sum_coordRestrictionWeight_fixed_sign r (x i)
          · simp only [factor, hiS, hiDiff, ↓reduceIte]
            exact sum_coordRestrictionWeight r (x i)
      simp_rw [hfactor]
      have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
      have hsplit2 :
          (∏ i : ι, if i ∈ S then (1 - r) else if i ∈ T \ S then x i else 1) =
            (∏ i : ι, if i ∈ S then (1 - r) else 1) *
            (∏ i : ι, if i ∈ T \ S then x i else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hiS : i ∈ S
        · have hiNotDiff : i ∉ T \ S := Finset.disjoint_left.1 hdisj hiS
          simp [hiS, hiNotDiff]
        · by_cases hiDiff : i ∈ T \ S <;> simp [hiS, hiDiff]
      rw [hsplit2, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.univ_inter, Finset.prod_const]
    rw [hprod_eval]
    ring
  simp_rw [randomRestrictionPMF_apply_toReal]
  rw [hsum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1r, one_pow, one_mul]

/-- Level-`m` `L₁` partial-derivative bound from uniform Fourier `L₁` bounds under restrictions:
if `∑_{|S| = m} |f̂_ρ(S)| ≤ L` for every restriction `ρ`, then for every `x ∈ [-r, r]^ι` (`r < 1`),
`∑_{|S| = m} |∂_S f(x)| ≤ (1 - r)⁻¹ ^ m * L`. -/
theorem sum_abs_multilinearPartialDeriv_le_of_levelL1 (f : (ι → Bool) → ℝ)
    {r L : ℝ} (hr1 : r < 1) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) (m : ℕ)
    (hL : ∀ ρ : ι → Option Bool,
      ∑ S with #S = m, |fourierCoeff (restrictFun f ρ) S| ≤ L) :
    ∑ S with #S = m, |multilinearPartialDeriv f S x| ≤ (1 - r)⁻¹ ^ m * L := by
  have hinv_nonneg : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  calc ∑ S with #S = m, |multilinearPartialDeriv f S x|
      = ∑ S with #S = m,
          |(1 - r)⁻¹ ^ m * ∑ ρ : ι → Option Bool,
            restrictionWeight r x ρ * fourierCoeff (restrictFun f ρ) S| := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.mem_filter] at hS
        rw [multilinearPartialDeriv_eq_expect_randomRestriction f hr1 hx S, hS.2]
        simp_rw [randomRestrictionPMF_apply_toReal]
    _ = (1 - r)⁻¹ ^ m *
          ∑ S with #S = m, |∑ ρ : ι → Option Bool,
            restrictionWeight r x ρ * fourierCoeff (restrictFun f ρ) S| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hinv_nonneg m)]
    _ ≤ (1 - r)⁻¹ ^ m *
          ∑ S with #S = m, ∑ ρ : ι → Option Bool,
            restrictionWeight r x ρ * |fourierCoeff (restrictFun f ρ) S| := by
        gcongr with S _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (restrictionWeight_nonneg hr1.le hx ρ)]
    _ = (1 - r)⁻¹ ^ m *
          ∑ ρ : ι → Option Bool,
            restrictionWeight r x ρ * ∑ S with #S = m, |fourierCoeff (restrictFun f ρ) S| := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (1 - r)⁻¹ ^ m * ∑ ρ : ι → Option Bool, restrictionWeight r x ρ * L := by
        gcongr with ρ _
        · exact restrictionWeight_nonneg hr1.le hx ρ
        · exact hL ρ
    _ = (1 - r)⁻¹ ^ m * L := by
        rw [← Finset.sum_mul, sum_restrictionWeight, one_mul]

/-! ### Independent randomized rounding on `[-1, 1]^ι` -/

/-- Single-coordinate randomized rounding probability for `a ∈ [-1, 1]`:
`false` (`+1`) with probability `(1 + a) / 2`, `true` (`-1`) with probability `(1 - a) / 2`. -/
def coordRoundingWeight (a : ℝ) : Bool → ℝ
  | false => (1 + a) / 2
  | true => (1 - a) / 2

theorem coordRoundingWeight_nonneg {a : ℝ} (ha : |a| ≤ 1) (b : Bool) :
    0 ≤ coordRoundingWeight a b := by
  have ⟨h1, h2⟩ := abs_le.1 ha
  cases b <;> dsimp [coordRoundingWeight] <;> linarith

theorem sum_coordRoundingWeight (a : ℝ) :
    ∑ b : Bool, coordRoundingWeight a b = 1 := by
  rw [Fintype.sum_bool]
  dsimp [coordRoundingWeight]
  ring

theorem sum_coordRoundingWeight_signVal (a : ℝ) :
    ∑ b : Bool, coordRoundingWeight a b * signVal b = a := by
  rw [Fintype.sum_bool]
  simp [coordRoundingWeight]
  ring

/-- Product probability weight for randomized rounding `z̃ ~ z` (`z ∈ [-1, 1]^ι`). -/
def roundingWeight (z : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∏ i : ι, coordRoundingWeight (z i) (b i)

omit [DecidableEq ι] in
theorem roundingWeight_nonneg {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (b : ι → Bool) :
    0 ≤ roundingWeight z b :=
  Finset.prod_nonneg fun i _ ↦ coordRoundingWeight_nonneg (hz i) (b i)

theorem sum_roundingWeight (z : ι → ℝ) :
    ∑ b : ι → Bool, roundingWeight z b = 1 := by
  unfold roundingWeight
  rw [← Fintype.prod_sum (fun i o ↦ coordRoundingWeight (z i) o)]
  simp_rw [sum_coordRoundingWeight]
  simp

/-- The randomized rounding distribution `z̃ ~ z` as a `PMF (ι → Bool)`. -/
def roundingPMF (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) : PMF (ι → Bool) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (roundingWeight z b)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ roundingWeight_nonneg hz b),
      sum_roundingWeight, ENNReal.ofReal_one]

@[simp]
theorem roundingPMF_apply_toReal (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) (b : ι → Bool) :
    (roundingPMF z hz b).toReal = roundingWeight z b := by
  simp [roundingPMF, ENNReal.toReal_ofReal (roundingWeight_nonneg hz b)]

/-- Expectation of a character under independent randomized rounding `z̃ ~ z` equals the monomial
`∏ i ∈ S, z i`. -/
theorem sum_roundingWeight_mul_chi (z : ι → ℝ) (S : Finset ι) :
    ∑ b : ι → Bool, roundingWeight z b * chi ℝ S b = ∏ i ∈ S, z i := by
  let g : ι → Bool → ℝ := fun i o ↦
    coordRoundingWeight (z i) o * (if i ∈ S then signVal o else 1)
  have hterm : ∀ b : ι → Bool, roundingWeight z b * chi ℝ S b = ∏ i : ι, g i (b i) := by
    intro b
    unfold roundingWeight
    rw [chi_eq_prod_signVal]
    have hchi : (∏ i ∈ S, signVal (b i)) = ∏ i : ι, if i ∈ S then signVal (b i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hchi, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hcoord : ∀ i : ι, (∑ o : Bool, g i o) = if i ∈ S then z i else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [g, hi, ↓reduceIte]
      exact sum_coordRoundingWeight_signVal (z i)
    · simp only [g, hi, ↓reduceIte, mul_one]
      exact sum_coordRoundingWeight (z i)
  simp_rw [hcoord]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **Multilinear invariance under randomized rounding**: for any `f : (ι → Bool) → ℝ` and
`z ∈ [-1, 1]^ι`, the expected value of `f(z̃)` for `z̃ ~ z` equals the multilinear extension
`f(z)`. -/
theorem expect_roundingPMF_eq_multilinearEval (f : (ι → Bool) → ℝ)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    ∑ b : ι → Bool, (roundingPMF z hz b).toReal * f b = multilinearEval f z := by
  simp_rw [roundingPMF_apply_toReal]
  have hf : ∀ b : ι → Bool, f b = ∑ S : Finset ι, fourierCoeff f S * chi ℝ S b :=
    fun b ↦ (sum_fourierCoeff_mul_chi f b).symm
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold multilinearEval
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  calc ∑ b : ι → Bool, roundingWeight z b * (fourierCoeff f S * chi ℝ S b)
      = fourierCoeff f S * ∑ b : ι → Bool, roundingWeight z b * chi ℝ S b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = fourierCoeff f S * ∏ i ∈ S, z i := by
        rw [sum_roundingWeight_mul_chi]

end CslibFrontier.Foundations.BooleanAnalysis
