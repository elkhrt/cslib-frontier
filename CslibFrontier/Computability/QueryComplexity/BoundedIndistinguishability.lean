module

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Indistinguishability, LP Duality, and Blockwise Approximate Degree

Linear-programming duality between polynomial approximation on the Boolean hypercube and
bounded-marginal indistinguishability of probability distributions:

- General finite-dimensional subspace LP duality via Farkas' lemma
  (`exists_approx_iff_forall_pmf_abs_expect_sub_le`).
- Fourier characterization of `k`-wise indistinguishable distributions
  (`kIndistinguishable_iff_expect_chi`).
- Exact equivalence between `ε`-fooling by `k`-wise indistinguishability and `(ε/2)`-approximate
  degree at most `k` (`approxDegree_le_iff_fooledByKIndist`).
- Blockwise `k`-wise indistinguishability and blockwise approximate-degree duality
  (`approxBlockDegree_le_iff_fooledByBlockKIndist`).
- Polynomial error reduction for approximate degree (`approxDegree_error_reduction`).
- Comparison bounds and permutation characterization relating total degree and `k`-block degree
  (`approxBlockDegree_le_approxDegree`, `approxDegree_le_mul_approxBlockDegree`,
  `mem_lowDegree_pred_iff_forall_perm_lowBlockDegree`).
-/

public section

namespace CslibFrontier.QueryComplexity

open Finset Matrix Cslib Cslib.BitString Cslib.QueryComplexity
open scoped BigOperators NNReal

/-! ### Core probability and blockwise degree definitions -/

/-- Expectation of a real-valued function under a `PMF` on a finite type. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * g a

/-- Expected `±1` sign value of a Boolean `PMF` (with `false ↦ +1`, `true ↦ -1`). -/
@[expose] noncomputable def pmfSignExpect (μ : PMF Bool) : ℝ :=
  pmfExpect μ signVal

/-- Marginal distribution of a `PMF` on `Fin N → Bool` restricted to a coordinate subset `T`. -/
@[expose] noncomputable def marginalPMF {N : ℕ} (μ : PMF (Fin N → Bool)) (T : Finset (Fin N)) :
    PMF (T → Bool) :=
  μ.map fun z j => z j.1

/-- Two distributions `μ, ν` on `{0,1}^N` are `k`-wise indistinguishable if all marginals on
subsets of size at most `k` agree. -/
@[expose] def KIndistinguishable {N : ℕ} (k : ℕ) (μ ν : PMF (Fin N → Bool)) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ k → marginalPMF μ S = marginalPMF ν S

/-- A Boolean function `f : {0,1}^n → {0,1}` is `ε`-fooled by `k`-wise indistinguishability if
`|Pr[f(μ) = 1] - Pr[f(ν) = 1]| ≤ ε` for all `k`-wise indistinguishable pairs `μ, ν`. -/
@[expose] def FooledByKIndist {n : ℕ} (k : ℕ) (ε : ℝ) (f : BooleanFunction n) : Prop :=
  ∀ μ ν : PMF (Fin n → Bool), KIndistinguishable k μ ν →
    |(μ.map f true).toReal - (ν.map f true).toReal| ≤ ε

/-- Standard `1/3`-approximate degree `approxDegree (1 / 3) f`. -/
@[expose] noncomputable def approxDeg {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.approxDegree (1 / 3 : ℝ≥0) f

/-- Standard `k`-block partition of `Fin (m * k)` into `m` contiguous blocks of size `k`. -/
@[expose] def blockIndex {m k : ℕ} (j : Fin (m * k)) : Fin m :=
  ⟨j.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ j.2)⟩

/-- Number of blocks (under a block assignment `blk : ι → Fin m`) hit by a monomial `S`. -/
@[expose] def blockCard {ι : Type*} {m : ℕ} (blk : ι → Fin m) (S : Finset ι) : ℕ :=
  (S.image blk).card

/-- Submodule of real functions on `ι → Bool` whose monomial expansion uses sets intersecting at
most `D` blocks under `blk : ι → Fin m`. -/
@[expose] noncomputable def lowBlockDegree {ι : Type*} {m : ℕ} (blk : ι → Fin m) (D : ℕ) :
    Submodule ℝ ((ι → Bool) → ℝ) :=
  Submodule.span ℝ (BitString.monomial ℝ '' {S : Finset ι | blockCard blk S ≤ D})

/-- The `blk`-block degree of a real function `g : (ι → Bool) → ℝ`. -/
@[expose] noncomputable def blockDegree {ι : Type*} {m : ℕ} (blk : ι → Fin m)
    (g : (ι → Bool) → ℝ) : ℕ :=
  sInf {D : ℕ | g ∈ lowBlockDegree blk D}

/-- The `ε`-approximate `blk`-block degree of a Boolean function `f : (ι → Bool) → Bool`. -/
@[expose] noncomputable def approxBlockDegree {ι : Type*} {m : ℕ} (blk : ι → Fin m)
    (ε : ℝ≥0) (f : (ι → Bool) → Bool) : ℕ :=
  sInf {D : ℕ | ∃ g ∈ lowBlockDegree blk D, ∀ x, |g x - bitVal ℝ (f x)| ≤ ε}

/-! ### General subspace LP duality (Farkas' lemma) -/

/-- Sum of `(μ a).toReal` over a finite type equals `1`. -/
theorem sum_pmf_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have h1 : (∑ a : α, μ a).toReal = (1 : ENNReal).toReal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a), ENNReal.toReal_one] at h1
  exact h1

/-- `pmfExpect` of a constant function is that constant. -/
theorem pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ => c) = c := by
  rw [pmfExpect, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- `pmfExpect` is linear in the integrand. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a => f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

/-- `pmfExpect` respects scalar multiplication. -/
theorem pmfExpect_smul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a => c * f a) = c * pmfExpect μ f := by
  simp only [pmfExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- `pmfExpect` of the indicator `bitVal ℝ ∘ f` equals `(μ.map f true).toReal`. -/
theorem pmfExpect_bitVal {α : Type*} [Fintype α] (μ : PMF α) (f : α → Bool) :
    pmfExpect μ (fun a => bitVal ℝ (f a)) = (μ.map f true).toReal := by
  rw [pmfExpect, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : f a <;> simp [bitVal]

/-- `pmfExpect` of `signVal ∘ f` equals `pmfSignExpect (μ.map f)`. -/
theorem pmfExpect_signVal {α : Type*} [Fintype α] (μ : PMF α) (f : α → Bool) :
    pmfExpect μ (fun a => signVal (f a)) = pmfSignExpect (μ.map f) := by
  have hsub : (fun a => signVal (f a)) = fun a => 1 - 2 * bitVal ℝ (f a) :=
    funext fun a => signVal_eq_one_sub_two_mul_bitVal (f a)
  rw [hsub]
  have h1 : pmfExpect μ (fun a => 1 - 2 * bitVal ℝ (f a)) =
      1 - 2 * pmfExpect μ (fun a => bitVal ℝ (f a)) := by
    simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib, mul_one, sum_pmf_toReal]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h1, pmfExpect_bitVal, pmfSignExpect, pmfExpect, Fintype.sum_bool]
  have htot := sum_pmf_toReal (μ.map f)
  rw [Fintype.sum_bool] at htot
  simp only [signVal_true, signVal_false, mul_neg, mul_one]
  linarith

/-- **General finite-dimensional LP duality for `L∞` approximation vs. indistinguishable
distributions**: for any finite basis `b : J → α → ℝ` spanning a subspace `V` containing the
constant function `1`, a function `f : α → ℝ` lies within `L∞`-distance `ε / 2` of `V` if and
only if every pair of distributions `μ, ν` agreeing on all `b j` satisfies
`|E_μ[f] - E_ν[f]| ≤ ε`. -/
theorem exists_approx_iff_forall_pmf_abs_expect_sub_le {α J : Type*}
    [Fintype α] [Finite J]
    (b : J → α → ℝ) (h1 : (1 : α → ℝ) ∈ Submodule.span ℝ (Set.range b))
    (f : α → ℝ) (ε : ℝ) :
    (∃ p ∈ Submodule.span ℝ (Set.range b), ∀ x, |p x - f x| ≤ ε / 2) ↔
      ∀ μ ν : PMF α, (∀ j, pmfExpect μ (b j) = pmfExpect ν (b j)) →
        |pmfExpect μ f - pmfExpect ν f| ≤ ε := by
  have := Fintype.ofFinite J
  let V := Submodule.span ℝ (Set.range b)
  constructor
  · rintro ⟨p, hp, hpf⟩ μ ν hagree
    have heqV : ∀ q ∈ V, pmfExpect μ q = pmfExpect ν q := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨j, rfl⟩ := hg
        exact hagree j
      | zero => simp [pmfExpect]
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        change pmfExpect μ (fun a => g₁ a + g₂ a) = pmfExpect ν (fun a => g₁ a + g₂ a)
        rw [pmfExpect_add, pmfExpect_add, ih₁, ih₂]
      | smul c g _ ih =>
        change pmfExpect μ (fun a => c * g a) = pmfExpect ν (fun a => c * g a)
        rw [pmfExpect_smul, pmfExpect_smul, ih]
    have heq : pmfExpect μ p = pmfExpect ν p := heqV p hp
    have hdiff : pmfExpect μ f - pmfExpect ν f =
        pmfExpect μ (fun x => f x - p x) - pmfExpect ν (fun x => f x - p x) := by
      have hμ : pmfExpect μ (fun x => f x - p x) = pmfExpect μ f - pmfExpect μ p := by
        simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]
      have hν : pmfExpect ν (fun x => f x - p x) = pmfExpect ν f - pmfExpect ν p := by
        simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hbound (ρ : PMF α) : |pmfExpect ρ (fun x => f x - p x)| ≤ ε / 2 := by
      rw [pmfExpect]
      calc
        |∑ x, (ρ x).toReal * (f x - p x)|
          ≤ ∑ x, |(ρ x).toReal * (f x - p x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x, (ρ x).toReal * |p x - f x| := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm]
        _ ≤ ∑ x, (ρ x).toReal * (ε / 2) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hpf x) ENNReal.toReal_nonneg
        _ = ε / 2 := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
    rw [hdiff]
    calc
      |pmfExpect μ (fun x => f x - p x) - pmfExpect ν (fun x => f x - p x)|
        ≤ |pmfExpect μ (fun x => f x - p x)| + |pmfExpect ν (fun x => f x - p x)| :=
          abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hbound μ) (hbound ν)
      _ = ε := by ring
  · intro hfooled
    by_contra hno
    -- Set up the Farkas linear inequality system `A *ᵥ c ≤ rhs`.
    let A : Matrix (α ⊕ α) J ℝ :=
      Matrix.of fun r j => match r with
        | Sum.inl x => b j x
        | Sum.inr x => -b j x
    let rhs : α ⊕ α → ℝ := Sum.elim (fun x => f x + ε / 2) (fun x => -f x + ε / 2)
    have hinfeas : ¬ ∃ c : J → ℝ, A *ᵥ c ≤ rhs := by
      rintro ⟨c, hc⟩
      apply hno
      let p : α → ℝ := fun x => ∑ j : J, c j * b j x
      have hpV : p ∈ V := by
        have hpeq : p = ∑ j : J, c j • b j := funext fun x => by simp [p]
        rw [hpeq]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      refine ⟨p, hpV, fun x => ?_⟩
      have h1x : p x ≤ f x + ε / 2 := by
        have h := hc (Sum.inl x)
        simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl] at h
        have hsum : ∑ j : J, b j x * c j = p x :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        linarith
      have h2x : -p x ≤ -f x + ε / 2 := by
        have h := hc (Sum.inr x)
        simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          neg_mul, Finset.sum_neg_distrib] at h
        have hsum : ∑ j : J, b j x * c j = p x :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A rhs).mp hinfeas
    let u : α → ℝ := fun x => y (Sum.inl x)
    let v : α → ℝ := fun x => y (Sum.inr x)
    have hu0 : ∀ x, 0 ≤ u x := fun x => hy0 (Sum.inl x)
    have hv0 : ∀ x, 0 ≤ v x := fun x => hy0 (Sum.inr x)
    have hbal : ∀ j : J, ∑ x : α, u x * b j x = ∑ x : α, v x * b j x := by
      intro j
      have hj := congrFun hyA j
      simp only [A, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        mul_neg, Finset.sum_neg_distrib, Pi.zero_apply] at hj
      change (∑ x : α, u x * b j x) + -(∑ x : α, v x * b j x) = 0 at hj
      linarith
    have hbalV : ∀ g ∈ V, ∑ x : α, u x * g x = ∑ x : α, v x * g x := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨j, rfl⟩ := hg
        exact hbal j
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂]
      | smul c g _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have hl : ∑ x, u x * (c * g x) = c * ∑ x, u x * g x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        have hr : ∑ x, v x * (c * g x) = c * ∑ x, v x * g x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [hl, hr, ih]
    let M : ℝ := ∑ x : α, u x
    have hMv : ∑ x : α, v x = M := by
      have := hbalV 1 h1
      simpa [M] using this.symm
    have hlt : ε * M < ∑ x : α, v x * f x - ∑ x : α, u x * f x := by
      have hyb' : (∑ x : α, u x * (f x + ε / 2)) + ∑ x : α, v x * (-f x + ε / 2) < 0 := by
        simpa only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, u, v]
          using hyb
      have h1' : ∑ x : α, u x * (f x + ε / 2) = (∑ x, u x * f x) + ε / 2 * M := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M]; ring
      have h2' : ∑ x : α, v x * (-f x + ε / 2) = -(∑ x, v x * f x) + ε / 2 * M := by
        simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, hMv]; ring
      linarith
    have hMpos : 0 < M := by
      have hMnn : 0 ≤ M := Finset.sum_nonneg fun x _ => hu0 x
      rcases hMnn.eq_or_lt with hM0 | hMpos
      · exfalso
        have hu_zero : ∀ x, u x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hu0 a)).mp hM0.symm x (Finset.mem_univ x)
        have hv_zero : ∀ x, v x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hv0 a)).mp (hMv.trans hM0.symm) x
            (Finset.mem_univ x)
        simp [hu_zero, hv_zero, ← hM0] at hlt
      · exact hMpos
    let μ : PMF α := PMF.ofFintype (fun x => ENNReal.ofReal (v x / M)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => div_nonneg (hv0 x) hMpos.le,
        ← Finset.sum_div, hMv, div_self hMpos.ne', ENNReal.ofReal_one]
    let ν : PMF α := PMF.ofFintype (fun x => ENNReal.ofReal (u x / M)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => div_nonneg (hu0 x) hMpos.le,
        ← Finset.sum_div, div_self hMpos.ne', ENNReal.ofReal_one]
    have hEμ (g : α → ℝ) : pmfExpect μ g = (∑ x, v x * g x) / M := by
      rw [pmfExpect, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hv0 x) hMpos.le)]
      ring
    have hEν (g : α → ℝ) : pmfExpect ν g = (∑ x, u x * g x) / M := by
      rw [pmfExpect, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ν, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hu0 x) hMpos.le)]
      ring
    have hagree : ∀ j, pmfExpect μ (b j) = pmfExpect ν (b j) := fun j => by
      rw [hEμ, hEν, hbal j]
    have hdist := hfooled μ ν hagree
    have hgt : ε < pmfExpect μ f - pmfExpect ν f := by
      rw [hEμ, hEν, ← sub_div, lt_div_iff₀ hMpos]
      exact hlt
    linarith [le_abs_self (pmfExpect μ f - pmfExpect ν f)]

/-! ### `k`-wise indistinguishability and approximate degree duality -/

/-- Two distributions on `{0,1}^N` agree on the marginal of a subset `S` if and only if they have
equal expectations on all Fourier characters `χ_T` for `T ⊆ S`. -/
theorem marginalPMF_eq_iff_expect_chi {N : ℕ} (μ ν : PMF (Fin N → Bool)) (S : Finset (Fin N)) :
    marginalPMF μ S = marginalPMF ν S ↔
      ∀ T ⊆ S, pmfExpect μ (chi ℝ T) = pmfExpect ν (chi ℝ T) := by
  have hmargReal (ρ : PMF (Fin N → Bool)) (y : S → Bool) :
      (marginalPMF ρ S y).toReal =
        ∑ x : Fin N → Bool, if y = (fun j : S => x j.1) then (ρ x).toReal else 0 := by
    rw [marginalPMF, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  constructor
  · intro hmarg T hTS
    have hexp (ρ : PMF (Fin N → Bool)) :
        pmfExpect ρ (chi ℝ T) =
          pmfExpect (marginalPMF ρ S) (fun y => ∏ i ∈ T.attach,
            (-1 : ℝ) ^ (y ⟨i.1, hTS i.2⟩).toNat) := by
      rw [pmfExpect, pmfExpect]
      simp_rw [hmargReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (fun j : S => x j.1)]
      · simp only [↓reduceIte, chi]
        congr 1
        exact (Finset.prod_attach T fun i => (-1 : ℝ) ^ (x i).toNat).symm
      · intro y _ hy
        simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hexp μ, hexp ν, hmarg]
  · intro hchi
    ext y
    have htoReal : (marginalPMF μ S y).toReal = (marginalPMF ν S y).toReal := by
      let yExt : Fin N → Bool := fun i => if h : i ∈ S then y ⟨i, h⟩ else false
      have hind (ρ : PMF (Fin N → Bool)) :
          (marginalPMF ρ S y).toReal =
            (2 : ℝ)⁻¹ ^ S.card * ∑ T ∈ S.powerset, chi ℝ T yExt * pmfExpect ρ (chi ℝ T) := by
        have h1 : (marginalPMF ρ S y).toReal =
            pmfExpect ρ (fun x => if ∀ i ∈ S, x i = yExt i then (1 : ℝ) else 0) := by
          rw [hmargReal, pmfExpect]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : (y = fun j : S => x j.1) ↔ ∀ i ∈ S, x i = yExt i := by
            constructor
            · intro h i hi; simp [yExt, hi, h]
            · intro h; funext ⟨i, hi⟩; simpa [yExt, hi] using (h i hi).symm
          by_cases hc : ∀ i ∈ S, x i = yExt i
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, mul_one]
          · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, mul_zero]
        rw [h1, pmfExpect]
        simp_rw [pmfExpect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpow := sum_powerset_chi_mul_chi (R := ℝ) S x yExt
        have hsum : ∑ T ∈ S.powerset,
              (2 : ℝ)⁻¹ ^ S.card * (chi ℝ T yExt * ((ρ x).toReal * chi ℝ T x)) =
            (2 : ℝ)⁻¹ ^ S.card * (ρ x).toReal *
              ∑ T ∈ S.powerset, chi ℝ T x * chi ℝ T yExt := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
        rw [hsum, hpow]
        by_cases hc : ∀ i ∈ S, x i = yExt i
        · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
          rw [mul_comm ((2 : ℝ)⁻¹ ^ S.card), mul_assoc, inv_pow,
            inv_mul_cancel₀ (by positivity), mul_one]
        · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
      rw [hind μ, hind ν]
      congr 1
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hchi T (Finset.mem_powerset.mp hT)]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoReal

/-- `k`-wise indistinguishability is equivalent to matching all Fourier characters of degree at
most `k`. -/
theorem kIndistinguishable_iff_expect_chi {N : ℕ} (k : ℕ) (μ ν : PMF (Fin N → Bool)) :
    KIndistinguishable k μ ν ↔
      ∀ S : Finset (Fin N), S.card ≤ k → pmfExpect μ (chi ℝ S) = pmfExpect ν (chi ℝ S) := by
  constructor
  · intro h S hS
    exact (marginalPMF_eq_iff_expect_chi μ ν S).mp (h S hS) S Finset.Subset.rfl
  · intro h S hS
    exact (marginalPMF_eq_iff_expect_chi μ ν S).mpr fun T hTS =>
      h T ((Finset.card_le_card hTS).trans hS)

/-- Exact duality between `k`-wise indistinguishability and approximate degree:
for `f : {0,1}^n → {0,1}`, `k : ℕ`, and `ε : ℝ≥0`, `f` is `ε`-fooled by `k`-wise
indistinguishability if and only if `deg̃_{ε/2}[f] ≤ k`. -/
theorem approxDegree_le_iff_fooledByKIndist {n : ℕ} (f : BooleanFunction n) (k : ℕ) (ε : ℝ≥0) :
    FooledByKIndist k ε f ↔ approxDegree (ε / 2) f ≤ k := by
  let J := {S : Finset (Fin n) // S.card ≤ k}
  let b : J → (Fin n → Bool) → ℝ := fun S => chi ℝ S.1
  have hspan : Submodule.span ℝ (Set.range b) = lowDegree ℝ (Fin n) k := by
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [lowDegree_eq_signSpan, signSpan]
    congr 1
    ext g
    simp [b, J]
  have h1 : (1 : (Fin n → Bool) → ℝ) ∈ Submodule.span ℝ (Set.range b) := by
    rw [hspan]
    exact one_mem_lowDegree k
  have hlp := exists_approx_iff_forall_pmf_abs_expect_sub_le b h1
    (fun x => bitVal ℝ (f x)) (ε : ℝ)
  rw [hspan] at hlp
  have hlhs : (∃ p ∈ lowDegree ℝ (Fin n) k, ∀ x, |p x - bitVal ℝ (f x)| ≤ (ε : ℝ) / 2) ↔
      approxDegree (ε / 2) f ≤ k := by
    constructor
    · rintro ⟨p, hp, hpf⟩
      exact approxDegree_le_of_mem_lowDegree hp fun x => by
        simpa [NNReal.coe_div, NNReal.coe_ofNat] using hpf x
    · intro hle
      obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε / 2) (f := f)
      exact ⟨p, lowDegree_mono hle hp, fun x => by
        simpa [NNReal.coe_div, NNReal.coe_ofNat] using hpf x⟩
  have hrhs : (∀ μ ν : PMF (Fin n → Bool), (∀ j : J, pmfExpect μ (b j) = pmfExpect ν (b j)) →
      |pmfExpect μ (fun x => bitVal ℝ (f x)) - pmfExpect ν (fun x => bitVal ℝ (f x))| ≤ ε) ↔
      FooledByKIndist k ε f := by
    simp only [FooledByKIndist, pmfExpect_bitVal, kIndistinguishable_iff_expect_chi, b, J,
      Subtype.forall]
  exact hrhs.symm.trans (hlp.symm.trans hlhs)

/-! ### Blockwise `k`-wise indistinguishability and blockwise LP duality -/

/-- Two distributions on `Fin N → Bool` are blockwise `k`-wise indistinguishable (under block
map `blk : Fin N → Fin m`) if all marginals on unions of at most `k` blocks agree. -/
@[expose] def BlockKIndistinguishable {N m : ℕ} (blk : Fin N → Fin m) (k : ℕ)
    (μ ν : PMF (Fin N → Bool)) : Prop :=
  ∀ T : Finset (Fin m), T.card ≤ k →
    marginalPMF μ (Finset.univ.filter fun j => blk j ∈ T) =
      marginalPMF ν (Finset.univ.filter fun j => blk j ∈ T)

/-- A Boolean function is `ε`-fooled by blockwise `k`-wise indistinguishability. -/
@[expose] def FooledByBlockKIndist {N m : ℕ} (blk : Fin N → Fin m) (k : ℕ) (ε : ℝ)
    (f : BooleanFunction N) : Prop :=
  ∀ μ ν : PMF (Fin N → Bool), BlockKIndistinguishable blk k μ ν →
    |(μ.map f true).toReal - (ν.map f true).toReal| ≤ ε

/-- `blockCard` is monotone in the monomial support `S`. -/
theorem blockCard_mono {ι : Type*} {m : ℕ} (blk : ι → Fin m) {S T : Finset ι} (h : S ⊆ T) :
    blockCard blk S ≤ blockCard blk T :=
  Finset.card_le_card (Finset.image_subset_image h)

/-- Over `ℝ`, `lowBlockDegree blk D` equals the span of Fourier characters `χ_S` with
`blockCard blk S ≤ D`. -/
theorem lowBlockDegree_eq_span_chi {ι : Type*} {m : ℕ} (blk : ι → Fin m) (D : ℕ) :
    lowBlockDegree blk D =
      Submodule.span ℝ (chi ℝ '' {S : Finset ι | blockCard blk S ≤ D}) := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨S, hS, rfl⟩
    have hmon : monomial ℝ S =
        ∑ T ∈ S.powerset, (⅟2 ^ S.card * (-1) ^ T.card : ℝ) • chi ℝ T :=
      funext fun x => by
        have hc (T : Finset ι) : (-1 : ℝ) ^ T.card = chi ℝ T (fun _ => true) := by simp [chi]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          monomial_apply]
        rw [Finset.sum_congr rfl fun T _ => by rw [hc, mul_comm],
          sum_powerset_chi_mul_chi (R := ℝ) S x fun _ => true]
        split_ifs <;> simp
    rw [hmon]
    exact Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ <|
      Submodule.subset_span ⟨T, (blockCard_mono blk (Finset.mem_powerset.mp hT)).trans hS, rfl⟩
  · rintro _ ⟨S, hS, rfl⟩
    have hchi : chi ℝ S = ∑ T ∈ S.powerset, ((-2 : ℝ) ^ T.card) • monomial ℝ T := by
      funext x
      have hprod : chi ℝ S x = ∏ i ∈ S, ((-2 : ℝ) * bitVal ℝ (x i) + 1) := by
        simp only [chi]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [neg_one_pow_toNat_eq_one_sub_two_mul_bitVal]
        ring
      rw [hprod, Finset.prod_add]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_const_one, mul_one,
        monomial, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hchi]
    exact Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ <|
      Submodule.subset_span ⟨T, (blockCard_mono blk (Finset.mem_powerset.mp hT)).trans hS, rfl⟩

/-- `lowBlockDegree` is monotone in `D`. -/
theorem lowBlockDegree_mono {ι : Type*} {m : ℕ} (blk : ι → Fin m) {D E : ℕ} (hDE : D ≤ E) :
    lowBlockDegree blk D ≤ lowBlockDegree blk E :=
  Submodule.span_mono (Set.image_mono fun _ hS => hS.trans hDE)

/-- Every function on `Fin N → Bool` belongs to `lowBlockDegree blk m`. -/
theorem mem_lowBlockDegree_m {N m : ℕ} (blk : Fin N → Fin m) (f : (Fin N → Bool) → ℝ) :
    f ∈ lowBlockDegree blk m := by
  have h1 : f ∈ lowDegree ℝ (Fin N) N := by
    simpa only [Fintype.card_fin] using mem_lowDegree_self f
  refine (Submodule.span_le.mpr ?_) h1
  rintro _ ⟨S, -, rfl⟩
  refine Submodule.subset_span ⟨S, ?_, rfl⟩
  exact (Finset.card_le_univ (S.image blk)).trans_eq (Fintype.card_fin m)

/-- Attainment of `approxBlockDegree`. -/
theorem exists_mem_lowBlockDegree_approxBlockDegree {N m : ℕ} (blk : Fin N → Fin m)
    (ε : ℝ≥0) (f : BooleanFunction N) :
    ∃ g ∈ lowBlockDegree blk (approxBlockDegree blk ε f),
      ∀ x, |g x - bitVal ℝ (f x)| ≤ ε :=
  Nat.sInf_mem (s := {D | ∃ g ∈ lowBlockDegree blk D, ∀ x, |g x - bitVal ℝ (f x)| ≤ ε})
    ⟨m, fun x => bitVal ℝ (f x), mem_lowBlockDegree_m blk _, fun x => by simp⟩

/-- Upper bound on `approxBlockDegree` from an explicit witness. -/
theorem approxBlockDegree_le_of_mem {N m : ℕ} (blk : Fin N → Fin m) {ε : ℝ≥0}
    {f : BooleanFunction N} {g : (Fin N → Bool) → ℝ} {D : ℕ}
    (hg : g ∈ lowBlockDegree blk D) (h : ∀ x, |g x - bitVal ℝ (f x)| ≤ ε) :
    approxBlockDegree blk ε f ≤ D :=
  Nat.sInf_le ⟨g, hg, h⟩

/-- Blockwise `k`-wise indistinguishability is equivalent to matching all Fourier characters
touching at most `k` blocks. -/
theorem blockKIndistinguishable_iff_expect_chi {N m : ℕ} (blk : Fin N → Fin m) (k : ℕ)
    (μ ν : PMF (Fin N → Bool)) :
    BlockKIndistinguishable blk k μ ν ↔
      ∀ S : Finset (Fin N), blockCard blk S ≤ k →
        pmfExpect μ (chi ℝ S) = pmfExpect ν (chi ℝ S) := by
  constructor
  · intro h S hS
    have hsub : S ⊆ Finset.univ.filter fun j => blk j ∈ S.image blk := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem blk hj⟩
    exact (marginalPMF_eq_iff_expect_chi μ ν _).mp (h (S.image blk) hS) S hsub
  · intro h T hT
    refine (marginalPMF_eq_iff_expect_chi μ ν _).mpr fun S hS => ?_
    refine h S ?_
    have himg : S.image blk ⊆ T := by
      intro b hb
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp (hS hjS)).2
    exact (Finset.card_le_card himg).trans hT

/-- Blockwise duality: `f` is `ε`-fooled by blockwise
`k`-wise indistinguishability iff its `(ε/2)`-approximate block degree is at most `k`. -/
theorem approxBlockDegree_le_iff_fooledByBlockKIndist {N m : ℕ} (blk : Fin N → Fin m)
    (f : BooleanFunction N) (k : ℕ) (ε : ℝ≥0) :
    FooledByBlockKIndist blk k ε f ↔ approxBlockDegree blk (ε / 2) f ≤ k := by
  let J := {S : Finset (Fin N) // blockCard blk S ≤ k}
  let b : J → (Fin N → Bool) → ℝ := fun S => chi ℝ S.1
  have hspan : Submodule.span ℝ (Set.range b) = lowBlockDegree blk k := by
    rw [lowBlockDegree_eq_span_chi]
    congr 1
    ext g
    simp [b, J]
  have h1 : (1 : (Fin N → Bool) → ℝ) ∈ Submodule.span ℝ (Set.range b) := by
    rw [hspan]
    exact Submodule.subset_span ⟨∅, by simp [blockCard], monomial_empty⟩
  have hlp := exists_approx_iff_forall_pmf_abs_expect_sub_le b h1
    (fun x => bitVal ℝ (f x)) (ε : ℝ)
  rw [hspan] at hlp
  have hlhs : (∃ p ∈ lowBlockDegree blk k, ∀ x, |p x - bitVal ℝ (f x)| ≤ (ε : ℝ) / 2) ↔
      approxBlockDegree blk (ε / 2) f ≤ k := by
    constructor
    · rintro ⟨p, hp, hpf⟩
      exact approxBlockDegree_le_of_mem blk hp fun x => by
        simpa [NNReal.coe_div, NNReal.coe_ofNat] using hpf x
    · intro hle
      obtain ⟨p, hp, hpf⟩ := exists_mem_lowBlockDegree_approxBlockDegree blk (ε / 2) f
      exact ⟨p, lowBlockDegree_mono blk hle hp, fun x => by
        simpa [NNReal.coe_div, NNReal.coe_ofNat] using hpf x⟩
  have hrhs : (∀ μ ν : PMF (Fin N → Bool), (∀ j : J, pmfExpect μ (b j) = pmfExpect ν (b j)) →
      |pmfExpect μ (fun x => bitVal ℝ (f x)) - pmfExpect ν (fun x => bitVal ℝ (f x))| ≤ ε) ↔
      FooledByBlockKIndist blk k ε f := by
    simp only [FooledByBlockKIndist, pmfExpect_bitVal, blockKIndistinguishable_iff_expect_chi,
      b, J, Subtype.forall]
  exact hrhs.symm.trans (hlp.symm.trans hlhs)

/-! ### Polynomial error reduction for approximate degree -/

/-- Binomial majority polynomial `M_t(u) = ∑_{j = t + 1}^{2t + 1} C(2t+1, j) u^j (1 - u)^{2t+1-j}`
for error amplification of `1/3`-approximating polynomials. -/
private noncomputable def majPoly (t : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
    ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j)

private theorem majPoly_nonneg (t : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ majPoly t u := by
  refine Finset.sum_nonneg fun j _ => ?_
  have : 0 ≤ 1 - u := by linarith
  positivity

private theorem majPoly_symm (t : ℕ) (u : ℝ) : majPoly t (1 - u) = 1 - majPoly t u := by
  have hbin : ∑ j ∈ Finset.range (2 * t + 2),
      ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) = 1 := by
    have h := add_pow u (1 - u) (2 * t + 1)
    rw [add_sub_cancel, one_pow] at h
    have hsum : ∑ j ∈ Finset.range (2 * t + 2),
        ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) =
        ∑ m ∈ Finset.range (2 * t + 1 + 1),
          u ^ m * (1 - u) ^ (2 * t + 1 - m) * ((2 * t + 1).choose m : ℝ) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, ← h]
  have hsplit : Finset.range (2 * t + 2) =
      Finset.Icc 0 t ∪ Finset.Icc (t + 1) (2 * t + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 0 t) (Finset.Icc (t + 1) (2 * t + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2; omega
  rw [hsplit, Finset.sum_union hdisj] at hbin
  have hlow : majPoly t (1 - u) =
      ∑ j ∈ Finset.Icc 0 t,
        ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) := by
    rw [majPoly]
    refine Finset.sum_nbij' (fun j => 2 * t + 1 - j) (fun j => 2 * t + 1 - j)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj; omega)
      (fun j hj => ?_)
    have hj' := Finset.mem_Icc.mp hj
    have hsub : 2 * t + 1 - (2 * t + 1 - j) = j := by omega
    rw [Nat.choose_symm (by omega), hsub, sub_sub_cancel]
    ring
  rw [hlow]
  change _ = 1 - ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1), _
  linarith

private theorem majPoly_le_of_le (t : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2 / 5) :
    majPoly t u ≤ (24 / 25 : ℝ) ^ t := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hterm : ∀ j ∈ Finset.Icc (t + 1) (2 * t + 1),
      u ^ j * (1 - u) ^ (2 * t + 1 - j) ≤ (6 / 25 : ℝ) ^ t * (2 / 5 : ℝ) := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hsplit : u ^ j * (1 - u) ^ (2 * t + 1 - j) =
        (u * (1 - u)) ^ (2 * t + 1 - j) * u ^ (2 * j - (2 * t + 1)) := by
      rw [mul_pow, mul_right_comm, ← pow_add]
      congr 2; omega
    have hprod : u * (1 - u) ≤ 6 / 25 := by nlinarith
    have hprod_nn : 0 ≤ u * (1 - u) := mul_nonneg hu0 h1u
    have hpow1 : (u * (1 - u)) ^ (2 * t + 1 - j) ≤ (6 / 25 : ℝ) ^ (2 * t + 1 - j) :=
      pow_le_pow_left₀ hprod_nn hprod _
    have hpow2 : u ^ (2 * j - (2 * t + 1)) ≤ (2 / 5 : ℝ) ^ (2 * j - (2 * t + 1)) :=
      pow_le_pow_left₀ hu0 hu _
    have hbase : (2 / 5 : ℝ) ^ (2 * j - (2 * t + 1)) ≤
        (6 / 25 : ℝ) ^ (j - (t + 1)) * (2 / 5 : ℝ) := by
      have hexp : 2 * j - (2 * t + 1) = 2 * (j - (t + 1)) + 1 := by omega
      rw [hexp, pow_succ, pow_mul]
      gcongr
      norm_num
    calc
      u ^ j * (1 - u) ^ (2 * t + 1 - j)
        = (u * (1 - u)) ^ (2 * t + 1 - j) * u ^ (2 * j - (2 * t + 1)) := hsplit
      _ ≤ (6 / 25 : ℝ) ^ (2 * t + 1 - j) * (2 / 5 : ℝ) ^ (2 * j - (2 * t + 1)) :=
          mul_le_mul hpow1 hpow2 (pow_nonneg hu0 _) (by positivity)
      _ ≤ (6 / 25 : ℝ) ^ (2 * t + 1 - j) * ((6 / 25 : ℝ) ^ (j - (t + 1)) * (2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = (6 / 25 : ℝ) ^ ((2 * t + 1 - j) + (j - (t + 1))) * (2 / 5 : ℝ) := by
          rw [← mul_assoc, ← pow_add]
      _ = (6 / 25 : ℝ) ^ t * (2 / 5 : ℝ) := by congr 2; omega
  calc
    majPoly t u
      ≤ ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
          ((2 * t + 1).choose j : ℝ) * ((6 / 25 : ℝ) ^ t * (2 / 5 : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.Icc (t + 1) (2 * t + 1), ((2 * t + 1).choose j : ℝ)) *
          ((6 / 25 : ℝ) ^ t * (2 / 5 : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (2 * t + 1) * ((6 / 25 : ℝ) ^ t * (2 / 5 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : Finset.Icc (t + 1) (2 * t + 1) ⊆ Finset.range (2 * t + 2) := by
          intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        calc
          ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1), ((2 * t + 1).choose j : ℝ)
            ≤ ∑ j ∈ Finset.range (2 * t + 2), ((2 * t + 1).choose j : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
          _ = (2 : ℝ) ^ (2 * t + 1) := by
              exact_mod_cast Nat.sum_range_choose (2 * t + 1)
    _ = (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ t := by
        rw [pow_succ, pow_mul]
        have : (2 : ℝ) ^ 2 * (6 / 25 : ℝ) = 24 / 25 := by norm_num
        calc
          ((2 : ℝ) ^ 2) ^ t * 2 * ((6 / 25 : ℝ) ^ t * (2 / 5 : ℝ))
            = (2 * (2 / 5 : ℝ)) * ((2 : ℝ) ^ 2 * (6 / 25 : ℝ)) ^ t := by
              rw [mul_pow]; ring
          _ = (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ t := by rw [this]; norm_num
    _ ≤ (24 / 25 : ℝ) ^ t := by
        have : (0 : ℝ) ≤ (24 / 25 : ℝ) ^ t := by positivity
        linarith

/-- **Polynomial error reduction for approximate degree**: for any target error `δ > 0`, there is
a constant factor `C` (independent of `n` and `f`) such that
`deg̃_δ[f] ≤ C · deg̃_{1/3}[f]`. -/
theorem exists_const_approxDegree_error_reduction {δ : ℝ≥0} (hδ : 0 < (δ : ℝ)) :
    ∃ C : ℕ, ∀ {n : ℕ} (f : BooleanFunction n), approxDegree δ f ≤ C * approxDeg f := by
  have hlt : (24 / 25 : ℝ) < 1 := by norm_num
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 24 / 25) hlt
  obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  refine ⟨2 * t + 1, fun {n} f => ?_⟩
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : ℝ≥0)) (f := f)
  let q : (Fin n → Bool) → ℝ := fun x => (p x + 1 / 3) * (3 / 5)
  have hq_mem : q ∈ lowDegree ℝ (Fin n) (approxDeg f) := by
    have hqeq : q = (3 / 5 : ℝ) • (p + fun _ => (1 / 3 : ℝ)) := by
      funext x; simp [q]; ring
    rw [hqeq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hp (const_mem_lowDegree _ _))
  let r : (Fin n → Bool) → ℝ := fun x => majPoly t (q x)
  have hr_mem : r ∈ lowDegree ℝ (Fin n) ((2 * t + 1) * approxDeg f) := by
    have hreq : r = ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
        ((2 * t + 1).choose j : ℝ) • (q ^ j * (1 - q) ^ (2 * t + 1 - j)) := by
      funext x
      simp [r, majPoly, mul_assoc]
    rw [hreq]
    refine sum_mem_lowDegree _ fun j hj => Submodule.smul_mem _ _ ?_
    have hj' := Finset.mem_Icc.mp hj
    have h1 := pow_mem_lowDegree hq_mem j
    have h2 := pow_mem_lowDegree (one_sub_mem_lowDegree hq_mem) (2 * t + 1 - j)
    have hdeg : j * approxDeg f + (2 * t + 1 - j) * approxDeg f = (2 * t + 1) * approxDeg f := by
      rw [← add_mul]; congr 1; omega
    exact hdeg ▸ mul_mem_lowDegree h1 h2
  refine approxDegree_le_of_mem_lowDegree hr_mem fun x => ?_
  have hx := hpf x
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hx
  cases hfx : f x
  · rw [hfx] at hx
    rw [bitVal_false] at hx ⊢
    have hq0 : 0 ≤ q x := by simp only [q]; linarith [(abs_le.mp hx).1]
    have hq25 : q x ≤ 2 / 5 := by simp only [q]; linarith [(abs_le.mp hx).2]
    have hr0 : 0 ≤ r x := majPoly_nonneg t hq0 (by linarith)
    have hrle : r x ≤ (24 / 25 : ℝ) ^ t := majPoly_le_of_le t hq0 hq25
    rw [sub_zero, abs_of_nonneg hr0]
    exact hrle.trans ht.le
  · rw [hfx] at hx
    rw [bitVal_true] at hx ⊢
    have hq35 : 3 / 5 ≤ q x := by simp only [q]; linarith [(abs_le.mp hx).1]
    have hq1 : q x ≤ 1 := by simp only [q]; linarith [(abs_le.mp hx).2]
    have h1q0 : 0 ≤ 1 - q x := by linarith
    have h1q25 : 1 - q x ≤ 2 / 5 := by linarith
    have hsym := majPoly_symm t (q x)
    have hr1 : r x ≤ 1 := by
      have hnn := majPoly_nonneg t h1q0 (by linarith)
      have hrx : majPoly t (1 - q x) = 1 - r x := hsym
      linarith
    have hsub_le : 1 - r x ≤ (24 / 25 : ℝ) ^ t := by
      rw [← hsym]
      exact majPoly_le_of_le t h1q0 h1q25
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hsub_le.trans ht.le

/-! ### Blockwise degree inequalities and permutation characterization -/

/-- Exact approximate degree of `parityOn S` for any `ε < 1/2`: `deg̃_ε(parityOn S) = |S|`. -/
theorem approxDegree_parityOn {n : ℕ} (S : Finset (Fin n)) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    approxDegree ε (parityOn S) = S.card := by
  refine le_antisymm ?_ ?_
  · refine approxDegree_le_of_mem_lowDegree (p := fun x => bitVal ℝ (parityOn S x)) ?_
      (fun x => by simp)
    have h1 : (fun x => bitVal ℝ (parityOn S x)) = (2⁻¹ : ℝ) • (1 - chi ℝ S) := by
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
        chi_eq_signVal_parityOn, signVal_eq_one_sub_two_mul_bitVal]
      ring
    rw [h1]
    exact Submodule.smul_mem _ _ (one_sub_mem_lowDegree (chi_mem_lowDegree S))
  · by_contra hlt
    push Not at hlt
    obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := parityOn S)
    have hzero : fourierCoeff p S = 0 := fourierCoeff_eq_zero_of_mem_lowDegree hp hlt
    have hfcoeff : fourierCoeff (fun x => bitVal ℝ (parityOn S x)) S = -(1 / 2 : ℝ) := by
      have h1 : (fun x => bitVal ℝ (parityOn S x)) = (2⁻¹ : ℝ) • (1 - chi ℝ S) := by
        funext x
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
          chi_eq_signVal_parityOn, signVal_eq_one_sub_two_mul_bitVal]
        ring
      rw [h1, fourierCoeff]
      have hexp : 𝔼 x : Fin n → Bool,
          ((2⁻¹ : ℝ) • (1 - chi ℝ S)) x * chi ℝ S x =
          (2⁻¹ : ℝ) * (𝔼 x, chi ℝ S x - 𝔼 x, chi ℝ S x * chi ℝ S x) := by
        have hpt : ∀ x : Fin n → Bool,
            ((2⁻¹ : ℝ) • (1 - chi ℝ S)) x * chi ℝ S x =
            (2⁻¹ : ℝ) * (chi ℝ S x - chi ℝ S x * chi ℝ S x) := fun x => by
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring
        simp_rw [hpt, ← Finset.mul_expect, Finset.expect_sub_distrib]
      rw [hexp]
      have hsq : 𝔼 x : Fin n → Bool, chi ℝ S x * chi ℝ S x = 1 := by
        simp_rw [chi_mul_self]; simp
      have hS_ne : S ≠ ∅ := by
        intro h0; rw [h0, Finset.card_empty] at hlt; omega
      have hc0 : 𝔼 x : Fin n → Bool, chi ℝ S x = 0 := by
        have := expect_chi_mul_chi (ι := Fin n) (∅ : Finset (Fin n)) S
        simpa [chi_empty, hS_ne.symm] using this
      rw [hsq, hc0]
      norm_num
    have hdiff : |fourierCoeff (fun x => p x - bitVal ℝ (parityOn S x)) S| = 1 / 2 := by
      have hlin : fourierCoeff (fun x => p x - bitVal ℝ (parityOn S x)) S =
          fourierCoeff p S - fourierCoeff (fun x => bitVal ℝ (parityOn S x)) S := by
        simp only [fourierCoeff, sub_mul, Finset.expect_sub_distrib]
      rw [hlin, hzero, hfcoeff]
      norm_num
    have hbound : |fourierCoeff (fun x => p x - bitVal ℝ (parityOn S x)) S| ≤ ε := by
      calc
        |fourierCoeff (fun x => p x - bitVal ℝ (parityOn S x)) S|
          ≤ 𝔼 x, |p x - bitVal ℝ (parityOn S x)| := abs_fourierCoeff_le_expect_abs _ S
        _ ≤ 𝔼 _x : Fin n → Bool, (ε : ℝ) := Finset.expect_le_expect fun x _ => hpf x
        _ = ε := by simp
    linarith

/-- For any `k` and `m`, the `k`-block approximate degree is at most the approximate degree. -/
theorem approxBlockDegree_le_approxDegree {m k : ℕ} (ε : ℝ≥0)
    (f : BooleanFunction (m * k)) :
    approxBlockDegree (blockIndex (m := m) (k := k)) ε f ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  refine approxBlockDegree_le_of_mem (blockIndex (m := m) (k := k)) ?_ hpf
  refine (Submodule.span_le.mpr ?_) hp
  rintro _ ⟨S, hS, rfl⟩
  refine Submodule.subset_span ⟨S, ?_, rfl⟩
  exact Finset.card_image_le.trans hS

/-- The approximate degree is at most `k` times the `k`-block approximate degree. -/
theorem approxDegree_le_mul_approxBlockDegree {m k : ℕ} (hk : 0 < k) (ε : ℝ≥0)
    (f : BooleanFunction (m * k)) :
    approxDegree ε f ≤ k * approxBlockDegree (blockIndex (m := m) (k := k)) ε f := by
  obtain ⟨p, hp, hpf⟩ :=
    exists_mem_lowBlockDegree_approxBlockDegree (blockIndex (m := m) (k := k)) ε f
  refine approxDegree_le_of_mem_lowDegree ?_ hpf
  refine (Submodule.span_le.mpr ?_) hp
  rintro _ ⟨S, hS, rfl⟩
  refine Submodule.subset_span ⟨S, ?_, rfl⟩
  have hsub : S ⊆ (S.image (blockIndex (m := m) (k := k))).biUnion
      fun b => Finset.univ.filter fun j : Fin (m * k) => blockIndex j = b := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨blockIndex j, Finset.mem_image_of_mem _ hj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfib : ∀ b : Fin m,
      (Finset.univ.filter fun j : Fin (m * k) => blockIndex j = b).card ≤ k := by
    intro b
    have hinj : (Finset.univ.filter fun j : Fin (m * k) => blockIndex j = b) ⊆
        (Finset.univ : Finset (Fin k)).image fun r =>
          ⟨b.1 * k + r.1, by nlinarith [b.2, r.2]⟩ := by
      intro j hj
      have hb : j.1 / k = b.1 := congrArg Fin.val (Finset.mem_filter.mp hj).2
      refine Finset.mem_image.mpr ⟨⟨j.1 % k, Nat.mod_lt j.1 hk⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp
      have := Nat.div_add_mod j.1 k
      rw [hb] at this
      linarith
    exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp))
  calc
    S.card ≤ ((S.image (blockIndex (m := m) (k := k))).biUnion
        fun b => Finset.univ.filter fun j : Fin (m * k) => blockIndex j = b).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ b ∈ S.image (blockIndex (m := m) (k := k)),
        (Finset.univ.filter fun j : Fin (m * k) => blockIndex j = b).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ S.image (blockIndex (m := m) (k := k)), k := Finset.sum_le_sum fun b _ => hfib b
    _ = (S.image (blockIndex (m := m) (k := k))).card * k := by simp
    _ ≤ k * approxBlockDegree (blockIndex (m := m) (k := k)) ε f := by
      rw [mul_comm]; exact Nat.mul_le_mul_left k hS

/-- Comparison chain between `1/3`-approximate degree and `k`-block approximate degree:
`deg̃[f] < m → bdeg̃_k[f] < m → deg̃[f] ≤ m * k - k`. -/
theorem blockwise_implication_chain {m k : ℕ} (hk : 0 < k) (f : BooleanFunction (m * k)) :
    (approxDeg f < m → approxBlockDegree (blockIndex (m := m) (k := k)) (1 / 3 : ℝ≥0) f < m) ∧
    (approxBlockDegree (blockIndex (m := m) (k := k)) (1 / 3 : ℝ≥0) f < m →
      approxDeg f ≤ m * k - k) := by
  constructor
  · intro h; exact (approxBlockDegree_le_approxDegree (1 / 3) f).trans_lt h
  · intro h
    have hle : approxBlockDegree (blockIndex (m := m) (k := k)) (1 / 3 : ℝ≥0) f ≤ m - 1 :=
      Nat.le_pred_of_lt h
    calc
      approxDeg f ≤ k * approxBlockDegree (blockIndex (m := m) (k := k)) (1 / 3 : ℝ≥0) f :=
        approxDegree_le_mul_approxBlockDegree hk (1 / 3) f
      _ ≤ k * (m - 1) := Nat.mul_le_mul_left k hle
      _ = m * k - k := by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]

/-- Permutation characterization of low-degree functions: for `k ≥ 1`, a real function `g` on
`Fin (m * k) → Bool` has total degree `< m` if and only if for every coordinate permutation `π`,
its `π`-relabeled `k`-block degree is `< m`. -/
theorem mem_lowDegree_pred_iff_forall_perm_lowBlockDegree {m k : ℕ} (hk : 0 < k) (hm : 0 < m)
    (g : (Fin (m * k) → Bool) → ℝ) :
    g ∈ lowDegree ℝ (Fin (m * k)) (m - 1) ↔
      ∀ π : Equiv.Perm (Fin (m * k)),
        g ∈ lowBlockDegree (blockIndex (m := m) (k := k) ∘ π) (m - 1) := by
  constructor
  · intro hg π
    refine (Submodule.span_le.mpr ?_) hg
    rintro _ ⟨S, hS, rfl⟩
    exact Submodule.subset_span ⟨S, Finset.card_image_le.trans hS, rfl⟩
  · intro hall
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    by_contra hne
    -- Since `|S| ≥ m`, pick `m` distinct elements of `S` and map them to distinct blocks.
    have hmS : m ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hmS
    let rep : Fin m ↪ Fin (m * k) :=
      ⟨fun b => ⟨b.1 * k, by nlinarith [b.2]⟩, fun a b h => Fin.ext <| by
        have := congrArg Fin.val h; dsimp at this; exact Nat.eq_of_mul_eq_mul_right hk this⟩
    let R : Finset (Fin (m * k)) := Finset.univ.image rep
    have hRcard : R.card = m := by
      rw [Finset.card_image_of_injective _ rep.injective, Finset.card_univ, Fintype.card_fin]
    have heqcard : T.card = R.card := hTcard.trans hRcard.symm
    -- Build a permutation `π` sending `T` onto `R`.
    have hcompcard : (Tᶜ : Finset (Fin (m * k))).card = (Rᶜ : Finset (Fin (m * k))).card := by
      rw [Finset.card_compl, Finset.card_compl, heqcard]
    let eT : T ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact heqcard)
    let eC : (Tᶜ : Finset (Fin (m * k))) ≃ (Rᶜ : Finset (Fin (m * k))) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcompcard)
    let π : Equiv.Perm (Fin (m * k)) :=
      { toFun := fun i => if h : i ∈ T then (eT ⟨i, h⟩).1 else (eC ⟨i, Finset.mem_compl.mpr h⟩).1
        invFun := fun j => if h : j ∈ R then (eT.symm ⟨j, h⟩).1
          else (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ T
          · simp [h, (eT ⟨i, h⟩).2]
          · have hnr : (eC ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ R :=
              Finset.mem_compl.mp (eC ⟨i, Finset.mem_compl.mpr h⟩).2
            simp [h, hnr]
        right_inv := fun j => by
          by_cases h : j ∈ R
          · simp [h, (eT.symm ⟨j, h⟩).2]
          · have hnt : (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ T :=
              Finset.mem_compl.mp (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).2
            simp [h, hnt] }
    have hSfull : blockCard (blockIndex (m := m) (k := k) ∘ π) S = m := by
      refine le_antisymm ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) ?_
      have hsurj : Finset.univ ⊆ S.image (blockIndex (m := m) (k := k) ∘ π) := by
        intro b _
        have hrb : rep b ∈ R := Finset.mem_image_of_mem rep (Finset.mem_univ b)
        let i := (eT.symm ⟨rep b, hrb⟩).1
        have hiT : i ∈ T := (eT.symm ⟨rep b, hrb⟩).2
        refine Finset.mem_image.mpr ⟨i, hTS hiT, ?_⟩
        simp only [Function.comp_apply, π, Equiv.coe_fn_mk, hiT, ↓reduceDIte, i]
        ext
        have : (eT ⟨(eT.symm ⟨rep b, hrb⟩).1, hiT⟩).1 = rep b := by
          exact congrArg Subtype.val (eT.apply_symm_apply ⟨rep b, hrb⟩)
        rw [blockIndex, this]
        exact Nat.mul_div_cancel b.1 hk
      simpa [blockCard] using Finset.card_le_card hsurj
    -- Every element of `lowBlockDegree (blockIndex ∘ π) (m - 1)` has zero `S`-th Fourier coeff.
    have hzeroV : ∀ h ∈ lowBlockDegree (blockIndex (m := m) (k := k) ∘ π) (m - 1),
        fourierCoeff h S = 0 := by
      intro h hh
      rw [lowBlockDegree_eq_span_chi] at hh
      induction hh using Submodule.span_induction with
      | mem f₀ hf₀ =>
        obtain ⟨U, hU, rfl⟩ := hf₀
        change blockCard (blockIndex (m := m) (k := k) ∘ π) U ≤ m - 1 at hU
        rw [fourierCoeff_chi]
        have hneU : U ≠ S := fun hUS => by subst hUS; rw [hSfull] at hU; omega
        simp [hneU]
      | zero => simp [fourierCoeff]
      | add f₁ f₂ _ _ ih₁ ih₂ =>
        change fourierCoeff (fun x => f₁ x + f₂ x) S = 0
        simp only [fourierCoeff, add_mul, Finset.expect_add_distrib]
        exact (by rw [ih₁, ih₂, add_zero] : fourierCoeff f₁ S + fourierCoeff f₂ S = 0)
      | smul c f₁ _ ih =>
        change fourierCoeff (fun x => c * f₁ x) S = 0
        simp only [fourierCoeff, mul_assoc, ← Finset.mul_expect]
        exact (by rw [ih, mul_zero] : c * fourierCoeff f₁ S = 0)
    exact hne (hzeroV g (hall π))


end CslibFrontier.QueryComplexity
