module

public import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
public import CslibFrontier.Foundations.BooleanAnalysis.SpectralSample
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Probability.EntropyConcentration
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier entropy, affine subspaces on the Boolean cube, and tensorization

This module develops foundational tools in Fourier analysis of Boolean functions concerning the
spectral sample distribution `S ↦ f̂(S)²`:

* Shannon Fourier entropy `fourierEntropy`, Fourier min-entropy `fourierMinEntropy`, and Rényi
  Fourier entropy `renyiFourierEntropy`, together with their comparison inequalities and the
  degree bound `fourierEntropy f ≤ 2 * totalDegree (signVal ∘ f)`.
* Affine subspaces `AffineSubspaceCube` of the Boolean cube `ι → Bool` viewed over `𝔽₂`, with
  Parseval duality `|dir| * |annihilator| = 2 ^ n`, explicit Fourier coefficients of affine
  subspace indicators, and unit spectral norm `spectralNorm H.indicator = 1`.
* Blockwise tensorization `tensorBool` of Boolean functions, multiplicative factorization of
  Fourier coefficients, and exact additivity of Fourier entropy under tensorization.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.fourierEntropy`: Shannon entropy of the spectral
  sample in bits.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierMinEntropy`: min-entropy of the spectral
  sample in bits.
* `CslibFrontier.Foundations.BooleanAnalysis.renyiFourierEntropy`: order-`α` Rényi entropy of
  the spectral sample.
* `CslibFrontier.Foundations.BooleanAnalysis.spectralNorm`: `ℓ₁` Fourier spectral norm.
* `CslibFrontier.Foundations.BooleanAnalysis.AffineSubspaceCube`: nonempty affine subspaces of
  the Boolean cube.
* `CslibFrontier.Foundations.BooleanAnalysis.tensorBool`: `M`-fold multiplicative tensorization
  of a Boolean function.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.fourierMinEntropy_le_fourierEntropy`:
  `fourierMinEntropy f ≤ fourierEntropy f`.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierMinEntropy_le_renyiFourierEntropy`,
  `renyiFourierEntropy_le_mul_fourierMinEntropy`: sandwich bounds between Fourier min-entropy
  and order-`(1 + δ)` Rényi Fourier entropy.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierEntropy_le_two_mul_totalDegree`:
  `fourierEntropy f ≤ 2 * totalDegree (signVal ∘ f)`.
* `CslibFrontier.Foundations.BooleanAnalysis.AffineSubspaceCube.fourierCoeff_indicator`,
  `AffineSubspaceCube.spectralNorm_indicator`: exact Fourier expansion and unit spectral norm
  of affine subspace indicators.
* `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff_tensorBool`,
  `fourierEntropy_tensorBool`: factorization of Fourier coefficients and additivity of Fourier
  entropy under tensorization.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset
open Cslib.BitString
open Cslib.Probability.PMF
open scoped BigOperators

section FourierEntropies

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shannon Fourier entropy of a Boolean function `f`, defined as the Shannon entropy (in bits) of
`Cslib.BitString.spectralSample f`. -/
noncomputable def fourierEntropy (f : (ι → Bool) → Bool) : ℝ :=
  Cslib.Probability.PMF.entropy (spectralSample f)

/-- Fourier min-entropy of a Boolean function `f`, defined as the min-entropy (in bits) of
`Cslib.BitString.spectralSample f`. -/
noncomputable def fourierMinEntropy (f : (ι → Bool) → Bool) : ℝ :=
  Cslib.Probability.PMF.minEntropy (spectralSample f)

/-- Rényi Fourier entropy of order `α`, summed over the Fourier support of `f`. -/
noncomputable def renyiFourierEntropy (α : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  (1 - α)⁻¹ * Real.logb 2
    (∑ S with fourierCoeff (fun x => signVal (f x)) S ≠ 0,
      |fourierCoeff (fun x => signVal (f x)) S| ^ (2 * α))

/-- Spectral norm `∑_S |ĝ(S)|` of a real-valued function on the Boolean cube. -/
noncomputable def spectralNorm (g : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, |fourierCoeff g S|

/-- The real value of the spectral sample at `S` is `f̂(S)²`. -/
theorem spectralSample_toReal (f : (ι → Bool) → Bool) (S : Finset ι) :
    (spectralSample f S).toReal = fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  rw [spectralSample_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Membership in the support of `spectralSample f` is equivalent to `f̂(S) ≠ 0`. -/
theorem mem_support_spectralSample_iff (f : (ι → Bool) → Bool) (S : Finset ι) :
    S ∈ (spectralSample f).support ↔ fourierCoeff (fun x => signVal (f x)) S ≠ 0 := by
  rw [PMF.mem_support_iff, spectralSample_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    sq_pos_iff]

/-- Fourier entropy is nonnegative. -/
theorem fourierEntropy_nonneg (f : (ι → Bool) → Bool) : 0 ≤ fourierEntropy f :=
  entropy_nonneg (spectralSample f)

/-- Fourier min-entropy is nonnegative. -/
theorem fourierMinEntropy_nonneg (f : (ι → Bool) → Bool) : 0 ≤ fourierMinEntropy f :=
  minEntropy_nonneg (spectralSample f)

/-- Fourier min-entropy never exceeds Fourier Shannon entropy. -/
theorem fourierMinEntropy_le_fourierEntropy (f : (ι → Bool) → Bool) :
    fourierMinEntropy f ≤ fourierEntropy f :=
  minEntropy_le_entropy (spectralSample f)

/-- Explicit sum formula for Fourier entropy in terms of Fourier coefficients. -/
theorem fourierEntropy_eq_sum (f : (ι → Bool) → Bool) :
    fourierEntropy f =
      ∑ S : Finset ι, fourierCoeff (fun x => signVal (f x)) S ^ 2 *
        (-Real.logb 2 (fourierCoeff (fun x => signVal (f x)) S ^ 2)) := by
  rw [fourierEntropy, entropy_eq_sum_surprisal]
  refine sum_congr rfl fun S _ => ?_
  rw [surprisal, spectralSample_toReal]

/-- A lower bound `r > 0` on some `|f̂(S)|` bounds `fourierMinEntropy f` above by
`2 * log₂ (1 / r)`. -/
theorem fourierMinEntropy_le_two_mul_logb_inv (f : (ι → Bool) → Bool) {r : ℝ} (hr : 0 < r)
    (S : Finset ι) (hS : r ≤ |fourierCoeff (fun x => signVal (f x)) S|) :
    fourierMinEntropy f ≤ 2 * Real.logb 2 (1 / r) := by
  have hne : fourierCoeff (fun x => signVal (f x)) S ≠ 0 :=
    abs_pos.mp (hr.trans_le hS)
  have hmem : S ∈ (spectralSample f).support := (mem_support_spectralSample_iff f S).2 hne
  have h1 : fourierMinEntropy f ≤ surprisal (spectralSample f) S :=
    minEntropy_le_surprisal (spectralSample f) hmem
  have hsq : r ^ 2 ≤ fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    rw [← sq_abs (fourierCoeff (fun x => signVal (f x)) S)]
    exact pow_le_pow_left₀ hr.le hS 2
  have hlog : Real.logb 2 (r ^ 2) ≤ Real.logb 2 (fourierCoeff (fun x => signVal (f x)) S ^ 2) :=
    Real.logb_le_logb_of_le one_lt_two (pow_pos hr 2) hsq
  calc fourierMinEntropy f
      ≤ -Real.logb 2 (fourierCoeff (fun x => signVal (f x)) S ^ 2) := by
        simpa [surprisal, spectralSample_toReal] using h1
    _ ≤ -Real.logb 2 (r ^ 2) := neg_le_neg hlog
    _ = 2 * Real.logb 2 (1 / r) := by
        rw [Real.logb_pow, one_div, Real.logb_inv]
        ring

/-- Every Boolean function has a Fourier coefficient attaining its min-entropy. -/
theorem exists_fourierCoeff_sq_eq_rpow_neg_fourierMinEntropy (f : (ι → Bool) → Bool) :
    ∃ S : Finset ι, fourierCoeff (fun x => signVal (f x)) S ≠ 0 ∧
      fourierCoeff (fun x => signVal (f x)) S ^ 2 = (2 : ℝ) ^ (-fourierMinEntropy f) := by
  obtain ⟨S, hS, hEq⟩ := exists_surprisal_eq_minEntropy (spectralSample f)
  have hne : fourierCoeff (fun x => signVal (f x)) S ≠ 0 :=
    (mem_support_spectralSample_iff f S).1 hS
  refine ⟨S, hne, ?_⟩
  have hpos : 0 < fourierCoeff (fun x => signVal (f x)) S ^ 2 := sq_pos_of_ne_zero hne
  have h1 : Real.logb 2 (fourierCoeff (fun x => signVal (f x)) S ^ 2) = -fourierMinEntropy f := by
    rw [fourierMinEntropy, ← hEq, surprisal, spectralSample_toReal, neg_neg]
  rw [← h1, Real.rpow_logb two_pos (by norm_num) hpos]

/-- Every squared Fourier coefficient is at most `2 ^ (-fourierMinEntropy f)`. -/
theorem fourierCoeff_sq_le_rpow_neg_fourierMinEntropy (f : (ι → Bool) → Bool) (S : Finset ι) :
    fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ (2 : ℝ) ^ (-fourierMinEntropy f) := by
  simpa [fourierMinEntropy, spectralSample_toReal] using
    toReal_apply_le_rpow_neg_minEntropy (spectralSample f) S

/-- For every `δ > 0`, the Rényi Fourier entropy of order `1 + δ` is at least the min-entropy. -/
theorem fourierMinEntropy_le_renyiFourierEntropy (f : (ι → Bool) → Bool) {δ : ℝ} (hδ : 0 < δ) :
    fourierMinEntropy f ≤ renyiFourierEntropy (1 + δ) f := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set supp : Finset (Finset ι) := univ.filter fun S => fourierCoeff F S ≠ 0
  have hM : ∀ S ∈ supp, fourierCoeff F S ^ 2 ≤ (2 : ℝ) ^ (-fourierMinEntropy f) :=
    fun S _ => fourierCoeff_sq_le_rpow_neg_fourierMinEntropy f S
  have hsum_eq : ∑ S ∈ supp, fourierCoeff F S ^ 2 = 1 := by
    rw [← sum_fourierCoeff_sq_signVal f]
    exact sum_filter_of_ne fun S _ h => by simpa [sq_eq_zero_iff] using h
  have hpow_le : ∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ)) ≤
      (2 : ℝ) ^ (-δ * fourierMinEntropy f) := by
    calc ∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ))
        = ∑ S ∈ supp, (fourierCoeff F S ^ 2) ^ (1 + δ) := by
          refine sum_congr rfl fun S _ => ?_
          rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          norm_cast
      _ = ∑ S ∈ supp, fourierCoeff F S ^ 2 * (fourierCoeff F S ^ 2) ^ δ := by
          refine sum_congr rfl fun S hS => ?_
          have hpos : 0 < fourierCoeff F S ^ 2 := sq_pos_of_ne_zero (mem_filter.1 hS).2
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ ∑ S ∈ supp, fourierCoeff F S ^ 2 * ((2 : ℝ) ^ (-fourierMinEntropy f)) ^ δ := by
          refine sum_le_sum fun S hS => ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sq_nonneg _) (hM S hS) hδ.le) (sq_nonneg _)
      _ = (∑ S ∈ supp, fourierCoeff F S ^ 2) * ((2 : ℝ) ^ (-fourierMinEntropy f)) ^ δ :=
          (sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ (-δ * fourierMinEntropy f) := by
          rw [hsum_eq, one_mul, ← Real.rpow_mul two_pos.le]
          ring_nf
  have hsum_pos : 0 < ∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ)) := by
    obtain ⟨S₀, hS₀, _⟩ := exists_fourierCoeff_sq_eq_rpow_neg_fourierMinEntropy f
    refine sum_pos' (fun S _ => Real.rpow_nonneg (abs_nonneg _) _)
      ⟨S₀, mem_filter.2 ⟨mem_univ _, hS₀⟩, Real.rpow_pos_of_pos (abs_pos.2 hS₀) _⟩
  have hlog : Real.logb 2 (∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ))) ≤
      -δ * fourierMinEntropy f := by
    calc Real.logb 2 (∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ)))
        ≤ Real.logb 2 ((2 : ℝ) ^ (-δ * fourierMinEntropy f)) :=
          Real.logb_le_logb_of_le one_lt_two hsum_pos hpow_le
      _ = -δ * fourierMinEntropy f := Real.logb_rpow two_pos (by norm_num)
  have hcoeff : (1 - (1 + δ))⁻¹ = -δ⁻¹ := by ring_nf
  rw [renyiFourierEntropy, hcoeff]
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (inv_nonneg.2 hδ.le)
  have hsimp : δ⁻¹ * -(-δ * fourierMinEntropy f) = fourierMinEntropy f := by
    field_simp [hδ.ne']
  linarith

/-- For every `δ > 0`, the Rényi Fourier entropy of order `1 + δ` is at most
`((1 + δ) / δ) * fourierMinEntropy f`. -/
theorem renyiFourierEntropy_le_mul_fourierMinEntropy (f : (ι → Bool) → Bool) {δ : ℝ} (hδ : 0 < δ) :
    renyiFourierEntropy (1 + δ) f ≤ ((1 + δ) / δ) * fourierMinEntropy f := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set supp : Finset (Finset ι) := univ.filter fun S => fourierCoeff F S ≠ 0
  obtain ⟨S₀, hS₀, hEq⟩ := exists_fourierCoeff_sq_eq_rpow_neg_fourierMinEntropy f
  have hS₀_mem : S₀ ∈ supp := mem_filter.2 ⟨mem_univ _, hS₀⟩
  have hterm : (2 : ℝ) ^ (-(1 + δ) * fourierMinEntropy f) ≤
      ∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ)) := by
    have hle := single_le_sum (f := fun S => |fourierCoeff F S| ^ (2 * (1 + δ)))
      (fun S _ => Real.rpow_nonneg (abs_nonneg _) _) hS₀_mem
    refine le_trans ?_ hle
    have hrew : |fourierCoeff F S₀| ^ (2 * (1 + δ)) = (fourierCoeff F S₀ ^ 2) ^ (1 + δ) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_cast
    rw [hrew, hEq, ← Real.rpow_mul two_pos.le]
    ring_nf
    exact le_rfl
  have hlog : -(1 + δ) * fourierMinEntropy f ≤
      Real.logb 2 (∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ))) := by
    calc -(1 + δ) * fourierMinEntropy f
        = Real.logb 2 ((2 : ℝ) ^ (-(1 + δ) * fourierMinEntropy f)) :=
          (Real.logb_rpow two_pos (by norm_num)).symm
      _ ≤ Real.logb 2 (∑ S ∈ supp, |fourierCoeff F S| ^ (2 * (1 + δ))) :=
          Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hterm
  have hcoeff : (1 - (1 + δ))⁻¹ = -δ⁻¹ := by ring_nf
  rw [renyiFourierEntropy, hcoeff]
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (inv_nonneg.2 hδ.le)
  have hsimp : δ⁻¹ * -(-(1 + δ) * fourierMinEntropy f) = ((1 + δ) / δ) * fourierMinEntropy f := by
    field_simp [hδ.ne']
  linarith

/-- Low-degree Fourier entropy bound: for every Boolean function `f`,
`fourierEntropy f ≤ 2 * totalDegree (signVal ∘ f)`, proved from Fourier granularity of
low-degree Boolean functions. -/
theorem fourierEntropy_le_two_mul_totalDegree (f : (ι → Bool) → Bool) :
    fourierEntropy f ≤ 2 * (totalDegree (fun x => signVal (f x)) : ℝ) := by
  set d : ℕ := totalDegree (fun x => signVal (f x))
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hmem : F ∈ lowDegree ℝ ι d := totalDegree_le_iff_mem_lowDegree.1 le_rfl
  rw [fourierEntropy_eq_sum]
  have hterm : ∀ S : Finset ι,
      fourierCoeff F S ^ 2 * (-Real.logb 2 (fourierCoeff F S ^ 2)) ≤
        fourierCoeff F S ^ 2 * (2 * (d : ℝ)) := by
    intro S
    by_cases h0 : fourierCoeff F S = 0
    · simp [h0]
    · obtain ⟨z, hz⟩ := exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f hmem S
      have hzne : z ≠ 0 := by
        intro h
        rw [h, Int.cast_zero, zero_div] at hz
        exact h0 hz
      have habs_ge : (2 : ℝ)⁻¹ ^ d ≤ |fourierCoeff F S| := by
        rw [hz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d - 1))]
        have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
        have hpow : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ d :=
          pow_le_pow_right₀ one_le_two (Nat.sub_le d 1)
        calc (2 : ℝ)⁻¹ ^ d = 1 / (2 : ℝ) ^ d := by rw [inv_pow, one_div]
          _ ≤ 1 / (2 : ℝ) ^ (d - 1) := one_div_le_one_div_of_le (by positivity) hpow
          _ ≤ |(z : ℝ)| / (2 : ℝ) ^ (d - 1) := div_le_div_of_nonneg_right hz1 (by positivity)
      have hsq_ge : (2 : ℝ) ^ (-(2 * (d : ℝ))) ≤ fourierCoeff F S ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d) habs_ge 2
        rw [sq_abs] at hsq
        have heq : ((2 : ℝ)⁻¹ ^ d) ^ 2 = (2 : ℝ) ^ (-(2 * (d : ℝ))) := by
          rw [← pow_mul, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
          congr 1
          push_cast
          ring
        rwa [heq] at hsq
      have hlog : -(2 * (d : ℝ)) ≤ Real.logb 2 (fourierCoeff F S ^ 2) := by
        calc -(2 * (d : ℝ)) = Real.logb 2 ((2 : ℝ) ^ (-(2 * (d : ℝ)))) :=
              (Real.logb_rpow two_pos (by norm_num)).symm
          _ ≤ Real.logb 2 (fourierCoeff F S ^ 2) :=
              Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hsq_ge
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  calc ∑ S : Finset ι, fourierCoeff F S ^ 2 * (-Real.logb 2 (fourierCoeff F S ^ 2))
      ≤ ∑ S : Finset ι, fourierCoeff F S ^ 2 * (2 * (d : ℝ)) := sum_le_sum fun S _ => hterm S
    _ = (∑ S : Finset ι, fourierCoeff F S ^ 2) * (2 * (d : ℝ)) := (sum_mul _ _ _).symm
    _ = 2 * (d : ℝ) := by rw [sum_fourierCoeff_sq_signVal f, one_mul]

end FourierEntropies

section AffineSubspaces

variable {ι : Type*}

/-- A nonempty affine subspace `shift + dir` of the Boolean cube `ι → Bool` viewed as an
`𝔽₂`-vector space via coordinatewise exclusive-or. -/
@[ext]
structure AffineSubspaceCube (ι : Type*) where
  /-- A point in the affine subspace. -/
  shift : ι → Bool
  /-- The underlying linear subspace (additive subgroup of `ι → Bool`). -/
  dir : AddSubgroup (ι → Bool)

namespace AffineSubspaceCube

/-- Membership in an affine subspace: `x ∈ H` iff `x + H.shift ∈ H.dir`. -/
def Mem (H : AffineSubspaceCube ι) (x : ι → Bool) : Prop :=
  x + H.shift ∈ H.dir

instance : Membership (ι → Bool) (AffineSubspaceCube ι) := ⟨Mem⟩

/-- Equational characterization of membership in an affine subspace. -/
theorem mem_iff (H : AffineSubspaceCube ι) (x : ι → Bool) :
    x ∈ H ↔ x + H.shift ∈ H.dir := Iff.rfl

private theorem bitvec_add_self (x : ι → Bool) : x + x = 0 :=
  funext fun i => by simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]

/-- Every affine subspace contains its shift representative. -/
theorem shift_mem (H : AffineSubspaceCube ι) : H.shift ∈ H := by
  rw [mem_iff, bitvec_add_self]
  exact H.dir.zero_mem

/-- Real-valued `{0, 1}` indicator function of an affine subspace. -/
noncomputable def indicator (H : AffineSubspaceCube ι) (x : ι → Bool) : ℝ :=
  by classical exact if x ∈ H then 1 else 0

variable [Fintype ι] [DecidableEq ι]

/-- The annihilator `H.dir⊥`: the set of characters identically `1` on `H.dir`. -/
noncomputable def annihilator (H : AffineSubspaceCube ι) : Finset (Finset ι) :=
  by classical exact univ.filter fun S => ∀ v ∈ H.dir, chi ℝ S v = 1

/-- The finset of elements of the direction subspace `H.dir`. -/
noncomputable def dirFinset (H : AffineSubspaceCube ι) : Finset (ι → Bool) :=
  by classical exact univ.filter fun v => v ∈ H.dir

/-- The finset of points in the affine subspace `H`. -/
noncomputable def carrierFinset (H : AffineSubspaceCube ι) : Finset (ι → Bool) :=
  by classical exact univ.filter fun x => x ∈ H

/-- The codimension of an affine subspace `H`, defined as `log₂ |H.annihilator|`. -/
noncomputable def codim (H : AffineSubspaceCube ι) : ℕ :=
  Nat.log 2 #H.annihilator

/-- The carrier and direction finsets of an affine subspace have equal cardinality. -/
theorem card_carrierFinset (H : AffineSubspaceCube ι) :
    #H.carrierFinset = #H.dirFinset := by
  classical
  refine Finset.card_bij (fun x _ => x + H.shift) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  · intro x₁ _ x₂ _ h
    exact add_right_cancel h
  · intro v hv
    refine ⟨v + H.shift, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_iff, add_assoc, bitvec_add_self, add_zero]
      exact (mem_filter.1 hv).2
    · rw [add_assoc, bitvec_add_self, add_zero]

/-- The direction subspace is nonempty. -/
theorem card_dirFinset_pos (H : AffineSubspaceCube ι) : 0 < #H.dirFinset := by
  classical
  exact card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, H.dir.zero_mem⟩⟩

/-- Character sum over a linear subspace: equals `|H.dir|` on `H.annihilator` and `0` outside. -/
theorem sum_dirFinset_chi (H : AffineSubspaceCube ι) (S : Finset ι) :
    ∑ v ∈ H.dirFinset, chi ℝ S v = if S ∈ H.annihilator then (#H.dirFinset : ℝ) else 0 := by
  classical
  split_ifs with hS
  · have h1 : ∀ v ∈ H.dirFinset, chi ℝ S v = 1 :=
      fun v hv => (mem_filter.1 hS).2 v (mem_filter.1 hv).2
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  · simp only [annihilator, mem_filter, mem_univ, true_and, not_forall] at hS
    obtain ⟨v₀, hv₀, hne⟩ := hS
    have hval : chi ℝ S v₀ = -1 := by
      have habs := abs_chi S v₀
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 habs with h | h
      · exact absurd h hne
      · exact h
    have hbij : ∑ v ∈ H.dirFinset, chi ℝ S (v + v₀) = ∑ v ∈ H.dirFinset, chi ℝ S v := by
      refine Finset.sum_bij (fun v _ => v + v₀) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro v hv
        exact mem_filter.2 ⟨mem_univ _, H.dir.add_mem (mem_filter.1 hv).2 hv₀⟩
      · intro v₁ _ v₂ _ h
        exact add_right_cancel h
      · intro v hv
        refine ⟨v + v₀, mem_filter.2 ⟨mem_univ _, H.dir.add_mem (mem_filter.1 hv).2 hv₀⟩, ?_⟩
        rw [add_assoc, bitvec_add_self, add_zero]
    have hneg : ∑ v ∈ H.dirFinset, chi ℝ S (v + v₀) = -(∑ v ∈ H.dirFinset, chi ℝ S v) := by
      calc ∑ v ∈ H.dirFinset, chi ℝ S (v + v₀)
          = ∑ v ∈ H.dirFinset, chi ℝ S v * chi ℝ S v₀ :=
            sum_congr rfl fun v _ => chi_add S v v₀
        _ = (∑ v ∈ H.dirFinset, chi ℝ S v) * (-1) := by rw [← sum_mul, hval]
        _ = -(∑ v ∈ H.dirFinset, chi ℝ S v) := by ring
    linarith

private theorem fourierCoeff_indicator_raw (H : AffineSubspaceCube ι) (S : Finset ι) :
    fourierCoeff H.indicator S =
      if S ∈ H.annihilator then chi ℝ S H.shift * (#H.dirFinset : ℝ) / 2 ^ Fintype.card ι
      else 0 := by
  classical
  rw [fourierCoeff_eq_sum]
  have hsum : ∑ x : ι → Bool, H.indicator x * chi ℝ S x =
      chi ℝ S H.shift * ∑ v ∈ H.dirFinset, chi ℝ S v := by
    calc ∑ x : ι → Bool, H.indicator x * chi ℝ S x
        = ∑ x ∈ H.carrierFinset, chi ℝ S x := by
          simp only [indicator, carrierFinset, ite_mul, one_mul, zero_mul, sum_filter]
      _ = ∑ v ∈ H.dirFinset, chi ℝ S (v + H.shift) := by
          refine Finset.sum_bij (fun x _ => x + H.shift) ?_ ?_ ?_ ?_
          · intro x hx
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
          · intro x₁ _ x₂ _ h
            exact add_right_cancel h
          · intro v hv
            refine ⟨v + H.shift, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
            · rw [mem_iff, add_assoc, bitvec_add_self, add_zero]
              exact (mem_filter.1 hv).2
            · rw [add_assoc, bitvec_add_self, add_zero]
          · intro x _
            rw [add_assoc, bitvec_add_self, add_zero]
      _ = ∑ v ∈ H.dirFinset, chi ℝ S H.shift * chi ℝ S v := by
          refine sum_congr rfl fun v _ => ?_
          rw [chi_add, mul_comm]
      _ = chi ℝ S H.shift * ∑ v ∈ H.dirFinset, chi ℝ S v := (mul_sum _ _ _).symm
  rw [hsum, sum_dirFinset_chi]
  split_ifs <;> ring

/-- Parseval duality for affine subspaces: `|H.dir| * |H.annihilator| = 2 ^ n`. -/
theorem card_dir_mul_card_annihilator (H : AffineSubspaceCube ι) :
    #H.dirFinset * #H.annihilator = 2 ^ Fintype.card ι := by
  classical
  have hparseval : 𝔼 x, H.indicator x ^ 2 = ∑ S : Finset ι, fourierCoeff H.indicator S ^ 2 :=
    expect_sq_eq_sum_fourierCoeff_sq H.indicator
  have hlhs : 𝔼 x, H.indicator x ^ 2 = (#H.dirFinset : ℝ) / 2 ^ Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool]
    have hsq : ∑ x : ι → Bool, H.indicator x ^ 2 = (#H.carrierFinset : ℝ) := by
      simp only [indicator, carrierFinset]
      rw [← sum_boole]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> norm_num
    rw [hsq, card_carrierFinset]
    push_cast
    rfl
  have hrhs : ∑ S : Finset ι, fourierCoeff H.indicator S ^ 2 =
      (#H.annihilator : ℝ) * ((#H.dirFinset : ℝ) / 2 ^ Fintype.card ι) ^ 2 := by
    have hterm : ∀ S : Finset ι, fourierCoeff H.indicator S ^ 2 =
        if S ∈ H.annihilator then ((#H.dirFinset : ℝ) / 2 ^ Fintype.card ι) ^ 2 else 0 := by
      intro S
      rw [fourierCoeff_indicator_raw]
      split_ifs
      · rw [mul_div_assoc, mul_pow, ← sq_abs, abs_chi, one_pow, one_mul]
      · norm_num
    simp_rw [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  rw [hlhs, hrhs] at hparseval
  have hpos : (0 : ℝ) < (#H.dirFinset : ℝ) / 2 ^ Fintype.card ι :=
    div_pos (Nat.cast_pos.2 H.card_dirFinset_pos) (by positivity)
  have h1 : (1 : ℝ) = (#H.annihilator : ℝ) * ((#H.dirFinset : ℝ) / 2 ^ Fintype.card ι) := by
    have hmul : ((#H.dirFinset : ℝ) / 2 ^ Fintype.card ι) * 1 =
        ((#H.dirFinset : ℝ) / 2 ^ Fintype.card ι) *
          ((#H.annihilator : ℝ) * ((#H.dirFinset : ℝ) / 2 ^ Fintype.card ι)) := by
      linarith
    exact mul_left_cancel₀ hpos.ne' hmul
  have h2 : (#H.dirFinset : ℝ) * (#H.annihilator : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
    field_simp [hpow] at h1
    linarith
  exact_mod_cast h2

/-- The annihilator cardinality equals `2 ^ H.codim`. -/
theorem card_annihilator_eq_two_pow_codim (H : AffineSubspaceCube ι) :
    #H.annihilator = 2 ^ H.codim := by
  have hdvd : #H.annihilator ∣ 2 ^ Fintype.card ι :=
    ⟨#H.dirFinset, by rw [mul_comm, card_dir_mul_card_annihilator]⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rw [codim, hk, Nat.log_pow (by norm_num)]

/-- The direction subspace cardinality equals `2 ^ (n - H.codim)`. -/
theorem card_dir_eq_two_pow_sub_codim (H : AffineSubspaceCube ι) :
    #H.dirFinset = 2 ^ (Fintype.card ι - H.codim) := by
  have hmul := H.card_dir_mul_card_annihilator
  rw [H.card_annihilator_eq_two_pow_codim] at hmul
  have hle : H.codim ≤ Fintype.card ι := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 ^ Fintype.card ι < 2 ^ H.codim := Nat.pow_lt_pow_right (by norm_num) hlt
    have h2 : 2 ^ H.codim ≤ #H.dirFinset * 2 ^ H.codim :=
      Nat.le_mul_of_pos_left _ H.card_dirFinset_pos
    omega
  have hpow : 2 ^ (Fintype.card ι - H.codim) * 2 ^ H.codim = 2 ^ Fintype.card ι := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hpow.symm)

/-- Codimension never exceeds the ambient dimension. -/
theorem codim_le_card (H : AffineSubspaceCube ι) : H.codim ≤ Fintype.card ι := by
  have h1 : 2 ^ H.codim ≤ 2 ^ Fintype.card ι := by
    rw [← H.card_annihilator_eq_two_pow_codim, ← H.card_dir_mul_card_annihilator]
    exact Nat.le_mul_of_pos_left _ H.card_dirFinset_pos
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1

/-- Exact Fourier expansion of an affine subspace indicator:
`fourierCoeff H.indicator S = chi ℝ S H.shift / 2 ^ H.codim` for `S ∈ H.annihilator`, else `0`. -/
theorem fourierCoeff_indicator (H : AffineSubspaceCube ι) (S : Finset ι) :
    fourierCoeff H.indicator S =
      if S ∈ H.annihilator then chi ℝ S H.shift / 2 ^ H.codim else 0 := by
  rw [fourierCoeff_indicator_raw, card_dir_eq_two_pow_sub_codim]
  split_ifs
  · have hle := H.codim_le_card
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (Fintype.card ι - H.codim) * (2 : ℝ) ^ H.codim =
        (2 : ℝ) ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    calc chi ℝ S H.shift * (2 : ℝ) ^ (Fintype.card ι - H.codim) * (2 : ℝ) ^ H.codim
        = chi ℝ S H.shift * ((2 : ℝ) ^ (Fintype.card ι - H.codim) * (2 : ℝ) ^ H.codim) := by ring
      _ = chi ℝ S H.shift * (2 : ℝ) ^ Fintype.card ι := by rw [hpow]
  · rfl

/-- Every affine subspace indicator has spectral norm equal to `1`. -/
theorem spectralNorm_indicator (H : AffineSubspaceCube ι) :
    spectralNorm H.indicator = 1 := by
  rw [spectralNorm]
  have hterm : ∀ S : Finset ι, |fourierCoeff H.indicator S| =
      if S ∈ H.annihilator then (1 : ℝ) / 2 ^ H.codim else 0 := by
    intro S
    rw [fourierCoeff_indicator]
    split_ifs
    · rw [abs_div, abs_chi, abs_of_pos (by positivity)]
    · simp
  simp_rw [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    card_annihilator_eq_two_pow_codim]
  push_cast
  exact mul_one_div_cancel (by positivity)

end AffineSubspaceCube

end AffineSubspaces

section Tensorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `M`-fold multiplicative tensorization of a Boolean function `f : (ι → Bool) → Bool`,
whose sign value on `(x₁, ..., x_M)` is `∏ r, signVal (f x_r)`. -/
def tensorBool (M : ℕ) (f : (ι → Bool) → Bool) (x : Fin M × ι → Bool) : Bool :=
  Cslib.parityOn univ fun r : Fin M => f fun i => x (r, i)

omit [Fintype ι] [DecidableEq ι] in
/-- The sign value of `tensorBool M f` is the product of the sign values of `f` on the `M`
blocks. -/
theorem signVal_tensorBool (M : ℕ) (f : (ι → Bool) → Bool) (x : Fin M × ι → Bool) :
    signVal (tensorBool M f x) = ∏ r : Fin M, signVal (f fun i => x (r, i)) := by
  rw [tensorBool, ← chi_eq_signVal_parityOn, chi_eq_prod_signVal]

/-- Coordinate slice of a subset `S ⊆ Fin M × ι` at block `r : Fin M`. -/
def sliceSet {M : ℕ} (S : Finset (Fin M × ι)) (r : Fin M) : Finset ι :=
  univ.filter fun i => (r, i) ∈ S

/-- Equivalence between subsets of `Fin M × α` and `M`-tuples of subsets of `α`. -/
def finsetProdEquiv (M : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Fin M × α) ≃ (Fin M → Finset α) where
  toFun := sliceSet
  invFun T := univ.filter fun p : Fin M × α => p.2 ∈ T p.1
  left_inv S := by
    ext ⟨r, i⟩
    simp [sliceSet]
  right_inv T := by
    funext r
    ext i
    simp [sliceSet]

/-- Characters on `Fin M × ι` factor as products of characters on each block. -/
theorem chi_prod_eq_prod_slice {M : ℕ} (S : Finset (Fin M × ι)) (x : Fin M × ι → Bool) :
    chi ℝ S x = ∏ r : Fin M, chi ℝ (sliceSet S r) (fun i => x (r, i)) := by
  simp only [chi_eq_prod_signVal]
  let emb (r : Fin M) : ι ↪ Fin M × ι := ⟨fun i => (r, i), fun _ _ h => (Prod.mk.inj h).2⟩
  have hS : S = (univ : Finset (Fin M)).biUnion fun r => (sliceSet S r).map (emb r) := by
    ext ⟨r, i⟩
    simp only [mem_biUnion, mem_univ, true_and, mem_map, sliceSet, mem_filter, emb]
    refine ⟨fun h => ⟨r, i, h, rfl⟩, ?_⟩
    rintro ⟨a, a₁, h, hEq⟩
    cases hEq
    exact h
  have hdisj : ∀ r₁ ∈ (univ : Finset (Fin M)), ∀ r₂ ∈ (univ : Finset (Fin M)), r₁ ≠ r₂ →
      Disjoint ((sliceSet S r₁).map (emb r₁)) ((sliceSet S r₂).map (emb r₂)) := by
    intro r₁ _ r₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨i₁, _, rfl⟩ := mem_map.1 hp₁
    obtain ⟨i₂, _, hEq⟩ := mem_map.1 hp₂
    exact hne (Prod.mk.inj hEq).1.symm
  conv_lhs => rw [hS]
  rw [Finset.prod_biUnion hdisj]
  refine prod_congr rfl fun r _ => ?_
  rw [Finset.prod_map]
  rfl

/-- Product Fourier coefficients: the Fourier coefficient of a product of blockwise functions is
the product of the blockwise Fourier coefficients. -/
theorem fourierCoeff_prod_blocks {M : ℕ} (g : Fin M → (ι → Bool) → ℝ) (S : Finset (Fin M × ι)) :
    fourierCoeff (fun x : Fin M × ι → Bool => ∏ r : Fin M, g r (fun i => x (r, i))) S =
      ∏ r : Fin M, fourierCoeff (g r) (sliceSet S r) := by
  have heq : (fun x : Fin M × ι → Bool =>
      (∏ r : Fin M, g r (fun i => x (r, i))) * chi ℝ S x) =
      fun x => ∏ r : Fin M, g r (fun i => x (r, i)) * chi ℝ (sliceSet S r) (fun i => x (r, i)) := by
    funext x
    rw [chi_prod_eq_prod_slice, prod_mul_distrib]
  simp only [fourierCoeff_eq_sum, heq, Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ x : Fin M × ι → Bool,
        ∏ r : Fin M, g r (fun i => x (r, i)) * chi ℝ (sliceSet S r) (fun i => x (r, i)) =
      ∏ r : Fin M, ∑ y : ι → Bool, g r y * chi ℝ (sliceSet S r) y := by
    calc ∑ x : Fin M × ι → Bool,
          ∏ r : Fin M, g r (fun i => x (r, i)) * chi ℝ (sliceSet S r) (fun i => x (r, i))
        = ∑ y : Fin M → (ι → Bool),
            ∏ r : Fin M, g r (y r) * chi ℝ (sliceSet S r) (y r) :=
          Fintype.sum_equiv (Equiv.curry (Fin M) ι Bool) _ _ fun _ => rfl
      _ = ∏ r : Fin M, ∑ y : ι → Bool, g r y * chi ℝ (sliceSet S r) y :=
          (Fintype.prod_sum fun r y => g r y * chi ℝ (sliceSet S r) y).symm
  have hpow : (2 : ℝ) ^ (M * Fintype.card ι) = ∏ _r : Fin M, (2 : ℝ) ^ Fintype.card ι := by
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hsum, hpow, ← prod_div_distrib]

/-- Fourier coefficients of `tensorBool M f` factor as products over the `M` blocks. -/
theorem fourierCoeff_tensorBool (M : ℕ) (f : (ι → Bool) → Bool) (S : Finset (Fin M × ι)) :
    fourierCoeff (fun x => signVal (tensorBool M f x)) S =
      ∏ r : Fin M, fourierCoeff (fun y => signVal (f y)) (sliceSet S r) := by
  have h : (fun x => signVal (tensorBool M f x)) =
      fun x => ∏ r : Fin M, signVal (f fun i => x (r, i)) :=
    funext (signVal_tensorBool M f)
  rw [h]
  exact fourierCoeff_prod_blocks (fun _ => fun y => signVal (f y)) S

private theorem entropy_pi_aux {κ : Type*} [Fintype κ] {β : κ → Type*} [∀ k, Finite (β k)]
    (p : ∀ k, PMF (β k)) :
    entropy (pi p) = ∑ k : κ, entropy (p k) := by
  classical
  let (k : κ) := Fintype.ofFinite (β k)
  rw [entropy_eq_sum_surprisal]
  have hsupp : ∑ ω : ∀ k, β k, (pi p ω).toReal * surprisal (pi p) ω =
      ∑ ω : ∀ k, β k, (pi p ω).toReal * ∑ k : κ, surprisal (p k) (ω k) := by
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ (pi p).support
    · rw [surprisal_pi p ω hω]
    · rw [((pi p).apply_eq_zero_iff ω).2 hω, ENNReal.toReal_zero, zero_mul, zero_mul]
  rw [hsupp, sum_pi_mul_sum]
  refine sum_congr rfl fun k _ => (entropy_eq_sum_surprisal (p k)).symm

/-- Additivity of Fourier entropy under tensorization:
`fourierEntropy (tensorBool M f) = M * fourierEntropy f`. -/
theorem fourierEntropy_tensorBool (M : ℕ) (f : (ι → Bool) → Bool) :
    fourierEntropy (tensorBool M f) = (M : ℝ) * fourierEntropy f := by
  have hmap : (spectralSample (tensorBool M f)).map (finsetProdEquiv M ι) =
      pi (fun _ : Fin M => spectralSample f) := by
    ext T
    rw [PMF.map_apply, tsum_eq_single ((finsetProdEquiv M ι).symm T)]
    · rw [Equiv.apply_symm_apply, ite_eq_left rfl, pi_apply, spectralSample_apply,
        fourierCoeff_tensorBool, ← Finset.prod_pow,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
      refine prod_congr rfl fun r _ => ?_
      rw [spectralSample_apply]
      have hr : sliceSet ((finsetProdEquiv M ι).symm T) r = T r :=
        congrFun ((finsetProdEquiv M ι).apply_symm_apply T) r
      rw [hr]
    · intro S hS
      have hne : T ≠ finsetProdEquiv M ι S := fun h => hS (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
  calc fourierEntropy (tensorBool M f)
      = entropy (spectralSample (tensorBool M f)) := rfl
    _ = entropy ((spectralSample (tensorBool M f)).map (finsetProdEquiv M ι)) :=
        (entropy_map_of_injective (spectralSample (tensorBool M f))
          (finsetProdEquiv M ι).injective).symm
    _ = entropy (pi (fun _ : Fin M => spectralSample f)) := by rw [hmap]
    _ = ∑ _r : Fin M, entropy (spectralSample f) := entropy_pi_aux _
    _ = (M : ℝ) * fourierEntropy f := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl

end Tensorization

end CslibFrontier.Foundations.BooleanAnalysis
