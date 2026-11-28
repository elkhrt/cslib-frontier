module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Sieve Algorithm via Random Coset Hashing

This module formalizes a non-adaptive randomized query algorithm for implicitly isolating and
evaluating all heavy Fourier characters of an unknown Boolean function `f : BitString n → Bool`
without learning the explicit support sets of those characters.

## Method

Given a Fourier threshold `θ > 0` and query points `xs : Fin m → BitString n`, the algorithm hashes
the character domain `Finset (Fin n)` into `2^d` coset buckets using `d = ⌈log₂ ⌈10000 / θ⁴⌉⌉`
uniform random bitstrings `Z : Fin d → BitString n`:

1. **Bucket isolation via collision energy**: The pairwise Fourier collision energy
   `∑_{S ≠ T, h(S) = h(T)} f̂(S)² f̂(T)²` has expectation at most `2^{-d}`. By Markov's inequality,
   with probability at least `99 / 100` it is at most `θ⁴ / 100`, forcing every bucket of Fourier
   weight `> θ² / 2` to contain a unique dominant character `S_α` with `|f̂(S_α)| > θ / 2` and
   residual weight at most `θ² / 50`.
2. **Two-query bucket weight estimation**: Averaging `N₁ = O(θ⁻⁴ log(1/θ))` independent 2-query
   estimators isolates the heavy bucket set `ℬ` independently of `xs` with probability `≥ 99 / 100`.
3. **Two-query self-corrected character evaluation**: Averaging `N₂ = O(θ⁻⁴ log(m/θ))` independent
   2-query correlation estimators recovers the exact sign evaluations `χ_{S_α}(xs i)` for all
   `α ∈ ℬ` and `i ∈ Fin m` with probability `≥ 99 / 100`, using `2 N₁ + (m + 1) N₂ + m = Õ(m / θ⁴)`
   non-adaptive queries in total.

## Main definitions

- `CslibFrontier.Foundations.BooleanAnalysis.bucketHash`, `hashBucket`, `bucketProj`: random coset
  hashing and Fourier projection onto coset buckets.
- `CslibFrontier.Foundations.BooleanAnalysis.sieveBucketWeight`, `sieveBucketConv`,
  `collisionEnergy`: exact bucket weight, self-corrected correlation, and pairwise collision energy.
- `CslibFrontier.Foundations.BooleanAnalysis.implicitSieveTree`: non-adaptive `DecisionTree`
  realizing the two-stage implicit sieve algorithm.

## Main results

- `card_heavy_fourier_le`: at most `4 / θ²` Fourier coefficients satisfy `|f̂(S)| ≥ θ / 2`.
- `expect_collisionEnergy_le`: expected pairwise collision energy over uniform hashes is `≤ 2^{-d}`.
- `bucketWeight_mul_residual_le_collisionEnergy`: algebraic bucket-isolation inequality
  `W_α (W_α - M_α) ≤ collisionEnergy`.
- `stage1Good_implies_isolated`: deterministic isolation and self-correction margin guarantee.
- `implicitSieve_correct`: combined non-adaptive query depth bound `2 N₁ + (m + 1) N₂ + m` and
  `≥ 94 / 100` (in fact `≥ 97 / 100`) joint recovery probability.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Parseval bound on heavy Fourier characters -/

/-- By Parseval's identity, at most `4 / θ²` Fourier coefficients of a Boolean function satisfy
`|f̂(S)| ≥ θ / 2`. -/
theorem card_heavy_fourier_le {n : ℕ} (f : BooleanFunction n) {θ : ℝ} (hθ : 0 < θ) :
    (#{S : Finset (Fin n) | θ / 2 ≤ |fourierCoeff (fun x ↦ signVal (f x)) S|} : ℝ) ≤
      4 / θ ^ 2 := by
  set heavy : Finset (Finset (Fin n)) :=
    univ.filter fun S ↦ θ / 2 ≤ |fourierCoeff (fun x ↦ signVal (f x)) S|
  have hsum : (#heavy : ℝ) * (θ ^ 2 / 4) ≤ 1 := by
    calc (#heavy : ℝ) * (θ ^ 2 / 4)
        = ∑ _S ∈ heavy, θ ^ 2 / 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ heavy, fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 := by
          refine sum_le_sum fun S hS ↦ ?_
          have h := (mem_filter.mp hS).2
          rw [← sq_abs (fourierCoeff (fun x ↦ signVal (f x)) S)]
          nlinarith
      _ ≤ 1 := sum_fourierCoeff_sq_signVal_le_one f heavy
  have hpos : 0 < θ ^ 2 / 4 := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Coset hashing and bucket projections -/

/-- Linear combination `∑_{r : Fin d} a_r Z_r` in `𝔽₂ⁿ`. -/
def linComb {n d : ℕ} (Z : Fin d → BitString n) (a : BitString d) : BitString n :=
  ∑ r : Fin d, if a r = true then Z r else 0

/-- Hash of a character `S : Finset (Fin n)` under `Z : Fin d → BitString n`: the set of
coordinates `r ∈ Fin d` where `parityOn S (Z r) = true`. -/
def bucketHash {n d : ℕ} (Z : Fin d → BitString n) (S : Finset (Fin n)) : Finset (Fin d) :=
  univ.filter fun r : Fin d ↦ parityOn S (Z r) = true

/-- Membership characterization of `bucketHash`. -/
@[simp] theorem mem_bucketHash {n d : ℕ} (Z : Fin d → BitString n) (S : Finset (Fin n))
    (r : Fin d) : r ∈ bucketHash Z S ↔ parityOn S (Z r) = true := by
  simp [bucketHash]

/-- The coset bucket `{S | bucketHash Z S = α}`. -/
def hashBucket {n d : ℕ} (Z : Fin d → BitString n) (α : Finset (Fin d)) :
    Finset (Finset (Fin n)) :=
  univ.filter fun S ↦ bucketHash Z S = α

/-- Helper: `chi ℝ S` turns finite sums of bit strings into products. -/
private theorem chi_finset_sum {n ι : Type*}
    (s : Finset ι) (S : Finset n) (v : ι → (n → Bool)) :
    chi ℝ S (∑ r ∈ s, v r) = ∏ r ∈ s, chi ℝ S (v r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hr ih =>
    rw [sum_insert hr, prod_insert hr, chi_add, ih]

/-- Duality of `linComb` and `bucketHash`: `χ_S(Z a) = χ_{h_Z(S)}(a)`. -/
theorem chi_linComb {n d : ℕ} (Z : Fin d → BitString n) (S : Finset (Fin n)) (a : BitString d) :
    chi ℝ S (linComb Z a) = chi ℝ (bucketHash Z S) a := by
  rw [linComb, chi_finset_sum, chi_eq_prod_univ]
  refine prod_congr rfl fun r _ ↦ ?_
  simp only [bucketHash, mem_filter, mem_univ, true_and]
  cases ha : a r
  · simp
  · simp only [↓reduceIte, Bool.toNat_true, pow_one, chi_eq_signVal_parityOn]
    cases parityOn S (Z r) <;> simp

/-- For distinct `S ≠ T`, the indicator of `bucketHash Z S = bucketHash Z T` has uniform
expectation `(1 / 2) ^ d` over `Z : Fin d → BitString n`. -/
theorem expect_bucketHash_eq_indicator {n d : ℕ} {S T : Finset (Fin n)} (hST : S ≠ T) :
    𝔼 Z : Fin d → BitString n, (if bucketHash Z S = bucketHash Z T then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ d := by
  have hiff (Z : Fin d → BitString n) :
      bucketHash Z S = bucketHash Z T ↔ ∀ r : Fin d, parityOn (symmDiff S T) (Z r) = false := by
    simp only [bucketHash, Finset.ext_iff, mem_filter, mem_univ, true_and]
    refine forall_congr' fun r ↦ ?_
    rw [parityOn_symmDiff]
    cases parityOn S (Z r) <;> cases parityOn T (Z r) <;> decide
  have hind (Z : Fin d → BitString n) :
      (if bucketHash Z S = bucketHash Z T then (1 : ℝ) else 0) =
        ∏ r : Fin d, (if parityOn (symmDiff S T) (Z r) = false then (1 : ℝ) else 0) := by
    split_ifs with h
    · have hall := (hiff Z).mp h
      simp [hall]
    · have hnot : ¬ ∀ r : Fin d, parityOn (symmDiff S T) (Z r) = false := fun hall ↦
        h ((hiff Z).mpr hall)
      push Not at hnot
      obtain ⟨r, hr⟩ := hnot
      exact (prod_eq_zero (mem_univ r) (by simp [hr])).symm
  simp_rw [hind]
  have hsingle : 𝔼 z : BitString n,
      (if parityOn (symmDiff S T) z = false then (1 : ℝ) else 0) = 1 / 2 := by
    have hpt (z : BitString n) :
        (if parityOn (symmDiff S T) z = false then (1 : ℝ) else 0) =
          (1 + chi ℝ (symmDiff S T) z) / 2 := by
      rw [chi_eq_signVal_parityOn]
      cases parityOn (symmDiff S T) z <;> norm_num
    simp_rw [hpt]
    rw [← expect_div, expect_add_distrib, Fintype.expect_const, expect_chi]
    have hne : symmDiff S T ≠ ∅ := by
      intro h
      exact hST (symmDiff_eq_bot.mp (by simpa [bot_eq_empty] using h))
    simp [hne]
  have hcard : (Fintype.card (Fin d → BitString n) : ℝ) = (Fintype.card (BitString n) : ℝ) ^ d := by
    simp
  rw [expect_eq_sum_div_card, card_univ, hcard]
  have hprod : ∑ Z : Fin d → BitString n,
        ∏ r : Fin d, (if parityOn (symmDiff S T) (Z r) = false then (1 : ℝ) else 0) =
      ∏ _r : Fin d, ∑ z : BitString n,
        (if parityOn (symmDiff S T) z = false then (1 : ℝ) else 0) :=
    (Fintype.prod_sum fun _r z ↦
      if parityOn (symmDiff S T) z = false then (1 : ℝ) else 0).symm
  rw [hprod, prod_const, card_univ, Fintype.card_fin, ← div_pow]
  have hbase : (∑ z : BitString n, if parityOn (symmDiff S T) z = false then (1 : ℝ) else 0) /
      (Fintype.card (BitString n) : ℝ) = 1 / 2 := by
    simpa [expect_eq_sum_div_card, card_univ] using hsingle
  rw [hbase]

/-- Projection of `F : BitString n → ℝ` onto the coset bucket `hashBucket Z α`. -/
noncomputable def bucketProj {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) (x : BitString n) : ℝ :=
  𝔼 a : BitString d, F (x + linComb Z a) * chi ℝ α a

/-- Fourier expansion of `bucketProj`: it equals `∑_{S ∈ hashBucket Z α} F̂(S) χ_S(x)`. -/
theorem bucketProj_eq_sum {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) (x : BitString n) :
    bucketProj F Z α x = ∑ S ∈ hashBucket Z α, fourierCoeff F S * chi ℝ S x := by
  unfold bucketProj
  have hexp (a : BitString d) :
      F (x + linComb Z a) * chi ℝ α a =
        ∑ S : Finset (Fin n), (fourierCoeff F S * chi ℝ S x) *
          (chi ℝ (bucketHash Z S) a * chi ℝ α a) := by
    conv_lhs => rw [← sum_fourierCoeff_mul_chi F (x + linComb Z a)]
    rw [sum_mul]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [chi_add, chi_linComb]
    ring
  simp_rw [hexp]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_chi_mul_chi, mul_ite, mul_one, mul_zero, hashBucket, sum_filter]

/-- Fourier coefficients of `bucketProj`. -/
theorem fourierCoeff_bucketProj {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) (S : Finset (Fin n)) :
    fourierCoeff (bucketProj F Z α) S = if bucketHash Z S = α then fourierCoeff F S else 0 := by
  have hfun : bucketProj F Z α =
      fun x ↦ ∑ T : Finset (Fin n),
        (if bucketHash Z T = α then fourierCoeff F T else 0) * chi ℝ T x := by
    funext x
    rw [bucketProj_eq_sum, hashBucket, sum_filter]
    refine sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp
  rw [hfun, fourierCoeff_sum_mul_chi]

/-- Exact Fourier weight of bucket `α`: `∑_{S ∈ hashBucket Z α} F̂(S)²`. -/
noncomputable def sieveBucketWeight {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) : ℝ :=
  ∑ S ∈ hashBucket Z α, fourierCoeff F S ^ 2

/-- Self-corrected bucket correlation at `x`: `∑_{S ∈ hashBucket Z α} F̂(S)² χ_S(x)`. -/
noncomputable def sieveBucketConv {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) (x : BitString n) : ℝ :=
  ∑ S ∈ hashBucket Z α, fourierCoeff F S ^ 2 * chi ℝ S x

/-- 2-query unbiased estimator expectation for `sieveBucketWeight`. -/
theorem expect_weightSample_eq {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) :
    𝔼 p : BitString n × BitString d × BitString d,
        F (p.1 + linComb Z p.2.1) * chi ℝ α p.2.1 *
          (F (p.1 + linComb Z p.2.2) * chi ℝ α p.2.2) =
      sieveBucketWeight F Z α := by
  rw [← univ_product_univ, expect_product]
  have hinner (y : BitString n) :
      𝔼 ab : BitString d × BitString d,
          F (y + linComb Z ab.1) * chi ℝ α ab.1 * (F (y + linComb Z ab.2) * chi ℝ α ab.2) =
        bucketProj F Z α y ^ 2 := by
    rw [← univ_product_univ, expect_product]
    simp only [← mul_expect, ← expect_mul]
    rw [sq]; rfl
  simp_rw [hinner, expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_bucketProj]
  rw [sieveBucketWeight, hashBucket, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> simp

/-- 2-query unbiased estimator expectation for `sieveBucketConv`. -/
theorem expect_convSample_eq {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    (α : Finset (Fin d)) (x : BitString n) :
    𝔼 p : BitString n × BitString d × BitString d,
        F (p.1 + linComb Z p.2.1) * chi ℝ α p.2.1 *
          (F (x + p.1 + linComb Z p.2.2) * chi ℝ α p.2.2) =
      sieveBucketConv F Z α x := by
  rw [← univ_product_univ, expect_product]
  have hinner (y : BitString n) :
      𝔼 ab : BitString d × BitString d,
          F (y + linComb Z ab.1) * chi ℝ α ab.1 *
            (F (x + y + linComb Z ab.2) * chi ℝ α ab.2) =
        bucketProj F Z α y * bucketProj F Z α (y + x) := by
    rw [← univ_product_univ, expect_product]
    simp only [← mul_expect, ← expect_mul]
    rw [add_comm x y]; rfl
  simp_rw [hinner]
  rw [expect_mul_eq_sum_fourierCoeff_mul]
  simp_rw [fourierCoeff_comp_add, fourierCoeff_bucketProj]
  rw [sieveBucketConv, hashBucket, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> ring

/-! ### Collision energy, Markov bound, and bucket isolation -/

/-- Total pairwise Fourier collision energy under hash `Z`. -/
noncomputable def collisionEnergy {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n) : ℝ :=
  ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S,
    if bucketHash Z S = bucketHash Z T then fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 else 0

/-- Collision energy is nonnegative. -/
theorem collisionEnergy_nonneg {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n) :
    0 ≤ collisionEnergy F Z := by
  refine sum_nonneg fun S _ ↦ sum_nonneg fun T _ ↦ ?_
  split_ifs <;> positivity

/-- Expected collision energy of a Boolean function over uniform `Z` is at most `(1 / 2) ^ d`. -/
theorem expect_collisionEnergy_le {n d : ℕ} (f : BooleanFunction n) :
    𝔼 Z : Fin d → BitString n, collisionEnergy (fun x ↦ signVal (f x)) Z ≤ (1 / 2 : ℝ) ^ d := by
  set F : BitString n → ℝ := fun x ↦ signVal (f x)
  have hswap : 𝔼 Z : Fin d → BitString n, collisionEnergy F Z =
      ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S,
        (fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2) *
          𝔼 Z : Fin d → BitString n, (if bucketHash Z S = bucketHash Z T then (1 : ℝ) else 0) := by
    unfold collisionEnergy
    rw [expect_sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [mul_expect]
    refine expect_congr rfl fun Z _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  have heval : ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S,
        (fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2) *
          𝔼 Z : Fin d → BitString n, (if bucketHash Z S = bucketHash Z T then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ d * ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S,
        fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    have hST : S ≠ T := (mem_erase.mp hT).1.symm
    rw [expect_bucketHash_eq_indicator hST, mul_comm]
  rw [heval]
  have hsum_le : ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S,
      fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 ≤ 1 := by
    calc ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S, fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2
        ≤ ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 :=
          sum_le_sum fun S _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (∑ S : Finset (Fin n), fourierCoeff F S ^ 2) *
            (∑ T : Finset (Fin n), fourierCoeff F T ^ 2) := by
          simp_rw [← mul_sum, ← sum_mul]
      _ = 1 := by rw [sum_fourierCoeff_sq_signVal, mul_one]
  calc (1 / 2 : ℝ) ^ d * ∑ S : Finset (Fin n), ∑ T ∈ univ.erase S,
        fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2
      ≤ (1 / 2 : ℝ) ^ d * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / 2 : ℝ) ^ d := mul_one _

/-- Finite Markov inequality under `PMF.uniformOfFintype`. -/
theorem uniform_markov_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) (hg : ∀ ω, 0 ≤ g ω) {c : ℝ} (hc : 0 < c) :
    ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ g ω}).toReal ≤ (𝔼 ω, g ω) / c := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : c * (#{ω : Ω | c ≤ g ω} : ℝ) ≤ ∑ ω : Ω, g ω := by
    calc c * (#{ω : Ω | c ≤ g ω} : ℝ)
        = ∑ _ω ∈ univ.filter (fun ω ↦ c ≤ g ω), c := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ univ.filter (fun ω ↦ c ≤ g ω), g ω :=
          sum_le_sum fun ω hω ↦ (mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, g ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ ↦ hg ω
  have hprob : ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ g ω}).toReal =
      (#{ω : Ω | c ≤ g ω} : ℝ) / (Fintype.card Ω : ℝ) := by
    have := PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype (fun ω : Ω ↦ c ≤ g ω)
    rw [eq_div_iff hcard_pos.ne', mul_comm]
    exact this.symm
  rw [hprob, expect_eq_sum_div_card, card_univ, div_le_div_iff₀ hcard_pos hc]
  have hdiv : (∑ ω : Ω, g ω) / (Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ) = ∑ ω : Ω, g ω :=
    div_mul_cancel₀ _ hcard_pos.ne'
  rw [hdiv, mul_comm]
  exact h1

/-- Pairwise collision bound for two distinct elements of the same bucket. -/
theorem mul_sq_le_collisionEnergy {n d : ℕ} (F : BitString n → ℝ) (Z : Fin d → BitString n)
    {α : Finset (Fin d)} {S T : Finset (Fin n)}
    (hS : S ∈ hashBucket Z α) (hT : T ∈ hashBucket Z α) (hST : S ≠ T) :
    fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 ≤ collisionEnergy F Z := by
  have hhash : bucketHash Z S = bucketHash Z T := by
    rw [(mem_filter.mp hS).2, (mem_filter.mp hT).2]
  unfold collisionEnergy
  refine le_trans ?_ (single_le_sum (f := fun U ↦ ∑ V ∈ univ.erase U,
      if bucketHash Z U = bucketHash Z V then fourierCoeff F U ^ 2 * fourierCoeff F V ^ 2 else 0)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (mem_univ S))
  have hTmem : T ∈ univ.erase S := mem_erase.mpr ⟨hST.symm, mem_univ T⟩
  refine le_trans ?_ (single_le_sum (f := fun V ↦
      if bucketHash Z S = bucketHash Z V then fourierCoeff F S ^ 2 * fourierCoeff F V ^ 2 else 0)
    (fun _ _ ↦ by split_ifs <;> positivity) hTmem)
  simp [hhash]

/-- Key algebraic bucket-isolation lemma: if `S₀ ∈ hashBucket Z α` maximizes `F̂(S)²` on the bucket,
then `W_α · (W_α - F̂(S₀)²) ≤ collisionEnergy F Z`. -/
theorem bucketWeight_mul_residual_le_collisionEnergy {n d : ℕ} (F : BitString n → ℝ)
    (Z : Fin d → BitString n) {α : Finset (Fin d)} {S₀ : Finset (Fin n)}
    (hmax : ∀ S ∈ hashBucket Z α, fourierCoeff F S ^ 2 ≤ fourierCoeff F S₀ ^ 2) :
    sieveBucketWeight F Z α * (sieveBucketWeight F Z α - fourierCoeff F S₀ ^ 2) ≤
      collisionEnergy F Z := by
  set B := hashBucket Z α
  have hB_le : ∑ S ∈ B, ∑ T ∈ B.erase S, fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 ≤
      collisionEnergy F Z := by
    unfold collisionEnergy
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    refine sum_le_sum fun S hS ↦ ?_
    have hsub : B.erase S ⊆ univ.erase S := erase_subset_erase S (subset_univ B)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ by split_ifs <;> positivity)
    refine sum_le_sum fun T hT ↦ ?_
    have hTmem : T ∈ B := mem_of_mem_erase hT
    have hhash : bucketHash Z S = bucketHash Z T := by
      rw [(mem_filter.mp hS).2, (mem_filter.mp hTmem).2]
    simp [hhash]
  have hid : ∑ S ∈ B, ∑ T ∈ B.erase S, fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 =
      sieveBucketWeight F Z α ^ 2 - ∑ S ∈ B, fourierCoeff F S ^ 4 := by
    have hterm (S : Finset (Fin n)) (hS : S ∈ B) :
        ∑ T ∈ B.erase S, fourierCoeff F S ^ 2 * fourierCoeff F T ^ 2 =
          fourierCoeff F S ^ 2 * sieveBucketWeight F Z α - fourierCoeff F S ^ 4 := by
      rw [← mul_sum, sieveBucketWeight, ← add_sum_erase B (fun T ↦ fourierCoeff F T ^ 2) hS]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul]
    change sieveBucketWeight F Z α * sieveBucketWeight F Z α - ∑ S ∈ B, fourierCoeff F S ^ 4 = _
    rw [← sq]
  have h4 : ∑ S ∈ B, fourierCoeff F S ^ 4 ≤
      fourierCoeff F S₀ ^ 2 * sieveBucketWeight F Z α := by
    rw [sieveBucketWeight, mul_sum]
    refine sum_le_sum fun S hS ↦ ?_
    calc fourierCoeff F S ^ 4 = fourierCoeff F S ^ 2 * fourierCoeff F S ^ 2 := by ring
      _ ≤ fourierCoeff F S₀ ^ 2 * fourierCoeff F S ^ 2 :=
          mul_le_mul_of_nonneg_right (hmax S hS) (sq_nonneg _)
  linarith

/-! ### Implicit sieve parameters, estimators, and non-adaptive decision tree -/

/-- Hash dimension `d = ⌈log₂ ⌈10000 / θ⁴⌉⌉` satisfying `10000 / θ⁴ ≤ 2^d`. -/
noncomputable def sieveHashDim (θ : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (10000 / θ ^ 4))

/-- Explicit formula for `sieveHashDim`. -/
theorem sieveHashDim_eq (θ : ℝ) :
    sieveHashDim θ = Nat.clog 2 (Nat.ceil (10000 / θ ^ 4)) := by rfl

/-- `10000 / θ⁴ ≤ 2 ^ sieveHashDim θ`. -/
theorem ten_thousand_div_le_two_pow_sieveHashDim {θ : ℝ} :
    10000 / θ ^ 4 ≤ (2 : ℝ) ^ sieveHashDim θ := by
  have h1 : Nat.ceil (10000 / θ ^ 4) ≤ 2 ^ sieveHashDim θ :=
    Nat.le_pow_clog one_lt_two _
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- Stage-1 sample count `N₁` for estimating all `2^d` bucket weights within `θ² / 4`. -/
noncomputable def sieveWeightSamples (d : ℕ) (θ : ℝ) : ℕ :=
  Nat.ceil (32 / θ ^ 4 * Real.log (200 * (2 : ℝ) ^ d)) + 1

/-- Explicit formula for `sieveWeightSamples`. -/
theorem sieveWeightSamples_eq (d : ℕ) (θ : ℝ) :
    sieveWeightSamples d θ = Nat.ceil (32 / θ ^ 4 * Real.log (200 * (2 : ℝ) ^ d)) + 1 := by rfl

/-- Stage-2 sample count `N₂` for evaluating all `m · 2^d` character entries within `θ² / 4`. -/
noncomputable def sieveEvalSamples (d m : ℕ) (θ : ℝ) : ℕ :=
  Nat.ceil (32 / θ ^ 4 * Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d)) + 1

/-- Explicit formula for `sieveEvalSamples`. -/
theorem sieveEvalSamples_eq (d m : ℕ) (θ : ℝ) :
    sieveEvalSamples d m θ =
      Nat.ceil (32 / θ ^ 4 * Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d)) + 1 := by rfl

/-- Stage-1 random coins `(Z, samples₁)` for selecting the heavy buckets. -/
abbrev SieveStage1Coins (n d N₁ : ℕ) : Type :=
  (Fin d → BitString n) × (Fin N₁ → BitString n × BitString d × BitString d)

/-- Stage-2 random coins `samples₂` for evaluating characters on query points. -/
abbrev SieveStage2Coins (n d N₂ : ℕ) : Type :=
  Fin N₂ → BitString n × BitString d × BitString d

/-- Empirical bucket weight estimate from Stage-1 coins. -/
noncomputable def sieveWeightEst {n d N₁ : ℕ} (f : BooleanFunction n)
    (c₁ : SieveStage1Coins n d N₁) (α : Finset (Fin d)) : ℝ :=
  (∑ t : Fin N₁,
    let (y, a, b) := c₁.2 t
    signVal (f (y + linComb c₁.1 a)) * chi ℝ α a *
      (signVal (f (y + linComb c₁.1 b)) * chi ℝ α b)) / (N₁ : ℝ)

/-- Selected heavy buckets `{α | 3/4 · θ² ≤ sieveWeightEst f c₁ α}`. -/
noncomputable def sieveSelectedBuckets {n d N₁ : ℕ} (f : BooleanFunction n) (θ : ℝ)
    (c₁ : SieveStage1Coins n d N₁) : Finset (Finset (Fin d)) := by
  classical
  exact univ.filter fun α ↦ 3 / 4 * θ ^ 2 ≤ sieveWeightEst f c₁ α

/-- Empirical self-corrected character correlation at `x` from Stage-2 coins. -/
noncomputable def sieveConvEst {n d N₂ : ℕ} (f : BooleanFunction n)
    (Z : Fin d → BitString n) (c₂ : SieveStage2Coins n d N₂)
    (α : Finset (Fin d)) (x : BitString n) : ℝ :=
  (∑ t : Fin N₂,
    let (y, a, b) := c₂ t
    signVal (f (y + linComb Z a)) * chi ℝ α a *
      (signVal (f (x + y + linComb Z b)) * chi ℝ α b)) / (N₂ : ℝ)

/-- Output bit `(i, α)` of the implicit sieve sign matrix. -/
noncomputable def sieveMatrixEntry {n d N₂ : ℕ} (f : BooleanFunction n)
    (Z : Fin d → BitString n) (c₂ : SieveStage2Coins n d N₂)
    (α : Finset (Fin d)) (x : BitString n) : Bool := by
  classical
  exact decide (sieveConvEst f Z c₂ α x < 0)

/-- The list of all non-adaptive queries made by the implicit sieve algorithm. -/
def sieveQueries {n d N₁ N₂ m : ℕ} (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂) : List (BitString n) :=
  ((List.finRange N₁).flatMap fun t ↦
      let (y, a, b) := c₁.2 t
      [y + linComb c₁.1 a, y + linComb c₁.1 b]) ++
  ((List.finRange N₂).flatMap fun t ↦
      let (y, a, b) := c₂ t
      (y + linComb c₁.1 a) :: (List.finRange m).map fun i ↦ xs i + y + linComb c₁.1 b) ++
  (List.finRange m).map xs

/-- Exact number of queries made by `sieveQueries`: `2 N₁ + (m + 1) N₂ + m`. -/
theorem length_sieveQueries {n d N₁ N₂ m : ℕ} (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂) :
    (sieveQueries xs c₁ c₂).length = 2 * N₁ + (m + 1) * N₂ + m := by
  have hlen1 :
      ((List.finRange N₁).map fun t ↦
        (let (y, a, b) := c₁.2 t; [y + linComb c₁.1 a, y + linComb c₁.1 b]).length) =
      (List.finRange N₁).map fun _ ↦ 2 :=
    List.map_congr_left fun t _ ↦ by rcases c₁.2 t with ⟨y, a, b⟩; rfl
  have hlen2 :
      ((List.finRange N₂).map fun t ↦
        (let (y, a, b) := c₂ t;
          (y + linComb c₁.1 a) :: (List.finRange m).map fun i ↦ xs i + y + linComb c₁.1 b).length) =
      (List.finRange N₂).map fun _ ↦ m + 1 :=
    List.map_congr_left fun t _ ↦ by rcases c₂ t with ⟨y, a, b⟩; simp
  simp only [sieveQueries, List.length_append, List.length_flatMap, hlen1, hlen2,
    List.length_map, List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Output type of the implicit sieve: selected buckets, `m × ℬ` sign matrix, and `f(xs i)`. -/
abbrev SieveOutput (d m : ℕ) : Type :=
  Finset (Finset (Fin d)) × (Fin m → Finset (Fin d) → Bool) × (Fin m → Bool)

/-- Output computed by the implicit sieve on coins `(c₁, c₂)` and points `xs`. -/
noncomputable def sieveEval {n d N₁ N₂ m : ℕ} (θ : ℝ) (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂)
    (f : BooleanFunction n) : SieveOutput d m :=
  (sieveSelectedBuckets f θ c₁,
    fun i α ↦ sieveMatrixEntry f c₁.1 c₂ α (xs i),
    fun i ↦ f (xs i))

/-- Component-wise expansion of `sieveEval`. -/
theorem sieveEval_eq {n d N₁ N₂ m : ℕ} (θ : ℝ) (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂)
    (f : BooleanFunction n) :
    sieveEval θ xs c₁ c₂ f =
      (sieveSelectedBuckets f θ c₁,
        fun i α ↦ sieveMatrixEntry f c₁.1 c₂ α (xs i),
        fun i ↦ f (xs i)) := by rfl

/-- `sieveEval` depends only on the values of `f` at the points in `sieveQueries xs c₁ c₂`. -/
theorem sieveEval_congr {n d N₁ N₂ m : ℕ} (θ : ℝ) (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂)
    {f f' : BooleanFunction n} (h : ∀ x ∈ sieveQueries xs c₁ c₂, f x = f' x) :
    sieveEval θ xs c₁ c₂ f = sieveEval θ xs c₁ c₂ f' := by
  have hq1 (t : Fin N₁) :
      f ((c₁.2 t).1 + linComb c₁.1 (c₁.2 t).2.1) = f' ((c₁.2 t).1 + linComb c₁.1 (c₁.2 t).2.1) ∧
      f ((c₁.2 t).1 + linComb c₁.1 (c₁.2 t).2.2) = f' ((c₁.2 t).1 + linComb c₁.1 (c₁.2 t).2.2) := by
    rcases ht : c₁.2 t with ⟨y, a, b⟩
    constructor
    · apply h
      simp only [sieveQueries, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inl ⟨t, by simp [ht]⟩)
    · apply h
      simp only [sieveQueries, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inl ⟨t, by simp [ht]⟩)
  have hq2a (t : Fin N₂) :
      f ((c₂ t).1 + linComb c₁.1 (c₂ t).2.1) = f' ((c₂ t).1 + linComb c₁.1 (c₂ t).2.1) := by
    rcases ht : c₂ t with ⟨y, a, b⟩
    apply h
    simp only [sieveQueries, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    exact Or.inl (Or.inr ⟨t, by simp [ht]⟩)
  have hq2b (t : Fin N₂) (i : Fin m) :
      f (xs i + (c₂ t).1 + linComb c₁.1 (c₂ t).2.2) =
        f' (xs i + (c₂ t).1 + linComb c₁.1 (c₂ t).2.2) := by
    rcases ht : c₂ t with ⟨y, a, b⟩
    apply h
    simp only [sieveQueries, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    refine Or.inl (Or.inr ⟨t, ?_⟩)
    simp [ht]
  have hq3 (i : Fin m) : f (xs i) = f' (xs i) := by
    apply h
    simp only [sieveQueries, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact Or.inr ⟨i, rfl⟩
  have hW : ∀ α, sieveWeightEst f c₁ α = sieveWeightEst f' c₁ α := by
    intro α; unfold sieveWeightEst; congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    have ⟨h1, h2⟩ := hq1 t
    rcases ht : c₁.2 t with ⟨y, a, b⟩
    rw [ht] at h1 h2; simp only [h1, h2]
  have hC : ∀ i α, sieveConvEst f c₁.1 c₂ α (xs i) = sieveConvEst f' c₁.1 c₂ α (xs i) := by
    intro i α; unfold sieveConvEst; congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    have h1 := hq2a t
    have h2 := hq2b t i
    rcases ht : c₂ t with ⟨y, a, b⟩
    rw [ht] at h1 h2; simp only [h1, h2]
  simp only [sieveEval, sieveSelectedBuckets, sieveMatrixEntry, hW, hC, hq3]

/-- Non-adaptive decision tree implementing the implicit sieve algorithm on coins `(c₁, c₂)`. -/
noncomputable def implicitSieveTree {n d N₁ N₂ m : ℕ} (θ : ℝ) (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂) :
    DecisionTree (BitString n) (SieveOutput d m) :=
  DecisionTree.queryAll (sieveEval θ xs c₁ c₂) (sieveQueries xs c₁ c₂) fun _ ↦ false

/-- Evaluating `implicitSieveTree` on `f` equals `sieveEval θ xs c₁ c₂ f`. -/
theorem eval_implicitSieveTree {n d N₁ N₂ m : ℕ} (θ : ℝ) (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂) (f : BooleanFunction n) :
    (implicitSieveTree θ xs c₁ c₂).eval f = sieveEval θ xs c₁ c₂ f := by
  unfold implicitSieveTree
  rw [DecisionTree.eval_queryAll]
  exact sieveEval_congr θ xs c₁ c₂ fun x hx ↦ by simp [hx]

/-- Worst-case query depth of `implicitSieveTree` is at most `2 N₁ + (m + 1) N₂ + m`. -/
theorem depth_implicitSieveTree_le {n d N₁ N₂ m : ℕ} (θ : ℝ) (xs : Fin m → BitString n)
    (c₁ : SieveStage1Coins n d N₁) (c₂ : SieveStage2Coins n d N₂) :
    (implicitSieveTree θ xs c₁ c₂).depth ≤ 2 * N₁ + (m + 1) * N₂ + m :=
  (DecisionTree.depth_queryAll_le _ _ _).trans_eq (length_sieveQueries xs c₁ c₂)

/-! ### Good events, correctness, and failure probability bounds -/

/-- Stage-1 good event: small collision energy and accurate bucket weight estimates. -/
def SieveStage1Good {n d N₁ : ℕ} (f : BooleanFunction n) (θ : ℝ)
    (c₁ : SieveStage1Coins n d N₁) : Prop :=
  collisionEnergy (fun x ↦ signVal (f x)) c₁.1 ≤ θ ^ 4 / 100 ∧
    ∀ α : Finset (Fin d),
      |sieveWeightEst f c₁ α - sieveBucketWeight (fun x ↦ signVal (f x)) c₁.1 α| < θ ^ 2 / 4

/-- Stage-2 good event: accurate self-corrected correlation estimates at every `(i, α)`. -/
def SieveStage2Good {n d N₂ m : ℕ} (f : BooleanFunction n) (Z : Fin d → BitString n)
    (xs : Fin m → BitString n) (θ : ℝ) (c₂ : SieveStage2Coins n d N₂) : Prop :=
  ∀ (i : Fin m) (α : Finset (Fin d)),
    |sieveConvEst f Z c₂ α (xs i) - sieveBucketConv (fun x ↦ signVal (f x)) Z α (xs i)| <
      θ ^ 2 / 4

/-- Deterministic guarantee of Stage 1: on `SieveStage1Good`, every selected bucket `α ∈ ℬ` has a
unique dominant character `S_α` with `|f̂(S_α)| > θ / 2` and self-correction margin `> θ² / 4`,
and every character with `|f̂(S)| ≥ θ` is isolated as the dominant character of its bucket. -/
theorem stage1Good_implies_isolated {n d N₁ : ℕ} (f : BooleanFunction n) {θ : ℝ} (hθ : 0 < θ)
    {c₁ : SieveStage1Coins n d N₁} (hg1 : SieveStage1Good f θ c₁) :
    ∃ rep : Finset (Fin d) → Finset (Fin n),
      (∀ α ∈ sieveSelectedBuckets f θ c₁,
        rep α ∈ hashBucket c₁.1 α ∧
        θ / 2 < |fourierCoeff (fun x ↦ signVal (f x)) (rep α)| ∧
        ∀ x : BitString n,
          θ ^ 2 / 4 < chi ℝ (rep α) x *
            sieveBucketConv (fun x ↦ signVal (f x)) c₁.1 α x) ∧
      (∀ S : Finset (Fin n), θ ≤ |fourierCoeff (fun x ↦ signVal (f x)) S| →
        bucketHash c₁.1 S ∈ sieveSelectedBuckets f θ c₁ ∧ rep (bucketHash c₁.1 S) = S) ∧
      Set.InjOn rep (sieveSelectedBuckets f θ c₁ : Set (Finset (Fin d))) ∧
      (#(sieveSelectedBuckets f θ c₁) : ℝ) ≤ 4 / θ ^ 2 := by
  classical
  set F : BitString n → ℝ := fun x ↦ signVal (f x)
  set Z := c₁.1
  set ℬ := sieveSelectedBuckets f θ c₁
  have hnonempty (α : Finset (Fin d)) (hα : α ∈ ℬ) : (hashBucket Z α).Nonempty := by
    have hest : 3 / 4 * θ ^ 2 ≤ sieveWeightEst f c₁ α := (mem_filter.mp hα).2
    have hacc := (abs_lt.mp (hg1.2 α)).2
    have hw_pos : 0 < sieveBucketWeight F Z α := by nlinarith [sq_pos_of_pos hθ]
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [sieveBucketWeight, hemp] at hw_pos
  let rep : Finset (Fin d) → Finset (Fin n) := fun α ↦
    if hne : (hashBucket Z α).Nonempty then
      (exists_max_image (hashBucket Z α) (fun S ↦ fourierCoeff F S ^ 2) hne).choose
    else ∅
  have hrep_spec (α : Finset (Fin d)) (hne : (hashBucket Z α).Nonempty) :
      rep α ∈ hashBucket Z α ∧
        ∀ S ∈ hashBucket Z α, fourierCoeff F S ^ 2 ≤ fourierCoeff F (rep α) ^ 2 := by
    simp only [rep, hne, ↓reduceDIte]
    exact (exists_max_image (hashBucket Z α) (fun S ↦ fourierCoeff F S ^ 2) hne).choose_spec
  have hprop1 : ∀ α ∈ ℬ,
      rep α ∈ hashBucket Z α ∧
      θ / 2 < |fourierCoeff F (rep α)| ∧
      ∀ x : BitString n, θ ^ 2 / 4 < chi ℝ (rep α) x * sieveBucketConv F Z α x := by
    intro α hα
    have hne := hnonempty α hα
    obtain ⟨hmem, hmax⟩ := hrep_spec α hne
    have hest : 3 / 4 * θ ^ 2 ≤ sieveWeightEst f c₁ α := (mem_filter.mp hα).2
    have hacc := (abs_lt.mp (hg1.2 α)).2
    have hw_gt : θ ^ 2 / 2 < sieveBucketWeight F Z α := by linarith
    have hres_mul := (bucketWeight_mul_residual_le_collisionEnergy F Z hmax).trans hg1.1
    set R := sieveBucketWeight F Z α - fourierCoeff F (rep α) ^ 2
    have hR_nn : 0 ≤ R := by
      have hsingle : fourierCoeff F (rep α) ^ 2 ≤ sieveBucketWeight F Z α :=
        single_le_sum (fun _ _ ↦ sq_nonneg _) hmem
      linarith
    have hR_le : R ≤ θ ^ 2 / 50 := by
      have hpos : 0 < θ ^ 2 / 2 := by positivity
      have hmul : θ ^ 2 / 2 * R ≤ θ ^ 4 / 100 := by
        calc θ ^ 2 / 2 * R ≤ sieveBucketWeight F Z α * R :=
              mul_le_mul_of_nonneg_right hw_gt.le hR_nn
          _ ≤ θ ^ 4 / 100 := hres_mul
      have hth2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
      nlinarith
    have hM_gt : 24 / 50 * θ ^ 2 < fourierCoeff F (rep α) ^ 2 := by linarith
    have habs_gt : θ / 2 < |fourierCoeff F (rep α)| := by
      have hsq : (θ / 2) ^ 2 < |fourierCoeff F (rep α)| ^ 2 := by
        rw [sq_abs]; nlinarith [sq_pos_of_pos hθ]
      nlinarith [abs_nonneg (fourierCoeff F (rep α))]
    refine ⟨hmem, habs_gt, fun x ↦ ?_⟩
    have hconv_split :
        chi ℝ (rep α) x * sieveBucketConv F Z α x =
          fourierCoeff F (rep α) ^ 2 +
            ∑ T ∈ (hashBucket Z α).erase (rep α),
              fourierCoeff F T ^ 2 * (chi ℝ (rep α) x * chi ℝ T x) := by
      rw [sieveBucketConv, ← add_sum_erase _ _ hmem, mul_add, ← mul_assoc,
        mul_comm (chi ℝ (rep α) x), mul_assoc, chi_mul_self, mul_one, mul_sum]
      congr 1; refine sum_congr rfl fun T _ ↦ by ring
    have hnoise_le :
        |∑ T ∈ (hashBucket Z α).erase (rep α),
          fourierCoeff F T ^ 2 * (chi ℝ (rep α) x * chi ℝ T x)| ≤ R := by
      calc |∑ T ∈ (hashBucket Z α).erase (rep α),
            fourierCoeff F T ^ 2 * (chi ℝ (rep α) x * chi ℝ T x)|
          ≤ ∑ T ∈ (hashBucket Z α).erase (rep α),
              |fourierCoeff F T ^ 2 * (chi ℝ (rep α) x * chi ℝ T x)| := abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ (hashBucket Z α).erase (rep α), fourierCoeff F T ^ 2 := by
            refine sum_congr rfl fun T _ ↦ ?_
            rw [abs_mul, abs_mul, abs_chi, abs_chi, mul_one, mul_one, abs_of_nonneg (sq_nonneg _)]
        _ = R := by
            rw [show R = sieveBucketWeight F Z α - fourierCoeff F (rep α) ^ 2 from rfl,
              sieveBucketWeight, ← add_sum_erase _ _ hmem]
            ring
    have hlow := (abs_le.mp hnoise_le).1
    rw [hconv_split]
    nlinarith [sq_pos_of_pos hθ]
  have hprop2 : ∀ S : Finset (Fin n), θ ≤ |fourierCoeff F S| →
      bucketHash Z S ∈ ℬ ∧ rep (bucketHash Z S) = S := by
    intro S hS
    set α := bucketHash Z S
    have hSmem : S ∈ hashBucket Z α := by simp [hashBucket, α]
    have hsqS : θ ^ 2 ≤ fourierCoeff F S ^ 2 := by rw [← sq_abs (fourierCoeff F S)]; nlinarith
    have hw_ge : θ ^ 2 ≤ sieveBucketWeight F Z α :=
      hsqS.trans (single_le_sum (fun _ _ ↦ sq_nonneg _) hSmem)
    have hacc := (abs_lt.mp (hg1.2 α)).1
    have hαmem : α ∈ ℬ := by
      simp only [ℬ, sieveSelectedBuckets, mem_filter, mem_univ, true_and]; linarith
    refine ⟨hαmem, ?_⟩
    by_contra hne
    have hrep_mem : rep α ∈ hashBucket Z α := (hprop1 α hαmem).1
    have hmul_le : fourierCoeff F S ^ 2 * fourierCoeff F (rep α) ^ 2 ≤ θ ^ 4 / 100 :=
      (mul_sq_le_collisionEnergy F Z hSmem hrep_mem (Ne.symm hne)).trans hg1.1
    have hrep_ge : θ ^ 2 ≤ fourierCoeff F (rep α) ^ 2 :=
      hsqS.trans ((hrep_spec α ⟨S, hSmem⟩).2 S hSmem)
    have hprod_ge : θ ^ 4 ≤ fourierCoeff F S ^ 2 * fourierCoeff F (rep α) ^ 2 := by
      nlinarith [sq_pos_of_pos hθ]
    have hth4 : 0 < θ ^ 4 := by positivity
    linarith
  have hinj : Set.InjOn rep (ℬ : Set (Finset (Fin d))) := by
    intro α₁ hα₁ α₂ hα₂ heq
    have h1 : bucketHash Z (rep α₁) = α₁ := (mem_filter.mp (hprop1 α₁ hα₁).1).2
    have h2 : bucketHash Z (rep α₂) = α₂ := (mem_filter.mp (hprop1 α₂ hα₂).1).2
    rw [← h1, ← h2, heq]
  have hcard : (#ℬ : ℝ) ≤ 4 / θ ^ 2 := by
    have hsub : ℬ.image rep ⊆ univ.filter (fun S ↦ θ / 2 ≤ |fourierCoeff F S|) := by
      intro S hS
      obtain ⟨α, hα, rfl⟩ := mem_image.mp hS
      exact mem_filter.mpr ⟨mem_univ _, (hprop1 α hα).2.1.le⟩
    have hle1 : #ℬ ≤ #(univ.filter fun S : Finset (Fin n) ↦ θ / 2 ≤ |fourierCoeff F S|) := by
      rw [← card_image_of_injOn hinj]; exact card_le_card hsub
    exact (Nat.cast_le.mpr hle1).trans (card_heavy_fourier_le f hθ)
  exact ⟨rep, hprop1, hprop2, hinj, hcard⟩

/-- Stage 1 and Stage 2 good events imply exact recovery of `χ_{rep α}(xs i)`. -/
theorem sieveMatrixEntry_eq_chi {n d N₁ N₂ m : ℕ} (f : BooleanFunction n) {θ : ℝ}
    (xs : Fin m → BitString n) {c₁ : SieveStage1Coins n d N₁} {c₂ : SieveStage2Coins n d N₂}
    (hg2 : SieveStage2Good f c₁.1 xs θ c₂)
    {rep : Finset (Fin d) → Finset (Fin n)}
    (hrep : ∀ α ∈ sieveSelectedBuckets f θ c₁, ∀ x : BitString n,
      θ ^ 2 / 4 < chi ℝ (rep α) x * sieveBucketConv (fun y ↦ signVal (f y)) c₁.1 α x)
    {α : Finset (Fin d)} (hα : α ∈ sieveSelectedBuckets f θ c₁) (i : Fin m) :
    signVal (sieveMatrixEntry f c₁.1 c₂ α (xs i)) = chi ℝ (rep α) (xs i) := by
  classical
  have hmargin := hrep α hα (xs i)
  have herr := hg2 i α
  have hchi_cases : chi ℝ (rep α) (xs i) = 1 ∨ chi ℝ (rep α) (xs i) = -1 := by
    rw [chi_eq_signVal_parityOn]
    cases parityOn (rep α) (xs i) <;> simp
  unfold sieveMatrixEntry
  rcases hchi_cases with hpos | hneg
  · rw [hpos] at hmargin ⊢
    have hgt : 0 < sieveConvEst f c₁.1 c₂ α (xs i) := by linarith [(abs_lt.mp herr).1]
    simp [not_lt.mpr hgt.le]
  · rw [hneg] at hmargin ⊢
    have hlt : sieveConvEst f c₁.1 c₂ α (xs i) < 0 := by linarith [(abs_lt.mp herr).2]
    simp [hlt]

/-- Marginal probability of a first-coordinate event under a product uniform `PMF`. -/
theorem toOuterMeasure_uniform_prod_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (E : Set α) :
    ((PMF.uniformOfFintype (α × β)).toOuterMeasure {p | p.1 ∈ E}).toReal =
      ((PMF.uniformOfFintype α).toOuterMeasure E).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Set.mem_ofPred_eq]
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_inv, mul_comm ((Fintype.card α : ℝ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
  · simp

/-- Averaging bound for a product uniform `PMF`. -/
theorem toOuterMeasure_uniform_prod_avg_le {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (P : α → β → Prop) {c : ℝ}
    (h : ∀ a : α, ((PMF.uniformOfFintype β).toOuterMeasure {b | P a b}).toReal ≤ c) :
    ((PMF.uniformOfFintype (α × β)).toOuterMeasure {p | P p.1 p.2}).toReal ≤ c := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Set.mem_ofPred_eq]
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  have hrow (a : α) :
      ∑ b : β, (if P a b then ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ else 0) =
        (Fintype.card α : ℝ)⁻¹ *
          ((PMF.uniformOfFintype β).toOuterMeasure {b | P a b}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Set.mem_ofPred_eq]
    split_ifs
    · rw [mul_inv]
    · simp
  simp_rw [hrow]
  calc ∑ a : α, (Fintype.card α : ℝ)⁻¹ *
          ((PMF.uniformOfFintype β).toOuterMeasure {b | P a b}).toReal
      ≤ ∑ _a : α, (Fintype.card α : ℝ)⁻¹ * c :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (by positivity)
    _ = c := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Stage-1 failure probability bound: at most `2 / 100`. -/
theorem prob_not_stage1Good_le {n : ℕ} (f : BooleanFunction n) {θ : ℝ} (hθ : 0 < θ) :
    let d := sieveHashDim θ
    let N₁ := sieveWeightSamples d θ
    ((PMF.uniformOfFintype (SieveStage1Coins n d N₁)).toOuterMeasure
      {c₁ | ¬ SieveStage1Good f θ c₁}).toReal ≤ 2 / 100 := by
  classical
  dsimp only
  set d := sieveHashDim θ
  set N₁ := sieveWeightSamples d θ
  set F : BitString n → ℝ := fun x ↦ signVal (f x)
  set μ := PMF.uniformOfFintype (SieveStage1Coins n d N₁)
  let E_hash : Set (SieveStage1Coins n d N₁) := {c₁ | θ ^ 4 / 100 < collisionEnergy F c₁.1}
  let E_est : Set (SieveStage1Coins n d N₁) :=
    {c₁ | ∃ α : Finset (Fin d),
      θ ^ 2 / 4 ≤ |sieveWeightEst f c₁ α - sieveBucketWeight F c₁.1 α|}
  have hsub : {c₁ : SieveStage1Coins n d N₁ | ¬ SieveStage1Good f θ c₁} ⊆ E_hash ∪ E_est := by
    intro c₁ hc₁
    simp only [Set.mem_ofPred_eq, SieveStage1Good, not_and_or, not_le, not_forall, not_lt] at hc₁
    exact hc₁
  have hE_hash : (μ.toOuterMeasure E_hash).toReal ≤ 1 / 100 := by
    have hmarkov := uniform_markov_le (collisionEnergy (d := d) F)
      (collisionEnergy_nonneg (d := d) F) (c := θ ^ 4 / 100) (by positivity)
    have h100 : (1 / 2 : ℝ) ^ d / (θ ^ 4 / 100) ≤ 1 / 100 := by
      have hd : 10000 / θ ^ 4 ≤ (2 : ℝ) ^ d := ten_thousand_div_le_two_pow_sieveHashDim
      have hpow : (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ := by rw [one_div, inv_pow]
      rw [hpow, div_le_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hinv : ((2 : ℝ) ^ d)⁻¹ ≤ θ ^ 4 / 10000 := by
        rw [inv_le_comm₀ hpos (by positivity)]; simpa [inv_div] using hd
      linarith
    have hE_eq : (μ.toOuterMeasure E_hash).toReal ≤
        ((PMF.uniformOfFintype (Fin d → BitString n)).toOuterMeasure
          {Z | θ ^ 4 / 100 ≤ collisionEnergy F Z}).toReal := by
      have hmono : μ.toOuterMeasure E_hash ≤
          μ.toOuterMeasure {c₁ | θ ^ 4 / 100 ≤ collisionEnergy F c₁.1} :=
        MeasureTheory.measure_mono fun c₁ (hc₁ : θ ^ 4 / 100 < collisionEnergy F c₁.1) ↦
          le_of_lt hc₁
      refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmono).trans_eq ?_
      exact toOuterMeasure_uniform_prod_fst
        (α := Fin d → BitString n)
        (β := Fin N₁ → BitString n × BitString d × BitString d)
        {Z | θ ^ 4 / 100 ≤ collisionEnergy F Z}
    exact hE_eq.trans (hmarkov.trans ((div_le_div_of_nonneg_right (expect_collisionEnergy_le f)
      (by positivity)).trans h100))
  have hE_est : (μ.toOuterMeasure E_est).toReal ≤ 1 / 100 := by
    have hfixed (Z : Fin d → BitString n) :
        ((PMF.uniformOfFintype (Fin N₁ → BitString n × BitString d × BitString d)).toOuterMeasure
          {s | ∃ α : Finset (Fin d),
            θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|}).toReal ≤
          1 / 100 := by
      set ν := PMF.uniformOfFintype (Fin N₁ → BitString n × BitString d × BitString d)
      have hsingle (α : Finset (Fin d)) :
          ν.toOuterMeasure
            {s | θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|} ≤
            ENNReal.ofReal (2 * Real.exp (-((N₁ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
        have h := PMF.uniform_abs_sum_div_sub_expect_ge_le (m := N₁)
          (fun p : BitString n × BitString d × BitString d ↦
            F (p.1 + linComb Z p.2.1) * chi ℝ α p.2.1 *
              (F (p.1 + linComb Z p.2.2) * chi ℝ α p.2.2))
          (fun p ↦ by simp [F]) (by positivity : (0 : ℝ) ≤ θ ^ 2 / 4)
        rwa [expect_weightSample_eq F Z α] at h
      have hunion : ν.toOuterMeasure
            {s | ∃ α : Finset (Fin d),
              θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|} ≤
          ENNReal.ofReal (2 * (2 : ℝ) ^ d * Real.exp (-((N₁ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
        have hcov : {s : Fin N₁ → BitString n × BitString d × BitString d |
            ∃ α : Finset (Fin d),
              θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|} ⊆
            ⋃ α ∈ (univ : Finset (Finset (Fin d))),
              {s | θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|} := by
          intro s ⟨α, hα⟩; exact Set.mem_biUnion (mem_univ α) hα
        calc ν.toOuterMeasure _
            ≤ ν.toOuterMeasure (⋃ α ∈ (univ : Finset (Finset (Fin d))),
                {s | θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|}) :=
              MeasureTheory.measure_mono hcov
          _ ≤ ∑ α : Finset (Fin d), ν.toOuterMeasure
                {s | θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|} :=
              MeasureTheory.measure_biUnion_finset_le _ _
          _ ≤ ∑ _α : Finset (Fin d),
                ENNReal.ofReal (2 * Real.exp (-((N₁ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) :=
              sum_le_sum fun α _ ↦ hsingle α
          _ = ENNReal.ofReal (2 * (2 : ℝ) ^ d * Real.exp (-((N₁ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), sum_const, card_univ,
                Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
              congr 1; push_cast; ring
      have hbound : 2 * (2 : ℝ) ^ d * Real.exp (-((N₁ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2) ≤ 1 / 100 := by
        rw [show -((N₁ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2 = -((θ ^ 4 / 32) * (N₁ : ℝ)) by ring]
        have hN₁_ge : Real.log ((2 * (2 : ℝ) ^ d) / (1 / 100)) / (θ ^ 4 / 32) ≤ (N₁ : ℝ) := by
          have heq : Real.log ((2 * (2 : ℝ) ^ d) / (1 / 100)) / (θ ^ 4 / 32) =
              32 / θ ^ 4 * Real.log (200 * (2 : ℝ) ^ d) := by
            rw [show (2 * (2 : ℝ) ^ d) / (1 / 100 : ℝ) = 200 * (2 : ℝ) ^ d by ring]
            field_simp [hθ.ne']
          rw [heq]
          exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
        exact Real.mul_exp_neg_le_of_log le_rfl (by positivity) (by positivity) (by norm_num) hN₁_ge
      have hne := PMF.toOuterMeasure_ne_top ν
        {s | ∃ α : Finset (Fin d),
          θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|}
      exact (ENNReal.le_ofReal_iff_toReal_le hne (by norm_num)).mp
        (hunion.trans (ENNReal.ofReal_le_ofReal hbound))
    exact toOuterMeasure_uniform_prod_avg_le
      (α := Fin d → BitString n)
      (β := Fin N₁ → BitString n × BitString d × BitString d)
      (fun Z s ↦ ∃ α : Finset (Fin d),
        θ ^ 2 / 4 ≤ |sieveWeightEst f (Z, s) α - sieveBucketWeight F Z α|)
      hfixed
  have hunion_le : (μ.toOuterMeasure {c₁ | ¬ SieveStage1Good f θ c₁}).toReal ≤
      (μ.toOuterMeasure E_hash).toReal + (μ.toOuterMeasure E_est).toReal := by
    have h1 := (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
      (MeasureTheory.measure_union_le E_hash E_est)
    exact ENNReal.toReal_le_add h1 (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  linarith

/-- Stage-2 failure probability bound: at most `1 / 100`. -/
theorem prob_not_stage2Good_le {n d m : ℕ} (f : BooleanFunction n) (Z : Fin d → BitString n)
    (xs : Fin m → BitString n) {θ : ℝ} (hθ : 0 < θ) :
    let N₂ := sieveEvalSamples d m θ
    ((PMF.uniformOfFintype (SieveStage2Coins n d N₂)).toOuterMeasure
      {c₂ | ¬ SieveStage2Good f Z xs θ c₂}).toReal ≤ 1 / 100 := by
  classical
  dsimp only
  set N₂ := sieveEvalSamples d m θ
  set F : BitString n → ℝ := fun x ↦ signVal (f x)
  set ν := PMF.uniformOfFintype (SieveStage2Coins n d N₂)
  have hsingle (i : Fin m) (α : Finset (Fin d)) :
      ν.toOuterMeasure
        {c₂ | θ ^ 2 / 4 ≤ |sieveConvEst f Z c₂ α (xs i) - sieveBucketConv F Z α (xs i)|} ≤
        ENNReal.ofReal (2 * Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
    have h := PMF.uniform_abs_sum_div_sub_expect_ge_le (m := N₂)
      (fun p : BitString n × BitString d × BitString d ↦
        F (p.1 + linComb Z p.2.1) * chi ℝ α p.2.1 *
          (F (xs i + p.1 + linComb Z p.2.2) * chi ℝ α p.2.2))
      (fun p ↦ by simp [F]) (by positivity : (0 : ℝ) ≤ θ ^ 2 / 4)
    rwa [expect_convSample_eq F Z α (xs i)] at h
  have hcov : {c₂ : SieveStage2Coins n d N₂ | ¬ SieveStage2Good f Z xs θ c₂} ⊆
      ⋃ i ∈ (univ : Finset (Fin m)), ⋃ α ∈ (univ : Finset (Finset (Fin d))),
        {c₂ | θ ^ 2 / 4 ≤ |sieveConvEst f Z c₂ α (xs i) - sieveBucketConv F Z α (xs i)|} := by
    intro c₂ hc₂
    simp only [Set.mem_ofPred_eq, SieveStage2Good, not_forall, not_lt] at hc₂
    obtain ⟨i, α, h⟩ := hc₂
    exact Set.mem_biUnion (mem_univ i) (Set.mem_biUnion (mem_univ α) h)
  have hunion : ν.toOuterMeasure {c₂ | ¬ SieveStage2Good f Z xs θ c₂} ≤
      ENNReal.ofReal (2 * (max m 1 : ℝ) * (2 : ℝ) ^ d *
        Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
    calc ν.toOuterMeasure _
        ≤ ν.toOuterMeasure (⋃ i ∈ (univ : Finset (Fin m)),
            ⋃ α ∈ (univ : Finset (Finset (Fin d))),
              {c₂ | θ ^ 2 / 4 ≤ |sieveConvEst f Z c₂ α (xs i) - sieveBucketConv F Z α (xs i)|}) :=
          MeasureTheory.measure_mono hcov
      _ ≤ ∑ i : Fin m, ∑ α : Finset (Fin d), ν.toOuterMeasure
            {c₂ | θ ^ 2 / 4 ≤ |sieveConvEst f Z c₂ α (xs i) - sieveBucketConv F Z α (xs i)|} :=
          (MeasureTheory.measure_biUnion_finset_le _ _).trans
            (sum_le_sum fun _ _ ↦ MeasureTheory.measure_biUnion_finset_le _ _)
      _ ≤ ∑ _i : Fin m, ∑ _α : Finset (Fin d),
            ENNReal.ofReal (2 * Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun α _ ↦ hsingle i α
      _ = ENNReal.ofReal ((m : ℝ) * ((2 : ℝ) ^ d *
            (2 * Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)))) := by
          simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (2 * (max m 1 : ℝ) * (2 : ℝ) ^ d *
            Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hm : (m : ℝ) ≤ (max m 1 : ℝ) := by exact_mod_cast le_max_left m 1
          have hnn : 0 ≤ (2 : ℝ) ^ d * (2 * Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)) := by
            positivity
          calc (m : ℝ) * ((2 : ℝ) ^ d * (2 * Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2)))
              ≤ (max m 1 : ℝ) * ((2 : ℝ) ^ d *
                  (2 * Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2))) :=
                mul_le_mul_of_nonneg_right hm hnn
            _ = 2 * (max m 1 : ℝ) * (2 : ℝ) ^ d *
                  Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2) := by ring
  have hbound : 2 * (max m 1 : ℝ) * (2 : ℝ) ^ d *
      Real.exp (-((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2) ≤ 1 / 100 := by
    rw [show -((N₂ : ℝ) * (θ ^ 2 / 4) ^ 2) / 2 = -((θ ^ 4 / 32) * (N₂ : ℝ)) by ring]
    have hK_pos : (0 : ℝ) < 2 * (max m 1 : ℝ) * (2 : ℝ) ^ d := by
      have hm1 : (1 : ℝ) ≤ (max m 1 : ℝ) := by exact_mod_cast le_max_right m 1
      positivity
    have hN₂_ge : Real.log ((2 * (max m 1 : ℝ) * (2 : ℝ) ^ d) / (1 / 100)) / (θ ^ 4 / 32) ≤
        (N₂ : ℝ) := by
      have heq : Real.log ((2 * (max m 1 : ℝ) * (2 : ℝ) ^ d) / (1 / 100)) / (θ ^ 4 / 32) =
          32 / θ ^ 4 * Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d) := by
        rw [show (2 * (max m 1 : ℝ) * (2 : ℝ) ^ d) / (1 / 100 : ℝ) =
            200 * (max m 1 : ℝ) * (2 : ℝ) ^ d by ring]
        field_simp [hθ.ne']
      rw [heq]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    exact Real.mul_exp_neg_le_of_log le_rfl hK_pos (by positivity) (by norm_num) hN₂_ge
  have hne := PMF.toOuterMeasure_ne_top ν {c₂ | ¬ SieveStage2Good f Z xs θ c₂}
  exact (ENNReal.le_ofReal_iff_toReal_le hne (by norm_num)).mp
    (hunion.trans (ENNReal.ofReal_le_ofReal hbound))

/-- Correctness and query complexity of the non-adaptive implicit sieve algorithm: for any `θ > 0`,
`m : ℕ`, `f : BooleanFunction n`, and `xs : Fin m → BitString n`, `implicitSieveTree` makes at most
`2 N₁ + (m + 1) N₂ + m = Õ(m / θ⁴)` queries and, with probability at least `94 / 100` (in fact
`≥ 97 / 100`), recovers the sign evaluations of all Fourier characters of weight `≥ θ` (and only
characters of weight `≥ θ / 2`) at every point `xs i`. -/
theorem implicitSieve_correct {n m : ℕ} (f : BooleanFunction n) (xs : Fin m → BitString n)
    {θ : ℝ} (hθ : 0 < θ) :
    let d := sieveHashDim θ
    let N₁ := sieveWeightSamples d θ
    let N₂ := sieveEvalSamples d m θ
    (∀ c₁ c₂, (implicitSieveTree (d := d) (N₁ := N₁) (N₂ := N₂) θ xs c₁ c₂).depth ≤
      2 * N₁ + (m + 1) * N₂ + m) ∧
    (94 / 100 : ℝ) ≤
      ((PMF.uniformOfFintype (SieveStage1Coins n d N₁ × SieveStage2Coins n d N₂)).toOuterMeasure
        {c | let out := (implicitSieveTree θ xs c.1 c.2).eval f
          ∃ rep : Finset (Fin d) → Finset (Fin n),
            Set.InjOn rep (out.1 : Set (Finset (Fin d))) ∧
            (#out.1 : ℝ) ≤ 4 / θ ^ 2 ∧
            (∀ S : Finset (Fin n), θ ≤ |fourierCoeff (fun x ↦ signVal (f x)) S| →
              ∃ α ∈ out.1, rep α = S) ∧
            (∀ α ∈ out.1, θ / 2 ≤ |fourierCoeff (fun x ↦ signVal (f x)) (rep α)|) ∧
            (∀ (i : Fin m) (α : Finset (Fin d)), α ∈ out.1 →
              signVal (out.2.1 i α) = chi ℝ (rep α) (xs i)) ∧
            (∀ i : Fin m, out.2.2 i = f (xs i))}).toReal := by
  classical
  dsimp only
  set d := sieveHashDim θ
  set N₁ := sieveWeightSamples d θ
  set N₂ := sieveEvalSamples d m θ
  refine ⟨fun c₁ c₂ ↦ depth_implicitSieveTree_le θ xs c₁ c₂, ?_⟩
  set μ := PMF.uniformOfFintype (SieveStage1Coins n d N₁ × SieveStage2Coins n d N₂)
  set Good : Set (SieveStage1Coins n d N₁ × SieveStage2Coins n d N₂) :=
    {c | let out := (implicitSieveTree θ xs c.1 c.2).eval f
      ∃ rep : Finset (Fin d) → Finset (Fin n),
        Set.InjOn rep (out.1 : Set (Finset (Fin d))) ∧
        (#out.1 : ℝ) ≤ 4 / θ ^ 2 ∧
        (∀ S : Finset (Fin n), θ ≤ |fourierCoeff (fun x ↦ signVal (f x)) S| →
          ∃ α ∈ out.1, rep α = S) ∧
        (∀ α ∈ out.1, θ / 2 ≤ |fourierCoeff (fun x ↦ signVal (f x)) (rep α)|) ∧
        (∀ (i : Fin m) (α : Finset (Fin d)), α ∈ out.1 →
          signVal (out.2.1 i α) = chi ℝ (rep α) (xs i)) ∧
        (∀ i : Fin m, out.2.2 i = f (xs i))}
  have hbad_sub : Goodᶜ ⊆
      {c : SieveStage1Coins n d N₁ × SieveStage2Coins n d N₂ | ¬ SieveStage1Good f θ c.1} ∪
      {c : SieveStage1Coins n d N₁ × SieveStage2Coins n d N₂ |
        ¬ SieveStage2Good f c.1.1 xs θ c.2} := by
    intro c hc
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨hg1, hg2⟩ := hnot
    apply hc
    simp only [Good, Set.mem_ofPred_eq, eval_implicitSieveTree, sieveEval]
    obtain ⟨rep, hp1, hp2, hinj, hcard⟩ := stage1Good_implies_isolated f hθ hg1
    refine ⟨rep, hinj, hcard, fun S hS ↦ ⟨bucketHash c.1.1 S, (hp2 S hS).1, (hp2 S hS).2⟩,
      fun α hα ↦ (hp1 α hα).2.1.le,
      fun i α hα ↦ sieveMatrixEntry_eq_chi f xs hg2 (fun β hβ ↦ (hp1 β hβ).2.2) hα i,
      fun _ ↦ trivial⟩
  have hfail1 : (μ.toOuterMeasure {c | ¬ SieveStage1Good f θ c.1}).toReal ≤ 2 / 100 := by
    have heq := toOuterMeasure_uniform_prod_fst
      (α := SieveStage1Coins n d N₁) (β := SieveStage2Coins n d N₂)
      {c₁ | ¬ SieveStage1Good f θ c₁}
    exact (le_of_eq heq).trans (prob_not_stage1Good_le f hθ)
  have hfail2 : (μ.toOuterMeasure {c | ¬ SieveStage2Good f c.1.1 xs θ c.2}).toReal ≤ 1 / 100 :=
    toOuterMeasure_uniform_prod_avg_le
      (α := SieveStage1Coins n d N₁) (β := SieveStage2Coins n d N₂)
      (fun c₁ c₂ ↦ ¬ SieveStage2Good f c₁.1 xs θ c₂)
      (fun c₁ ↦ prob_not_stage2Good_le f c₁.1 xs hθ)
  have hfail : (μ.toOuterMeasure Goodᶜ).toReal ≤ 3 / 100 := by
    have h1 := (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hbad_sub).trans
      (MeasureTheory.measure_union_le _ _)
    have h2 := ENNReal.toReal_le_add h1 (PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_ne_top _ _)
    linarith
  have hcompl := PMF.toOuterMeasure_toReal_add_compl μ Good
  linarith

end CslibFrontier.Foundations.BooleanAnalysis
