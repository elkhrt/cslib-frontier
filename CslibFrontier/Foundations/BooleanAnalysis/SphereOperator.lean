module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.LinearCombination

/-!
# Hamming sphere averaging operators on the Boolean hypercube

This module defines the Hamming sphere averaging operator `S_d` (`sphereOp`) and its
parity-averaged counterpart `S'_d = (S_d + S_{d+1}) / 2` (`avgSphereOp`) on real-valued functions
over the Boolean hypercube `ι → Bool`, proves their Fourier diagonalization in terms of binary
Krawtchouk polynomials, establishes their reflection symmetries, and proves a quantitative
birthday-coupling comparison between the sphere eigenvalues and the Bonami--Beckner noise
eigenvalues `(1 - 2c / n) ^ k`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.sphereOp`: the Hamming sphere averaging operator
  `S_d f(x) = (1 / C(n, d)) ∑_{hammingDist x y = d} f(y)`.
* `CslibFrontier.Foundations.BooleanAnalysis.avgSphereOp`: the parity-averaged sphere operator
  `S'_d = (S_d + S_{d+1}) / 2`.
* `CslibFrontier.Foundations.BooleanAnalysis.binaryKrawtchouk`: the binary Krawtchouk value
  `K_d(k; n) = ∑_{j=0}^d (-1)^j C(k, j) C(n - k, d - j)`.
* `CslibFrontier.Foundations.BooleanAnalysis.sphereEigenvalue`: the normalized eigenvalue
  `λ_d(k) = K_d(k; n) / C(n, d)` of `S_d` on degree-`k` Fourier characters.
* `CslibFrontier.Foundations.BooleanAnalysis.avgSphereNoiseDiffEigenvalue`: the spectral
  difference `(λ_d(k) + λ_{d+1}(k)) / 2 - (1 - 2d / n) ^ k` between `S'_d` and the noise
  operator `T_{1 - 2d / n}`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.sum_chi_hammingNorm_eq`: character sums over a
  Hamming sphere evaluate to binary Krawtchouk values.
* `CslibFrontier.Foundations.BooleanAnalysis.sphereOp_chi`,
  `CslibFrontier.Foundations.BooleanAnalysis.fourierCoeff_sphereOp`: Fourier diagonalization of
  `S_d`.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_mul_avgSphereOp_sub_noiseOp`: exact Fourier
  expansion of the quadratic-form difference `⟨f, S'_d f⟩ - ⟨f, T_{1 - 2d / n} f⟩`.
* `CslibFrontier.Foundations.BooleanAnalysis.sphereEigenvalue_sub_left`,
  `CslibFrontier.Foundations.BooleanAnalysis.sphereEigenvalue_sub_right`: reflection symmetries
  `λ_{n - d}(k) = (-1)^k λ_d(k)` and `λ_d(n - k) = (-1)^d λ_d(k)`.
* `CslibFrontier.Foundations.BooleanAnalysis.abs_sphereEigenvalue_sub_pow_le`: birthday coupling
  bound `|λ_c(k) - (1 - 2c / n) ^ k| ≤ k ^ 2 / n`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib.BitString
open scoped BigOperators

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamming sphere averaging operator `S_d`: `sphereOp d f x` is the average of `f y` over
all `y` at Hamming distance `d` from `x`. -/
noncomputable def sphereOp (d : ℕ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (∑ y : ι → Bool with hammingDist x y = d, f y) / ((Fintype.card ι).choose d : ℝ)

/-- Pointwise evaluation formula for `sphereOp`. -/
theorem sphereOp_apply (d : ℕ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    sphereOp d f x =
      (∑ y : ι → Bool with hammingDist x y = d, f y) / ((Fintype.card ι).choose d : ℝ) := by
  rw [sphereOp]

/-- The parity-averaged Hamming sphere operator `S'_d = (1 / 2) S_d + (1 / 2) S_{d+1}`. -/
noncomputable def avgSphereOp (d : ℕ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (sphereOp d f x + sphereOp (d + 1) f x) / 2

/-- Pointwise evaluation formula for `avgSphereOp`. -/
theorem avgSphereOp_apply (d : ℕ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    avgSphereOp d f x = (sphereOp d f x + sphereOp (d + 1) f x) / 2 := by
  rw [avgSphereOp]

/-- The binary Krawtchouk value `K_d(k; n) = ∑_{j=0}^d (-1)^j C(k, j) C(n - k, d - j)`. -/
def binaryKrawtchouk (n d k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1),
    (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((n - k).choose (d - j) : ℤ)

/-- Expansion formula for `binaryKrawtchouk`. -/
theorem binaryKrawtchouk_eq (n d k : ℕ) :
    binaryKrawtchouk n d k =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((n - k).choose (d - j) : ℤ) := by
  rw [binaryKrawtchouk]

/-- The eigenvalue of the Hamming sphere operator `S_d` on Fourier characters of degree `k` in
dimension `n`: `λ_d(k) = K_d(k; n) / C(n, d)`. -/
noncomputable def sphereEigenvalue (n d k : ℕ) : ℝ :=
  (binaryKrawtchouk n d k : ℝ) / (n.choose d : ℝ)

/-- Expansion formula for `sphereEigenvalue`. -/
theorem sphereEigenvalue_eq (n d k : ℕ) :
    sphereEigenvalue n d k = (binaryKrawtchouk n d k : ℝ) / (n.choose d : ℝ) := by
  rw [sphereEigenvalue]

/-- The spectral difference `δ(k) = (λ_d(k) + λ_{d+1}(k)) / 2 - (1 - 2d / n) ^ k` between
`avgSphereOp d` and `noiseOp (1 - 2d / n)` on characters of degree `k`. -/
noncomputable def avgSphereNoiseDiffEigenvalue (n d k : ℕ) : ℝ :=
  (sphereEigenvalue n d k + sphereEigenvalue n (d + 1) k) / 2 -
    (1 - 2 * (d : ℝ) / (n : ℝ)) ^ k

/-- Expansion formula for `avgSphereNoiseDiffEigenvalue`. -/
theorem avgSphereNoiseDiffEigenvalue_eq (n d k : ℕ) :
    avgSphereNoiseDiffEigenvalue n d k =
      (sphereEigenvalue n d k + sphereEigenvalue n (d + 1) k) / 2 -
        (1 - 2 * (d : ℝ) / (n : ℝ)) ^ k := by
  rw [avgSphereNoiseDiffEigenvalue]

end Definitions

/-! ### Fourier Diagonalization of the Sphere Operator -/

private lemma filter_true_eq_hammingNorm (n : ℕ) (z : Fin n → Bool) :
    #(Finset.univ.filter fun i : Fin n ↦ z i = true) = hammingNorm z := by
  simp only [hammingNorm, Bool.zero_eq_false]
  congr 1; ext i; cases z i <;> simp

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < k) = k := by
  trans (Finset.range k).card
  · refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    have hj' : j < k := Finset.mem_range.mp hj
    exact ⟨⟨j, hj'.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  · exact Finset.card_range k

/-- Cardinality of the Hamming sphere of radius `d` in `Fin n → Bool` is `C(n, d)`. -/
theorem card_hammingNorm_eq (n d : ℕ) :
    #{z : Fin n → Bool | hammingNorm z = d} = n.choose d := by
  trans #(Finset.powersetCard d (Finset.univ : Finset (Fin n)))
  · refine Finset.card_bij (fun z _ ↦ Finset.univ.filter fun i ↦ z i = true) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (filter_true_eq_hammingNorm n z).trans (Finset.mem_filter.mp hz).2⟩
    · intro z₁ _ z₂ _ heq
      ext i
      have hi := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : z₁ i <;> cases h2 : z₂ i <;> simp_all
    · intro A hA
      refine ⟨fun i ↦ decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← filter_true_eq_hammingNorm]
        have hf : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ A) = true) = A := by
          ext i; simp
        rw [hf, (Finset.mem_powersetCard.mp hA).2]
      · ext i; simp
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Sum of `χ_U(z)` over all `z : Fin n → Bool` of Hamming weight `d` equals the binary
Krawtchouk value `binaryKrawtchouk n d #U`. -/
theorem sum_chi_hammingNorm_eq (n d : ℕ) (U : Finset (Fin n)) :
    ∑ z : Fin n → Bool with hammingNorm z = d, chi ℝ U z =
      (binaryKrawtchouk n d #U : ℝ) := by
  have hsum_A : ∑ z : Fin n → Bool with hammingNorm z = d, chi ℝ U z =
      ∑ A ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
        (-1 : ℝ) ^ #(U ∩ A) := by
    refine Finset.sum_bij (fun z _ ↦ Finset.univ.filter fun i ↦ z i = true) ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (filter_true_eq_hammingNorm n z).trans (Finset.mem_filter.mp hz).2⟩
    · intro z₁ _ z₂ _ heq
      ext i
      have hi := Finset.ext_iff.mp heq i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : z₁ i <;> cases h2 : z₂ i <;> simp_all
    · intro A hA
      refine ⟨fun i ↦ decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← filter_true_eq_hammingNorm]
        have hf : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ A) = true) = A := by
          ext i; simp
        rw [hf, (Finset.mem_powersetCard.mp hA).2]
      · ext i; simp
    · intro z _
      simp only [chi]
      have hprod : ∏ i ∈ U, (-1 : ℝ) ^ (z i).toNat =
          ∏ i ∈ U, if i ∈ Finset.univ.filter (fun j ↦ z j = true) then (-1 : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ by cases hz : z i <;> simp [hz]
      rw [hprod, Finset.prod_ite_mem, Finset.prod_const]
  rw [hsum_A, binaryKrawtchouk_eq]
  push_cast
  have hfiber :
      ∑ A ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), (-1 : ℝ) ^ #(U ∩ A) =
        ∑ j ∈ Finset.range (d + 1),
          ∑ A ∈ (Finset.powersetCard d (Finset.univ : Finset (Fin n))).filter
            (fun A ↦ #(U ∩ A) = j), (-1 : ℝ) ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A ↦ #(U ∩ A))
      (t := Finset.range (d + 1)) (fun A hA ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact (Finset.card_le_card Finset.inter_subset_right).trans
          (Finset.mem_powersetCard.mp hA).2.le)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_filter.mp hA).2]
  rw [hfiber]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcount :
      #((Finset.powersetCard d (Finset.univ : Finset (Fin n))).filter (fun A ↦ #(U ∩ A) = j)) =
        (#U).choose j * (n - #U).choose (d - j) := by
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcard_Uc : #(Uᶜ : Finset (Fin n)) = n - #U := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [← hcard_Uc, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    refine Finset.card_bij (fun A _ ↦ (U ∩ A, Uᶜ ∩ A)) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAd, hAj⟩ := Finset.mem_filter.mp hA
      have hcardA := (Finset.mem_powersetCard.mp hAd).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hAj⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, ?_⟩⟩
      have hdisj : Disjoint (U ∩ A) (Uᶜ ∩ A) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
      have hunion : (U ∩ A) ∪ (Uᶜ ∩ A) = A := by ext x; by_cases hx : x ∈ U <;> simp [hx]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcardA, hAj] at hsum
      dsimp only
      omega
    · intro A₁ _ A₂ _ heq
      have h1 : U ∩ A₁ = U ∩ A₂ := congrArg Prod.fst heq
      have h2 : Uᶜ ∩ A₁ = Uᶜ ∩ A₂ := congrArg Prod.snd heq
      ext x
      by_cases hx : x ∈ U
      · have := Finset.ext_iff.mp h1 x; simpa [hx] using this
      · have := Finset.ext_iff.mp h2 x; simpa [hx] using this
    · intro ⟨B, C⟩ hBC
      obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC
      obtain ⟨hBU, hBj⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨hCU, hCdj⟩ := Finset.mem_powersetCard.mp hC
      have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC ↦
        (Finset.mem_compl.mp (hCU hxC)) (hBU hxB)
      refine ⟨B ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hBj, hCdj]; omega⟩,
        ?_⟩, ?_⟩
      · have hUB : U ∩ (B ∪ C) = B := by
          ext x
          by_cases hxB : x ∈ B
          · simp [hxB, hBU hxB]
          · by_cases hxC : x ∈ C
            · have : x ∉ U := Finset.mem_compl.mp (hCU hxC)
              simp [hxB, hxC, this]
            · simp [hxB, hxC]
        rw [hUB, hBj]
      · ext x
        · by_cases hxB : x ∈ B
          · simp [hxB, hBU hxB]
          · by_cases hxC : x ∈ C
            · have : x ∉ U := Finset.mem_compl.mp (hCU hxC)
              simp [hxB, hxC, this]
            · simp [hxB, hxC]
        · by_cases hxC : x ∈ C
          · simp [hxC, Finset.mem_compl.mp (hCU hxC)]
          · by_cases hxB : x ∈ B
            · simp [hxC, hxB, hBU hxB]
            · simp [hxC, hxB]
  rw [hcount]
  push_cast
  ring

/-- Characters are eigenfunctions of the sphere operator `S_d`. -/
theorem sphereOp_chi (n d : ℕ) (U : Finset (Fin n)) (x : Fin n → Bool) :
    sphereOp d (chi ℝ U) x = sphereEigenvalue n d #U * chi ℝ U x := by
  rw [sphereOp_apply, sphereEigenvalue_eq, Fintype.card_fin]
  have hsum : ∑ y : Fin n → Bool with hammingDist x y = d, chi ℝ U y =
      (∑ z : Fin n → Bool with hammingNorm z = d, chi ℝ U z) * chi ℝ U x := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun y _ ↦ x + y) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hy.2]
      simp only [hammingNorm, hammingDist]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Bool.add_eq_xor, Bool.zero_eq_false]
      cases x i <;> cases y i <;> decide
    · intro y₁ _ y₂ _ h
      exact add_left_cancel h
    · intro z hz
      refine ⟨x + z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by
        ext i; simp [Bool.add_eq_xor]⟩
      rw [← (Finset.mem_filter.mp hz).2]
      simp only [hammingNorm, hammingDist]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        Bool.add_eq_xor, Bool.zero_eq_false]
      cases x i <;> cases z i <;> decide
    · intro y _
      rw [chi_add, mul_right_comm, chi_mul_self, one_mul]
  rw [hsum, sum_chi_hammingNorm_eq, div_mul_eq_mul_div]

private lemma sphereOp_sum {α : Type*} (s : Finset α) (n d : ℕ)
    (g : α → (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    sphereOp d (fun y ↦ ∑ a ∈ s, g a y) x = ∑ a ∈ s, sphereOp d (g a) x := by
  simp only [sphereOp_apply]
  rw [Finset.sum_comm, Finset.sum_div]

private lemma sphereOp_const_mul (n d : ℕ) (c : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    sphereOp d (fun y ↦ c * f y) x = c * sphereOp d f x := by
  simp only [sphereOp_apply]
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Fourier expansion of `S_d f`: `(S_d f)^(U) = λ_d(|U|) f̂(U)`. -/
theorem fourierCoeff_sphereOp (n d : ℕ) (f : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) :
    fourierCoeff (sphereOp d f) U = sphereEigenvalue n d #U * fourierCoeff f U := by
  have hf : f = fun y ↦ ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S y :=
    funext fun y ↦ (sum_fourierCoeff_mul_chi f y).symm
  have hS : sphereOp d f =
      fun x ↦ ∑ S : Finset (Fin n), (sphereEigenvalue n d #S * fourierCoeff f S) * chi ℝ S x := by
    funext x
    conv_lhs => rw [hf]
    rw [sphereOp_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [sphereOp_const_mul, sphereOp_chi]
    ring
  rw [hS, fourierCoeff_sum_mul_chi]

/-- Exact Fourier expansion for the quadratic-form difference
`⟨f, S'_d f⟩ - ⟨f, T_{1 - 2d / n} f⟩`. -/
theorem expect_mul_avgSphereOp_sub_noiseOp (n d : ℕ) (f : (Fin n → Bool) → ℝ) :
    (𝔼 x, f x * avgSphereOp d f x) - (𝔼 x, f x * noiseOp (1 - 2 * (d : ℝ) / (n : ℝ)) f x) =
      ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * avgSphereNoiseDiffEigenvalue n d #U := by
  have havg : 𝔼 x, f x * avgSphereOp d f x =
      ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 *
        ((sphereEigenvalue n d #U + sphereEigenvalue n (d + 1) #U) / 2) := by
    have hsplit : (fun x ↦ f x * avgSphereOp d f x) =
        fun x ↦ (1 / 2 : ℝ) * (f x * sphereOp d f x) +
          (1 / 2 : ℝ) * (f x * sphereOp (d + 1) f x) := by
      funext x; rw [avgSphereOp_apply]; ring
    rw [hsplit, expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      expect_mul_eq_sum_fourierCoeff_mul, expect_mul_eq_sum_fourierCoeff_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [fourierCoeff_sphereOp, fourierCoeff_sphereOp]
    ring
  rw [havg, expect_mul_noiseOp_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [avgSphereNoiseDiffEigenvalue_eq]
  ring

/-! ### Symmetries and Basic Bounds on `sphereEigenvalue` -/

/-- `|λ_d(k)| ≤ 1` for all `d ≤ n` and `k ≤ n`. -/
theorem abs_sphereEigenvalue_le_one {n d k : ℕ} (hd : d ≤ n) (hk : k ≤ n) :
    |sphereEigenvalue n d k| ≤ 1 := by
  let U : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < k
  have hU : #U = k := card_filter_lt_eq hk
  have hpos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [sphereEigenvalue_eq, ← hU, ← sum_chi_hammingNorm_eq, abs_div, abs_of_pos hpos,
    div_le_one hpos]
  calc
    |∑ z : Fin n → Bool with hammingNorm z = d, chi ℝ U z|
        ≤ ∑ z : Fin n → Bool with hammingNorm z = d, |chi ℝ U z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _z : Fin n → Bool with hammingNorm _z = d, (1 : ℝ) :=
        Finset.sum_congr rfl fun z _ ↦ abs_chi U z
    _ = (n.choose d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_hammingNorm_eq]

private lemma hammingNorm_not_add {n : ℕ} (z : Fin n → Bool) :
    hammingNorm (fun i ↦ !z i) + hammingNorm z = n := by
  simp only [hammingNorm, Bool.zero_eq_false]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n ↦ z i ≠ false)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h1 : (Finset.univ.filter fun i : Fin n ↦ (!z i) ≠ false) =
      Finset.univ.filter fun i : Fin n ↦ ¬ (z i ≠ false) := by
    ext i; cases z i <;> simp
  rw [h1, add_comm]
  exact h

/-- Complementing `d ↔ n - d`: `λ_{n - d}(k) = (-1)^k λ_d(k)`. -/
theorem sphereEigenvalue_sub_left {n d k : ℕ} (hd : d ≤ n) (hk : k ≤ n) :
    sphereEigenvalue n (n - d) k = (-1 : ℝ) ^ k * sphereEigenvalue n d k := by
  let U : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < k
  have hU : #U = k := card_filter_lt_eq hk
  rw [sphereEigenvalue_eq, sphereEigenvalue_eq, Nat.choose_symm hd, ← hU,
    ← sum_chi_hammingNorm_eq, ← sum_chi_hammingNorm_eq, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun z _ ↦ fun i ↦ !z i) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := hammingNorm_not_add z
    omega
  · intro z₁ _ z₂ _ h
    ext i
    simpa using congrArg (!·) (congrFun h i)
  · intro z hz
    refine ⟨fun i ↦ !z i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext i; simp⟩
    have := hammingNorm_not_add z
    have := (Finset.mem_filter.mp hz).2
    omega
  · intro z _
    have hnot : (fun i ↦ !z i) = z + fun _ ↦ true := by
      ext i; simp [Bool.add_eq_xor]
    rw [hnot, chi_add, chi_const_true]
    have hsq : (-1 : ℝ) ^ #U * (-1 : ℝ) ^ #U = 1 := by rw [← mul_pow]; norm_num
    linear_combination -chi ℝ U z * hsq

/-- Complementing `k ↔ n - k`: `λ_d(n - k) = (-1)^d λ_d(k)`. -/
theorem sphereEigenvalue_sub_right {n d k : ℕ} (hk : k ≤ n) :
    sphereEigenvalue n d (n - k) = (-1 : ℝ) ^ d * sphereEigenvalue n d k := by
  let U : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < k
  have hU : #U = k := card_filter_lt_eq hk
  have hUc : #(Uᶜ : Finset (Fin n)) = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hU]
  rw [sphereEigenvalue_eq, sphereEigenvalue_eq, ← hUc, ← hU,
    ← sum_chi_hammingNorm_eq, ← sum_chi_hammingNorm_eq, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzd : hammingNorm z = d := (Finset.mem_filter.mp hz).2
  have hchi_univ : chi ℝ (Finset.univ : Finset (Fin n)) z = (-1 : ℝ) ^ d := by
    rw [← hzd]
    simp only [chi, hammingNorm, Bool.zero_eq_false]
    have hprod : ∏ i : Fin n, (-1 : ℝ) ^ (z i).toNat =
        ∏ i : Fin n, if z i ≠ false then (-1 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ by cases z i <;> simp
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hprod_compl : chi ℝ Uᶜ z * chi ℝ U z = chi ℝ (Finset.univ : Finset (Fin n)) z := by
    rw [← chi_union disjoint_compl_left,
      show Uᶜ ∪ U = Finset.univ by ext i; by_cases i ∈ U <;> simp]
  calc
    chi ℝ Uᶜ z = chi ℝ Uᶜ z * (chi ℝ U z * chi ℝ U z) := by rw [chi_mul_self, mul_one]
    _ = (chi ℝ Uᶜ z * chi ℝ U z) * chi ℝ U z := by ring
    _ = (-1 : ℝ) ^ d * chi ℝ U z := by rw [hprod_compl, hchi_univ]

/-! ### Birthday Coupling Bound -/

/-- Elementary union bound: `1 - ∏_{j < k} (1 - j / n) ≤ k^2 / (2n)` for `k ≤ n`, `1 ≤ n`. -/
private lemma one_sub_descFactorial_div_pow_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k ≤ (k : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : ∀ m ≤ n, (n.descFactorial m : ℝ) / (n : ℝ) ^ m =
      ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, pow_succ, Nat.cast_mul,
        mul_comm ((n - m : ℕ) : ℝ), mul_div_mul_comm, ih (by omega)]
      congr 1
      rw [Nat.cast_sub (by omega : m ≤ n), sub_div, div_self hn_pos.ne']
  rw [hprod k hk]
  have hP_le : ∀ m ≤ n, ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) ≤ 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ]
      have h1 : ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) ≤ 1 := ih (by omega)
      have h0 : 0 ≤ ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) :=
        Finset.prod_nonneg fun j hj ↦ by
          rw [sub_nonneg, div_le_one hn_pos]
          have : j < m := Finset.mem_range.mp hj
          exact_mod_cast (show j ≤ n by omega)
      have hm0 : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
        rw [sub_nonneg, div_le_one hn_pos]
        exact_mod_cast (show m ≤ n by omega)
      have hm1 : 1 - (m : ℝ) / (n : ℝ) ≤ 1 := by
        linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) m) hn_pos.le]
      nlinarith
  have hunion : ∀ m ≤ n, 1 - ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) ≤
      ∑ j ∈ Finset.range m, (j : ℝ) / (n : ℝ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hPm := hP_le m (by omega)
      have hterm_nonneg : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
      have hih := ih (by omega)
      nlinarith
  have hsum_le : ∑ j ∈ Finset.range k, (j : ℝ) / (n : ℝ) ≤ (k : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    rw [← Finset.sum_div]
    have hnat_sum : (2 : ℝ) * ∑ j ∈ Finset.range k, (j : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two k
      have h1r : (2 : ℝ) * ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) h1
        push_cast at h
        exact h
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      rw [h1r]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith
  exact (hunion k hk).trans hsum_le

/-- Birthday coupling bound: for `1 ≤ n`, `c ≤ n`, and `k ≤ n`,
`|λ_c(k) - (1 - 2c / n) ^ k| ≤ k ^ 2 / n`. -/
theorem abs_sphereEigenvalue_sub_pow_le {n c k : ℕ} (hn : 1 ≤ n) (hc : c ≤ n) (hk : k ≤ n) :
    |sphereEigenvalue n c k - (1 - 2 * (c : ℝ) / (n : ℝ)) ^ k| ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnc_pos : (0 : ℝ) < (n.choose c : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hc)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have hsum_g (z : Fin n → Bool) (hz : hammingNorm z = c) :
      (∑ g : Fin k → Fin n, ∏ r : Fin k, signVal (z (g r))) / (n : ℝ) ^ k =
        (1 - 2 * (c : ℝ) / (n : ℝ)) ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin n) ↦ signVal (z i)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]
    congr 1
    have hsum_z : ∑ i : Fin n, signVal (z i) = (n : ℝ) - 2 * (c : ℝ) := by
      have h1 : ∑ i : Fin n, signVal (z i) =
          ∑ i : Fin n, (1 - 2 * if z i ≠ false then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ by cases z i <;> norm_num [signVal]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
      have hfilt : #(Finset.univ.filter fun i : Fin n ↦ z i ≠ false) = c := by
        simpa [hammingNorm, hammingDist, Pi.zero_apply, Bool.zero_eq_false] using hz
      rw [hfilt]
    rw [hsum_z, sub_div, div_self hn_pos.ne', mul_div_assoc]
  let Sph := Finset.univ.filter fun z : Fin n → Bool ↦ hammingNorm z = c
  have hSph_card : (#Sph : ℝ) = (n.choose c : ℝ) := by
    exact_mod_cast card_hammingNorm_eq n c
  have havg_all :
      (1 - 2 * (c : ℝ) / (n : ℝ)) ^ k =
        (∑ g : Fin k → Fin n,
          (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)) / (n : ℝ) ^ k := by
    have h1 : (∑ z ∈ Sph, (∑ g : Fin k → Fin n, ∏ r : Fin k, signVal (z (g r))) / (n : ℝ) ^ k) /
        (n.choose c : ℝ) = (1 - 2 * (c : ℝ) / (n : ℝ)) ^ k := by
      have hcongr : ∑ z ∈ Sph, (∑ g : Fin k → Fin n, ∏ r : Fin k, signVal (z (g r))) / (n : ℝ) ^ k =
          ∑ _z ∈ Sph, (1 - 2 * (c : ℝ) / (n : ℝ)) ^ k :=
        Finset.sum_congr rfl fun z hz ↦ hsum_g z (Finset.mem_filter.mp hz).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hSph_card, mul_div_cancel_left₀ _ hnc_pos.ne']
    rw [← h1, ← Finset.sum_div, Finset.sum_comm, div_div, mul_comm ((n : ℝ) ^ k), ← div_div,
      Finset.sum_div]
  have hinj_val (g : Fin k → Fin n) (hg : Function.Injective g) :
      (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ) =
        sphereEigenvalue n c k := by
    let U : Finset (Fin n) := Finset.univ.image g
    have hU_card : #U = k := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    have hprod_eq (z : Fin n → Bool) : ∏ r : Fin k, signVal (z (g r)) = chi ℝ U z := by
      rw [chi_eq_prod_signVal, Finset.prod_image (fun a _ b _ h ↦ hg h)]
    simp_rw [hprod_eq]
    rw [sum_chi_hammingNorm_eq, hU_card, sphereEigenvalue_eq]
  let Inj : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  let NonInj : Finset (Fin k → Fin n) := Finset.univ.filter fun g ↦ ¬ Function.Injective g
  have hInj_card : #Inj = n.descFactorial k := by
    have h1 : #Inj = Fintype.card (Fin k ↪ Fin n) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        ⟨fun g ↦ ⟨g.1, g.2⟩, fun e ↦ ⟨e.1, e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard_sum : #Inj + #NonInj = n ^ k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → Fin n)))
      (fun g : Fin k → Fin n ↦ Function.Injective g)
    simpa [Inj, NonInj, Fintype.card_fin] using this
  rw [havg_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
  have hsum_inj : ∑ g ∈ Inj, (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ) =
      (#Inj : ℝ) * sphereEigenvalue n c k := by
    rw [Finset.sum_congr rfl fun g hg ↦ hinj_val g (Finset.mem_filter.mp hg).2,
      Finset.sum_const, nsmul_eq_mul]
  change |sphereEigenvalue n c k -
      ((∑ g ∈ Inj, (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)) +
        ∑ g ∈ NonInj, (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)) /
        (n : ℝ) ^ k| ≤ (k : ℝ) ^ 2 / (n : ℝ)
  rw [hsum_inj]
  have hdiff_eq :
      sphereEigenvalue n c k -
          ((#Inj : ℝ) * sphereEigenvalue n c k +
            ∑ g ∈ NonInj, (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)) /
            (n : ℝ) ^ k =
        (∑ g ∈ NonInj,
          (sphereEigenvalue n c k -
            (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ))) / (n : ℝ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (#Inj : ℝ) + (#NonInj : ℝ) = (n : ℝ) ^ k := by exact_mod_cast hcard_sum
    field_simp [hnk_pos.ne']
    linear_combination -(sphereEigenvalue n c k) * hcard_r
  rw [hdiff_eq, abs_div, abs_of_pos hnk_pos]
  have hterm_le (g : Fin k → Fin n) :
      |sphereEigenvalue n c k -
          (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)| ≤ 2 := by
    have h1 := abs_sphereEigenvalue_le_one hc hk
    have h2 : |(∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnc_pos, div_le_one hnc_pos]
      calc
        |∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))|
            ≤ ∑ z ∈ Sph, |∏ r : Fin k, signVal (z (g r))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _z ∈ Sph, (1 : ℝ) := Finset.sum_congr rfl fun z _ ↦ by
            rw [Finset.abs_prod]
            exact Finset.prod_eq_one fun r _ ↦ abs_signVal _
        _ = (n.choose c : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hSph_card]
    linarith [abs_sub (sphereEigenvalue n c k)
      ((∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ))]
  calc
    |∑ g ∈ NonInj, (sphereEigenvalue n c k -
          (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ))| / (n : ℝ) ^ k
        ≤ (∑ g ∈ NonInj, |sphereEigenvalue n c k -
          (∑ z ∈ Sph, ∏ r : Fin k, signVal (z (g r))) / (n.choose c : ℝ)|) / (n : ℝ) ^ k := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _g ∈ NonInj, (2 : ℝ)) / (n : ℝ) ^ k := by
          gcongr with g _; exact hterm_le g
    _ = 2 * ((#NonInj : ℝ) / (n : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = 2 * (1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) := by
          have hcard_r : (n.descFactorial k : ℝ) + (#NonInj : ℝ) = (n : ℝ) ^ k := by
            rw [← hInj_card]; exact_mod_cast hcard_sum
          congr 1
          field_simp [hnk_pos.ne']
          linarith
    _ ≤ 2 * ((k : ℝ) ^ 2 / (2 * (n : ℝ))) := by
          gcongr; exact one_sub_descFactorial_div_pow_le hn hk
    _ = (k : ℝ) ^ 2 / (n : ℝ) := by ring

end CslibFrontier.Foundations.BooleanAnalysis
