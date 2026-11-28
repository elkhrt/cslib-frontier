module

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Polynomial Characterization of Approximate Degree

Linear programming strong duality characterization of the approximate degree of real and Boolean
functions on the Boolean hypercube.

Given a function `f : {0, 1}^ι → ℝ` whose `ε`-approximate degree is at least `d` (`d ≥ 1`, `ε ≥ 0`),
there exists a dual polynomial `ψ : {0, 1}^ι → ℝ` with unit `ℓ¹`-norm (`∑ x, |ψ x| = 1`),
correlation strictly exceeding `ε` (`∑ x, f x * ψ x > ε`), and vanishing Fourier coefficients on
every subset of cardinality strictly less than `d` (pure high degree at least `d`).

For `{0, 1}`-valued Boolean functions `f : BooleanFunction n` measured by
`Cslib.QueryComplexity.approxDegree ε f` (`0 ≤ ε < 1/2`), this yields a unit-`ℓ¹` dual polynomial
`ψ : BitString n → ℝ` for `signVal ∘ f` with `∑ x, signVal (f x) * ψ x ≥ 2 * ε` and vanishing
Fourier coefficients below `d`, covering all `d : ℕ` including `d = 0`.

## Main results

* `CslibFrontier.QueryComplexity.exists_dual_polynomial_real`: dual polynomial existence for real
  functions on `{0, 1}^ι` whenever no degree `< d` polynomial uniformly approximates `f` within `ε`.
* `CslibFrontier.QueryComplexity.exists_dual_polynomial`: dual polynomial characterization of
  `Cslib.QueryComplexity.approxDegree` for Boolean functions on `BitString n`.
-/

public section

namespace CslibFrontier.QueryComplexity

open scoped NNReal
open Cslib Cslib.BitString Finset Matrix

/-- Dual polynomial characterization for real-valued functions on `{0, 1}^ι`: if `d ≥ 1`, `ε ≥ 0`,
and no real polynomial of degree at most `d - 1` approximates `f` uniformly within `ε`, then there
exists `ψ : (ι → Bool) → ℝ` with `∑ x, |ψ x| = 1`, `ε < ∑ x, f x * ψ x`, and `fourierCoeff ψ S = 0`
for every `S : Finset ι` with `S.card < d`. -/
theorem exists_dual_polynomial_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {d : ℕ} (hd : 1 ≤ d)
    (hno : ∀ p ∈ lowDegree ℝ ι (d - 1), ¬ ∀ x, |f x - p x| ≤ ε) :
    ∃ ψ : (ι → Bool) → ℝ,
      (∑ x, |ψ x|) = 1 ∧
      ε < (∑ x, f x * ψ x) ∧
      ∀ S : Finset ι, S.card < d → fourierCoeff ψ S = 0 := by
  classical
  let Low := {S : Finset ι // S.card < d}
  let A : Matrix ((ι → Bool) ⊕ (ι → Bool)) (Unit ⊕ Low) ℝ :=
    Matrix.of fun r col =>
      match r, col with
      | .inl _, .inl () => -1
      | .inl x, .inr S => chi ℝ S.1 x
      | .inr _, .inl () => -1
      | .inr x, .inr S => -chi ℝ S.1 x
  let b : (ι → Bool) ⊕ (ι → Bool) → ℝ :=
    fun r => match r with | .inl x => f x | .inr x => -f x
  let c : Unit ⊕ Low → ℝ :=
    fun col => match col with | .inl () => -1 | .inr _ => 0
  let L1f : ℝ := ∑ x, |f x|
  have hP : ∃ u : Unit ⊕ Low → ℝ, A *ᵥ u ≤ b := by
    refine ⟨fun col => match col with | .inl () => L1f | .inr _ => 0, fun r => ?_⟩
    cases r with
    | inl x =>
      have hle : |f x| ≤ L1f :=
        Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
      have hrow : (A *ᵥ fun col => match col with | .inl () => L1f | .inr _ => 0) (.inl x) =
          -L1f := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A]
      rw [hrow]
      change -L1f ≤ f x
      linarith [(abs_le.mp hle).1]
    | inr x =>
      have hle : |f x| ≤ L1f :=
        Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
      have hrow : (A *ᵥ fun col => match col with | .inl () => L1f | .inr _ => 0) (.inr x) =
          -L1f := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A]
      rw [hrow]
      change -L1f ≤ -f x
      linarith [(abs_le.mp hle).2]
  have hD : ∃ y : (ι → Bool) ⊕ (ι → Bool) → ℝ, 0 ≤ y ∧ y ᵥ* A = c := by
    let N : ℝ := (Fintype.card (ι → Bool) : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ => (2 * N)⁻¹, fun _ => by positivity, ?_⟩
    ext col
    cases col with
    | inl u =>
      rcases u with ⟨⟩
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c, Matrix.of_apply,
        mul_neg, mul_one, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change -(N * (2 * N)⁻¹) + -(N * (2 * N)⁻¹) = -1
      field_simp [hN.ne']
      ring
    | inr S =>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c]
  obtain ⟨v, hvP, hvD⟩ := Matrix.exists_isGreatest_isLeast_dotProduct A b c hP hD
  obtain ⟨u, huFeas, huVal⟩ := hvP.1
  obtain ⟨y, ⟨hyNonneg, hyEq⟩, hyVal⟩ := hvD.1
  let tStar : ℝ := u (.inl ())
  let pStar : (ι → Bool) → ℝ := fun x => ∑ S : Low, u (.inr S) * chi ℝ S.1 x
  have hpMem : pStar ∈ lowDegree ℝ ι (d - 1) := by
    have hsum : pStar = ∑ S : Low, u (.inr S) • chi ℝ S.1 := by
      funext x; simp [pStar, Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
    exact lowDegree_mono (by omega : S.1.card ≤ d - 1) (chi_mem_lowDegree S.1)
  have hpErr : ∀ x : ι → Bool, |f x - pStar x| ≤ tStar := by
    intro x
    have h1 : (A *ᵥ u) (.inl x) ≤ b (.inl x) := huFeas (.inl x)
    have h2 : (A *ᵥ u) (.inr x) ≤ b (.inr x) := huFeas (.inr x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, neg_mul, one_mul] at h1 h2
    have hsum1 : ∑ S : Low, chi ℝ S.1 x * u (.inr S) = pStar x :=
      Finset.sum_congr rfl fun S _ => mul_comm _ _
    have hsum2 : ∑ S : Low, -(chi ℝ S.1 x * u (.inr S)) = -pStar x := by
      rw [Finset.sum_neg_distrib, hsum1]
    rw [hsum1] at h1
    rw [hsum2] at h2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have htGt : ε < tStar := by
    by_contra hle
    push Not at hle
    exact hno pStar hpMem fun x => (hpErr x).trans hle
  let ψ₀ : (ι → Bool) → ℝ := fun x => y (.inr x) - y (.inl x)
  have hcu : c ⬝ᵥ u = -tStar := by
    simp [dotProduct, Fintype.sum_sum_type, c, tStar]
  have hyb : y ⬝ᵥ b = -(∑ x, f x * ψ₀ x) := by
    simp only [dotProduct, Fintype.sum_sum_type, b, ψ₀]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hsum_y : ∑ x : ι → Bool, (y (.inl x) + y (.inr x)) = 1 := by
    have hcol := congrFun hyEq (.inl ())
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c, Matrix.of_apply,
      mul_neg, mul_one, Finset.sum_neg_distrib] at hcol
    rw [Finset.sum_add_distrib]
    linarith
  have hIP : (∑ x, f x * ψ₀ x) = tStar := by linarith
  have hOrth : ∀ S : Finset ι, S.card < d → fourierCoeff ψ₀ S = 0 := by
    intro S hS
    have hcol := congrFun hyEq (.inr ⟨S, hS⟩)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c, Matrix.of_apply,
      mul_neg, Finset.sum_neg_distrib] at hcol
    rw [fourierCoeff_eq_sum]
    have hzero : ∑ x : ι → Bool, ψ₀ x * chi ℝ S x = 0 := by
      have hsub : ∑ x : ι → Bool, ψ₀ x * chi ℝ S x =
          (∑ x : ι → Bool, y (.inr x) * chi ℝ S x) -
            (∑ x : ι → Bool, y (.inl x) * chi ℝ S x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by simp [ψ₀]; ring
      rw [hsub]
      linarith
    rw [hzero, zero_div]
  have hl1_le : (∑ x, |ψ₀ x|) ≤ 1 := by
    calc (∑ x, |y (.inr x) - y (.inl x)|)
        ≤ ∑ x, (y (.inl x) + y (.inr x)) := Finset.sum_le_sum fun x _ => by
          have h1 : 0 ≤ y (.inl x) := hyNonneg (.inl x)
          have h2 : 0 ≤ y (.inr x) := hyNonneg (.inr x)
          rw [abs_le]; constructor <;> linarith
      _ = 1 := hsum_y
  have hl1_pos : 0 < ∑ x, |ψ₀ x| := by
    by_contra hle
    push Not at hle
    have h0 : (∑ x, |ψ₀ x|) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hψ0 : ∀ x, ψ₀ x = 0 := fun x => by
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => abs_nonneg (ψ₀ z))).mp h0 x
        (Finset.mem_univ x)
      exact abs_eq_zero.mp hsum0
    have hIP0 : (∑ x, f x * ψ₀ x) = 0 := by simp [hψ0]
    linarith
  set L1ψ₀ : ℝ := ∑ x, |ψ₀ x|
  let ψ : (ι → Bool) → ℝ := fun x => L1ψ₀⁻¹ * ψ₀ x
  refine ⟨ψ, ?_, ?_, ?_⟩
  · simp only [ψ, abs_mul, ← Finset.mul_sum, show (∑ x : ι → Bool, |ψ₀ x|) = L1ψ₀ from rfl,
      abs_of_pos (inv_pos.mpr hl1_pos)]
    exact inv_mul_cancel₀ hl1_pos.ne'
  · have hIP' : (∑ x, f x * ψ x) = L1ψ₀⁻¹ * (∑ x, f x * ψ₀ x) := by
      simp only [ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hIP', hIP]
    have h1 : 1 ≤ L1ψ₀⁻¹ := (one_le_inv₀ hl1_pos).mpr hl1_le
    have htPos : 0 < tStar := lt_of_le_of_lt hε htGt
    calc ε < tStar := htGt
      _ = 1 * tStar := (one_mul _).symm
      _ ≤ L1ψ₀⁻¹ * tStar := mul_le_mul_of_nonneg_right h1 htPos.le
  · intro S hS
    rw [fourierCoeff_eq_sum]
    have hscale : ∑ x, ψ x * chi ℝ S x = L1ψ₀⁻¹ * ∑ x, ψ₀ x * chi ℝ S x := by
      simp only [ψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hzero : ∑ x, ψ₀ x * chi ℝ S x = 0 := by
      have h0 := hOrth S hS
      rw [fourierCoeff_eq_sum, div_eq_zero_iff] at h0
      exact h0.resolve_right (by positivity)
    rw [hscale, hzero, mul_zero, zero_div]

/-- Dual polynomial characterization of `Cslib.QueryComplexity.approxDegree`: for any Boolean
function `f : BooleanFunction n`, error budget `ε : ℝ≥0` with `(ε : ℝ) < 1 / 2`, and `d : ℕ` with
`d ≤ approxDegree ε f`, there exists a dual polynomial `ψ : BitString n → ℝ` with unit `ℓ¹`-norm,
correlation `2 * ε ≤ ∑ x, signVal (f x) * ψ x`, and `fourierCoeff ψ S = 0` for all `|S| < d`. -/
theorem exists_dual_polynomial {n : ℕ} (f : BooleanFunction n) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    {d : ℕ} (hdeg : d ≤ Cslib.QueryComplexity.approxDegree ε f) :
    ∃ ψ : BitString n → ℝ,
      (∑ x, |ψ x|) = 1 ∧
      2 * (ε : ℝ) ≤ (∑ x, signVal (f x) * ψ x) ∧
      ∀ S : Finset (Fin n), S.card < d → fourierCoeff ψ S = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let x₀ : BitString n := fun _ => false
    let ψ : BitString n → ℝ := fun x => if x = x₀ then signVal (f x₀) else 0
    refine ⟨ψ, ?_, ?_, fun _ hS => absurd hS (Nat.not_lt_zero _)⟩
    · simp only [ψ, apply_ite abs, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        abs_signVal]
    · simp only [ψ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        signVal_mul_self]
      linarith
  · have hno : ∀ p ∈ lowDegree ℝ (Fin n) (d - 1),
        ¬ ∀ x, |signVal (f x) - p x| ≤ 2 * (ε : ℝ) := by
      intro p hp happrox
      have hq : (2⁻¹ : ℝ) • (1 - p) ∈ lowDegree ℝ (Fin n) (d - 1) :=
        Submodule.smul_mem _ _ (one_sub_mem_lowDegree hp)
      have hqerr : ∀ x, |((2⁻¹ : ℝ) • (1 - p)) x - bitVal ℝ (f x)| ≤ (ε : ℝ) := by
        intro x
        have hx := happrox x
        rw [signVal_eq_one_sub_two_mul_bitVal] at hx
        have hrew : ((2⁻¹ : ℝ) • (1 - p)) x - bitVal ℝ (f x) =
            (2⁻¹ : ℝ) * ((1 - 2 * bitVal ℝ (f x)) - p x) := by
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring
        rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        linarith
      have hle := Cslib.QueryComplexity.approxDegree_le_of_mem_lowDegree hq hqerr
      omega
    obtain ⟨ψ, h1, h2, h3⟩ :=
      exists_dual_polynomial_real (fun x => signVal (f x)) (by positivity) hd hno
    exact ⟨ψ, h1, h2.le, h3⟩

end CslibFrontier.QueryComplexity
