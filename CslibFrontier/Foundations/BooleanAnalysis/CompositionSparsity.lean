module

public import CslibFrontier.Computability.QueryComplexity.Midrijanis
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Sparsity, XOR Matrix Rank, and Composition Lower Bounds

Defines the Fourier sparsity `fourierSparsity` of real-valued functions on the Boolean cube
`ι → Bool`, proves that the real rank of an XOR matrix `M_{x, y} = h (x + y)` equals
`fourierSparsity h`, and establishes the composition lower bound
`(‖g‖₀ - 1)^{deg(f)} ≤ ‖f ∘ g‖₀` for `±1`-valued composed Boolean functions.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Finset Matrix Cslib Cslib.BitString

/-- Fourier sparsity `‖h‖₀`: the number of subsets with nonzero Fourier coefficient. -/
noncomputable def fourierSparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ℝ) : ℕ :=
  #{S : Finset ι | BitString.fourierCoeff h S ≠ 0}

/-- The real rank of the XOR communication matrix `M_{x, y} = h (x + y)` equals the Fourier
sparsity `fourierSparsity h`. -/
theorem rank_xorMatrix_eq_fourierSparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ℝ) :
    (Matrix.of fun x y : ι → Bool => h (x + y)).rank = fourierSparsity h := by
  classical
  let M : Matrix (ι → Bool) (ι → Bool) ℝ := Matrix.of fun x y => h (x + y)
  let H : Matrix (ι → Bool) (Finset ι) ℝ := Matrix.of fun x S => BitString.chi ℝ S x
  let D : Matrix (Finset ι) (Finset ι) ℝ := Matrix.diagonal (BitString.fourierCoeff h)
  have hM : M = H * D * Hᵀ := by
    ext x y
    simp only [M, H, D, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← BitString.sum_fourierCoeff_mul_chi h (x + y)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [BitString.chi_add]
    ring
  have hHt_mul_H :
      Hᵀ * H = ((2 : ℝ) ^ Fintype.card ι) • (1 : Matrix (Finset ι) (Finset ι) ℝ) := by
    ext S T
    simp only [H, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hexp := BitString.expect_chi_mul_chi S T
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat] at hexp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    rw [div_eq_iff hpos.ne'] at hexp
    simpa [mul_ite] using hexp
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  let c : ℝ := ((2 : ℝ) ^ Fintype.card ι)⁻¹
  have hD : D = (c • Hᵀ) * M * (c • H) := by
    rw [hM]
    calc D = (1 : Matrix _ _ ℝ) * D * (1 : Matrix _ _ ℝ) := by simp
      _ = (c • (Hᵀ * H)) * D * (c • (Hᵀ * H)) := by
            rw [hHt_mul_H, smul_smul, inv_mul_cancel₀ hpos, one_smul]
      _ = (c • Hᵀ) * (H * D * Hᵀ) * (c • H) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hr1 : M.rank ≤ D.rank := by
    rw [hM]
    exact (Matrix.rank_mul_le_left (H * D) Hᵀ).trans (Matrix.rank_mul_le_right H D)
  have hr2 : D.rank ≤ M.rank := by
    rw [hD]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrankD : D.rank = fourierSparsity h := by
    dsimp only [D, fourierSparsity]
    have h1 : (Matrix.diagonal (BitString.fourierCoeff h)).rank ≤
        #{S : Finset ι | BitString.fourierCoeff h S ≠ 0} := by
      let supp := ({S : Finset ι | BitString.fourierCoeff h S ≠ 0} : Finset (Finset ι))
      let U : Matrix (Finset ι) ↥supp ℝ :=
        Matrix.of fun S T => if S = T.1 then BitString.fourierCoeff h S else 0
      let V : Matrix ↥supp (Finset ι) ℝ :=
        Matrix.of fun T S => if T.1 = S then 1 else 0
      have hUV : Matrix.diagonal (BitString.fourierCoeff h) = U * V := by
        ext S T
        simp only [Matrix.diagonal_apply, Matrix.mul_apply, U, V, Matrix.of_apply, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_coe_sort supp fun R =>
          if R = T then (if S = R then BitString.fourierCoeff h S else 0) else 0]
        simp only [Finset.sum_ite_eq']
        split_ifs with hST hT hT2
        · rfl
        · subst hST
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT
          exact hT
        · rfl
        · rfl
      rw [hUV]
      exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans_eq
        (Fintype.card_coe supp))
    have h2 : #{S : Finset ι | BitString.fourierCoeff h S ≠ 0} ≤
        (Matrix.diagonal (BitString.fourierCoeff h)).rank := by
      let supp := ({S : Finset ι | BitString.fourierCoeff h S ≠ 0} : Finset (Finset ι))
      let subM : Matrix ↥supp ↥supp ℝ :=
        Matrix.diagonal fun T : ↥supp => BitString.fourierCoeff h T.1
      let P : Matrix ↥supp (Finset ι) ℝ := Matrix.of fun T S => if T.1 = S then 1 else 0
      let Q : Matrix (Finset ι) ↥supp ℝ := Matrix.of fun S T => if S = T.1 then 1 else 0
      have hsub : subM = P * Matrix.diagonal (BitString.fourierCoeff h) * Q := by
        ext S T
        simp only [subM, P, Q, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Subtype.ext_iff]
        split_ifs with h
        · rw [h]
        · rfl
      have hinv : IsUnit subM.det := by
        rw [Matrix.det_diagonal]
        refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun T _ => ?_)
        exact (Finset.mem_filter.mp T.2).2
      have hrank_sub : subM.rank = supp.card := by
        have hlin : LinearMap.ker (Matrix.mulVecLin subM) = ⊥ := by
          rw [LinearMap.ker_eq_bot']
          intro v hv
          rw [Matrix.mulVecLin_apply] at hv
          have hmul : subM⁻¹ *ᵥ (subM *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec] at hmul
        have hker := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin subM)
        rw [hlin, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe] at hker
        exact hker
      calc supp.card = subM.rank := hrank_sub.symm
        _ ≤ (Matrix.diagonal (BitString.fourierCoeff h)).rank := by
            rw [hsub]
            exact (Matrix.rank_mul_le_left _ Q).trans (Matrix.rank_mul_le_right P _)
    exact le_antisymm h1 h2
  exact (le_antisymm hr1 hr2).trans hrankD

private def sliceProd {p n : ℕ} (T : Finset (Fin p × Fin n)) (i : Fin p) : Finset (Fin n) :=
  Finset.univ.filter fun j => (i, j) ∈ T

private theorem chi_prod_eq_prod_slice {p n : ℕ} (T : Finset (Fin p × Fin n))
    (x : Fin p × Fin n → Bool) :
    BitString.chi ℝ T x =
      ∏ i : Fin p, BitString.chi ℝ (sliceProd T i) (fun j => x (i, j)) := by
  rw [BitString.chi_eq_prod_univ]
  have h1 :
      (∏ ij : Fin p × Fin n, if ij ∈ T then (-1 : ℝ) ^ (x ij).toNat else 1) =
        ∏ i : Fin p, ∏ j : Fin n, if (i, j) ∈ T then (-1 : ℝ) ^ (x (i, j)).toNat else 1 :=
    Fintype.prod_prod_type _
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [BitString.chi_eq_prod_univ]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [sliceProd]

private theorem expect_prod_curry {p n : ℕ} (F : Fin p → BitString n → ℝ) :
    Finset.expect Finset.univ
        (fun x : Fin p × Fin n → Bool => ∏ i : Fin p, F i (fun j => x (i, j))) =
      ∏ i : Fin p, Finset.expect Finset.univ (fun y : BitString n => F i y) := by
  let e : (Fin p × Fin n → Bool) ≃ (Fin p → BitString n) := Equiv.curry (Fin p) (Fin n) Bool
  have he : Finset.expect Finset.univ
      (fun x : Fin p × Fin n → Bool => ∏ i : Fin p, F i (fun j => x (i, j))) =
      Finset.expect Finset.univ (fun x : Fin p → BitString n => ∏ i : Fin p, F i (x i)) :=
    Fintype.expect_equiv e _ (fun x => ∏ i : Fin p, F i (x i)) (fun _ => rfl)
  rw [he]
  simp only [Fintype.expect_eq_sum_div_card]
  have hnum : (∑ x : Fin p → BitString n, ∏ i : Fin p, F i (x i)) =
      ∏ i : Fin p, ∑ y : BitString n, F i y :=
    (Fintype.prod_sum F).symm
  have hden : (Fintype.card (Fin p → BitString n) : ℝ) =
      ∏ _i : Fin p, (Fintype.card (BitString n) : ℝ) := by
    rw [Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  rw [hnum, hden, Finset.prod_div_distrib]

private theorem fourierCoeff_comp_signVal {p n : ℕ} (f : BooleanFunction p) (g : BooleanFunction n)
    (T : Finset (Fin p × Fin n)) :
    BitString.fourierCoeff (fun x : Fin p × Fin n → Bool =>
        BitString.signVal (f fun i => g fun j => x (i, j))) T =
      ∑ S : Finset (Fin p),
        BitString.fourierCoeff (fun z => BitString.signVal (f z)) S *
          ∏ i : Fin p,
            if i ∈ S then
              BitString.fourierCoeff (fun y => BitString.signVal (g y)) (sliceProd T i)
            else if sliceProd T i = ∅ then 1 else 0 := by
  have hexp : ∀ x : Fin p × Fin n → Bool,
      BitString.signVal (f fun i => g fun j => x (i, j)) =
        ∑ S : Finset (Fin p),
          BitString.fourierCoeff (fun z => BitString.signVal (f z)) S *
            ∏ i ∈ S, BitString.signVal (g fun j => x (i, j)) := by
    intro x
    rw [← BitString.sum_fourierCoeff_mul_chi (fun z => BitString.signVal (f z))
      (fun i => g fun j => x (i, j))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [BitString.chi_eq_prod_signVal]
  simp only [BitString.fourierCoeff, hexp, Finset.sum_mul, mul_assoc]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  have hprod : ∀ x : Fin p × Fin n → Bool,
      (∏ i ∈ S, BitString.signVal (g fun j => x (i, j))) * BitString.chi ℝ T x =
        ∏ i : Fin p, (if i ∈ S then BitString.signVal (g fun j => x (i, j)) else 1) *
          BitString.chi ℝ (sliceProd T i) (fun j => x (i, j)) := by
    intro x
    rw [chi_prod_eq_prod_slice, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  let F : Fin p → BitString n → ℝ := fun i y =>
    (if i ∈ S then BitString.signVal (g y) else 1) * BitString.chi ℝ (sliceProd T i) y
  have hcurry := expect_prod_curry F
  change Finset.expect Finset.univ
    (fun x : Fin p × Fin n → Bool => ∏ i : Fin p, F i (fun j => x (i, j))) = _
  rw [hcurry]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [F, hi, ↓reduceIte]
  · simp only [F, hi, ↓reduceIte, one_mul, BitString.expect_chi]

/-- Composition lower bound for Fourier sparsity: if `deg(f) ≥ 1`, then
`(‖g‖₀ - 1)^{deg(f)} ≤ ‖f ∘ g‖₀` in `±1` encoding. -/
theorem fourierSparsity_comp_ge {p n : ℕ} (f : BooleanFunction p) (g : BooleanFunction n)
    (hdeg : 1 ≤ QueryComplexity.degree f) :
    (fourierSparsity (fun y => BitString.signVal (g y)) - 1) ^ QueryComplexity.degree f ≤
      fourierSparsity (fun x : Fin p × Fin n → Bool =>
        BitString.signVal (f fun i => g fun j => x (i, j))) := by
  classical
  have hdeg_ne : BitString.totalDegree (fun z => BitString.signVal (f z)) ≠ 0 := by
    rw [← QueryComplexity.degree_eq_totalDegree_signVal]
    omega
  obtain ⟨Sstar, hSstar_card, hSstar_ne⟩ :=
    BitString.exists_card_eq_totalDegree_fourierCoeff_ne_zero hdeg_ne
  rw [← QueryComplexity.degree_eq_totalDegree_signVal] at hSstar_card
  let Gne : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun U =>
      U ≠ ∅ ∧ BitString.fourierCoeff (fun y => BitString.signVal (g y)) U ≠ 0
  have hGne_ge : fourierSparsity (fun y => BitString.signVal (g y)) - 1 ≤ Gne.card := by
    have hsub : ({U : Finset (Fin n) |
        BitString.fourierCoeff (fun y => BitString.signVal (g y)) U ≠ 0} : Finset _).erase ∅ ⊆
        Gne := by
      intro U hU
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hU
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.1, hU.2⟩
    calc fourierSparsity (fun y => BitString.signVal (g y)) - 1
        ≤ (({U : Finset (Fin n) |
            BitString.fourierCoeff (fun y => BitString.signVal (g y)) U ≠ 0} :
              Finset _).erase ∅).card :=
          Finset.pred_card_le_card_erase
      _ ≤ Gne.card := Finset.card_le_card hsub
  let mkT : (↥Sstar → ↥Gne) → Finset (Fin p × Fin n) := fun φ =>
    Finset.univ.filter fun ij => ∃ h : ij.1 ∈ Sstar, ij.2 ∈ (φ ⟨ij.1, h⟩).1
  have hslice_mem : ∀ (φ : ↥Sstar → ↥Gne) (i : Fin p) (hi : i ∈ Sstar),
      sliceProd (mkT φ) i = (φ ⟨i, hi⟩).1 := by
    intro φ i hi
    ext j
    simp [sliceProd, mkT, hi]
  have hslice_notMem : ∀ (φ : ↥Sstar → ↥Gne) (i : Fin p), i ∉ Sstar →
      sliceProd (mkT φ) i = ∅ := by
    intro φ i hi
    ext j
    simp [sliceProd, mkT, hi]
  have hmkT_inj : Function.Injective mkT := by
    intro φ₁ φ₂ h
    funext ⟨i, hi⟩
    apply Subtype.ext
    rw [← hslice_mem φ₁ i hi, ← hslice_mem φ₂ i hi, h]
  have hmkT_ne : ∀ φ : ↥Sstar → ↥Gne,
      BitString.fourierCoeff (fun x : Fin p × Fin n → Bool =>
        BitString.signVal (f fun i => g fun j => x (i, j))) (mkT φ) ≠ 0 := by
    intro φ
    rw [fourierCoeff_comp_signVal]
    have hsingle : ∀ S : Finset (Fin p), S ≠ Sstar →
        BitString.fourierCoeff (fun z => BitString.signVal (f z)) S *
          (∏ i : Fin p,
            if i ∈ S then BitString.fourierCoeff (fun y => BitString.signVal (g y))
              (sliceProd (mkT φ) i)
            else if sliceProd (mkT φ) i = ∅ then 1 else 0) = 0 := by
      intro S hSne
      by_cases hsub : Sstar ⊆ S
      · have hlt : QueryComplexity.degree f < S.card := by
          rw [← hSstar_card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSne.symm⟩)
        have hzero : BitString.fourierCoeff (fun z => BitString.signVal (f z)) S = 0 := by
          rw [QueryComplexity.degree_eq_totalDegree_signVal] at hlt
          exact BitString.fourierCoeff_eq_zero_of_mem_lowDegree
            (BitString.mem_lowDegree_totalDegree _) hlt
        rw [hzero, zero_mul]
      · obtain ⟨i, hiSstar, hiNotS⟩ := Finset.not_subset.mp hsub
        have hne_empty : sliceProd (mkT φ) i ≠ ∅ := by
          rw [hslice_mem φ i hiSstar]
          exact (Finset.mem_filter.mp (φ ⟨i, hiSstar⟩).2).2.1
        have hprod_zero :
            (∏ k : Fin p,
              if k ∈ S then BitString.fourierCoeff (fun y => BitString.signVal (g y))
                (sliceProd (mkT φ) k)
              else if sliceProd (mkT φ) k = ∅ then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiNotS, hne_empty])
        rw [hprod_zero, mul_zero]
    rw [Finset.sum_eq_single Sstar (fun S _ hS => hsingle S hS)
      (fun h => absurd (Finset.mem_univ _) h)]
    refine mul_ne_zero hSstar_ne (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    by_cases hi : i ∈ Sstar
    · simp only [hi, ↓reduceIte, hslice_mem φ i hi]
      exact (Finset.mem_filter.mp (φ ⟨i, hi⟩).2).2.2
    · simp only [hi, ↓reduceIte, hslice_notMem φ i hi]
      exact one_ne_zero
  have himg_sub : Finset.univ.image mkT ⊆
      ({T : Finset (Fin p × Fin n) |
        BitString.fourierCoeff (fun x : Fin p × Fin n → Bool =>
          BitString.signVal (f fun i => g fun j => x (i, j))) T ≠ 0} : Finset _) := by
    intro T hT
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkT_ne φ⟩
  calc (fourierSparsity (fun y => BitString.signVal (g y)) - 1) ^ QueryComplexity.degree f
      ≤ Gne.card ^ Sstar.card := by
        rw [hSstar_card]
        exact Nat.pow_le_pow_left hGne_ge _
    _ = (Finset.univ.image mkT).card := by
        rw [Finset.card_image_of_injective _ hmkT_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_coe]
    _ ≤ fourierSparsity _ := Finset.card_le_card himg_sub

end CslibFrontier.BooleanAnalysis
