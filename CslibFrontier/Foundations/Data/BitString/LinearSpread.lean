/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Linear Spreadness and Density Boosting over `𝔽₂ⁿ`

A subset `X ⊆ {0, 1}ⁿ` is `θ`-linearly spread inside an affine subspace `S` of `𝔽₂ⁿ` if every
nonempty affine subspace `B ≤ S` of codimension `c` in `S` intersects `X` in at most
`θ ^ (-c) * |X|` points (`Cslib.BitString.IsLinearlySpread`).

For any `1 < θ < 2` and any subset `X ⊆ {0, 1}ⁿ` of cardinality at least `2 ^ (n - d)`,
density boosting (`Cslib.BitString.exists_affineSubspace_isLinearlySpread`) produces a nonempty
affine subspace `A` of codimension at most `d / (1 - log₂ θ)` such that `X ∩ A` is `θ`-linearly
spread inside `A` and retains cardinality at least `|X| * θ ^ (-d / (1 - log₂ θ))`.

## Main definitions

* `Cslib.BitString.IsLinearlySpread`: `θ`-linear spreadness of a set inside an `𝔽₂`-affine
  subspace.

## Main results

* `Cslib.BitString.ncard_affineSubspace_eq_two_pow`: a nonempty affine subspace `A ⊆ BitString n`
  has cardinality `2 ^ finrank Bool A.direction`.
* `Cslib.BitString.exists_affineSubspace_isLinearlySpread`: affine linear-spreadness density
  boosting for subsets of `{0, 1}ⁿ`.
-/

@[expose] public section

namespace Cslib.BitString

open Finset Module

/-- A subset `X` is `θ`-linearly spread in an affine subspace `S` if every nonempty affine
subspace `B ≤ S` of codimension `c` in `S` satisfies `|X ∩ B| ≤ θ ^ (-c) * |X|`. -/
def IsLinearlySpread {n : ℕ} (θ : ℝ) (S : AffineSubspace Bool (BitString n))
    (X : Set (BitString n)) : Prop :=
  ∀ B : AffineSubspace Bool (BitString n), B ≤ S → (B : Set (BitString n)).Nonempty →
    ((X ∩ (B : Set (BitString n))).ncard : ℝ) ≤
      θ ^ (-((finrank Bool S.direction - finrank Bool B.direction : ℕ) : ℝ)) * X.ncard

/-- A nonempty affine subspace `A ⊆ BitString n` has cardinality `2 ^ finrank Bool A.direction`. -/
theorem ncard_affineSubspace_eq_two_pow {n : ℕ} {A : AffineSubspace Bool (BitString n)}
    (hAne : (A : Set (BitString n)).Nonempty) :
    (A : Set (BitString n)).ncard = 2 ^ finrank Bool A.direction := by
  obtain ⟨a₀, ha₀⟩ := hAne
  let e : A.direction ≃ (A : Set (BitString n)) :=
    { toFun := fun v => ⟨v.1 +ᵥ a₀, A.vadd_mem_of_mem_direction v.2 ha₀⟩
      invFun := fun x => ⟨x.1 -ᵥ a₀, A.vsub_mem_direction x.2 ha₀⟩
      left_inv := fun v => Subtype.ext (vadd_vsub v.1 a₀)
      right_inv := fun x => Subtype.ext (vsub_vadd x.1 a₀) }
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr e.symm).trans (natCard_submodule_bool A.direction)

/-- For every `X ⊆ {0,1}ⁿ` of size at least `2 ^ (n - d)` and `1 < θ < 2`, there exists a
nonempty affine subspace `A` of codimension at most `d / (1 - log₂ θ)` such that `X ∩ A` is
`θ`-linearly spread in `A` and `|X ∩ A| ≥ |X| * θ ^ (-d / (1 - log₂ θ))`. -/
theorem exists_affineSubspace_isLinearlySpread {n : ℕ} {X : Set (BitString n)} {d θ : ℝ}
    (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hX : (2 : ℝ) ^ ((n : ℝ) - d) ≤ X.ncard) :
    ∃ A : AffineSubspace Bool (BitString n),
      (A : Set (BitString n)).Nonempty ∧
      ((n - finrank Bool A.direction : ℕ) : ℝ) ≤ d / (1 - Real.logb 2 θ) ∧
      IsLinearlySpread θ A (X ∩ (A : Set (BitString n))) ∧
      (X.ncard : ℝ) * θ ^ (-(d / (1 - Real.logb 2 θ))) ≤
        (X ∩ (A : Set (BitString n))).ncard := by
  classical
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  let Cand (A : AffineSubspace Bool (BitString n)) : Prop :=
    (A : Set (BitString n)).Nonempty ∧
    θ ^ (-((n - finrank Bool A.direction : ℕ) : ℝ)) * X.ncard ≤
      (X ∩ (A : Set (BitString n))).ncard
  let ranks : Finset ℕ := (Finset.univ : Finset (Fin (n + 1))).image Fin.val |>.filter fun r =>
    ∃ A : AffineSubspace Bool (BitString n), Cand A ∧ finrank Bool A.direction = r
  have htop_rank : finrank Bool (⊤ : AffineSubspace Bool (BitString n)).direction = n := by
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have htop_cand : Cand ⊤ := by
    refine ⟨⟨0, AffineSubspace.mem_top Bool (BitString n) 0⟩, ?_⟩
    simp [htop_rank]
  have hr_ne : ranks.Nonempty := by
    refine ⟨n, Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨⟨n, Nat.lt_succ_self n⟩, Finset.mem_univ _, rfl⟩, ⊤, htop_cand, htop_rank⟩⟩
  let r₀ := ranks.min' hr_ne
  obtain ⟨A, hAcand, hArank⟩ := (Finset.mem_filter.1 (Finset.min'_mem ranks hr_ne)).2
  obtain ⟨hAne, hAsize⟩ := hAcand
  have hArank_le : finrank Bool A.direction ≤ n := by
    have hle := Submodule.finrank_le A.direction
    simpa [Module.finrank_fintype_fun_eq_card] using hle
  have hspread : IsLinearlySpread θ A (X ∩ (A : Set (BitString n))) := by
    intro B hBA hBne
    have hBdir : B.direction ≤ A.direction := AffineSubspace.direction_le hBA
    have hBrank_le : finrank Bool B.direction ≤ finrank Bool A.direction :=
      Submodule.finrank_mono hBdir
    have hinter : X ∩ (A : Set (BitString n)) ∩ (B : Set (BitString n)) =
        X ∩ (B : Set (BitString n)) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨fun ⟨⟨hx, _⟩, hxB⟩ => ⟨hx, hxB⟩, fun ⟨hx, hxB⟩ => ⟨⟨hx, hBA hxB⟩, hxB⟩⟩
    rw [hinter]
    rcases eq_or_lt_of_le hBrank_le with hEq | hLt
    · rw [hEq, Nat.sub_self]
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]
      exact_mod_cast Set.ncard_le_ncard
        (Set.inter_subset_inter_right X (show (B : Set (BitString n)) ⊆ A from hBA))
        (Set.toFinite _)
    · have hBnot : ¬ Cand B := by
        intro hBc
        have hmem : finrank Bool B.direction ∈ ranks :=
          Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨⟨finrank Bool B.direction, by omega⟩, Finset.mem_univ _, rfl⟩, B, hBc, rfl⟩
        have := Finset.min'_le ranks _ hmem
        change r₀ ≤ finrank Bool B.direction at this
        omega
      have hBlt : ((X ∩ (B : Set (BitString n))).ncard : ℝ) <
          θ ^ (-((n - finrank Bool B.direction : ℕ) : ℝ)) * X.ncard := by
        by_contra hge
        exact hBnot ⟨hBne, not_lt.1 hge⟩
      have hexp : -((n - finrank Bool B.direction : ℕ) : ℝ) =
          -((finrank Bool A.direction - finrank Bool B.direction : ℕ) : ℝ) +
          -((n - finrank Bool A.direction : ℕ) : ℝ) := by
        have h1 : finrank Bool B.direction ≤ n := hBrank_le.trans hArank_le
        rw [Nat.cast_sub h1, Nat.cast_sub hBrank_le, Nat.cast_sub hArank_le]
        ring
      calc ((X ∩ (B : Set (BitString n))).ncard : ℝ)
          ≤ θ ^ (-((n - finrank Bool B.direction : ℕ) : ℝ)) * X.ncard := hBlt.le
        _ = θ ^ (-((finrank Bool A.direction - finrank Bool B.direction : ℕ) : ℝ)) *
            (θ ^ (-((n - finrank Bool A.direction : ℕ) : ℝ)) * X.ncard) := by
          rw [hexp, Real.rpow_add hθ0, mul_assoc]
        _ ≤ θ ^ (-((finrank Bool A.direction - finrank Bool B.direction : ℕ) : ℝ)) *
            (X ∩ (A : Set (BitString n))).ncard := by
          gcongr
  have hlog_pos : 0 < 1 - Real.logb 2 θ := by
    have hlt : Real.logb 2 θ < 1 := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_lt_logb (by norm_num) hθ0 hθ2
    linarith
  have hcodim_le : ((n - finrank Bool A.direction : ℕ) : ℝ) ≤ d / (1 - Real.logb 2 θ) := by
    set ℓ : ℕ := n - finrank Bool A.direction
    have hA_card : ((X ∩ (A : Set (BitString n))).ncard : ℝ) ≤ (2 : ℝ) ^ ((n - ℓ : ℕ) : ℝ) := by
      have h1 : (X ∩ (A : Set (BitString n))).ncard ≤ 2 ^ finrank Bool A.direction :=
        (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
          (ncard_affineSubspace_eq_two_pow hAne)
      have h2 : finrank Bool A.direction = n - ℓ := by omega
      rw [h2] at h1
      exact_mod_cast h1
    have hineq : θ ^ (-(ℓ : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - d) ≤ (2 : ℝ) ^ ((n - ℓ : ℕ) : ℝ) := by
      calc θ ^ (-(ℓ : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - d)
          ≤ θ ^ (-(ℓ : ℝ)) * X.ncard := by gcongr
        _ ≤ (X ∩ (A : Set (BitString n))).ncard := hAsize
        _ ≤ (2 : ℝ) ^ ((n - ℓ : ℕ) : ℝ) := hA_card
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hineq
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hθ0,
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hℓ_le_n : ℓ ≤ n := Nat.sub_le _ _
    rw [Nat.cast_sub hℓ_le_n] at hlog
    rw [le_div_iff₀ hlog_pos]
    linarith
  have hcard_ge :
      (X.ncard : ℝ) * θ ^ (-(d / (1 - Real.logb 2 θ))) ≤ (X ∩ (A : Set (BitString n))).ncard := by
    calc (X.ncard : ℝ) * θ ^ (-(d / (1 - Real.logb 2 θ)))
        ≤ (X.ncard : ℝ) * θ ^ (-((n - finrank Bool A.direction : ℕ) : ℝ)) := by
          gcongr
          exact hθ1.le
      _ = θ ^ (-((n - finrank Bool A.direction : ℕ) : ℝ)) * X.ncard := mul_comm _ _
      _ ≤ (X ∩ (A : Set (BitString n))).ncard := hAsize
  exact ⟨A, hAne, hcodim_le, hspread, hcard_ge⟩

end Cslib.BitString
