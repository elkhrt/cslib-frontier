module
-- upstream: candidate

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biregular Bipartite Edge Sampling and Spectral Bounds

Develops spectral and edge-sampling machinery for finite biregular bipartite graphs under standard
Lean axioms:

1. `(dA, dB)`-biregular bipartite relations (`IsBiregular`), the normalized biadjacency averaging
   operator (`biadjMean`), and the variational second singular value (`secondSingularValue`).
2. Weighted and indicator-set biregular bipartite edge sampling bounds
   (`bipartite_edge_sampling_weighted`, `bipartite_edge_sampling`).
3. Structural spectral identities: transpose symmetry (`secondSingularValue_symm`), right-bijection
   invariance (`isBiregular_congr_right`), uniform blow-up invariance
   (`secondSingularValue_blowup`), and the closed-form second singular value under constant
   codegree (`secondSingularValue_of_const_codegree`).

## Main definitions

- `CslibFrontier.Combinatorics.Expander.IsBiregular`
- `CslibFrontier.Combinatorics.Expander.biadjMean`
- `CslibFrontier.Combinatorics.Expander.secondSingularValue`

## Main results

- `CslibFrontier.Combinatorics.Expander.bipartite_edge_sampling_weighted`
- `CslibFrontier.Combinatorics.Expander.bipartite_edge_sampling`
- `CslibFrontier.Combinatorics.Expander.secondSingularValue_symm`
- `CslibFrontier.Combinatorics.Expander.secondSingularValue_blowup`
- `CslibFrontier.Combinatorics.Expander.secondSingularValue_of_const_codegree`
-/

public section

namespace CslibFrontier.Combinatorics.Expander

open Finset

/-! ### 1. Biregular Bipartite Graphs and Second Singular Value -/

section BiregularCore

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A bipartite relation `E : A → B → Prop` is `(dA, dB)`-biregular if every `a : A` has `dA`
neighbors in `B` and every `b : B` has `dB` neighbors in `A`. -/
def IsBiregular (E : A → B → Prop) (dA dB : ℕ) : Prop := by
  classical
  exact (∀ a : A, #(Finset.univ.filter fun b : B ↦ E a b) = dA) ∧
    (∀ b : B, #(Finset.univ.filter fun a : A ↦ E a b) = dB)

/-- Construct `IsBiregular E dA dB` from left and right degree counts under any `Decidable`
instance. -/
theorem isBiregular_of_deg {E : A → B → Prop} [∀ a b, Decidable (E a b)] {dA dB : ℕ}
    (hl : ∀ a : A, #(Finset.univ.filter fun b : B ↦ E a b) = dA)
    (hr : ∀ b : B, #(Finset.univ.filter fun a : A ↦ E a b) = dB) :
    IsBiregular E dA dB :=
  ⟨fun a ↦ (congrArg Finset.card (by ext b; simp)).trans (hl a),
    fun b ↦ (congrArg Finset.card (by ext a; simp)).trans (hr b)⟩

/-- Degree of a left vertex in a biregular graph under any `Decidable` instance. -/
theorem IsBiregular.left_deg {E : A → B → Prop} {dA dB : ℕ}
    (h : IsBiregular E dA dB) [∀ a b, Decidable (E a b)] (a : A) :
    #(Finset.univ.filter fun b : B ↦ E a b) = dA := by
  have h1 := h.1 a
  convert h1 using 2
  ext b; simp

/-- Degree of a right vertex in a biregular graph under any `Decidable` instance. -/
theorem IsBiregular.right_deg {E : A → B → Prop} {dA dB : ℕ}
    (h : IsBiregular E dA dB) [∀ a b, Decidable (E a b)] (b : B) :
    #(Finset.univ.filter fun a : A ↦ E a b) = dB := by
  have h2 := h.2 b
  convert h2 using 2
  ext a; simp

/-- Transposing a `(dA, dB)`-biregular graph yields a `(dB, dA)`-biregular graph. -/
theorem IsBiregular.symm {E : A → B → Prop} {dA dB : ℕ}
    (h : IsBiregular E dA dB) :
    IsBiregular (fun b a ↦ E a b) dB dA :=
  ⟨h.2, h.1⟩

/-- Double counting in a `(dA, dB)`-biregular bipartite graph: `|A| * dA = |B| * dB`. -/
theorem IsBiregular.card_mul_eq {E : A → B → Prop} {dA dB : ℕ}
    (h : IsBiregular E dA dB) :
    Fintype.card A * dA = Fintype.card B * dB := by
  classical
  have h1 : ∑ a : A, #(Finset.univ.filter fun b : B ↦ E a b) =
      ∑ b : B, #(Finset.univ.filter fun a : A ↦ E a b) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  simp_rw [h.left_deg, h.right_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  exact h1

/-- Normalized biadjacency operator `M : (B → ℝ) → (A → ℝ)` averaging over right neighbors:
`(biadjMean E dA f) a = (1 / dA) * ∑_{b : E a b} f b`. -/
noncomputable def biadjMean (E : A → B → Prop) (dA : ℕ) (f : B → ℝ) (a : A) : ℝ := by
  classical
  exact (∑ b : B with E a b, f b) / (dA : ℝ)

omit [Fintype A] in
/-- Evaluate `biadjMean` with any `Decidable` instance for `E`. -/
theorem biadjMean_eq_sum {E : A → B → Prop} [∀ a b, Decidable (E a b)] (dA : ℕ)
    (f : B → ℝ) (a : A) :
    biadjMean E dA f a = (∑ b : B with E a b, f b) / (dA : ℝ) := by
  unfold biadjMean
  congr 1
  refine Finset.sum_congr (by ext b; simp) (fun _ _ ↦ rfl)

/-- Adjointness of `biadjMean` with respect to the uniform inner products on `A` and `B`:
`(1 / |A|) ∑_a (M f a) (g a) = (1 / |B|) ∑_b (f b) (Mᵀ g b)`. -/
theorem biadjMean_adjoint {E : A → B → Prop} {dA dB : ℕ}
    (hreg : IsBiregular E dA dB) (hdB : 0 < dB)
    (f : B → ℝ) (g : A → ℝ) :
    (∑ a : A, biadjMean E dA f a * g a) / (Fintype.card A : ℝ) =
      (∑ b : B, f b * biadjMean (fun b a ↦ E a b) dB g b) / (Fintype.card B : ℝ) := by
  classical
  by_cases hA0 : Fintype.card A = 0
  · have hB0 : Fintype.card B = 0 := by
      have hc := hreg.card_mul_eq
      rw [hA0, zero_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_right (Nat.ne_of_gt hdB)
    simp [hA0, hB0]
  · have hApos : 0 < Fintype.card A := Nat.pos_of_ne_zero hA0
    have hsum : (∑ a : A, ∑ b : B with E a b, f b * g a) =
        ∑ b : B, ∑ a : A with E a b, f b * g a := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    have hL : (∑ a : A, biadjMean E dA f a * g a) / (Fintype.card A : ℝ) =
        (∑ a : A, ∑ b : B with E a b, f b * g a) / ((Fintype.card A : ℝ) * (dA : ℝ)) := by
      simp only [biadjMean_eq_sum, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, div_div,
        mul_comm (dA : ℝ)]
    have hR : (∑ b : B, f b * biadjMean (fun b a ↦ E a b) dB g b) / (Fintype.card B : ℝ) =
        (∑ b : B, ∑ a : A with E a b, f b * g a) / ((Fintype.card B : ℝ) * (dB : ℝ)) := by
      simp only [biadjMean_eq_sum, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum, div_div,
        mul_comm (dB : ℝ)]
    have hcard : (Fintype.card A : ℝ) * (dA : ℝ) = (Fintype.card B : ℝ) * (dB : ℝ) := by
      exact_mod_cast hreg.card_mul_eq
    rw [hL, hR, hsum, hcard]

/-- `biadjMean` maps zero-sum functions to zero-sum functions. -/
theorem sum_biadjMean_eq_zero {E : A → B → Prop} {dA dB : ℕ}
    (hreg : IsBiregular E dA dB) {f : B → ℝ} (hf : ∑ b : B, f b = 0) :
    ∑ a : A, biadjMean E dA f a = 0 := by
  classical
  simp only [biadjMean_eq_sum, ← Finset.sum_div, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ b : B, (∑ a : A, if E a b then f b else 0) = (dB : ℝ) * f b := fun b ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hreg.right_deg b]
  simp_rw [hinner, ← Finset.mul_sum, hf, mul_zero, zero_div]

/-- `biadjMean` maps constant functions to the same constant function (when `0 < dA`). -/
theorem biadjMean_const {E : A → B → Prop} {dA dB : ℕ}
    (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (c : ℝ) (a : A) :
    biadjMean E dA (fun _ ↦ c) a = c := by
  classical
  simp only [biadjMean_eq_sum, Finset.sum_const, nsmul_eq_mul, hreg.left_deg a]
  have hdA' : (dA : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdA
  field_simp

/-- The **second largest singular value** $\lambda(G)$ of a bipartite graph `E : A → B → Prop`
with left degree `dA`: the operator norm of `biadjMean E dA` restricted to zero-sum functions
`f : B → ℝ` under the uniform `L²` norms on `B` and `A`. -/
noncomputable def secondSingularValue (E : A → B → Prop) (dA : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : B → ℝ, (∑ b : B, f b = 0) ∧ (∃ b : B, f b ≠ 0) ∧
    r = Real.sqrt (((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
      ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)))}

/-- For any `(dA, dB)`-biregular graph with `0 < dA, 0 < dB`, every normalized ratio in the
Rayleigh set is bounded above by `1`. -/
private lemma biadjMean_sq_le_one {E : A → B → Prop} {dA dB : ℕ}
    (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB) (f : B → ℝ) :
    (∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ) ≤
      (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) := by
  classical
  by_cases hA0 : Fintype.card A = 0
  · have hB0 : Fintype.card B = 0 := by
      have hc := hreg.card_mul_eq; rw [hA0, zero_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_right (Nat.ne_of_gt hdB)
    simp [hA0, hB0]
  · have hApos : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    have hdApos : (0 : ℝ) < (dA : ℝ) := by exact_mod_cast hdA
    have hcs : ∀ a : A, (biadjMean E dA f a) ^ 2 ≤
        (∑ b : B with E a b, (f b) ^ 2) / (dA : ℝ) := fun a ↦ by
      rw [biadjMean_eq_sum, div_pow, div_le_div_iff₀ (sq_pos_of_pos hdApos) hdApos]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter fun b : B ↦ E a b)
        (fun _ ↦ (1 : ℝ)) f
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hreg.left_deg a] at h1
      nlinarith
    calc
      (∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)
          ≤ (∑ a : A, (∑ b : B with E a b, (f b) ^ 2) / (dA : ℝ)) / (Fintype.card A : ℝ) := by
            gcongr with a _; exact hcs a
      _ = (∑ a : A, ∑ b : B with E a b, (f b) ^ 2) / ((Fintype.card A : ℝ) * (dA : ℝ)) := by
            rw [← Finset.sum_div, div_div, mul_comm (dA : ℝ)]
      _ = (∑ b : B, (dB : ℝ) * (f b) ^ 2) / ((Fintype.card B : ℝ) * (dB : ℝ)) := by
            have hcard : (Fintype.card A : ℝ) * (dA : ℝ) = (Fintype.card B : ℝ) * (dB : ℝ) := by
              exact_mod_cast hreg.card_mul_eq
            rw [hcard]
            congr 1
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hreg.right_deg b]
      _ = (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) := by
            rw [← Finset.mul_sum]
            have hdB' : (dB : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdB
            field_simp

/-- `secondSingularValue` is always nonnegative. -/
theorem secondSingularValue_nonneg (E : A → B → Prop) (dA : ℕ) :
    0 ≤ secondSingularValue E dA := by
  unfold secondSingularValue
  by_cases hne : {r : ℝ | ∃ f : B → ℝ, (∑ b : B, f b = 0) ∧ (∃ b : B, f b ≠ 0) ∧
      r = Real.sqrt (((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
        ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)))}.Nonempty
  · exact Real.sSup_nonneg fun r ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Characterization of `secondSingularValue E dA ≤ c` for `0 ≤ c` in a `(dA, dB)`-biregular
graph with `0 < dA, 0 < dB`: equivalent to the L² contraction inequality on zero-sum functions. -/
theorem secondSingularValue_le_iff {E : A → B → Prop} {dA dB : ℕ}
    (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB) {c : ℝ} (hc : 0 ≤ c) :
    secondSingularValue E dA ≤ c ↔
      ∀ f : B → ℝ, ∑ b : B, f b = 0 →
        (∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ) ≤
          c ^ 2 * ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)) := by
  have hbdd : BddAbove {r : ℝ | ∃ f : B → ℝ, (∑ b : B, f b = 0) ∧ (∃ b : B, f b ≠ 0) ∧
      r = Real.sqrt (((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
        ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)))} := by
    refine ⟨1, ?_⟩
    rintro r ⟨f, -, ⟨b₀, hb₀⟩, rfl⟩
    have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨b₀⟩
    have hden_pos : 0 < (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) := by
      refine div_pos ?_ hBpos
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hb₀)
        (Finset.single_le_sum (fun b _ ↦ sq_nonneg (f b)) (Finset.mem_univ b₀))
    rw [Real.sqrt_le_one, div_le_one hden_pos]
    exact biadjMean_sq_le_one hreg hdA hdB f
  constructor
  · intro hle f hf
    by_cases hf0 : ∀ b : B, f b = 0
    · simp [biadjMean, hf0]
    · push Not at hf0
      obtain ⟨b₀, hb₀⟩ := hf0
      have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨b₀⟩
      have hden_pos : 0 < (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) := by
        refine div_pos ?_ hBpos
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hb₀)
          (Finset.single_le_sum (fun b _ ↦ sq_nonneg (f b)) (Finset.mem_univ b₀))
      have hmem : Real.sqrt (((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
          ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ))) ≤ c :=
        le_trans (le_csSup hbdd ⟨f, hf, ⟨b₀, hb₀⟩, rfl⟩) hle
      have hsq : ((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
          ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)) ≤ c ^ 2 := by
        have hnn : 0 ≤ ((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
            ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)) := by
          refine div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Nat.cast_nonneg _)) (le_of_lt hden_pos)
        rw [← Real.sq_sqrt hnn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hmem 2
      rwa [div_le_iff₀ hden_pos] at hsq
  · intro hbound
    unfold secondSingularValue
    refine Real.sSup_le ?_ hc
    rintro r ⟨f, hf, ⟨b₀, hb₀⟩, rfl⟩
    have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨b₀⟩
    have hden_pos : 0 < (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) := by
      refine div_pos ?_ hBpos
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hb₀)
        (Finset.single_le_sum (fun b _ ↦ sq_nonneg (f b)) (Finset.mem_univ b₀))
    rw [Real.sqrt_le_iff]
    refine ⟨hc, ?_⟩
    rw [div_le_iff₀ hden_pos]
    exact hbound f hf

/-- Direct L² contraction inequality for `secondSingularValue`. -/
theorem biadjMean_sq_le_secondSingularValue_sq {E : A → B → Prop}
    {dA dB : ℕ} (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB)
    {f : B → ℝ} (hf : ∑ b : B, f b = 0) :
    (∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ) ≤
      (secondSingularValue E dA) ^ 2 * ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ)) :=
  (secondSingularValue_le_iff hreg hdA hdB (secondSingularValue_nonneg E dA)).mp le_rfl f hf

/-- Lower bound witness for `secondSingularValue`: any nonzero zero-sum vector `f : B → ℝ`
certifies `√(‖M f‖₂² / ‖f‖₂²) ≤ secondSingularValue E dA`. -/
theorem le_secondSingularValue_of_witness {E : A → B → Prop}
    {dA dB : ℕ} (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB)
    {f : B → ℝ} (hf : ∑ b : B, f b = 0) (hne : ∃ b : B, f b ≠ 0) :
    Real.sqrt (((∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ)) /
      ((∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ))) ≤ secondSingularValue E dA := by
  obtain ⟨b₀, hb₀⟩ := hne
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hden_pos : 0 < (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) := by
    refine div_pos ?_ hBpos
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hb₀)
      (Finset.single_le_sum (fun b _ ↦ sq_nonneg (f b)) (Finset.mem_univ b₀))
  have h1 := biadjMean_sq_le_secondSingularValue_sq hreg hdA hdB hf
  rw [Real.sqrt_le_iff]
  exact ⟨secondSingularValue_nonneg E dA, (div_le_iff₀ hden_pos).mpr h1⟩

private lemma secondSingularValue_symm_le {X Y : Type*} [Fintype X] [Fintype Y]
    {R : X → Y → Prop} {dX dY : ℕ}
    (hR : IsBiregular R dX dY) (hdX : 0 < dX) (hdY : 0 < dY) :
    secondSingularValue (fun y x ↦ R x y) dY ≤ secondSingularValue R dX := by
  rw [secondSingularValue_le_iff hR.symm hdY hdX (secondSingularValue_nonneg R dX)]
  intro g hg
  by_cases hX0 : Fintype.card X = 0
  · have hY0 : Fintype.card Y = 0 := by
      have hc := hR.card_mul_eq; rw [hX0, zero_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_right (Nat.ne_of_gt hdY)
    simp [hX0, hY0]
  · have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX0
    have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by
      have hc := hR.card_mul_eq
      have hpos : 0 < Fintype.card Y * dY := hc ▸ Nat.mul_pos (Nat.pos_of_ne_zero hX0) hdX
      exact_mod_cast Nat.pos_of_mul_pos_right hpos
    let f : Y → ℝ := biadjMean (fun y x ↦ R x y) dY g
    have hf0 : ∑ y : Y, f y = 0 := sum_biadjMean_eq_zero hR.symm hg
    have hcon := biadjMean_sq_le_secondSingularValue_sq hR hdX hdY hf0
    have hadj : (∑ y : Y, (f y) ^ 2) / (Fintype.card Y : ℝ) =
        (∑ x : X, biadjMean R dX f x * g x) / (Fintype.card X : ℝ) := by
      simpa [f, sq] using (biadjMean_adjoint hR hdY f g).symm
    have hcs : ((∑ x : X, biadjMean R dX f x * g x) / (Fintype.card X : ℝ)) ^ 2 ≤
        ((∑ x : X, (biadjMean R dX f x) ^ 2) / (Fintype.card X : ℝ)) *
          ((∑ x : X, (g x) ^ 2) / (Fintype.card X : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hXpos)]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (biadjMean R dX f) g
    rw [← hadj] at hcs
    have hf_nn : 0 ≤ (∑ y : Y, (f y) ^ 2) / (Fintype.card Y : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hYpos)
    have hg_nn : 0 ≤ (∑ x : X, (g x) ^ 2) / (Fintype.card X : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hXpos)
    by_cases hfzero : (∑ y : Y, (f y) ^ 2) / (Fintype.card Y : ℝ) = 0
    · rw [hfzero]; positivity
    · have hf_pos : 0 < (∑ y : Y, (f y) ^ 2) / (Fintype.card Y : ℝ) :=
        lt_of_le_of_ne hf_nn (Ne.symm hfzero)
      have hprod : ((∑ y : Y, (f y) ^ 2) / (Fintype.card Y : ℝ)) ^ 2 ≤
          (secondSingularValue R dX) ^ 2 *
            ((∑ y : Y, (f y) ^ 2) / (Fintype.card Y : ℝ)) *
            ((∑ x : X, (g x) ^ 2) / (Fintype.card X : ℝ)) :=
        hcs.trans (mul_le_mul_of_nonneg_right hcon hg_nn)
      nlinarith

/-- **Symmetry of `secondSingularValue`**: transposing the bipartite graph preserves the second
singular value (`λ(Gᵀ) = λ(G)`). -/
theorem secondSingularValue_symm {E : A → B → Prop} {dA dB : ℕ}
    (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB) :
    secondSingularValue (fun b a ↦ E a b) dB = secondSingularValue E dA :=
  le_antisymm (secondSingularValue_symm_le hreg hdA hdB)
    (secondSingularValue_symm_le hreg.symm hdB hdA)

/-- Transport `IsBiregular` and `secondSingularValue` across an equivalence on the right vertex
set `e : B' ≃ B`. -/
theorem isBiregular_congr_right {B' : Type*} [Fintype B']
    {E : A → B → Prop} {E' : A → B' → Prop} {dA dB : ℕ}
    (e : B' ≃ B) (hiff : ∀ a b', E' a b' ↔ E a (e b'))
    (hreg : IsBiregular E dA dB) :
    IsBiregular E' dA dB ∧ secondSingularValue E' dA = secondSingularValue E dA := by
  classical
  have hreg' : IsBiregular E' dA dB := by
    refine ⟨fun a ↦ ?_, fun b' ↦ ?_⟩
    · rw [← hreg.left_deg a]
      refine Finset.card_bij (fun b' _ ↦ e b') (fun b' hb' ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun b hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
        exact (hiff a b').mp hb'
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [hiff, e.apply_symm_apply]; exact hb
    · rw [← hreg.right_deg (e b')]
      congr 1; ext a; simp [hiff]
  refine ⟨hreg', ?_⟩
  have hmean : ∀ (f : B → ℝ) (a : A), biadjMean E' dA (f ∘ e) a = biadjMean E dA f a := by
    intro f a
    simp only [biadjMean_eq_sum]
    congr 1
    refine Finset.sum_bij (fun b' _ ↦ e b') (fun b' hb' ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun b hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
      exact (hiff a b').mp hb'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [hiff, e.apply_symm_apply]; exact hb
  unfold secondSingularValue
  congr 1; ext r
  constructor
  · rintro ⟨f, hf0, hfne, rfl⟩
    refine ⟨f ∘ e.symm, by simp only [Function.comp_apply, Equiv.sum_comp e.symm]; exact hf0,
      by obtain ⟨b', hb'⟩ := hfne; exact ⟨e b', by simpa using hb'⟩, ?_⟩
    have hcomp : (f ∘ e.symm) ∘ e = f := by ext b'; simp
    congr 2
    · congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hmean (f ∘ e.symm) a, hcomp]
    · simp only [Function.comp_apply, Equiv.sum_comp e.symm (fun b' ↦ (f b') ^ 2),
        Fintype.card_congr e]
  · rintro ⟨f, hf0, hfne, rfl⟩
    refine ⟨f ∘ e, by simp only [Function.comp_apply, Equiv.sum_comp e]; exact hf0,
      by obtain ⟨b, hb⟩ := hfne; exact ⟨e.symm b, by simpa using hb⟩, ?_⟩
    congr 2
    · congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hmean f a]
    · simp only [Function.comp_apply, Equiv.sum_comp e (fun b ↦ (f b) ^ 2), Fintype.card_congr e]

/-! ### 2. Biregular Bipartite Edge Sampling Lemma (Lemma `lm: edge sampling`) -/

/-- **Weighted Biregular Bipartite Edge Sampling Lemma** (generalizing Lemma `lm: edge sampling`,
`main4.tex:374-378` to arbitrary `[0, 1]`-valued edge weights `w : A → B → ℝ`):
for any nonempty `B' ⊆ B` of measure `μ = #B' / |B|`, the difference between sampling `b ∈ B'`
uniformly then `a ∈ N(b)` vs sampling `a ∈ A` uniformly then `b ∈ N(a) ∩ B'` (returning `0` when
`N(a) ∩ B' = ∅`) is at most `secondSingularValue E dA / √μ`. -/
theorem bipartite_edge_sampling_weighted {E : A → B → Prop} [∀ a b, Decidable (E a b)]
    {dA dB : ℕ} (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB)
    (B' : Finset B) (hB' : B'.Nonempty) (w : A → B → ℝ)
    (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a b, w a b ≤ 1) :
    let μ : ℝ := (B'.card : ℝ) / (Fintype.card B : ℝ)
    let p₁ : ℝ := (∑ b ∈ B', ∑ a : A with E a b, w a b) / ((B'.card : ℝ) * (dB : ℝ))
    let p₂ : ℝ := (∑ a : A, if #(B'.filter fun b ↦ E a b) = 0 then 0
        else (∑ b ∈ B' with E a b, w a b) / (#(B'.filter fun b ↦ E a b) : ℝ)) /
      (Fintype.card A : ℝ)
    |p₁ - p₂| ≤ secondSingularValue E dA / Real.sqrt μ := by
  classical
  have hBpos : 0 < Fintype.card B :=
    Fintype.card_pos_iff.mpr ⟨hB'.choose⟩
  have hBposR : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast hBpos
  have hApos : 0 < Fintype.card A := by
    have hc := hreg.card_mul_eq
    have hpos : 0 < Fintype.card A * dA := hc.symm ▸ Nat.mul_pos hBpos hdB
    exact Nat.pos_of_mul_pos_right hpos
  have hAposR : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast hApos
  have hB'posR : (0 : ℝ) < (B'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB'
  set μ : ℝ := (B'.card : ℝ) / (Fintype.card B : ℝ)
  have hμpos : 0 < μ := div_pos hB'posR hBposR
  let q : A → ℝ := fun a ↦
    if #(B'.filter fun b ↦ E a b) = 0 then 0
    else (∑ b ∈ B' with E a b, w a b) / (#(B'.filter fun b ↦ E a b) : ℝ)
  let δ : A → ℝ := biadjMean E dA (fun b ↦ if b ∈ B' then 1 else 0)
  have hq0 : ∀ a, 0 ≤ q a := fun a ↦ by
    dsimp only [q]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun b _ ↦ hw0 a b) (Nat.cast_nonneg _)
  have hq1 : ∀ a, q a ≤ 1 := fun a ↦ by
    dsimp only [q]
    split_ifs with h0
    · exact zero_le_one
    · have hpos : (0 : ℝ) < (#(B'.filter fun b ↦ E a b) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      rw [div_le_one hpos]
      calc
        ∑ b ∈ B' with E a b, w a b ≤ ∑ b ∈ B' with E a b, (1 : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ hw1 a b
        _ = (#(B'.filter fun b ↦ E a b) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hδ_eq : ∀ a : A, δ a = (#(B'.filter fun b ↦ E a b) : ℝ) / (dA : ℝ) := fun a ↦ by
    unfold δ
    rw [biadjMean_eq_sum]
    congr 1
    rw [Finset.sum_boole]
    congr 2; ext b; simp [and_comm]
  have heq_e' : ∀ a : A, ∑ b ∈ B' with E a b, w a b = q a * (dA : ℝ) * δ a := fun a ↦ by
    rw [hδ_eq a]
    dsimp only [q]
    split_ifs with h0
    · have hemp : (B'.filter fun b ↦ E a b) = ∅ := Finset.card_eq_zero.mp h0
      simp [hemp]
    · have hpos : (#(B'.filter fun b ↦ E a b) : ℝ) ≠ 0 := by exact_mod_cast h0
      have hdA' : (dA : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdA
      field_simp
  have hp1_eq : (∑ b ∈ B', ∑ a : A with E a b, w a b) / ((B'.card : ℝ) * (dB : ℝ)) =
      (∑ a : A, q a * δ a) / (μ * (Fintype.card A : ℝ)) := by
    have hswap : (∑ b ∈ B', ∑ a : A with E a b, w a b) =
        ∑ a : A, ∑ b ∈ B' with E a b, w a b := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    simp_rw [heq_e']
    have hcard : (Fintype.card A : ℝ) * (dA : ℝ) = (Fintype.card B : ℝ) * (dB : ℝ) := by
      exact_mod_cast hreg.card_mul_eq
    have hden : (B'.card : ℝ) * (dB : ℝ) = μ * (Fintype.card A : ℝ) * (dA : ℝ) := by
      dsimp only [μ]
      calc
        (B'.card : ℝ) * (dB : ℝ)
            = (B'.card : ℝ) / (Fintype.card B : ℝ) * ((Fintype.card B : ℝ) * (dB : ℝ)) := by
              rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hBposR)]
        _ = (B'.card : ℝ) / (Fintype.card B : ℝ) * ((Fintype.card A : ℝ) * (dA : ℝ)) := by
              rw [hcard]
        _ = (B'.card : ℝ) / (Fintype.card B : ℝ) * (Fintype.card A : ℝ) * (dA : ℝ) := by ring
    rw [hden]
    have hnum : (∑ a : A, q a * (dA : ℝ) * δ a) = (∑ a : A, q a * δ a) * (dA : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hnum]
    have hdA' : (dA : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdA
    exact mul_div_mul_right _ _ hdA'
  have hdiff : (∑ b ∈ B', ∑ a : A with E a b, w a b) / ((B'.card : ℝ) * (dB : ℝ)) -
      (∑ a : A, q a) / (Fintype.card A : ℝ) =
      ((∑ a : A, q a * (δ a - μ)) / (Fintype.card A : ℝ)) / μ := by
    rw [hp1_eq]
    have hsub : ∑ a : A, q a * (δ a - μ) = (∑ a : A, q a * δ a) - μ * (∑ a : A, q a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ μ]
    rw [hsub, sub_div, sub_div, div_div, mul_comm (Fintype.card A : ℝ) μ, div_div,
      mul_comm (Fintype.card A : ℝ) μ, mul_div_mul_left _ _ (ne_of_gt hμpos)]
  let f : B → ℝ := fun b ↦ (if b ∈ B' then (1 : ℝ) else 0) - μ
  have hf0 : ∑ b : B, f b = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, μ]
    have hfilt : (Finset.univ.filter fun b : B ↦ b ∈ B') = B' := by ext b; simp
    rw [hfilt, mul_div_cancel₀ _ (ne_of_gt hBposR), sub_self]
  have hMf : ∀ a : A, biadjMean E dA f a = δ a - μ := fun a ↦ by
    have hlin : biadjMean E dA f a =
        biadjMean E dA (fun b ↦ if b ∈ B' then 1 else 0) a - biadjMean E dA (fun _ ↦ μ) a := by
      simp only [biadjMean_eq_sum, f, Finset.sum_sub_distrib, sub_div]
    rw [hlin, biadjMean_const hreg hdA μ a]
  have hf_sq : (∑ b : B, (f b) ^ 2) / (Fintype.card B : ℝ) ≤ μ := by
    have hsq : ∀ b : B, (f b) ^ 2 = (if b ∈ B' then (1 : ℝ) else 0) * (1 - 2 * μ) + μ ^ 2 :=
      fun b ↦ by
        by_cases hb : b ∈ B'
        · simp [f, hb]; ring
        · simp [f, hb]
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun b : B ↦ b ∈ B') = B' := by ext b; simp
    rw [hfilt]
    have hμB : (Fintype.card B : ℝ) * μ = (B'.card : ℝ) := by
      dsimp only [μ]; exact mul_div_cancel₀ _ (ne_of_gt hBposR)
    have heq : ((B'.card : ℝ) * (1 - 2 * μ) + (Fintype.card B : ℝ) * μ ^ 2) /
        (Fintype.card B : ℝ) = μ * (1 - μ) := by
      have : (B'.card : ℝ) * (1 - 2 * μ) + (Fintype.card B : ℝ) * μ ^ 2 =
          (Fintype.card B : ℝ) * (μ * (1 - μ)) := by
        calc
          (B'.card : ℝ) * (1 - 2 * μ) + (Fintype.card B : ℝ) * μ ^ 2
              = ((Fintype.card B : ℝ) * μ) * (1 - 2 * μ) + (Fintype.card B : ℝ) * μ ^ 2 := by
                rw [hμB]
          _ = (Fintype.card B : ℝ) * (μ * (1 - μ)) := by ring
      rw [this, mul_div_cancel_left₀ _ (ne_of_gt hBposR)]
    rw [heq]
    nlinarith
  have hcon : (∑ a : A, (δ a - μ) ^ 2) / (Fintype.card A : ℝ) ≤
      (secondSingularValue E dA) ^ 2 * μ := by
    have h1 := biadjMean_sq_le_secondSingularValue_sq hreg hdA hdB hf0
    simp_rw [hMf] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hf_sq (sq_nonneg _))
  have hq_sq : (∑ a : A, (q a) ^ 2) / (Fintype.card A : ℝ) ≤ 1 := by
    rw [div_le_one hAposR]
    calc
      ∑ a : A, (q a) ^ 2 ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
        have h0 := hq0 a; have h1 := hq1 a; nlinarith
      _ = (Fintype.card A : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcs : ((∑ a : A, q a * (δ a - μ)) / (Fintype.card A : ℝ)) ^ 2 ≤
      (secondSingularValue E dA) ^ 2 * μ := by
    calc
      ((∑ a : A, q a * (δ a - μ)) / (Fintype.card A : ℝ)) ^ 2
          ≤ ((∑ a : A, (q a) ^ 2) / (Fintype.card A : ℝ)) *
              ((∑ a : A, (δ a - μ) ^ 2) / (Fintype.card A : ℝ)) := by
            rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hAposR)]
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (fun a ↦ δ a - μ)
      _ ≤ 1 * ((secondSingularValue E dA) ^ 2 * μ) :=
            mul_le_mul hq_sq hcon
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hAposR))
              zero_le_one
      _ = (secondSingularValue E dA) ^ 2 * μ := one_mul _
  have habs_num : |(∑ a : A, q a * (δ a - μ)) / (Fintype.card A : ℝ)| ≤
      secondSingularValue E dA * Real.sqrt μ := by
    rw [← Real.sqrt_sq_eq_abs]
    have hmul : (secondSingularValue E dA) ^ 2 * μ =
        (secondSingularValue E dA * Real.sqrt μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hμpos)]
    rw [hmul] at hcs
    exact (Real.sqrt_le_sqrt hcs).trans_eq
      (Real.sqrt_sq (mul_nonneg (secondSingularValue_nonneg E dA) (Real.sqrt_nonneg _)))
  dsimp only
  rw [hdiff, abs_div, abs_of_pos hμpos]
  calc
    |(∑ a : A, q a * (δ a - μ)) / (Fintype.card A : ℝ)| / μ
        ≤ (secondSingularValue E dA * Real.sqrt μ) / μ :=
          div_le_div_of_nonneg_right habs_num (le_of_lt hμpos)
    _ = secondSingularValue E dA / Real.sqrt μ := by
          have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt (le_of_lt hμpos)
          have hrt : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hμpos)
          rw [div_eq_div_iff (ne_of_gt hμpos) hrt, mul_assoc, hsq]

/-- **Indicator-set Biregular Bipartite Edge Sampling Lemma** (Lemma `lm: edge sampling`,
`main4.tex:374-378`): specialization of `bipartite_edge_sampling_weighted` to a subset of edges
`E' : A → B → Prop`. -/
theorem bipartite_edge_sampling {E : A → B → Prop} [∀ a b, Decidable (E a b)]
    {dA dB : ℕ} (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB)
    (B' : Finset B) (hB' : B'.Nonempty) (E' : A → B → Prop) [∀ a b, Decidable (E' a b)] :
    let μ : ℝ := (B'.card : ℝ) / (Fintype.card B : ℝ)
    let p₁ : ℝ := (∑ b ∈ B', (#(Finset.univ.filter fun a : A ↦ E a b ∧ E' a b) : ℝ)) /
      ((B'.card : ℝ) * (dB : ℝ))
    let p₂ : ℝ := (∑ a : A, if #(B'.filter fun b ↦ E a b) = 0 then 0
        else (#(B'.filter fun b ↦ E a b ∧ E' a b) : ℝ) /
          (#(B'.filter fun b ↦ E a b) : ℝ)) / (Fintype.card A : ℝ)
    |p₁ - p₂| ≤ secondSingularValue E dA / Real.sqrt μ := by
  have h := bipartite_edge_sampling_weighted hreg hdA hdB B' hB'
    (fun a b ↦ if E' a b then (1 : ℝ) else 0)
    (fun a b ↦ by split_ifs <;> norm_num) (fun a b ↦ by split_ifs <;> norm_num)
  have h1 : (∑ b ∈ B', ∑ a : A with E a b, if E' a b then (1 : ℝ) else 0) =
      ∑ b ∈ B', (#(Finset.univ.filter fun a : A ↦ E a b ∧ E' a b) : ℝ) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_boole]
    congr 2; ext a; simp
  have h2 : (∑ a : A, if #(B'.filter fun b ↦ E a b) = 0 then 0
        else (∑ b ∈ B' with E a b, if E' a b then (1 : ℝ) else 0) /
          (#(B'.filter fun b ↦ E a b) : ℝ)) =
      ∑ a : A, if #(B'.filter fun b ↦ E a b) = 0 then 0
        else (#(B'.filter fun b ↦ E a b ∧ E' a b) : ℝ) /
          (#(B'.filter fun b ↦ E a b) : ℝ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rfl
    · congr 1
      rw [Finset.sum_boole]
      congr 2; ext b; simp [and_assoc]
  dsimp only at h ⊢
  rw [h1, h2] at h
  exact h

/-! ### 3. Blow-up Invariance and Constant-Codegree Closed Form -/

/-- **Uniform blow-up invariance**: if `π : A' → A` has constant fiber size `m > 0` and
`E' a' b ↔ E (π a') b`, then `E'` is `(dA, m * dB)`-biregular with the exact same
`secondSingularValue`. -/
theorem secondSingularValue_blowup {A' : Type*} [Fintype A']
    {E : A → B → Prop} {dA dB m : ℕ}
    (hreg : IsBiregular E dA dB) (hm : 0 < m)
    (π : A' → A) [DecidableEq A]
    (hfib : ∀ a : A, #(Finset.univ.filter fun a' : A' ↦ π a' = a) = m) :
    IsBiregular (fun a' b ↦ E (π a') b) dA (m * dB) ∧
    secondSingularValue (fun a' b ↦ E (π a') b) dA = secondSingularValue E dA := by
  classical
  have hfib' : ∀ a : A, #(Finset.univ.filter fun a' : A' ↦ π a' = a) = m := fun a ↦ by
    convert hfib a using 2
  have hcardA' : Fintype.card A' = m * Fintype.card A := by
    have hpart : Fintype.card A' =
        ∑ a : A, #(Finset.univ.filter fun a' : A' ↦ π a' = a) := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext a'; simp
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hpart]
    simp_rw [hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hreg' : IsBiregular (fun a' b ↦ E (π a') b) dA (m * dB) := by
    refine ⟨fun a' ↦ hreg.left_deg (π a'), fun b ↦ ?_⟩
    have hpart : #(Finset.univ.filter fun a' : A' ↦ E (π a') b) =
        ∑ a ∈ Finset.univ.filter (fun a : A ↦ E a b),
          #(Finset.univ.filter fun a' : A' ↦ π a' = a) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a'; simp
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a' h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hpart]
    simp_rw [hfib', Finset.sum_const, hreg.right_deg b, smul_eq_mul, mul_comm]
  refine ⟨hreg', ?_⟩
  have hnorm_eq : ∀ f : B → ℝ,
      (∑ a' : A', (biadjMean (fun a' b ↦ E (π a') b) dA f a') ^ 2) / (Fintype.card A' : ℝ) =
        (∑ a : A, (biadjMean E dA f a) ^ 2) / (Fintype.card A : ℝ) := by
    intro f
    have hsum : (∑ a' : A', (biadjMean (fun a' b ↦ E (π a') b) dA f a') ^ 2) =
        (m : ℝ) * ∑ a : A, (biadjMean E dA f a) ^ 2 := by
      have hfibsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset A'))
        (t := (Finset.univ : Finset A)) (g := π) (fun _ _ ↦ Finset.mem_univ _)
        (fun a' ↦ (biadjMean (fun a' b ↦ E (π a') b) dA f a') ^ 2)
      rw [← hfibsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconst : ∀ a' ∈ Finset.univ.filter (fun a' : A' ↦ π a' = a),
          (biadjMean (fun a' b ↦ E (π a') b) dA f a') ^ 2 = (biadjMean E dA f a) ^ 2 := by
        intro a' ha'
        have hpa : π a' = a := (Finset.mem_filter.mp ha').2
        simp only [biadjMean_eq_sum, hpa]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib' a]
    rw [hsum, hcardA', Nat.cast_mul]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    by_cases hA0 : Fintype.card A = 0
    · simp [hA0]
    · have hAR : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast hA0
      field_simp
  unfold secondSingularValue
  congr 1; ext r
  simp_rw [hnorm_eq]

/-- **Exact closed-form second singular value for constant-codegree bipartite graphs**:
if `E` is `(dA, dB)`-biregular (`0 < dA, 0 < dB`), `1 < |A|`, and every pair of distinct
`a₁ ≠ a₂ : A` has the same number `c₁ ≤ dA` of common right neighbors in `B`, then
`secondSingularValue E dA = √((dA - c₁) / (dA * dB))`. -/
theorem secondSingularValue_of_const_codegree {E : A → B → Prop}
    {dA dB c₁ : ℕ} (hreg : IsBiregular E dA dB) (hdA : 0 < dA) (hdB : 0 < dB)
    (hc₁ : c₁ ≤ dA) (hcardA : 1 < Fintype.card A)
    [∀ a b, Decidable (E a b)]
    (hcodeg : ∀ a₁ a₂ : A, a₁ ≠ a₂ →
      #(Finset.univ.filter fun b : B ↦ E a₁ b ∧ E a₂ b) = c₁) :
    secondSingularValue E dA =
      Real.sqrt (((dA - c₁ : ℕ) : ℝ) / ((dA : ℝ) * (dB : ℝ))) := by
  classical
  have hdAposR : (0 : ℝ) < (dA : ℝ) := by exact_mod_cast hdA
  have hdBposR : (0 : ℝ) < (dB : ℝ) := by exact_mod_cast hdB
  have hAposR : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card A)
  have hBpos : 0 < Fintype.card B := by
    have hc := hreg.card_mul_eq
    have hpos : 0 < Fintype.card B * dB := hc ▸ Nat.mul_pos (by omega) hdA
    exact Nat.pos_of_mul_pos_right hpos
  have hBposR : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast hBpos
  have hexact : ∀ g : A → ℝ, ∑ a : A, g a = 0 →
      (∑ b : B, (biadjMean (fun b a ↦ E a b) dB g b) ^ 2) / (Fintype.card B : ℝ) =
        (((dA - c₁ : ℕ) : ℝ) / ((dA : ℝ) * (dB : ℝ))) *
          ((∑ a : A, (g a) ^ 2) / (Fintype.card A : ℝ)) := by
    intro g hg
    have hsum : ∑ b : B, (∑ a : A with E a b, g a) ^ 2 =
        ((dA - c₁ : ℕ) : ℝ) * ∑ a : A, (g a) ^ 2 := by
      have hexp : ∑ b : B, (∑ a : A with E a b, g a) ^ 2 =
          ∑ a₁ : A, ∑ a₂ : A,
            (#(Finset.univ.filter fun b : B ↦ E a₁ b ∧ E a₂ b) : ℝ) * (g a₁ * g a₂) := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ by
          by_cases h1 : E a₁ b <;> by_cases h2 : E a₂ b <;> simp [h1, h2, mul_comm]
      rw [hexp]
      have hterm : ∀ a₁ a₂ : A,
          (#(Finset.univ.filter fun b : B ↦ E a₁ b ∧ E a₂ b) : ℝ) * (g a₁ * g a₂) =
            (if a₁ = a₂ then ((dA - c₁ : ℕ) : ℝ) * (g a₁) ^ 2 else 0) +
              (c₁ : ℝ) * (g a₁ * g a₂) := fun a₁ a₂ ↦ by
        by_cases heq : a₁ = a₂
        · subst heq
          have hcard : #(Finset.univ.filter fun b : B ↦ E a₁ b ∧ E a₁ b) = dA := by
            simpa [and_self] using hreg.left_deg a₁
          simp only [hcard, ↓reduceIte, Nat.cast_sub hc₁, sq]
          ring
        · have hco : #(Finset.univ.filter fun b : B ↦ E a₁ b ∧ E a₂ b) = c₁ := by
            convert hcodeg a₁ a₂ heq using 2
          simp only [hco, heq, ↓reduceIte, zero_add]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, hg, mul_zero, add_zero]
    have hcard : (Fintype.card A : ℝ) * (dA : ℝ) = (Fintype.card B : ℝ) * (dB : ℝ) := by
      exact_mod_cast hreg.card_mul_eq
    simp only [biadjMean_eq_sum, div_pow, ← Finset.sum_div, div_div, hsum]
    have hden' : (dB : ℝ) ^ 2 * (Fintype.card B : ℝ) =
        (dA : ℝ) * (dB : ℝ) * (Fintype.card A : ℝ) := by
      calc
        (dB : ℝ) ^ 2 * (Fintype.card B : ℝ) = ((Fintype.card B : ℝ) * (dB : ℝ)) * (dB : ℝ) := by
          ring
        _ = ((Fintype.card A : ℝ) * (dA : ℝ)) * (dB : ℝ) := by rw [← hcard]
        _ = (dA : ℝ) * (dB : ℝ) * (Fintype.card A : ℝ) := by ring
    rw [hden']
    field_simp
  rw [← secondSingularValue_symm hreg hdA hdB]
  apply le_antisymm
  · rw [secondSingularValue_le_iff hreg.symm hdB hdA (Real.sqrt_nonneg _)]
    intro g hg
    rw [Real.sq_sqrt (by positivity), hexact g hg]
  · obtain ⟨a₁, a₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcardA
    let g : A → ℝ := fun a ↦ if a = a₁ then 1 else if a = a₂ then -1 else 0
    have hg0 : ∑ a : A, g a = 0 := by
      simp only [g]
      rw [Finset.sum_eq_add a₁ a₂ hne]
      · simp [hne.symm]
      · intro a _ ⟨h1, h2⟩; simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ a₁)).elim
      · intro h; exact (h (Finset.mem_univ a₂)).elim
    have hgne : ∃ a : A, g a ≠ 0 := ⟨a₁, by simp [g]⟩
    have hlo := le_secondSingularValue_of_witness hreg.symm hdB hdA hg0 hgne
    have hpos : 0 < (∑ a : A, (g a) ^ 2) / (Fintype.card A : ℝ) := by
      refine div_pos ?_ hAposR
      exact lt_of_lt_of_le (by simp [g])
        (Finset.single_le_sum (fun a _ ↦ sq_nonneg (g a)) (Finset.mem_univ a₁))
    rw [hexact g hg0, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at hlo
    exact hlo

end BiregularCore

end CslibFrontier.Combinatorics.Expander
