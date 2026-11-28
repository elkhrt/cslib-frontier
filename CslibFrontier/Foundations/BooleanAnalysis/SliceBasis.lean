module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Slices, Shadows, Top Sets, and Filmus's Orthogonal Basis

This module defines constant-Hamming-weight slices of the Boolean hypercube `{0, 1}ⁿ`, Kruskal–
Katona upper and lower shadows, uniform slice inner products and `L²`/`L∞` norms, top sets
`ℬ_{n, d}`, and Filmus's orthogonal basis functions `χ_B` and dual basis functions `χ_{B̄}`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.Slice`: the `r`-th slice
  `{x ∈ {0, 1}ⁿ | weight x = r}`.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceDensity`, `upperShadow`, `lowerShadow`:
  uniform slice density `μ(A)` and upper/lower shadows `∂⁺ A`, `∂⁻ A`.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceInner`, `sliceNormSq`, `sliceSupNorm`:
  uniform inner product, squared `L²` norm, and `L∞` norm on a slice.
* `CslibFrontier.Foundations.BooleanAnalysis.SeqLt`, `SeqLe`, `IsTopSet`, `TopSet`:
  disjoint ordered coordinate sequences `A < B` and top sets `ℬ_{n, d}`.
* `CslibFrontier.Foundations.BooleanAnalysis.chiPair`, `chiBasis`, `chiBasisDual`:
  elementary alternating products `χ_{A, B}`, Filmus basis functions `χ_B`, and dual basis
  functions `χ_{B̄}`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.isTopSet_iff`: combinatorial characterization
  `B_i ≥ 2i + 1`.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceInner_chiBasis_eq_zero`: exact
  orthogonality of distinct `χ_B`.
* `CslibFrontier.Foundations.BooleanAnalysis.filmus_normSq_formula`: exact `L²` norm
  formula for `χ_B` on `Slice n r`.
* `CslibFrontier.Foundations.BooleanAnalysis.sliceNormSq_chiBasis_pos`: strict positivity
  of `‖χ_B‖₂²` whenever `d ≤ min(r, n - r)`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Slices of the Boolean hypercube -/

/-- The `r`-th slice `{x ∈ {0, 1}ⁿ | weight x = r}`. -/
abbrev Slice (n r : ℕ) : Type :=
  {x : BitString n // weight x = r}

/-- Equivalence between `Slice n r` and subsets of `Fin n` of cardinality `r`. -/
def sliceEquivPowersetCard (n r : ℕ) :
    Slice n r ≃ {S : Finset (Fin n) // S.card = r} where
  toFun x := ⟨Finset.univ.filter fun i => x.1 i = true, x.2⟩
  invFun S := ⟨fun i => decide (i ∈ S.1), by simpa [weight] using S.2⟩
  left_inv x := by ext i; simp
  right_inv S := by ext i; simp

/-- The slice `Slice n r` has cardinality `n.choose r`. -/
theorem card_slice (n r : ℕ) : Fintype.card (Slice n r) = n.choose r := by
  rw [Fintype.card_congr (sliceEquivPowersetCard n r)]
  have heq : Fintype.card {S : Finset (Fin n) // S.card = r} =
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
       fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
       fun _ => rfl, fun _ => rfl⟩
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `r ≤ n`, `Slice n r` is nonempty. -/
theorem nonempty_slice {n r : ℕ} (hr : r ≤ n) : Nonempty (Slice n r) := by
  rw [← Fintype.card_pos_iff, card_slice]
  exact Nat.choose_pos hr

/-- Bitwise complement maps `Slice n r` to `Slice n (n - r)`. -/
def sliceCompl {n r : ℕ} (x : Slice n r) : Slice n (n - r) :=
  ⟨fun i => !x.1 i, by rw [weight_not, Fintype.card_fin, x.2]⟩

/-- Coordinate formula for `sliceCompl`. -/
@[simp]
theorem sliceCompl_val {n r : ℕ} (x : Slice n r) (i : Fin n) :
    (sliceCompl x).1 i = !x.1 i := by rfl

/-- Bitwise complement equivalence between `Slice n r` and `Slice n (n - r)` for `r ≤ n`. -/
def sliceComplEquiv {n r : ℕ} (hr : r ≤ n) : Slice n r ≃ Slice n (n - r) where
  toFun := sliceCompl
  invFun x := ⟨fun i => !x.1 i, by rw [weight_not, Fintype.card_fin, x.2]; omega⟩
  left_inv x := by ext i; simp [sliceCompl]
  right_inv x := by ext i; simp [sliceCompl]

/-- Applying `sliceComplEquiv` equals `sliceCompl`. -/
@[simp]
theorem sliceComplEquiv_apply {n r : ℕ} (hr : r ≤ n) (x : Slice n r) :
    sliceComplEquiv hr x = sliceCompl x := by rfl

/-- Coordinate formula for `(sliceComplEquiv hr).symm`. -/
@[simp]
theorem sliceComplEquiv_symm_val {n r : ℕ} (hr : r ≤ n) (y : Slice n (n - r)) (i : Fin n) :
    ((sliceComplEquiv hr).symm y).1 i = !y.1 i := by rfl

/-- Density `μ(A) = |A| / C(n, r)` of a subset `A` of `Slice n r`. -/
noncomputable def sliceDensity {n r : ℕ} (A : Finset (Slice n r)) : ℝ :=
  (A.card : ℝ) / (n.choose r : ℝ)

/-- Explicit ratio formula for `sliceDensity`. -/
theorem sliceDensity_eq_card_div {n r : ℕ} (A : Finset (Slice n r)) :
    sliceDensity A = (A.card : ℝ) / (n.choose r : ℝ) := by rfl

theorem sliceDensity_nonneg {n r : ℕ} (A : Finset (Slice n r)) : 0 ≤ sliceDensity A := by
  unfold sliceDensity
  positivity

theorem sliceDensity_le_one {n r : ℕ} (A : Finset (Slice n r)) : sliceDensity A ≤ 1 := by
  unfold sliceDensity
  by_cases h : (n.choose r : ℝ) = 0
  · simp [h]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))]
    exact_mod_cast (Finset.card_le_univ A).trans_eq (card_slice n r)

theorem sliceDensity_mono {n r : ℕ} {A B : Finset (Slice n r)} (h : A ⊆ B) :
    sliceDensity A ≤ sliceDensity B :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (Nat.cast_nonneg _)

/-- Upper shadow `∂⁺ A` of `A ⊆ Slice n r` inside `Slice n (r + 1)`. -/
noncomputable def upperShadow {n r : ℕ} (A : Finset (Slice n r)) : Finset (Slice n (r + 1)) := by
  classical
  exact Finset.univ.filter fun x => ∃ y ∈ A, y.1 < x.1

/-- Lower shadow `∂⁻ A` of `A ⊆ Slice n r` inside `Slice n (r - 1)`. -/
noncomputable def lowerShadow {n r : ℕ} (A : Finset (Slice n r)) : Finset (Slice n (r - 1)) := by
  classical
  exact Finset.univ.filter fun x => ∃ y ∈ A, x.1 < y.1

/-- Membership characterization for `upperShadow`. -/
theorem mem_upperShadow {n r : ℕ} {A : Finset (Slice n r)} {x : Slice n (r + 1)} :
    x ∈ upperShadow A ↔ ∃ y ∈ A, y.1 < x.1 := by
  classical
  simp [upperShadow]

/-- Membership characterization for `lowerShadow`. -/
theorem mem_lowerShadow {n r : ℕ} {A : Finset (Slice n r)} {x : Slice n (r - 1)} :
    x ∈ lowerShadow A ↔ ∃ y ∈ A, x.1 < y.1 := by
  classical
  simp [lowerShadow]

/-- Uniform inner product `⟨f, g⟩ = 𝔼_{x ∈ Slice n r} [f(x) g(x)]`. -/
noncomputable def sliceInner {n r : ℕ} (f g : Slice n r → ℝ) : ℝ :=
  (∑ x : Slice n r, f x * g x) / (n.choose r : ℝ)

/-- Explicit sum formula for `sliceInner`. -/
theorem sliceInner_eq_sum_div {n r : ℕ} (f g : Slice n r → ℝ) :
    sliceInner f g = (∑ x : Slice n r, f x * g x) / (n.choose r : ℝ) := by rfl

/-- Squared `L²` norm `‖f‖₂² = ⟨f, f⟩` on `Slice n r`. -/
noncomputable def sliceNormSq {n r : ℕ} (f : Slice n r → ℝ) : ℝ :=
  sliceInner f f

/-- Explicit formula `sliceNormSq f = sliceInner f f`. -/
theorem sliceNormSq_eq_inner {n r : ℕ} (f : Slice n r → ℝ) :
    sliceNormSq f = sliceInner f f := by rfl

/-- `L∞` norm `‖f‖_∞ = max_{x ∈ Slice n r} |f(x)|` on `Slice n r`. -/
noncomputable def sliceSupNorm {n r : ℕ} (f : Slice n r → ℝ) : ℝ :=
  ((Finset.univ.sup fun x : Slice n r => ‖f x‖₊ : NNReal) : ℝ)

theorem sliceInner_comm {n r : ℕ} (f g : Slice n r → ℝ) :
    sliceInner f g = sliceInner g f := by
  simp only [sliceInner, mul_comm]

theorem sliceInner_add_left {n r : ℕ} (f₁ f₂ g : Slice n r → ℝ) :
    sliceInner (fun x => f₁ x + f₂ x) g = sliceInner f₁ g + sliceInner f₂ g := by
  simp only [sliceInner, add_mul, Finset.sum_add_distrib, add_div]

theorem sliceInner_sub_left {n r : ℕ} (f₁ f₂ g : Slice n r → ℝ) :
    sliceInner (fun x => f₁ x - f₂ x) g = sliceInner f₁ g - sliceInner f₂ g := by
  simp only [sliceInner, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem sliceInner_smul_left {n r : ℕ} (c : ℝ) (f g : Slice n r → ℝ) :
    sliceInner (fun x => c * f x) g = c * sliceInner f g := by
  simp only [sliceInner, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem sliceInner_zero_left {n r : ℕ} (g : Slice n r → ℝ) :
    sliceInner (fun _ => 0) g = 0 := by
  simp [sliceInner]

theorem sliceInner_sum_left {n r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Slice n r → ℝ) (g : Slice n r → ℝ) :
    sliceInner (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, sliceInner (f i) g := by
  simp only [sliceInner, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]

theorem sliceNormSq_nonneg {n r : ℕ} (f : Slice n r → ℝ) : 0 ≤ sliceNormSq f := by
  unfold sliceNormSq sliceInner
  refine div_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)) (Nat.cast_nonneg _)

theorem sliceSupNorm_nonneg {n r : ℕ} (f : Slice n r → ℝ) : 0 ≤ sliceSupNorm f := by
  unfold sliceSupNorm
  positivity

theorem abs_le_sliceSupNorm {n r : ℕ} (f : Slice n r → ℝ) (x : Slice n r) :
    |f x| ≤ sliceSupNorm f := by
  rw [sliceSupNorm, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun y : Slice n r => ‖f y‖₊) (Finset.mem_univ x)

theorem sliceSupNorm_le_iff {n r : ℕ} (f : Slice n r → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    sliceSupNorm f ≤ C ↔ ∀ x : Slice n r, |f x| ≤ C := by
  constructor
  · intro h x
    exact (abs_le_sliceSupNorm f x).trans h
  · intro h
    rw [sliceSupNorm]
    have hnn : (Finset.univ.sup fun x : Slice n r => ‖f x‖₊) ≤ ⟨C, hC⟩ := by
      refine Finset.sup_le fun x _ => ?_
      change (‖f x‖₊ : ℝ) ≤ C
      simpa [Real.norm_eq_abs] using h x
    exact_mod_cast hnn

theorem sliceSupNorm_congr_abs {n r : ℕ} {f g : Slice n r → ℝ}
    (h : ∀ x : Slice n r, |f x| = |g x|) : sliceSupNorm f = sliceSupNorm g := by
  apply le_antisymm
  · rw [sliceSupNorm_le_iff _ (sliceSupNorm_nonneg g)]
    intro x
    rw [h x]
    exact abs_le_sliceSupNorm g x
  · rw [sliceSupNorm_le_iff _ (sliceSupNorm_nonneg f)]
    intro x
    rw [← h x]
    exact abs_le_sliceSupNorm f x

theorem sliceInner_compl {n r : ℕ} (hr : r ≤ n) (f g : Slice n (n - r) → ℝ) :
    sliceInner (fun x : Slice n r => f (sliceCompl x))
      (fun x : Slice n r => g (sliceCompl x)) = sliceInner f g := by
  unfold sliceInner
  rw [Nat.choose_symm hr]
  congr 1
  exact Fintype.sum_equiv (sliceComplEquiv hr) _ _ (fun _ => rfl)

theorem sliceSupNorm_compl {n r : ℕ} (hr : r ≤ n) (f : Slice n (n - r) → ℝ) :
    sliceSupNorm (fun x : Slice n r => f (sliceCompl x)) = sliceSupNorm f := by
  have h1 : sliceSupNorm (fun x : Slice n r => f (sliceCompl x)) ≤ sliceSupNorm f :=
    (sliceSupNorm_le_iff _ (sliceSupNorm_nonneg f)).mpr fun x =>
      abs_le_sliceSupNorm f (sliceCompl x)
  have h2 : sliceSupNorm f ≤ sliceSupNorm (fun x : Slice n r => f (sliceCompl x)) :=
    (sliceSupNorm_le_iff _ (sliceSupNorm_nonneg _)).mpr fun y => by
      have hy : sliceCompl ((sliceComplEquiv hr).symm y) = y :=
        (sliceComplEquiv hr).apply_symm_apply y
      simpa [hy] using abs_le_sliceSupNorm (fun x : Slice n r => f (sliceCompl x))
        ((sliceComplEquiv hr).symm y)
  exact le_antisymm h1 h2

/-! ### Sequences, top sets `ℬ_{n, d}`, and Filmus basis functions `χ_B` -/

/-- Disjointness and componentwise strict order `A < B` on `𝒮_{n, d}`. -/
def SeqLt {n d : ℕ} (A B : Fin d ↪ Fin n) : Prop :=
  (∀ i j : Fin d, A i ≠ B j) ∧ ∀ i : Fin d, A i < B i

/-- Unfolding lemma for `SeqLt`. -/
theorem seqLt_iff {n d : ℕ} (A B : Fin d ↪ Fin n) :
    SeqLt A B ↔ (∀ i j : Fin d, A i ≠ B j) ∧ ∀ i : Fin d, A i < B i := by rfl

instance instDecidableSeqLt {n d : ℕ} (A B : Fin d ↪ Fin n) : Decidable (SeqLt A B) :=
  decidable_of_iff ((∀ i j : Fin d, A i ≠ B j) ∧ ∀ i : Fin d, A i < B i) (seqLt_iff A B).symm

/-- Disjointness and componentwise weak order `A ≤ B` on `𝒮_{n, d}`. -/
def SeqLe {n d : ℕ} (A B : Fin d ↪ Fin n) : Prop :=
  (∀ i j : Fin d, A i ≠ B j) ∧ ∀ i : Fin d, A i ≤ B i

/-- A sequence `B ∈ 𝒮_{n, d}` is a top set if it is strictly increasing and dominates some
disjoint sequence `A < B`. -/
def IsTopSet {n d : ℕ} (B : Fin d ↪ Fin n) : Prop :=
  StrictMono B ∧ ∃ A : Fin d ↪ Fin n, SeqLt A B

/-- Combinatorial characterization of top sets: `B` is strictly increasing and `B_i ≥ 2i + 1`
(0-indexed, corresponding to `b_i ≥ 2i` in 1-indexed notation). -/
theorem isTopSet_iff {n d : ℕ} (B : Fin d ↪ Fin n) :
    IsTopSet B ↔ StrictMono B ∧ ∀ i : Fin d, 2 * i.1 + 1 ≤ (B i).1 := by
  constructor
  · rintro ⟨hmono, A, hdisj, hlt⟩
    refine ⟨hmono, fun i => ?_⟩
    let S₁ : Finset (Fin n) := (Finset.univ.filter fun j : Fin d => j ≤ i).image A
    let S₂ : Finset (Fin n) := (Finset.univ.filter fun j : Fin d => j < i).image B
    have hdj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hu₂
      exact hdisj j₁ j₂ hEq.symm
    have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter fun u : Fin n => u < B i := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
        have hji : j ≤ i := (Finset.mem_filter.mp hj).2
        exact lt_of_lt_of_le (hlt j) (hmono.monotone hji)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        exact hmono (Finset.mem_filter.mp hj).2
    have hcard₁ : S₁.card = i.1 + 1 := by
      rw [Finset.card_image_of_injective _ A.injective]
      have : (Finset.univ.filter fun j : Fin d => j ≤ i) = Finset.Iic i := by ext; simp
      rw [this, Fin.card_Iic]
    have hcard₂ : S₂.card = i.1 := by
      rw [Finset.card_image_of_injective _ B.injective]
      have : (Finset.univ.filter fun j : Fin d => j < i) = Finset.Iio i := by ext; simp
      rw [this, Fin.card_Iio]
    have hcard_lt : (Finset.univ.filter fun u : Fin n => u < B i).card = (B i).1 := by
      have : (Finset.univ.filter fun u : Fin n => u < B i) = Finset.Iio (B i) := by ext; simp
      rw [this, Fin.card_Iio]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, hcard₁, hcard₂, hcard_lt] at hle
    omega
  · rintro ⟨hmono, hge⟩
    refine ⟨hmono, ?_⟩
    have hbuild : ∀ k (hk : k ≤ d),
        ∃ A : Fin k ↪ Fin n,
          (∀ (i : Fin k) (j : Fin d), A i ≠ B j) ∧
          ∀ i : Fin k, A i < B ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨⟨Fin.elim0, fun i _ _ => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
      | succ k ih =>
        intro hk
        obtain ⟨A', hdisj', hlt'⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Fin d := ⟨k, hk⟩
        let avail : Finset (Fin n) :=
          (Finset.Iio (B idx)) \ (Finset.univ.image A' ∪ Finset.univ.image B)
        have hpos : 0 < avail.card := by
          have hforb : ((Finset.Iio (B idx)) ∩
              (Finset.univ.image A' ∪ Finset.univ.image B)).card ≤ 2 * k := by
            have hsub : (Finset.Iio (B idx)) ∩ (Finset.univ.image A' ∪ Finset.univ.image B) ⊆
                Finset.univ.image A' ∪ (Finset.Iio idx).image B := by
              intro u hu
              rw [Finset.mem_inter, Finset.mem_Iio, Finset.mem_union] at hu
              rw [Finset.mem_union]
              rcases hu.2 with hA | hB
              · exact Or.inl hA
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
                refine Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr ?_, rfl⟩)
                exact hmono.lt_iff_lt.mp hu.1
            calc ((Finset.Iio (B idx)) ∩ (Finset.univ.image A' ∪ Finset.univ.image B)).card
                ≤ (Finset.univ.image A' ∪ (Finset.Iio idx).image B).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.univ.image A').card + ((Finset.Iio idx).image B).card :=
                  Finset.card_union_le _ _
              _ ≤ k + k := by
                  have h1 : (Finset.univ.image A').card ≤ k :=
                    (Finset.card_image_le).trans (by simp)
                  have h2 : ((Finset.Iio idx).image B).card ≤ k :=
                    (Finset.card_image_le).trans (by simp [Fin.card_Iio, idx])
                  omega
              _ = 2 * k := by omega
          have h1 := Finset.card_sdiff_add_card_inter (Finset.Iio (B idx))
            (Finset.univ.image A' ∪ Finset.univ.image B)
          have h2 : (Finset.Iio (B idx)).card = (B idx).1 := Fin.card_Iio (B idx)
          have h3 := hge idx
          have hidx_val : idx.1 = k := rfl
          dsimp [avail]
          omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_union, not_or] at hu
        let fA : Fin (k + 1) → Fin n := Fin.snoc A' u
        have hinj : Function.Injective fA := by
          intro a b
          refine Fin.lastCases ?_ (fun a' => ?_) a <;>
            refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
          · rfl
          · simp only [fA, Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩) hu.2.1
          · simp only [fA, Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩) hu.2.1
          · simp only [fA, Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (A'.injective hab)
        refine ⟨⟨fA, hinj⟩, ?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> intro hEq
          · simp only [Function.Embedding.coeFn_mk, fA, Fin.snoc_last] at hEq
            exact hu.2.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq.symm⟩)
          · simp only [Function.Embedding.coeFn_mk, fA, Fin.snoc_castSucc] at hEq
            exact hdisj' i' j hEq
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [fA, idx] using hu.1
          · simpa [fA] using hlt' i'
    obtain ⟨A, hdisj, hlt⟩ := hbuild d le_rfl
    exact ⟨A, hdisj, fun i => hlt i⟩

/-- Decidability of `IsTopSet` via the combinatorial characterization. -/
instance instDecidableIsTopSet {n d : ℕ} (B : Fin d ↪ Fin n) : Decidable (IsTopSet B) :=
  decidable_of_iff (StrictMono B ∧ ∀ i : Fin d, 2 * i.1 + 1 ≤ (B i).1) (isTopSet_iff B).symm

/-- The set `ℬ_{n, d}` of top sets of length `d` in `[n]`. -/
abbrev TopSet (n d : ℕ) : Type :=
  {B : Fin d ↪ Fin n // IsTopSet B}

/-- If `ℬ_{n, d}` is inhabited, then `2 d ≤ n`. -/
theorem two_mul_le_of_topSet {n d : ℕ} (B : TopSet n d) : 2 * d ≤ n := by
  cases d with
  | zero => omega
  | succ d =>
    have h := ((isTopSet_iff B.1).mp B.2).2 (Fin.last d)
    have hlt := (B.1 (Fin.last d)).2
    simp only [Fin.val_last] at h
    omega

/-- The elementary alternating product `χ_{A, B}(x) = ∏_{i=1}^d (x_{a_i} - x_{b_i})`. -/
noncomputable def chiPair {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) : ℝ :=
  ∏ i : Fin d, (bitVal ℝ (x (A i)) - bitVal ℝ (x (B i)))

/-- Product formula for `chiPair`. -/
theorem chiPair_eq_prod {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) :
    chiPair A B x = ∏ i : Fin d, (bitVal ℝ (x (A i)) - bitVal ℝ (x (B i))) := by rfl

/-- The Filmus basis function `χ_B(x) = ∑_{A < B} χ_{A, B}(x)`. -/
noncomputable def chiBasis {n d : ℕ} (B : TopSet n d) (x : BitString n) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), chiPair A B.1 x

/-- Sum expansion of `chiBasis` over `A < B`. -/
theorem chiBasis_eq_sum {n d : ℕ} (B : TopSet n d) (x : BitString n) :
    chiBasis B x =
      ∑ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin n => SeqLt A B.1), chiPair A B.1 x := by rfl

/-- The dual Filmus basis function `χ_{B̄}(x) = χ_B(x̄)` for `r > n / 2`. -/
noncomputable def chiBasisDual {n d : ℕ} (B : TopSet n d) (x : BitString n) : ℝ :=
  chiBasis B (fun i => !x i)

/-- Complement evaluation formula for `chiBasisDual`. -/
theorem chiBasisDual_eq_compl {n d : ℕ} (B : TopSet n d) (x : BitString n) :
    chiBasisDual B x = chiBasis B (fun i => !x i) := by rfl

/-- Flipping all bits multiplies `χ_{A, B}` by `(-1)^d`. -/
theorem chiPair_compl {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) :
    chiPair A B (fun i => !x i) = (-1 : ℝ) ^ d * chiPair A B x := by
  unfold chiPair
  have hterm (i : Fin d) :
      bitVal ℝ (!x (A i)) - bitVal ℝ (!x (B i)) =
        (-1 : ℝ) * (bitVal ℝ (x (A i)) - bitVal ℝ (x (B i))) := by
    rw [bitVal_not, bitVal_not]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Flipping all bits multiplies `χ_B` by `(-1)^d`. -/
theorem chiBasisDual_eq_neg_one_pow_mul {n d : ℕ} (B : TopSet n d) (x : BitString n) :
    chiBasisDual B x = (-1 : ℝ) ^ d * chiBasis B x := by
  unfold chiBasisDual chiBasis
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => chiPair_compl A B.1 x

/-- Monotonicity of finite products of nonnegative reals. -/
theorem prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

/-- Every elementary product `χ_{A, B}(x)` has absolute value at most `1`. -/
theorem abs_chiPair_le_one {n d : ℕ} (A B : Fin d ↪ Fin n) (x : BitString n) :
    |chiPair A B x| ≤ 1 := by
  unfold chiPair
  rw [Finset.abs_prod]
  calc ∏ i : Fin d, |bitVal ℝ (x (A i)) - bitVal ℝ (x (B i))|
      ≤ ∏ _i : Fin d, (1 : ℝ) :=
        prod_le_prod_of_nonneg (fun _ _ => abs_nonneg _) fun i _ => by
          cases x (A i) <;> cases x (B i) <;> norm_num
    _ = 1 := by simp

/-- At degree `0`, the unique top set has constant basis function `1`. -/
theorem chiBasis_zero {n : ℕ} (B : TopSet n 0) (x : BitString n) : chiBasis B x = 1 := by
  unfold chiBasis chiPair
  have huniv : (Finset.univ.filter fun A : Fin 0 ↪ Fin n => SeqLt A B.1) =
      {⟨Fin.elim0, fun i _ _ => i.elim0⟩} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact i.elim0
    · intro _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [huniv, Finset.sum_singleton, Fin.prod_univ_zero]

/-! ### Splitting top sets and the `n → n - 1` recursion for `χ_B` -/

/-- A top set `B : TopSet (m + 1) d` with all coordinates `< m` restricts to `TopSet m d`. -/
def topSetRestrictLt {m d : ℕ} (B : TopSet (m + 1) d)
    (hB : ∀ i : Fin d, (B.1 i).1 < m) : TopSet m d :=
  ⟨⟨fun i => ⟨(B.1 i).1, hB i⟩, fun i j hEq =>
    B.1.injective (Fin.ext (by simpa using congrArg Fin.val hEq))⟩,
   (isTopSet_iff _).mpr ⟨fun i j hij => ((isTopSet_iff B.1).mp B.2).1 hij,
     fun i => ((isTopSet_iff B.1).mp B.2).2 i⟩⟩

/-- Coordinate value of `topSetRestrictLt`. -/
@[simp]
theorem topSetRestrictLt_val {m d : ℕ} (B : TopSet (m + 1) d)
    (hB : ∀ i : Fin d, (B.1 i).1 < m) (i : Fin d) :
    ((topSetRestrictLt B hB).1 i).1 = (B.1 i).1 := by rfl

/-- Lift a top set `B' : TopSet m d` to `TopSet (m + 1) d` via `Fin.castSucc`. -/
def topSetLift {m d : ℕ} (B' : TopSet m d) : TopSet (m + 1) d :=
  ⟨B'.1.trans Fin.castSuccEmb,
   (isTopSet_iff _).mpr ⟨fun _ _ hij => ((isTopSet_iff B'.1).mp B'.2).1 hij,
     fun i => ((isTopSet_iff B'.1).mp B'.2).2 i⟩⟩

/-- Coordinate value of `topSetLift`. -/
@[simp]
theorem topSetLift_val {m d : ℕ} (B' : TopSet m d) (i : Fin d) :
    ((topSetLift B').1 i).1 = (B'.1 i).1 := by rfl

/-- A top set `B : TopSet (m + 1) (d + 1)` with last coordinate `m` restricts to `TopSet m d`. -/
def topSetInit {m d : ℕ} (B : TopSet (m + 1) (d + 1))
    (hlast : (B.1 (Fin.last d)).1 = m) : TopSet m d :=
  have hlt : ∀ i : Fin d, (B.1 i.castSucc).1 < m := fun i => by
    have h1 : B.1 i.castSucc < B.1 (Fin.last d) :=
      ((isTopSet_iff B.1).mp B.2).1 (Fin.castSucc_lt_last i)
    exact lt_of_lt_of_eq h1 hlast
  ⟨⟨fun i => ⟨(B.1 i.castSucc).1, hlt i⟩, fun i j hEq =>
    Fin.castSucc_injective d (B.1.injective (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩,
   (isTopSet_iff _).mpr
     ⟨fun i j hij => ((isTopSet_iff B.1).mp B.2).1 (Fin.castSucc_lt_castSucc_iff.mpr hij),
      fun i => ((isTopSet_iff B.1).mp B.2).2 i.castSucc⟩⟩

/-- Coordinate value of `topSetInit`. -/
@[simp]
theorem topSetInit_val {m d : ℕ} (B : TopSet (m + 1) (d + 1))
    (hlast : (B.1 (Fin.last d)).1 = m) (i : Fin d) :
    ((topSetInit B hlast).1 i).1 = (B.1 i.castSucc).1 := by rfl

/-- Append `Fin.last m` to a top set `B' : TopSet m d` when `2 * d + 1 ≤ m`. -/
def topSetSnoc {m d : ℕ} (B' : TopSet m d) (hmd : 2 * d + 1 ≤ m) :
    TopSet (m + 1) (d + 1) :=
  let f : Fin (d + 1) → Fin (m + 1) := Fin.snoc (fun i => (B'.1 i).castSucc) (Fin.last m)
  have hmono : StrictMono f := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;>
      refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (not_lt.mpr (Fin.le_last _))
    · simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
      exact Fin.castSucc_lt_last _
    · simp only [f, Fin.snoc_castSucc]
      exact ((isTopSet_iff B'.1).mp B'.2).1 (Fin.castSucc_lt_castSucc_iff.mp hab)
  ⟨⟨f, hmono.injective⟩, (isTopSet_iff _).mpr ⟨hmono, fun i => by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa [f] using hmd
    · simpa [f] using ((isTopSet_iff B'.1).mp B'.2).2 i'⟩⟩

/-- Last coordinate of `topSetSnoc`. -/
@[simp]
theorem topSetSnoc_last {m d : ℕ} (B' : TopSet m d) (hmd : 2 * d + 1 ≤ m) :
    ((topSetSnoc B' hmd).1 (Fin.last d)).1 = m := by
  simp [topSetSnoc]

/-- Prefix coordinate of `topSetSnoc`. -/
@[simp]
theorem topSetSnoc_castSucc {m d : ℕ} (B' : TopSet m d) (hmd : 2 * d + 1 ≤ m) (i : Fin d) :
    ((topSetSnoc B' hmd).1 i.castSucc).1 = (B'.1 i).1 := by
  simp [topSetSnoc]

/-- Every top set `B : TopSet (m + 1) d` either avoids `m` or has `d = d' + 1` and ends at `m`. -/
private theorem topSet_lt_last_or_eq_last {m d : ℕ} (B : TopSet (m + 1) d) :
    (∀ i : Fin d, (B.1 i).1 < m) ∨
      ∃ (d' : ℕ) (h : d = d' + 1), ((h ▸ B).1 (Fin.last d')).1 = m := by
  cases d with
  | zero => exact Or.inl fun i => i.elim0
  | succ d' =>
    by_cases hlast : (B.1 (Fin.last d')).1 = m
    · exact Or.inr ⟨d', rfl, hlast⟩
    · refine Or.inl fun i => ?_
      have hle : (B.1 i).1 ≤ (B.1 (Fin.last d')).1 :=
        ((isTopSet_iff B.1).mp B.2).1.monotone (Fin.le_last i)
      have hlt : (B.1 (Fin.last d')).1 < m + 1 := (B.1 (Fin.last d')).2
      omega

/-- Helper embedding appending `u.castSucc` to `A' : Fin d ↪ Fin m`. -/
private def embSnoc {m d : ℕ} (A' : Fin d ↪ Fin m) (u : Fin m)
    (hu : u ∉ Finset.univ.image A') : Fin (d + 1) ↪ Fin (m + 1) :=
  ⟨Fin.snoc (fun i => (A' i).castSucc) u.castSucc, by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;>
      refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd (Finset.mem_image.mpr ⟨b', Finset.mem_univ _,
        Fin.castSucc_injective m hab.symm⟩) hu
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _,
        Fin.castSucc_injective m hab⟩) hu
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (A'.injective (Fin.castSucc_injective m hab))⟩

private theorem embSnoc_last {m d : ℕ} (A' : Fin d ↪ Fin m) (u : Fin m)
    (hu : u ∉ Finset.univ.image A') : embSnoc A' u hu (Fin.last d) = u.castSucc := by
  exact Fin.snoc_last (α := fun _ => Fin (m + 1)) u.castSucc (fun i => (A' i).castSucc)

private theorem embSnoc_castSucc {m d : ℕ} (A' : Fin d ↪ Fin m) (u : Fin m)
    (hu : u ∉ Finset.univ.image A') (i : Fin d) :
    embSnoc A' u hu i.castSucc = (A' i).castSucc := by
  exact Fin.snoc_castSucc (α := fun _ => Fin (m + 1)) u.castSucc (fun j => (A' j).castSucc) i

/-- Recursion Case 1: if `m ∉ B`, then `χ_B(x)` depends only on `Fin.init x`. -/
private theorem chiBasis_eq_of_lt_last {m d : ℕ} (B : TopSet (m + 1) d)
    (hB : ∀ i : Fin d, (B.1 i).1 < m) (x : BitString (m + 1)) :
    chiBasis B x = chiBasis (topSetRestrictLt B hB) (Fin.init x) := by
  unfold chiBasis
  let B' := topSetRestrictLt B hB
  let restr : ∀ A ∈ Finset.univ.filter (fun A : Fin d ↪ Fin (m + 1) => SeqLt A B.1),
      Fin d ↪ Fin m := fun A hA =>
    ⟨fun i => ⟨(A i).1, lt_trans ((Finset.mem_filter.mp hA).2.2 i) (hB i)⟩,
     fun i j hEq => A.injective (Fin.ext (by simpa using congrArg Fin.val hEq))⟩
  refine Finset.sum_bij restr ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hdisj, hlt⟩ := (Finset.mem_filter.mp hA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i j hEq
      have hval := congrArg Fin.val hEq
      change (A i).1 = (B.1 j).1 at hval
      exact hdisj i j (Fin.ext hval)
    · intro i
      exact hlt i
  · intro A₁ h₁ A₂ h₂ hEq
    ext i
    exact congrArg (fun f : Fin d ↪ Fin m => (f i).1) hEq
  · intro A' hA'
    obtain ⟨hdisj', hlt'⟩ := (Finset.mem_filter.mp hA').2
    refine ⟨A'.trans Fin.castSuccEmb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro i j hEq
      have hval := congrArg Fin.val hEq
      change (A' i).1 = (B'.1 j).1 at hval
      exact hdisj' i j (Fin.ext hval)
    · intro i
      exact hlt' i
    · ext i; rfl
  · intro A hA
    unfold chiPair
    refine Finset.prod_congr rfl fun i _ => ?_
    have hAi : (A i).1 < m := lt_trans ((Finset.mem_filter.mp hA).2.2 i) (hB i)
    have hBi : (B.1 i).1 < m := hB i
    have hxA : x (A i) = Fin.init x ⟨(A i).1, hAi⟩ := by
      simp [Fin.init, Fin.castSucc]
    have hxB : x (B.1 i) = Fin.init x ⟨(B.1 i).1, hBi⟩ := by
      simp [Fin.init, Fin.castSucc]
    rw [hxA, hxB]
    rfl

/-- Recursion Case 2: if `b_{d+1} = m`, then on `Slice (m + 1) r`,
`χ_B(x) = χ_{B'}(Fin.init x) * ((r - d) - (m + 1 - 2d) x_m)`. -/
private theorem chiBasis_eq_of_eq_last {m r d : ℕ} (B : TopSet (m + 1) (d + 1))
    (hlast : (B.1 (Fin.last d)).1 = m) (x : Slice (m + 1) r) :
    chiBasis B x.1 =
      chiBasis (topSetInit B hlast) (Fin.init x.1) *
        (((r : ℝ) - (d : ℝ)) - ((m + 1 : ℝ) - 2 * (d : ℝ)) * bitVal ℝ (x.1 (Fin.last m))) := by
  let B' := topSetInit B hlast
  have hB_lt : ∀ i : Fin d, (B.1 i.castSucc).1 < m := fun i =>
    lt_of_lt_of_eq (((isTopSet_iff B.1).mp B.2).1 (Fin.castSucc_lt_last i)) hlast
  let S_big := Finset.univ.filter fun A : Fin (d + 1) ↪ Fin (m + 1) => SeqLt A B.1
  let S_small := Finset.univ.filter fun A' : Fin d ↪ Fin m => SeqLt A' B'.1
  let avail (A' : Fin d ↪ Fin m) : Finset (Fin m) :=
    Finset.univ \ (Finset.univ.image A' ∪ Finset.univ.image B'.1)
  have hu_notA : ∀ {p : Σ _ : Fin d ↪ Fin m, Fin m}, p ∈ S_small.sigma avail →
      p.2 ∉ Finset.univ.image p.1 := by
    intro p hp
    have hu := (Finset.mem_sigma.mp hp).2
    simp only [avail, Finset.mem_sdiff, Finset.mem_union, not_or] at hu
    exact hu.2.1
  have hsplit : ∑ A ∈ S_big, chiPair A B.1 x.1 =
      ∑ A' ∈ S_small, chiPair A' B'.1 (Fin.init x.1) *
        ∑ u ∈ avail A', (bitVal ℝ (Fin.init x.1 u) - bitVal ℝ (x.1 (Fin.last m))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p hp => embSnoc p.1 p.2 (hu_notA hp)) ?_ ?_ ?_ ?_
    · rintro ⟨A', u⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      obtain ⟨hdisj', hlt'⟩ := (Finset.mem_filter.mp hp'.1).2
      have hu := hp'.2
      simp only [avail, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;>
          refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hEq
        · rw [embSnoc_last] at hEq
          have hval := congrArg Fin.val hEq
          rw [Fin.val_castSucc, hlast] at hval
          exact absurd hval (ne_of_lt u.2)
        · rw [embSnoc_last] at hEq
          have hval := congrArg Fin.val hEq.symm
          change (B'.1 j').1 = u.1 at hval
          exact hu.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, Fin.ext hval⟩)
        · rw [embSnoc_castSucc] at hEq
          have hval := congrArg Fin.val hEq
          rw [Fin.val_castSucc, hlast] at hval
          exact absurd hval (ne_of_lt (A' i').2)
        · rw [embSnoc_castSucc] at hEq
          have hval := congrArg Fin.val hEq
          change (A' i').1 = (B'.1 j').1 at hval
          exact hdisj' i' j' (Fin.ext hval)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [embSnoc_last, Fin.lt_def, Fin.val_castSucc, hlast]
          exact u.2
        · rw [embSnoc_castSucc, Fin.lt_def, Fin.val_castSucc]
          exact hlt' i'
    · rintro ⟨A₁, u₁⟩ h₁ ⟨A₂, u₂⟩ h₂ hEq
      have hA : A₁ = A₂ := by
        ext i
        have hi := congrArg (fun f : Fin (d + 1) ↪ Fin (m + 1) => f i.castSucc) hEq
        rw [embSnoc_castSucc, embSnoc_castSucc] at hi
        exact congrArg Fin.val (Fin.castSucc_injective m hi)
      have hu : u₁ = u₂ := by
        have hl := congrArg (fun f : Fin (d + 1) ↪ Fin (m + 1) => f (Fin.last d)) hEq
        rw [embSnoc_last, embSnoc_last] at hl
        exact Fin.castSucc_injective m hl
      subst hA; subst hu; rfl
    · intro A hA
      obtain ⟨hdisj, hlt⟩ := (Finset.mem_filter.mp hA).2
      have hAi_lt : ∀ i : Fin d, (A i.castSucc).1 < m := fun i =>
        lt_trans (hlt i.castSucc) (hB_lt i)
      have hAlast_lt : (A (Fin.last d)).1 < m := lt_of_lt_of_eq (hlt (Fin.last d)) hlast
      let A' : Fin d ↪ Fin m :=
        ⟨fun i => ⟨(A i.castSucc).1, hAi_lt i⟩, fun i j hEq =>
          Fin.castSucc_injective d (A.injective (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩
      let u : Fin m := ⟨(A (Fin.last d)).1, hAlast_lt⟩
      refine ⟨⟨A', u⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i j hEq
          have hval := congrArg Fin.val hEq
          change (A i.castSucc).1 = (B.1 j.castSucc).1 at hval
          exact hdisj i.castSucc j.castSucc (Fin.ext hval)
        · intro i
          exact hlt i.castSucc
      · simp only [avail, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, not_or, not_exists]
        refine ⟨fun i hEq => ?_, fun j hEq => ?_⟩
        · have hval := congrArg Fin.val hEq
          change (A i.castSucc).1 = (A (Fin.last d)).1 at hval
          exact Fin.castSucc_ne_last i (A.injective (Fin.ext hval))
        · have hval := congrArg Fin.val hEq.symm
          change (A (Fin.last d)).1 = (B.1 j.castSucc).1 at hval
          exact hdisj (Fin.last d) j.castSucc (Fin.ext hval)
      · ext i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [embSnoc_last]; rfl
        · rw [embSnoc_castSucc]; rfl
    · rintro ⟨A', u⟩ hp
      unfold chiPair
      rw [Fin.prod_univ_castSucc, embSnoc_last]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [embSnoc_castSucc]
        have hBi : B.1 i.castSucc = (B'.1 i).castSucc := Fin.ext rfl
        rw [hBi]
        rfl
      · have hBl : B.1 (Fin.last d) = Fin.last m := Fin.ext hlast
        rw [hBl]
        rfl
  rw [chiBasis, hsplit, chiBasis, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A' hA' => ?_
  by_cases hzero : chiPair A' B'.1 (Fin.init x.1) = 0
  · simp [B', hzero]
  · congr 1
    have hdisj' : ∀ i j, A' i ≠ B'.1 j := (Finset.mem_filter.mp hA').2.1
    have hpair_sum : ∀ i : Fin d,
        bitVal ℝ (Fin.init x.1 (A' i)) + bitVal ℝ (Fin.init x.1 (B'.1 i)) = 1 := by
      intro i
      have hne : bitVal ℝ (Fin.init x.1 (A' i)) - bitVal ℝ (Fin.init x.1 (B'.1 i)) ≠ 0 := by
        intro h0
        apply hzero
        unfold chiPair
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      cases h1 : Fin.init x.1 (A' i) <;> cases h2 : Fin.init x.1 (B'.1 i) <;> simp_all
    let U : Finset (Fin m) := Finset.univ.image A' ∪ Finset.univ.image B'.1
    have hdjU : Disjoint (Finset.univ.image A') (Finset.univ.image B'.1) := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hu₂
      exact hdisj' i j hEq.symm
    have hcardU : U.card = 2 * d := by
      rw [Finset.card_union_of_disjoint hdjU, Finset.card_image_of_injective _ A'.injective,
        Finset.card_image_of_injective _ B'.1.injective, Finset.card_univ, Fintype.card_fin]
      omega
    have h2d_le : 2 * d ≤ m := two_mul_le_of_topSet B'
    have hsumU : ∑ u ∈ U, bitVal ℝ (Fin.init x.1 u) = (d : ℝ) := by
      rw [Finset.sum_union hdjU, Finset.sum_image (fun a _ b _ h => A'.injective h),
        Finset.sum_image (fun a _ b _ h => B'.1.injective h), ← Finset.sum_add_distrib]
      simp [hpair_sum]
    have hsum_all : ∑ u : Fin m, bitVal ℝ (Fin.init x.1 u) =
        (r : ℝ) - bitVal ℝ (x.1 (Fin.last m)) := by
      have hwt : ∑ u : Fin (m + 1), bitVal ℝ (x.1 u) = (r : ℝ) := by
        have hx := x.2
        rw [weight_eq_sum_toNat] at hx
        have hcast : ((∑ u : Fin (m + 1), (x.1 u).toNat : ℕ) : ℝ) = (r : ℝ) := by
          exact_mod_cast hx
        rw [← hcast, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases x.1 i <;> simp
      rw [Fin.sum_univ_castSucc] at hwt
      have hinit : ∑ u : Fin m, bitVal ℝ (Fin.init x.1 u) =
          ∑ u : Fin m, bitVal ℝ (x.1 u.castSucc) := rfl
      linarith
    have hsum_avail : ∑ u ∈ avail A', bitVal ℝ (Fin.init x.1 u) =
        (r : ℝ) - bitVal ℝ (x.1 (Fin.last m)) - (d : ℝ) := by
      have hadd := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ) (Finset.subset_univ U)
        (f := fun u : Fin m => bitVal ℝ (Fin.init x.1 u))
      change ∑ u ∈ avail A', bitVal ℝ (Fin.init x.1 u) +
        ∑ u ∈ U, bitVal ℝ (Fin.init x.1 u) = ∑ u : Fin m, bitVal ℝ (Fin.init x.1 u) at hadd
      linarith
    have hcard_avail : (avail A').card = m - 2 * d := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
        Fintype.card_fin, hcardU]
    rw [Finset.sum_sub_distrib, hsum_avail, Finset.sum_const, nsmul_eq_mul, hcard_avail,
      Nat.cast_sub h2d_le, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-! ### Exact orthogonality and `L²` norm formula by induction on `n` -/

/-- The top-set factor `∏_{i=0}^{d-1} (B_i + 1 - 2i)(B_i - 2i)` appearing in Filmus's norm
formula. -/
noncomputable def topSetFactor {n d : ℕ} (B : TopSet n d) : ℝ :=
  ∏ i : Fin d, (((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)

theorem topSetFactor_pos {n d : ℕ} (B : TopSet n d) : 0 < topSetFactor B := by
  unfold topSetFactor
  refine Finset.prod_pos fun i _ => ?_
  have hge := ((isTopSet_iff B.1).mp B.2).2 i
  have h1 : 0 < (B.1 i).1 + 1 - 2 * i.1 := by omega
  have h2 : 0 < (B.1 i).1 - 2 * i.1 := by omega
  positivity

private theorem topSetFactor_restrictLt {m d : ℕ} (B : TopSet (m + 1) d)
    (hB : ∀ i : Fin d, (B.1 i).1 < m) :
    topSetFactor (topSetRestrictLt B hB) = topSetFactor B :=
  rfl

private theorem topSetFactor_init {m d : ℕ} (B : TopSet (m + 1) (d + 1))
    (hlast : (B.1 (Fin.last d)).1 = m) :
    topSetFactor B =
      topSetFactor (topSetInit B hlast) * (((m + 1 - 2 * d : ℕ) : ℝ) * ((m - 2 * d : ℕ) : ℝ)) := by
  unfold topSetFactor
  rw [Fin.prod_univ_castSucc]
  congr 1
  simp [hlast]

/-- Unnormalized binomial factor `C(n - 2d, r - d)` (zero if `r < d`). -/
def sliceBinomWeight (n r d : ℕ) : ℕ :=
  if d ≤ r then (n - 2 * d).choose (r - d) else 0

/-- Upper bound `sliceBinomWeight n r d ≤ n.choose r` for `r ≤ n`. -/
theorem sliceBinomWeight_le_choose (n r d : ℕ) (hr : r ≤ n) :
    sliceBinomWeight n r d ≤ n.choose r := by
  unfold sliceBinomWeight
  split_ifs with hdr
  · by_cases h2d : 2 * d ≤ n
    · have hgen : ∀ k a b, a ≤ b → k ≤ a → 2 * k ≤ b →
          (b - 2 * k).choose (a - k) ≤ b.choose a := by
        intro k
        induction k with
        | zero => intro a b _ _ _; simp
        | succ k ih =>
          intro a b hab hka h2k
          have hstep : (b - 2 * (k + 1)).choose (a - (k + 1)) ≤ (b - 2 * k).choose (a - k) := by
            have hb2 : b - 2 * k = (b - 2 * (k + 1)) + 1 + 1 := by omega
            have ha1 : a - k = (a - (k + 1)) + 1 := by omega
            rw [hb2, ha1, Nat.choose_succ_succ, Nat.choose_succ_succ]
            omega
          exact hstep.trans (ih a b hab (by omega) (by omega))
      exact hgen d r n hr hdr h2d
    · have hz : n - 2 * d = 0 := by omega
      rw [hz]
      by_cases hrd : r = d
      · subst hrd
        simp only [Nat.sub_self, Nat.choose_zero_right]
        exact Nat.choose_pos hr
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Conditioning a sum over `Slice (m + 1) r` on the last bit `x (Fin.last m)`. -/
private theorem sum_slice_succ {m r : ℕ} (F : BitString (m + 1) → ℝ) :
    ∑ x : Slice (m + 1) r, F x.1 =
      (∑ y : Slice m r, F (Fin.snoc y.1 false)) +
        (if 0 < r then ∑ y : Slice m (r - 1), F (Fin.snoc y.1 true) else 0) := by
  classical
  have hpart : ∑ x : Slice (m + 1) r, F x.1 =
      (∑ x ∈ Finset.univ.filter (fun x : Slice (m + 1) r => x.1 (Fin.last m) = false), F x.1) +
      (∑ x ∈ Finset.univ.filter (fun x : Slice (m + 1) r => x.1 (Fin.last m) = true), F x.1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Slice (m + 1) r => x.1 (Fin.last m) = false)]
    congr 1
    refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  rw [hpart]
  congr 1
  · symm
    refine Finset.sum_bij (fun y _ => ⟨Fin.snoc y.1 false, by
        rw [weight_eq_sum_toNat, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.toNat_false, add_zero]
        rw [← weight_eq_sum_toNat, y.2]⟩)
      (fun y _ => by simp)
      (fun y₁ _ y₂ _ hEq => Subtype.ext (funext fun i => by
        have := congrFun (congrArg Subtype.val hEq) i.castSucc
        simpa using this))
      (fun x hx => by
        have hlast : x.1 (Fin.last m) = false := (Finset.mem_filter.mp hx).2
        have hwt : weight (Fin.init x.1) = r := by
          have := x.2
          rw [weight_eq_sum_toNat, Fin.sum_univ_castSucc, hlast] at this
          simpa [weight_eq_sum_toNat, Fin.init] using this
        refine ⟨⟨Fin.init x.1, hwt⟩, Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [hlast]
        · simp [Fin.init])
      (fun _ _ => rfl)
  · split_ifs with hr
    · symm
      refine Finset.sum_bij (fun y _ => ⟨Fin.snoc y.1 true, by
          rw [weight_eq_sum_toNat, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.toNat_true]
          rw [← weight_eq_sum_toNat, y.2]
          omega⟩)
        (fun y _ => by simp)
        (fun y₁ _ y₂ _ hEq => Subtype.ext (funext fun i => by
          have := congrFun (congrArg Subtype.val hEq) i.castSucc
          simpa using this))
        (fun x hx => by
          have hlast : x.1 (Fin.last m) = true := (Finset.mem_filter.mp hx).2
          have hwt : weight (Fin.init x.1) = r - 1 := by
            have := x.2
            rw [weight_eq_sum_toNat, Fin.sum_univ_castSucc, hlast] at this
            simp only [Bool.toNat_true] at this
            rw [weight_eq_sum_toNat]
            have : ∑ i : Fin m, (Fin.init x.1 i).toNat = ∑ i : Fin m, (x.1 i.castSucc).toNat :=
              rfl
            omega
          refine ⟨⟨Fin.init x.1, hwt⟩, Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [hlast]
          · simp [Fin.init])
        (fun _ _ => rfl)
    · have hr0 : r = 0 := by omega
      subst hr0
      refine Finset.sum_eq_zero fun x hx => ?_
      have hlast : x.1 (Fin.last m) = true := (Finset.mem_filter.mp hx).2
      have hwt := x.2
      rw [weight_eq_sum_toNat, Fin.sum_univ_castSucc, hlast] at hwt
      simp only [Bool.toNat_true] at hwt
      omega

/-- Fundamental binomial identity `k * C(N, k) = (N + 1 - k) * C(N, k - 1)` in `ℝ`. -/
private theorem choose_mul_eq_choose_pred (N k : ℕ) :
    (k : ℝ) * (N.choose k : ℝ) =
      if 0 < k then ((N + 1 - k : ℝ) * (N.choose (k - 1) : ℝ)) else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk : k ≤ N
    · have hnat := Nat.choose_succ_right_eq N k
      have hcast : ((N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
          (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hk] at hcast
      push_cast at hcast ⊢
      linarith
    · have h1 : N.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : N.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]

/-- Key arithmetic identity for Case A (neither top set contains `m`). -/
private theorem sliceBinomWeight_caseA (m r d : ℕ) (hmd : 2 * d ≤ m) :
    (sliceBinomWeight m r d : ℝ) +
      (if 0 < r then (sliceBinomWeight m (r - 1) d : ℝ) else 0) =
    (sliceBinomWeight (m + 1) r d : ℝ) := by
  unfold sliceBinomWeight
  have hsub : m + 1 - 2 * d = (m - 2 * d) + 1 := by omega
  by_cases hdr : d ≤ r
  · by_cases hlt : d < r
    · have hr0 : 0 < r := by omega
      have hdr1 : d ≤ r - 1 := by omega
      have hsub2 : r - d = (r - 1 - d) + 1 := by omega
      simp only [hdr, hr0, hdr1, ↓reduceIte, hsub, hsub2, Nat.choose_succ_succ]
      push_cast
      ring
    · have heq : d = r := by omega
      subst heq
      by_cases hd0 : 0 < d
      · have hnot : ¬ d ≤ d - 1 := by omega
        simp [hd0, hnot]
      · have : d = 0 := by omega
        subst this
        simp
  · by_cases hr0 : 0 < r
    · have hnot : ¬ d ≤ r - 1 := by omega
      simp [hdr, hr0, hnot]
    · simp [hdr, hr0]

/-- Key arithmetic identity for Case B (both top sets equal and contain `m`). -/
private theorem sliceBinomWeight_caseB (m r d : ℕ) (hmd : 2 * d + 1 ≤ m) :
    ((r : ℝ) - (d : ℝ)) ^ 2 * (sliceBinomWeight m r d : ℝ) +
      (if 0 < r then
        ((m + 1 : ℝ) - (r : ℝ) - (d : ℝ)) ^ 2 * (sliceBinomWeight m (r - 1) d : ℝ)
      else 0) =
    (((m + 1 - 2 * d : ℕ) : ℝ) * ((m - 2 * d : ℕ) : ℝ)) *
      (sliceBinomWeight (m + 1) r (d + 1) : ℝ) := by
  unfold sliceBinomWeight
  have h2d : 2 * d ≤ m := by omega
  set N := m - 2 * d with hN_def
  have hN : 1 ≤ N := by omega
  have hmN : (m : ℝ) - 2 * (d : ℝ) = (N : ℝ) := by
    have := Nat.cast_sub (R := ℝ) h2d
    push_cast at this
    linarith
  have hN1 : m + 1 - 2 * (d + 1) = N - 1 := by omega
  have hm1_cast : ((m + 1 - 2 * d : ℕ) : ℝ) = (N : ℝ) + 1 := by
    have : m + 1 - 2 * d = N + 1 := by omega
    rw [this]; push_cast; ring
  by_cases hd1 : d + 1 ≤ r
  · have hdr : d ≤ r := by omega
    have hr0 : 0 < r := by omega
    have hdr1 : d ≤ r - 1 := by omega
    set k := r - d
    have hk_pos : 0 < k := by omega
    have hk1 : r - 1 - d = k - 1 := by omega
    have hk2 : r - (d + 1) = k - 1 := by omega
    have hr_sub_d : (r : ℝ) - (d : ℝ) = (k : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hdr
      linarith
    have hm1_sub : (m + 1 : ℝ) - (r : ℝ) - (d : ℝ) = (N : ℝ) + 1 - (k : ℝ) := by
      linarith
    simp only [hdr, hr0, hdr1, hd1, ↓reduceIte, hk1, hk2, hN1, hm1_cast]
    rw [hr_sub_d, hm1_sub]
    have hrel := choose_mul_eq_choose_pred N k
    simp only [hk_pos, ↓reduceIte] at hrel
    have hrel2 : ((N : ℝ) + 1 - (k : ℝ)) * (N.choose (k - 1) : ℝ) =
        (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by
      cases hNz : N with
      | zero => omega
      | succ N' =>
        simp only [Nat.add_sub_cancel]
        by_cases hkn : k - 1 ≤ N'
        · have hsub_cast : ((N' + 1 - (k - 1) : ℕ) : ℝ) = (N' : ℝ) + 1 + 1 - (k : ℝ) := by
            have hle : k - 1 ≤ N' + 1 := by omega
            rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ k)]
            push_cast; ring
          have hnat' : (N' + 1).choose (k - 1) * (N' + 1 - (k - 1)) =
              (N' + 1) * N'.choose (k - 1) := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ N' + 1)
            have h2 := Nat.choose_mul_factorial_mul_factorial hkn
            have hsub1 : N' + 1 - (k - 1) = (N' - (k - 1)) + 1 := by omega
            rw [hsub1, Nat.factorial_succ] at h1
            have hfac : (N' + 1).factorial = (N' + 1) * N'.factorial := Nat.factorial_succ N'
            rw [hfac, ← h2] at h1
            have hpos : 0 < (k - 1).factorial * (N' - (k - 1)).factorial := by positivity
            have hmul : (N' + 1).choose (k - 1) * (N' - (k - 1) + 1) *
                ((k - 1).factorial * (N' - (k - 1)).factorial) =
                (N' + 1) * N'.choose (k - 1) *
                ((k - 1).factorial * (N' - (k - 1)).factorial) := by
              calc (N' + 1).choose (k - 1) * (N' - (k - 1) + 1) *
                    ((k - 1).factorial * (N' - (k - 1)).factorial)
                  = (N' + 1).choose (k - 1) * (k - 1).factorial *
                    ((N' - (k - 1) + 1) * (N' - (k - 1)).factorial) := by ring
                _ = (N' + 1) * (N'.choose (k - 1) * (k - 1).factorial *
                    (N' - (k - 1)).factorial) := h1
                _ = (N' + 1) * N'.choose (k - 1) *
                    ((k - 1).factorial * (N' - (k - 1)).factorial) := by ring
            rw [hsub1]
            exact Nat.eq_of_mul_eq_mul_right hpos hmul
          have hcast : ((N' + 1).choose (k - 1) : ℝ) * ((N' + 1 - (k - 1) : ℕ) : ℝ) =
              ((N' + 1 : ℕ) : ℝ) * (N'.choose (k - 1) : ℝ) := by exact_mod_cast hnat'
          rw [hsub_cast] at hcast
          push_cast at hcast ⊢
          linarith
        · by_cases heq : k - 1 = N' + 1
          · have h1 : N'.choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have hk_eq : (k : ℝ) = (N' : ℝ) + 2 := by
              have : k = N' + 2 := by omega
              rw [this]; push_cast; ring
            rw [h1, hk_eq]
            push_cast; ring
          · have h1 : (N' + 1).choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h2 : N'.choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h1, h2]
    calc (k : ℝ) ^ 2 * (N.choose k : ℝ) + ((N : ℝ) + 1 - (k : ℝ)) ^ 2 * (N.choose (k - 1) : ℝ)
        = (k : ℝ) * ((k : ℝ) * (N.choose k : ℝ)) +
            ((N : ℝ) + 1 - (k : ℝ)) ^ 2 * (N.choose (k - 1) : ℝ) := by ring
      _ = (k : ℝ) * (((N : ℝ) + 1 - (k : ℝ)) * (N.choose (k - 1) : ℝ)) +
            ((N : ℝ) + 1 - (k : ℝ)) ^ 2 * (N.choose (k - 1) : ℝ) := by rw [hrel]
      _ = ((N : ℝ) + 1) * (((N : ℝ) + 1 - (k : ℝ)) * (N.choose (k - 1) : ℝ)) := by ring
      _ = ((N : ℝ) + 1) * ((N : ℝ) * ((N - 1).choose (k - 1) : ℝ)) := by rw [hrel2]
      _ = ((N : ℝ) + 1) * (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by ring
  · by_cases hdr : d ≤ r
    · have heq : d = r := by omega
      subst heq
      by_cases hd0 : 0 < d
      · have hnot : ¬ d ≤ d - 1 := by omega
        simp [hd1, hd0, hnot]
      · have : d = 0 := by omega
        subst this
        simp
    · by_cases hr0 : 0 < r
      · have hnot : ¬ d ≤ r - 1 := by omega
        simp [hd1, hdr, hr0, hnot]
      · simp [hd1, hdr, hr0]

/-- Key arithmetic identity for Case C (one top set avoids `m` and the other equals it plus `m`). -/
private theorem sliceBinomWeight_caseC (m r d : ℕ) (hmd : 2 * d ≤ m) :
    ((r : ℝ) - (d : ℝ)) * (sliceBinomWeight m r d : ℝ) -
      (if 0 < r then
        ((m + 1 : ℝ) - (r : ℝ) - (d : ℝ)) * (sliceBinomWeight m (r - 1) d : ℝ)
      else 0) = 0 := by
  unfold sliceBinomWeight
  set N := m - 2 * d
  have hmN : (m : ℝ) - 2 * (d : ℝ) = (N : ℝ) := by
    have := Nat.cast_sub (R := ℝ) hmd
    push_cast at this
    linarith
  by_cases hd1 : d + 1 ≤ r
  · have hdr : d ≤ r := by omega
    have hr0 : 0 < r := by omega
    have hdr1 : d ≤ r - 1 := by omega
    set k := r - d
    have hk_pos : 0 < k := by omega
    have hk1 : r - 1 - d = k - 1 := by omega
    have hr_sub_d : (r : ℝ) - (d : ℝ) = (k : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hdr
      linarith
    have hm1_sub : (m + 1 : ℝ) - (r : ℝ) - (d : ℝ) = (N : ℝ) + 1 - (k : ℝ) := by
      linarith
    simp only [hdr, hr0, hdr1, ↓reduceIte, hk1]
    rw [hr_sub_d, hm1_sub]
    have hrel := choose_mul_eq_choose_pred N k
    simp only [hk_pos, ↓reduceIte] at hrel
    linarith
  · by_cases hdr : d ≤ r
    · have heq : d = r := by omega
      subst heq
      by_cases hd0 : 0 < d
      · have hnot : ¬ d ≤ d - 1 := by omega
        simp [hd0, hnot]
      · have : d = 0 := by omega
        subst this
        simp
    · by_cases hr0 : 0 < r
      · have hnot : ¬ d ≤ r - 1 := by omega
        simp [hdr, hr0, hnot]
      · simp [hdr, hr0]

/-- **Master unnormalized orthogonality and norm identity** over `Slice n r`, proved by induction
on `n` for all `r`, `d₁`, `d₂`, `B₁`, `B₂` simultaneously. -/
private theorem sum_chiBasis_mul_chiBasis_ind (n : ℕ) :
    (∀ (r d₁ d₂ : ℕ) (B₁ : TopSet n d₁) (B₂ : TopSet n d₂),
      (⟨d₁, B₁⟩ : Σ d, TopSet n d) ≠ ⟨d₂, B₂⟩ →
      ∑ x : Slice n r, chiBasis B₁ x.1 * chiBasis B₂ x.1 = 0) ∧
    (∀ (r d : ℕ) (B : TopSet n d),
      ∑ x : Slice n r, chiBasis B x.1 * chiBasis B x.1 =
        topSetFactor B * (sliceBinomWeight n r d : ℝ)) := by
  induction n with
  | zero =>
    constructor
    · intro r d₁ d₂ B₁ B₂ hne
      have hd₁ : d₁ = 0 := by have := two_mul_le_of_topSet B₁; omega
      have hd₂ : d₂ = 0 := by have := two_mul_le_of_topSet B₂; omega
      subst hd₁; subst hd₂
      exfalso
      apply hne
      congr 1
      ext i
      exact i.elim0
    · intro r d B
      have hd : d = 0 := by have := two_mul_le_of_topSet B; omega
      subst hd
      have hchi : ∀ x : Slice 0 r, chiBasis B x.1 = 1 := fun x => chiBasis_zero B x.1
      simp only [hchi, mul_one, Finset.sum_const, Finset.card_univ, card_slice, nsmul_eq_mul,
        topSetFactor, Fin.prod_univ_zero, one_mul, sliceBinomWeight, Nat.zero_le, ↓reduceIte,
        Nat.sub_zero, mul_zero]
  | succ m ih =>
    obtain ⟨ih_orth, ih_norm⟩ := ih
    have hcaseC : ∀ (r d₁ d₂' : ℕ) (B₁ : TopSet (m + 1) d₁) (B₂ : TopSet (m + 1) (d₂' + 1))
        (hB₁ : ∀ i, (B₁.1 i).1 < m) (hB₂ : (B₂.1 (Fin.last d₂')).1 = m),
        ∑ x : Slice (m + 1) r, chiBasis B₁ x.1 * chiBasis B₂ x.1 = 0 := by
      intro r d₁ d₂' B₁ B₂ hB₁ hB₂
      let B₁' := topSetRestrictLt B₁ hB₁
      let B₂' := topSetInit B₂ hB₂
      have hterm : ∀ x : Slice (m + 1) r,
          chiBasis B₁ x.1 * chiBasis B₂ x.1 =
            chiBasis B₁' (Fin.init x.1) * chiBasis B₂' (Fin.init x.1) *
              (((r : ℝ) - (d₂' : ℝ)) -
                ((m + 1 : ℝ) - 2 * (d₂' : ℝ)) * bitVal ℝ (x.1 (Fin.last m))) := by
        intro x
        rw [chiBasis_eq_of_lt_last B₁ hB₁ x.1, chiBasis_eq_of_eq_last B₂ hB₂ x]
        ring
      simp_rw [hterm]
      rw [sum_slice_succ (F := fun z =>
        chiBasis B₁' (Fin.init z) * chiBasis B₂' (Fin.init z) *
          (((r : ℝ) - (d₂' : ℝ)) - ((m + 1 : ℝ) - 2 * (d₂' : ℝ)) * bitVal ℝ (z (Fin.last m))))]
      simp only [Fin.init_snoc, Fin.snoc_last, bitVal_false, bitVal_true, mul_zero, sub_zero,
        mul_one, ← Finset.sum_mul]
      by_cases heq : (⟨d₁, B₁'⟩ : Σ d, TopSet m d) = ⟨d₂', B₂'⟩
      · obtain ⟨hd_eq, hB_eq⟩ := Sigma.mk.inj_iff.mp heq
        subst hd_eq
        simp only [heq_eq_eq] at hB_eq
        rw [← hB_eq]
        rw [ih_norm r d₁ B₁']
        have h2d : 2 * d₁ ≤ m := two_mul_le_of_topSet B₁'
        have hC := sliceBinomWeight_caseC m r d₁ h2d
        split_ifs with hr
        · rw [ih_norm (r - 1) d₁ B₁']
          simp only [hr, ↓reduceIte] at hC
          have : topSetFactor B₁' * (sliceBinomWeight m r d₁ : ℝ) * ((r : ℝ) - (d₁ : ℝ)) +
              topSetFactor B₁' * (sliceBinomWeight m (r - 1) d₁ : ℝ) *
                ((r : ℝ) - (d₁ : ℝ) - ((m + 1 : ℝ) - 2 * (d₁ : ℝ))) =
              topSetFactor B₁' * (((r : ℝ) - (d₁ : ℝ)) * (sliceBinomWeight m r d₁ : ℝ) -
                ((m + 1 : ℝ) - (r : ℝ) - (d₁ : ℝ)) * (sliceBinomWeight m (r - 1) d₁ : ℝ)) := by
            ring
          rw [this, hC, mul_zero]
        · simp only [hr, ↓reduceIte, sub_zero] at hC
          have : topSetFactor B₁' * (sliceBinomWeight m r d₁ : ℝ) * ((r : ℝ) - (d₁ : ℝ)) + 0 =
              topSetFactor B₁' * (((r : ℝ) - (d₁ : ℝ)) * (sliceBinomWeight m r d₁ : ℝ)) := by ring
          rw [this, hC, mul_zero]
      · rw [ih_orth r d₁ d₂' B₁' B₂' heq, zero_mul, zero_add]
        split_ifs with hr
        · rw [ih_orth (r - 1) d₁ d₂' B₁' B₂' heq, zero_mul]
        · rfl
    constructor
    · intro r d₁ d₂ B₁ B₂ hne
      rcases topSet_lt_last_or_eq_last B₁ with hB₁ | ⟨d₁', rfl, hB₁⟩ <;>
        rcases topSet_lt_last_or_eq_last B₂ with hB₂ | ⟨d₂', rfl, hB₂⟩
      · let B₁' := topSetRestrictLt B₁ hB₁
        let B₂' := topSetRestrictLt B₂ hB₂
        have hne' : (⟨d₁, B₁'⟩ : Σ d, TopSet m d) ≠ ⟨d₂, B₂'⟩ := by
          intro hEq
          apply hne
          obtain ⟨hd_eq, hB_eq⟩ := Sigma.mk.inj_iff.mp hEq
          subst hd_eq
          simp only [heq_eq_eq] at hB_eq
          congr 1
          ext i
          exact congrArg (fun T : TopSet m d₁ => (T.1 i).1) hB_eq
        simp_rw [chiBasis_eq_of_lt_last B₁ hB₁, chiBasis_eq_of_lt_last B₂ hB₂]
        rw [sum_slice_succ (F := fun z => chiBasis B₁' (Fin.init z) * chiBasis B₂' (Fin.init z))]
        simp only [Fin.init_snoc]
        rw [ih_orth r d₁ d₂ B₁' B₂' hne', zero_add]
        split_ifs with hr
        · exact ih_orth (r - 1) d₁ d₂ B₁' B₂' hne'
        · rfl
      · exact hcaseC r d₁ d₂' B₁ B₂ hB₁ hB₂
      · simp_rw [mul_comm (chiBasis B₁ _)]
        exact hcaseC r d₂ d₁' B₂ B₁ hB₂ hB₁
      · let B₁' := topSetInit B₁ hB₁
        let B₂' := topSetInit B₂ hB₂
        have hne' : (⟨d₁', B₁'⟩ : Σ d, TopSet m d) ≠ ⟨d₂', B₂'⟩ := by
          intro hEq
          apply hne
          obtain ⟨hd_eq, hB_eq⟩ := Sigma.mk.inj_iff.mp hEq
          subst hd_eq
          simp only [heq_eq_eq] at hB_eq
          congr 1
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · rw [hB₁, hB₂]
          · exact congrArg (fun T : TopSet m d₁' => (T.1 i').1) hB_eq
        have hterm : ∀ x : Slice (m + 1) r,
            chiBasis B₁ x.1 * chiBasis B₂ x.1 =
              chiBasis B₁' (Fin.init x.1) * chiBasis B₂' (Fin.init x.1) *
                ((((r : ℝ) - (d₁' : ℝ)) -
                  ((m + 1 : ℝ) - 2 * (d₁' : ℝ)) * bitVal ℝ (x.1 (Fin.last m))) *
                 (((r : ℝ) - (d₂' : ℝ)) -
                  ((m + 1 : ℝ) - 2 * (d₂' : ℝ)) * bitVal ℝ (x.1 (Fin.last m)))) := by
          intro x
          rw [chiBasis_eq_of_eq_last B₁ hB₁ x, chiBasis_eq_of_eq_last B₂ hB₂ x]
          ring
        simp_rw [hterm]
        rw [sum_slice_succ (F := fun z =>
          chiBasis B₁' (Fin.init z) * chiBasis B₂' (Fin.init z) *
            ((((r : ℝ) - (d₁' : ℝ)) -
              ((m + 1 : ℝ) - 2 * (d₁' : ℝ)) * bitVal ℝ (z (Fin.last m))) *
             (((r : ℝ) - (d₂' : ℝ)) -
              ((m + 1 : ℝ) - 2 * (d₂' : ℝ)) * bitVal ℝ (z (Fin.last m)))))]
        simp only [Fin.init_snoc, Fin.snoc_last, ← Finset.sum_mul]
        rw [ih_orth r d₁' d₂' B₁' B₂' hne', zero_mul, zero_add]
        split_ifs with hr
        · rw [ih_orth (r - 1) d₁' d₂' B₁' B₂' hne', zero_mul]
        · rfl
    · intro r d B
      rcases topSet_lt_last_or_eq_last B with hB | ⟨d', rfl, hB⟩
      · let B' := topSetRestrictLt B hB
        simp_rw [chiBasis_eq_of_lt_last B hB]
        rw [sum_slice_succ (F := fun z => chiBasis B' (Fin.init z) * chiBasis B' (Fin.init z))]
        simp only [Fin.init_snoc]
        rw [ih_norm r d B', topSetFactor_restrictLt B hB]
        have hA := sliceBinomWeight_caseA m r d (two_mul_le_of_topSet B')
        split_ifs with hr
        · rw [ih_norm (r - 1) d B', topSetFactor_restrictLt B hB, ← mul_add]
          simp only [hr, ↓reduceIte] at hA
          rw [hA]
        · simp only [hr, ↓reduceIte, add_zero] at hA
          rw [add_zero, hA]
      · let B' := topSetInit B hB
        have hterm : ∀ x : Slice (m + 1) r,
            chiBasis B x.1 * chiBasis B x.1 =
              chiBasis B' (Fin.init x.1) * chiBasis B' (Fin.init x.1) *
                (((r : ℝ) - (d' : ℝ)) -
                  ((m + 1 : ℝ) - 2 * (d' : ℝ)) * bitVal ℝ (x.1 (Fin.last m))) ^ 2 := by
          intro x
          rw [chiBasis_eq_of_eq_last B hB x]
          ring
        simp_rw [hterm]
        rw [sum_slice_succ (F := fun z =>
          chiBasis B' (Fin.init z) * chiBasis B' (Fin.init z) *
            (((r : ℝ) - (d' : ℝ)) -
              ((m + 1 : ℝ) - 2 * (d' : ℝ)) * bitVal ℝ (z (Fin.last m))) ^ 2)]
        simp only [Fin.init_snoc, Fin.snoc_last, bitVal_false, bitVal_true, mul_zero, sub_zero,
          mul_one, ← Finset.sum_mul]
        have hmd : 2 * d' + 1 ≤ m := by
          have := ((isTopSet_iff B.1).mp B.2).2 (Fin.last d')
          simpa [hB] using this
        have hB_id := sliceBinomWeight_caseB m r d' hmd
        rw [ih_norm r d' B', topSetFactor_init B hB]
        split_ifs with hr
        · rw [ih_norm (r - 1) d' B']
          simp only [hr, ↓reduceIte] at hB_id
          have hsq : ((r : ℝ) - (d' : ℝ) - ((m + 1 : ℝ) - 2 * (d' : ℝ))) ^ 2 =
              ((m + 1 : ℝ) - (r : ℝ) - (d' : ℝ)) ^ 2 := by ring
          rw [hsq]
          calc topSetFactor B' * (sliceBinomWeight m r d' : ℝ) * ((r : ℝ) - (d' : ℝ)) ^ 2 +
                topSetFactor B' * (sliceBinomWeight m (r - 1) d' : ℝ) *
                  ((m + 1 : ℝ) - (r : ℝ) - (d' : ℝ)) ^ 2
              = topSetFactor B' * (((r : ℝ) - (d' : ℝ)) ^ 2 * (sliceBinomWeight m r d' : ℝ) +
                  ((m + 1 : ℝ) - (r : ℝ) - (d' : ℝ)) ^ 2 *
                    (sliceBinomWeight m (r - 1) d' : ℝ)) := by ring
            _ = topSetFactor B' *
                  ((((m + 1 - 2 * d' : ℕ) : ℝ) * ((m - 2 * d' : ℕ) : ℝ)) *
                    (sliceBinomWeight (m + 1) r (d' + 1) : ℝ)) := by rw [hB_id]
            _ = topSetFactor B' *
                  (((m + 1 - 2 * d' : ℕ) : ℝ) * ((m - 2 * d' : ℕ) : ℝ)) *
                    (sliceBinomWeight (m + 1) r (d' + 1) : ℝ) := by ring
        · simp only [hr, ↓reduceIte, add_zero] at hB_id
          rw [add_zero]
          calc topSetFactor B' * (sliceBinomWeight m r d' : ℝ) * ((r : ℝ) - (d' : ℝ)) ^ 2
              = topSetFactor B' * (((r : ℝ) - (d' : ℝ)) ^ 2 * (sliceBinomWeight m r d' : ℝ)) := by
                ring
            _ = topSetFactor B' *
                  ((((m + 1 - 2 * d' : ℕ) : ℝ) * ((m - 2 * d' : ℕ) : ℝ)) *
                    (sliceBinomWeight (m + 1) r (d' + 1) : ℝ)) := by rw [hB_id]
            _ = topSetFactor B' *
                  (((m + 1 - 2 * d' : ℕ) : ℝ) * ((m - 2 * d' : ℕ) : ℝ)) *
                    (sliceBinomWeight (m + 1) r (d' + 1) : ℝ) := by ring

/-- Distinct Filmus basis functions `χ_{B₁}` and `χ_{B₂}` are orthogonal on every slice
`Slice n r`. -/
theorem sliceInner_chiBasis_eq_zero {n r d₁ d₂ : ℕ} (B₁ : TopSet n d₁) (B₂ : TopSet n d₂)
    (hne : (⟨d₁, B₁⟩ : Σ d, TopSet n d) ≠ ⟨d₂, B₂⟩) :
    sliceInner (fun x : Slice n r => chiBasis B₁ x.1) (fun x : Slice n r => chiBasis B₂ x.1) =
      0 := by
  unfold sliceInner
  rw [(sum_chiBasis_mul_chiBasis_ind n).1 r d₁ d₂ B₁ B₂ hne, zero_div]

/-- Elementary falling-factorial times factorial identity `a^{\underline{b}} * (a - b)! = a!`. -/
private theorem descFactorial_mul_factorial (a b : ℕ) (hba : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ]
    have hsub : a - b = (a - (b + 1)) + 1 := by omega
    calc (a - b) * a.descFactorial b * (a - (b + 1)).factorial
        = a.descFactorial b * ((a - b) * (a - (b + 1)).factorial) := by ring
      _ = a.descFactorial b * (a - b).factorial := by rw [hsub, Nat.factorial_succ]
      _ = a.factorial := ih (by omega)

/-- Unnormalized-to-falling-factorial binomial identity:
`C(n - 2d, r - d) * n^{\underline{2d}} = C(n, r) * r^{\underline{d}} * (n - r)^{\underline{d}}`. -/
theorem sliceBinomWeight_mul_descFactorial (n r d : ℕ) (h2d : 2 * d ≤ n) (hr : r ≤ n) :
    sliceBinomWeight n r d * n.descFactorial (2 * d) =
      n.choose r * r.descFactorial d * (n - r).descFactorial d := by
  unfold sliceBinomWeight
  by_cases hdr : d ≤ r
  · by_cases hrnd : d ≤ n - r
    · simp only [hdr, ↓reduceIte]
      have hfac_n := descFactorial_mul_factorial n (2 * d) h2d
      have hfac_r := descFactorial_mul_factorial r d hdr
      have hfac_nr := descFactorial_mul_factorial (n - r) d hrnd
      have hch_n : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hr
      have hsub : n - 2 * d - (r - d) = n - r - d := by omega
      have hch_sub : (n - 2 * d).choose (r - d) * (r - d).factorial * (n - r - d).factorial =
          (n - 2 * d).factorial := by
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      have hpos : 0 < (r - d).factorial * (n - r - d).factorial * (n - 2 * d).factorial := by
        positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      calc (n - 2 * d).choose (r - d) * n.descFactorial (2 * d) *
            ((r - d).factorial * (n - r - d).factorial * (n - 2 * d).factorial)
          = ((n - 2 * d).choose (r - d) * (r - d).factorial * (n - r - d).factorial) *
            (n.descFactorial (2 * d) * (n - 2 * d).factorial) := by ring
        _ = (n - 2 * d).factorial * n.factorial := by rw [hch_sub, hfac_n]
        _ = (n - 2 * d).factorial * (n.choose r * r.factorial * (n - r).factorial) := by
            rw [← hch_n]
        _ = (n - 2 * d).factorial * (n.choose r * (r.descFactorial d * (r - d).factorial) *
            ((n - r).descFactorial d * (n - r - d).factorial)) := by rw [hfac_r, hfac_nr]
        _ = n.choose r * r.descFactorial d * (n - r).descFactorial d *
            ((r - d).factorial * (n - r - d).factorial * (n - 2 * d).factorial) := by ring
    · simp only [hdr, ↓reduceIte]
      have h1 : (n - 2 * d).choose (r - d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : (n - r).descFactorial d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h1, h2]
  · simp only [hdr, ↓reduceIte, zero_mul]
    have h1 : r.descFactorial d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [h1]

/-- **Filmus's exact `L²` norm formula**:
`‖χ_B‖₂² = (∏_i ((b_i - 2(i-1))(b_i - 2(i-1) - 1) / 2)) · 2^d`
`· r^{\underline{d}} (n-r)^{\underline{d}} / n^{\underline{2d}}`. -/
theorem filmus_normSq_formula {n r d : ℕ} (hr : r ≤ n) (B : TopSet n d) :
    sliceNormSq (fun x : Slice n r => chiBasis B x.1) =
      (∏ i : Fin d,
        ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)) / 2) *
      (2 : ℝ) ^ d *
      (((r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ)) /
        (n.descFactorial (2 * d) : ℝ)) := by
  have h2d : 2 * d ≤ n := two_mul_le_of_topSet B
  have hprod :
      (∏ i : Fin d,
        ((((B.1 i).1 + 1 - 2 * i.1 : ℕ) : ℝ) * (((B.1 i).1 - 2 * i.1 : ℕ) : ℝ)) / 2) *
      (2 : ℝ) ^ d = topSetFactor B := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ h2]
    rfl
  rw [hprod]
  unfold sliceNormSq sliceInner
  rw [(sum_chiBasis_mul_chiBasis_ind n).2 r d B]
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hdesc_pos : (0 : ℝ) < (n.descFactorial (2 * d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h2d)
  have hnat := sliceBinomWeight_mul_descFactorial n r d h2d hr
  have hcast : (sliceBinomWeight n r d : ℝ) * (n.descFactorial (2 * d) : ℝ) =
      (n.choose r : ℝ) * (r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ) := by
    exact_mod_cast hnat
  field_simp
  calc topSetFactor B * (sliceBinomWeight n r d : ℝ) * (n.descFactorial (2 * d) : ℝ)
      = topSetFactor B * ((sliceBinomWeight n r d : ℝ) * (n.descFactorial (2 * d) : ℝ)) := by ring
    _ = topSetFactor B * ((n.choose r : ℝ) * (r.descFactorial d : ℝ) *
          ((n - r).descFactorial d : ℝ)) := by rw [hcast]
    _ = topSetFactor B * (n.choose r : ℝ) * (r.descFactorial d : ℝ) *
          ((n - r).descFactorial d : ℝ) := by ring

/-- Positivity of `‖χ_B‖₂²` whenever `r ≤ n`, `d ≤ r`, and `d ≤ n - r`. -/
theorem sliceNormSq_chiBasis_pos {n r d : ℕ} (hr : r ≤ n) (hdr : d ≤ r) (hdnr : d ≤ n - r)
    (B : TopSet n d) :
    0 < sliceNormSq (fun x : Slice n r => chiBasis B x.1) := by
  unfold sliceNormSq sliceInner
  rw [(sum_chiBasis_mul_chiBasis_ind n).2 r d B]
  have h1 := topSetFactor_pos B
  have h2 : 0 < (sliceBinomWeight n r d : ℝ) := by
    simp only [sliceBinomWeight, hdr, ↓reduceIte]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h3 : 0 < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  positivity

end CslibFrontier.Foundations.BooleanAnalysis
