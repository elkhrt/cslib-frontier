module

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Exact Matrix Ranks of Disjointness, Coincidence, and Equality

This module determines the exact communication-matrix ranks over an arbitrary field `K` for:

* `k`-disjointness on `n`-bit strings of Hamming weight at most `k`, proved via an explicit
  Boolean-lattice Möbius factorization `D = L * Δ * Lᵀ` where `L` is unitriangular with inverse
  `(L⁻¹)_{a, S} = (-1)^{|S| - |a|}` and `Δ` has diagonal entries `(-1)^{|S|}`.
* Full set disjointness `Cslib.Communication.disjointness` on `Fin n → Bool` (exact rank `2 ^ n`).
* Complemented disjointness `fun a b => !Cslib.Communication.disjointness a b`
  (exact rank `2 ^ n - 1`).
* Boolean equality `fun a b => decide (a = b)` on `Fin n → Bool` (exact rank `2 ^ n`).

## Main definitions

* `CslibFrontier.Communication.WeightLeStrings`: subtype of `n`-bit strings of Hamming weight at
  most `k`.
* `CslibFrontier.Communication.disjointnessWeightLe`: restriction of
  `Cslib.Communication.disjointness` to `WeightLeStrings n k`.

## Main results

* `CslibFrontier.Communication.rank_disjointnessWeightLe`: over any field `K`,
  `(communicationMatrix K (disjointnessWeightLe n k)).rank = ∑ i ∈ range (k + 1), n.choose i`.
* `CslibFrontier.Communication.rank_disjointness`: over any field `K`,
  `(communicationMatrix K (Cslib.Communication.disjointness (ι := Fin n))).rank = 2 ^ n`.
* `CslibFrontier.Communication.rank_not_disjointness`: over any field `K`,
  `(communicationMatrix K (fun a b : Fin n → Bool => !Cslib.Communication.disjointness a b)).rank =
  2 ^ n - 1`.
* `CslibFrontier.Communication.rank_equality_bitString`: over any field `K`,
  `(communicationMatrix K (fun a b : Fin n → Bool => decide (a = b))).rank = 2 ^ n`.
-/

public section

namespace CslibFrontier.Communication

open Cslib Cslib.Communication Finset

/-- Subset of `n`-bit strings of Hamming weight at most `k`. -/
abbrev WeightLeStrings (n k : ℕ) :=
  { a : Fin n → Bool // BitString.weight a ≤ k }

/-- Restriction of set disjointness to `n`-bit strings of Hamming weight at most `k`. -/
def disjointnessWeightLe (n k : ℕ) (a b : WeightLeStrings n k) : Bool :=
  disjointness a.1 b.1

/-- Support of a Boolean vector `a : Fin n → Bool` as a finset of coordinates. -/
private def supp {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

private theorem card_supp {n : ℕ} (a : Fin n → Bool) : (supp a).card = BitString.weight a := rfl

private theorem disjointness_eq_true_iff_disjoint_supp {n : ℕ} (a b : Fin n → Bool) :
    disjointness a b = true ↔ Disjoint (supp a) (supp b) := by
  rw [disjointness]
  simp only [decide_eq_true_eq, Finset.disjoint_left, supp, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h i ha hb
    have h' := h i
    rw [ha, hb] at h'
    exact Bool.noConfusion h'
  · intro h i
    cases ha : a i
    · rfl
    · cases hb : b i
      · rfl
      · exact absurd hb (h ha)

/-- Equivalence between `WeightLeStrings n k` and subsets of `Fin n` of size at most `k`. -/
private def weightLeEquivFinset (n k : ℕ) :
    WeightLeStrings n k ≃ { S : Finset (Fin n) // S.card ≤ k } where
  toFun a := ⟨supp a.1, a.2⟩
  invFun S :=
    ⟨fun i => decide (i ∈ S.1), by
      have hsupp : supp (fun i => decide (i ∈ S.1)) = S.1 := by
        ext i; simp [supp]
      rw [← card_supp, hsupp]
      exact S.2⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    simp [supp]
  right_inv S := by
    apply Subtype.ext
    ext i
    simp [supp]

/-- Cardinality of `WeightLeStrings n k`: equals `∑_{i=0}^k C(n, i)`. -/
theorem card_weightLeStrings (n k : ℕ) :
    Fintype.card (WeightLeStrings n k) = ∑ i ∈ Finset.range (k + 1), n.choose i := by
  rw [Fintype.card_congr (weightLeEquivFinset n k)]
  have hset :
      (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact Nat.lt_succ_iff.mp hi
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
      (fun i => (Finset.univ : Finset (Fin n)).powersetCard i) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj => hij ?_
    exact (Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2
  calc
    Fintype.card { S : Finset (Fin n) // S.card ≤ k }
        = (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ k).card :=
          Fintype.card_subtype _
    _ = ((Finset.range (k + 1)).biUnion fun i =>
          (Finset.univ : Finset (Fin n)).powersetCard i).card := by rw [hset]
    _ = ∑ i ∈ Finset.range (k + 1), ((Finset.univ : Finset (Fin n)).powersetCard i).card :=
          Finset.card_biUnion hdisj
    _ = ∑ i ∈ Finset.range (k + 1), n.choose i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_powersetCard, Finset.card_fin]

/-- Alternating binomial sum over subsets of `A`: equals `1` if `A = ∅` and `0` otherwise. -/
private theorem sum_neg_one_pow_card_powerset {α K : Type*} [DecidableEq α] [CommRing K]
    (A : Finset α) :
    (∑ S ∈ A.powerset, (-1 : K) ^ S.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hshift : (∑ x ∈ s.powerset, (-1 : K) ^ (insert a x).card) =
            -(∑ x ∈ s.powerset, (-1 : K) ^ x.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [hshift, add_neg_cancel]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      rcases Finset.mem_image.mp ht2 with ⟨x, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a x))

/-- Over any field `K`, the communication matrix of `disjointnessWeightLe n k` is invertible, so
its rank equals `∑_{i=0}^k C(n, i)`. -/
theorem rank_disjointnessWeightLe (K : Type*) [Field K] (n k : ℕ) :
    (communicationMatrix K (disjointnessWeightLe n k)).rank =
      ∑ i ∈ Finset.range (k + 1), n.choose i := by
  classical
  let D : Matrix (WeightLeStrings n k) (WeightLeStrings n k) K :=
    communicationMatrix K (disjointnessWeightLe n k)
  let L : Matrix (WeightLeStrings n k) (WeightLeStrings n k) K :=
    Matrix.of fun a c => if supp c.1 ⊆ supp a.1 then 1 else 0
  let Linv : Matrix (WeightLeStrings n k) (WeightLeStrings n k) K :=
    Matrix.of fun c d =>
      if supp d.1 ⊆ supp c.1 then (-1 : K) ^ ((supp c.1).card - (supp d.1).card) else 0
  let Δ : Matrix (WeightLeStrings n k) (WeightLeStrings n k) K :=
    Matrix.diagonal fun c => (-1 : K) ^ (supp c.1).card
  have hfac : D = L * Δ * L.transpose := by
    ext a b
    simp only [D, communicationMatrix_apply, disjointnessWeightLe,
      disjointness_eq_true_iff_disjoint_supp, L, Δ, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply]
    have hinner : ∀ x : WeightLeStrings n k,
        (∑ c : WeightLeStrings n k,
          (if supp c.1 ⊆ supp a.1 then (1 : K) else 0) *
            (if c = x then (-1 : K) ^ (supp c.1).card else 0)) =
        if supp x.1 ⊆ supp a.1 then (-1 : K) ^ (supp x.1).card else 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · by_cases hx : supp x.1 ⊆ supp a.1 <;> simp [hx]
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hinner]
    have hprod :
        (∑ x : WeightLeStrings n k,
          (if supp x.1 ⊆ supp a.1 then (-1 : K) ^ (supp x.1).card else 0) *
            (if supp x.1 ⊆ supp b.1 then (1 : K) else 0)) =
        ∑ S ∈ (supp a.1 ∩ supp b.1).powerset, (-1 : K) ^ S.card := by
      have hterm : ∀ x : WeightLeStrings n k,
          (if supp x.1 ⊆ supp a.1 then (-1 : K) ^ (supp x.1).card else 0) *
            (if supp x.1 ⊆ supp b.1 then (1 : K) else 0) =
          if supp x.1 ⊆ supp a.1 ∩ supp b.1 then (-1 : K) ^ (supp x.1).card else 0 := by
        intro x
        by_cases ha : supp x.1 ⊆ supp a.1 <;> by_cases hb : supp x.1 ⊆ supp b.1
        · have hab : supp x.1 ⊆ supp a.1 ∩ supp b.1 := Finset.subset_inter ha hb
          simp [ha, hb, hab]
        · have hnab : ¬ supp x.1 ⊆ supp a.1 ∩ supp b.1 :=
            fun h => hb (h.trans Finset.inter_subset_right)
          simp [ha, hb, hnab]
        · have hnab : ¬ supp x.1 ⊆ supp a.1 ∩ supp b.1 :=
            fun h => ha (h.trans Finset.inter_subset_left)
          simp [ha, hb, hnab]
        · have hnab : ¬ supp x.1 ⊆ supp a.1 ∩ supp b.1 :=
            fun h => ha (h.trans Finset.inter_subset_left)
          simp [ha, hb, hnab]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun x => supp x.1) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ hxy
        exact (weightLeEquivFinset n k).injective (Subtype.ext hxy)
      · intro S hS
        have hSub : S ⊆ supp a.1 ∩ supp b.1 := Finset.mem_powerset.mp hS
        have hcardS : S.card ≤ k :=
          (Finset.card_le_card (hSub.trans Finset.inter_subset_left)).trans a.2
        let x : WeightLeStrings n k := (weightLeEquivFinset n k).symm ⟨S, hcardS⟩
        have hxsupp : supp x.1 = S :=
          congrArg Subtype.val ((weightLeEquivFinset n k).apply_symm_apply ⟨S, hcardS⟩)
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxsupp ▸ hSub⟩, hxsupp⟩
      · intro x _; rfl
    rw [hprod, sum_neg_one_pow_card_powerset]
    by_cases hdisj : Disjoint (supp a.1) (supp b.1)
    · have hempty : supp a.1 ∩ supp b.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp [hdisj, hempty]
    · have hne : supp a.1 ∩ supp b.1 ≠ ∅ := fun h =>
        hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
      simp [hdisj, hne]
  have hLLinv : L * Linv = 1 := by
    ext a d
    simp only [L, Linv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hda : supp d.1 ⊆ supp a.1
    · have hbij :
          (∑ c : WeightLeStrings n k,
            (if supp c.1 ⊆ supp a.1 then (1 : K) else 0) *
              (if supp d.1 ⊆ supp c.1 then (-1 : K) ^ ((supp c.1).card - (supp d.1).card)
                else 0)) =
          ∑ E ∈ (supp a.1 \ supp d.1).powerset, (-1 : K) ^ E.card := by
        have hterm : ∀ c : WeightLeStrings n k,
            (if supp c.1 ⊆ supp a.1 then (1 : K) else 0) *
              (if supp d.1 ⊆ supp c.1 then (-1 : K) ^ ((supp c.1).card - (supp d.1).card)
                else 0) =
            if supp d.1 ⊆ supp c.1 ∧ supp c.1 ⊆ supp a.1 then
              (-1 : K) ^ ((supp c.1).card - (supp d.1).card) else 0 := by
          intro c
          by_cases h1 : supp c.1 ⊆ supp a.1 <;> by_cases h2 : supp d.1 ⊆ supp c.1 <;>
            simp [h1, h2]
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun c => supp c.1 \ supp d.1) ?_ ?_ ?_ ?_
        · intro c hc
          have hca := (Finset.mem_filter.mp hc).2.2
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hca (Finset.Subset.refl _))
        · intro c₁ hc₁ c₂ hc₂ heq
          dsimp only at heq
          have hd₁ := (Finset.mem_filter.mp hc₁).2.1
          have hd₂ := (Finset.mem_filter.mp hc₂).2.1
          have hsupp_eq : supp c₁.1 = supp c₂.1 := by
            rw [← Finset.sdiff_union_of_subset hd₁, ← Finset.sdiff_union_of_subset hd₂, heq]
          exact (weightLeEquivFinset n k).injective (Subtype.ext hsupp_eq)
        · intro E hE
          have hEsub : E ⊆ supp a.1 \ supp d.1 := Finset.mem_powerset.mp hE
          let S := E ∪ supp d.1
          have hSa : S ⊆ supp a.1 :=
            Finset.union_subset (hEsub.trans Finset.sdiff_subset) hda
          have hcardS : S.card ≤ k := (Finset.card_le_card hSa).trans a.2
          let c : WeightLeStrings n k := (weightLeEquivFinset n k).symm ⟨S, hcardS⟩
          have hcsupp : supp c.1 = S :=
            congrArg Subtype.val ((weightLeEquivFinset n k).apply_symm_apply ⟨S, hcardS⟩)
          have hdisjEd : Disjoint E (supp d.1) :=
            Finset.disjoint_of_subset_left hEsub Finset.sdiff_disjoint
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, ?_⟩, ?_⟩
          · rw [hcsupp]; exact Finset.subset_union_right
          · rw [hcsupp]; exact hSa
          · dsimp only; rw [hcsupp]
            exact Finset.union_sdiff_cancel_right hdisjEd
        · intro c hc
          have hdc := (Finset.mem_filter.mp hc).2.1
          rw [Finset.card_sdiff_of_subset hdc]
      rw [hbij, sum_neg_one_pow_card_powerset]
      by_cases had : a = d
      · subst had; simp
      · have hne_sdiff : supp a.1 \ supp d.1 ≠ ∅ := by
          intro hemp
          have had_sub : supp a.1 ⊆ supp d.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
          exact had ((weightLeEquivFinset n k).injective
            (Subtype.ext (Finset.Subset.antisymm had_sub hda)))
        simp [had, hne_sdiff]
    · have had : a ≠ d := fun h => hda (h ▸ Finset.Subset.refl _)
      simp only [had, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro c _
      by_cases h1 : supp c.1 ⊆ supp a.1
      · have h2 : ¬ supp d.1 ⊆ supp c.1 := fun h => hda (h.trans h1)
        simp [h1, h2]
      · simp [h1]
  have hLdet : L.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hLLinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hΔdet : Δ.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hDdet : D.det ≠ 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hLdet hΔdet) hLdet
  have hunit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hDdet)
  have hrank : D.rank = Fintype.card (WeightLeStrings n k) := by
    have hmul := Matrix.rank_mul_le_left D (hunit.unit⁻¹).val
    rw [IsUnit.mul_val_inv, Matrix.rank_one] at hmul
    exact le_antisymm (Matrix.rank_le_card_height D) hmul
  exact hrank.trans (card_weightLeStrings n k)

/-- Over any field `K`, full disjointness `Cslib.Communication.disjointness` on `n`-bit strings
has exact communication-matrix rank `2 ^ n`. -/
theorem rank_disjointness (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (disjointness (ι := Fin n))).rank = 2 ^ n := by
  let e : (Fin n → Bool) ≃ WeightLeStrings n n :=
    { toFun := fun a => ⟨a, (Finset.card_le_univ _).trans (by simp)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : communicationMatrix K (disjointness (ι := Fin n)) =
      (communicationMatrix K (disjointnessWeightLe n n)).submatrix e e := by
    ext a b
    rfl
  rw [hsub, Matrix.rank_submatrix, rank_disjointnessWeightLe K n n]
  exact Nat.sum_range_choose n

/-- Over any field `K`, the Boolean complement of disjointness (`⋁_{i=1}^n (x_i ∧ y_i)`) on `n`-bit
strings has exact communication-matrix rank `2 ^ n - 1`. -/
theorem rank_not_disjointness (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (fun a b : Fin n → Bool => !disjointness a b)).rank = 2 ^ n - 1 := by
  classical
  let A : Matrix (Fin n → Bool) (Fin n → Bool) K :=
    communicationMatrix K (fun a b : Fin n → Bool => !disjointness a b)
  let z : Fin n → Bool := fun _ => false
  have hrow0 : ∀ b : Fin n → Bool, A z b = 0 := by
    intro b
    have hd : disjointness z b = true :=
      (disjointness_eq_true_iff_disjoint_supp z b).mpr (by
        refine Finset.disjoint_left.mpr fun i hi _ => ?_
        simp [supp, z] at hi)
    simp [A, communicationMatrix_apply, hd]
  have hcol0 : ∀ a : Fin n → Bool, A a z = 0 := by
    intro a
    have hd : disjointness a z = true :=
      (disjointness_eq_true_iff_disjoint_supp a z).mpr (by
        refine Finset.disjoint_right.mpr fun i hi _ => ?_
        simp [supp, z] at hi)
    simp [A, communicationMatrix_apply, hd]
  let NZ := { a : Fin n → Bool // a ≠ z }
  let A' : Matrix NZ NZ K := A.submatrix Subtype.val Subtype.val
  have hrank_eq : A.rank = A'.rank := by
    let P : Matrix (Fin n → Bool) NZ K := Matrix.of fun a b => if a = b.1 then 1 else 0
    let Q : Matrix NZ (Fin n → Bool) K := Matrix.of fun a b => if a.1 = b then 1 else 0
    have hA_eq : A = P * A' * Q := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.of_apply, P, Q, A', Matrix.submatrix_apply]
      by_cases hb : b = z
      · subst hb
        rw [hcol0 a]
        symm
        apply Finset.sum_eq_zero
        intro y _
        simp [y.2]
      · rw [Finset.sum_eq_single ⟨b, hb⟩]
        · simp only [↓reduceIte, mul_one]
          by_cases ha : a = z
          · subst ha
            rw [hrow0 b]
            symm
            apply Finset.sum_eq_zero
            intro x _
            simp [Ne.symm x.2]
          · rw [Finset.sum_eq_single ⟨a, ha⟩]
            · simp
            · intro x _ hne
              have : a ≠ x.1 := fun h => hne (Subtype.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hne
          have : y.1 ≠ b := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hA'_eq : A' = Q * A * P := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.of_apply, P, Q, A', Matrix.submatrix_apply]
      rw [Finset.sum_eq_single b.1]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single a.1]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply le_antisymm
    · calc A.rank = (P * A' * Q).rank := congrArg Matrix.rank hA_eq
        _ ≤ (P * A').rank := Matrix.rank_mul_le_left _ _
        _ ≤ A'.rank := Matrix.rank_mul_le_right _ _
    · calc A'.rank = (Q * A * P).rank := congrArg Matrix.rank hA'_eq
        _ ≤ (Q * A).rank := Matrix.rank_mul_le_left _ _
        _ ≤ A.rank := Matrix.rank_mul_le_right _ _
  -- Invert `A'` via the Möbius factorization `A' = -L' * Δ' * L'ᵀ`.
  let L' : Matrix NZ NZ K := Matrix.of fun a c => if supp c.1 ⊆ supp a.1 then 1 else 0
  let Linv' : Matrix NZ NZ K :=
    Matrix.of fun c d =>
      if supp d.1 ⊆ supp c.1 then (-1 : K) ^ ((supp c.1).card - (supp d.1).card) else 0
  let Δ' : Matrix NZ NZ K := Matrix.diagonal fun c => -((-1 : K) ^ (supp c.1).card)
  have hfac' : A' = L' * Δ' * L'.transpose := by
    ext a b
    simp only [A', Matrix.submatrix_apply, A, communicationMatrix_apply, Bool.not_eq_true',
      L', Δ', Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hinner : ∀ x : NZ,
        (∑ c : NZ, (if supp c.1 ⊆ supp a.1 then (1 : K) else 0) *
          (if c = x then -((-1 : K) ^ (supp c.1).card) else 0)) =
        if supp x.1 ⊆ supp a.1 then -((-1 : K) ^ (supp x.1).card) else 0 := by
      intro x
      rw [Finset.sum_eq_single x]
      · by_cases hx : supp x.1 ⊆ supp a.1 <;> simp [hx]
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hinner]
    have hprod :
        (∑ x : NZ,
          (if supp x.1 ⊆ supp a.1 then -((-1 : K) ^ (supp x.1).card) else 0) *
            (if supp x.1 ⊆ supp b.1 then (1 : K) else 0)) =
        -(∑ S ∈ (supp a.1 ∩ supp b.1).powerset.erase ∅, (-1 : K) ^ S.card) := by
      have hterm : ∀ x : NZ,
          (if supp x.1 ⊆ supp a.1 then -((-1 : K) ^ (supp x.1).card) else 0) *
            (if supp x.1 ⊆ supp b.1 then (1 : K) else 0) =
          if supp x.1 ⊆ supp a.1 ∩ supp b.1 then -((-1 : K) ^ (supp x.1).card) else 0 := by
        intro x
        by_cases ha : supp x.1 ⊆ supp a.1 <;> by_cases hb : supp x.1 ⊆ supp b.1
        · simp [ha, hb, Finset.subset_inter ha hb]
        · have hnab : ¬ supp x.1 ⊆ supp a.1 ∩ supp b.1 :=
            fun h => hb (h.trans Finset.inter_subset_right)
          simp [ha, hb, hnab]
        · have hnab : ¬ supp x.1 ⊆ supp a.1 ∩ supp b.1 :=
            fun h => ha (h.trans Finset.inter_subset_left)
          simp [ha, hb, hnab]
        · have hnab : ¬ supp x.1 ⊆ supp a.1 ∩ supp b.1 :=
            fun h => ha (h.trans Finset.inter_subset_left)
          simp [ha, hb, hnab]
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun x => supp x.1) ?_ ?_ ?_ ?_
      · intro x hx
        have hne_empty : supp x.1 ≠ ∅ := by
          intro hemp
          apply x.2
          funext i
          cases hxi : x.1 i
          · rfl
          · have : i ∈ supp x.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
            rw [hemp] at this
            exact absurd this (Finset.notMem_empty i)
        exact Finset.mem_erase.mpr ⟨hne_empty, Finset.mem_powerset.mpr (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        dsimp only at hxy
        apply Subtype.ext
        funext i
        have hmem : i ∈ supp x.1 ↔ i ∈ supp y.1 := by rw [hxy]
        simpa [supp] using hmem
      · intro S hS
        have hne_empty : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hSub : S ⊆ supp a.1 ∩ supp b.1 := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
        let f : Fin n → Bool := fun i => decide (i ∈ S)
        have hfsupp : supp f = S := by ext i; simp [supp, f]
        have hfne : f ≠ z := by
          intro hf
          apply hne_empty
          rw [← hfsupp, hf]
          ext i; simp [supp, z]
        exact ⟨⟨f, hfne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfsupp ▸ hSub⟩, hfsupp⟩
      · intro x _; rfl
    rw [hprod]
    have herase :
        (∑ S ∈ (supp a.1 ∩ supp b.1).powerset.erase ∅, (-1 : K) ^ S.card) + 1 =
        ∑ S ∈ (supp a.1 ∩ supp b.1).powerset, (-1 : K) ^ S.card := by
      have h0 := Finset.add_sum_erase (supp a.1 ∩ supp b.1).powerset (fun S => (-1 : K) ^ S.card)
        (Finset.empty_mem_powerset _)
      simp only [Finset.card_empty, pow_zero] at h0
      rw [add_comm]
      exact h0
    rw [sum_neg_one_pow_card_powerset] at herase
    by_cases hdisj : Disjoint (supp a.1) (supp b.1)
    · have hempty : supp a.1 ∩ supp b.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      simp only [hempty, ↓reduceIte] at herase
      have hsum0 : (∑ S ∈ (supp a.1 ∩ supp b.1).powerset.erase ∅, (-1 : K) ^ S.card) = 0 := by
        rw [hempty]
        exact add_right_cancel (herase.trans (zero_add 1).symm)
      have hdt : disjointness a.1 b.1 = true :=
        (disjointness_eq_true_iff_disjoint_supp a.1 b.1).mpr hdisj
      simp [hdt, hsum0]
    · have hne : supp a.1 ∩ supp b.1 ≠ ∅ := fun h =>
        hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
      simp only [hne, ↓reduceIte] at herase
      have hsum_neg : (∑ S ∈ (supp a.1 ∩ supp b.1).powerset.erase ∅, (-1 : K) ^ S.card) = -1 :=
        eq_neg_of_add_eq_zero_left herase
      have hdf : disjointness a.1 b.1 = false :=
        Bool.eq_false_iff.mpr (mt (disjointness_eq_true_iff_disjoint_supp a.1 b.1).mp hdisj)
      simp [hdf, hsum_neg]
  have hLLinv' : L' * Linv' = 1 := by
    ext a d
    simp only [L', Linv', Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hda : supp d.1 ⊆ supp a.1
    · have hbij :
          (∑ c : NZ, (if supp c.1 ⊆ supp a.1 then (1 : K) else 0) *
            (if supp d.1 ⊆ supp c.1 then (-1 : K) ^ ((supp c.1).card - (supp d.1).card) else 0)) =
          ∑ E ∈ (supp a.1 \ supp d.1).powerset, (-1 : K) ^ E.card := by
        have hterm : ∀ c : NZ,
            (if supp c.1 ⊆ supp a.1 then (1 : K) else 0) *
              (if supp d.1 ⊆ supp c.1 then (-1 : K) ^ ((supp c.1).card - (supp d.1).card)
                else 0) =
            if supp d.1 ⊆ supp c.1 ∧ supp c.1 ⊆ supp a.1 then
              (-1 : K) ^ ((supp c.1).card - (supp d.1).card) else 0 := by
          intro c
          by_cases h1 : supp c.1 ⊆ supp a.1 <;> by_cases h2 : supp d.1 ⊆ supp c.1 <;>
            simp [h1, h2]
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun c => supp c.1 \ supp d.1) ?_ ?_ ?_ ?_
        · intro c hc
          have hca := (Finset.mem_filter.mp hc).2.2
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hca (Finset.Subset.refl _))
        · intro c₁ hc₁ c₂ hc₂ heq
          dsimp only at heq
          have hd₁ := (Finset.mem_filter.mp hc₁).2.1
          have hd₂ := (Finset.mem_filter.mp hc₂).2.1
          have hsupp_eq : supp c₁.1 = supp c₂.1 := by
            rw [← Finset.sdiff_union_of_subset hd₁, ← Finset.sdiff_union_of_subset hd₂, heq]
          apply Subtype.ext
          funext i
          have hmem : i ∈ supp c₁.1 ↔ i ∈ supp c₂.1 := by rw [hsupp_eq]
          simpa [supp] using hmem
        · intro E hE
          have hEsub : E ⊆ supp a.1 \ supp d.1 := Finset.mem_powerset.mp hE
          let S := E ∪ supp d.1
          have hSa : S ⊆ supp a.1 := Finset.union_subset (hEsub.trans Finset.sdiff_subset) hda
          let f : Fin n → Bool := fun i => decide (i ∈ S)
          have hfsupp : supp f = S := by ext i; simp [supp, f]
          have hfne : f ≠ z := by
            intro hf
            apply d.2
            funext i
            cases hdi : d.1 i
            · rfl
            · have hiS : i ∈ S := Finset.mem_union_right E
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
              have hfi : f i = true := by simp [f, hiS]
              rw [hf] at hfi
              exact absurd hfi (by simp [z])
          have hdisjEd : Disjoint E (supp d.1) :=
            Finset.disjoint_of_subset_left hEsub Finset.sdiff_disjoint
          refine ⟨⟨f, hfne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [hfsupp]; exact Finset.subset_union_right
          · rw [hfsupp]; exact hSa
          · dsimp only; rw [hfsupp]; exact Finset.union_sdiff_cancel_right hdisjEd
        · intro c hc
          rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hc).2.1]
      rw [hbij, sum_neg_one_pow_card_powerset]
      by_cases had : a = d
      · subst had; simp
      · have hne_sdiff : supp a.1 \ supp d.1 ≠ ∅ := by
          intro hemp
          have had_sub : supp a.1 ⊆ supp d.1 := Finset.sdiff_eq_empty_iff_subset.mp hemp
          apply had
          apply Subtype.ext
          funext i
          have hmem : i ∈ supp a.1 ↔ i ∈ supp d.1 := by
            rw [Finset.Subset.antisymm had_sub hda]
          simpa [supp] using hmem
        simp [had, hne_sdiff]
    · have had : a ≠ d := fun h => hda (h ▸ Finset.Subset.refl _)
      simp only [had, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro c _
      by_cases h1 : supp c.1 ⊆ supp a.1
      · have h2 : ¬ supp d.1 ⊆ supp c.1 := fun h => hda (h.trans h1)
        simp [h1, h2]
      · simp [h1]
  have hLdet' : L'.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hLLinv'
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hΔdet' : Δ'.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun c _ =>
      neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hAdet' : A'.det ≠ 0 := by
    rw [hfac', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hLdet' hΔdet') hLdet'
  have hunit' : IsUnit A' := (Matrix.isUnit_iff_isUnit_det A').mpr (isUnit_iff_ne_zero.mpr hAdet')
  have hrank' : A'.rank = Fintype.card NZ := by
    have hmul := Matrix.rank_mul_le_left A' (hunit'.unit⁻¹).val
    rw [IsUnit.mul_val_inv, Matrix.rank_one] at hmul
    exact le_antisymm (Matrix.rank_le_card_height A') hmul
  rw [hrank_eq, hrank']
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_subtype_eq]

/-- Over any field `K`, the communication matrix of equality on `n`-bit strings is the identity
matrix and has exact rank `2 ^ n`. -/
theorem rank_equality_bitString (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (fun a b : Fin n → Bool => decide (a = b))).rank = 2 ^ n := by
  have h1 : communicationMatrix K (fun a b : Fin n → Bool => decide (a = b)) = 1 := by
    ext a b
    by_cases h : a = b <;> simp [communicationMatrix_apply, Matrix.one_apply, h]
  rw [h1, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end CslibFrontier.Communication
