module

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Rank of Order-3 Tensors, Diagonal Lemma, and Cap-Set Bound

This module develops the slice rank of order-3 tensors over arbitrary semirings and fields on top
of `Cslib.Tensor`, proves the Diagonal Lemma over every field, and derives the exponential
Ellenberg–Gijswijt cap-set upper bound in `𝔽₃^N`, all unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `IsSlice`, `SliceRank`, `sliceRank`: slice rank of order-3 tensors, with subadditivity
  (`sliceRank_add_le`), monotonicity under coordinate pullbacks (`sliceRank_comp_le`), and
  domination by tensor rank (`sliceRank_le_of_rank`).
- `sliceRank_unit`: Diagonal Lemma (`sliceRank (Tensor.unit m) = m`) over every field `K`.
- `sliceRank_zmod3_zeroSum_le_card`, `card_lowDeg_zmod3_le`: polynomial-method slice-rank upper
  bound for the zero-sum indicator tensor on `(Fin N → ZMod 3)`.
- `capSet_zmod3_card_le`: every 3-term arithmetic-progression-free subset `A ⊆ (Fin N → ZMod 3)`
  satisfies `|A| ≤ 3 * ((343 / 16) ^ (1 / 3)) ^ N`.
-/

public section

namespace CslibFrontier.Tensor

open Finset
open Cslib (Tensor)

/-! ### Slice Rank and the Diagonal Lemma -/

section SliceRank

/-- An order-3 tensor `S : Tensor K X Y Z` is a *slice* if it factors as a function of one
coordinate times a function of the other two. -/
@[expose] def IsSlice {K X Y Z : Type*} [Mul K] (S : Tensor K X Y Z) : Prop :=
  (∃ (f : X → K) (g : Y → Z → K), S = fun x y z => f x * g y z) ∨
  (∃ (f : Y → K) (g : X → Z → K), S = fun x y z => f y * g x z) ∨
  (∃ (f : Z → K) (g : X → Y → K), S = fun x y z => f z * g x y)

/-- `SliceRank r T` holds when `T` is a sum of `r` slices. -/
@[expose] def SliceRank {K X Y Z : Type*} [AddCommMonoid K] [Mul K]
    (r : ℕ) (T : Tensor K X Y Z) : Prop :=
  ∃ S : Fin r → Tensor K X Y Z, (∀ i, IsSlice (S i)) ∧ T = ∑ i, S i

theorem exists_sliceRank {K X Y Z : Type*} [Semiring K] [Finite X] (T : Tensor K X Y Z) :
    ∃ r : ℕ, SliceRank r T := by
  classical
  have := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  refine ⟨Fintype.card X, fun i x y z => (if x = e i then (1 : K) else 0) * T (e i) y z,
    fun i => Or.inl ⟨fun x => if x = e i then 1 else 0, fun y z => T (e i) y z, rfl⟩, ?_⟩
  funext x y z
  simp only [Finset.sum_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro i _ hi
    have hne : x ≠ e i := fun h => hi (by simp [h])
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- The slice rank of an order-3 tensor `T : Tensor K X Y Z`. -/
noncomputable def sliceRank {K X Y Z : Type*} [AddCommMonoid K] [Mul K]
    (T : Tensor K X Y Z) : ℕ :=
  sInf {r : ℕ | SliceRank r T}

theorem sliceRank_spec {K X Y Z : Type*} [Semiring K] [Finite X] (T : Tensor K X Y Z) :
    SliceRank (sliceRank T) T := by
  obtain ⟨r, hr⟩ := exists_sliceRank T
  exact Nat.sInf_mem (s := {r : ℕ | SliceRank r T}) ⟨r, hr⟩

theorem sliceRank_le_of_sliceRank {K X Y Z : Type*} [AddCommMonoid K] [Mul K]
    {T : Tensor K X Y Z} {r : ℕ} (h : SliceRank r T) : sliceRank T ≤ r :=
  Nat.sInf_le h

/-- Slice rank is subadditive: `sliceRank (A + B) ≤ sliceRank A + sliceRank B`. -/
theorem sliceRank_add_le {K X Y Z : Type*} [Semiring K] [Finite X]
    (A B : Tensor K X Y Z) :
    sliceRank (A + B) ≤ sliceRank A + sliceRank B := by
  obtain ⟨S₁, hS₁, hA⟩ := sliceRank_spec A
  obtain ⟨S₂, hS₂, hB⟩ := sliceRank_spec B
  let S : Fin (sliceRank A + sliceRank B) → Tensor K X Y Z :=
    Fin.addCases (motive := fun _ => Tensor K X Y Z) S₁ S₂
  refine sliceRank_le_of_sliceRank ⟨S, fun i =>
    Fin.addCases (fun i₁ => by simpa [S, Fin.addCases_left] using hS₁ i₁)
      (fun i₂ => by simpa [S, Fin.addCases_right] using hS₂ i₂) i, ?_⟩
  funext x y z
  have h1 := congrFun (congrFun (congrFun hA x) y) z
  have h2 := congrFun (congrFun (congrFun hB x) y) z
  change A x y z + B x y z = (∑ i, S i) x y z
  rw [h1, h2]
  simp only [Finset.sum_apply, S]
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Pulling back a tensor along arbitrary coordinate maps cannot increase slice rank. -/
theorem sliceRank_comp_le {K X Y Z X' Y' Z' : Type*} [Semiring K] [Finite X']
    (T : Tensor K X' Y' Z') (fX : X → X') (fY : Y → Y') (fZ : Z → Z') :
    sliceRank (fun x y z => T (fX x) (fY y) (fZ z)) ≤ sliceRank T := by
  obtain ⟨S, hS, hT⟩ := sliceRank_spec T
  refine sliceRank_le_of_sliceRank ⟨fun i x y z => S i (fX x) (fY y) (fZ z), fun i => ?_, ?_⟩
  · rcases hS i with ⟨f, g, h⟩ | ⟨f, g, h⟩ | ⟨f, g, h⟩
    · exact Or.inl ⟨f ∘ fX, fun y z => g (fY y) (fZ z), by funext x y z; simp [h]⟩
    · exact Or.inr (Or.inl ⟨f ∘ fY, fun x z => g (fX x) (fZ z), by funext x y z; simp [h]⟩)
    · exact Or.inr (Or.inr ⟨f ∘ fZ, fun x y => g (fX x) (fY y), by funext x y z; simp [h]⟩)
  · funext x y z
    have h1 := congrFun (congrFun (congrFun hT (fX x)) (fY y)) (fZ z)
    simpa [Finset.sum_apply] using h1

/-- Any tensor of tensor rank at most `r` has slice rank at most `r`. -/
theorem sliceRank_le_of_rank {K X Y Z : Type*} [CommSemiring K] {r : ℕ}
    {T : Tensor K X Y Z} (h : Tensor.Rank r T) : sliceRank T ≤ r := by
  obtain ⟨α, β, γ, hT⟩ := h
  refine sliceRank_le_of_sliceRank
    ⟨fun i x y z => α i x * (β i y * γ z i),
      fun i => Or.inl ⟨fun x => α i x, fun y z => β i y * γ z i, rfl⟩, ?_⟩
  funext x y z
  have h' := congrFun (congrFun (congrFun hT x) y) z
  rw [Tensor.restrict_unit] at h'
  rw [← h']
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Every subspace `W ≤ (Fin m → K)` contains a vector of support size at least `finrank K W`. -/
private theorem exists_mem_support_ge_finrank {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (W : Submodule K (Fin m → K)) :
    ∃ c ∈ W, Module.finrank K W ≤ (Finset.univ.filter fun i : Fin m => c i ≠ 0).card := by
  classical
  let supp (c : Fin m → K) : Finset (Fin m) := Finset.univ.filter fun i => c i ≠ 0
  let sizes : Finset ℕ := (Finset.range (m + 1)).filter fun d => ∃ c ∈ W, (supp c).card = d
  have hsizes_ne : sizes.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (Nat.zero_lt_succ m), 0, W.zero_mem, by simp [supp]⟩⟩
  obtain ⟨c, hcW, hcCard⟩ := (mem_filter.mp (Finset.max'_mem sizes hsizes_ne)).2
  have hmax : ∀ w ∈ W, (supp w).card ≤ (supp c).card := fun w hw => by
    have hle : (supp w).card ≤ m := by simpa using Finset.card_le_univ (supp w)
    have hmem : (supp w).card ∈ sizes :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), w, hw, rfl⟩
    exact hcCard ▸ Finset.le_max' sizes _ hmem
  let res : W →ₗ[K] ({i : Fin m // i ∈ supp c} → K) :=
    { toFun := fun w i => w.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨w, hwW⟩ hwker
    apply Subtype.ext
    by_contra hw0
    have hex : ∃ i₀ : Fin m, w i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero_on_S : ∀ i ∈ supp c, w i = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.mp hwker) ⟨i, hi⟩
    have hi₀_not : i₀ ∉ supp c := fun h => hi₀ (hzero_on_S i₀ h)
    have hsub : insert i₀ (supp c) ⊆ supp (c + w) := by
      intro i hi
      rw [mem_insert] at hi
      simp only [supp, mem_filter, mem_univ, true_and, Pi.add_apply]
      rcases hi with rfl | hiS
      · have hc0 : c i = 0 := by
          by_contra hne; exact hi₀_not (mem_filter.mpr ⟨mem_univ _, hne⟩)
        simpa [hc0] using hi₀
      · have hci : c i ≠ 0 := (mem_filter.mp hiS).2
        simpa [hzero_on_S i hiS] using hci
    have hlt : (supp c).card < (supp (c + w)).card := by
      have h1 : (insert i₀ (supp c)).card = (supp c).card + 1 := card_insert_of_notMem hi₀_not
      have h2 := Finset.card_le_card hsub
      omega
    exact absurd (hmax (c + w) (W.add_mem hcW hwW)) (not_le.mpr hlt)
  refine ⟨c, hcW, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_coe] using hle

/-- **Diagonal Lemma for Slice Rank**: Over any field `K`, the unit diagonal tensor `Tensor.unit m`
has slice rank equal to `m`. -/
theorem sliceRank_unit (K : Type*) [Field K] (m : ℕ) :
    sliceRank (Tensor.unit m : Tensor K (Fin m) (Fin m) (Fin m)) = m := by
  classical
  apply le_antisymm
  · refine sliceRank_le_of_sliceRank ⟨fun i x y z =>
        (if x = i then (1 : K) else 0) * (if y = i ∧ z = i then (1 : K) else 0),
      fun i => Or.inl ⟨fun x => if x = i then 1 else 0,
        fun y z => if y = i ∧ z = i then 1 else 0, rfl⟩, ?_⟩
    funext x y z
    simp only [Tensor.unit_apply, Finset.sum_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single x (fun i _ hi => by simp [Ne.symm hi])
      (fun h => absurd (mem_univ x) h)]
    simp only [ite_true]
    by_cases h1 : x = y <;> by_cases h2 : y = z
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  · set r := sliceRank (Tensor.unit m : Tensor K (Fin m) (Fin m) (Fin m))
    obtain ⟨S, hS, hEq⟩ := sliceRank_spec (Tensor.unit m : Tensor K (Fin m) (Fin m) (Fin m))
    let is1 (i : Fin r) : Prop := ∃ (f : Fin m → K) (g : Fin m → Fin m → K),
      S i = fun x y z => f x * g y z
    let is2 (i : Fin r) : Prop := ¬ is1 i ∧ ∃ (f : Fin m → K) (g : Fin m → Fin m → K),
      S i = fun x y z => f y * g x z
    let is3 (i : Fin r) : Prop := ¬ is1 i ∧ ¬ is2 i
    let I₁ : Finset (Fin r) := Finset.univ.filter is1
    let I₂ : Finset (Fin r) := Finset.univ.filter is2
    let I₃ : Finset (Fin r) := Finset.univ.filter is3
    have hcard_sum : I₁.card + I₂.card + I₃.card = r := by
      have h12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
      have h123 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun i hi h3 => by
        rw [mem_union] at hi; rw [mem_filter] at h3
        rcases hi with h1 | h2
        · exact h3.2.1 (mem_filter.mp h1).2
        · exact h3.2.2 (mem_filter.mp h2).2
      have hunion : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
        ext i
        by_cases h1 : is1 i <;> by_cases h2 : is2 i <;> simp [I₁, I₂, I₃, is3, h1, h2]
      rw [← card_union_of_disjoint h12, ← card_union_of_disjoint h123, hunion, card_univ,
        Fintype.card_fin]
    have h3_slice (i : {i : Fin r // i ∈ I₃}) :
        ∃ (f : Fin m → K) (g : Fin m → Fin m → K), S i.1 = fun x y z => f z * g x y := by
      have hi := (mem_filter.mp i.2).2
      rcases hS i.1 with h1 | h2 | h3
      · exact absurd h1 hi.1
      · exact absurd ⟨hi.1, h2⟩ hi.2
      · exact h3
    choose f₃ g₃ hS₃ using h3_slice
    let L : (Fin m → K) →ₗ[K] ({i : Fin r // i ∈ I₃} → K) :=
      { toFun := fun c i => ∑ z : Fin m, f₃ i z * c z
        map_add' := fun c₁ c₂ => funext fun i => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a c => funext fun i => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring }
    have hker_dim : m ≤ Module.finrank K (LinearMap.ker L) + I₃.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank K (Fin m → K) = m := by simp
      have hcod : Module.finrank K (LinearMap.range L) ≤ I₃.card := by
        have hle := Submodule.finrank_le (LinearMap.range L)
        simpa [Module.finrank_pi, Fintype.card_coe] using hle
      omega
    obtain ⟨c, hcKer, hcSupp⟩ := exists_mem_support_ge_finrank (LinearMap.ker L)
    let M : Matrix (Fin m) (Fin m) K := Matrix.of fun x y => ∑ z : Fin m, Tensor.unit m x y z * c z
    have hM_diag : M = Matrix.diagonal c := by
      ext x y
      simp only [M, Matrix.of_apply, Tensor.unit_apply, ite_mul, one_mul, zero_mul,
        Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz])
          (fun h => absurd (mem_univ x) h)]
        simp
      · simp [hxy]
    have hM_rank_ge : (Finset.univ.filter fun i : Fin m => c i ≠ 0).card ≤ M.rank := by
      rw [hM_diag, Matrix.rank_diagonal]
      have hcard : Fintype.card {i : Fin m // c i ≠ 0} =
          (Finset.univ.filter fun i : Fin m => c i ≠ 0).card := by
        rw [Fintype.card_subtype]
      exact hcard.ge
    let Mi (i : Fin r) : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun x y => ∑ z : Fin m, S i x y z * c z
    have hM_sum : M = ∑ i : Fin r, Mi i := by
      ext x y
      simp only [M, Mi, Matrix.sum_apply, Matrix.of_apply, hEq, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hMi_zero : ∀ i ∈ I₃, Mi i = 0 := fun i hi => by
      ext x y
      simp only [Mi, Matrix.of_apply, Matrix.zero_apply, hS₃ ⟨i, hi⟩]
      have h0 : ∑ z : Fin m, f₃ ⟨i, hi⟩ z * c z = 0 :=
        congrFun (LinearMap.mem_ker.mp hcKer) ⟨i, hi⟩
      calc ∑ z : Fin m, f₃ ⟨i, hi⟩ z * g₃ ⟨i, hi⟩ x y * c z
          = g₃ ⟨i, hi⟩ x y * ∑ z : Fin m, f₃ ⟨i, hi⟩ z * c z := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        _ = 0 := by rw [h0, mul_zero]
    have hrank_vecMulVec (u v : Fin m → K) : (Matrix.vecMulVec u v).rank ≤ 1 := by
      have hrange : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span K {u} := by
        rintro _ ⟨w, rfl⟩
        have hEqW : (Matrix.vecMulVec u v).mulVecLin w = (v ⬝ᵥ w) • u := by
          ext x
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hEqW]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      calc (Matrix.vecMulVec u v).rank
          ≤ Module.finrank K (Submodule.span K {u}) := Submodule.finrank_mono hrange
        _ ≤ 1 := (finrank_span_le_card ({u} : Set (Fin m → K))).trans (by simp)
    have hMi_rank_le_one : ∀ i ∈ I₁ ∪ I₂, (Mi i).rank ≤ 1 := by
      intro i hi
      rw [mem_union, mem_filter, mem_filter] at hi
      rcases hi with ⟨-, ⟨f, g, hSi⟩⟩ | ⟨-, -, ⟨f, g, hSi⟩⟩
      · have hmat : Mi i = Matrix.vecMulVec f (fun y => ∑ z, g y z * c z) := by
          ext x y
          simp only [Mi, Matrix.of_apply, hSi, Matrix.vecMulVec_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [hmat]; exact hrank_vecMulVec _ _
      · have hmat : Mi i = Matrix.vecMulVec (fun x => ∑ z, g x z * c z) f := by
          ext x y
          simp only [Mi, Matrix.of_apply, hSi, Matrix.vecMulVec_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [hmat]; exact hrank_vecMulVec _ _
    have hrank_add (A B : Matrix (Fin m) (Fin m) K) : (A + B).rank ≤ A.rank + B.rank := by
      have hsup : LinearMap.range (A + B).mulVecLin ≤
          LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
        rintro _ ⟨w, rfl⟩
        rw [Matrix.mulVecLin_add, LinearMap.add_apply]
        exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
      have hle1 := Submodule.finrank_mono hsup
      have hle2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin)
        (LinearMap.range B.mulVecLin)
      change Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤
        Module.finrank K (LinearMap.range A.mulVecLin) +
        Module.finrank K (LinearMap.range B.mulVecLin)
      omega
    have hrank_sum_le : ∀ (T : Finset (Fin r)),
        (∑ i ∈ T, Mi i).rank ≤ ∑ i ∈ T, (Mi i).rank := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hrank_add _ _).trans (Nat.add_le_add_left ih _)
    have hM_eq_I12 : M = ∑ i ∈ I₁ ∪ I₂, Mi i := by
      rw [hM_sum]
      have hsplit : Finset.univ = (I₁ ∪ I₂) ∪ I₃ := by
        ext i
        by_cases h1 : is1 i <;> by_cases h2 : is2 i <;> simp [I₁, I₂, I₃, is3, h1, h2]
      have hdisj : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun i hi h3 => by
        rw [mem_union] at hi; rw [mem_filter] at h3
        rcases hi with h1 | h2
        · exact h3.2.1 (mem_filter.mp h1).2
        · exact h3.2.2 (mem_filter.mp h2).2
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hMi_zero, add_zero]
    have hM_rank_le : M.rank ≤ I₁.card + I₂.card := by
      have h12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
      calc M.rank = (∑ i ∈ I₁ ∪ I₂, Mi i).rank := by rw [hM_eq_I12]
        _ ≤ ∑ i ∈ I₁ ∪ I₂, (Mi i).rank := hrank_sum_le _
        _ ≤ ∑ _i ∈ I₁ ∪ I₂, 1 := Finset.sum_le_sum hMi_rank_le_one
        _ = (I₁ ∪ I₂).card := by simp
        _ = I₁.card + I₂.card := Finset.card_union_of_disjoint h12
    omega

end SliceRank

/-! ### Polynomial-Method Slice-Rank Bound and Cap-Set Bound in `𝔽₃^N` -/

section CapSet

private def zmod3Coeff (a b c : Fin 3) : ZMod 3 :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => 1
  | 2, 0, 0 => 2
  | 0, 2, 0 => 2
  | 0, 0, 2 => 2
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 0, 1, 1 => 1
  | _, _, _ => 0

private theorem zmod3Coeff_eq_zero_of_gt {a b c : Fin 3} (h : 2 < a.val + b.val + c.val) :
    zmod3Coeff a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [zmod3Coeff]

private theorem zmod3_indicator_eq_sum (u v w : ZMod 3) :
    (if u + v + w = 0 then (1 : ZMod 3) else 0) =
      ∑ t : Fin 3 × Fin 3 × Fin 3,
        zmod3Coeff t.1 t.2.1 t.2.2 * u ^ t.1.val * v ^ t.2.1.val * w ^ t.2.2.val := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- Polynomial-method slice-rank upper bound for the zero-sum indicator tensor on `𝔽₃^N`:
its slice rank is at most `3 * #{a : Fin N → Fin 3 | ∑ a_i ≤ 2N/3}`. -/
theorem sliceRank_zmod3_zeroSum_le_card (N : ℕ) :
    sliceRank (Tensor.indicatorThreeTensor (ZMod 3)
        {t : (Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3) |
          t.1 + t.2.1 + t.2.2 = 0}) ≤
      3 * (Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3).card := by
  classical
  let T : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    Tensor.indicatorThreeTensor (ZMod 3)
      {t : (Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3) | t.1 + t.2.1 + t.2.2 = 0}
  let lowSet : Finset (Fin N → Fin 3) :=
    Finset.univ.filter fun a => ∑ i, (a i).val ≤ 2 * N / 3
  let Deg := Fin N → Fin 3 × Fin 3 × Fin 3
  let validDeg : Finset Deg :=
    Finset.univ.filter fun d => ∀ i, (d i).1.val + (d i).2.1.val + (d i).2.2.val ≤ 2
  let coeff (d : Deg) : ZMod 3 := ∏ i : Fin N, zmod3Coeff (d i).1 (d i).2.1 (d i).2.2
  have hT_expand : ∀ x y z : Fin N → ZMod 3,
      T x y z = ∑ d ∈ validDeg,
        coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (y i) ^ (d i).2.1.val) *
          (∏ i, (z i) ^ (d i).2.2.val) := by
    intro x y z
    have hprod : T x y z = ∏ i : Fin N, (if x i + y i + z i = 0 then (1 : ZMod 3) else 0) := by
      simp only [T, Tensor.indicatorThreeTensor_apply, Set.mem_ofPred_eq]
      by_cases h : x + y + z = 0
      · simp only [h, ↓reduceIte]
        exact (Finset.prod_eq_one fun i _ => by
          have hi : x i + y i + z i = 0 := congrFun h i
          simp [hi]).symm
      · simp only [h, ↓reduceIte]
        have hex : ∃ i, x i + y i + z i ≠ 0 := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
    rw [hprod]
    simp_rw [zmod3_indicator_eq_sum]
    rw [Fintype.prod_sum]
    have hterm : ∀ d : Deg,
        (∏ i : Fin N, zmod3Coeff (d i).1 (d i).2.1 (d i).2.2 *
          (x i) ^ (d i).1.val * (y i) ^ (d i).2.1.val * (z i) ^ (d i).2.2.val) =
        coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (y i) ^ (d i).2.1.val) *
          (∏ i, (z i) ^ (d i).2.2.val) := fun d => by
      simp only [coeff, Finset.prod_mul_distrib]
    simp_rw [hterm]
    symm
    refine Finset.sum_subset (filter_subset _ _) fun d _ hd => ?_
    simp only [validDeg, mem_filter, mem_univ, true_and, not_forall, not_le] at hd
    obtain ⟨i, hi⟩ := hd
    have h0 : coeff d = 0 := Finset.prod_eq_zero (mem_univ i) (zmod3Coeff_eq_zero_of_gt hi)
    simp [h0]
  let D₁ := validDeg.filter fun d => ∑ i, (d i).1.val ≤ 2 * N / 3
  let D₂ := validDeg.filter fun d =>
    ¬ (∑ i, (d i).1.val ≤ 2 * N / 3) ∧ ∑ i, (d i).2.1.val ≤ 2 * N / 3
  let D₃ := validDeg.filter fun d =>
    ¬ (∑ i, (d i).1.val ≤ 2 * N / 3) ∧ ¬ (∑ i, (d i).2.1.val ≤ 2 * N / 3)
  have hD3_low : ∀ d ∈ D₃, ∑ i, (d i).2.2.val ≤ 2 * N / 3 := by
    intro d hd
    simp only [D₃, validDeg, mem_filter, mem_univ, true_and] at hd
    have hsum : ∑ i : Fin N, ((d i).1.val + (d i).2.1.val + (d i).2.2.val) ≤ 2 * N := by
      calc ∑ i : Fin N, ((d i).1.val + (d i).2.1.val + (d i).2.2.val)
          ≤ ∑ _i : Fin N, 2 := Finset.sum_le_sum fun i _ => hd.1 i
        _ = 2 * N := by simp [mul_comm]
    simp only [Finset.sum_add_distrib] at hsum
    omega
  let T₁ : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    fun x y z => ∑ d ∈ D₁, coeff d * (∏ i, (x i) ^ (d i).1.val) *
      (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val)
  let T₂ : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    fun x y z => ∑ d ∈ D₂, coeff d * (∏ i, (x i) ^ (d i).1.val) *
      (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val)
  let T₃ : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    fun x y z => ∑ d ∈ D₃, coeff d * (∏ i, (x i) ^ (d i).1.val) *
      (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val)
  have hT_split : T = T₁ + (T₂ + T₃) := by
    funext x y z
    rw [hT_expand x y z]
    simp only [Pi.add_apply, T₁, T₂, T₃]
    have hd12 : Disjoint D₁ D₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
    have hd123 : Disjoint (D₁ ∪ D₂) D₃ := Finset.disjoint_left.mpr fun d h12 h3 => by
      rw [mem_union] at h12; simp only [D₁, D₂, D₃, mem_filter] at h12 h3
      rcases h12 with h1 | h2
      · exact h3.2.1 h1.2
      · exact h3.2.2 h2.2.2
    have hu : D₁ ∪ D₂ ∪ D₃ = validDeg := by
      ext d; simp only [mem_union, D₁, D₂, D₃, mem_filter]; tauto
    rw [← hu, Finset.sum_union hd123, Finset.sum_union hd12, add_assoc]
  let e : Fin lowSet.card ≃ {a // a ∈ lowSet} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe lowSet)).symm
  have hsr₁ : sliceRank T₁ ≤ lowSet.card := by
    refine sliceRank_le_of_sliceRank ⟨fun j x y z =>
        (∏ i, (x i) ^ ((e j).1 i).val) *
          ∑ d ∈ D₁.filter (fun d => (fun i => (d i).1) = (e j).1),
            coeff d * (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val),
      fun j => Or.inl ⟨_, _, rfl⟩, ?_⟩
    funext x y z
    simp only [T₁, Finset.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Deg => fun i => (d i).1)
      (t := lowSet) (fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩)]
    rw [← Finset.sum_coe_sort lowSet]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeq : (fun i => (d i).1) = a.1 := (mem_filter.mp hd).2
    rw [← hdeq]; ring
  have hsr₂ : sliceRank T₂ ≤ lowSet.card := by
    refine sliceRank_le_of_sliceRank ⟨fun j x y z =>
        (∏ i, (y i) ^ ((e j).1 i).val) *
          ∑ d ∈ D₂.filter (fun d => (fun i => (d i).2.1) = (e j).1),
            coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (z i) ^ (d i).2.2.val),
      fun j => Or.inr (Or.inl ⟨_, _, rfl⟩), ?_⟩
    funext x y z
    simp only [T₂, Finset.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Deg => fun i => (d i).2.1)
      (t := lowSet) (fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.2⟩)]
    rw [← Finset.sum_coe_sort lowSet]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeq : (fun i => (d i).2.1) = a.1 := (mem_filter.mp hd).2
    rw [← hdeq]; ring
  have hsr₃ : sliceRank T₃ ≤ lowSet.card := by
    refine sliceRank_le_of_sliceRank ⟨fun j x y z =>
        (∏ i, (z i) ^ ((e j).1 i).val) *
          ∑ d ∈ D₃.filter (fun d => (fun i => (d i).2.2) = (e j).1),
            coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (y i) ^ (d i).2.1.val),
      fun j => Or.inr (Or.inr ⟨_, _, rfl⟩), ?_⟩
    funext x y z
    simp only [T₃, Finset.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Deg => fun i => (d i).2.2)
      (t := lowSet) (fun d hd => mem_filter.mpr ⟨mem_univ _, hD3_low d hd⟩)]
    rw [← Finset.sum_coe_sort lowSet]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeq : (fun i => (d i).2.2) = a.1 := (mem_filter.mp hd).2
    rw [← hdeq]; ring
  change sliceRank T ≤ 3 * lowSet.card
  rw [hT_split]
  have h1 := sliceRank_add_le T₁ (T₂ + T₃)
  have h2 := sliceRank_add_le T₂ T₃
  omega

/-- Exponential-moment upper bound on low-weight degree vectors in `{0, 1, 2}^N`:
`#{a : Fin N → Fin 3 | ∑ a_i ≤ 2N/3} ≤ ((343 / 16) ^ (1 / 3)) ^ N`. -/
theorem card_lowDeg_zmod3_le (N : ℕ) :
    ((Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3).card : ℝ) ≤
      ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) ^ N := by
  let S := Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3
  have hbound : (S.card : ℝ) * ((1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3)) ≤ (7 / 4 : ℝ) ^ N := by
    have hsum : ∑ a : Fin N → Fin 3, ∏ i : Fin N, (1 / 2 : ℝ) ^ (a i).val = (7 / 4 : ℝ) ^ N := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Fin 3) => (1 / 2 : ℝ) ^ x.val)]
      have h1 : (∑ x : Fin 3, (1 / 2 : ℝ) ^ x.val) = 7 / 4 := by
        rw [Fin.sum_univ_three]; norm_num
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    rw [← hsum]
    calc (S.card : ℝ) * ((1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3))
        = ∑ _a ∈ S, (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, ∏ i : Fin N, (1 / 2 : ℝ) ^ (a i).val := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.prod_pow_eq_pow_sum]
          have hle : ((∑ i : Fin N, (a i).val : ℕ) : ℝ) ≤ (2 : ℝ) * N / 3 := by
            have hnat : 3 * ∑ i : Fin N, (a i).val ≤ 2 * N := by
              have := (mem_filter.mp ha).2; omega
            have hR : 3 * ((∑ i : Fin N, (a i).val : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast hnat
            linarith
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle
      _ ≤ ∑ a : Fin N → Fin 3, ∏ i : Fin N, (1 / 2 : ℝ) ^ (a i).val :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hdiv : (S.card : ℝ) ≤ (7 / 4 : ℝ) ^ N / (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) :=
    (le_div_iff₀ hpos).mpr hbound
  refine hdiv.trans_eq ?_
  have hbase : ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) ^ N =
      (7 / 4 : ℝ) ^ N / (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) := by
    rw [eq_div_iff hpos.ne', ← Real.rpow_natCast ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) N,
      ← Real.rpow_mul (by norm_num),
      show (1 / 3 : ℝ) * N = (N : ℝ) / 3 by ring,
      show (2 : ℝ) * N / 3 = (2 : ℝ) * ((N : ℝ) / 3) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num,
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 343 / 16) (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show (343 / 16 : ℝ) * (1 / 4 : ℝ) = (7 / 4 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (7 / 4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show (3 : ℝ) * ((N : ℝ) / 3) = (N : ℝ) by ring, Real.rpow_natCast]
  exact hbase.symm

/-- **Ellenberg–Gijswijt / Tao Cap-Set Upper Bound in `𝔽₃^N`**: every 3-term arithmetic-progression-
free subset `A ⊆ (Fin N → ZMod 3)` satisfies `|A| ≤ 3 * ((343 / 16) ^ (1 / 3)) ^ N` (where
`(343 / 16) ^ (1 / 3) < 2.78 < 3`). -/
theorem capSet_zmod3_card_le (N : ℕ) (A : Finset (Fin N → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin N → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) ^ N := by
  classical
  let e : Fin A.card ≃ {a // a ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f : Fin A.card → (Fin N → ZMod 3) := fun i => (e i).1
  let T : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    Tensor.indicatorThreeTensor (ZMod 3)
      {t : (Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3) | t.1 + t.2.1 + t.2.2 = 0}
  have hcomp : (fun i j k => T (f i) (f j) (f k)) = Tensor.unit A.card := by
    funext i j k
    simp only [T, Tensor.indicatorThreeTensor_apply, Set.mem_ofPred_eq, Tensor.unit_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro hsum
      have hap : f i + f k = f j + f j := funext fun t => by
        have ht : f i t + f j t + f k t = 0 := congrFun hsum t
        have h3 : (3 : ZMod 3) = 0 := rfl
        have h2 : f i t + f k t - (f j t + f j t) =
            (f i t + f j t + f k t) - (3 : ZMod 3) * f j t := by ring
        rw [ht, h3, zero_mul, sub_zero] at h2
        exact sub_eq_zero.mp h2
      have hij : f i = f j := hA (e i).2 (e j).2 (e k).2 hap
      have hjk : f j = f k := by
        rw [hij] at hap
        exact (add_left_cancel hap).symm
      exact ⟨e.injective (Subtype.ext hij), e.injective (Subtype.ext hjk)⟩
    · rintro ⟨rfl, rfl⟩
      funext t
      have h3 : (3 : ZMod 3) = 0 := rfl
      calc f i t + f i t + f i t = (3 : ZMod 3) * f i t := by ring
        _ = 0 := by rw [h3, zero_mul]
  have hle_nat : A.card ≤ sliceRank T := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [← sliceRank_unit (ZMod 3) A.card, ← hcomp]
    exact sliceRank_comp_le T f f f
  have h1 : (A.card : ℝ) ≤
      3 * ((Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3).card : ℝ) := by
    exact_mod_cast hle_nat.trans (sliceRank_zmod3_zeroSum_le_card N)
  exact h1.trans (mul_le_mul_of_nonneg_left (card_lowDeg_zmod3_le N) (by norm_num))

end CapSet

end CslibFrontier.Tensor
