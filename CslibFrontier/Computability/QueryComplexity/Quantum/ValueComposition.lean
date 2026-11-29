/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Probability.IID

/-!
# Composition, repetition, amplification, and classical control for quantum value-query algorithms

This module provides general structural combinators for quantum value-query algorithms
(`Cslib.Quantum.ValueState`, `Cslib.Quantum.valueOracle`, `Cslib.Quantum.runValue`) over an
arbitrary finite query index type `ι`, finite value/answer register `V`, finite workspace `W`, and
per-symbol unitary step `step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)`:

* **Sequential tensor-product composition** (`Cslib.Quantum.exists_seq_value_family`,
  `Cslib.Quantum.exists_seq_value`, `Cslib.Quantum.measureProb_seq_value`): runs a `T₁`-query
  algorithm and a `T₂`-query algorithm sequentially in `T₁ + T₂` queries on workspace
  `W₁ × W₂ × (ι × V)` so that the final amplitudes factor as an exact tensor product and joint
  measurement probabilities factor into products of marginals.
* **Workspace reindexing** (`Cslib.Quantum.exists_fin_workspace_value`): replaces any finite
  workspace `W` by `Fin (Fintype.card W)` without changing query count or output distribution.
* **Independent `k`-fold repetition and majority amplification**
  (`Cslib.Quantum.exists_repeat_value`, `Cslib.Quantum.exists_amplify_value_bool`): repeats a
  `T`-query value-query algorithm `k` times in `k * T` queries with exact `PMF.iid` output
  distribution, and amplifies bounded-error Boolean decision algorithms from error `≤ 1 / 3` to
  error `≤ (8 / 9) ^ r` in `(2 * r) * T` queries via strict majority.
* **Classical-register controlled execution** (`Cslib.Quantum.sliceValue`,
  `Cslib.Quantum.controlledValue`, `Cslib.Quantum.sliceValue_runValue_controlledValue`): lifts a
  family of value-query algorithms indexed by a finite classical control register `G` into a single
  value-query algorithm on `W × G` that commutes with `valueOracle` and executes slice-by-slice.
-/

public section

namespace Cslib.Quantum

open Cslib.Probability

/-! ### Strict Majority Helper -/

/-- Strict majority on `2 * r` Boolean votes (`true` iff strictly more than `r` votes are `true`).
-/
@[expose] def strictMaj {r : ℕ} (v : Fin (2 * r) → Bool) : Bool :=
  decide (r < (Finset.univ.filter fun i => v i = true).card)

/-- If the strict majority of `2 * r` votes disagrees with `b`, then at least `r` votes disagree
with `b`. -/
theorem card_ne_ge_of_strictMaj_ne {r : ℕ} {v : Fin (2 * r) → Bool} {b : Bool}
    (h : strictMaj v ≠ b) :
    r ≤ (Finset.univ.filter fun i => v i ≠ b).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * r))))
    (fun i => v i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  cases b
  · simp only [strictMaj, ne_eq, decide_eq_false_iff_not] at h
    have heq : (Finset.univ.filter fun i => v i ≠ false) =
        (Finset.univ.filter fun i => v i = true) := by
      ext i; simp
    rw [heq]
    omega
  · simp only [strictMaj, ne_eq, decide_eq_true_eq, not_lt] at h
    have heq : (Finset.univ.filter fun i => v i ≠ true) =
        (Finset.univ.filter fun i => ¬v i = true) := rfl
    rw [heq]
    omega

/-! ### Sequential Tensor-Product Composition for Value-Query Algorithms -/

private def swapActivePerm {ι V W₁ W₂ : Type*} :
    Equiv.Perm (ι × V × (W₁ × W₂ × (ι × V))) where
  toFun | (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
  invFun | (i, v, w₁, w₂, i', v') => (i', v', w₁, w₂, i, v)
  left_inv | (_, _, _, _, _, _) => rfl
  right_inv | (_, _, _, _, _, _) => rfl

private noncomputable def sliceLeftSeq {ι V W₁ W₂ : Type*}
    (ψ : ValueState ι V (W₁ × W₂ × (ι × V))) (w₂ : W₂) (i' : ι) (v' : V) :
    ValueState ι V W₁ :=
  WithLp.toLp 2 fun (i₀, v₀, w₀) => ψ.ofLp (i₀, v₀, w₀, w₂, i', v')

private noncomputable def sliceRightSeq {ι V W₁ W₂ : Type*}
    (ψ : ValueState ι V (W₁ × W₂ × (ι × V))) (w₁ : W₁) (i' : ι) (v' : V) :
    ValueState ι V W₂ :=
  WithLp.toLp 2 fun (i₀, v₀, w₀) => ψ.ofLp (i₀, v₀, w₁, w₀, i', v')

private noncomputable def liftLeftSeq {ι V W₁ W₂ : Type*} [Fintype ι] [Fintype V] [Fintype W₁]
    [Fintype W₂] (U : ValueState ι V W₁ →ₗᵢ[ℂ] ValueState ι V W₁) :
    ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ] ValueState ι V (W₁ × W₂ × (ι × V)) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
    (U (sliceLeftSeq ψ w₂ i' v')).ofLp (i, v, w₁)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceLeftSeq (ψ₁ + ψ₂) w₂ i' v' =
        sliceLeftSeq ψ₁ w₂ i' v' + sliceLeftSeq ψ₂ w₂ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceLeftSeq (ψ₁ + ψ₂) w₂ i' v')).ofLp (i, v, w₁) =
      (U (sliceLeftSeq ψ₁ w₂ i' v')).ofLp (i, v, w₁) +
      (U (sliceLeftSeq ψ₂ w₂ i' v')).ofLp (i, v, w₁)
    rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceLeftSeq (r • ψ) w₂ i' v' = r • sliceLeftSeq ψ w₂ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceLeftSeq (r • ψ) w₂ i' v')).ofLp (i, v, w₁) =
      r * (U (sliceLeftSeq ψ w₂ i' v')).ofLp (i, v, w₁)
    rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (W₂ × (ι × V)) × (ι × V × W₁) :=
      { toFun := fun (i, v, w₁, w₂, i', v') => ((w₂, i', v'), (i, v, w₁))
        invFun := fun ((w₂, i', v'), (i, v, w₁)) => (i, v, w₁, w₂, i', v')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
        (U (sliceLeftSeq ψ w₂ i' v')).ofLp (i, v, w₁) :
          ValueState ι V (W₁ × W₂ × (ι × V)))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q : (W₂ × (ι × V)) × (ι × V × W₁) =>
            ‖(U (sliceLeftSeq ψ q.1.1 q.1.2.1 q.1.2.2)).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      conv_rhs =>
        rw [Fintype.sum_equiv e _
          (fun q : (W₂ × (ι × V)) × (ι × V × W₁) =>
            ‖(sliceLeftSeq ψ q.1.1 q.1.2.1 q.1.2.2).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨w₂, i', v'⟩ _ => ?_
      have h := congrArg (· ^ 2) (U.norm_map (sliceLeftSeq ψ w₂ i' v'))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def liftRightSeq {ι V W₁ W₂ : Type*} [Fintype ι] [Fintype V] [Fintype W₁]
    [Fintype W₂] (U : ValueState ι V W₂ →ₗᵢ[ℂ] ValueState ι V W₂) :
    ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ] ValueState ι V (W₁ × W₂ × (ι × V)) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
    (U (sliceRightSeq ψ w₁ i' v')).ofLp (i, v, w₂)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceRightSeq (ψ₁ + ψ₂) w₁ i' v' =
        sliceRightSeq ψ₁ w₁ i' v' + sliceRightSeq ψ₂ w₁ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceRightSeq (ψ₁ + ψ₂) w₁ i' v')).ofLp (i, v, w₂) =
      (U (sliceRightSeq ψ₁ w₁ i' v')).ofLp (i, v, w₂) +
      (U (sliceRightSeq ψ₂ w₁ i' v')).ofLp (i, v, w₂)
    rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hlin : sliceRightSeq (r • ψ) w₁ i' v' = r • sliceRightSeq ψ w₁ i' v' := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U (sliceRightSeq (r • ψ) w₁ i' v')).ofLp (i, v, w₂) =
      r * (U (sliceRightSeq ψ w₁ i' v')).ofLp (i, v, w₂)
    rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (W₁ × (ι × V)) × (ι × V × W₂) :=
      { toFun := fun (i, v, w₁, w₂, i', v') => ((w₁, i', v'), (i, v, w₂))
        invFun := fun ((w₁, i', v'), (i, v, w₂)) => (i, v, w₁, w₂, i', v')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') =>
        (U (sliceRightSeq ψ w₁ i' v')).ofLp (i, v, w₂) :
          ValueState ι V (W₁ × W₂ × (ι × V)))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q : (W₁ × (ι × V)) × (ι × V × W₂) =>
            ‖(U (sliceRightSeq ψ q.1.1 q.1.2.1 q.1.2.2)).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      conv_rhs =>
        rw [Fintype.sum_equiv e _
          (fun q : (W₁ × (ι × V)) × (ι × V × W₂) =>
            ‖(sliceRightSeq ψ q.1.1 q.1.2.1 q.1.2.2).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ⟨w₁, i', v'⟩ _ => ?_
      have h := congrArg (· ^ 2) (U.norm_map (sliceRightSeq ψ w₁ i' v'))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def tensorLeftRight {ι V W₁ W₂ : Type*}
    (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂) :
    ValueState ι V (W₁ × W₂ × (ι × V)) :=
  WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') => φ₁.ofLp (i, v, w₁) * φ₂.ofLp (i', v', w₂)

private noncomputable def tensorRightLeft {ι V W₁ W₂ : Type*}
    (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂) :
    ValueState ι V (W₁ × W₂ × (ι × V)) :=
  WithLp.toLp 2 fun (i, v, w₁, w₂, i', v') => φ₁.ofLp (i', v', w₁) * φ₂.ofLp (i, v, w₂)

/-- Sequential tensor-product composition for families of quantum value-query algorithms: given
`G`-indexed families `U₁ g` (`T₁` queries from `ψ₁`) and `U₂ g` (`T₂` queries from `ψ₂`), produces
a single initial state `ψ₀` (independent of `g`) and a family `U g` making `T₁ + T₂` queries whose
final amplitude is the exact product of the two `g`-indexed final amplitudes. -/
theorem exists_seq_value_family {G ι V W₁ W₂ α : Type*} [Fintype ι] [Fintype V] [Fintype W₁]
    [Fintype W₂]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U₁ : G → ℕ → ValueState ι V W₁ →ₗᵢ[ℂ] ValueState ι V W₁)
    (ψ₁ : ValueState ι V W₁) (T₁ : ℕ)
    (U₂ : G → ℕ → ValueState ι V W₂ →ₗᵢ[ℂ] ValueState ι V W₂)
    (ψ₂ : ValueState ι V W₂) (T₂ : ℕ) :
    ∃ (ψ₀ : ValueState ι V (W₁ × W₂ × (ι × V)))
      (U : G → ℕ → ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
        ValueState ι V (W₁ × W₂ × (ι × V))),
      ‖ψ₀‖ = ‖ψ₁‖ * ‖ψ₂‖ ∧
        ∀ (g : G) (x : ι → α) (i : ι) (v : V) (w₁ : W₁) (w₂ : W₂) (i' : ι) (v' : V),
          (runValue step (U g) ψ₀ x (T₁ + T₂)).ofLp (i, v, w₁, w₂, i', v') =
            (runValue step (U₁ g) ψ₁ x T₁).ofLp (i', v', w₁) *
              (runValue step (U₂ g) ψ₂ x T₂).ofLp (i, v, w₂) := by
  let swapIso : ValueState ι V (W₁ × W₂ × (ι × V)) ≃ₗᵢ[ℂ]
      ValueState ι V (W₁ × W₂ × (ι × V)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapActivePerm
  let U : G → ℕ → ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
      ValueState ι V (W₁ × W₂ × (ι × V)) := fun g t =>
    if t < T₁ then liftLeftSeq (U₁ g t)
    else if t = T₁ then
      (liftRightSeq (U₂ g 0)).comp (swapIso.toLinearIsometry.comp (liftLeftSeq (U₁ g T₁)))
    else liftRightSeq (U₂ g (t - T₁))
  let ψ₀ := tensorLeftRight ψ₁ ψ₂
  have hnorm : ‖ψ₀‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
    let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (ι × V × W₁) × (ι × V × W₂) :=
      { toFun := fun (i, v, w₁, w₂, i', v') => ((i, v, w₁), (i', v', w₂))
        invFun := fun ((i, v, w₁), (i', v', w₂)) => (i, v, w₁, w₂, i', v')
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖ψ₀‖ ^ 2 = (‖ψ₁‖ * ‖ψ₂‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc
        ∑ p : ι × V × (W₁ × W₂ × (ι × V)), ‖ψ₀.ofLp p‖ ^ 2
            = ∑ q : (ι × V × W₁) × (ι × V × W₂), ‖ψ₁.ofLp q.1 * ψ₂.ofLp q.2‖ ^ 2 :=
              Fintype.sum_equiv e _ _ fun ⟨_, _, _, _, _, _⟩ => rfl
        _ = ∑ q₁ : ι × V × W₁, ∑ q₂ : ι × V × W₂, ‖ψ₁.ofLp q₁‖ ^ 2 * ‖ψ₂.ofLp q₂‖ ^ 2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
              rw [norm_mul, mul_pow]
        _ = (∑ q₁ : ι × V × W₁, ‖ψ₁.ofLp q₁‖ ^ 2) * ∑ q₂ : ι × V × W₂, ‖ψ₂.ofLp q₂‖ ^ 2 := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  have hliftL : ∀ (V₁ : ValueState ι V W₁ →ₗᵢ[ℂ] ValueState ι V W₁)
      (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂),
      liftLeftSeq V₁ (tensorLeftRight φ₁ φ₂) = tensorLeftRight (V₁ φ₁) φ₂ := by
    intro V₁ φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hslice : sliceLeftSeq (tensorLeftRight φ₁ φ₂) w₂ i' v' = φ₂.ofLp (i', v', w₂) • φ₁ := by
      ext ⟨i₀, v₀, w₀⟩
      change φ₁.ofLp (i₀, v₀, w₀) * φ₂.ofLp (i', v', w₂) = _
      simp [mul_comm]
    change (V₁ (sliceLeftSeq (tensorLeftRight φ₁ φ₂) w₂ i' v')).ofLp (i, v, w₁) =
      (V₁ φ₁).ofLp (i, v, w₁) * φ₂.ofLp (i', v', w₂)
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hliftR : ∀ (V₂ : ValueState ι V W₂ →ₗᵢ[ℂ] ValueState ι V W₂)
      (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂),
      liftRightSeq V₂ (tensorRightLeft φ₁ φ₂) = tensorRightLeft φ₁ (V₂ φ₂) := by
    intro V₂ φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    have hslice : sliceRightSeq (tensorRightLeft φ₁ φ₂) w₁ i' v' = φ₁.ofLp (i', v', w₁) • φ₂ := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (V₂ (sliceRightSeq (tensorRightLeft φ₁ φ₂) w₁ i' v')).ofLp (i, v, w₂) =
      φ₁.ofLp (i', v', w₁) * (V₂ φ₂).ofLp (i, v, w₂)
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hvoL : ∀ (x : ι → α) (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂),
      valueOracle step x (tensorLeftRight φ₁ φ₂) =
        tensorLeftRight (valueOracle step x φ₁) φ₂ := by
    intro x φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    rw [valueOracle_apply]
    have hslice : (WithLp.toLp 2 fun v₀ =>
        (tensorLeftRight φ₁ φ₂).ofLp (i, v₀, w₁, w₂, i', v') : EuclideanSpace ℂ V) =
        φ₂.ofLp (i', v', w₂) • WithLp.toLp 2 fun v₀ => φ₁.ofLp (i, v₀, w₁) := by
      ext v₀
      change φ₁.ofLp (i, v₀, w₁) * φ₂.ofLp (i', v', w₂) = _
      simp [mul_comm]
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    change _ = (valueOracle step x φ₁).ofLp (i, v, w₁) * φ₂.ofLp (i', v', w₂)
    rw [valueOracle_apply]
  have hvoR : ∀ (x : ι → α) (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂),
      valueOracle step x (tensorRightLeft φ₁ φ₂) =
        tensorRightLeft φ₁ (valueOracle step x φ₂) := by
    intro x φ₁ φ₂
    ext ⟨i, v, w₁, w₂, i', v'⟩
    rw [valueOracle_apply]
    have hslice : (WithLp.toLp 2 fun v₀ =>
        (tensorRightLeft φ₁ φ₂).ofLp (i, v₀, w₁, w₂, i', v') : EuclideanSpace ℂ V) =
        φ₁.ofLp (i', v', w₁) • WithLp.toLp 2 fun v₀ => φ₂.ofLp (i, v₀, w₂) := by
      ext v₀; rfl
    rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
    change _ = φ₁.ofLp (i', v', w₁) * (valueOracle step x φ₂).ofLp (i, v, w₂)
    rw [valueOracle_apply]
  have hswap : ∀ (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂),
      swapIso (tensorLeftRight φ₁ φ₂) = tensorRightLeft φ₁ φ₂ := fun _ _ => rfl
  refine ⟨ψ₀, U, hnorm, fun g x => ?_⟩
  have hphase1 : ∀ t ≤ T₁, runValue step (U g) ψ₀ x t =
      if t < T₁ then tensorLeftRight (runValue step (U₁ g) ψ₁ x t) ψ₂
      else tensorRightLeft (runValue step (U₁ g) ψ₁ x T₁) (U₂ g 0 ψ₂) := by
    intro t
    induction t with
    | zero =>
      intro _
      rcases Nat.eq_zero_or_pos T₁ with h0 | hpos
      · subst h0
        simp only [runValue, U, lt_irrefl, ite_false, ite_true, ψ₀]
        rw [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hliftL, hswap, hliftR]
      · simp only [runValue, U, hpos, ite_true, ψ₀, hliftL]
    | succ t ih =>
      intro ht
      have hlt : t < T₁ := by omega
      rw [runValue, ih hlt.le]
      simp only [hlt, ite_true, hvoL]
      by_cases hlt' : t + 1 < T₁
      · simp only [hlt', ite_true, U, hliftL, runValue]
      · have heq : t + 1 = T₁ := by omega
        subst heq
        simp only [lt_irrefl, ite_false, ite_true, U, runValue]
        rw [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hliftL, hswap, hliftR]
  have hphase2 : ∀ s, runValue step (U g) ψ₀ x (T₁ + s) =
      tensorRightLeft (runValue step (U₁ g) ψ₁ x T₁)
        (runValue step (U₂ g) ψ₂ x s) := by
    intro s
    induction s with
    | zero =>
      simpa only [Nat.add_zero, lt_irrefl, ite_false, runValue] using hphase1 T₁ le_rfl
    | succ s ih =>
      have hnotlt : ¬(T₁ + s + 1 < T₁) := by omega
      have hne : T₁ + s + 1 ≠ T₁ := by omega
      have hsub : T₁ + s + 1 - T₁ = s + 1 := by omega
      rw [← Nat.add_assoc, runValue, ih, hvoR]
      simp only [U, hnotlt, hne, ite_false, hsub, hliftR, runValue]
  intro i v w₁ w₂ i' v'
  rw [hphase2 T₂]
  rfl

/-- Sequential tensor-product composition for two value-query algorithms: runs `T₁`-query
`(U₁, ψ₁)` and `T₂`-query `(U₂, ψ₂)` in `T₁ + T₂` queries on workspace `W₁ × W₂ × (ι × V)`
with exact product final amplitudes. -/
theorem exists_seq_value {ι V W₁ W₂ α : Type*} [Fintype ι] [Fintype V] [Fintype W₁] [Fintype W₂]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U₁ : ℕ → ValueState ι V W₁ →ₗᵢ[ℂ] ValueState ι V W₁)
    (ψ₁ : ValueState ι V W₁) (T₁ : ℕ)
    (U₂ : ℕ → ValueState ι V W₂ →ₗᵢ[ℂ] ValueState ι V W₂)
    (ψ₂ : ValueState ι V W₂) (T₂ : ℕ) :
    ∃ (U : ℕ → ValueState ι V (W₁ × W₂ × (ι × V)) →ₗᵢ[ℂ]
        ValueState ι V (W₁ × W₂ × (ι × V)))
      (ψ₀ : ValueState ι V (W₁ × W₂ × (ι × V))),
      ‖ψ₀‖ = ‖ψ₁‖ * ‖ψ₂‖ ∧
        ∀ (x : ι → α) (i : ι) (v : V) (w₁ : W₁) (w₂ : W₂) (i' : ι) (v' : V),
          (runValue step U ψ₀ x (T₁ + T₂)).ofLp (i, v, w₁, w₂, i', v') =
            (runValue step U₁ ψ₁ x T₁).ofLp (i', v', w₁) *
              (runValue step U₂ ψ₂ x T₂).ofLp (i, v, w₂) := by
  obtain ⟨ψ₀, U, hnorm, hamp⟩ := exists_seq_value_family step
    (fun (_ : Unit) => U₁) ψ₁ T₁ (fun (_ : Unit) => U₂) ψ₂ T₂
  exact ⟨U (), ψ₀, hnorm, hamp ()⟩

/-- Product measurement probability identity for sequentially composed value-query states. -/
theorem measureProb_seq_value {ι V W₁ W₂ : Type*} [Fintype ι] [Fintype V]
    [Fintype W₁] [Fintype W₂] [DecidableEq ι] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    (φ₁ : ValueState ι V W₁) (φ₂ : ValueState ι V W₂)
    (ψ : ValueState ι V (W₁ × W₂ × (ι × V)))
    (hψ : ∀ i v w₁ w₂ i' v',
      ψ.ofLp (i, v, w₁, w₂, i', v') = φ₁.ofLp (i', v', w₁) * φ₂.ofLp (i, v, w₂))
    (S₁ : Finset (ι × V × W₁)) (S₂ : Finset (ι × V × W₂)) :
    measureProb ψ (Finset.univ.filter fun q =>
        (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1) ∈ S₁ ∧ (q.1, q.2.1, q.2.2.2.1) ∈ S₂) =
      measureProb φ₁ S₁ * measureProb φ₂ S₂ := by
  let e : (ι × V × (W₁ × W₂ × (ι × V))) ≃ (ι × V × W₁) × (ι × V × W₂) :=
    { toFun := fun (i, v, w₁, w₂, i', v') => ((i', v', w₁), (i, v, w₂))
      invFun := fun ((i', v', w₁), (i, v, w₂)) => (i, v, w₁, w₂, i', v')
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [measureProb]
  rw [Finset.sum_filter,
    Fintype.sum_equiv e _
      (fun p : (ι × V × W₁) × (ι × V × W₂) =>
        if p.1 ∈ S₁ ∧ p.2 ∈ S₂ then ‖φ₁.ofLp p.1‖ ^ 2 * ‖φ₂.ofLp p.2‖ ^ 2 else 0)
      (fun ⟨i, v, w₁, w₂, i', v'⟩ => by
        simp only [e, Equiv.coe_fn_mk]
        rw [hψ, norm_mul, mul_pow]),
    Fintype.sum_prod_type]
  have hfac : ∀ a : ι × V × W₁,
      ∑ b : ι × V × W₂,
        (if a ∈ S₁ ∧ b ∈ S₂ then ‖φ₁.ofLp a‖ ^ 2 * ‖φ₂.ofLp b‖ ^ 2 else 0) =
      (if a ∈ S₁ then ‖φ₁.ofLp a‖ ^ 2 else 0) *
        ∑ b : ι × V × W₂, if b ∈ S₂ then ‖φ₂.ofLp b‖ ^ 2 else 0 := fun a => by
    by_cases ha : a ∈ S₁
    · simp only [ha, true_and, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    · simp [ha]
  simp_rw [hfac, ← Finset.sum_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-! ### Independent Repetition (`PMF.iid`) and Majority Amplification -/

/-- Reindex any finite workspace `W` of a value-query algorithm to `Fin (Fintype.card W)`
without altering query count or `measureOut` output distribution. -/
theorem exists_fin_workspace_value {ι V W α β : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → β) :
    ∃ (m : ℕ)
      (U' : ℕ → ValueState ι V (Fin m) →ₗᵢ[ℂ] ValueState ι V (Fin m))
      (ψ₀' : ValueState ι V (Fin m)) (out' : ι × V × Fin m → β)
      (hψ₀' : ‖ψ₀'‖ = 1),
      ∀ (x : ι → α),
        measureOut (runValue step U' ψ₀' x T)
            (by rw [norm_runValue, hψ₀']) out' =
          measureOut (runValue step U ψ₀ x T)
            (by rw [norm_runValue, hψ₀]) out := by
  classical
  let eW := Fintype.equivFin W
  let m := Fintype.card W
  let eState : (ι × V × W) ≃ (ι × V × Fin m) :=
    Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl V) eW)
  let iso : ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let U' : ℕ → ValueState ι V (Fin m) →ₗᵢ[ℂ] ValueState ι V (Fin m) :=
    fun t => iso.toLinearIsometry.comp ((U t).comp iso.symm.toLinearIsometry)
  let ψ₀' := iso ψ₀
  have hψ₀' : ‖ψ₀'‖ = 1 := (iso.norm_map ψ₀).trans hψ₀
  let out' : ι × V × Fin m → β := fun p => out (eState.symm p)
  have horacle (x : ι → α) (φ : ValueState ι V W) :
      valueOracle step x (iso φ) = iso (valueOracle step x φ) := by
    ext ⟨i, v, w'⟩
    have hslice : (WithLp.toLp 2 fun v' => (iso φ).ofLp (i, v', w')) =
        WithLp.toLp 2 fun v' => φ.ofLp (i, v', eW.symm w') := rfl
    change (valueOracle step x (iso φ)).ofLp (i, v, w') =
      (valueOracle step x φ).ofLp (eState.symm (i, v, w'))
    rw [valueOracle_apply, hslice, valueOracle_apply]
    rfl
  have hrun (x : ι → α) (t : ℕ) :
      runValue step U' ψ₀' x t = iso (runValue step U ψ₀ x t) := by
    induction t with
    | zero => simp [runValue, U', ψ₀']
    | succ t ih =>
      simp only [runValue, ih, horacle, U', LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
  refine ⟨m, U', ψ₀', out', hψ₀', fun x => ?_⟩
  ext b
  rw [measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb]
  congr 1
  simp only [measureProb, hrun, Finset.sum_filter]
  have hiso : ∀ (ψ : ValueState ι V W) p,
      (iso ψ).ofLp p = ψ.ofLp (eState.symm p) := fun _ _ => rfl
  refine Fintype.sum_equiv eState.symm _
    (fun q => if out q = b then ‖(runValue step U ψ₀ x T).ofLp q‖ ^ 2 else 0)
    fun p => by simp only [out', hiso]

/-- Independent `k`-fold repetition of a value-query algorithm: repeats a `T`-query algorithm `k`
times in `k * T` queries with exact `PMF.iid` output distribution. -/
theorem exists_repeat_value {ι V W α β : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Nonempty ι] [Nonempty V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → β) :
    ∀ k : ℕ, ∃ (m : ℕ)
      (Uk : ℕ → ValueState ι V (Fin m) →ₗᵢ[ℂ] ValueState ι V (Fin m))
      (ψk : ValueState ι V (Fin m)) (outk : ι × V × Fin m → Fin k → β)
      (hψk : ‖ψk‖ = 1),
      ∀ (x : ι → α),
        measureOut (runValue step Uk ψk x (k * T))
            (by rw [norm_runValue, hψk]) outk =
          PMF.iid (measureOut (runValue step U ψ₀ x T)
            (by rw [norm_runValue, hψ₀]) out) k := by
  classical
  intro k
  induction k with
  | zero =>
    let i₀ : ι := Classical.arbitrary ι
    let v₀ : V := Classical.arbitrary V
    have hnorm0 : ‖(ket (i₀, v₀, (0 : Fin 1)) : ValueState ι V (Fin 1))‖ = 1 :=
      norm_ket _
    refine ⟨1, fun _ => LinearIsometry.id, ket (i₀, v₀, (0 : Fin 1)),
      fun _ => Fin.elim0, hnorm0, fun x => ?_⟩
    ext v
    have hv : v = Fin.elim0 := funext fun j => j.elim0
    subst hv
    simp only [Nat.zero_mul, runValue, PMF.iid_apply, Fin.prod_univ_zero]
    rw [measureOut_eq_ofReal_measureProb, LinearIsometry.id_apply, measureProb_ket]
    simp
  | succ k ih =>
    obtain ⟨mk, Uk, ψk, outk, hψk, hiid⟩ := ih
    obtain ⟨Useq, ψseq, hnorm, hamp⟩ := exists_seq_value step U ψ₀ T Uk ψk (k * T)
    have hψseq : ‖ψseq‖ = 1 := by rw [hnorm, hψ₀, hψk, one_mul]
    let out_seq : ι × V × (W × Fin mk × (ι × V)) → Fin (k + 1) → β :=
      fun q => Fin.cons (out (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1))
        (outk (q.1, q.2.1, q.2.2.2.1))
    obtain ⟨m', U', ψ', out', hψ', heq'⟩ :=
      exists_fin_workspace_value step Useq ψseq hψseq ((k + 1) * T) out_seq
    refine ⟨m', U', ψ', out', hψ', fun x => ?_⟩
    rw [heq' x]
    ext v
    have hmul : (k + 1) * T = T + k * T := by ring
    have hrun_eq : runValue step Useq ψseq x ((k + 1) * T) =
        runValue step Useq ψseq x (T + k * T) := by rw [hmul]
    rw [PMF.iid_apply, Fin.prod_univ_succ, ← PMF.iid_apply, ← hiid x]
    rw [measureOut_eq_ofReal_measureProb, measureOut_eq_ofReal_measureProb,
      measureOut_eq_ofReal_measureProb,
      ← ENNReal.ofReal_mul (measureProb_nonneg _ _)]
    congr 1
    rw [hrun_eq]
    let S₁ : Finset (ι × V × W) := Finset.univ.filter fun p => out p = v 0
    let S₂ : Finset (ι × V × Fin mk) := Finset.univ.filter fun p => outk p = Fin.tail v
    have hfilt : (Finset.univ.filter fun q : ι × V × (W × Fin mk × (ι × V)) =>
        out_seq q = v) =
        Finset.univ.filter fun q =>
          (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1) ∈ S₁ ∧ (q.1, q.2.1, q.2.2.2.1) ∈ S₂ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, out_seq]
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0,
          funext fun j => by simpa [Fin.tail] using congrFun h j.succ⟩
      · rintro ⟨h0, ht⟩
        funext j
        cases j using Fin.cases with
        | zero => simpa using h0
        | succ j => simpa [Fin.tail] using congrFun ht j
    rw [hfilt]
    exact measureProb_seq_value _ _ _ (hamp x) S₁ S₂

/-- Boolean majority amplification for value-query algorithms: repeating a `T`-query
Boolean-output algorithm with error `≤ 1 / 3` `2 * r` times and taking strict majority reduces
error to at most `(8 / 9) ^ r` in `(2 * r) * T` queries. -/
theorem exists_amplify_value_bool {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Nonempty ι] [Nonempty V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : ι × V × W → Bool) (g : (ι → α) → Bool)
    (hcorr : ∀ x, ENNReal.ofReal (1 - (1 / 3 : ℝ)) ≤
      measureOut (runValue step U ψ₀ x T)
        (by rw [norm_runValue, hψ₀]) out (g x))
    (r : ℕ) :
    ∃ (m : ℕ)
      (Ur : ℕ → ValueState ι V (Fin m) →ₗᵢ[ℂ] ValueState ι V (Fin m))
      (ψr : ValueState ι V (Fin m)) (outr : ι × V × Fin m → Bool)
      (hψr : ‖ψr‖ = 1),
      ∀ x, ENNReal.ofReal (1 - (8 / 9 : ℝ) ^ r) ≤
        measureOut (runValue step Ur ψr x ((2 * r) * T))
          (by rw [norm_runValue, hψr]) outr (g x) := by
  classical
  have hbool_sum : ∀ p : PMF Bool, (p true).toReal + (p false).toReal = 1 := fun p => by
    have h := p.tsum_coe
    rw [tsum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h'
    linarith
  obtain ⟨m, Ur, ψr, out_vec, hψr, hiid⟩ :=
    exists_repeat_value step U ψ₀ hψ₀ T out (2 * r)
  refine ⟨m, Ur, ψr, fun q => strictMaj (out_vec q), hψr, fun x => ?_⟩
  set φ := runValue step U ψ₀ x T
  have hφ : ‖φ‖ = 1 := by rw [norm_runValue, hψ₀]
  set φr := runValue step Ur ψr x ((2 * r) * T)
  have hφr : ‖φr‖ = 1 := by rw [norm_runValue, hψr]
  let p1 : PMF Bool := measureOut φ hφ out
  let q1 : PMF Bool := p1.map fun b => decide (b ≠ g x)
  have hq1_true : (q1 true).toReal ≤ 1 / 3 := by
    have hp1_sum : (p1 true).toReal + (p1 false).toReal = 1 := hbool_sum p1
    have hq1_eq : q1 true = p1 (!(g x)) := by
      rw [PMF.map_apply, tsum_eq_single (!(g x))]
      · cases g x <;> simp
      · intro b hb
        have hbg : b = g x := by revert hb; cases b <;> cases g x <;> decide
        simp [hbg]
    have hgx : (1 - (1 / 3 : ℝ)) ≤ (p1 (g x)).toReal := by
      have h := ENNReal.toReal_mono (PMF.apply_ne_top p1 (g x)) (hcorr x)
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    rw [hq1_eq]
    cases hg : g x <;> rw [hg] at hgx <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  have htail := PMF.iid_card_ge_le (q := q1) hq1_true (by norm_num) r
  rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num] at htail
  have hmap_out : measureOut φr hφr (fun q => strictMaj (out_vec q)) =
      (PMF.iid p1 (2 * r)).map strictMaj := by
    rw [← hiid x]
    ext b
    rw [PMF.map_apply, measureOut_eq_ofReal_measureProb, tsum_fintype]
    have hsum1 : measureProb φr (Finset.univ.filter fun q => strictMaj (out_vec q) = b) =
        ∑ v : Fin (2 * r) → Bool,
          if b = strictMaj v then
            measureProb φr (Finset.univ.filter fun q => out_vec q = v)
          else 0 := by
      simp only [measureProb, Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (g := out_vec) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : b = strictMaj v
      · simp only [hv, ite_true, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : out_vec q = v <;> simp [hq]
      · simp only [hv, ite_false]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq' := (Finset.mem_filter.mp hq).2
        have hne : strictMaj (out_vec q) ≠ b := by rw [hq']; exact Ne.symm hv
        simp [hne]
    rw [hsum1, ENNReal.ofReal_sum_of_nonneg (fun v _ => by
      split_ifs
      · exact measureProb_nonneg _ _
      · exact le_rfl)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [measureOut_eq_ofReal_measureProb]
    by_cases hv : b = strictMaj v
    · simp only [hv, ite_true]
      rfl
    · simp only [hv, ite_false, ENNReal.ofReal_zero]
  have herr_le : (((PMF.iid p1 (2 * r)).map strictMaj) (!(g x))).toReal ≤ (8 / 9 : ℝ) ^ r := by
    have hpre : strictMaj (r := r) ⁻¹' {!(g x)} ⊆
        (fun (v : Fin (2 * r) → Bool) i => decide (v i ≠ g x)) ⁻¹'
          {u : Fin (2 * r) → Bool | r ≤ (Finset.univ.filter fun i => u i = true).card} := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hv ⊢
      have hne : strictMaj v ≠ g x := by rw [hv]; cases g x <;> decide
      simpa using card_ne_ge_of_strictMaj_ne hne
    calc
      (((PMF.iid p1 (2 * r)).map strictMaj) (!(g x))).toReal
          = (((PMF.iid p1 (2 * r)).map strictMaj).toOuterMeasure {!(g x)}).toReal := by
            rw [PMF.toOuterMeasure_apply_singleton]
      _ = ((PMF.iid p1 (2 * r)).toOuterMeasure (strictMaj ⁻¹' {!(g x)})).toReal := by
            rw [PMF.toOuterMeasure_map_apply]
      _ ≤ ((PMF.iid p1 (2 * r)).toOuterMeasure
            ((fun (v : Fin (2 * r) → Bool) i => decide (v i ≠ g x)) ⁻¹'
              {u : Fin (2 * r) → Bool |
                r ≤ (Finset.univ.filter fun i => u i = true).card})).toReal := by
            refine ENNReal.toReal_mono ?_ ((PMF.iid p1 (2 * r)).toOuterMeasure.mono hpre)
            have hle1 : (PMF.iid p1 (2 * r)).toOuterMeasure
                ((fun (v : Fin (2 * r) → Bool) i => decide (v i ≠ g x)) ⁻¹'
                  {u : Fin (2 * r) → Bool |
                    r ≤ (Finset.univ.filter fun i => u i = true).card}) ≤ 1 := by
              calc
                (PMF.iid p1 (2 * r)).toOuterMeasure _
                    ≤ (PMF.iid p1 (2 * r)).toOuterMeasure Set.univ :=
                      (PMF.iid p1 (2 * r)).toOuterMeasure.mono (Set.subset_univ _)
                _ = 1 := by
                    rw [← (PMF.iid p1 (2 * r)).tsum_coe, tsum_fintype]
                    simp
            exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      _ = ((PMF.iid q1 (2 * r)).toOuterMeasure
            {u : Fin (2 * r) → Bool |
              r ≤ (Finset.univ.filter fun i => u i = true).card}).toReal := by
            rw [PMF.iid_map, PMF.toOuterMeasure_map_apply]
      _ ≤ (8 / 9 : ℝ) ^ r := htail
  rw [hmap_out]
  let m := (PMF.iid p1 (2 * r)).map strictMaj
  have hsum_m : (m true).toReal + (m false).toReal = 1 := hbool_sum m
  have hgood : 1 - (8 / 9 : ℝ) ^ r ≤ (m (g x)).toReal := by
    cases hg : g x <;> rw [hg] at herr_le <;> simp only [Bool.not_false,
      Bool.not_true] at herr_le <;>
      linarith
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top m (g x))]
  exact ENNReal.ofReal_le_ofReal hgood

/-! ### Classical-Register Controlled Value-Query Algorithms -/

/-- Extract the slice of a `ValueState ι V (W × G)` at classical register value `g : G`. -/
noncomputable def sliceValue {ι V W G : Type*} (g : G)
    (ψ : ValueState ι V (W × G)) : ValueState ι V W :=
  WithLp.toLp 2 fun (i, v, w) => ψ.ofLp (i, v, w, g)

/-- Coordinate formula for `sliceValue`. -/
@[simp]
theorem sliceValue_apply {ι V W G : Type*} (g : G) (ψ : ValueState ι V (W × G))
    (i : ι) (v : V) (w : W) :
    (sliceValue g ψ).ofLp (i, v, w) = ψ.ofLp (i, v, w, g) := by rfl

/-- Apply a `G`-controlled family of isometries `U g` to the `ValueState ι V W` factor of
`ValueState ι V (W × G)`, leaving the classical control register `G` untouched. -/
noncomputable def controlledValue {ι V W G : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype G]
    (U : G → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
    ValueState ι V (W × G) →ₗᵢ[ℂ] ValueState ι V (W × G) where
  toFun ψ := WithLp.toLp 2 fun (i, v, w, g) => (U g (sliceValue g ψ)).ofLp (i, v, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w, g⟩
    have hlin : sliceValue g (ψ₁ + ψ₂) = sliceValue g ψ₁ + sliceValue g ψ₂ := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U g (sliceValue g (ψ₁ + ψ₂))).ofLp (i, v, w) =
      (U g (sliceValue g ψ₁)).ofLp (i, v, w) + (U g (sliceValue g ψ₂)).ofLp (i, v, w)
    rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨i, v, w, g⟩
    have hlin : sliceValue g (r • ψ) = r • sliceValue g ψ := by
      ext ⟨i₀, v₀, w₀⟩; rfl
    change (U g (sliceValue g (r • ψ))).ofLp (i, v, w) =
      r * (U g (sliceValue g ψ)).ofLp (i, v, w)
    rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    let e : (ι × V × (W × G)) ≃ G × (ι × V × W) :=
      { toFun := fun (i, v, w, g) => (g, (i, v, w))
        invFun := fun (g, (i, v, w)) => (i, v, w, g)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsq : ‖(WithLp.toLp 2 fun (i, v, w, g) => (U g (sliceValue g ψ)).ofLp (i, v, w) :
        ValueState ι V (W × G))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q : G × (ι × V × W) => ‖(U q.1 (sliceValue q.1 ψ)).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _⟩ => rfl)]
      conv_rhs =>
        rw [Fintype.sum_equiv e _
          (fun q : G × (ι × V × W) => ‖(sliceValue q.1 ψ).ofLp q.2‖ ^ 2)
          (fun ⟨_, _, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      have h := congrArg (· ^ 2) ((U g).norm_map (sliceValue g ψ))
      simpa only [EuclideanSpace.norm_sq_eq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Slicing a `controlledValue` state applies the corresponding controlled isometry. -/
theorem sliceValue_controlledValue {ι V W G : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Fintype G] (U : G → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (g : G) (ψ : ValueState ι V (W × G)) :
    sliceValue g (controlledValue U ψ) = U g (sliceValue g ψ) := by
  ext ⟨i, v, w⟩; rfl

/-- Slicing commutes with `valueOracle`. -/
theorem sliceValue_valueOracle {ι V W G α : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype G]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (x : ι → α) (g : G) (ψ : ValueState ι V (W × G)) :
    sliceValue g (valueOracle step x ψ) =
      valueOracle step x (sliceValue g ψ) := by
  ext ⟨i, v, w⟩
  change (valueOracle step x ψ).ofLp (i, v, w, g) =
    (valueOracle step x (sliceValue g ψ)).ofLp (i, v, w)
  rw [valueOracle_apply, valueOracle_apply]
  rfl

/-- Running a `G`-controlled value-query algorithm executes slice-by-slice on each control value. -/
theorem sliceValue_runValue_controlledValue {ι V W G α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [Fintype G] (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : G → ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V (W × G)) (x : ι → α) (g : G) (T : ℕ) :
    sliceValue g (runValue step (fun t => controlledValue (fun h => U h t)) ψ₀ x T) =
      runValue step (U g) (sliceValue g ψ₀) x T := by
  induction T with
  | zero =>
    simp only [runValue, sliceValue_controlledValue]
  | succ t ih =>
    simp only [runValue, sliceValue_controlledValue, sliceValue_valueOracle, ih]

end Cslib.Quantum
