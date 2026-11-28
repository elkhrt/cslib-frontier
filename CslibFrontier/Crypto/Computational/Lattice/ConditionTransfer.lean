/-
Copyright (c) 2026 The CslibFrontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The CslibFrontier contributors
-/
module

public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector

/-!
# Condition-Number Approximation Transfer and Covering Bounds for Lattice Problems

Continuous linear equivalences `T : E ≃L[ℝ] F` between real normed spaces distort vector norms by at
most their operator condition number `κ(T) = ‖(T : E →L[ℝ] F)‖ · ‖(T.symm : F →L[ℝ] E)‖`. When `T`
maps a source `ℤ`-lattice `L₁ ⊆ E` onto a target `ℤ`-lattice `L₂ ⊆ F`, approximate solutions to
worst-case lattice problems on `L₁` transfer directly to approximate solutions on `L₂` with
approximation factor multiplied by `κ(T)`:

* **Shortest Vector Problem (`SVP_γ`)**: `T` sends any `γ`-`SVP` solution on `L₁` to a
  `(κ(T) · γ)`-`SVP` solution on `L₂`.
* **Generalized and Shortest Independent Vectors Problems (`GIVP^φ_γ`, `SIVP_γ`)**: `T` sends any
  `γ`-`SIVP` family on `L₁` to a `(κ(T) · γ)`-`SIVP` family on `L₂`.
* **Unique Shortest Vector Problem (`USVP_γ`)**: under the strict gap promise
  `κ(T) · γ · λ₁(L₂) < λ₂(L₂)` (`γ ≥ 1`), `T` sends any exact shortest vector of `L₁` to an exact
  shortest vector of `L₂` without approximation loss.
* **Closest Vector Problem (`CVP_γ`)**: `T` sends any `γ`-`CVP` solution on `L₁` for target
  `T.symm t` to a `(κ(T) · γ)`-`CVP` solution on `L₂` for target `t`, and on any full-rank discrete
  lattice in a finite-dimensional normed space the covering radius is at most `dim(E) · λ_n(L)`.
* **Integrality Gap Exactness**: when `q`-th powers of lattice vector norms lie in `ℕ` and
  `γ ^ q = s / t`, choosing `κ ^ q < 1 + (s · λ ^ q)⁻¹` forces every `(κ · γ)`-approximate solution
  to satisfy the exact `γ` bound.
-/

public section

open Module Cslib.Crypto

namespace CslibFrontier.Crypto.Lattice

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator condition number `‖T‖ · ‖T⁻¹‖` of a continuous linear equivalence `T : E ≃L[ℝ] F`. -/
noncomputable def equivConditionNumber (T : E ≃L[ℝ] F) : ℝ :=
  ‖(T : E →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] E)‖

/-- `equivConditionNumber T` is always nonnegative. -/
theorem equivConditionNumber_nonneg (T : E ≃L[ℝ] F) : 0 ≤ equivConditionNumber T :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Symmetry of the operator condition number under inversion: `κ(T⁻¹) = κ(T)`. -/
theorem equivConditionNumber_symm (T : E ≃L[ℝ] F) :
    equivConditionNumber T.symm = equivConditionNumber T :=
  mul_comm _ _

/-- Strict gap promise `1 ≤ γ ∧ γ · λ₁(L) < λ₂(L)` for the unique shortest vector problem. -/
def USVPPromise (γ : ℝ) (L : Submodule ℤ E) : Prop :=
  1 ≤ γ ∧ γ * ZLattice.minimum L < ZLattice.successiveMinimum L 2

/-- Distance `inf_{u ∈ L} ‖u - t‖` from a target vector `t` to a `ℤ`-submodule `L`. -/
noncomputable def distToSubmodule (L : Submodule ℤ E) (t : E) : ℝ :=
  sInf ((fun u : E ↦ ‖u - t‖) '' (L : Set E))

omit [NormedSpace ℝ E] in
/-- `distToSubmodule L t` is nonnegative. -/
theorem distToSubmodule_nonneg (L : Submodule ℤ E) (t : E) : 0 ≤ distToSubmodule L t :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _)

omit [NormedSpace ℝ E] in
/-- Every vector `u ∈ L` satisfies `distToSubmodule L t ≤ ‖u - t‖`. -/
theorem distToSubmodule_le_norm_sub {L : Submodule ℤ E} {u : E} (hu : u ∈ L) (t : E) :
    distToSubmodule L t ≤ ‖u - t‖ :=
  csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu, rfl⟩

/-- Approximate Closest Vector Problem `CVP_γ`: find `v ∈ L` within factor `γ` of
`distToSubmodule L t`. -/
structure CVP.IsSolution (γ : ℝ) (L : Submodule ℤ E) (t v : E) : Prop where
  mem : v ∈ L
  dist_le : ‖v - t‖ ≤ γ * distToSubmodule L t

end Definitions

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Comparing first minima along a continuous linear equivalence mapping `L₁` bijectively onto `L₂`:
`λ₁(L₁) ≤ ‖T⁻¹‖ · λ₁(L₂)`. -/
theorem minimum_le_opNorm_symm_mul [ProperSpace F] (T : E ≃L[ℝ] F)
    {L₁ : Submodule ℤ E} {L₂ : Submodule ℤ F} [DiscreteTopology L₂]
    (hmap_fwd : ∀ u ∈ L₁, T u ∈ L₂) (hmap_inv : ∀ w ∈ L₂, T.symm w ∈ L₁) :
    ZLattice.minimum L₁ ≤ ‖(T.symm : F →L[ℝ] E)‖ * ZLattice.minimum L₂ := by
  by_cases hL₂ : L₂ = ⊥
  · have hL₁ : L₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hTu : T u ∈ L₂ := hmap_fwd u hu
      rw [hL₂, Submodule.mem_bot] at hTu
      exact T.injective (by simpa using hTu)
    rw [hL₁, hL₂]
    simp
  · obtain ⟨w, hw_mem, hw_ne, hw_norm⟩ := ZLattice.exists_norm_eq_minimum hL₂
    have hv_mem : T.symm w ∈ L₁ := hmap_inv w hw_mem
    have hv_ne : T.symm w ≠ 0 := fun h0 ↦ hw_ne (by simpa using congrArg T h0)
    calc
      ZLattice.minimum L₁ ≤ ‖T.symm w‖ := ZLattice.minimum_le_norm hv_mem hv_ne
      _ = ‖(T.symm : F →L[ℝ] E) w‖ := rfl
      _ ≤ ‖(T.symm : F →L[ℝ] E)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
      _ = ‖(T.symm : F →L[ℝ] E)‖ * ZLattice.minimum L₂ := by rw [hw_norm]

/-- Transfer of `SVP_γ` solutions across a continuous linear equivalence `T : E ≃L[ℝ] F` mapping
`L₁` bijectively onto `L₂`, incurring multiplicative factor `equivConditionNumber T`. -/
theorem svp_transfer [ProperSpace F] (T : E ≃L[ℝ] F)
    {L₁ : Submodule ℤ E} {L₂ : Submodule ℤ F} [DiscreteTopology L₂]
    (hmap_fwd : ∀ u ∈ L₁, T u ∈ L₂) (hmap_inv : ∀ w ∈ L₂, T.symm w ∈ L₁)
    {γ : ℝ} (hγ : 0 ≤ γ) {u : E} (hu : SVP.IsSolution γ L₁ u) :
    SVP.IsSolution (equivConditionNumber T * γ) L₂ (T u) := by
  refine ⟨hmap_fwd u hu.mem, fun h0 ↦ hu.ne_zero (T.injective (by simpa using h0)), ?_⟩
  have hmin := minimum_le_opNorm_symm_mul T hmap_fwd hmap_inv
  have hop : 0 ≤ ‖(T : E →L[ℝ] F)‖ := norm_nonneg _
  calc
    ‖T u‖ = ‖(T : E →L[ℝ] F) u‖ := rfl
    _ ≤ ‖(T : E →L[ℝ] F)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    _ ≤ ‖(T : E →L[ℝ] F)‖ * (γ * ZLattice.minimum L₁) := mul_le_mul_of_nonneg_left hu.norm_le hop
    _ ≤ ‖(T : E →L[ℝ] F)‖ * (γ * (‖(T.symm : F →L[ℝ] E)‖ * ZLattice.minimum L₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hγ) hop
    _ = (equivConditionNumber T * γ) * ZLattice.minimum L₂ := by
        unfold equivConditionNumber; ring

/-- Exact `1`-`SVP` solution transfer for `USVP` under the strict gap promise
`USVPPromise (equivConditionNumber T * γ) L₂`. -/
theorem usvp_transfer [FiniteDimensional ℝ F] (T : E ≃L[ℝ] F)
    {L₁ : Submodule ℤ E} {L₂ : Submodule ℤ F} [DiscreteTopology L₂]
    (hmap_fwd : ∀ u ∈ L₁, T u ∈ L₂) (hmap_inv : ∀ w ∈ L₂, T.symm w ∈ L₁)
    {γ : ℝ} (hγ : 1 ≤ γ) (hprom : USVPPromise (equivConditionNumber T * γ) L₂)
    {u : E} (hu : SVP.IsSolution 1 L₁ u) :
    SVP.IsSolution 1 L₂ (T u) := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hsvp := svp_transfer T hmap_fwd hmap_inv zero_le_one hu
  let v := T u
  have hne₂ : L₂ ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨v, hsvp.mem, hsvp.ne_zero⟩
  obtain ⟨w₀, hw₀_mem, hw₀_ne, hw₀_norm⟩ := ZLattice.exists_norm_eq_minimum hne₂
  have hv_lt : ‖v‖ < ZLattice.successiveMinimum L₂ 2 := by
    have h1 : ‖v‖ ≤ equivConditionNumber T * ZLattice.minimum L₂ := by simpa using hsvp.norm_le
    have h2 : equivConditionNumber T * ZLattice.minimum L₂ ≤
        (equivConditionNumber T * γ) * ZLattice.minimum L₂ :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (equivConditionNumber_nonneg T) hγ)
        (ZLattice.minimum_nonneg L₂)
    exact (h1.trans h2).trans_lt hprom.2
  have hw₀_lt : ‖w₀‖ < ZLattice.successiveMinimum L₂ 2 := by
    rw [hw₀_norm]
    have := ZLattice.minimum_pos hne₂
    nlinarith [hprom.1, hprom.2]
  have hnot_li : ¬ LinearIndependent ℝ ![w₀, v] := by
    intro hli
    have hle := ZLattice.successiveMinimum_le_of_linearIndependent (L := L₂) hli
      (fun j ↦ by
        fin_cases j
        · exact hw₀_mem
        · exact hsvp.mem)
      (le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖v‖))
      (fun j ↦ by
        fin_cases j
        · exact le_max_left ‖w₀‖ ‖v‖
        · exact le_max_right ‖w₀‖ ‖v‖)
    linarith [max_lt hw₀_lt hv_lt]
  have hcol : ∃ c : ℝ, c • w₀ = v := by
    rw [LinearIndependent.pair_iff' hw₀_ne] at hnot_li
    push Not at hnot_li
    exact hnot_li
  obtain ⟨c, hc⟩ := hcol
  let m : ℤ := ⌊c⌋
  have hdiff_mem : (c - (m : ℝ)) • w₀ ∈ L₂ := by
    have : (c - (m : ℝ)) • w₀ = v - m • w₀ := by rw [sub_smul, hc, Int.cast_smul_eq_zsmul]
    rw [this]
    exact L₂.sub_mem hsvp.mem (L₂.smul_mem m hw₀_mem)
  have hcm0 : c - (m : ℝ) = 0 := by
    by_contra hne
    have hmin_le := ZLattice.minimum_le_norm hdiff_mem (smul_ne_zero hne hw₀_ne)
    rw [norm_smul, Real.norm_eq_abs, hw₀_norm] at hmin_le
    have habs : |c - (m : ℝ)| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [Int.floor_le c], by linarith [Int.lt_floor_add_one c]⟩
    nlinarith [ZLattice.minimum_pos hne₂]
  have hc_eq : c = (m : ℝ) := sub_eq_zero.mp hcm0
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hsvp.ne_zero
    change v = 0
    rw [← hc, hc_eq, hm0, Int.cast_zero, zero_smul]
  let u₀ := T.symm w₀
  have hu₀_mem : u₀ ∈ L₁ := hmap_inv w₀ hw₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hw₀_ne (by simpa [u₀] using congrArg T h0)
  have hu_eq : u = (m : ℝ) • u₀ := by
    calc
      u = T.symm v := (T.symm_apply_apply u).symm
      _ = T.symm ((m : ℝ) • w₀) := by rw [← hc, hc_eq]
      _ = (m : ℝ) • u₀ := map_smul _ _ _
  have hm_le : |(m : ℝ)| ≤ 1 := by
    have h1 := ZLattice.minimum_le_norm hu₀_mem hu₀_ne
    have h2 : ‖u‖ ≤ ZLattice.minimum L₁ := by simpa using hu.norm_le
    rw [hu_eq, norm_smul, Real.norm_eq_abs] at h2
    nlinarith [norm_pos_iff.mpr hu₀_ne]
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : 1 ≤ m.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm_ne)
    have hcast : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast this
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨hsvp.mem, hsvp.ne_zero, ?_⟩
  change ‖v‖ ≤ 1 * ZLattice.minimum L₂
  rw [one_mul, ← hc, hc_eq, norm_smul, Real.norm_eq_abs, le_antisymm hm_le hm_ge, one_mul,
    hw₀_norm]

/-- Transfer of `CVP_γ` solutions across a continuous linear equivalence `T : E ≃L[ℝ] F` mapping
`L₁` bijectively onto `L₂`. -/
theorem cvp_transfer (T : E ≃L[ℝ] F) {L₁ : Submodule ℤ E} {L₂ : Submodule ℤ F}
    (hmap_fwd : ∀ u ∈ L₁, T u ∈ L₂) (hmap_inv : ∀ w ∈ L₂, T.symm w ∈ L₁)
    {γ : ℝ} (hγ : 0 ≤ γ) {t : F} {u : E} (hu : CVP.IsSolution γ L₁ (T.symm t) u) :
    CVP.IsSolution (equivConditionNumber T * γ) L₂ t (T u) := by
  refine ⟨hmap_fwd u hu.mem, ?_⟩
  have hdist : distToSubmodule L₁ (T.symm t) ≤ ‖(T.symm : F →L[ℝ] E)‖ * distToSubmodule L₂ t := by
    by_cases h0 : ‖(T.symm : F →L[ℝ] E)‖ = 0
    · rw [h0, zero_mul]
      calc
        distToSubmodule L₁ (T.symm t) ≤ ‖(0 : E) - T.symm t‖ :=
          distToSubmodule_le_norm_sub (Submodule.zero_mem L₁) _
        _ = ‖(T.symm : F →L[ℝ] E) t‖ := by rw [zero_sub, norm_neg]; rfl
        _ ≤ ‖(T.symm : F →L[ℝ] E)‖ * ‖t‖ := ContinuousLinearMap.le_opNorm _ t
        _ = 0 := by rw [h0, zero_mul]
    · have hop_pos : 0 < ‖(T.symm : F →L[ℝ] E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [← div_le_iff₀' hop_pos]
      conv_rhs => unfold distToSubmodule
      refine le_csInf ⟨‖(0 : F) - t‖, 0, Submodule.zero_mem L₂, rfl⟩ ?_
      rintro _ ⟨w, hwL₂, rfl⟩
      rw [div_le_iff₀' hop_pos]
      calc
        distToSubmodule L₁ (T.symm t) ≤ ‖T.symm w - T.symm t‖ :=
          distToSubmodule_le_norm_sub (hmap_inv w hwL₂) _
        _ = ‖(T.symm : F →L[ℝ] E) (w - t)‖ := by rw [← map_sub]; rfl
        _ ≤ ‖(T.symm : F →L[ℝ] E)‖ * ‖w - t‖ := ContinuousLinearMap.le_opNorm _ (w - t)
  have hop : 0 ≤ ‖(T : E →L[ℝ] F)‖ := norm_nonneg _
  have hsub : T u - t = (T : E →L[ℝ] F) (u - T.symm t) := by
    change T u - t = T (u - T.symm t)
    rw [map_sub, T.apply_symm_apply]
  rw [hsub]
  calc
    ‖(T : E →L[ℝ] F) (u - T.symm t)‖ ≤ ‖(T : E →L[ℝ] F)‖ * ‖u - T.symm t‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(T : E →L[ℝ] F)‖ * (γ * distToSubmodule L₁ (T.symm t)) :=
      mul_le_mul_of_nonneg_left hu.dist_le hop
    _ ≤ ‖(T : E →L[ℝ] F)‖ * (γ * (‖(T.symm : F →L[ℝ] E)‖ * distToSubmodule L₂ t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hγ) hop
    _ = (equivConditionNumber T * γ) * distToSubmodule L₂ t := by
      unfold equivConditionNumber; ring

/-- Covering-radius upper bound: on a full-rank discrete lattice `L` in a finite-dimensional real
normed space `E`, every target `t : E` lies within distance `finrank ℝ E · λ_n(L)` of `L`. -/
theorem distToSubmodule_le_finrank_mul_successiveMinimum [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (t : E) :
    distToSubmodule L t ≤ (finrank ℝ E : ℝ) * ZLattice.successiveMinimum L (finrank ℝ E) := by
  let n := finrank ℝ E
  obtain ⟨v, hv_li, hv_mem, hv_norm⟩ :=
    ZLattice.exists_linearIndependent_norm_le_successiveMinimum L (le_refl n)
  let b : Module.Basis (Fin n) ℝ E :=
    Module.Basis.mk hv_li
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv_li).trans (Fintype.card_fin n))).ge
  let c : Fin n → ℝ := b.repr t
  let m : Fin n → ℤ := fun i ↦ ⌊c i⌋
  let w : E := ∑ i : Fin n, m i • v i
  have hw_mem : w ∈ L := Submodule.sum_mem L fun i _ ↦ L.smul_mem (m i) (hv_mem i)
  have ht_eq : t = ∑ i : Fin n, c i • v i := by simpa [b, c] using (b.sum_repr t).symm
  have hdiff : w - t = ∑ i : Fin n, ((m i : ℝ) - c i) • v i := by
    dsimp [w]
    rw [ht_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, Int.cast_smul_eq_zsmul]
  calc
    distToSubmodule L t ≤ ‖w - t‖ := distToSubmodule_le_norm_sub hw_mem t
    _ = ‖∑ i : Fin n, ((m i : ℝ) - c i) • v i‖ := by rw [hdiff]
    _ ≤ ∑ i : Fin n, ‖((m i : ℝ) - c i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ZLattice.successiveMinimum L n := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |(m i : ℝ) - c i| ≤ 1 := by
        dsimp only [m]
        rw [abs_le]
        exact ⟨by linarith [Int.lt_floor_add_one (c i)], by linarith [Int.floor_le (c i)]⟩
      exact (mul_le_mul habs (hv_norm i) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    _ = (n : ℝ) * ZLattice.successiveMinimum L n := by simp

/-- Integrality-gap exactness lemma: when `q`-th powers `v_norm ^ q = m_v` and `lam ^ q = m_lam` are
natural numbers and `γ ^ q = s / t`, any `(κ · γ)`-approximate bound with
`κ ^ q < 1 + (s · lam ^ q)⁻¹` implies the exact `γ`-approximate bound `v_norm ≤ γ · lam`. -/
theorem exact_bound_of_nat_pow_gap {q s t m_v m_lam : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {v_norm lam γ κ : ℝ} (hv : 0 ≤ v_norm) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (_hκ : 0 ≤ κ)
    (hγ_pow : γ ^ q = (s : ℝ) / (t : ℝ))
    (hm_v : v_norm ^ q = (m_v : ℝ)) (hm_lam : lam ^ q = (m_lam : ℝ))
    (hκ_lt : m_lam ≠ 0 → κ ^ q < 1 + ((s : ℝ) * lam ^ q)⁻¹)
    (hle : v_norm ≤ κ * γ * lam) :
    v_norm ≤ γ * lam := by
  by_cases hm0 : m_lam = 0
  · have hlam0 : lam = 0 := by
      by_contra hne
      exact pow_ne_zero q hne (by rw [hm_lam, hm0, Nat.cast_zero])
    rw [hlam0, mul_zero] at hle ⊢
    exact hle
  · have hm_pos : (0 : ℝ) < (m_lam : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hv_pow_le : (m_v : ℝ) ≤ κ ^ q * ((s : ℝ) / (t : ℝ)) * (m_lam : ℝ) := by
      calc
        (m_v : ℝ) = v_norm ^ q := hm_v.symm
        _ ≤ (κ * γ * lam) ^ q := pow_le_pow_left₀ hv hle q
        _ = κ ^ q * ((s : ℝ) / (t : ℝ)) * (m_lam : ℝ) := by rw [mul_pow, mul_pow, hγ_pow, hm_lam]
    have hstrict :
        κ ^ q * ((s : ℝ) / (t : ℝ)) * (m_lam : ℝ) < ((s * m_lam + 1 : ℕ) : ℝ) / (t : ℝ) := by
      have hκ' := hκ_lt hm0
      rw [hm_lam] at hκ'
      have hprod_pos : 0 < ((s : ℝ) / (t : ℝ)) * (m_lam : ℝ) := by positivity
      have h1 := mul_lt_mul_of_pos_right hκ' hprod_pos
      have h2 :
          (1 + ((s : ℝ) * (m_lam : ℝ))⁻¹) * (((s : ℝ) / (t : ℝ)) * (m_lam : ℝ)) =
            ((s * m_lam + 1 : ℕ) : ℝ) / (t : ℝ) := by
        push_cast; field_simp
      linarith
    have hnat_lt : m_v * t < s * m_lam + 1 := by
      have hreal_lt : ((m_v * t : ℕ) : ℝ) < ((s * m_lam + 1 : ℕ) : ℝ) := by
        have h1 := (lt_div_iff₀ ht_pos).mp (hv_pow_le.trans_lt hstrict)
        push_cast at h1 ⊢
        linarith
      exact_mod_cast hreal_lt
    have hnat_le : m_v * t ≤ s * m_lam := by omega
    have hreal_le : v_norm ^ q ≤ (γ * lam) ^ q := by
      rw [hm_v, mul_pow, hγ_pow, hm_lam, div_mul_eq_mul_div, le_div_iff₀ ht_pos]
      exact_mod_cast hnat_le
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (mul_nonneg hγ hlam) hreal_le

end Transfer

end CslibFrontier.Crypto.Lattice
end
