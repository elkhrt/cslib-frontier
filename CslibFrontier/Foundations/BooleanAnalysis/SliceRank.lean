module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Low-Degree Polynomial Rank on Boolean Slices and Modular Multipliers

This module develops linear-algebraic and modular-arithmetic tools for low-degree multilinear
polynomials restricted to Hamming weight slices of the Boolean cube `{0, 1}^m`:

## Main definitions

* `CslibFrontier.BooleanAnalysis.SliceRank.restrictWeightLayer`: restriction of degree-`≤ b`
  multilinear functions on `BitString m` to the Hamming slice `weightLayer m k`.
* `CslibFrontier.BooleanAnalysis.SliceRank.permWeightLayer`: coordinate-permutation action of
  `Equiv.Perm (Fin m)` on `weightLayer m k`.
* `CslibFrontier.BooleanAnalysis.SliceRank.restrictToSliceSubset`: restriction map from functions on
  `weightLayer m k` to a subset `G`.
* `CslibFrontier.BooleanAnalysis.SliceRank.elemSymm`: the `i`-th elementary symmetric polynomial on
  Boolean inputs.
* `CslibFrontier.BooleanAnalysis.SliceRank.hegedusMultiplier`: the degree-`(q - 1)` symmetric
  modular multiplier over a commutative ring.

## Main results

* `CslibFrontier.BooleanAnalysis.SliceRank.finrank_restrict_lowDegree_weightLayer_ge`: over any
  field `F` and for all `b ≤ k ≤ m - b`, the restriction of `lowDegree F (Fin m) b` to
  `weightLayer m k` has dimension at least `m.choose b`.
* `CslibFrontier.BooleanAnalysis.SliceRank.finrank_le_covering_add_mul_restrict`: deterministic
  symmetric-group rank covering bound
  `finrank V ≤ (1 - η)^t * C(m, k) + t * finrank (V|_G)` for any `S_m`-invariant subspace `V` of
  functions on `weightLayer m k` and any `G ⊆ weightLayer m k` of density at least `η`.
* `CslibFrontier.BooleanAnalysis.SliceRank.elemSymm_mem_lowDegree`, `elemSymm_apply`: degree and
  evaluation of elementary symmetric polynomials on the Boolean cube.
* `CslibFrontier.BooleanAnalysis.SliceRank.hegedusMultiplier_mem_lowDegree`,
  `hegedusMultiplier_apply_of_weight_eq`, `hegedusMultiplier_apply_eq_zero_of_mod_ne`: degree and
  prime-power modular evaluation of the symmetric multiplier via Lucas's theorem and
  Chu–Vandermonde.
-/

public section

namespace CslibFrontier.BooleanAnalysis.SliceRank

open Cslib Cslib.BitString Finset

/-! ### Part 1: Full Low-Degree Rank on Hamming Slices -/

/-- Restriction linear map from degree-`≤ b` multilinear polynomials on `BitString m` to
functions on the Hamming slice `weightLayer m k`. -/
noncomputable def restrictWeightLayer (F : Type*) [CommRing F] (m b k : ℕ) :
    lowDegree F (Fin m) b →ₗ[F] ({ x : BitString m // x ∈ weightLayer m k } → F) where
  toFun P x := P.1 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `restrictWeightLayer`. -/
theorem restrictWeightLayer_apply {F : Type*} [CommRing F] {m b k : ℕ}
    (P : lowDegree F (Fin m) b) (x : { x : BitString m // x ∈ weightLayer m k }) :
    restrictWeightLayer F m b k P x = P.1 x.1 := by rfl

private theorem lowDegree_comp_init {F : Type*} [CommRing F] {m b : ℕ}
    {f : BitString m → F} (hf : f ∈ lowDegree F (Fin m) b) :
    (fun x : BitString (m + 1) => f (Fin.init x)) ∈ lowDegree F (Fin (m + 1)) b := by
  let φ : (BitString m → F) →ₗ[F] (BitString (m + 1) → F) :=
    { toFun := fun g x => g (Fin.init x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change φ f ∈ lowDegree F (Fin (m + 1)) b
  have hle : (lowDegree F (Fin m) b).map φ ≤ lowDegree F (Fin (m + 1)) b := by
    rw [lowDegree, Submodule.map_span_le]
    rintro _ ⟨S, hS, rfl⟩
    have hmon : φ (monomial F S) = monomial F (S.map Fin.castSuccEmb) := by
      funext x
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, monomial_apply, mem_map,
        Fin.castSuccEmb_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fin.init]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    rw [hmon]
    exact monomial_mem_lowDegree (by simpa [card_map] using hS)
  exact hle ⟨f, hf, rfl⟩

private theorem weight_snoc {m : ℕ} (x : BitString m) (b : Bool) :
    weight (Fin.snoc x b) = weight x + if b then 1 else 0 := by
  simp only [weight, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem weight_not {m : ℕ} (x : BitString m) :
    weight (fun i => !x i) = m - weight x := by
  have hsum : weight (fun i => !x i) + weight x = m := by
    simp only [weight, Finset.card_filter, ← sum_add_distrib]
    have h1 : ∀ i : Fin m, (if x i = false then 1 else 0) + (if x i = true then 1 else 0) = 1 :=
      fun i => by cases x i <;> rfl
    simp [h1]
  omega

private theorem finrank_restrictWeightLayer_symm {F : Type*} [Field F] (m b k : ℕ) (hk : k ≤ m) :
    Module.finrank F (LinearMap.range (restrictWeightLayer F m b (m - k))) =
      Module.finrank F (LinearMap.range (restrictWeightLayer F m b k)) := by
  let flip : { x : BitString m // x ∈ weightLayer m k } ≃
      { x : BitString m // x ∈ weightLayer m (m - k) } :=
    { toFun := fun x =>
        ⟨fun i => !x.1 i, mem_weightLayer.2 (by rw [weight_not, mem_weightLayer.1 x.2])⟩
      invFun := fun x =>
        ⟨fun i => !x.1 i, mem_weightLayer.2 (by
          rw [weight_not, mem_weightLayer.1 x.2]; omega)⟩
      left_inv := fun x => Subtype.ext (funext fun i => Bool.not_not (x.1 i))
      right_inv := fun x => Subtype.ext (funext fun i => Bool.not_not (x.1 i)) }
  let L : ({ x : BitString m // x ∈ weightLayer m (m - k) } → F) ≃ₗ[F]
      ({ x : BitString m // x ∈ weightLayer m k } → F) :=
    LinearEquiv.funCongrLeft F F flip
  have hmap : (LinearMap.range (restrictWeightLayer F m b (m - k))).map L.toLinearMap =
      LinearMap.range (restrictWeightLayer F m b k) := by
    ext g
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      refine ⟨⟨fun x => P.1 (fun i => !x i), comp_not_mem_lowDegree P.2⟩, ?_⟩
      funext x
      rfl
    · rintro ⟨P, rfl⟩
      refine ⟨restrictWeightLayer F m b (m - k)
        ⟨fun x => P.1 (fun i => !x i), comp_not_mem_lowDegree P.2⟩, ⟨_, rfl⟩, ?_⟩
      funext x
      change P.1 (fun i => !(!x.1 i)) = P.1 x.1
      simp [Bool.not_not]
  rw [← hmap, LinearEquiv.finrank_map_eq]

private theorem finrank_restrictWeightLayer_succ_ge {F : Type*} [Field F]
    {m b b₀ b₁ k : ℕ} (hb₀ : b₀ ≤ b) (hb₁ : b₁ + 1 ≤ b) (hk0 : 0 < k) :
    Module.finrank F (LinearMap.range (restrictWeightLayer F m b₀ k)) +
        Module.finrank F (LinearMap.range (restrictWeightLayer F m b₁ (k - 1))) ≤
      Module.finrank F (LinearMap.range (restrictWeightLayer F (m + 1) b k)) := by
  classical
  set R₀ := LinearMap.range (restrictWeightLayer F m b₀ k)
  set R₁ := LinearMap.range (restrictWeightLayer F m b₁ (k - 1))
  set R := LinearMap.range (restrictWeightLayer F (m + 1) b k)
  set r₀ := Module.finrank F R₀
  set r₁ := Module.finrank F R₁
  let B₀ := Module.finBasis F R₀
  let B₁ := Module.finBasis F R₁
  have hlift₀ : ∀ i : Fin r₀, ∃ P : lowDegree F (Fin m) b₀,
      restrictWeightLayer F m b₀ k P = (B₀ i).1 := fun i => (B₀ i).2
  have hlift₁ : ∀ j : Fin r₁, ∃ Q : lowDegree F (Fin m) b₁,
      restrictWeightLayer F m b₁ (k - 1) Q = (B₁ j).1 := fun j => (B₁ j).2
  choose P hP using hlift₀
  choose Q hQ using hlift₁
  let lift₀ : Fin r₀ → lowDegree F (Fin (m + 1)) b := fun i =>
    ⟨fun x => (P i).1 (Fin.init x), lowDegree_mono hb₀ (lowDegree_comp_init (P i).2)⟩
  let lift₁ : Fin r₁ → lowDegree F (Fin (m + 1)) b := fun j =>
    ⟨fun x => bitVal F (x (Fin.last m)) * (Q j).1 (Fin.init x), by
      have hmul : (fun x : BitString (m + 1) =>
          bitVal F (x (Fin.last m)) * (Q j).1 (Fin.init x)) =
          (fun x => bitVal F (x (Fin.last m))) * (fun x => (Q j).1 (Fin.init x)) := rfl
      rw [hmul]
      exact lowDegree_mono (by omega : 1 + b₁ ≤ b)
        (mul_mem_lowDegree (bitVal_mem_lowDegree (Fin.last m)) (lowDegree_comp_init (Q j).2))⟩
  let v : Fin r₀ ⊕ Fin r₁ → R := Sum.elim
    (fun i => ⟨restrictWeightLayer F (m + 1) b k (lift₀ i), ⟨lift₀ i, rfl⟩⟩)
    (fun j => ⟨restrictWeightLayer F (m + 1) b k (lift₁ j), ⟨lift₁ j, rfl⟩⟩)
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∀ x : BitString (m + 1), x ∈ weightLayer (m + 1) k →
        (∑ i : Fin r₀, c (Sum.inl i) * (P i).1 (Fin.init x)) +
        (∑ j : Fin r₁, c (Sum.inr j) *
          (bitVal F (x (Fin.last m)) * (Q j).1 (Fin.init x))) = 0 := by
      intro x hx
      have h0 := congr_fun (congr_arg Subtype.val hc) ⟨x, hx⟩
      simp only [Fintype.sum_sum_type, Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply, v, Sum.elim_inl, Sum.elim_inr, restrictWeightLayer,
        LinearMap.coe_mk, AddHom.coe_mk, lift₀, lift₁] at h0
      exact h0
    have hα : ∀ i : Fin r₀, c (Sum.inl i) = 0 := by
      have hsum0 : ∑ i : Fin r₀, c (Sum.inl i) • B₀ i = 0 := by
        apply Subtype.ext
        funext x'
        have hx : Fin.snoc x'.1 false ∈ weightLayer (m + 1) k := by
          rw [mem_weightLayer, weight_snoc, mem_weightLayer.1 x'.2]
          simp
        have h := hval (Fin.snoc x'.1 false) hx
        simp only [Fin.init_snoc, Fin.snoc_last, bitVal_false, zero_mul, mul_zero,
          sum_const_zero, add_zero] at h
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
        simpa [← hP, restrictWeightLayer] using h
      exact Fintype.linearIndependent_iff.1 B₀.linearIndependent (fun i => c (Sum.inl i)) hsum0
    have hβ : ∀ j : Fin r₁, c (Sum.inr j) = 0 := by
      have hsum1 : ∑ j : Fin r₁, c (Sum.inr j) • B₁ j = 0 := by
        apply Subtype.ext
        funext x'
        have hx : Fin.snoc x'.1 true ∈ weightLayer (m + 1) k := by
          rw [mem_weightLayer, weight_snoc, mem_weightLayer.1 x'.2]
          simp only [↓reduceIte]
          omega
        have h := hval (Fin.snoc x'.1 true) hx
        simp only [hα, zero_mul, sum_const_zero, zero_add, Fin.init_snoc, Fin.snoc_last,
          bitVal_true, one_mul] at h
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
        simpa [← hQ, restrictWeightLayer] using h
      exact Fintype.linearIndependent_iff.1 B₁.linearIndependent (fun j => c (Sum.inr j)) hsum1
    rintro (i | j)
    · exact hα i
    · exact hβ j
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_sum, Fintype.card_fin, r₀, r₁] using hcard

/-- Full low-degree rank on Boolean slices: over any field `F` and for all `b ≤ k ≤ m - b`,
the restriction of degree-`≤ b` multilinear polynomials on `{0, 1}^m` to the weight-`k` slice
has dimension at least `m.choose b`. -/
theorem finrank_restrict_lowDegree_weightLayer_ge {F : Type*} [Field F]
    {m b k : ℕ} (hbk : b ≤ k) (hkm : k ≤ m - b) :
    m.choose b ≤ Module.finrank F (LinearMap.range (restrictWeightLayer F m b k)) := by
  induction m generalizing b k with
  | zero =>
    have hb : b = 0 := by omega
    have hk : k = 0 := by omega
    subst hb; subst hk
    rw [Nat.choose_zero_right]
    obtain ⟨x₀, hx₀⟩ := weightLayer_nonempty (n := 0) (k := 0) le_rfl
    have hne : restrictWeightLayer F 0 0 0 ⟨1, one_mem_lowDegree 0⟩ ≠ 0 := by
      intro h
      have h0 := congr_fun h ⟨x₀, hx₀⟩
      simp [restrictWeightLayer] at h0
    have hpos : 0 < Module.finrank F (LinearMap.range (restrictWeightLayer F 0 0 0)) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, ⟨_, rfl⟩⟩, Subtype.coe_ne_coe.1 hne⟩
    omega
  | succ m ih =>
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [Nat.choose_zero_right]
      obtain ⟨x₀, hx₀⟩ := weightLayer_nonempty (n := m + 1) (k := k) (by omega)
      have hne : restrictWeightLayer F (m + 1) 0 k ⟨1, one_mem_lowDegree 0⟩ ≠ 0 := by
        intro h
        have h0 := congr_fun h ⟨x₀, hx₀⟩
        simp [restrictWeightLayer] at h0
      have hpos : 0 < Module.finrank F (LinearMap.range (restrictWeightLayer F (m + 1) 0 k)) :=
        Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, ⟨_, rfl⟩⟩, Subtype.coe_ne_coe.1 hne⟩
      omega
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
      rw [Nat.choose_succ_succ]
      change m.choose b' + m.choose (b' + 1) ≤
        Module.finrank F (LinearMap.range (restrictWeightLayer F (m + 1) (b' + 1) k))
      by_cases hle : k ≤ m - (b' + 1)
      · have h1 := ih (b := b' + 1) (k := k) hbk hle
        have h2 := ih (b := b') (k := k - 1) (by omega) (by omega)
        have hstep := finrank_restrictWeightLayer_succ_ge (F := F) (m := m)
          (b := b' + 1) (b₀ := b' + 1) (b₁ := b') (k := k) le_rfl le_rfl (by omega)
        omega
      · have hkeq : k = m + 1 - (b' + 1) := by omega
        by_cases h2b : 2 * (b' + 1) ≤ m
        · rw [← finrank_restrictWeightLayer_symm (m + 1) (b' + 1) k (by omega)]
          have hsub : m + 1 - k = b' + 1 := by omega
          rw [hsub]
          have h1 := ih (b := b' + 1) (k := b' + 1) le_rfl (by omega)
          have h2 := ih (b := b') (k := b') le_rfl (by omega)
          have hstep := finrank_restrictWeightLayer_succ_ge (F := F) (m := m)
            (b := b' + 1) (b₀ := b' + 1) (b₁ := b') (k := b' + 1)
            le_rfl le_rfl (by omega)
          change Module.finrank F (LinearMap.range (restrictWeightLayer F m (b' + 1) (b' + 1))) +
              Module.finrank F (LinearMap.range (restrictWeightLayer F m b' b')) ≤
            Module.finrank F (LinearMap.range (restrictWeightLayer F (m + 1) (b' + 1) (b' + 1)))
            at hstep
          omega
        · have hm_eq : m = 2 * b' + 1 := by omega
          have hk_eq : k = b' + 1 := by omega
          have h1 := ih (b := b') (k := k) (by omega) (by omega)
          have h2 := ih (b := b') (k := k - 1) (by omega) (by omega)
          have hsym : m.choose b' = m.choose (b' + 1) := by
            rw [Nat.choose_symm_of_eq_add (by omega : m = b' + (b' + 1))]
          have hstep := finrank_restrictWeightLayer_succ_ge (F := F) (m := m)
            (b := b' + 1) (b₀ := b') (b₁ := b') (k := k)
            (by omega) le_rfl (by omega)
          omega

/-! ### Part 2: Deterministic Symmetric-Group Covering Bound -/

/-- Action of `σ ∈ S_m` on the Hamming slice `weightLayer m k` by permuting coordinates. -/
@[expose] def permWeightLayer {m k : ℕ} (σ : Equiv.Perm (Fin m)) :
    { x : BitString m // x ∈ weightLayer m k } ≃ { x : BitString m // x ∈ weightLayer m k } where
  toFun x := ⟨fun i => x.1 (σ i), mem_weightLayer.2 (by
    have h1 : weight (fun i => x.1 (σ i)) = weight x.1 := by
      simp only [weight, Finset.card_filter]
      exact Equiv.sum_comp σ fun i => if x.1 i = true then 1 else 0
    exact h1.trans (mem_weightLayer.1 x.2))⟩
  invFun x := ⟨fun i => x.1 (σ.symm i), mem_weightLayer.2 (by
    have h1 : weight (fun i => x.1 (σ.symm i)) = weight x.1 := by
      simp only [weight, Finset.card_filter]
      exact Equiv.sum_comp σ.symm fun i => if x.1 i = true then 1 else 0
    exact h1.trans (mem_weightLayer.1 x.2))⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)

private theorem permWeightLayer_transitive {m k : ℕ}
    (x y : { z : BitString m // z ∈ weightLayer m k }) :
    ∃ σ : Equiv.Perm (Fin m), permWeightLayer σ x = y := by
  classical
  let Sx : Finset (Fin m) := univ.filter fun i => x.1 i = true
  let Sy : Finset (Fin m) := univ.filter fun i => y.1 i = true
  have hSx : #Sx = k := by
    simpa [Sx, weight, sum_boole] using mem_weightLayer.1 x.2
  have hSy : #Sy = k := by
    simpa [Sy, weight, sum_boole] using mem_weightLayer.1 y.2
  have hcard1 : #Sy = #Sx := by omega
  have hcard2 : #Syᶜ = #Sxᶜ := by simp [card_compl, hcard1]
  let e1 : { i : Fin m // i ∈ Sy } ≃ { i : Fin m // i ∈ Sx } :=
    Fintype.equivOfCardEq (by simp [hcard1])
  let e2 : { i : Fin m // i ∉ Sy } ≃ { i : Fin m // i ∉ Sx } :=
    Fintype.equivOfCardEq (by
      have hA : Fintype.card { i : Fin m // i ∉ Sy } = #Syᶜ := by
        simpa [Finset.mem_compl] using Fintype.card_coe Syᶜ
      have hB : Fintype.card { i : Fin m // i ∉ Sx } = #Sxᶜ := by
        simpa [Finset.mem_compl] using Fintype.card_coe Sxᶜ
      omega)
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ Sy)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ Sx)))
  refine ⟨σ, Subtype.ext (funext fun i => ?_)⟩
  change x.1 (σ i) = y.1 i
  by_cases hi : i ∈ Sy
  · have hσi : σ i = (e1 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    have hmem : (e1 ⟨i, hi⟩).1 ∈ Sx := (e1 ⟨i, hi⟩).2
    rw [hσi]
    have hx1 : x.1 (e1 ⟨i, hi⟩).1 = true := (mem_filter.1 hmem).2
    have hy1 : y.1 i = true := (mem_filter.1 hi).2
    rw [hx1, hy1]
  · have hσi : σ i = (e2 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
    have hmem : (e2 ⟨i, hi⟩).1 ∉ Sx := (e2 ⟨i, hi⟩).2
    rw [hσi]
    have hx0 : x.1 (e2 ⟨i, hi⟩).1 = false := by
      cases h : x.1 (e2 ⟨i, hi⟩).1
      · rfl
      · exact absurd (mem_filter.2 ⟨mem_univ (e2 ⟨i, hi⟩).1, h⟩) hmem
    have hy0 : y.1 i = false := by
      cases h : y.1 i
      · rfl
      · exact absurd (mem_filter.2 ⟨mem_univ i, h⟩) hi
    rw [hx0, hy0]

private theorem exists_perm_covering {m k : ℕ} (hk : k ≤ m)
    (G : Finset { z : BitString m // z ∈ weightLayer m k })
    {η : ℝ} (hη1 : η ≤ 1)
    (hG : η * (m.choose k : ℝ) ≤ (#G : ℝ)) (t : ℕ) :
    ∃ (σ : Fin t → Equiv.Perm (Fin m)) (U : Finset { z : BitString m // z ∈ weightLayer m k }),
      (∀ x, x ∉ U → ∃ j : Fin t, permWeightLayer (σ j) x ∈ G) ∧
      (#U : ℝ) ≤ (1 - η) ^ t * (m.choose k : ℝ) := by
  classical
  have hSk_card : Fintype.card { z : BitString m // z ∈ weightLayer m k } = m.choose k := by
    rw [Fintype.card_coe, card_weightLayer]
  have hSk_pos : 0 < m.choose k := Nat.choose_pos hk
  induction t with
  | zero =>
    refine ⟨Fin.elim0, univ, fun x hx => absurd (mem_univ x) hx, ?_⟩
    simp [card_weightLayer]
  | succ t ih =>
    obtain ⟨σ, U, hcover, hU⟩ := ih
    have hhit_const : ∀ x y : { z : BitString m // z ∈ weightLayer m k },
        #(univ.filter fun τ : Equiv.Perm (Fin m) => permWeightLayer τ x ∈ G) =
          #(univ.filter fun τ : Equiv.Perm (Fin m) => permWeightLayer τ y ∈ G) := by
      intro x y
      obtain ⟨π, hπ⟩ := permWeightLayer_transitive x y
      refine Finset.card_bij (fun τ _ => π⁻¹ * τ) ?_ ?_ ?_
      · intro τ hτ
        simp only [mem_filter, mem_univ, true_and] at hτ ⊢
        have hcomp : permWeightLayer (π⁻¹ * τ) y = permWeightLayer τ x := by
          rw [← hπ]
          apply Subtype.ext; funext i
          simp [permWeightLayer]
        rw [hcomp]; exact hτ
      · intro τ₁ _ τ₂ _ h
        exact mul_left_cancel h
      · intro τ' hτ'
        refine ⟨π * τ', ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and] at hτ' ⊢
        have hcomp : permWeightLayer (π * τ') x = permWeightLayer τ' y := by
          rw [← hπ]
          apply Subtype.ext; funext i
          simp [permWeightLayer]
        rw [hcomp]; exact hτ'
    have hhit_mul : ∀ x : { z : BitString m // z ∈ weightLayer m k },
        m.choose k * #(univ.filter fun τ : Equiv.Perm (Fin m) => permWeightLayer τ x ∈ G) =
          Fintype.card (Equiv.Perm (Fin m)) * #G := by
      intro x
      calc m.choose k * #(univ.filter fun τ : Equiv.Perm (Fin m) => permWeightLayer τ x ∈ G)
          = ∑ y : { z : BitString m // z ∈ weightLayer m k },
              #(univ.filter fun τ : Equiv.Perm (Fin m) => permWeightLayer τ y ∈ G) := by
              rw [sum_congr rfl fun y _ => (hhit_const x y).symm, sum_const, card_univ, hSk_card,
                smul_eq_mul]
        _ = ∑ y, ∑ τ : Equiv.Perm (Fin m), if permWeightLayer τ y ∈ G then 1 else 0 := by
              simp [sum_boole]
        _ = ∑ τ : Equiv.Perm (Fin m), ∑ y, if permWeightLayer τ y ∈ G then 1 else 0 :=
              sum_comm
        _ = ∑ τ : Equiv.Perm (Fin m), #G := by
              refine sum_congr rfl fun τ _ => ?_
              rw [Equiv.sum_comp (permWeightLayer τ) (fun z => if z ∈ G then 1 else 0),
                ← Finset.card_filter]
              have hfilt : (univ.filter fun z : { z : BitString m // z ∈ weightLayer m k } =>
                  z ∈ G) = G := by
                ext z; simp
              rw [hfilt]
        _ = Fintype.card (Equiv.Perm (Fin m)) * #G := by simp
    have hsum_hits :
        (∑ τ : Equiv.Perm (Fin m),
          (#(U.filter fun x => permWeightLayer τ x ∈ G) : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (#G : ℝ) / (m.choose k : ℝ) * (#U : ℝ) := by
      have hnat :
          m.choose k * ∑ τ : Equiv.Perm (Fin m), #(U.filter fun x => permWeightLayer τ x ∈ G) =
            Fintype.card (Equiv.Perm (Fin m)) * #G * #U := by
        have hswap : ∑ τ : Equiv.Perm (Fin m), #(U.filter fun x => permWeightLayer τ x ∈ G) =
            ∑ x ∈ U, #(univ.filter fun τ : Equiv.Perm (Fin m) => permWeightLayer τ x ∈ G) := by
          simp only [card_filter]
          exact sum_comm
        rw [hswap, mul_sum]
        simp_rw [hhit_mul]
        simp [mul_comm]
      have hreal : (m.choose k : ℝ) *
          (∑ τ : Equiv.Perm (Fin m), (#(U.filter fun x => permWeightLayer τ x ∈ G) : ℝ)) =
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (#G : ℝ) * (#U : ℝ) := by
        exact_mod_cast hnat
      have hne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hSk_pos.ne'
      field_simp [hne]
      linarith
    have havg :
        ∑ _τ : Equiv.Perm (Fin m), (η * (#U : ℝ)) ≤
          ∑ τ : Equiv.Perm (Fin m), (#(U.filter fun x => permWeightLayer τ x ∈ G) : ℝ) := by
      rw [hsum_hits, sum_const, card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < m.choose k := Nat.cast_pos.2 hSk_pos
      have hdiv : η ≤ (#G : ℝ) / (m.choose k : ℝ) := (le_div_iff₀ hpos).2 hG
      have hP : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin m)) := Nat.cast_nonneg _
      have hUnn : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hdiv hP
      have hmul2 := mul_le_mul_of_nonneg_right hmul hUnn
      calc (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (η * (#U : ℝ))
          = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * η * (#U : ℝ) := by ring
        _ ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((#G : ℝ) / (m.choose k : ℝ)) * (#U : ℝ) :=
            hmul2
        _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (#G : ℝ) / (m.choose k : ℝ) * (#U : ℝ) := by
            ring
    obtain ⟨τ₀, _, hτ₀⟩ := Finset.exists_le_of_sum_le
      (Finset.univ_nonempty (α := Equiv.Perm (Fin m))) havg
    let U' := U.filter fun x => permWeightLayer τ₀ x ∉ G
    refine ⟨Fin.cons τ₀ σ, U', ?_, ?_⟩
    · intro x hx
      by_cases hxU : x ∈ U
      · have hhit : permWeightLayer τ₀ x ∈ G := by
          by_contra hno
          exact hx (mem_filter.2 ⟨hxU, hno⟩)
        exact ⟨0, by simpa using hhit⟩
      · obtain ⟨j, hj⟩ := hcover x hxU
        exact ⟨j.succ, by simpa using hj⟩
    · have hpart := card_filter_add_card_filter_not (s := U)
        (p := fun x => permWeightLayer τ₀ x ∈ G)
      have hU'_cast :
          (#U' : ℝ) = (#U : ℝ) - (#(U.filter fun x => permWeightLayer τ₀ x ∈ G) : ℝ) := by
        have hnat : #U' + #(U.filter fun x => permWeightLayer τ₀ x ∈ G) = #U := by
          simpa [U', add_comm] using hpart
        have hreal :
            (#U' : ℝ) + (#(U.filter fun x => permWeightLayer τ₀ x ∈ G) : ℝ) = (#U : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hU'_cast, pow_succ']
      have h1 : (#U : ℝ) - (#(U.filter fun x => permWeightLayer τ₀ x ∈ G) : ℝ) ≤
          (1 - η) * (#U : ℝ) := by linarith
      have h2 : (1 - η) * (#U : ℝ) ≤ (1 - η) * ((1 - η) ^ t * (m.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hU (by linarith)
      linarith

/-- Restriction map from a subspace of functions on `weightLayer m k` to a subset `G`. -/
noncomputable def restrictToSliceSubset (F : Type*) [CommRing F] {m k : ℕ}
    (G : Finset { x : BitString m // x ∈ weightLayer m k }) :
    ({ x : BitString m // x ∈ weightLayer m k } → F) →ₗ[F] ({ x // x ∈ G } → F) where
  toFun f x := f x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `restrictToSliceSubset`. -/
theorem restrictToSliceSubset_apply {F : Type*} [CommRing F] {m k : ℕ}
    (G : Finset { x : BitString m // x ∈ weightLayer m k })
    (f : { x : BitString m // x ∈ weightLayer m k } → F) (x : { x // x ∈ G }) :
    restrictToSliceSubset F G f x = f x.1 := by rfl

/-- Symmetric-group rank covering bound: for any `S_m`-invariant subspace `V` of functions on
`weightLayer m k` and any `G ⊆ weightLayer m k` of density `≥ η`, for every `t : ℕ`,
`finrank V ≤ (1 - η)^t * C(m, k) + t * finrank (V|_G)`. -/
theorem finrank_le_covering_add_mul_restrict {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m)
    (V : Submodule F ({ x : BitString m // x ∈ weightLayer m k } → F))
    (hV_inv : ∀ (σ : Equiv.Perm (Fin m)), ∀ f ∈ V, (fun x => f (permWeightLayer σ x)) ∈ V)
    (G : Finset { x : BitString m // x ∈ weightLayer m k })
    {η : ℝ} (hη1 : η ≤ 1)
    (hG : η * (m.choose k : ℝ) ≤ (#G : ℝ)) (t : ℕ) :
    (Module.finrank F V : ℝ) ≤
      (1 - η) ^ t * (m.choose k : ℝ) +
        (t : ℝ) * (Module.finrank F
          (LinearMap.range ((restrictToSliceSubset F G).comp V.subtype)) : ℝ) := by
  classical
  obtain ⟨σ, U, hcover, hU⟩ := exists_perm_covering hk G hη1 hG t
  set W := LinearMap.range ((restrictToSliceSubset F G).comp V.subtype)
  let Φ : V →ₗ[F] ({ x // x ∈ U } → F) × (Fin t → W) :=
    { toFun := fun f =>
        (fun x => f.1 x.1, fun j =>
          let fj : V := ⟨fun y => f.1 (permWeightLayer (σ j).symm y),
            hV_inv (σ j).symm f.1 f.2⟩
          ⟨(restrictToSliceSubset F G) fj.1, ⟨fj, rfl⟩⟩)
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    apply Subtype.ext
    funext x
    by_cases hxU : x ∈ U
    · exact congr_fun (congr_arg Prod.fst hf) ⟨x, hxU⟩
    · obtain ⟨j, hj⟩ := hcover x hxU
      have h0 := congr_fun (congr_arg Subtype.val (congr_fun (congr_arg Prod.snd hf) j))
        ⟨permWeightLayer (σ j) x, hj⟩
      have hid : permWeightLayer (σ j).symm (permWeightLayer (σ j) x) = x := by
        apply Subtype.ext; funext i; simp [permWeightLayer]
      simpa [Φ, restrictToSliceSubset, hid] using h0
  have hle_nat : Module.finrank F V ≤
      Module.finrank F (({ x // x ∈ U } → F) × (Fin t → W)) :=
    LinearMap.finrank_le_finrank_of_injective hΦ_inj
  have hprod : Module.finrank F (({ x // x ∈ U } → F) × (Fin t → W)) =
      #U + t * Module.finrank F W := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp [Fintype.card_coe]
  rw [hprod] at hle_nat
  have hle_real : (Module.finrank F V : ℝ) ≤ (#U : ℝ) + (t : ℝ) * (Module.finrank F W : ℝ) := by
    exact_mod_cast hle_nat
  linarith

/-! ### Part 3: Elementary Symmetric Polynomials and Modular Multipliers -/

/-- The `i`-th elementary symmetric polynomial on Boolean inputs `x ∈ {0, 1}^m`. -/
def elemSymm (F : Type*) [CommRing F] (m i : ℕ) (x : BitString m) : F :=
  ∑ S ∈ (univ : Finset (Fin m)).powersetCard i, monomial F S x

/-- `elemSymm F m i` has multilinear degree at most `i`. -/
theorem elemSymm_mem_lowDegree {F : Type*} [CommRing F] (m i : ℕ) :
    elemSymm F m i ∈ lowDegree F (Fin m) i := by
  have heq : elemSymm F m i =
      ∑ S ∈ (univ : Finset (Fin m)).powersetCard i, monomial F S := by
    funext x; simp [elemSymm]
  rw [heq]
  exact sum_mem_lowDegree _ fun S hS => monomial_mem_lowDegree (mem_powersetCard.1 hS).2.le

/-- Evaluation of `elemSymm F m i` on a bit string `x`: equals `C(weight x, i)`. -/
theorem elemSymm_apply {F : Type*} [CommRing F] (m i : ℕ) (x : BitString m) :
    elemSymm F m i x = ((weight x).choose i : F) := by
  classical
  let supp : Finset (Fin m) := univ.filter fun j => x j = true
  have hsupp : #supp = weight x := rfl
  simp only [elemSymm, monomial_apply]
  trans (∑ S ∈ (univ : Finset (Fin m)).powersetCard i,
      if S ∈ supp.powersetCard i then (1 : F) else 0)
  · refine sum_congr rfl fun S hS => ?_
    have hiff : (∀ j ∈ S, x j = true) ↔ S ∈ supp.powersetCard i := by
      simp only [mem_powersetCard, supp]
      constructor
      · intro hall
        exact ⟨fun j hj => mem_filter.2 ⟨mem_univ j, hall j hj⟩, (mem_powersetCard.1 hS).2⟩
      · rintro ⟨hsub, _⟩ j hj
        exact (mem_filter.1 (hsub hj)).2
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  · rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.2 (powersetCard_mono (subset_univ supp)),
      sum_const, nsmul_eq_mul, mul_one, card_powersetCard, hsupp]

/-- The degree-`(q - 1)` symmetric modular multiplier over a commutative ring `F`:
`g(x) = ∑_{j < q} (-1)^j C(k₁ + j, j) e_{q - 1 - j}(x)`. -/
def hegedusMultiplier (F : Type*) [CommRing F] (m k₁ q : ℕ) (x : BitString m) : F :=
  ∑ j ∈ range q, ((-1 : F) ^ j * ((k₁ + j).choose j : F)) * elemSymm F m (q - 1 - j) x

/-- `hegedusMultiplier F m k₁ q` has multilinear degree at most `q - 1`. -/
theorem hegedusMultiplier_mem_lowDegree {F : Type*} [CommRing F] (m k₁ q : ℕ) :
    hegedusMultiplier F m k₁ q ∈ lowDegree F (Fin m) (q - 1) := by
  have heq : hegedusMultiplier F m k₁ q =
      ∑ j ∈ range q,
        (((-1 : F) ^ j * ((k₁ + j).choose j : F)) • elemSymm F m (q - 1 - j)) := by
    funext x
    simp [hegedusMultiplier]
  rw [heq]
  exact sum_mem_lowDegree _ fun j _ =>
    Submodule.smul_mem _ _ (lowDegree_mono (Nat.sub_le _ _) (elemSymm_mem_lowDegree m _))

private theorem int_chu_vandermonde_hegedus (k₁ d w : ℕ) :
    ∑ j ∈ range (d + 1),
        (-1 : ℤ) ^ j * ((k₁ + j).choose j : ℤ) * (w.choose (d - j) : ℤ) =
      if k₁ + 1 ≤ w then ((w - (k₁ + 1)).choose d : ℤ)
      else (-1 : ℤ) ^ d * ((k₁ - w + d).choose d : ℤ) := by
  induction k₁ generalizing d with
  | zero =>
    simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
    induction d with
    | zero =>
      split_ifs <;> simp
    | succ d ih =>
      rw [sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, Nat.succ_sub_succ_eq_sub, pow_succ']
      have hfactor : ∑ k ∈ range (d + 1),
          (-1 : ℤ) * (-1 : ℤ) ^ k * (w.choose (d - k) : ℤ) =
          - ∑ k ∈ range (d + 1), (-1 : ℤ) ^ k * (w.choose (d - k) : ℤ) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun k _ => by ring
      rw [hfactor, ih]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
        simp only [hw1, ↓reduceIte]
        obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw0
        have hpas : ((w' + 1).choose (d + 1) : ℤ) =
            (w'.choose d : ℤ) + (w'.choose (d + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ' w' d
        have hsub : w' + 1 - 1 = w' := Nat.add_sub_cancel w' 1
        rw [hsub]
        linarith
  | succ k₁ ihk =>
    induction d with
    | zero =>
      simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, Nat.sub_zero]
      split_ifs <;> simp
    | succ d ihd =>
      have hsplit : ∑ j ∈ range (d + 2),
          (-1 : ℤ) ^ j * ((k₁ + 1 + j).choose j : ℤ) * (w.choose (d + 1 - j) : ℤ) =
          (∑ j ∈ range (d + 2),
            (-1 : ℤ) ^ j * ((k₁ + j).choose j : ℤ) * (w.choose (d + 1 - j) : ℤ)) -
          (∑ j ∈ range (d + 1),
            (-1 : ℤ) ^ j * ((k₁ + 1 + j).choose j : ℤ) * (w.choose (d - j) : ℤ)) := by
        rw [sum_range_succ', sum_range_succ' (f := fun j =>
          (-1 : ℤ) ^ j * ((k₁ + j).choose j : ℤ) * (w.choose (d + 1 - j) : ℤ))]
        simp only [add_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub, pow_succ']
        have hterm : ∀ j ∈ range (d + 1),
            (-1 : ℤ) * (-1 : ℤ) ^ j * ((k₁ + 1 + (j + 1)).choose (j + 1) : ℤ) *
              (w.choose (d - j) : ℤ) =
            (-1 : ℤ) * (-1 : ℤ) ^ j * ((k₁ + (j + 1)).choose (j + 1) : ℤ) *
              (w.choose (d - j) : ℤ) -
            (-1 : ℤ) ^ j * ((k₁ + 1 + j).choose j : ℤ) * (w.choose (d - j) : ℤ) := by
          intro j _
          have hpas : ((k₁ + 1 + (j + 1)).choose (j + 1) : ℤ) =
              ((k₁ + 1 + j).choose j : ℤ) + ((k₁ + (j + 1)).choose (j + 1) : ℤ) := by
            have h1 : k₁ + 1 + (j + 1) = (k₁ + j + 1) + 1 := by omega
            have h2 : k₁ + (j + 1) = k₁ + j + 1 := by omega
            have h3 : k₁ + 1 + j = k₁ + j + 1 := by omega
            rw [h1, h2, h3]
            exact_mod_cast Nat.choose_succ_succ' (k₁ + j + 1) j
          rw [hpas]
          ring
        rw [sum_congr rfl hterm, sum_sub_distrib]
        ring
      rw [hsplit, ihk (d + 1), ihd]
      by_cases hw2 : k₁ + 2 ≤ w
      · have hw1 : k₁ + 1 ≤ w := by omega
        simp only [hw1, hw2, ↓reduceIte]
        have hsub : w - (k₁ + 1) = (w - (k₁ + 2)) + 1 := by omega
        rw [hsub]
        have hpas : (((w - (k₁ + 2)) + 1).choose (d + 1) : ℤ) =
            ((w - (k₁ + 2)).choose d : ℤ) + ((w - (k₁ + 2)).choose (d + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ' (w - (k₁ + 2)) d
        linarith
      · by_cases hw1 : k₁ + 1 ≤ w
        · have hweq : w = k₁ + 1 := by omega
          subst hweq
          simp only [le_refl, show ¬(k₁ + 2 ≤ k₁ + 1) by omega, ↓reduceIte, Nat.sub_self,
            Nat.choose_zero_succ, Nat.cast_zero, zero_add, Nat.choose_self, Nat.cast_one,
            mul_one, pow_succ']
          ring
        · have hnot2 : ¬(k₁ + 2 ≤ w) := by omega
          simp only [hw1, hnot2, ↓reduceIte, pow_succ']
          have hsub1 : k₁ + 1 - w + (d + 1) = (k₁ - w + d + 1) + 1 := by omega
          have hsub2 : k₁ - w + (d + 1) = k₁ - w + d + 1 := by omega
          have hsub3 : k₁ + 1 - w + d = k₁ - w + d + 1 := by omega
          rw [hsub1, hsub2, hsub3]
          have hpas : (((k₁ - w + d + 1) + 1).choose (d + 1) : ℤ) =
              ((k₁ - w + d + 1).choose d : ℤ) + ((k₁ - w + d + 1).choose (d + 1) : ℤ) := by
            exact_mod_cast Nat.choose_succ_succ' (k₁ - w + d + 1) d
          rw [hpas]
          ring

private theorem choose_primePow_sub_one_modEq {p : ℕ} [Fact p.Prime] (r M : ℕ) :
    M.choose (p ^ r - 1) ≡ (if M % p ^ r = p ^ r - 1 then 1 else 0) [MOD p] := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  induction r generalizing M with
  | zero =>
    simp [Nat.ModEq, Nat.mod_one]
  | succ r ih =>
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hmul_pos : 1 ≤ p * p ^ r := Nat.mul_pos hp.pos (pow_pos hp.pos r)
    have hdecomp : p ^ (r + 1) - 1 = (p - 1) + p * (p ^ r - 1) := by
      rw [pow_succ']
      zify [hp1, hpr_pos, hmul_pos]
      ring
    have hmod_k : (p ^ (r + 1) - 1) % p = p - 1 := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv_k : (p ^ (r + 1) - 1) / p = p ^ r - 1 := by
      rw [hdecomp, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := M)
      (k := p ^ (r + 1) - 1) (p := p)
    rw [hmod_k, hdiv_k] at hlucas
    have h1 : (M % p).choose (p - 1) = if M % p = p - 1 then 1 else 0 := by
      have hlt : M % p < p := Nat.mod_lt M hp.pos
      by_cases heq : M % p = p - 1
      · simp [heq]
      · have hlt' : M % p < p - 1 := by omega
        simp [heq, Nat.choose_eq_zero_of_lt hlt']
    have hiff : (M % p = p - 1 ∧ (M / p) % p ^ r = p ^ r - 1) ↔
        M % p ^ (r + 1) = p ^ (r + 1) - 1 := by
      have hlt1 : M % p < p := Nat.mod_lt M hp.pos
      have hlt2 : (M / p) % p ^ r < p ^ r := Nat.mod_lt _ (pow_pos hp.pos r)
      have hmod_split : M % p ^ (r + 1) = M % p + p * ((M / p) % p ^ r) := by
        rw [pow_succ']
        have hdiv1 := Nat.div_add_mod M p
        have hdiv2 := Nat.div_add_mod (M / p) (p ^ r)
        have h3 : M = (M % p + p * ((M / p) % p ^ r)) + (p * p ^ r) * ((M / p) / p ^ r) := by
          calc M = p * (M / p) + M % p := hdiv1.symm
            _ = p * (p ^ r * ((M / p) / p ^ r) + (M / p) % p ^ r) + M % p := by rw [hdiv2]
            _ = (M % p + p * ((M / p) % p ^ r)) + (p * p ^ r) * ((M / p) / p ^ r) := by ring
        have hlt : M % p + p * ((M / p) % p ^ r) < p * p ^ r := by nlinarith
        conv_lhs => rw [h3]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hmod_split, hdecomp]
      constructor
      · rintro ⟨ha, hb⟩; rw [ha, hb]
      · intro heq
        have h1' : (M % p + p * ((M / p) % p ^ r)) % p = ((p - 1) + p * (p ^ r - 1)) % p :=
          congr_arg (· % p) heq
        have hp_lt : p - 1 < p := by omega
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hp_lt] at h1'
        refine ⟨h1', ?_⟩
        rw [h1'] at heq
        have h2' : p * ((M / p) % p ^ r) = p * (p ^ r - 1) := Nat.add_left_cancel heq
        exact Nat.eq_of_mul_eq_mul_left hp.pos h2'
    have hmul := (Nat.ModEq.refl ((M % p).choose (p - 1))).mul (ih (M / p))
    have htrans := hlucas.trans hmul
    rw [h1] at htrans
    by_cases hcond : M % p ^ (r + 1) = p ^ (r + 1) - 1
    · obtain ⟨ha, hb⟩ := hiff.2 hcond
      simpa [hcond, ha, hb] using htrans
    · have hnot : ¬(M % p = p - 1 ∧ (M / p) % p ^ r = p ^ r - 1) := fun h => hcond (hiff.1 h)
      by_cases ha : M % p = p - 1
      · have hb : (M / p) % p ^ r ≠ p ^ r - 1 := fun hb => hnot ⟨ha, hb⟩
        simpa [hcond, ha, hb] using htrans
      · simpa [hcond, ha] using htrans

/-- Over any commutative ring `F`, for a prime power `q = p ^ r`, the modular multiplier
evaluates to `1` on Hamming weight `k₁ + q`. -/
theorem hegedusMultiplier_apply_of_weight_eq {F : Type*} [CommRing F] {p : ℕ} [Fact p.Prime]
    {m k₁ r : ℕ} {x : BitString m} (hx : weight x = k₁ + p ^ r) :
    hegedusMultiplier F m k₁ (p ^ r) x = 1 := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hcast : hegedusMultiplier F m k₁ (p ^ r) x =
      ((∑ j ∈ range ((p ^ r - 1) + 1),
        (-1 : ℤ) ^ j * ((k₁ + j).choose j : ℤ) *
          ((weight x).choose (p ^ r - 1 - j) : ℤ) : ℤ) : F) := by
    simp only [hegedusMultiplier, elemSymm_apply, Nat.sub_add_cancel hq]
    push_cast
    rfl
  rw [hcast, int_chu_vandermonde_hegedus]
  have hle : k₁ + 1 ≤ weight x := by omega
  have hsub : weight x - (k₁ + 1) = p ^ r - 1 := by omega
  simp [hle, hsub]

/-- Over a field `F` of prime characteristic `p`, for `q = p ^ r`, the modular multiplier
vanishes on every Boolean string whose Hamming weight is not congruent to `k₁` modulo `q`. -/
theorem hegedusMultiplier_apply_eq_zero_of_mod_ne {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {m k₁ r : ℕ} {x : BitString m} (hmod : weight x % p ^ r ≠ k₁ % p ^ r) :
    hegedusMultiplier F m k₁ (p ^ r) x = 0 := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hq_pos : 0 < p ^ r := by omega
  have hcast : hegedusMultiplier F m k₁ (p ^ r) x =
      ((∑ j ∈ range ((p ^ r - 1) + 1),
        (-1 : ℤ) ^ j * ((k₁ + j).choose j : ℤ) *
          ((weight x).choose (p ^ r - 1 - j) : ℤ) : ℤ) : F) := by
    simp only [hegedusMultiplier, elemSymm_apply, Nat.sub_add_cancel hq]
    push_cast
    rfl
  rw [hcast, int_chu_vandermonde_hegedus]
  have hnat_zero : ∀ M : ℕ, M % p ^ r ≠ p ^ r - 1 → (M.choose (p ^ r - 1) : F) = 0 := by
    intro M hM
    have hluc := choose_primePow_sub_one_modEq (p := p) r M
    simp only [hM, ↓reduceIte] at hluc
    have hdvd : p ∣ M.choose (p ^ r - 1) := Nat.dvd_of_mod_eq_zero hluc
    exact (CharP.cast_eq_zero_iff F p _).2 hdvd
  split_ifs with hle
  · have hM : (weight x - (k₁ + 1)) % p ^ r ≠ p ^ r - 1 := by
      intro heq
      apply hmod
      have hsum : weight x = (weight x - (k₁ + 1)) + k₁ + 1 := by omega
      have h1 : weight x % p ^ r = ((weight x - (k₁ + 1)) % p ^ r + k₁ % p ^ r + 1) % p ^ r := by
        conv_lhs => rw [hsum]
        simp [Nat.add_mod]
      rw [h1, heq]
      have h2 : p ^ r - 1 + k₁ % p ^ r + 1 = k₁ % p ^ r + p ^ r := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_mod]
    simpa using hnat_zero _ hM
  · have hM : (k₁ - weight x + (p ^ r - 1)) % p ^ r ≠ p ^ r - 1 := by
      intro heq
      apply hmod
      have hsum : k₁ + (p ^ r - 1) = (k₁ - weight x + (p ^ r - 1)) + weight x := by omega
      have h1 : (k₁ + (p ^ r - 1)) % p ^ r =
          ((k₁ - weight x + (p ^ r - 1)) % p ^ r + weight x % p ^ r) % p ^ r := by
        rw [hsum, Nat.add_mod]
      rw [heq] at h1
      have hlt1 : k₁ % p ^ r < p ^ r := Nat.mod_lt k₁ hq_pos
      have hlt2 : weight x % p ^ r < p ^ r := Nat.mod_lt (weight x) hq_pos
      have hLHS : (k₁ + (p ^ r - 1)) % p ^ r =
          (k₁ % p ^ r + (p ^ r - 1)) % p ^ r := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p ^ r - 1 < p ^ r)]
      rw [hLHS] at h1
      have hinj : ∀ a b : ℕ, a < p ^ r → b < p ^ r →
          (a + (p ^ r - 1)) % p ^ r = (b + (p ^ r - 1)) % p ^ r → a = b := by
        intro a b ha hb hab
        rcases eq_or_ne a 0 with rfl | ha0 <;> rcases eq_or_ne b 0 with rfl | hb0
        · rfl
        · rw [zero_add, Nat.mod_eq_of_lt (by omega : p ^ r - 1 < p ^ r)] at hab
          have hb_eq : (b + (p ^ r - 1)) % p ^ r = b - 1 := by
            have : b + (p ^ r - 1) = (b - 1) + p ^ r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [zero_add, Nat.mod_eq_of_lt (by omega : p ^ r - 1 < p ^ r)] at hab
          have ha_eq : (a + (p ^ r - 1)) % p ^ r = a - 1 := by
            have : a + (p ^ r - 1) = (a - 1) + p ^ r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have ha_eq : (a + (p ^ r - 1)) % p ^ r = a - 1 := by
            have : a + (p ^ r - 1) = (a - 1) + p ^ r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hb_eq : (b + (p ^ r - 1)) % p ^ r = b - 1 := by
            have : b + (p ^ r - 1) = (b - 1) + p ^ r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      exact (hinj (k₁ % p ^ r) (weight x % p ^ r) hlt1 hlt2 (by
        simpa [add_comm] using h1)).symm
    push_cast
    rw [hnat_zero _ hM, mul_zero]

end CslibFrontier.BooleanAnalysis.SliceRank
