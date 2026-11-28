module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Affine Subspace Input Reduction for Min-Entropy Sources

For any function `f : (Fin m → ZMod 2) → (Fin n → ZMod 2)` whose pushforward of the uniform
distribution on `𝔽_2^m` has min-entropy at least `k ≥ 1`, restricting `f` to a uniformly random
affine subspace `L : 𝔽_2^{11k} → 𝔽_2^m` preserves min-entropy at least `k - 1` with probability at
least `1 - 2^{-k}`.

Consequently:
* The pushforward `f(U_m)` is within statistical distance `2^{-k}` of a finite convex combination
  of affine restrictions `f(L(U_{11k}))` each having min-entropy at least `k - 1`
  (`affine_input_reduction_convex`).
* There exists an affine map `L : 𝔽_2^{11k} → 𝔽_2^m` such that `f(L(U_{11k}))` has min-entropy at
  least `k - 1` (`affine_input_reduction_exists`).

## Main definitions

* `CslibFrontier.Probability.Extractor.IsConvexComb`: finite convex combination of distributions
  drawn from a family.
* `CslibFrontier.Probability.Extractor.IsCloseToConvexComb`: statistical-distance proximity to a
  finite convex combination of distributions.
* `CslibFrontier.Probability.Extractor.AffMap`, `applyAff`, `IsAffineMap`: affine maps
  `L(u) = A u + b` between vector spaces over `𝔽_2`.

## Main results

* `CslibFrontier.Probability.Extractor.dist_bind_left_le_dist`: data-processing inequality for
  statistical distance in the first argument of `PMF.bind`.
* `CslibFrontier.Probability.Extractor.card_bad_affMap_le`: fraction of affine maps failing to
  preserve min-entropy `k - 1` is at most `2^{-k}`.
* `CslibFrontier.Probability.Extractor.affine_input_reduction_convex`: convex-combination
  approximation of `f(U_m)` by min-entropy-`(k - 1)` affine restrictions.
* `CslibFrontier.Probability.Extractor.affine_input_reduction_exists`: existence of a single
  entropy-preserving affine restriction `L : 𝔽_2^{11k} → 𝔽_2^m`.
-/

public section

namespace CslibFrontier.Probability.Extractor

open Finset
open scoped Cslib.Probability.PMF

/-! ### Convex Combinations and Affine Maps over `𝔽_2` -/

/-- A distribution `Y` is a finite convex combination of distributions from a family `𝒳`. -/
def IsConvexComb {α : Type*} (𝒳 : Set (PMF α)) (Y : PMF α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : PMF ι) (X : ι → PMF α),
    (∀ i ∈ w.support, X i ∈ 𝒳) ∧ Y = w.bind X

/-- A distribution `Y` is within statistical distance `ε` of a finite convex combination of
distributions from `𝒳`. -/
def IsCloseToConvexComb {α : Type*} [Fintype α] (𝒳 : Set (PMF α)) (ε : ℝ) (Y : PMF α) : Prop :=
  ∃ Z : PMF α, IsConvexComb 𝒳 Z ∧ dist Y Z ≤ ε

/-- Parameterization of an affine map `L(u) = A u + b : 𝔽_2^r → 𝔽_2^m`. -/
abbrev AffMap (r m : ℕ) : Type :=
  (Fin m → Fin r → ZMod 2) × (Fin m → ZMod 2)

/-- Evaluation of a parameterized affine map `L = (A, b)` at `u ∈ 𝔽_2^r`. -/
def applyAff {r m : ℕ} (L : AffMap r m) (u : Fin r → ZMod 2) : Fin m → ZMod 2 :=
  fun i => (∑ j : Fin r, L.1 i j * u j) + L.2 i

/-- A map `L : 𝔽_2^r → 𝔽_2^m` is affine if it is represented by some `(A, b) : AffMap r m`. -/
def IsAffineMap {r m : ℕ} (L : (Fin r → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∃ M : AffMap r m, L = applyAff M

theorem applyAff_apply {r m : ℕ} (L : AffMap r m) (u : Fin r → ZMod 2) (i : Fin m) :
    applyAff L u i = (∑ j : Fin r, L.1 i j * u j) + L.2 i := by
  rfl

theorem isAffineMap_applyAff {r m : ℕ} (L : AffMap r m) : IsAffineMap (applyAff L) :=
  ⟨L, rfl⟩

/-! ### Auxiliary Probability and Linear Algebra Lemmas -/

/-- Data-processing inequality for statistical distance under `PMF.bind` in the first argument. -/
theorem dist_bind_left_le_dist {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (K : α → PMF β) :
    dist (p.bind K) (q.bind K) ≤ dist p q := by
  rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
  have hpoint (b : β) : |((p.bind K) b).toReal - ((q.bind K) b).toReal| ≤
      ∑ a : α, |(p a).toReal - (q a).toReal| * (K a b).toReal := by
    have hp : ((p.bind K) b).toReal = ∑ a : α, (p a).toReal * (K a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ =>
          ENNReal.mul_ne_top (p.apply_ne_top a) ((K a).apply_ne_top b)]
      refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    have hq : ((q.bind K) b).toReal = ∑ a : α, (q a).toReal * (K a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ =>
          ENNReal.mul_ne_top (q.apply_ne_top a) ((K a).apply_ne_top b)]
      refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    rw [hp, hq, ← Finset.sum_sub_distrib]
    calc |∑ a : α, ((p a).toReal * (K a b).toReal - (q a).toReal * (K a b).toReal)|
        ≤ ∑ a : α, |((p a).toReal - (q a).toReal) * (K a b).toReal| := by
          simp_rw [← sub_mul]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, |(p a).toReal - (q a).toReal| * (K a b).toReal := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ b : β, |((p.bind K) b).toReal - ((q.bind K) b).toReal|) / 2
      ≤ (∑ b : β, ∑ a : α, |(p a).toReal - (q a).toReal| * (K a b).toReal) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => hpoint b) (by norm_num)
    _ = (∑ a : α, |(p a).toReal - (q a).toReal| * ∑ b : β, (K a b).toReal) / 2 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    _ = (∑ a : α, |(p a).toReal - (q a).toReal|) / 2 := by
        simp_rw [Cslib.Probability.PMF.sum_toReal, mul_one]

/-- Averaging `f(L(U_r))` over all uniformly random affine maps `L : 𝔽_2^r → 𝔽_2^m` reproduces
`f(U_m)` identically. -/
private theorem uniform_bind_applyAff {r m n : ℕ}
    (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) :
    (Cslib.Probability.PMF.uniformOfFintype (AffMap r m)).bind
      (fun L => (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)) =
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f := by
  classical
  ext y
  rw [PMF.bind_apply, tsum_fintype]
  have hsingle (u : Fin r → ZMod 2) :
      (Cslib.Probability.PMF.uniformOfFintype (AffMap r m)).map (fun L => applyAff L u) =
        Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2) := by
    ext x
    rw [Cslib.Probability.PMF.uniformOfFintype_map_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply]
    have hcard : (Finset.univ.filter fun L : AffMap r m => applyAff L u = x).card =
        Fintype.card (Fin m → Fin r → ZMod 2) := by
      refine (Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_).trans (Finset.card_univ)
      · intro _ _; exact Finset.mem_univ _
      · intro L₁ hL₁ L₂ hL₂ hA
        have h1 := (Finset.mem_filter.mp hL₁).2
        have h2 := (Finset.mem_filter.mp hL₂).2
        refine Prod.ext hA (funext fun i => ?_)
        have hi1 : (∑ j : Fin r, L₁.1 i j * u j) + L₁.2 i = x i := congrFun h1 i
        have hi2 : (∑ j : Fin r, L₂.1 i j * u j) + L₂.2 i = x i := congrFun h2 i
        rw [hA] at hi1
        exact add_left_cancel (hi1.trans hi2.symm)
      · intro A _
        refine ⟨(A, fun i => x i - ∑ j : Fin r, A i j * u j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩, rfl⟩
        simp [applyAff_apply]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hcard, Fintype.card_prod, Nat.cast_mul,
      ENNReal.div_eq_inv_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm ((Fintype.card (Fin m → Fin r → ZMod 2) : ENNReal)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  have hswap : ∑ L : AffMap r m,
      Cslib.Probability.PMF.uniformOfFintype (AffMap r m) L *
        ((Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)) y =
      ∑ u : Fin r → ZMod 2,
        Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2) u *
          (((Cslib.Probability.PMF.uniformOfFintype (AffMap r m)).map
            (fun L => applyAff L u)).map f) y := by
    have hL (L : AffMap r m) :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)) y =
          ∑ u : Fin r → ZMod 2,
            if y = f (applyAff L u) then
              Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2) u
            else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Function.comp_apply]
    have hR (u : Fin r → ZMod 2) :
        (((Cslib.Probability.PMF.uniformOfFintype (AffMap r m)).map
          (fun L => applyAff L u)).map f) y =
          ∑ L : AffMap r m,
            if y = f (applyAff L u) then
              Cslib.Probability.PMF.uniformOfFintype (AffMap r m) L
            else 0 := by
      rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Function.comp_apply]
    simp_rw [hL, hR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun L _ => ?_
    split_ifs <;> ring
  rw [hswap]
  simp_rw [hsingle, ← Finset.sum_mul]
  have hsum1 : ∑ u : Fin r → ZMod 2,
      Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2) u = 1 := by
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [hsum1, one_mul]

/-- Exact `t`-wise affine independence: for any affinely independent `t`-tuple `u` in `𝔽_2^r`,
every target `y : Fin t → 𝔽_2^m` has the exact same number of realizing affine maps `L`. -/
private theorem card_affMap_eq_of_affIndep {r m t : ℕ} (ht : 1 ≤ t)
    (u : Fin t → (Fin r → ZMod 2))
    (hu : LinearIndependent (ZMod 2)
      (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩))
    (y : Fin t → (Fin m → ZMod 2)) :
    (Finset.univ.filter fun L : AffMap r m => ∀ j : Fin t, applyAff L (u j) = y j).card *
        (2 ^ m) ^ t =
      Fintype.card (AffMap r m) := by
  classical
  let v : Fin (t - 1) → (Fin r → ZMod 2) := fun j => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩
  let ev : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (t - 1) → ZMod 2) :=
    { toFun := fun row j => ∑ c : Fin r, row c * v j c
      map_add' := fun a b => by
        ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        ext j; simp [mul_assoc, Finset.mul_sum] }
  have hsurj : Function.Surjective ev := by
    let Lv : (Fin (t - 1) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      Fintype.linearCombination (ZMod 2) v
    have hker : LinearMap.ker Lv = ⊥ := Fintype.linearIndependent_iff.mp hu |> fun h => by
      rw [Submodule.eq_bot_iff]
      intro c hc
      exact funext (h c (LinearMap.mem_ker.mp hc))
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Lv hker
    intro rhs
    let φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ j : Fin (t - 1), rhs j * g x j
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s a => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨fun c => φ (Pi.single c 1), funext fun j => ?_⟩
    have hv_decomp : v j = ∑ c : Fin r, v j c • Pi.single c (1 : ZMod 2) := by
      ext c
      simp [Finset.sum_apply, Pi.single_apply]
    have hphi_v : φ (v j) = ∑ c : Fin r, φ (Pi.single c 1) * v j c := by
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hLv_single : Lv (Pi.single j (1 : ZMod 2)) = v j := by
      simp [Lv, Fintype.linearCombination_apply]
    have hg_v : g (v j) = Pi.single j (1 : ZMod 2) := by
      rw [← hLv_single]
      exact LinearMap.congr_fun hg (Pi.single j 1)
    change ∑ c : Fin r, φ (Pi.single c 1) * v j c = rhs j
    rw [← hphi_v]
    simp [φ, hg_v, Pi.single_apply]
  have hker_card : Fintype.card (LinearMap.ker ev) * 2 ^ (t - 1) = 2 ^ r := by
    have hq := (LinearMap.quotKerEquivOfSurjective ev hsurj).toEquiv
    have h1 := Fintype.card_congr hq
    have hprod := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ev)
    simp only [Nat.card_eq_fintype_card] at hprod
    rw [h1] at hprod
    simpa [Fintype.card_pi_const, ZMod.card, mul_comm] using hprod.symm
  have hfiber (rhs : Fin (t - 1) → ZMod 2) :
      (Finset.univ.filter fun row : Fin r → ZMod 2 => ev row = rhs).card =
        Fintype.card (LinearMap.ker ev) := by
    obtain ⟨row₀, hrow₀⟩ := hsurj rhs
    refine (Finset.card_bij (fun row hrow =>
        (⟨row - row₀, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hrow).2, hrow₀, sub_self]⟩ :
          LinearMap.ker ev)) ?_ ?_ ?_).trans Finset.card_univ
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      exact sub_left_injective (congrArg Subtype.val h)
    · intro k _
      refine ⟨k.1 + row₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (by simp)⟩
      rw [map_add, LinearMap.mem_ker.mp k.2, zero_add, hrow₀]
  let rhs : Fin m → (Fin (t - 1) → ZMod 2) := fun i j => y ⟨j.val + 1, by omega⟩ i - y ⟨0, ht⟩ i
  have hsol_card : (Finset.univ.filter fun L : AffMap r m =>
        ∀ j : Fin t, applyAff L (u j) = y j).card =
      Fintype.card (LinearMap.ker ev) ^ m := by
    have hrow_card : (Finset.univ.filter fun A : Fin m → Fin r → ZMod 2 =>
          ∀ i : Fin m, ev (A i) = rhs i).card =
        Fintype.card (LinearMap.ker ev) ^ m := by
      have heq : (Finset.univ.filter fun A : Fin m → Fin r → ZMod 2 =>
            ∀ i : Fin m, ev (A i) = rhs i) =
          Fintype.piFinset fun i : Fin m =>
            Finset.univ.filter fun row : Fin r → ZMod 2 => ev row = rhs i := by
        ext A; simp [Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      simp [hfiber]
    rw [← hrow_card]
    refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
    · intro L hL
      have hLy := (Finset.mem_filter.mp hL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => funext fun j => ?_⟩
      have h0 := congrFun (hLy ⟨0, ht⟩) i
      have hj := congrFun (hLy ⟨j.val + 1, by omega⟩) i
      simp only [applyAff_apply] at h0 hj
      change ∑ c : Fin r, L.1 i c * (u ⟨j.val + 1, by omega⟩ c - u ⟨0, ht⟩ c) =
        y ⟨j.val + 1, by omega⟩ i - y ⟨0, ht⟩ i
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hj, ← h0]
      ring
    · intro L₁ hL₁ L₂ hL₂ hA
      have h1 := (Finset.mem_filter.mp hL₁).2 ⟨0, ht⟩
      have h2 := (Finset.mem_filter.mp hL₂).2 ⟨0, ht⟩
      refine Prod.ext hA (funext fun i => ?_)
      have hi1 := congrFun h1 i
      have hi2 := congrFun h2 i
      simp only [applyAff_apply] at hi1 hi2
      rw [hA] at hi1
      exact add_left_cancel (hi1.trans hi2.symm)
    · intro A hA
      have hA' := (Finset.mem_filter.mp hA).2
      refine ⟨(A, fun i => y ⟨0, ht⟩ i - ∑ c : Fin r, A i c * u ⟨0, ht⟩ c),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => funext fun i => ?_⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hj_eq : j = ⟨0, ht⟩ := Fin.ext hj0
        subst hj_eq
        simp [applyAff_apply]
      · have hrow := congrFun (hA' i) ⟨j.val - 1, by omega⟩
        have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin t) = j := Fin.ext (by dsimp; omega)
        change ∑ c : Fin r, A i c * (u ⟨j.val - 1 + 1, by omega⟩ c - u ⟨0, ht⟩ c) =
          y ⟨j.val - 1 + 1, by omega⟩ i - y ⟨0, ht⟩ i at hrow
        rw [hidx] at hrow
        simp only [mul_sub, Finset.sum_sub_distrib] at hrow
        rw [applyAff_apply]
        have : (∑ c : Fin r, A i c * u j c) + (y ⟨0, ht⟩ i - ∑ c : Fin r, A i c * u ⟨0, ht⟩ c) =
            (∑ c : Fin r, A i c * u j c - ∑ c : Fin r, A i c * u ⟨0, ht⟩ c) + y ⟨0, ht⟩ i := by
          ring
        rw [this, hrow, sub_add_cancel]
  rw [hsol_card]
  have hcard_aff : Fintype.card (AffMap r m) = (2 ^ r) ^ m * 2 ^ m := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard_aff]
  have hpow : (2 ^ m) ^ t = (2 ^ (t - 1)) ^ m * 2 ^ m := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have : t - 1 + 1 = t := Nat.sub_add_cancel ht
    calc m * t = m * (t - 1 + 1) := by rw [this]
      _ = (t - 1) * m + m := by ring
  rw [hpow, ← mul_assoc, ← mul_pow, hker_card]

/-- Bernoulli lower bound on products `∏ (1 - a_i) ≥ 1 - ∑ a_i` for `a_i ∈ [0, 1]`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- Greedy counting lower bound for linearly independent `s`-tuples in a shifted subset `B - u₀`. -/
private theorem card_linIndep_in_shifted_ge {r : ℕ} (B : Finset (Fin r → ZMod 2))
    (u₀ : Fin r → ZMod 2) (s : ℕ) :
    ∏ j ∈ Finset.range s, (B.card - 2 ^ j) ≤
      ({v : Fin s → (Fin r → ZMod 2) |
        (∀ j : Fin s, v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v}).ncard := by
  classical
  have hnc : ({v : Fin s → (Fin r → ZMod 2) |
        (∀ j : Fin s, v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v}).ncard =
      (Finset.univ.filter fun v : Fin s → (Fin r → ZMod 2) =>
        (∀ j : Fin s, v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext v; simp
  rw [hnc]
  clear hnc
  induction s with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    refine Finset.card_pos.mpr ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun j => j.elim0, linearIndependent_empty_type⟩⟩⟩
  | succ s ih =>
    rw [Finset.prod_range_succ]
    set S_prev := Finset.univ.filter fun v : Fin s → (Fin r → ZMod 2) =>
      (∀ j : Fin s, v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v
    set S_cur := Finset.univ.filter fun v : Fin (s + 1) → (Fin r → ZMod 2) =>
      (∀ j : Fin (s + 1), v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v
    have hmaps : ∀ v ∈ S_cur, (fun j : Fin s => v j.castSucc) ∈ S_prev := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => hv'.1 j.castSucc, ?_⟩⟩
      exact hv'.2.comp Fin.castSucc (Fin.castSucc_injective s)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc (∏ j ∈ Finset.range s, (B.card - 2 ^ j)) * (B.card - 2 ^ s)
        ≤ S_prev.card * (B.card - 2 ^ s) := Nat.mul_le_mul_right _ ih
      _ = ∑ _v ∈ S_prev, (B.card - 2 ^ s) := by simp
      _ ≤ ∑ v ∈ S_prev, (S_cur.filter fun w => (fun j : Fin s => w j.castSucc) = v).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv' := (Finset.mem_filter.mp hv).2
          let W : Submodule (ZMod 2) (Fin r → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
          let Wfin : Finset (Fin r → ZMod 2) := Finset.univ.filter (· ∈ W)
          have hW_card : Wfin.card ≤ 2 ^ s := by
            let im : Finset (Fin r → ZMod 2) :=
              Finset.univ.image fun c : Fin s → ZMod 2 => ∑ j : Fin s, c j • v j
            have hsub : Wfin ⊆ im := by
              intro x hx
              have hxW : x ∈ W := (Finset.mem_filter.mp hx).2
              rw [Submodule.mem_span_range_iff_exists_fun] at hxW
              obtain ⟨c, rfl⟩ := hxW
              exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
            calc Wfin.card ≤ im.card := Finset.card_le_card hsub
              _ ≤ (Finset.univ : Finset (Fin s → ZMod 2)).card := Finset.card_image_le
              _ = 2 ^ s := by simp [ZMod.card]
          let goodX : Finset (Fin r → ZMod 2) := B \ (Wfin.image (· + u₀))
          have hgoodX_card : B.card - 2 ^ s ≤ goodX.card := by
            have h1 := Finset.le_card_sdiff (Wfin.image (· + u₀)) B
            have h2 : (Wfin.image (· + u₀)).card ≤ 2 ^ s := Finset.card_image_le.trans hW_card
            dsimp only [goodX]
            omega
          refine hgoodX_card.trans ?_
          refine Finset.card_le_card_of_injOn (fun x => Fin.snoc v (x - u₀)) ?_ ?_
          · intro x hx
            have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
            have hxNot : x - u₀ ∉ W := by
              intro hmem
              apply (Finset.mem_sdiff.mp hx).2
              exact Finset.mem_image.mpr ⟨x - u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩,
                sub_add_cancel x u₀⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
            · intro j
              refine Fin.lastCases ?_ (fun k => ?_) j
              · simpa [Fin.snoc_last, sub_add_cancel] using hxB
              · simpa [Fin.snoc_castSucc] using hv'.1 k
            · rw [Fintype.linearIndependent_iff]
              intro c hc
              rw [Fin.sum_univ_castSucc] at hc
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
              have hclast : c (Fin.last s) = 0 := by
                by_contra hne
                have hc1 : c (Fin.last s) = 1 := by
                  generalize hz : c (Fin.last s) = z at hne ⊢
                  fin_cases z
                  · exact absurd rfl hne
                  · rfl
                rw [hc1, one_smul] at hc
                have hx_in : x - u₀ ∈ W := by
                  have heq : x - u₀ = -(∑ i : Fin s, c i.castSucc • v i) :=
                    eq_neg_of_add_eq_zero_right hc
                  rw [heq]
                  exact Submodule.neg_mem W (Submodule.sum_mem W fun i _ =>
                    Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩))
                exact hxNot hx_in
              rw [hclast, zero_smul, add_zero] at hc
              have hcprev := Fintype.linearIndependent_iff.mp hv'.2 (fun i => c i.castSucc) hc
              intro j
              exact Fin.lastCases hclast hcprev j
            · ext j; simp [Fin.snoc_castSucc]
          · intro x₁ _ x₂ _ h
            have hlast := congrFun h (Fin.last s)
            simp only [Fin.snoc_last] at hlast
            exact sub_left_injective hlast

/-- Counting affinely independent `t`-tuples in a large subset `B ⊆ 𝔽_2^r` (`|B| ≥ 2^{t + 1}`). -/
private theorem card_affIndep_in_finset_ge {r t : ℕ} (ht : 1 ≤ t)
    (B : Finset (Fin r → ZMod 2)) (hB : 2 ^ (t + 1) ≤ B.card) :
    (3 / 4 : ℝ) * (B.card : ℝ) ^ t ≤
      (({u : Fin t → (Fin r → ZMod 2) |
        (∀ j : Fin t, u j ∈ B) ∧
        LinearIndependent (ZMod 2)
          (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)}).ncard : ℝ) := by
  classical
  set Good := Finset.univ.filter fun u : Fin t → (Fin r → ZMod 2) =>
    (∀ j : Fin t, u j ∈ B) ∧
    LinearIndependent (ZMod 2)
      (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)
  have hnc_Good : ({u : Fin t → (Fin r → ZMod 2) |
        (∀ j : Fin t, u j ∈ B) ∧
        LinearIndependent (ZMod 2)
          (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)}).ncard = Good.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext u; simp [Good]
  rw [hnc_Good]
  have hmaps : ∀ u ∈ Good, u ⟨0, ht⟩ ∈ B := fun u hu => (Finset.mem_filter.mp hu).2.1 ⟨0, ht⟩
  have hnat : B.card * ∏ j ∈ Finset.range (t - 1), (B.card - 2 ^ j) ≤ Good.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc B.card * ∏ j ∈ Finset.range (t - 1), (B.card - 2 ^ j)
        = ∑ _u₀ ∈ B, ∏ j ∈ Finset.range (t - 1), (B.card - 2 ^ j) := by simp
      _ ≤ ∑ u₀ ∈ B, (Good.filter fun u => u ⟨0, ht⟩ = u₀).card := by
          refine Finset.sum_le_sum fun u₀ hu₀ => ?_
          refine (card_linIndep_in_shifted_ge B u₀ (t - 1)).trans ?_
          have hsh : ({v : Fin (t - 1) → (Fin r → ZMod 2) |
                (∀ j : Fin (t - 1), v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v}).ncard =
              (Finset.univ.filter fun v : Fin (t - 1) → (Fin r → ZMod 2) =>
                (∀ j : Fin (t - 1), v j + u₀ ∈ B) ∧ LinearIndependent (ZMod 2) v).card := by
            rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
            congr 1; ext v; simp
          rw [hsh]
          let emb : (Fin (t - 1) → (Fin r → ZMod 2)) → (Fin t → (Fin r → ZMod 2)) :=
            fun v j => if hj : j.val = 0 then u₀ else v ⟨j.val - 1, by omega⟩ + u₀
          refine Finset.card_le_card_of_injOn emb ?_ ?_
          · intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
            · intro j
              by_cases hj : j.val = 0
              · simp [emb, hj, hu₀]
              · simp [emb, hj, hv'.1]
            · have hfun : (fun j : Fin (t - 1) =>
                  emb v ⟨j.val + 1, by omega⟩ - emb v ⟨0, ht⟩) = v := by
                ext j c
                simp [emb]
              rw [hfun]
              exact hv'.2
            · simp [emb]
          · intro v₁ _ v₂ _ h
            ext j c
            have hj := congrFun (congrFun h ⟨j.val + 1, by omega⟩) c
            simp only [emb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel, Pi.add_apply] at hj
            exact add_right_cancel hj
  have hBpos : (0 : ℝ) < B.card := by
    have : 1 ≤ B.card := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hB
    exact Nat.cast_pos.mpr this
  have hsub_cast (j : ℕ) (hj : j ∈ Finset.range (t - 1)) :
      ((B.card - 2 ^ j : ℕ) : ℝ) = (B.card : ℝ) * (1 - (2 : ℝ) ^ j / (B.card : ℝ)) := by
    have hj_lt : j < t - 1 := Finset.mem_range.mp hj
    have hpow_le : 2 ^ j ≤ B.card :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : j ≤ t + 1)).trans hB
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hprod_eq : ((B.card * ∏ j ∈ Finset.range (t - 1), (B.card - 2 ^ j) : ℕ) : ℝ) =
      (B.card : ℝ) ^ t * ∏ j ∈ Finset.range (t - 1), (1 - (2 : ℝ) ^ j / (B.card : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_prod]
    trans (B.card : ℝ) * ∏ j ∈ Finset.range (t - 1),
        ((B.card : ℝ) * (1 - (2 : ℝ) ^ j / (B.card : ℝ)))
    · congr 1
      exact Finset.prod_congr rfl hsub_cast
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc,
        ← pow_succ', Nat.sub_add_cancel ht]
  have hbern : 3 / 4 ≤ ∏ j ∈ Finset.range (t - 1), (1 - (2 : ℝ) ^ j / (B.card : ℝ)) := by
    have h1 := one_sub_sum_le_prod_one_sub (Finset.range (t - 1))
      (fun j => (2 : ℝ) ^ j / (B.card : ℝ))
      (fun j _ => by positivity)
      (fun j hj => by
        have hj_lt : j < t - 1 := Finset.mem_range.mp hj
        have hle : (2 : ℝ) ^ j ≤ (B.card : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : j ≤ t + 1)).trans hB
        exact (div_le_one hBpos).mpr hle)
    refine le_trans ?_ h1
    have hgeom : ∑ j ∈ Finset.range (t - 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (t - 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (t - 1)
      linarith
    rw [← Finset.sum_div, hgeom]
    have hBreal : (2 : ℝ) ^ (t + 1) ≤ (B.card : ℝ) := by exact_mod_cast hB
    have hpow_rel : (2 : ℝ) ^ (t - 1) * 4 = (2 : ℝ) ^ (t + 1) := by
      have : t - 1 + 2 = t + 1 := by omega
      rw [← this, pow_add]; norm_num
    have hdiv : ((2 : ℝ) ^ (t - 1) - 1) / (B.card : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  calc (3 / 4 : ℝ) * (B.card : ℝ) ^ t
      ≤ (B.card : ℝ) ^ t * ∏ j ∈ Finset.range (t - 1), (1 - (2 : ℝ) ^ j / (B.card : ℝ)) := by
        rw [mul_comm (3 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = ((B.card * ∏ j ∈ Finset.range (t - 1), (B.card - 2 ^ j) : ℕ) : ℝ) := hprod_eq.symm
    _ ≤ (Good.card : ℝ) := by exact_mod_cast hnat

/-! ### Main Input-Reduction Theorems -/

/-- For `r = 11k` and `k ≥ 1`, at most a `2^{-k}` fraction of affine maps `L : 𝔽_2^{11k} → 𝔽_2^m`
fail to satisfy `H_∞(f(L(U_{11k}))) ≥ k - 1`. -/
theorem card_bad_affMap_le {m n k : ℕ} (hk : 1 ≤ k)
    (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hH : (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f)) :
    let r := 11 * k
    let Bad := Finset.univ.filter fun L : AffMap r m =>
      ¬ (((k : ℝ) - 1) ≤ Cslib.Probability.PMF.minEntropy
        ((Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)))
    (Bad.card : ℝ) / (Fintype.card (AffMap r m) : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  classical
  intro r Bad
  set t := 10 * k
  have ht : 1 ≤ t := by omega
  let AffIndep : Finset (Fin t → (Fin r → ZMod 2)) :=
    Finset.univ.filter fun u =>
      LinearIndependent (ZMod 2)
        (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)
  let monoCount (L : AffMap r m) : ℕ :=
    (AffIndep.filter fun u => ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩))).card
  let p (y : Fin n → ZMod 2) : ℝ :=
    (((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f) y).toReal
  have hp_le (y : Fin n → ZMod 2) : p y ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    (Cslib.Probability.PMF.le_minEntropy_iff _).mp hH y
  have hp_sum : ∑ y : Fin n → ZMod 2, p y = 1 := Cslib.Probability.PMF.sum_toReal _
  have hp_nonneg (y : Fin n → ZMod 2) : 0 ≤ p y := ENNReal.toReal_nonneg
  have hp_pow_sum : ∑ y : Fin n → ZMod 2, (p y) ^ t ≤ ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := by
    calc ∑ y : Fin n → ZMod 2, (p y) ^ t
        = ∑ y : Fin n → ZMod 2, p y * (p y) ^ (t - 1) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← pow_succ', Nat.sub_add_cancel ht]
      _ ≤ ∑ y : Fin n → ZMod 2, p y * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hp_nonneg y) (hp_le y) _) (hp_nonneg y)
      _ = ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
  have hsingle_u (u : Fin t → (Fin r → ZMod 2)) (hu : u ∈ AffIndep) :
      ((Finset.univ.filter fun L : AffMap r m =>
          ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩))).card : ℝ) =
        (Fintype.card (AffMap r m) : ℝ) * ∑ y : Fin n → ZMod 2, (p y) ^ t := by
    have hu_li := (Finset.mem_filter.mp hu).2
    let S_L := Finset.univ.filter fun L : AffMap r m =>
      ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩))
    have hS_split : S_L.card =
        ∑ y : Fin n → ZMod 2,
          (Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = y).card := by
      have hmaps : ∀ L ∈ S_L,
          f (applyAff L (u ⟨0, ht⟩)) ∈ (Finset.univ : Finset (Fin n → ZMod 2)) :=
        fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; ext L
      simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩ j; exact (h1 j).trans h2
      · intro h; exact ⟨fun j => (h j).trans (h ⟨0, ht⟩).symm, h ⟨0, ht⟩⟩
    have hfiber_y (y : Fin n → ZMod 2) :
        ((Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = y).card : ℝ) =
          (Fintype.card (AffMap r m) : ℝ) * (p y) ^ t := by
      let Fy : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x => f x = y
      let TuplesY : Finset (Fin t → (Fin m → ZMod 2)) :=
        Finset.univ.filter fun x => ∀ j : Fin t, x j ∈ Fy
      have hT_card : TuplesY.card = Fy.card ^ t := by
        have : TuplesY = Fintype.piFinset fun _ : Fin t => Fy := by
          ext x; simp [TuplesY, Fintype.mem_piFinset]
        rw [this, Fintype.card_piFinset]
        simp
      have hmaps2 : ∀ L ∈ (Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = y),
          (fun j : Fin t => applyAff L (u j)) ∈ TuplesY := by
        intro L hL
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2 j⟩⟩
      have hmul_nat : (Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = y).card * (2 ^ m) ^ t =
          Fy.card ^ t * Fintype.card (AffMap r m) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps2, Finset.sum_mul]
        have hterm : ∀ x ∈ TuplesY,
            ((Finset.univ.filter fun L : AffMap r m =>
                ∀ j : Fin t, f (applyAff L (u j)) = y).filter
              fun L => (fun j : Fin t => applyAff L (u j)) = x).card * (2 ^ m) ^ t =
            Fintype.card (AffMap r m) := by
          intro x hx
          have heq : ((Finset.univ.filter fun L : AffMap r m =>
                ∀ j : Fin t, f (applyAff L (u j)) = y).filter
              fun L => (fun j : Fin t => applyAff L (u j)) = x) =
              Finset.univ.filter fun L : AffMap r m => ∀ j : Fin t, applyAff L (u j) = x j := by
            ext L
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h j => congrFun h.2 j
            · intro h
              refine ⟨fun j => ?_, funext h⟩
              rw [h j]
              exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).2 j)).2
          rw [heq]
          exact card_affMap_eq_of_affIndep ht u hu_li x
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hT_card]
      have hpy : p y = (Fy.card : ℝ) / (2 : ℝ) ^ m := by
        dsimp only [p]
        rw [Cslib.Probability.PMF.uniformOfFintype_map_apply, ENNReal.toReal_div,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        simp [Fy, ZMod.card]
      rw [hpy, div_pow, mul_div_assoc']
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ t := by positivity
      rw [eq_div_iff hpos.ne']
      have hmul_r : ((Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = y).card : ℝ) * ((2 : ℝ) ^ m) ^ t =
          (Fy.card : ℝ) ^ t * (Fintype.card (AffMap r m) : ℝ) := by
        exact_mod_cast hmul_nat
      linarith
    rw [hS_split, Nat.cast_sum]
    simp_rw [hfiber_y, ← Finset.mul_sum]
  have hsum_upper : (∑ L : AffMap r m, (monoCount L : ℝ)) ≤
      (Fintype.card (AffMap r m) : ℝ) * (2 : ℝ) ^ (r * t) * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := by
    have hdouble : ∑ L : AffMap r m, (monoCount L : ℝ) =
        ∑ u ∈ AffIndep, ((Finset.univ.filter fun L : AffMap r m =>
          ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩))).card : ℝ) := by
      have hnat_d : ∑ L : AffMap r m, monoCount L =
          ∑ u ∈ AffIndep, (Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩))).card := by
        simp_rw [monoCount, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      exact_mod_cast hnat_d
    rw [hdouble]
    have hcard_aff : (AffIndep.card : ℝ) ≤ (2 : ℝ) ^ (r * t) := by
      have h1 : AffIndep.card ≤ Fintype.card (Fin t → (Fin r → ZMod 2)) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin t → (Fin r → ZMod 2)) = 2 ^ (r * t) := by
        simp [ZMod.card, pow_mul]
      exact_mod_cast h2 ▸ h1
    calc ∑ u ∈ AffIndep, ((Finset.univ.filter fun L : AffMap r m =>
            ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩))).card : ℝ)
        = ∑ u ∈ AffIndep, (Fintype.card (AffMap r m) : ℝ) * ∑ y : Fin n → ZMod 2, (p y) ^ t :=
          Finset.sum_congr rfl hsingle_u
      _ = (AffIndep.card : ℝ) *
            ((Fintype.card (AffMap r m) : ℝ) * ∑ y : Fin n → ZMod 2, (p y) ^ t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (r * t) *
            ((Fintype.card (AffMap r m) : ℝ) * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1)) := by
          refine mul_le_mul hcard_aff
            (mul_le_mul_of_nonneg_left hp_pow_sum (Nat.cast_nonneg _))
            (by positivity) (by positivity)
      _ = (Fintype.card (AffMap r m) : ℝ) * (2 : ℝ) ^ (r * t) *
            ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := by
          ring
  have hbad_lower (L : AffMap r m) (hL : L ∈ Bad) :
      (3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t ≤ (monoCount L : ℝ) := by
    have hnot := (Finset.mem_filter.mp hL).2
    rw [Cslib.Probability.PMF.le_minEntropy_iff] at hnot
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    let B : Finset (Fin r → ZMod 2) := Finset.univ.filter fun x => f (applyAff L x) = y
    have hB_gt : (2 : ℝ) ^ (t + 1) < (B.card : ℝ) := by
      have hmass : (((Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map
            (f ∘ applyAff L)) y).toReal = (B.card : ℝ) / (2 : ℝ) ^ r := by
        rw [Cslib.Probability.PMF.uniformOfFintype_map_apply, ENNReal.toReal_div,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        simp [B, ZMod.card]
      rw [hmass] at hy
      have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [lt_div_iff₀ hr_pos] at hy
      have hpow_eq : (2 : ℝ) ^ (-((k : ℝ) - 1)) * (2 : ℝ) ^ r = (2 : ℝ) ^ (t + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_natCast (2 : ℝ) (t + 1)]
        congr 1
        have : r = t + k := by omega
        push_cast [this]
        ring
      rwa [hpow_eq] at hy
    have hB_ge : 2 ^ (t + 1) ≤ B.card := by
      have hB_r : ((2 ^ (t + 1) : ℕ) : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast le_of_lt hB_gt
      exact_mod_cast hB_r
    have hB_mono : (Finset.univ.filter fun u : Fin t → (Fin r → ZMod 2) =>
          (∀ j : Fin t, u j ∈ B) ∧
          LinearIndependent (ZMod 2)
            (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)) ⊆
        AffIndep.filter fun u =>
          ∀ j : Fin t, f (applyAff L (u j)) = f (applyAff L (u ⟨0, ht⟩)) := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2⟩, fun j => ?_⟩
      have hj := (Finset.mem_filter.mp (hu'.1 j)).2
      have h0 := (Finset.mem_filter.mp (hu'.1 ⟨0, ht⟩)).2
      exact hj.trans h0.symm
    calc (3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t
        ≤ (3 / 4 : ℝ) * (B.card : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB_ge) t) (by norm_num)
      _ ≤ ((Finset.univ.filter fun u : Fin t → (Fin r → ZMod 2) =>
            (∀ j : Fin t, u j ∈ B) ∧
            LinearIndependent (ZMod 2)
              (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)).card : ℝ) := by
          have hnc_B : ({u : Fin t → (Fin r → ZMod 2) |
                (∀ j : Fin t, u j ∈ B) ∧
                LinearIndependent (ZMod 2)
                  (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)}).ncard =
              (Finset.univ.filter fun u : Fin t → (Fin r → ZMod 2) =>
                (∀ j : Fin t, u j ∈ B) ∧
                LinearIndependent (ZMod 2)
                  (fun j : Fin (t - 1) => u ⟨j.val + 1, by omega⟩ - u ⟨0, ht⟩)).card := by
            rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
            congr 1; ext u; simp
          rw [← hnc_B]
          exact card_affIndep_in_finset_ge ht B hB_ge
      _ ≤ (monoCount L : ℝ) := by exact_mod_cast Finset.card_le_card hB_mono
  have hmarkov : (Bad.card : ℝ) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t) ≤
      (Fintype.card (AffMap r m) : ℝ) * (2 : ℝ) ^ (r * t) * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := by
    calc (Bad.card : ℝ) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t)
        = ∑ _L ∈ Bad, (3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t := by simp
      _ ≤ ∑ L ∈ Bad, (monoCount L : ℝ) := Finset.sum_le_sum hbad_lower
      _ ≤ ∑ L : AffMap r m, (monoCount L : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun L => Nat.cast_nonneg _
      _ ≤ (Fintype.card (AffMap r m) : ℝ) * (2 : ℝ) ^ (r * t) *
            ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) := hsum_upper
  have hcard_pos : (0 : ℝ) < (Fintype.card (AffMap r m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℝ) < (3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t := by positivity
  rw [div_le_iff₀ hcard_pos]
  have hpow_ratio : (2 : ℝ) ^ (r * t) * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) ≤
      (2 : ℝ) ^ (-(k : ℤ)) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t) := by
    have h1 : (2 : ℝ) ^ (r * t) * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1) =
        (2 : ℝ) ^ ((r * t : ℝ) - (k : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (r * t), ← Real.rpow_natCast _ (t - 1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) ^ (t + 1)) ^ t =
        (2 : ℝ) ^ (-(k : ℝ) + ((t + 1) * t : ℕ)) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, ← pow_mul,
        ← Real.rpow_natCast (2 : ℝ) ((t + 1) * t), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [h1, mul_left_comm, h2]
    have h8 : (2 : ℝ) ^ ((r * t : ℝ) - (k : ℝ) * ((t - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (8 * k) =
        (2 : ℝ) ^ (-(k : ℝ) + ((t + 1) * t : ℕ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (8 * k), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht, Nat.cast_one]
      rw [ht1]
      have hr : (r : ℝ) = 11 * (k : ℝ) := by exact_mod_cast (rfl : r = 11 * k)
      have ht' : (t : ℝ) = 10 * (k : ℝ) := by exact_mod_cast (rfl : t = 10 * k)
      push_cast [Nat.cast_mul, Nat.cast_add]
      rw [hr, ht']
      ring
    have h256 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (8 * k) := by
      have : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (8 * k) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 8 ≤ 8 * k)
      linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
    rw [← h8]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      ((r * t : ℝ) - (k : ℝ) * ((t - 1 : ℕ) : ℝ))]
  have hle : (Bad.card : ℝ) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t) ≤
      ((2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (AffMap r m) : ℝ)) *
        ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t) := by
    calc (Bad.card : ℝ) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t)
        ≤ (Fintype.card (AffMap r m) : ℝ) *
            ((2 : ℝ) ^ (r * t) * ((2 : ℝ) ^ (-(k : ℝ))) ^ (t - 1)) := by
          linarith
      _ ≤ (Fintype.card (AffMap r m) : ℝ) *
            ((2 : ℝ) ^ (-(k : ℤ)) * ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t)) :=
          mul_le_mul_of_nonneg_left hpow_ratio hcard_pos.le
      _ = ((2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (AffMap r m) : ℝ)) *
            ((3 / 4 : ℝ) * ((2 : ℝ) ^ (t + 1)) ^ t) := by ring
  exact le_of_mul_le_mul_right hle hden_pos

/-- If `H_∞(f(U_m)) ≥ k` (`k ≥ 1`), then `f(U_m)` is `2^{-k}`-close in statistical distance to a
convex combination of distributions `f(L(U_{11k}))` over affine maps `L : 𝔽_2^{11k} → 𝔽_2^m` each
satisfying `H_∞(f(L(U_{11k}))) ≥ k - 1`. -/
theorem affine_input_reduction_convex {m n k : ℕ} (hk : 1 ≤ k)
    (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hH : (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f)) :
    IsCloseToConvexComb
      {Y : PMF (Fin n → ZMod 2) | ∃ L : AffMap (11 * k) m,
        Y = (Cslib.Probability.PMF.uniformOfFintype (Fin (11 * k) → ZMod 2)).map (f ∘ applyAff L) ∧
        (k : ℝ) - 1 ≤ Cslib.Probability.PMF.minEntropy Y}
      ((2 : ℝ) ^ (-(k : ℤ)))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f) := by
  classical
  set r := 11 * k
  let K : AffMap r m → PMF (Fin n → ZMod 2) := fun L =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin r → ZMod 2)).map (f ∘ applyAff L)
  let Good : Set (AffMap r m) := {L | (k : ℝ) - 1 ≤ Cslib.Probability.PMF.minEntropy (K L)}
  let BadFin : Finset (AffMap r m) := Finset.univ.filter fun L => L ∉ Good
  have hbad := card_bad_affMap_le hk f hH
  have hbad_lt1 : (BadFin.card : ℝ) / (Fintype.card (AffMap r m) : ℝ) < 1 := by
    calc (BadFin.card : ℝ) / (Fintype.card (AffMap r m) : ℝ)
        ≤ (2 : ℝ) ^ (-(k : ℤ)) := hbad
      _ ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ < 1 := by norm_num
  have hcard_pos : (0 : ℝ) < (Fintype.card (AffMap r m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hbad_lt_all : BadFin.card < Fintype.card (AffMap r m) := by
    have : (BadFin.card : ℝ) < (Fintype.card (AffMap r m) : ℝ) := (div_lt_one hcard_pos).mp hbad_lt1
    exact_mod_cast this
  have hgood_ne :
      ∃ L ∈ Good, L ∈ (Cslib.Probability.PMF.uniformOfFintype (AffMap r m)).support := by
    by_contra hall
    push Not at hall
    have hall_bad : BadFin = Finset.univ := by
      ext L
      simp only [BadFin, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro hL
      exact hall L hL (Cslib.Probability.PMF.mem_support_uniformOfFintype L)
    have : BadFin.card = Fintype.card (AffMap r m) := by rw [hall_bad, Finset.card_univ]
    omega
  let μ := Cslib.Probability.PMF.uniformOfFintype (AffMap r m)
  let w := μ.filter Good hgood_ne
  refine ⟨w.bind K, ⟨AffMap r m, inferInstance, w, K, ?_, rfl⟩, ?_⟩
  · intro L hL
    have hLg : L ∈ Good := (PMF.mem_support_filter_iff hgood_ne).mp hL |>.1
    exact ⟨L, rfl, hLg⟩
  · calc dist ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f) (w.bind K)
        = dist (μ.bind K) (w.bind K) := by rw [uniform_bind_applyAff]
      _ ≤ dist μ w := dist_bind_left_le_dist μ w K
      _ = (μ.toOuterMeasure Goodᶜ).toReal := Cslib.Probability.PMF.dist_filter μ Good hgood_ne
      _ = (BadFin.card : ℝ) / (Fintype.card (AffMap r m) : ℝ) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
          congr 2
      _ ≤ (2 : ℝ) ^ (-(k : ℤ)) := hbad

/-- If `H_∞(f(U_m)) ≥ k` (`k ≥ 1`), then there exists an affine map `L : 𝔽_2^{11k} → 𝔽_2^m` such
that `H_∞(f(L(U_{11k}))) ≥ k - 1`. -/
theorem affine_input_reduction_exists {m n k : ℕ} (hk : 1 ≤ k)
    (f : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hH : (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f)) :
    ∃ L : AffMap (11 * k) m,
      (k : ℝ) - 1 ≤ Cslib.Probability.PMF.minEntropy
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (11 * k) → ZMod 2)).map
          (f ∘ applyAff L)) := by
  obtain ⟨_, ⟨ι, _, w, X, hX, _⟩, _⟩ := affine_input_reduction_convex hk f hH
  obtain ⟨i, hi⟩ := w.support_nonempty
  obtain ⟨L, hEq, hEnt⟩ := hX i hi
  exact ⟨L, hEq ▸ hEnt⟩

end CslibFrontier.Probability.Extractor
