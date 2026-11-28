module

public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Loops
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Power-of-Two Expanders, Bipartite Dispersers, and Varying-Set Hitting Bounds

Standalone combinatorial expander and disperser constructions built over `Cslib.RotationMap`:

* `CslibFrontier.BiregularBipartite` and `CslibFrontier.BiregularBipartite.IsDisperser`:
  bi-regular bipartite multigraphs, edge double-counting, and $(\delta, \beta)$-dispersers.
* `CslibFrontier.powerTwoExpander` and `CslibFrontier.powerTwoExpander_spectral_bound`:
  explicit power-of-two degree regular expander multigraphs on every vertex count `n` with degree
  `T(Δ) = Θ(Δ)` and unnormalized second eigenvalue at most `T(Δ)^κ` for an explicit universal
  constant `κ < 1`, constructed by self-loop padding and powering of
  `Cslib.RotationMap.arithmeticExpander`.
* `CslibFrontier.card_filter_walkAt_eq`: exact step-wise uniformity of uniformly random walks on
  any regular rotation map.
* `CslibFrontier.walkBiregular` and `CslibFrontier.exists_walkBiregular_disperser`:
  explicit $(e \beta^w, \beta)$-dispersers and $(3 \beta^w, \beta)$-dispersers obtained from
  random walks on `powerTwoExpander`.
* `CslibFrontier.expect_ite_mem_walk_sq_le_geom`,
  `CslibFrontier.dens_filter_forall_walkAt_mem_le_avg`, and
  `CslibFrontier.dens_filter_forall_walkAt_mem_le_pow_of_avg`: varying-set average-density
  expander-walk hitting bounds via geometric-mean operator decomposition and AM-GM.
-/

public section

namespace CslibFrontier

open scoped BigOperators
open Cslib Cslib.RotationMap

/-! ### Bi-Regular Bipartite Multigraphs and $(\delta, \beta)$-Dispersers -/

/-- A bi-regular bipartite multigraph between `Fin leftSize` (every left vertex has degree
`leftDeg`) and `Fin rightSize` (every right vertex has degree `rightDeg`), encoded by the left
incidence map `nbr`. -/
structure BiregularBipartite where
  /-- Cardinality of the left bipartition. -/
  leftSize : ℕ
  /-- Cardinality of the right bipartition. -/
  rightSize : ℕ
  /-- Uniform degree of every left vertex. -/
  leftDeg : ℕ
  /-- Uniform degree of every right vertex. -/
  rightDeg : ℕ
  /-- The `j`-th right neighbor of left vertex `u`. -/
  nbr : Fin leftSize → Fin leftDeg → Fin rightSize
  /-- Every right vertex has exactly `rightDeg` incident edges. -/
  right_regular : ∀ v : Fin rightSize,
    (Finset.univ.filter fun p : Fin leftSize × Fin leftDeg ↦ nbr p.1 p.2 = v).card = rightDeg

namespace BiregularBipartite

/-- Double-counting edge count in a bi-regular bipartite multigraph. -/
theorem double_count (G : BiregularBipartite) :
    G.leftSize * G.leftDeg = G.rightSize * G.rightDeg := by
  classical
  have h1 : ∑ v : Fin G.rightSize,
      (Finset.univ.filter fun p : Fin G.leftSize × Fin G.leftDeg ↦ G.nbr p.1 p.2 = v).card =
      G.rightSize * G.rightDeg := by
    simp [G.right_regular]
  have h2 : ∑ v : Fin G.rightSize,
      (Finset.univ.filter fun p : Fin G.leftSize × Fin G.leftDeg ↦ G.nbr p.1 p.2 = v).card =
      G.leftSize * G.leftDeg := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ p : Fin G.leftSize × Fin G.leftDeg,
        (∑ v : Fin G.rightSize, if G.nbr p.1 p.2 = v then (1 : ℕ) else 0) = 1 := fun p ↦ by
      rw [Finset.sum_eq_single (G.nbr p.1 p.2)]
      · simp
      · intro v _ hne
        exact ite_eq_right (Ne.symm hne)
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp [hinner]
  omega

/-- A bi-regular bipartite multigraph `G` is a $(\delta, \beta)$-disperser if for every right
subset `V'` with `|V'| ≤ β |V|`, at most `δ |U|` left vertices have all neighbors inside `V'`. -/
def IsDisperser (G : BiregularBipartite) (δ β : ℝ) : Prop :=
  ∀ V' : Finset (Fin G.rightSize),
    (V'.card : ℝ) ≤ β * (G.rightSize : ℝ) →
      ((Finset.univ.filter fun u : Fin G.leftSize ↦ ∀ j : Fin G.leftDeg, G.nbr u j ∈ V').card : ℝ)
        ≤ δ * (G.leftSize : ℝ)

theorem isDisperser_iff (G : BiregularBipartite) (δ β : ℝ) :
    G.IsDisperser δ β ↔
      ∀ V' : Finset (Fin G.rightSize),
        (V'.card : ℝ) ≤ β * (G.rightSize : ℝ) →
          ((Finset.univ.filter fun u : Fin G.leftSize ↦
            ∀ j : Fin G.leftDeg, G.nbr u j ∈ V').card : ℝ) ≤ δ * (G.leftSize : ℝ) := by
  rfl

end BiregularBipartite

/-! ### Explicit Power-of-Two Expander Family -/

/-- Exponent `98` giving exact power-of-two base degree `2^98 > 2 * 257^12`. -/
abbrev baseExpanderExp : ℕ := 98

/-- Exact power-of-two base degree `2^98`. -/
abbrev baseExpanderDeg : ℕ := 2 ^ baseExpanderExp

/-- Number of self-loops added to `arithmeticExpander` to round its degree to `2^98`. -/
abbrev baseLoopCount : ℕ := baseExpanderDeg - 2 * 257 ^ 12

/-- Edge-label type of `basePowTwoExpander`. -/
abbrev BasePowTwoLabel : Type :=
  AffinePlaneFamilyLabel (ZMod 257) 257 ⊕ Fin baseLoopCount

/-- Base expander on `Fin n` with exact power-of-two degree `2^98`, obtained by adding self-loops
to `Cslib.RotationMap.arithmeticExpander`. -/
def basePowTwoExpander (n : ℕ) : RotationMap (Fin n) BasePowTwoLabel :=
  (arithmeticExpander n).addLoops (Fin baseLoopCount)

theorem basePowTwoExpander_neighbor_inl (n : ℕ) (v : Fin n)
    (a : AffinePlaneFamilyLabel (ZMod 257) 257) :
    (basePowTwoExpander n).neighbor v (Sum.inl a) = ((arithmeticExpander n).rot (v, a)).1 := by
  rfl

theorem basePowTwoExpander_neighbor_inr (n : ℕ) (v : Fin n) (b : Fin baseLoopCount) :
    (basePowTwoExpander n).neighbor v (Sum.inr b) = v := by
  rfl

theorem card_basePowTwoLabel : Fintype.card BasePowTwoLabel = baseExpanderDeg := by
  have h0 : Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hle : 2 * 257 ^ 12 ≤ baseExpanderDeg := by norm_num [baseExpanderDeg, baseExpanderExp]
  simp only [BasePowTwoLabel, Fintype.card_sum, Fintype.card_fin, h0, baseLoopCount]
  omega

/-- Uniform spectral expansion upper bound `1 - 9 / (800 * 257^16) < 1` for
`basePowTwoExpander n`. -/
noncomputable def baseSpectralBound : ℝ :=
  1 - 9 / (800 * (257 : ℝ) ^ 16)

theorem baseSpectralBound_pos : 0 < baseSpectralBound := by
  unfold baseSpectralBound
  norm_num

theorem baseSpectralBound_lt_one : baseSpectralBound < 1 := by
  unfold baseSpectralBound
  norm_num

theorem spectralExpansion_basePowTwoExpander_le (n : ℕ) :
    (basePowTwoExpander n).spectralExpansion ≤ baseSpectralBound := by
  have h0 : Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hstep := (arithmeticExpander n).spectralExpansion_addLoops_le (E := Fin baseLoopCount)
  have harith := spectralExpansion_arithmeticExpander_le n
  have hD0_le : 2 * 257 ^ 12 ≤ baseExpanderDeg := by norm_num [baseExpanderDeg, baseExpanderExp]
  have hD0_half : baseExpanderDeg ≤ 2 * (2 * 257 ^ 12) := by
    norm_num [baseExpanderDeg, baseExpanderExp]
  have hsum_cast : ((2 * 257 ^ 12 : ℕ) : ℝ) + ((baseLoopCount : ℕ) : ℝ) =
      (baseExpanderDeg : ℝ) := by
    exact_mod_cast (show 2 * 257 ^ 12 + baseLoopCount = baseExpanderDeg by
      dsimp only [baseLoopCount]; omega)
  have hD1_pos : (0 : ℝ) < (baseExpanderDeg : ℝ) := by
    unfold baseExpanderDeg baseExpanderExp; positivity
  refine hstep.trans ?_
  rw [h0, Fintype.card_fin, hsum_cast]
  have hnum : ((2 * 257 ^ 12 : ℕ) : ℝ) * (arithmeticExpander n).spectralExpansion +
      (baseLoopCount : ℝ) ≤
      ((2 * 257 ^ 12 : ℕ) : ℝ) * (1 - 9 / (400 * (257 : ℝ) ^ 16)) + (baseLoopCount : ℝ) := by
    gcongr
  refine (div_le_div_of_nonneg_right hnum hD1_pos.le).trans ?_
  rw [div_le_iff₀ hD1_pos]
  set D0 : ℝ := ((2 * 257 ^ 12 : ℕ) : ℝ)
  set L : ℝ := (baseLoopCount : ℝ)
  set D1 : ℝ := (baseExpanderDeg : ℝ)
  have hhalf_r : D1 ≤ 2 * D0 := by dsimp only [D0, D1]; exact_mod_cast hD0_half
  set eps : ℝ := 9 / (800 * (257 : ℝ) ^ 16)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have h2eps : 9 / (400 * (257 : ℝ) ^ 16) = 2 * eps := by dsimp only [eps]; ring
  rw [h2eps]
  unfold baseSpectralBound
  change D0 * (1 - 2 * eps) + L ≤ (1 - eps) * D1
  have hmul : D1 * eps ≤ (2 * D0) * eps := mul_le_mul_of_nonneg_right hhalf_r heps.le
  linarith

/-- The `t`-th power of `basePowTwoExpander n`: an explicit regular multigraph on `Fin n` with
exact power-of-two degree `(2^98)^t = 2^(98 * t)`. -/
def powerTwoExpander (n t : ℕ) : RotationMap (Fin n) (Fin t → BasePowTwoLabel) :=
  (basePowTwoExpander n).pow t

theorem powerTwoExpander_neighbor_zero (n : ℕ) (v : Fin n) (f : Fin 0 → BasePowTwoLabel) :
    (powerTwoExpander n 0).neighbor v f = v := by
  rfl

theorem powerTwoExpander_neighbor_succ (n t : ℕ) (v : Fin n)
    (f : Fin (t + 1) → BasePowTwoLabel) :
    (powerTwoExpander n (t + 1)).neighbor v f =
      (powerTwoExpander n t).neighbor ((basePowTwoExpander n).neighbor v (f 0)) (Fin.tail f) := by
  rfl

theorem card_powerTwoExpander_label (t : ℕ) :
    Fintype.card (Fin t → BasePowTwoLabel) = baseExpanderDeg ^ t := by
  rw [Fintype.card_fun, Fintype.card_fin, card_basePowTwoLabel]

theorem spectralExpansion_powerTwoExpander_le (n t : ℕ) :
    (powerTwoExpander n t).spectralExpansion ≤ baseSpectralBound ^ t := by
  refine ((basePowTwoExpander n).spectralExpansion_pow_le t).trans ?_
  exact pow_le_pow_left₀ (basePowTwoExpander n).spectralExpansion_nonneg
    (spectralExpansion_basePowTwoExpander_le n) t

/-- Universal spectral exponent `κ = 1 + log μ₁ / log (2^98) < 1`. -/
noncomputable def expanderKappa : ℝ :=
  1 + Real.log baseSpectralBound / Real.log (baseExpanderDeg : ℝ)

theorem expanderKappa_eq :
    expanderKappa = 1 + Real.log baseSpectralBound / Real.log (baseExpanderDeg : ℝ) := by
  rfl

theorem expanderKappa_lt_one : expanderKappa < 1 := by
  unfold expanderKappa
  have hlog_neg : Real.log baseSpectralBound < 0 :=
    Real.log_neg baseSpectralBound_pos baseSpectralBound_lt_one
  have hlog_pos : 0 < Real.log (baseExpanderDeg : ℝ) :=
    Real.log_pos (by unfold baseExpanderDeg baseExpanderExp; norm_num)
  have hdiv_neg : Real.log baseSpectralBound / Real.log (baseExpanderDeg : ℝ) < 0 :=
    div_neg_of_neg_of_pos hlog_neg hlog_pos
  linarith

/-- Degree exponent `max 1 (clog (2^98) Δ)` for target degree `Δ`. -/
def expanderPowerOf (Δ : ℕ) : ℕ :=
  max 1 (Nat.clog baseExpanderDeg Δ)

/-- Exact power-of-two target degree `T(Δ) = (2^98)^(expanderPowerOf Δ)`. -/
def expanderTargetDeg (Δ : ℕ) : ℕ :=
  baseExpanderDeg ^ expanderPowerOf Δ

/-- Explicit power-of-two expander family bound: for every vertex count `n` and target degree
`Δ ≥ 1`, `powerTwoExpander n (expanderPowerOf Δ)` is an exact power-of-two `T(Δ)`-regular
multigraph with `Δ ≤ T(Δ) ≤ 2^98 · Δ` and unnormalized second eigenvalue at most `T(Δ)^κ`
(`κ = expanderKappa < 1`). -/
theorem powerTwoExpander_spectral_bound (n Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Δ ≤ expanderTargetDeg Δ ∧
    expanderTargetDeg Δ ≤ baseExpanderDeg * Δ ∧
    Fintype.card (Fin (expanderPowerOf Δ) → BasePowTwoLabel) = expanderTargetDeg Δ ∧
    (expanderTargetDeg Δ : ℝ) * (powerTwoExpander n (expanderPowerOf Δ)).spectralExpansion ≤
      (expanderTargetDeg Δ : ℝ) ^ expanderKappa := by
  have hD1_gt : 1 < baseExpanderDeg := by unfold baseExpanderDeg baseExpanderExp; norm_num
  have hle_exp : Nat.clog baseExpanderDeg Δ ≤ expanderPowerOf Δ := le_max_right _ _
  have hΔ_le : Δ ≤ expanderTargetDeg Δ := by
    calc Δ ≤ baseExpanderDeg ^ Nat.clog baseExpanderDeg Δ := Nat.le_pow_clog hD1_gt Δ
      _ ≤ baseExpanderDeg ^ expanderPowerOf Δ := Nat.pow_le_pow_right (by omega) hle_exp
  have hT_le : expanderTargetDeg Δ ≤ baseExpanderDeg * Δ := by
    unfold expanderTargetDeg expanderPowerOf
    by_cases hc : Nat.clog baseExpanderDeg Δ ≤ 1
    · rw [max_eq_left hc, pow_one]
      exact Nat.le_mul_of_pos_right _ hΔ
    · push Not at hc
      rw [max_eq_right (by omega : 1 ≤ Nat.clog baseExpanderDeg Δ)]
      have hpred : baseExpanderDeg ^ (Nat.clog baseExpanderDeg Δ - 1) < Δ :=
        (Nat.lt_clog_iff_pow_lt hD1_gt).mp (by omega)
      have hpow : baseExpanderDeg ^ Nat.clog baseExpanderDeg Δ =
          baseExpanderDeg * baseExpanderDeg ^ (Nat.clog baseExpanderDeg Δ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]
      exact Nat.mul_le_mul_left _ hpred.le
  have hspec : (expanderTargetDeg Δ : ℝ) *
      (powerTwoExpander n (expanderPowerOf Δ)).spectralExpansion ≤
      (expanderTargetDeg Δ : ℝ) ^ expanderKappa := by
    set t := expanderPowerOf Δ
    have hD1_pos : (0 : ℝ) < (baseExpanderDeg : ℝ) := by
      unfold baseExpanderDeg baseExpanderExp; positivity
    have hT_pos : (0 : ℝ) < (expanderTargetDeg Δ : ℝ) := by
      unfold expanderTargetDeg; positivity
    have hpow_eq : (expanderTargetDeg Δ : ℝ) ^ expanderKappa =
        (expanderTargetDeg Δ : ℝ) * baseSpectralBound ^ t := by
      rw [expanderKappa, Real.rpow_add hT_pos, Real.rpow_one]
      congr 1
      have hT_cast : (expanderTargetDeg Δ : ℝ) = (baseExpanderDeg : ℝ) ^ t := by
        dsimp only [expanderTargetDeg, t]
        exact Nat.cast_pow baseExpanderDeg t
      rw [hT_cast, ← Real.rpow_natCast, ← Real.rpow_mul hD1_pos.le]
      have hlog_ne : Real.log (baseExpanderDeg : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by unfold baseExpanderDeg baseExpanderExp; norm_num))
      rw [Real.rpow_def_of_pos hD1_pos]
      have hexp : Real.log (baseExpanderDeg : ℝ) *
          ((t : ℝ) * (Real.log baseSpectralBound / Real.log (baseExpanderDeg : ℝ))) =
          (t : ℝ) * Real.log baseSpectralBound := by
        field_simp
      rw [hexp, Real.exp_nat_mul, Real.exp_log baseSpectralBound_pos]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left (spectralExpansion_powerTwoExpander_le n t) hT_pos.le
  exact ⟨hΔ_le, hT_le, card_powerTwoExpander_label _, hspec⟩

/-! ### Walk Uniformity, Expander-Walk Dispersers, and Varying-Set Hitting Bounds -/

/-- Each step `j ≤ t` of a uniformly random walk of length `t` on a regular rotation map hits every
vertex `u` with exact multiplicity `|D|^t`. -/
theorem card_filter_walkAt_eq {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (t : ℕ) {j : ℕ} (hj : j ≤ t) (u : V) :
    (Finset.univ.filter fun p : V × (Fin t → D) ↦ G.walkAt p j = u).card =
      Fintype.card D ^ t := by
  classical
  let splitK : (Fin t → D) ≃ (Fin j → D) × (Fin (t - j) → D) :=
    { toFun := fun k ↦ (Fin.take j hj k, fun r ↦ k ⟨j + r.1, by omega⟩)
      invFun := fun q i ↦
        if hi : i.1 < j then q.1 ⟨i.1, hi⟩ else q.2 ⟨i.1 - j, by omega⟩
      left_inv := fun k ↦ funext fun i ↦ by
        dsimp only
        split_ifs with hi
        · rfl
        · congr 1
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨k1, k2⟩ ↦ Prod.ext
        (funext fun i ↦ by
          have hi : i.1 < j := i.2
          simp [Fin.take, hi])
        (funext fun r ↦ by
          have hnot : ¬ (j + r.1 < j) := by omega
          simp [hnot]) }
  let rotEquiv : V × (Fin j → D) ≃ V × (Fin j → D) :=
    (G.pow j).rot_involutive.toPerm
  let φ : V × (Fin t → D) ≃ (V × (Fin j → D)) × (Fin (t - j) → D) :=
    ((Equiv.prodCongr (Equiv.refl V) splitK).trans (Equiv.prodAssoc V _ _).symm).trans
      (Equiv.prodCongr rotEquiv (Equiv.refl _))
  have hφ_fst : ∀ p : V × (Fin t → D), (φ p).1.1 = G.walkAt p j := fun p ↦ by
    simp only [φ, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodAssoc_symm_apply, Prod.map_apply, rotEquiv, splitK, Equiv.coe_fn_mk]
    exact (G.walkAt_eq_neighbor_pow p hj).symm
  have hcard :
      (Finset.univ.filter fun p : V × (Fin t → D) ↦ G.walkAt p j = u).card =
        (Finset.univ.filter fun q : (V × (Fin j → D)) × (Fin (t - j) → D) ↦ q.1.1 = u).card := by
    refine Finset.card_bij (fun p _ ↦ φ p) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hφ_fst, hp]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨φ.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply q⟩
      rw [← hφ_fst, φ.apply_symm_apply, hq]
  rw [hcard]
  let ψ : (Fin j → D) × (Fin (t - j) → D) → (V × (Fin j → D)) × (Fin (t - j) → D) :=
    fun p ↦ ((u, p.1), p.2)
  have hψ_inj : Function.Injective ψ := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
    simp only [ψ, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2
  have himg : (Finset.univ.filter fun q : (V × (Fin j → D)) × (Fin (t - j) → D) ↦ q.1.1 = u) =
      Finset.univ.image ψ := by
    ext ⟨⟨v', k1⟩, k2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ, Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨(k1, k2), ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨_, _⟩, ⟨rfl, _⟩, _⟩
      rfl
  rw [himg, Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add, Nat.add_sub_of_le hj]

/-- Canonical walk-space bijection `Fin B × (Fin (w - 1) → D) ≃ Fin (B * |D|^(w - 1))`. -/
noncomputable def walkBiregularEquiv (B : ℕ) (D : Type*) [Fintype D] (w : ℕ) :
    Fin B × (Fin (w - 1) → D) ≃ Fin (B * Fintype.card D ^ (w - 1)) :=
  (Equiv.prodCongr (Equiv.refl (Fin B))
    (Fintype.equivFinOfCardEq (by simp))).trans finProdFinEquiv

/-- Bi-regular bipartite walk graph of walks of length `w - 1` (visiting `w` vertices) on a regular
rotation map `G : RotationMap (Fin B) D`. -/
@[expose]
noncomputable def walkBiregular {B : ℕ} {D : Type*} [Fintype D]
    (G : RotationMap (Fin B) D) (w : ℕ) (hw : 1 ≤ w) : BiregularBipartite where
  leftSize := B * Fintype.card D ^ (w - 1)
  rightSize := B
  leftDeg := w
  rightDeg := w * Fintype.card D ^ (w - 1)
  nbr := fun u j ↦ G.walkAt ((walkBiregularEquiv B D w).symm u) j.1
  right_regular := fun v ↦ by
    classical
    have hcard_eq :
        (Finset.univ.filter fun p : Fin (B * Fintype.card D ^ (w - 1)) × Fin w ↦
          G.walkAt ((walkBiregularEquiv B D w).symm p.1) p.2.1 = v).card =
        ∑ j : Fin w, (Finset.univ.filter fun q : Fin B × (Fin (w - 1) → D) ↦
          G.walkAt q j.1 = v).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_filter]
      exact (walkBiregularEquiv B D w).symm.sum_comp
        (fun q ↦ if G.walkAt q j.1 = v then 1 else 0)
    rw [hcard_eq]
    have hterm : ∀ j : Fin w,
        (Finset.univ.filter fun q : Fin B × (Fin (w - 1) → D) ↦ G.walkAt q j.1 = v).card =
          Fintype.card D ^ (w - 1) := fun j ↦
      card_filter_walkAt_eq G (w - 1) (by omega) v
    simp [hterm]

theorem dens_cast_eq_card_div {α : Type*} [Fintype α] (s : Finset α) :
    (Finset.dens s : ℝ) = (s.card : ℝ) / (Fintype.card α : ℝ) := by
  simp [Finset.dens]

/-- Walk-space characterization of the disperser property of `walkBiregular G w hw`. -/
theorem walkBiregular_isDisperser_iff {B : ℕ} {D : Type*} [Fintype D]
    (G : RotationMap (Fin B) D) (w : ℕ) (hw : 1 ≤ w) (δ β : ℝ) :
    (walkBiregular G w hw).IsDisperser δ β ↔
      ∀ V' : Finset (Fin B), (V'.card : ℝ) ≤ β * (B : ℝ) →
        ((Finset.univ.filter fun p : Fin B × (Fin (w - 1) → D) ↦
          ∀ i ≤ w - 1, G.walkAt p i ∈ V').card : ℝ) ≤
          δ * ((B * Fintype.card D ^ (w - 1) : ℕ) : ℝ) := by
  classical
  rw [BiregularBipartite.isDisperser_iff]
  refine forall_congr' fun V' ↦ imp_congr_right fun _ ↦ ?_
  have hleft : (walkBiregular G w hw).leftSize = B * Fintype.card D ^ (w - 1) := rfl
  refine iff_of_eq (congrArg₂ (fun a b : ℝ ↦ a ≤ δ * b)
    (congrArg Nat.cast ?_) (congrArg Nat.cast hleft))
  let e := walkBiregularEquiv B D w
  refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro i hi
    exact hu ⟨i, by dsimp only [walkBiregular]; omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩, e.symm_apply_apply p⟩
    change G.walkAt (e.symm (e p)) j.1 ∈ V'
    rw [e.symm_apply_apply]
    have hj : j.1 < w := j.2
    exact hp j.1 (by omega)

/-- Explicit expander-walk disperser construction: for every `w ≥ 1`, `B ≥ 1`, and `β ∈ (0, 1)`,
there is an explicit power `t` such that `walkBiregular (powerTwoExpander B t) w hw` is an
`(e · β^w, β)`-disperser (and hence a `(3 · β^w, β)`-disperser) with degree bounded by
`baseExpanderDeg · (w / β)^(1 / (1 - expanderKappa))`. -/
theorem exists_walkBiregular_disperser (w B : ℕ) (hw : 1 ≤ w) (hB : 1 ≤ B) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∃ t : ℕ,
      let G := walkBiregular (powerTwoExpander B t) w hw
      G.leftSize = B * (baseExpanderDeg ^ t) ^ (w - 1) ∧
      G.rightSize = B ∧
      G.leftDeg = w ∧
      G.rightDeg = w * (baseExpanderDeg ^ t) ^ (w - 1) ∧
      (w = 1 → t = 0) ∧
      (2 ≤ w → (baseExpanderDeg ^ t : ℝ) ≤
        (baseExpanderDeg : ℝ) * ((w : ℝ) / β) ^ (1 / (1 - expanderKappa))) ∧
      G.IsDisperser (Real.exp 1 * β ^ w) β ∧
      G.IsDisperser (3 * β ^ w) β := by
  classical
  have hμ_pos : 0 < baseSpectralBound := baseSpectralBound_pos
  have hμ_lt : baseSpectralBound < 1 := baseSpectralBound_lt_one
  have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hw1 : w = 1
  · subst hw1
    have hdisp_e :
        (walkBiregular (powerTwoExpander B 0) 1 hw).IsDisperser (Real.exp 1 * β ^ 1) β := by
      rw [walkBiregular_isDisperser_iff]
      intro V' hV'
      have hcard :
          (Finset.univ.filter fun p : Fin B × (Fin (1 - 1) → (Fin 0 → BasePowTwoLabel)) ↦
            ∀ i ≤ 1 - 1, (powerTwoExpander B 0).walkAt p i ∈ V').card = V'.card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simpa [RotationMap.walkAt_zero] using hp 0 (le_refl 0)
        · intro p1 _ p2 _ h
          exact Prod.ext h (funext fun i ↦ i.elim0)
        · intro v hv
          refine ⟨(v, fun i ↦ i.elim0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [RotationMap.walkAt_zero] using hv
      have hleft :
          ((B * Fintype.card (Fin 0 → BasePowTwoLabel) ^ (1 - 1) : ℕ) : ℝ) = (B : ℝ) := by
        simp
      have h1_le_exp : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [hcard, hleft, pow_one]
      calc (V'.card : ℝ) ≤ β * (B : ℝ) := hV'
        _ = 1 * (β * (B : ℝ)) := (one_mul _).symm
        _ ≤ Real.exp 1 * (β * (B : ℝ)) := by gcongr
        _ = Real.exp 1 * β * (B : ℝ) := by ring
    exact ⟨0, by simp only [walkBiregular, card_powerTwoExpander_label], rfl, rfl,
      by simp only [walkBiregular, card_powerTwoExpander_label], fun _ ↦ rfl, fun h ↦ by omega,
      hdisp_e, fun V' hV' ↦ (hdisp_e V' hV').trans (by gcongr)⟩
  · have hw2 : 2 ≤ w := by omega
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hratio_gt : 1 < (w : ℝ) / β := (one_lt_div hβ0).mpr (by
      have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
      linarith)
    have hlog_inv_pos : 0 < -Real.log baseSpectralBound := by
      have := Real.log_neg hμ_pos hμ_lt; linarith
    let t : ℕ := Nat.ceil (Real.log ((w : ℝ) / β) / (-Real.log baseSpectralBound))
    have ht_ge : Real.log ((w : ℝ) / β) / (-Real.log baseSpectralBound) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_lt : (t : ℝ) < Real.log ((w : ℝ) / β) / (-Real.log baseSpectralBound) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hratio_gt.le) hlog_inv_pos.le)
    have hspec_t : baseSpectralBound ^ t ≤ β / (w : ℝ) := by
      have hmul : Real.log ((w : ℝ) / β) ≤ (t : ℝ) * (-Real.log baseSpectralBound) :=
        (div_le_iff₀ hlog_inv_pos).mp ht_ge
      have hneg : (t : ℝ) * Real.log baseSpectralBound ≤ Real.log (β / (w : ℝ)) := by
        rw [Real.log_div hβ0.ne' hw_pos.ne', Real.log_div hw_pos.ne' hβ0.ne'] at *
        linarith
      have hexp := Real.exp_le_exp.mpr hneg
      rw [Real.exp_log (div_pos hβ0 hw_pos), Real.exp_nat_mul, Real.exp_log hμ_pos] at hexp
      exact hexp
    have hdeg_le : (baseExpanderDeg ^ t : ℝ) ≤
        (baseExpanderDeg : ℝ) * ((w : ℝ) / β) ^ (1 / (1 - expanderKappa)) := by
      have hD1_pos : (0 : ℝ) < (baseExpanderDeg : ℝ) := by
        unfold baseExpanderDeg baseExpanderExp; positivity
      have hlogD_pos : 0 < Real.log (baseExpanderDeg : ℝ) :=
        Real.log_pos (by unfold baseExpanderDeg baseExpanderExp; norm_num)
      have h1k : 1 - expanderKappa =
          (-Real.log baseSpectralBound) / Real.log (baseExpanderDeg : ℝ) := by
        unfold expanderKappa; ring
      have hle_exp : (t : ℝ) * Real.log (baseExpanderDeg : ℝ) ≤
          Real.log (baseExpanderDeg : ℝ) +
            Real.log ((w : ℝ) / β) * (1 / (1 - expanderKappa)) := by
        have hmul := mul_lt_mul_of_pos_right ht_lt hlogD_pos
        have hrw : (Real.log ((w : ℝ) / β) / (-Real.log baseSpectralBound) + 1) *
            Real.log (baseExpanderDeg : ℝ) =
            Real.log (baseExpanderDeg : ℝ) +
              Real.log ((w : ℝ) / β) * (1 / (1 - expanderKappa)) := by
          rw [h1k]
          have h1 : (-Real.log baseSpectralBound) ≠ 0 := hlog_inv_pos.ne'
          have h2 : Real.log (baseExpanderDeg : ℝ) ≠ 0 := hlogD_pos.ne'
          field_simp
          ring
        linarith
      have hexp := Real.exp_le_exp.mpr hle_exp
      rw [Real.exp_nat_mul, Real.exp_log hD1_pos, Real.exp_add, Real.exp_log hD1_pos,
        ← Real.rpow_def_of_pos (div_pos hw_pos hβ0)] at hexp
      exact hexp
    have hdisp_e :
        (walkBiregular (powerTwoExpander B t) w hw).IsDisperser (Real.exp 1 * β ^ w) β := by
      rw [walkBiregular_isDisperser_iff]
      intro V' hV'
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have hdensV' : (Finset.dens V' : ℝ) ≤ β := by
        rw [dens_cast_eq_card_div, Fintype.card_fin, div_le_iff₀ hB_pos]
        exact hV'
      have hneD : Nonempty (Fin t → BasePowTwoLabel) :=
        ⟨fun _ ↦ Sum.inr ⟨0, by unfold baseLoopCount baseExpanderDeg baseExpanderExp; norm_num⟩⟩
      have hhit := (powerTwoExpander B t).dens_filter_forall_walkAt_mem_le
        (B := fun _ ↦ V') (μ := β) (fun _ ↦ hdensV') (w - 1)
      have htot_eq :
          (Fintype.card (Fin B × (Fin (w - 1) → (Fin t → BasePowTwoLabel))) : ℝ) =
            ((B * Fintype.card (Fin t → BasePowTwoLabel) ^ (w - 1) : ℕ) : ℝ) := by
        simp
      rw [dens_cast_eq_card_div, htot_eq] at hhit
      have hleft_nn :
          (0 : ℝ) ≤ ((B * Fintype.card (Fin t → BasePowTwoLabel) ^ (w - 1) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hleft_pos :
          (0 : ℝ) < ((B * Fintype.card (Fin t → BasePowTwoLabel) ^ (w - 1) : ℕ) : ℝ) := by
        have hcardD : 0 < Fintype.card (Fin t → BasePowTwoLabel) := Fintype.card_pos
        exact_mod_cast Nat.mul_pos (by omega : 0 < B) (Nat.pow_pos hcardD (n := w - 1))
      rw [div_le_iff₀ hleft_pos] at hhit
      refine hhit.trans (mul_le_mul_of_nonneg_right ?_ hleft_nn)
      have hGspec : (powerTwoExpander B t).spectralExpansion ≤ β / (w : ℝ) :=
        (spectralExpansion_powerTwoExpander_le B t).trans hspec_t
      have hstep_le : β + (powerTwoExpander B t).spectralExpansion * (1 - β) ≤
          β * (1 + 1 / (w : ℝ)) := by
        have h1β : 0 ≤ 1 - β := by linarith
        have h1 : (powerTwoExpander B t).spectralExpansion * (1 - β) ≤ (β / (w : ℝ)) * 1 :=
          mul_le_mul hGspec (by linarith) h1β (div_nonneg hβ0.le hw_pos.le)
        linarith [show β + (β / (w : ℝ)) * 1 = β * (1 + 1 / (w : ℝ)) by ring]
      have hpow_le : (β + (powerTwoExpander B t).spectralExpansion * (1 - β)) ^ (w - 1) ≤
          (β * (1 + 1 / (w : ℝ))) ^ (w - 1) :=
        pow_le_pow_left₀ (by have := (powerTwoExpander B t).spectralExpansion_nonneg; nlinarith)
          hstep_le (w - 1)
      have hexp_pow : (1 + 1 / (w : ℝ)) ^ (w - 1) ≤ Real.exp 1 := by
        calc (1 + 1 / (w : ℝ)) ^ (w - 1)
            ≤ (Real.exp (1 / (w : ℝ))) ^ (w - 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (w : ℝ))]) _
          _ = Real.exp (((w - 1 : ℕ) : ℝ) * (1 / (w : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp 1 := by
              apply Real.exp_le_exp.mpr
              have hwm1 : ((w - 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast Nat.sub_le w 1
              calc ((w - 1 : ℕ) : ℝ) * (1 / (w : ℝ))
                  ≤ (w : ℝ) * (1 / (w : ℝ)) := by gcongr
                _ = 1 := mul_one_div_cancel hw_pos.ne'
      calc β * (β + (powerTwoExpander B t).spectralExpansion * (1 - β)) ^ (w - 1)
          ≤ β * (β * (1 + 1 / (w : ℝ))) ^ (w - 1) :=
            mul_le_mul_of_nonneg_left hpow_le hβ0.le
        _ = (1 + 1 / (w : ℝ)) ^ (w - 1) * (β * β ^ (w - 1)) := by rw [mul_pow]; ring
        _ = (1 + 1 / (w : ℝ)) ^ (w - 1) * β ^ w := by
            rw [← pow_succ', Nat.sub_add_cancel hw]
        _ ≤ Real.exp 1 * β ^ w := mul_le_mul_of_nonneg_right hexp_pow (pow_nonneg hβ0.le w)
    refine ⟨t, by simp only [walkBiregular, card_powerTwoExpander_label], rfl, rfl,
      by simp only [walkBiregular, card_powerTwoExpander_label], fun h ↦ by omega, fun _ ↦ hdeg_le,
      hdisp_e, fun V' hV' ↦ (hdisp_e V' hV').trans (by gcongr)⟩

/-! ### Varying-Set Average-Density Expander-Walk Hitting Bound -/

/-- One-step varying-set operator bound (refining `Cslib.RotationMap.expect_ite_mem_walk_sq_le`
to distinct sets `B, C`): if `x` vanishes outside `C`, then restricting `G.walk x` to `B`
multiplies the second moment by at most `((1 - λ) √(dens B · dens C) + λ)^2`. -/
theorem expect_ite_mem_walk_sq_le_geom {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    [DecidableEq V] (G : RotationMap V D) (B C : Finset V) {x : V → ℝ}
    (hx : ∀ v ∉ C, x v = 0) :
    𝔼 v, (if v ∈ B then G.walk x v else 0) ^ 2 ≤
      ((1 - G.spectralExpansion) * Real.sqrt ((Finset.dens B : ℝ) * (Finset.dens C : ℝ)) +
        G.spectralExpansion) ^ 2 * 𝔼 v, x v ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Finset.univ_eq_empty]
  set ℓ := G.spectralExpansion
  set α := 𝔼 v, x v
  have hBnn : (0 : ℝ) ≤ Finset.dens B := by positivity
  have hCnn : (0 : ℝ) ≤ Finset.dens C := by positivity
  have hsplit (v : V) : (if v ∈ B then G.walk x v else 0) = (1 - ℓ) * (if v ∈ B then α else 0) +
      1 * (if v ∈ B then G.walk x v - (1 - ℓ) * α else 0) := by split_ifs <;> simp
  simp only [hsplit]
  refine (Fintype.expect_add_sq_le (by linarith [G.spectralExpansion_le_one]) zero_le_one
    (Real.sqrt_nonneg _) G.spectralExpansion_nonneg
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) ?_ ?_).trans_eq (by ring)
  · calc 𝔼 v, (if v ∈ B then α else 0) ^ 2
        = (Finset.dens B : ℝ) * α ^ 2 := by
          rw [← Fintype.expect_boole_mem B, Finset.expect_mul]
          exact Finset.expect_congr rfl fun _ _ ↦ by split_ifs <;> simp
      _ ≤ (Finset.dens B : ℝ) * ((Finset.dens C : ℝ) * 𝔼 v, x v ^ 2) :=
          mul_le_mul_of_nonneg_left (Fintype.sq_expect_le_dens_mul_expect_sq_of_eq_zero hx) hBnn
      _ = Real.sqrt ((Finset.dens B : ℝ) * (Finset.dens C : ℝ)) ^ 2 * 𝔼 v, x v ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hBnn hCnn), mul_assoc]
  · refine (Finset.expect_le_expect fun v _ ↦ ?_).trans
      (G.expect_walk_sub_one_sub_spectralExpansion_sq_le x)
    by_cases hv : v ∈ B <;> simp [hv, ℓ, α, sq_nonneg]

/-- Elementary cubic contraction: for all `β ∈ [0, 1]` and `0 ≤ λ ≤ β / 2`,
`(β + λ (1 - β))^3 ≤ β`. -/
theorem add_mul_one_sub_cube_le {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ β / 2) :
    (β + lam * (1 - β)) ^ 3 ≤ β := by
  by_cases hquarter : β ≤ 1 / 4
  · have hstep : β + lam * (1 - β) ≤ 3 / 2 * β := by nlinarith
    have hnn : 0 ≤ β + lam * (1 - β) := by nlinarith
    have hcube : (β + lam * (1 - β)) ^ 3 ≤ (3 / 2 * β) ^ 3 :=
      pow_le_pow_left₀ hnn hstep 3
    have h3 : (3 / 2 * β) ^ 3 ≤ β := by
      have hsq : β ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact hcube.trans h3
  · push Not at hquarter
    set δ := 1 - β
    have hδ0 : 0 ≤ δ := by linarith
    have hδ34 : δ ≤ 3 / 4 := by linarith
    have hstep : β + lam * (1 - β) ≤ 1 - δ / 2 := by
      have hlam_half : lam ≤ 1 / 2 := by linarith
      nlinarith
    have hnn : 0 ≤ β + lam * (1 - β) := by nlinarith
    have hcube : (β + lam * (1 - β)) ^ 3 ≤ (1 - δ / 2) ^ 3 :=
      pow_le_pow_left₀ hnn hstep 3
    have hpoly : (1 - δ / 2) ^ 3 ≤ 1 - δ := by
      have hquad : 0 ≤ 1 / 2 - 3 / 4 * δ + 1 / 8 * δ ^ 2 := by
        have h34 : 0 ≤ 3 / 4 - δ := by linarith
        nlinarith [sq_nonneg (3 / 4 - δ)]
      have hid : (1 - δ) - (1 - δ / 2) ^ 3 = δ * (1 / 2 - 3 / 4 * δ + 1 / 8 * δ ^ 2) := by ring
      nlinarith
    have h1δ : 1 - δ = β := by ring
    linarith

/-- Varying-set average-density expander-walk hitting bound: if the average density of
`B 0, ..., B t` is at most `β`, then a uniformly random walk of length `t` stays in `B i` at every
step `i ≤ t` with probability at most `(β + λ(G) · (1 - β))^(t + 1)`. -/
theorem dens_filter_forall_walkAt_mem_le_avg {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    [DecidableEq V] (G : RotationMap V D) (B : ℕ → Finset V) (t : ℕ) {β : ℝ}
    (havg : (∑ i ∈ Finset.range (t + 1), (Finset.dens (B i) : ℝ)) / ((t + 1 : ℕ) : ℝ) ≤ β) :
    (Finset.dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B i} : ℝ) ≤
      (β + G.spectralExpansion * (1 - β)) ^ (t + 1) := by
  set ℓ := G.spectralExpansion
  have hℓ0 : 0 ≤ ℓ := G.spectralExpansion_nonneg
  have hℓ1 : ℓ ≤ 1 := G.spectralExpansion_le_one
  let h : ℕ → V → ℝ := fun i v ↦ if v ∈ B i then 1 else 0
  have hzero : ∀ (s : ℕ) (C : ℕ → Finset V) (v : V), v ∉ C 0 →
      G.weightedWalk s (fun i u ↦ if u ∈ C i then 1 else 0) v = 0 := by
    intro s C v hv
    cases s with
    | zero => simp [hv]
    | succ s => simp [weightedWalk_succ, hv]
  have hsq : ∀ (s : ℕ) (C : ℕ → Finset V),
      𝔼 v, G.weightedWalk s (fun i u ↦ if u ∈ C i then 1 else 0) v ^ 2 ≤
        (∏ i ∈ Finset.range s,
          ((1 - ℓ) * Real.sqrt ((Finset.dens (C i) : ℝ) * (Finset.dens (C (i + 1)) : ℝ)) + ℓ) ^ 2) *
          (Finset.dens (C s) : ℝ) := by
    intro s
    induction s with
    | zero =>
      intro C
      simpa only [weightedWalk_zero, Fintype.expect_boole_mem_sq, Finset.range_zero,
        Finset.prod_empty, one_mul] using le_rfl
    | succ s ih =>
      intro C
      have heq (v : V) : G.weightedWalk (s + 1) (fun i u ↦ if u ∈ C i then 1 else 0) v =
          if v ∈ C 0 then G.walk (G.weightedWalk s
            (fun i u ↦ if u ∈ C (i + 1) then 1 else 0)) v else 0 := by
        rw [weightedWalk_succ, Pi.mul_apply]
        split_ifs <;> simp
      simp only [heq]
      have h1 := expect_ite_mem_walk_sq_le_geom G (C 0) (C 1)
        (fun v hv ↦ hzero s (fun i ↦ C (i + 1)) v hv)
      have h2 := ih (fun i ↦ C (i + 1))
      have hc0_nn : 0 ≤ ((1 - ℓ) * Real.sqrt ((Finset.dens (C 0) : ℝ) * (Finset.dens (C 1) : ℝ)) +
          ℓ) ^ 2 := sq_nonneg _
      calc 𝔼 v, (if v ∈ C 0 then
              G.walk (G.weightedWalk s (fun i u ↦ if u ∈ C (i + 1) then 1 else 0)) v else 0) ^ 2
          ≤ ((1 - ℓ) * Real.sqrt ((Finset.dens (C 0) : ℝ) * (Finset.dens (C 1) : ℝ)) + ℓ) ^ 2 *
              𝔼 v, G.weightedWalk s (fun i u ↦ if u ∈ C (i + 1) then 1 else 0) v ^ 2 := h1
        _ ≤ ((1 - ℓ) * Real.sqrt ((Finset.dens (C 0) : ℝ) * (Finset.dens (C 1) : ℝ)) + ℓ) ^ 2 *
              ((∏ i ∈ Finset.range s, ((1 - ℓ) * Real.sqrt ((Finset.dens (C (i + 1)) : ℝ) *
                (Finset.dens (C (i + 2)) : ℝ)) + ℓ) ^ 2) * (Finset.dens (C (s + 1)) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hc0_nn
        _ = (∏ i ∈ Finset.range (s + 1), ((1 - ℓ) * Real.sqrt ((Finset.dens (C i) : ℝ) *
              (Finset.dens (C (i + 1)) : ℝ)) + ℓ) ^ 2) * (Finset.dens (C (s + 1)) : ℝ) := by
            rw [Finset.prod_range_succ']
            simp only [Nat.zero_add]
            ring
  have hprob : (Finset.dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B i} : ℝ) =
      𝔼 v, G.weightedWalk t h v := by
    rw [expect_weightedWalk, ← Fintype.expect_boole]
    exact Finset.expect_congr rfl fun _ _ ↦ by
      simp only [h, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_range, Nat.lt_succ_iff]
  rw [hprob]
  let f : ℕ → ℝ := fun i ↦
    (1 - ℓ) * Real.sqrt ((Finset.dens (B i) : ℝ) * (Finset.dens (B ((i + 1) % (t + 1))) : ℝ)) + ℓ
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ by
    dsimp only [f]
    have h1 : 0 ≤ 1 - ℓ := by linarith
    positivity
  have hcs : (𝔼 v, G.weightedWalk t h v) ^ 2 ≤
      (Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) *
        ∏ i ∈ Finset.range t, f i) ^ 2 := by
    have h1 := Fintype.sq_expect_le_dens_mul_expect_sq_of_eq_zero (fun v hv ↦ hzero t B v hv)
    have h2 := hsq t B
    have hB0_nn : (0 : ℝ) ≤ Finset.dens (B 0) := by positivity
    have hBt_nn : (0 : ℝ) ≤ Finset.dens (B t) := by positivity
    have hprod_eq :
        ∏ i ∈ Finset.range t, ((1 - ℓ) * Real.sqrt ((Finset.dens (B i) : ℝ) *
          (Finset.dens (B (i + 1)) : ℝ)) + ℓ) ^ 2 = (∏ i ∈ Finset.range t, f i) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi' : i + 1 < t + 1 := by
        have := Finset.mem_range.mp hi
        omega
      simp only [f, Nat.mod_eq_of_lt hi']
    calc (𝔼 v, G.weightedWalk t h v) ^ 2
        ≤ (Finset.dens (B 0) : ℝ) * 𝔼 v, G.weightedWalk t h v ^ 2 := h1
      _ ≤ (Finset.dens (B 0) : ℝ) *
            ((∏ i ∈ Finset.range t, f i) ^ 2 * (Finset.dens (B t) : ℝ)) := by
          rw [← hprod_eq]
          exact mul_le_mul_of_nonneg_left h2 hB0_nn
      _ = (Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) *
            ∏ i ∈ Finset.range t, f i) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hB0_nn hBt_nn)]
          ring
  have hle_prod : 𝔼 v, G.weightedWalk t h v ≤ ∏ i ∈ Finset.range (t + 1), f i := by
    have hprod_nn : 0 ≤ Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) *
        ∏ i ∈ Finset.range t, f i :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun i _ ↦ hf_nn i)
    have h1 : 𝔼 v, G.weightedWalk t h v ≤
        Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) *
          ∏ i ∈ Finset.range t, f i := (abs_le_of_sq_le_sq' hcs hprod_nn).2
    have hsqrt_le_one : Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) ≤ 1 := by
      have hB0_le : (Finset.dens (B 0) : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.dens_le_one (s := B 0))
      have hBt_le : (Finset.dens (B t) : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.dens_le_one (s := B t))
      have hB0_nn : (0 : ℝ) ≤ Finset.dens (B 0) := by positivity
      have hBt_nn : (0 : ℝ) ≤ Finset.dens (B t) := by positivity
      calc Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ))
          ≤ Real.sqrt (1 * 1) := Real.sqrt_le_sqrt (mul_le_mul hB0_le hBt_le hBt_nn zero_le_one)
        _ = 1 := by simp
    have hlast : Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) ≤ f t := by
      have hmod : (t + 1) % (t + 1) = 0 := Nat.mod_self _
      have hcomm : (Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ) =
          (Finset.dens (B t) : ℝ) * (Finset.dens (B ((t + 1) % (t + 1))) : ℝ) := by
        rw [hmod, mul_comm]
      dsimp only [f]
      rw [← hcomm]
      nlinarith
    calc 𝔼 v, G.weightedWalk t h v
        ≤ Real.sqrt ((Finset.dens (B 0) : ℝ) * (Finset.dens (B t) : ℝ)) *
            ∏ i ∈ Finset.range t, f i := h1
      _ ≤ f t * ∏ i ∈ Finset.range t, f i :=
          mul_le_mul_of_nonneg_right hlast (Finset.prod_nonneg fun i _ ↦ hf_nn i)
      _ = ∏ i ∈ Finset.range (t + 1), f i := by rw [Finset.prod_range_succ, mul_comm]
  let g : ℕ → ℝ := fun i ↦
    (1 - ℓ) * (((Finset.dens (B i) : ℝ) + (Finset.dens (B ((i + 1) % (t + 1))) : ℝ)) / 2) + ℓ
  have hfg : ∀ i, f i ≤ g i := fun i ↦ by
    dsimp only [f, g]
    have ha : (0 : ℝ) ≤ Finset.dens (B i) := by positivity
    have hb : (0 : ℝ) ≤ Finset.dens (B ((i + 1) % (t + 1))) := by positivity
    have hamgm : Real.sqrt ((Finset.dens (B i) : ℝ) * (Finset.dens (B ((i + 1) % (t + 1))) : ℝ)) ≤
        ((Finset.dens (B i) : ℝ) + (Finset.dens (B ((i + 1) % (t + 1))) : ℝ)) / 2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg ((Finset.dens (B i) : ℝ) - (Finset.dens (B ((i + 1) % (t + 1))) : ℝ))]
    have h1ℓ : 0 ≤ 1 - ℓ := by linarith
    nlinarith
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ (hf_nn i).trans (hfg i)
  have hprod_le_g : ∏ i ∈ Finset.range (t + 1), f i ≤ ∏ i ∈ Finset.range (t + 1), g i := by
    gcongr with i _
    exact hfg i
  have hcyc : ∑ i ∈ Finset.range (t + 1), (Finset.dens (B ((i + 1) % (t + 1))) : ℝ) =
      ∑ i ∈ Finset.range (t + 1), (Finset.dens (B i) : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ (i + 1) % (t + 1))
      (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos t))) ?_ ?_ (fun _ _ ↦ rfl)
    · intro i1 hi1 i2 hi2 heq
      have h1 := Finset.mem_range.mp hi1
      have h2 := Finset.mem_range.mp hi2
      by_cases e1 : i1 = t <;> by_cases e2 : i2 = t
      · omega
      · subst e1
        rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · subst e2
        rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0
        exact ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), Nat.mod_self _⟩
      · exact ⟨j - 1, Finset.mem_range.mpr (by omega), by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj']⟩
  have hsum_g : (∑ i ∈ Finset.range (t + 1), g i) / ((t + 1 : ℕ) : ℝ) ≤ β + ℓ * (1 - β) := by
    have h1 : ∑ i ∈ Finset.range (t + 1), g i =
        (1 - ℓ) * (∑ i ∈ Finset.range (t + 1), (Finset.dens (B i) : ℝ)) +
          ((t + 1 : ℕ) : ℝ) * ℓ := by
      dsimp only [g]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      congr 1
      rw [← Finset.sum_div, Finset.sum_add_distrib, hcyc]
      ring
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    rw [h1, add_div, mul_div_assoc, mul_div_cancel_left₀ _ ht1_pos.ne']
    have h1ℓ : 0 ≤ 1 - ℓ := by linarith
    nlinarith
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hsum_w : ∑ _ ∈ Finset.range (t + 1), (1 / ((t + 1 : ℕ) : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel ht1_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range (t + 1))
    (fun _ ↦ 1 / ((t + 1 : ℕ) : ℝ)) g
    (fun _ _ ↦ by positivity) hsum_w (fun i _ ↦ hg_nn i)
  have hlhs_gm : ∏ i ∈ Finset.range (t + 1), g i ^ (1 / ((t + 1 : ℕ) : ℝ)) =
      (∏ i ∈ Finset.range (t + 1), g i) ^ (1 / ((t + 1 : ℕ) : ℝ)) := by
    have hprod_rpow : ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ g i) →
        ∏ i ∈ s, g i ^ (1 / ((t + 1 : ℕ) : ℝ)) =
          (∏ i ∈ s, g i) ^ (1 / ((t + 1 : ℕ) : ℝ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hs a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)),
          ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))]
    exact hprod_rpow (Finset.range (t + 1)) (fun i _ ↦ hg_nn i)
  have hrhs_am : ∑ i ∈ Finset.range (t + 1), (1 / ((t + 1 : ℕ) : ℝ)) * g i =
      (∑ i ∈ Finset.range (t + 1), g i) / ((t + 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
  rw [hlhs_gm, hrhs_am] at hamgm
  have hprod_rpow : (∏ i ∈ Finset.range (t + 1), g i) ^ (1 / ((t + 1 : ℕ) : ℝ)) ≤
      β + ℓ * (1 - β) := hamgm.trans hsum_g
  have hprod_g_nn : 0 ≤ ∏ i ∈ Finset.range (t + 1), g i := Finset.prod_nonneg fun i _ ↦ hg_nn i
  have hpow_g : ∏ i ∈ Finset.range (t + 1), g i ≤ (β + ℓ * (1 - β)) ^ (t + 1) := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hprod_g_nn _) hprod_rpow (t + 1)
    have hcancel : ((∏ i ∈ Finset.range (t + 1), g i) ^ (1 / ((t + 1 : ℕ) : ℝ))) ^ (t + 1) =
        ∏ i ∈ Finset.range (t + 1), g i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_g_nn, one_div_mul_cancel ht1_pos.ne',
        Real.rpow_one]
    rwa [hcancel] at hp
  exact (hle_prod.trans hprod_le_g).trans hpow_g

/-- Combining `dens_filter_forall_walkAt_mem_le_avg` with `add_mul_one_sub_cube_le`: if
`G.spectralExpansion ≤ β / 2` and `B 0, ..., B (3 * w - 1)` have average density at most `β`,
then a walk of length `3 * w - 1` stays in `B i` at every step with probability at most `β ^ w`.
-/
theorem dens_filter_forall_walkAt_mem_le_pow_of_avg {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty D] [DecidableEq V] (G : RotationMap V D) (B : ℕ → Finset V) (w : ℕ) (hw : 1 ≤ w)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hspec : G.spectralExpansion ≤ β / 2)
    (havg : (∑ i ∈ Finset.range (3 * w), (Finset.dens (B i) : ℝ)) / ((3 * w : ℕ) : ℝ) ≤ β) :
    (Finset.dens {p : V × (Fin (3 * w - 1) → D) | ∀ i < 3 * w, G.walkAt p i ∈ B i} : ℝ) ≤
      β ^ w := by
  have h3w : 3 * w - 1 + 1 = 3 * w := by omega
  have hfilt : ({p : V × (Fin (3 * w - 1) → D) | ∀ i < 3 * w, G.walkAt p i ∈ B i} : Finset _) =
      ({p : V × (Fin (3 * w - 1) → D) | ∀ i ≤ 3 * w - 1, G.walkAt p i ∈ B i} : Finset _) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i hi ↦ h i (by omega), fun h i hi ↦ h i (by omega)⟩
  rw [hfilt]
  have h1 := dens_filter_forall_walkAt_mem_le_avg G B (3 * w - 1) (β := β) (by
    rw [h3w]; exact havg)
  rw [h3w] at h1
  refine h1.trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by have := G.spectralExpansion_nonneg; nlinarith) 3)
    (add_mul_one_sub_cube_le hβ0 hβ1 G.spectralExpansion_nonneg hspec) w

end CslibFrontier
