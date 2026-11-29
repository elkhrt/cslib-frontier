/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Polynomials for Approximate Degree and Entropic Complexity Measures

This module develops two foundational tools for Boolean function complexity on coordinate subsets
`J ⊆ Fin n`:

1. **Sherstov's dual polynomial characterization of approximate degree**: for real-valued and
   `{±1}`-valued functions on `{0, 1}^ι`, `realApproxDegree ε f ≥ d` implies the existence of an
   `ℓ¹`-normalized dual witness `ψ` satisfying `⟨f, ψ⟩ ≥ ε` and vanishing Fourier coefficients
   below degree `d`, proved via geometric Hahn–Banach separation (`exists_dual_polynomial`,
   `exists_dual_polynomial_signVal`). We also bridge `signApproxDegree ε f` to
   `Cslib.QueryComplexity.approxDegree (ε / 2) f`.

2. **Entropic complexity measures**: a measure `C` on functions `(J → Bool) → γ` is *entropic*
   (`IsEntropic`, `IsEntropicBool`) if fixing any single coordinate decreases `C` by at most `1`.
   By induction this lifts to multi-coordinate restrictions `K ⊆ J` (`entropic_restrict`,
   `entropicBool_restrict`). Both Fourier degree `totalDegree` (`degree_isEntropic`) and block
   sensitivity `blockSensitivityOn` (`blockSensitivity_isEntropic`) are entropic.
-/

@[expose] public section

namespace Cslib

namespace QueryComplexity

open Finset BitString

/-! ### Restrictions on coordinate subsets -/

/-- Combine an assignment `x` on `K` and an assignment `z` on `J \ K` into an assignment on `J`,
when `K ⊆ J`. -/
def combineAssign {α : Type*} {n : ℕ} {J K : Finset (Fin n)}
    (x : K → α) (z : ↥(J \ K) → α) : J → α :=
  fun i =>
    if hi : i.1 ∈ K then x ⟨i.1, hi⟩
    else z ⟨i.1, mem_sdiff.mpr ⟨i.2, hi⟩⟩

/-- Restriction `f_{K, z} : (K → Bool) → β` obtained by fixing coordinates outside `K` to `z`. -/
def restrictFun {β : Type*} {n : ℕ} {J K : Finset (Fin n)}
    (f : (J → Bool) → β) (z : ↥(J \ K) → Bool) : (K → Bool) → β :=
  fun x => f (combineAssign x z)

/-- Pointwise evaluation of `restrictFun`. -/
theorem restrictFun_apply {β : Type*} {n : ℕ} {J K : Finset (Fin n)}
    (f : (J → Bool) → β) (z : ↥(J \ K) → Bool) (x : K → Bool) :
    restrictFun f z x = f (combineAssign x z) := rfl

/-- Single-coordinate restriction `f_{J \ {i}, b}` fixing coordinate `i ∈ J` to `b`. -/
def restrictOne {β : Type*} {n : ℕ} {J : Finset (Fin n)}
    (f : (J → Bool) → β) (i : Fin n) (b : Bool) : (↥(J.erase i) → Bool) → β :=
  fun x => f fun j =>
    if hj : j.1 = i then b else x ⟨j.1, mem_erase.mpr ⟨hj, j.2⟩⟩

/-- Pointwise evaluation of `restrictOne`. -/
theorem restrictOne_apply {β : Type*} {n : ℕ} {J : Finset (Fin n)}
    (f : (J → Bool) → β) (i : Fin n) (b : Bool) (x : ↥(J.erase i) → Bool) :
    restrictOne f i b x =
      f fun j => if hj : j.1 = i then b else x ⟨j.1, mem_erase.mpr ⟨hj, j.2⟩⟩ := rfl

/-- Evaluation of `combineAssign` on a coordinate in `K`. -/
theorem combineAssign_apply_mem {α : Type*} {n : ℕ} {J K : Finset (Fin n)}
    (x : K → α) (z : ↥(J \ K) → α) {i : J} (hi : i.1 ∈ K) :
    combineAssign x z i = x ⟨i.1, hi⟩ := by
  simp [combineAssign, hi]

/-- Evaluation of `combineAssign` on a coordinate outside `K`. -/
theorem combineAssign_apply_notMem {α : Type*} {n : ℕ} {J K : Finset (Fin n)}
    (x : K → α) (z : ↥(J \ K) → α) {i : J} (hi : i.1 ∉ K) :
    combineAssign x z i = z ⟨i.1, mem_sdiff.mpr ⟨i.2, hi⟩⟩ := by
  simp [combineAssign, hi]

/-! ### Norms, inner products, and approximate degree on `{0, 1}^ι → ℝ` -/

/-- The unnormalized inner product `⟨f, g⟩ = ∑_x f(x) g(x)` on `{0, 1}^ι → ℝ`. -/
noncomputable def cubeInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, f x * g x

/-- The `ℓ¹` norm `‖f‖₁ = ∑_x |f(x)|` on `{0, 1}^ι → ℝ`. -/
noncomputable def cubeL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, |f x|

/-- The `ε`-approximate degree of a real-valued function `f : (ι → Bool) → ℝ`: the smallest `d`
such that some function `p ∈ lowDegree ℝ ι d` satisfies `|f x - p x| ≤ ε` for all `x`. -/
noncomputable def realApproxDegree {ι : Type*} (ε : ℝ) (f : (ι → Bool) → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ ι d, ∀ x, |f x - p x| ≤ ε}

/-- Sign-valued approximate degree of a Boolean function `f : (ι → Bool) → Bool`
(read as `{±1}` via `signVal`). -/
noncomputable def signApproxDegree {ι : Type*} (ε : ℝ) (f : (ι → Bool) → Bool) : ℕ :=
  realApproxDegree ε (fun x => signVal (f x))

/-- Nonnegativity of `cubeL1Norm`. -/
theorem cubeL1Norm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    0 ≤ cubeL1Norm f :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Homogeneity of `cubeL1Norm` under scalar multiplication. -/
theorem cubeL1Norm_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (f : (ι → Bool) → ℝ) :
    cubeL1Norm (c • f) = |c| * cubeL1Norm f := by
  simp only [cubeL1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

/-- Linearity of `cubeInner` in the right argument under scalar multiplication. -/
theorem cubeInner_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (f g : (ι → Bool) → ℝ) :
    cubeInner f (c • g) = c * cubeInner f g := by
  simp only [cubeInner, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Symmetry of `cubeInner`. -/
theorem cubeInner_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → ℝ) :
    cubeInner f g = cubeInner g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- Express a Fourier coefficient as an unnormalized inner product divided by `2^|ι|`. -/
theorem fourierCoeff_eq_cubeInner_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff f S = cubeInner f (chi ℝ S) / (2 : ℝ) ^ Fintype.card ι := by
  rw [fourierCoeff_eq_sum, cubeInner]

/-- Every Fourier coefficient is bounded by `‖f‖₁ / 2^|ι|`. -/
theorem abs_fourierCoeff_le_cubeL1Norm_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    |fourierCoeff f S| ≤ cubeL1Norm f / (2 : ℝ) ^ Fintype.card ι := by
  rw [fourierCoeff_eq_cubeInner_div, abs_div,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (Fintype.card ι))]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc |cubeInner f (chi ℝ S)|
      ≤ ∑ x : ι → Bool, |f x * chi ℝ S x| := abs_sum_le_sum_abs _ _
    _ = cubeL1Norm f := by
        refine sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_chi, mul_one]

/-- Upper bound on `realApproxDegree` from an explicit low-degree approximant. -/
theorem realApproxDegree_le_of_mem_lowDegree {ι : Type*} {ε : ℝ}
    {f p : (ι → Bool) → ℝ} {d : ℕ} (hp : p ∈ lowDegree ℝ ι d)
    (h : ∀ x, |f x - p x| ≤ ε) :
    realApproxDegree ε f ≤ d :=
  Nat.sInf_le ⟨p, hp, h⟩

/-- Attainment of `realApproxDegree` for `ε ≥ 0` on finite coordinate sets. -/
theorem exists_mem_lowDegree_realApproxDegree {ι : Type*} [Finite ι] {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → Bool) → ℝ) :
    ∃ p ∈ lowDegree ℝ ι (realApproxDegree ε f), ∀ x, |f x - p x| ≤ ε :=
  Nat.sInf_mem (s := {d | ∃ p ∈ lowDegree ℝ ι d, ∀ x, |f x - p x| ≤ ε})
    ⟨totalDegree f, f, mem_lowDegree_totalDegree f, fun x => by simpa using hε⟩

/-- Bridge between `{±1}`-valued `signApproxDegree ε` and `{0, 1}`-valued
`Cslib.QueryComplexity.approxDegree (ε / 2)`. -/
theorem signApproxDegree_eq_cslib_approxDegree {n : ℕ} {ε : NNReal} (f : BooleanFunction n) :
    signApproxDegree (ε : ℝ) f = approxDegree (ε / 2) f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε / 2) (f := f)
    refine realApproxDegree_le_of_mem_lowDegree
      (Submodule.sub_mem _ (const_mem_lowDegree _ 1) (Submodule.smul_mem _ (2 : ℝ) hp)) fun x => ?_
    have hx := hpf x
    have hsign : signVal (f x) - (1 - 2 * p x) = 2 * (p x - bitVal ℝ (f x)) := by
      cases f x <;> simp [signVal, bitVal]
      ring
    change |signVal (f x) - (1 - 2 * p x)| ≤ (ε : ℝ)
    rw [hsign, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcast : ((ε / 2 : NNReal) : ℝ) = (ε : ℝ) / 2 := by push_cast; rfl
    rw [hcast] at hx
    linarith
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_realApproxDegree (ε := (ε : ℝ)) ε.coe_nonneg
      (fun x => signVal (f x))
    refine approxDegree_le_of_mem_lowDegree
      (Submodule.smul_mem _ ((1 / 2 : ℝ)) (Submodule.sub_mem _ (const_mem_lowDegree _ 1) hp))
      fun x => ?_
    have hx := hpf x
    have hbit : (1 / 2 : ℝ) * (1 - p x) - bitVal ℝ (f x) = (signVal (f x) - p x) / 2 := by
      cases f x <;> simp [signVal, bitVal] <;> ring
    change |(1 / 2 : ℝ) * (1 - p x) - bitVal ℝ (f x)| ≤ ((ε / 2 : NNReal) : ℝ)
    rw [hbit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcast : ((ε / 2 : NNReal) : ℝ) = (ε : ℝ) / 2 := by push_cast; rfl
    rw [hcast]
    linarith

/-! ### Dual polynomial characterization of approximate degree -/

/-- **Sherstov's dual polynomial theorem** (positive degree): for any `f : (ι → Bool) → ℝ`,
`ε ≥ 0`, and `d ≥ 1`, if `realApproxDegree ε f ≥ d`, there exists a dual polynomial
`ψ : (ι → Bool) → ℝ` with `‖ψ‖₁ = 1`, `⟨f, ψ⟩ ≥ ε`, and `fourierCoeff ψ S = 0` for all
`|S| < d`. -/
theorem exists_dual_polynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : d ≤ realApproxDegree ε f) :
    ∃ ψ : (ι → Bool) → ℝ,
      cubeL1Norm ψ = 1 ∧
      ε ≤ cubeInner f ψ ∧
      ∀ S : Finset ι, S.card < d → fourierCoeff ψ S = 0 := by
  let s : Set ((ι → Bool) → ℝ) := (lowDegree ℝ ι (d - 1) : Set ((ι → Bool) → ℝ))
  let t : Set ((ι → Bool) → ℝ) := Metric.closedBall f ε
  have hs_conv : Convex ℝ s := (lowDegree ℝ ι (d - 1)).convex
  have hs_closed : IsClosed s := (lowDegree ℝ ι (d - 1)).isClosed_of_finiteDimensional
  have ht_conv : Convex ℝ t := convex_closedBall f ε
  have ht_comp : IsCompact t := isCompact_closedBall f ε
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    intro p hp hpt
    have hbound : ∀ x, |f x - p x| ≤ ε := by
      intro x
      have hdist : dist p f ≤ ε := Metric.mem_closedBall.mp hpt
      rw [dist_comm, dist_eq_norm] at hdist
      exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f - p) x) hdist
    have hle : realApproxDegree ε f ≤ d - 1 :=
      realApproxDegree_le_of_mem_lowDegree hp hbound
    omega
  obtain ⟨L, u, v, hLu, huv, hvL⟩ :=
    geometric_hahn_banach_closed_compact hs_conv hs_closed ht_conv ht_comp hdisj
  let ψ : (ι → Bool) → ℝ := fun x => L (Pi.single x 1)
  have hL_eq : ∀ g : (ι → Bool) → ℝ, L g = cubeInner g ψ := by
    intro g
    have hg : g = ∑ x : ι → Bool, g x • Pi.single x (1 : ℝ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]
  have hL_zero_on_s : ∀ p ∈ lowDegree ℝ ι (d - 1), L p = 0 := by
    intro p hp
    by_contra hne
    have hscaled := hLu ((u / L p + 1) • p) (Submodule.smul_mem _ _ hp)
    rw [map_smul, smul_eq_mul] at hscaled
    have h1 : (u / L p + 1) * L p = u + L p := by field_simp
    by_cases hpos : 0 < L p
    · linarith
    · have hneg : L p < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      have hscaled2 := hLu ((u / L p - 1) • p) (Submodule.smul_mem _ _ hp)
      rw [map_smul, smul_eq_mul] at hscaled2
      have h2 : (u / L p - 1) * L p = u - L p := by field_simp
      linarith
  have hv_pos : 0 < v := by
    have h0 : L 0 < u := hLu 0 (lowDegree ℝ ι (d - 1)).zero_mem
    rw [map_zero] at h0
    linarith
  let g : (ι → Bool) → ℝ := fun x => f x - ε * (if 0 ≤ ψ x then 1 else -1)
  have hg_mem : g ∈ t := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hε]
    intro x
    have hsub : (g - f) x = -(ε * (if 0 ≤ ψ x then 1 else -1)) := by simp [g]
    rw [hsub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
    split_ifs <;> simp
  have hLg : v < L g := hvL g hg_mem
  have hLg_expand : L g = cubeInner f ψ - ε * cubeL1Norm ψ := by
    rw [hL_eq g]
    simp only [cubeInner, cubeL1Norm, g, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [abs_of_nonneg hx]; ring
    · rw [abs_of_neg (lt_of_not_ge hx)]; ring
  have hL1_pos : 0 < cubeL1Norm ψ := by
    by_contra hle
    have h0 : cubeL1Norm ψ = 0 := le_antisymm (le_of_not_gt hle) (cubeL1Norm_nonneg ψ)
    have hψ0 : ∀ x, ψ x = 0 := by
      intro x
      have hle_sum : |ψ x| ≤ cubeL1Norm ψ :=
        single_le_sum (fun y _ => abs_nonneg (ψ y)) (mem_univ x)
      exact abs_eq_zero.mp (le_antisymm (h0 ▸ hle_sum) (abs_nonneg _))
    have hinner0 : cubeInner f ψ = 0 := by
      simp [cubeInner, hψ0]
    rw [hLg_expand, hinner0, h0, mul_zero, sub_zero] at hLg
    linarith
  refine ⟨(cubeL1Norm ψ)⁻¹ • ψ, ?_, ?_, ?_⟩
  · rw [cubeL1Norm_smul, abs_of_pos (inv_pos.mpr hL1_pos), inv_mul_cancel₀ hL1_pos.ne']
  · rw [cubeInner_smul_right, inv_mul_eq_div, le_div_iff₀ hL1_pos]
    linarith
  · intro S hS
    rw [fourierCoeff_eq_cubeInner_div, cubeInner_comm, cubeInner_smul_right, ← hL_eq]
    have hchi : chi ℝ S ∈ lowDegree ℝ ι (d - 1) :=
      lowDegree_mono (by omega) (chi_mem_lowDegree S)
    rw [hL_zero_on_s _ hchi, mul_zero, zero_div]

/-- Dual polynomial characterization for `{±1}`-valued Boolean functions, holding for all `d : ℕ`
(including `d = 0`). -/
theorem exists_dual_polynomial_signVal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {d : ℕ}
    (hdeg : d ≤ signApproxDegree ε f) :
    ∃ ψ : (ι → Bool) → ℝ,
      cubeL1Norm ψ = 1 ∧
      ε ≤ cubeInner (fun x => signVal (f x)) ψ ∧
      ∀ S : Finset ι, S.card < d → fourierCoeff ψ S = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let x₀ : ι → Bool := fun _ => false
    refine ⟨fun x => if x = x₀ then signVal (f x₀) else 0, ?_, ?_,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · simp only [cubeL1Norm, apply_ite abs, abs_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      cases f x₀ <;> simp [signVal]
    · simp only [cubeInner, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      cases f x₀ <;> simp [signVal] <;> linarith
  · exact exists_dual_polynomial (fun x => signVal (f x)) hε0 hd hdeg

/-! ### Entropic complexity measures -/

/-- A complexity measure `C` on real functions over coordinate subsets `J ⊆ Fin n` is *entropic*
if for every `J`, `f : (J → Bool) → ℝ`, and `i ∈ J`, some fixing `b : Bool` of coordinate `i`
drops `C` by at most `1`. -/
def IsEntropic (n : ℕ) (C : ∀ {J : Finset (Fin n)}, ((J → Bool) → ℝ) → ℕ) : Prop :=
  ∀ (J : Finset (Fin n)) (f : (J → Bool) → ℝ) (i : Fin n), i ∈ J →
    ∃ b : Bool, C f ≤ C (restrictOne f i b) + 1

/-- Boolean-valued variant of entropic complexity measures (for measures on `(J → Bool) → Bool`). -/
def IsEntropicBool (n : ℕ) (C : ∀ {J : Finset (Fin n)}, ((J → Bool) → Bool) → ℕ) : Prop :=
  ∀ (J : Finset (Fin n)) (f : (J → Bool) → Bool) (i : Fin n), i ∈ J →
    ∃ b : Bool, C f ≤ C (restrictOne f i b) + 1

/-- If `C` is entropic, then for any `K ⊆ J` and `f : (J → Bool) → ℝ`, there exists
`z : (J \ K) → Bool` such that `C(f) ≤ C(f_{K, z}) + (|J| - |K|)`. -/
theorem entropic_restrict {n : ℕ}
    {C : ∀ {J : Finset (Fin n)}, ((J → Bool) → ℝ) → ℕ}
    (hC : IsEntropic n C) (J K : Finset (Fin n)) (hKJ : K ⊆ J) (f : (J → Bool) → ℝ) :
    ∃ z : ↥(J \ K) → Bool, C f ≤ C (restrictFun f z) + (J.card - K.card) := by
  have hmain : ∀ m : ℕ, ∀ (J : Finset (Fin n)) (hKJ : K ⊆ J),
      (J \ K).card = m → ∀ f : (J → Bool) → ℝ,
        ∃ z : ↥(J \ K) → Bool, C f ≤ C (restrictFun f z) + m := by
    intro m
    induction m with
    | zero =>
      intro J hKJ hcard f
      have hJK : J = K := by
        rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
        exact subset_antisymm hcard hKJ
      subst hJK
      refine ⟨fun _ => false, ?_⟩
      have heq : restrictFun (K := J) f (fun _ => false) = f := by
        funext x
        simp only [restrictFun]
        congr 1; funext j; simp [combineAssign, j.2]
      rw [heq, Nat.add_zero]
    | succ m ih =>
      intro J hKJ hcard f
      have hne : (J \ K).Nonempty := card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hiJ : i ∈ J := (mem_sdiff.mp hi).1
      have hiK : i ∉ K := (mem_sdiff.mp hi).2
      obtain ⟨b, hb⟩ := hC J f i hiJ
      have hKJ' : K ⊆ J.erase i := subset_erase.mpr ⟨hKJ, hiK⟩
      have hsdiff : J.erase i \ K = (J \ K).erase i := by
        ext j; simp only [mem_sdiff, mem_erase]; tauto
      have hcard' : (J.erase i \ K).card = m := by
        rw [hsdiff, card_erase_of_mem hi]; omega
      obtain ⟨z', hz'⟩ := ih (J.erase i) hKJ' hcard' (restrictOne f i b)
      let z : ↥(J \ K) → Bool := fun j =>
        if hj : j.1 = i then b
        else z' ⟨j.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj, (mem_sdiff.mp j.2).1⟩,
          (mem_sdiff.mp j.2).2⟩⟩
      refine ⟨z, ?_⟩
      have heq : restrictFun f z = restrictFun (restrictOne f i b) z' := by
        funext x
        simp only [restrictFun, restrictOne]
        congr 1
        funext j
        by_cases hji : j.1 = i
        · simp only [combineAssign, hji, ↓reduceDIte, hiK, z]
        · by_cases hjK : j.1 ∈ K
          · simp [combineAssign, hjK, hji]
          · simp [combineAssign, hjK, hji, z]
      rw [heq]
      exact hb.trans (Nat.add_le_add_right hz' 1)
  have hcard : (J \ K).card = J.card - K.card := card_sdiff_of_subset hKJ
  exact hmain (J.card - K.card) J hKJ hcard f

/-- Boolean-valued version of `entropic_restrict`. -/
theorem entropicBool_restrict {n : ℕ}
    {C : ∀ {J : Finset (Fin n)}, ((J → Bool) → Bool) → ℕ}
    (hC : IsEntropicBool n C) (J K : Finset (Fin n)) (hKJ : K ⊆ J) (f : (J → Bool) → Bool) :
    ∃ z : ↥(J \ K) → Bool, C f ≤ C (restrictFun f z) + (J.card - K.card) := by
  have hmain : ∀ m : ℕ, ∀ (J : Finset (Fin n)) (hKJ : K ⊆ J),
      (J \ K).card = m → ∀ f : (J → Bool) → Bool,
        ∃ z : ↥(J \ K) → Bool, C f ≤ C (restrictFun f z) + m := by
    intro m
    induction m with
    | zero =>
      intro J hKJ hcard f
      have hJK : J = K := by
        rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
        exact subset_antisymm hcard hKJ
      subst hJK
      refine ⟨fun _ => false, ?_⟩
      have heq : restrictFun (K := J) f (fun _ => false) = f := by
        funext x
        simp only [restrictFun]
        congr 1; funext j; simp [combineAssign, j.2]
      rw [heq, Nat.add_zero]
    | succ m ih =>
      intro J hKJ hcard f
      have hne : (J \ K).Nonempty := card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hiJ : i ∈ J := (mem_sdiff.mp hi).1
      have hiK : i ∉ K := (mem_sdiff.mp hi).2
      obtain ⟨b, hb⟩ := hC J f i hiJ
      have hKJ' : K ⊆ J.erase i := subset_erase.mpr ⟨hKJ, hiK⟩
      have hsdiff : J.erase i \ K = (J \ K).erase i := by
        ext j; simp only [mem_sdiff, mem_erase]; tauto
      have hcard' : (J.erase i \ K).card = m := by
        rw [hsdiff, card_erase_of_mem hi]; omega
      obtain ⟨z', hz'⟩ := ih (J.erase i) hKJ' hcard' (restrictOne f i b)
      let z : ↥(J \ K) → Bool := fun j =>
        if hj : j.1 = i then b
        else z' ⟨j.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hj, (mem_sdiff.mp j.2).1⟩,
          (mem_sdiff.mp j.2).2⟩⟩
      refine ⟨z, ?_⟩
      have heq : restrictFun f z = restrictFun (restrictOne f i b) z' := by
        funext x
        simp only [restrictFun, restrictOne]
        congr 1
        funext j
        by_cases hji : j.1 = i
        · simp only [combineAssign, hji, ↓reduceDIte, hiK, z]
        · by_cases hjK : j.1 ∈ K
          · simp [combineAssign, hjK, hji]
          · simp [combineAssign, hjK, hji, z]
      rw [heq]
      exact hb.trans (Nat.add_le_add_right hz' 1)
  have hcard : (J \ K).card = J.card - K.card := card_sdiff_of_subset hKJ
  exact hmain (J.card - K.card) J hKJ hcard f

/-- Embedding `J.erase i → J` as an injection. -/
private def eraseEmb {n : ℕ} {J : Finset (Fin n)} (i : Fin n) : ↥(J.erase i) ↪ J where
  toFun j := ⟨j.1, mem_of_mem_erase j.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : J => x.1) h)

private theorem eraseEmb_val {n : ℕ} {J : Finset (Fin n)} (i : Fin n) (j : ↥(J.erase i)) :
    (eraseEmb i j).1 = j.1 := rfl

private theorem fourierCoeff_restrictOne {n : ℕ} {J : Finset (Fin n)}
    (f : (J → Bool) → ℝ) (i : Fin n) (hi : i ∈ J) (b : Bool) (S : Finset ↥(J.erase i)) :
    fourierCoeff (restrictOne f i b) S =
      fourierCoeff f (S.map (eraseEmb i)) +
        signVal b * fourierCoeff f (insert ⟨i, hi⟩ (S.map (eraseEmb i))) := by
  let e : (J → Bool) ≃ Bool × (↥(J.erase i) → Bool) :=
    { toFun := fun x => (x ⟨i, hi⟩, fun j => x (eraseEmb i j))
      invFun := fun p j => if hj : j.1 = i then p.1 else p.2 ⟨j.1, mem_erase.mpr ⟨hj, j.2⟩⟩
      left_inv := fun x => by
        funext j
        by_cases hj : j.1 = i
        · simp only [hj, ↓reduceDIte]
          congr 1; exact Subtype.ext hj.symm
        · simp only [hj, ↓reduceDIte]
          congr 1
      right_inv := fun ⟨a, y⟩ => by
        ext
        · simp
        · rename_i j
          have hj : j.1 ≠ i := (mem_erase.mp j.2).1
          simp only [eraseEmb_val, hj, ↓reduceDIte] }
  have hnotmem : (⟨i, hi⟩ : J) ∉ S.map (eraseEmb i) := by
    simp only [mem_map, not_exists, not_and]
    intro j _ h
    exact (mem_erase.mp j.2).1 (congrArg Subtype.val h)
  have hcard : Fintype.card J = Fintype.card ↥(J.erase i) + 1 := by
    rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hi,
      Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)]
  have hchi1 (a : Bool) (y : ↥(J.erase i) → Bool) :
      chi ℝ (S.map (eraseEmb i)) (e.symm (a, y)) = chi ℝ S y := by
    simp only [chi, prod_map]
    refine prod_congr rfl fun j _ => ?_
    have hj : j.1 ≠ i := (mem_erase.mp j.2).1
    change (-1 : ℝ) ^ (if h : (eraseEmb i j).1 = i then a else y ⟨(eraseEmb i j).1, _⟩).toNat = _
    simp only [eraseEmb_val, hj, ↓reduceDIte]
  have hchi2 (a : Bool) (y : ↥(J.erase i) → Bool) :
      chi ℝ (insert ⟨i, hi⟩ (S.map (eraseEmb i))) (e.symm (a, y)) = signVal a * chi ℝ S y := by
    rw [chi, prod_insert hnotmem]
    have h1 : (-1 : ℝ) ^ (e.symm (a, y) ⟨i, hi⟩).toNat = signVal a := by
      simp [e, signVal]; cases a <;> simp
    rw [h1]
    congr 1
    simpa [chi] using hchi1 a y
  have hsum1 : ∑ x : J → Bool, f x * chi ℝ (S.map (eraseEmb i)) x =
      ∑ a : Bool, ∑ y : ↥(J.erase i) → Bool, restrictOne f i a y * chi ℝ S y := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    rw [hchi1]
    rfl
  have hsum2 : ∑ x : J → Bool, f x * chi ℝ (insert ⟨i, hi⟩ (S.map (eraseEmb i))) x =
      ∑ a : Bool, ∑ y : ↥(J.erase i) → Bool, signVal a * (restrictOne f i a y * chi ℝ S y) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    rw [hchi2]
    change restrictOne f i a y * (signVal a * chi ℝ S y) = _
    ring
  rw [fourierCoeff_eq_sum, fourierCoeff_eq_sum, fourierCoeff_eq_sum, hsum1, hsum2, hcard,
    pow_succ]
  simp only [Fintype.sum_bool, signVal_true, signVal_false, one_mul, neg_mul, sum_neg_distrib]
  cases b <;> simp [signVal] <;> field_simp <;> ring

/-- The Fourier/polynomial degree `totalDegree` is entropic. -/
theorem degree_isEntropic (n : ℕ) :
    IsEntropic n (fun {J} (f : (J → Bool) → ℝ) => totalDegree f) := by
  intro J f i hi
  rcases Nat.eq_zero_or_pos (totalDegree f) with h0 | hpos
  · exact ⟨false, by change totalDegree f ≤ totalDegree (restrictOne f i false) + 1; omega⟩
  obtain ⟨I, hIcard, hIcoeff⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos.ne'
  by_cases hiI : (⟨i, hi⟩ : J) ∈ I
  · let S : Finset ↥(J.erase i) := (I.erase ⟨i, hi⟩).preimage (eraseEmb i)
      (fun _ _ _ _ h => (eraseEmb i).injective h)
    have hSmap : insert ⟨i, hi⟩ (S.map (eraseEmb i)) = I := by
      ext j
      simp only [mem_insert, mem_map]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact hiI
        · exact (mem_erase.mp (Finset.mem_preimage.mp ha)).2
      · intro hj
        by_cases hji : j = ⟨i, hi⟩
        · exact Or.inl hji
        · refine Or.inr ⟨⟨j.1, mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.2⟩⟩, ?_,
            Subtype.ext rfl⟩
          exact Finset.mem_preimage.mpr (mem_erase.mpr ⟨hji, hj⟩)
    have hScard : S.card = totalDegree f - 1 := by
      have h1 : (S.map (eraseEmb i)).card = S.card := card_map _
      have hnotmem : (⟨i, hi⟩ : J) ∉ S.map (eraseEmb i) := by
        simp only [mem_map, not_exists, not_and]
        intro a _ h
        exact (mem_erase.mp a.2).1 (congrArg Subtype.val h)
      have h2 := congrArg Finset.card hSmap
      rw [card_insert_of_notMem hnotmem, h1, hIcard] at h2
      omega
    have hcases : fourierCoeff (restrictOne f i false) S ≠ 0 ∨
        fourierCoeff (restrictOne f i true) S ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := fourierCoeff_restrictOne f i hi false S
      have h1 := fourierCoeff_restrictOne f i hi true S
      rw [h.1, signVal_false, one_mul, hSmap] at h0
      rw [h.2, signVal_true, neg_one_mul, hSmap] at h1
      exact hIcoeff (by linarith)
    rcases hcases with hne | hne
    · refine ⟨false, ?_⟩
      have hle := card_le_totalDegree_of_fourierCoeff_ne_zero hne
      change totalDegree f ≤ totalDegree (restrictOne f i false) + 1
      omega
    · refine ⟨true, ?_⟩
      have hle := card_le_totalDegree_of_fourierCoeff_ne_zero hne
      change totalDegree f ≤ totalDegree (restrictOne f i true) + 1
      omega
  · let S : Finset ↥(J.erase i) := I.preimage (eraseEmb i)
      (fun _ _ _ _ h => (eraseEmb i).injective h)
    have hSmap : S.map (eraseEmb i) = I := by
      ext j
      simp only [mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact Finset.mem_preimage.mp ha
      · intro hj
        have hji : j.1 ≠ i := fun h => hiI (by
          have : j = ⟨i, hi⟩ := Subtype.ext h
          exact this ▸ hj)
        refine ⟨⟨j.1, mem_erase.mpr ⟨hji, j.2⟩⟩, ?_, Subtype.ext rfl⟩
        exact Finset.mem_preimage.mpr (by
          have hjeq : eraseEmb i ⟨j.1, mem_erase.mpr ⟨hji, j.2⟩⟩ = j := Subtype.ext rfl
          rwa [hjeq])
    have hScard : S.card = totalDegree f := by
      have h1 := congrArg Finset.card hSmap
      rw [card_map, hIcard] at h1
      exact h1
    have hcases : fourierCoeff (restrictOne f i false) S ≠ 0 ∨
        fourierCoeff (restrictOne f i true) S ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := fourierCoeff_restrictOne f i hi false S
      have h1 := fourierCoeff_restrictOne f i hi true S
      rw [h.1, signVal_false, one_mul, hSmap] at h0
      rw [h.2, signVal_true, neg_one_mul, hSmap] at h1
      exact hIcoeff (by linarith)
    rcases hcases with hne | hne
    · refine ⟨false, ?_⟩
      have hle := card_le_totalDegree_of_fourierCoeff_ne_zero hne
      change totalDegree f ≤ totalDegree (restrictOne f i false) + 1
      omega
    · refine ⟨true, ?_⟩
      have hle := card_le_totalDegree_of_fourierCoeff_ne_zero hne
      change totalDegree f ≤ totalDegree (restrictOne f i true) + 1
      omega

/-- Block sensitivity of a Boolean function on an arbitrary finite coordinate set `ι` at input
`x`. -/
noncomputable def blockSensitivityAtOn {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) : ℕ :=
  sSup {k : ℕ | ∃ B : Fin k → Finset ι,
    Pairwise (fun a b => Disjoint (B a) (B b)) ∧
    ∀ a, f (fun j => if j ∈ B a then !x j else x j) ≠ f x}

/-- Block sensitivity `bs(f)` of a Boolean function `f : (ι → Bool) → Bool`. -/
noncomputable def blockSensitivityOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  univ.sup (blockSensitivityAtOn f)

/-- Upper boundedness of the set of sensitive-block counts at `x`. -/
theorem blockSensitivityAtOn_bddAbove {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    BddAbove {k : ℕ | ∃ B : Fin k → Finset ι,
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      ∀ a, f (fun j => if j ∈ B a then !x j else x j) ≠ f x} := by
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, ?_⟩
  rintro k ⟨B, hdisj, hsens⟩
  have hne : ∀ a : Fin k, (B a).Nonempty := by
    intro a
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hsens a (by simp [h])
  have hcard_sum : ∑ a : Fin k, (B a).card ≤ Fintype.card ι := by
    rw [← card_biUnion (fun a _ b _ hab => hdisj hab)]
    exact card_le_univ _
  have hge : k ≤ ∑ a : Fin k, (B a).card := by
    calc k = ∑ _a : Fin k, 1 := by simp
      _ ≤ ∑ a : Fin k, (B a).card := sum_le_sum fun a _ => card_pos.mpr (hne a)
  exact hge.trans hcard_sum

/-- Local block sensitivity is bounded by the number of coordinates. -/
theorem blockSensitivityAtOn_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    blockSensitivityAtOn f x ≤ Fintype.card ι := by
  have h0 : 0 ∈ {k : ℕ | ∃ B : Fin k → Finset ι,
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      ∀ a, f (fun j => if j ∈ B a then !x j else x j) ≠ f x} :=
    ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  apply csSup_le ⟨0, h0⟩
  rintro k ⟨B, hdisj, hsens⟩
  have hne : ∀ a : Fin k, (B a).Nonempty := by
    intro a
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hsens a (by simp [h])
  calc k = ∑ _a : Fin k, 1 := by simp
    _ ≤ ∑ a : Fin k, (B a).card := sum_le_sum fun a _ => card_pos.mpr (hne a)
    _ = (univ.biUnion B).card := (card_biUnion (fun a _ b _ hab => hdisj hab)).symm
    _ ≤ Fintype.card ι := card_le_univ _

/-- Existence of pairwise disjoint sensitive blocks achieving `blockSensitivityAtOn f x`. -/
theorem exists_blocks_eq_blockSensitivityAtOn {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    ∃ B : Fin (blockSensitivityAtOn f x) → Finset ι,
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      ∀ a, f (fun j => if j ∈ B a then !x j else x j) ≠ f x := by
  have h0 : 0 ∈ {k : ℕ | ∃ B : Fin k → Finset ι,
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      ∀ a, f (fun j => if j ∈ B a then !x j else x j) ≠ f x} :=
    ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  exact Nat.sSup_mem ⟨0, h0⟩ (blockSensitivityAtOn_bddAbove f x)

/-- Bridge between `blockSensitivityOn` on `Fin n` and `Cslib.QueryComplexity.blockSensitivity`. -/
theorem blockSensitivityOn_eq_cslib {n : ℕ} (f : BooleanFunction n) :
    blockSensitivityOn f = blockSensitivity f := by
  have hat (x : BitString n) :
      blockSensitivityAtOn f x = blockSensitivityAt f x := by
    apply le_antisymm
    · obtain ⟨B, hdisj, hsens⟩ := exists_blocks_eq_blockSensitivityAtOn f x
      let S : Finset (Block n) := univ.image B
      have hinj : Function.Injective B := by
        intro a b hab
        by_contra hne
        have hd : Disjoint (B a) (B b) := hdisj hne
        rw [hab, disjoint_self] at hd
        exact hsens b (by simp [hd])
      have hcard : S.card = blockSensitivityAtOn f x := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      rw [← hcard]
      refine le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
      · intro C hC
        obtain ⟨a, _, rfl⟩ := mem_image.mp hC
        have hflip : flipBlock (B a) x = fun j => if j ∈ B a then !x j else x j := by
          funext j
          by_cases hj : j ∈ B a
          · simp [hj]
          · simp [hj]
        have hsb : f (flipBlock (B a) x) ≠ f x := by
          rw [hflip]; exact hsens a
        exact hsb
      · intro C hC D hD hCD
        obtain ⟨a, _, rfl⟩ := mem_image.mp hC
        obtain ⟨b, _, rfl⟩ := mem_image.mp hD
        exact hdisj (fun h => hCD (congrArg B h))
    · refine Finset.sup_le fun S hS => ?_
      obtain ⟨_, hsens, hdisj⟩ := mem_filter.mp hS
      let e := S.equivFin
      refine le_csSup (blockSensitivityAtOn_bddAbove f x) ⟨fun a => (e.symm a).1, ?_, ?_⟩
      · intro a b hab
        exact hdisj (e.symm a).2 (e.symm b).2 (fun h => hab (e.symm.injective (Subtype.ext h)))
      · intro a
        have hflip : flipBlock (e.symm a).1 x =
            fun j => if j ∈ (e.symm a).1 then !x j else x j := by
          funext j
          by_cases hj : j ∈ (e.symm a).1
          · simp [hj]
          · simp [hj]
        have hsb : f (flipBlock (e.symm a).1 x) ≠ f x := hsens (e.symm a).1 (e.symm a).2
        rwa [hflip] at hsb
  exact le_antisymm
    (Finset.sup_le fun x _ =>
      (hat x).symm ▸ blockSensitivityAt_le_blockSensitivity f x)
    (by
      obtain ⟨x, _, hxmax⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
      change blockSensitivity f = blockSensitivityAt f x at hxmax
      rw [hxmax, ← hat x]
      exact Finset.le_sup (mem_univ x))

/-- Block sensitivity `blockSensitivityOn` is entropic. -/
theorem blockSensitivity_isEntropic (n : ℕ) :
    IsEntropicBool n (fun {J} (f : (J → Bool) → Bool) => blockSensitivityOn f) := by
  intro J f i hi
  obtain ⟨x, _, hxmax⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAtOn f)
  change blockSensitivityOn f = blockSensitivityAtOn f x at hxmax
  obtain ⟨B, hdisj, hsens⟩ := exists_blocks_eq_blockSensitivityAtOn f x
  refine ⟨x ⟨i, hi⟩, ?_⟩
  let x' : ↥(J.erase i) → Bool := fun j => x (eraseEmb i j)
  let good : Finset (Fin (blockSensitivityAtOn f x)) := univ.filter fun a => (⟨i, hi⟩ : J) ∉ B a
  have hbad_le : (univ.filter fun a => (⟨i, hi⟩ : J) ∈ B a).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hsplit : good.card + (univ.filter fun a => (⟨i, hi⟩ : J) ∈ B a).card =
      blockSensitivityAtOn f x := by
    have h := card_filter_add_card_filter_not (s := univ) (fun a => (⟨i, hi⟩ : J) ∈ B a)
    rw [card_univ, Fintype.card_fin] at h
    simpa [good, add_comm] using h
  have hgood_ge : blockSensitivityAtOn f x ≤ good.card + 1 := by omega
  let e := good.equivFin
  let B' : Fin good.card → Finset ↥(J.erase i) := fun k =>
    (B (e.symm k).1).preimage (eraseEmb i) (fun _ _ _ _ h => (eraseEmb i).injective h)
  have hle_at : good.card ≤ blockSensitivityAtOn (restrictOne f i (x ⟨i, hi⟩)) x' := by
    refine le_csSup (blockSensitivityAtOn_bddAbove _ _) ⟨B', ?_, ?_⟩
    · intro a b hab
      refine disjoint_left.mpr fun j hja hjb => ?_
      have h1 : eraseEmb i j ∈ B (e.symm a).1 := Finset.mem_preimage.mp hja
      have h2 : eraseEmb i j ∈ B (e.symm b).1 := Finset.mem_preimage.mp hjb
      exact disjoint_left.mp (hdisj (fun h => hab (e.symm.injective (Subtype.ext h)))) h1 h2
    · intro a
      have ha_not : (⟨i, hi⟩ : J) ∉ B (e.symm a).1 := (mem_filter.mp (e.symm a).2).2
      have h1 : restrictOne f i (x ⟨i, hi⟩) x' = f x := by
        simp only [restrictOne]
        congr 1
        funext j
        by_cases hj : j.1 = i
        · simp only [hj, ↓reduceDIte]
          congr 1; exact Subtype.ext hj.symm
        · simp only [hj, ↓reduceDIte, x']
          congr 1
      have h2 : restrictOne f i (x ⟨i, hi⟩) (fun j => if j ∈ B' a then !x' j else x' j) =
          f (fun j => if j ∈ B (e.symm a).1 then !x j else x j) := by
        simp only [restrictOne]
        congr 1
        funext j
        by_cases hj : j.1 = i
        · have hjeq : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hjeq
          simp [ha_not]
        · simp only [hj, ↓reduceDIte, x']
          have hjeq : eraseEmb i ⟨j.1, mem_erase.mpr ⟨hj, j.2⟩⟩ = j := Subtype.ext rfl
          have hmem : ⟨j.1, mem_erase.mpr ⟨hj, j.2⟩⟩ ∈ B' a ↔ j ∈ B (e.symm a).1 := by
            exact Finset.mem_preimage.trans (by rw [hjeq])
          simp only [hjeq, hmem]
      rw [h1, h2]
      exact hsens (e.symm a).1
  have hle_sup : blockSensitivityAtOn (restrictOne f i (x ⟨i, hi⟩)) x' ≤
      blockSensitivityOn (restrictOne f i (x ⟨i, hi⟩)) :=
    le_sup (mem_univ x')
  change blockSensitivityOn f ≤ blockSensitivityOn (restrictOne f i (x ⟨i, hi⟩)) + 1
  omega

end QueryComplexity

end Cslib
