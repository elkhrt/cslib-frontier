/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalCoercive
import CslibFrontier.Foundations.Data.MvPolynomial.CriticalSystem
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.Basis
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular

/-!
# Pure-power Milnor–Thom component bounds for real algebraic sets

This module bounds the number of pairwise disjoint nonempty clopen pieces (and hence connected
components when locally connected) of real polynomial zero sets via separated pure-power critical
deformations and the normal-monomial basis of pure-power quotients.

For `ell ≥ 1` and relations `Xᵢ ^ ell - rᵢ = 0` with `totalDegree (rᵢ) < ell`, the quotient algebra
`ℝ[X₁, …, Xₙ] / ⟨Xᵢ ^ ell - rᵢ⟩` has dimension `ell ^ n`. Lagrange separating polynomials show that
distinct common real zeros yield linearly independent quotient classes, bounding the number of
common real zeros by `ell ^ n` (`card_commonZeros_purePower_le`).

For any nonnegative real polynomial `F` of total degree at most `ell` with `Even (ell + 1)`,
separating `m` pairwise disjoint nonempty clopen subsets of `{x | F(x) = 0}` by pairwise disjoint
open neighborhoods `Uⱼ` and choosing a single large deformation parameter `u ≥ 0` forces the
minimizer of the coercive deformed polynomial `potentialPolynomial ell 0 + (ell + 1) u F` on each
`closure Uⱼ` into the open set `Uⱼ`. Those `m` pairwise distinct local minimizers satisfy the
pure-power critical system, yielding `m ≤ ell ^ n` (`card_clopen_zeroSet_le`). Taking
`F = ∑ i ∈ I, (Qᵢ) ^ 2` with `ell = 2 d + 1` bounds any common zero set of polynomials of total
degree at most `d` by `(2 d + 1) ^ n` (`card_clopen_commonZeroSet_le`,
`finite_and_card_connectedComponents_commonZeroSet_le`).

## Main definitions

* `Cslib.Circuits.Arithmetic.realZeroSet`: the real zero locus `{x | eval x F = 0}` of a
  multivariate real polynomial.
* `Cslib.Circuits.Arithmetic.commonRealZeroSet`: the common real zero locus
  `{x | ∀ i ∈ I, eval x (Q i) = 0}` of a finite family of multivariate real polynomials.

## Main results

* `Cslib.Circuits.Arithmetic.isClosed_realZeroSet`,
  `Cslib.Circuits.Arithmetic.isClosed_commonRealZeroSet`: real zero loci of polynomials are closed.
* `Cslib.Circuits.Arithmetic.card_commonZeros_purePower_le`: at most `ell ^ n` common real zeros of
  a pure-power system `Xᵢ ^ ell = rᵢ` with `totalDegree (rᵢ) < ell`.
* `Cslib.Circuits.Arithmetic.card_clopen_zeroSet_le`: at most `ell ^ n` pairwise disjoint nonempty
  relatively clopen subsets in the real zero set of a nonnegative polynomial of degree at most
  `ell` (with `1 ≤ ell` and `Even (ell + 1)`).
* `Cslib.Circuits.Arithmetic.card_clopen_commonZeroSet_le`: at most `(2 d + 1) ^ n` pairwise
  disjoint nonempty relatively clopen subsets in the common real zero set of polynomials of total
  degree at most `d`.
* `Cslib.Circuits.Arithmetic.finite_and_card_connectedComponents_commonZeroSet_le`: when the common
  real zero set is locally connected, it has finitely many connected components, at most
  `(2 d + 1) ^ n`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial MvPolynomial.PurePower MvPolynomial.CriticalSystem

/-! ### Real algebraic zero sets -/

/-- The real zero set `{x : Fin n → ℝ | eval x F = 0}` of a multivariate real polynomial `F`. -/
@[expose] noncomputable def realZeroSet {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | eval x F = 0}

/-- The common real zero set `{x : Fin n → ℝ | ∀ i ∈ I, eval x (Q i) = 0}` of a finite family of
multivariate real polynomials indexed by `I`. -/
@[expose] noncomputable def commonRealZeroSet {n : ℕ} {ι : Type*} (I : Finset ι)
    (Q : ι → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i ∈ I, eval x (Q i) = 0}

/-- The real zero set of a multivariate polynomial is closed. -/
theorem isClosed_realZeroSet {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : IsClosed (realZeroSet F) :=
  isClosed_eq (continuous_eval F) continuous_const

/-- The common real zero set of a finite family of multivariate polynomials is closed. -/
theorem isClosed_commonRealZeroSet {n : ℕ} {ι : Type*} (I : Finset ι)
    (Q : ι → MvPolynomial (Fin n) ℝ) : IsClosed (commonRealZeroSet I Q) := by
  have hEq : commonRealZeroSet I Q = ⋂ i ∈ I, realZeroSet (Q i) := by
    ext x
    simp [commonRealZeroSet, realZeroSet]
  rw [hEq]
  exact isClosed_biInter fun i _ => isClosed_realZeroSet (Q i)

/-! ### Pure-power Bézout bound -/

/-- Any finite set of common real zeros of the pure-power system `Xᵢ ^ ell = rᵢ` with
`totalDegree (rᵢ) < ell` and `1 ≤ ell` has cardinality at most `ell ^ n`. -/
theorem card_commonZeros_purePower_le {n ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) ℝ) (hr : ∀ i, (r i).totalDegree < ell)
    (S : Finset (Fin n → ℝ)) (hS : ∀ x ∈ S, ∀ i, aeval x (r i) = x i ^ ell) :
    S.card ≤ ell ^ n := by
  classical
  have hdiff : ∀ x y : Fin n → ℝ, x ≠ y → ∃ i : Fin n, x i ≠ y i := by
    intro x y hxy
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  let sepFactor (x y : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
    if h : x = y then 1
    else
      let i := Classical.choose (hdiff x y h)
      C ((x i - y i)⁻¹) * (X i - C (y i))
  have hsep_self : ∀ x y, x ≠ y → eval x (sepFactor x y) = 1 := by
    intro x y hxy
    simp only [sepFactor, dite_eq_right_of_eq_false (eq_false hxy), map_mul, eval_C, map_sub,
      eval_X]
    have hne : x (Classical.choose (hdiff x y hxy)) - y (Classical.choose (hdiff x y hxy)) ≠ 0 :=
      sub_ne_zero.mpr (Classical.choose_spec (hdiff x y hxy))
    exact inv_mul_cancel₀ hne
  have hsep_other : ∀ x y, x ≠ y → eval y (sepFactor x y) = 0 := by
    intro x y hxy
    simp only [sepFactor, dite_eq_right_of_eq_false (eq_false hxy), map_mul, eval_C, map_sub,
      eval_X, sub_self, mul_zero]
  let lagrange (x : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
    ∏ y ∈ S.erase x, sepFactor x y
  have hlag_self : ∀ x, eval x (lagrange x) = 1 := by
    intro x
    dsimp only [lagrange]
    rw [map_prod]
    exact Finset.prod_eq_one fun y hy => hsep_self x y (Finset.ne_of_mem_erase hy).symm
  have hlag_other : ∀ x z, z ∈ S → z ≠ x → eval z (lagrange x) = 0 := by
    intro x z hz hzx
    dsimp only [lagrange]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hzx, hz⟩) (hsep_other x z hzx.symm)
  let ev : ∀ x : S, QuotientAlgebra ell r →ₐ[ℝ] ℝ := fun x =>
    Ideal.Quotient.liftₐ (relationIdeal ell r) (aeval x.1) fun q hq => by
      have hker : relationIdeal ell r ≤ RingHom.ker (aeval x.1).toRingHom := Ideal.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        change aeval x.1 (X i ^ ell - r i) = 0
        simp only [map_sub, map_pow, aeval_X, hS x.1 x.2 i, sub_self]
      exact hker hq
  have hev_proj : ∀ (x : S) (q : MvPolynomial (Fin n) ℝ),
      ev x (projection ell r q) = eval x.1 q := fun x q => by
    have h := DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp (relationIdeal ell r) (aeval x.1) fun _ hq => by
        have hker : relationIdeal ell r ≤ RingHom.ker (aeval x.1).toRingHom :=
          Ideal.span_le.mpr <| by
            rintro _ ⟨i, rfl⟩
            change aeval x.1 (X i ^ ell - r i) = 0
            simp only [map_sub, map_pow, aeval_X, hS x.1 x.2 i, sub_self]
        exact hker hq) q
    simpa only [ev, projection, AlgHom.comp_apply, aeval_eq_eval] using h
  have hind : LinearIndependent ℝ (fun x : S => projection ell r (lagrange x.1)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc z => ?_
    have hz := congrArg (ev z) hc
    rw [map_zero, map_sum] at hz
    have hsum : ∑ x : S, ev z (c x • projection ell r (lagrange x.1)) = c z := by
      rw [Finset.sum_eq_single z]
      · rw [map_smul, hev_proj, hlag_self, smul_eq_mul, mul_one]
      · intro x _ hxz
        rw [map_smul, hev_proj, hlag_other x.1 z.1 z.2 (fun h => hxz (Subtype.ext h.symm)),
          smul_eq_mul, mul_zero]
      · intro hz'
        exact absurd (Finset.mem_univ z) hz'
    exact hsum.symm.trans hz
  have b := normalBasis hell r hr
  have : Module.Finite ℝ (QuotientAlgebra ell r) := Module.Finite.of_basis b
  have hle : Fintype.card S ≤ Module.finrank ℝ (QuotientAlgebra ell r) :=
    LinearIndependent.fintype_card_le_finrank hind
  have hdim : Module.finrank ℝ (QuotientAlgebra ell r) = ell ^ n := by
    rw [Module.finrank_eq_card_basis b]
    simp [NormalIndex]
  simpa only [Fintype.card_coe, hdim] using hle

/-! ### Milnor–Thom clopen component bound -/

/-- The real zero set of a nonnegative polynomial `F : MvPolynomial (Fin n) ℝ` of total degree at
most `ell` (with `1 ≤ ell` and `Even (ell + 1)`) contains at most `ell ^ n` pairwise disjoint
nonempty relatively clopen subsets. -/
theorem card_clopen_zeroSet_le {n ell m : ℕ} (hell : 1 ≤ ell) (he : Even (ell + 1))
    (F : MvPolynomial (Fin n) ℝ) (hF : F.totalDegree ≤ ell) (hFn : ∀ x, 0 ≤ eval x F)
    (C : Fin m → Set (realZeroSet F))
    (hClopen : ∀ j, IsClopen (C j)) (hNonempty : ∀ j, (C j).Nonempty)
    (hDisj : Pairwise fun j k => Disjoint (C j) (C k)) :
    m ≤ ell ^ n := by
  classical
  have hZ : IsClosed (realZeroSet F) := isClosed_realZeroSet F
  let A (j : Fin m) : Set (Fin n → ℝ) := Subtype.val '' C j
  let B (j : Fin m) : Set (Fin n → ℝ) := Subtype.val '' (C j)ᶜ
  have hAclosed (j : Fin m) : IsClosed (A j) :=
    hZ.isClosedEmbedding_subtypeVal.isClosedMap (C j) (hClopen j).isClosed
  have hBclosed (j : Fin m) : IsClosed (B j) :=
    hZ.isClosedEmbedding_subtypeVal.isClosedMap (C j)ᶜ (hClopen j).compl.isClosed
  have hAB (j : Fin m) : A j ⊆ (B j)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hw (Subtype.ext hwz ▸ hz : w ∈ C j)
  have hexV (j : Fin m) : ∃ V : Set (Fin n → ℝ), IsOpen V ∧ A j ⊆ V ∧ closure V ⊆ (B j)ᶜ :=
    normal_exists_closure_subset (hAclosed j) (hBclosed j).isOpen_compl (hAB j)
  choose V hVopen hAV hVcl using hexV
  let U (j : Fin m) : Set (Fin n → ℝ) :=
    V j \ ⋃ (k : Fin m) (_ : k ≠ j), closure (V k)
  have hUopen (j : Fin m) : IsOpen (U j) := by
    refine (hVopen j).sdiff ?_
    exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hAU (j : Fin m) : A j ⊆ U j := by
    intro x hx
    refine ⟨hAV j hx, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro k hkj hxk
    rcases hx with ⟨z, hz, rfl⟩
    have hznotCk : z ∉ C k := Set.disjoint_left.mp (hDisj hkj.symm) hz
    exact hVcl k hxk ⟨z, hznotCk, rfl⟩
  have hUdisj : Pairwise fun j k => Disjoint (U j) (U k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    have hcl : x ∈ closure (V j) := subset_closure hxj.1
    exact hxk.2 (Set.mem_iUnion₂.mpr ⟨j, hjk, hcl⟩)
  have hUpos (j : Fin m) {x : Fin n → ℝ} (hxcl : x ∈ closure (U j)) (hxnot : x ∉ U j) :
      0 < eval x F := by
    refine lt_of_le_of_ne (hFn x) ?_
    intro h0
    let z : realZeroSet F := ⟨x, h0.symm⟩
    by_cases hz : z ∈ C j
    · exact hxnot (hAU j ⟨z, hz, rfl⟩)
    · have hclV : x ∈ closure (V j) := closure_mono Set.sdiff_subset hxcl
      exact hVcl j hclV ⟨z, hz, rfl⟩
  have hexThresh (j : Fin m) : ∃ u₀ : ℝ, 0 ≤ u₀ ∧
      ∀ (u : ℝ), u₀ ≤ u → ∀ y ∈ closure (U j),
        IsMinOn (fun x => eval x (deformedPolynomial ell (fun _ => 0) u F)) (closure (U j)) y →
        y ∈ U j := by
    obtain ⟨z₀, hz₀⟩ := hNonempty j
    have hx₀U : z₀.1 ∈ U j := hAU j ⟨z₀, hz₀, rfl⟩
    have hx₀cl : z₀.1 ∈ closure (U j) := subset_closure hx₀U
    let Bval : ℝ := eval z₀.1 (potentialPolynomial ell (fun _ => 0))
    have hBval_nonneg : 0 ≤ Bval :=
      eval_potentialPolynomial_nonneg ell he (fun _ => 0) (fun _ => le_rfl) z₀.1
    let K : Set (Fin n → ℝ) :=
      {x | eval x (potentialPolynomial ell (fun _ => 0)) ≤ Bval} ∩ (closure (U j) \ U j)
    have hKcomp : IsCompact K :=
      (isCompact_sublevel_eval_potentialPolynomial ell hell he (fun _ => 0) (fun _ => le_rfl)
        Bval).inter_right (isClosed_closure.sdiff (hUopen j))
    by_cases hKne : K.Nonempty
    · obtain ⟨w, hwK, hwmin⟩ := hKcomp.exists_isMinOn hKne (continuous_eval F).continuousOn
      have hwpos : 0 < eval w F := hUpos j hwK.2.1 hwK.2.2
      have hscale : (0 : ℝ) < ((ell + 1 : ℕ) : ℝ) * eval w F := by positivity
      let u₀ : ℝ := (Bval + 1) / (((ell + 1 : ℕ) : ℝ) * eval w F)
      have hu₀ : 0 ≤ u₀ := by positivity
      refine ⟨u₀, hu₀, fun u hu y hycl hymin => ?_⟩
      by_contra hynot
      have hdeform_le : eval y (deformedPolynomial ell (fun _ => 0) u F) ≤ Bval := by
        have h1 : eval y (deformedPolynomial ell (fun _ => 0) u F) ≤
            eval z₀.1 (deformedPolynomial ell (fun _ => 0) u F) := hymin hx₀cl
        have hz₀0 : eval z₀.1 F = 0 := z₀.2
        simpa only [eval_deformedPolynomial, hz₀0, mul_zero, add_zero] using h1
      have hpot_le : eval y (potentialPolynomial ell (fun _ => 0)) ≤ Bval := by
        rw [eval_deformedPolynomial] at hdeform_le
        have hterm : 0 ≤ u * (((ell + 1 : ℕ) : ℝ) * eval y F) :=
          mul_nonneg (hu₀.trans hu) (mul_nonneg (by positivity) (hFn y))
        linarith
      have hyK : y ∈ K := ⟨hpot_le, hycl, hynot⟩
      have hwy : eval w F ≤ eval y F := hwmin hyK
      have hpot_nonneg : 0 ≤ eval y (potentialPolynomial ell (fun _ => 0)) :=
        eval_potentialPolynomial_nonneg ell he (fun _ => 0) (fun _ => le_rfl) y
      have hbig : Bval + 1 ≤ u * (((ell + 1 : ℕ) : ℝ) * eval y F) := by
        calc Bval + 1
            = u₀ * (((ell + 1 : ℕ) : ℝ) * eval w F) := (div_mul_cancel₀ _ hscale.ne').symm
          _ ≤ u * (((ell + 1 : ℕ) : ℝ) * eval w F) :=
              mul_le_mul_of_nonneg_right hu hscale.le
          _ ≤ u * (((ell + 1 : ℕ) : ℝ) * eval y F) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hwy (by positivity)) (hu₀.trans hu)
      rw [eval_deformedPolynomial] at hdeform_le
      linarith
    · refine ⟨0, le_rfl, fun u hu y hycl hymin => ?_⟩
      by_contra hynot
      have hdeform_le : eval y (deformedPolynomial ell (fun _ => 0) u F) ≤ Bval := by
        have h1 : eval y (deformedPolynomial ell (fun _ => 0) u F) ≤
            eval z₀.1 (deformedPolynomial ell (fun _ => 0) u F) := hymin hx₀cl
        have hz₀0 : eval z₀.1 F = 0 := z₀.2
        simpa only [eval_deformedPolynomial, hz₀0, mul_zero, add_zero] using h1
      have hpot_le : eval y (potentialPolynomial ell (fun _ => 0)) ≤ Bval := by
        rw [eval_deformedPolynomial] at hdeform_le
        have hterm : 0 ≤ u * (((ell + 1 : ℕ) : ℝ) * eval y F) :=
          mul_nonneg hu (mul_nonneg (by positivity) (hFn y))
        linarith
      exact hKne ⟨y, hpot_le, hycl, hynot⟩
  choose u₀ hu₀nonneg hu₀spec using hexThresh
  let u : ℝ := ∑ j : Fin m, u₀ j
  have hu_nonneg : 0 ≤ u := Finset.sum_nonneg fun j _ => hu₀nonneg j
  have hu_ge (j : Fin m) : u₀ j ≤ u :=
    Finset.single_le_sum (fun k _ => hu₀nonneg k) (Finset.mem_univ j)
  have hexMin (j : Fin m) : ∃ y ∈ closure (U j),
      IsMinOn (fun x => eval x (deformedPolynomial ell (fun _ => 0) u F)) (closure (U j)) y := by
    obtain ⟨z₀, hz₀⟩ := hNonempty j
    exact exists_isMinOn_eval_deformedPolynomial_on_closed ell hell he (fun _ => 0)
      (fun _ => le_rfl) F hFn u hu_nonneg isClosed_closure
      ⟨z₀.1, subset_closure (hAU j ⟨z₀, hz₀, rfl⟩)⟩
  choose y hycl hymin using hexMin
  have hyU (j : Fin m) : y j ∈ U j := hu₀spec j u (hu_ge j) (y j) (hycl j) (hymin j)
  have hyInj : Function.Injective y := by
    intro j k hjk
    by_contra hne
    exact Set.disjoint_left.mp (hUdisj hne) (hyU j) (hjk ▸ hyU k)
  have hyCrit (j : Fin m) (i : Fin n) :
      aeval (y j) (criticalLower ell (fun _ => 0) u F i) = y j i ^ ell := by
    have hnhds : closure (U j) ∈ nhds (y j) :=
      Filter.mem_of_superset ((hUopen j).mem_nhds (hyU j)) subset_closure
    exact aeval_criticalLower_eq_pow_of_isLocalMin_eval_deformedPolynomial ell (fun _ => 0) u F
      ((hymin j).isLocalMin hnhds) i
  let S : Finset (Fin n → ℝ) := Finset.univ.image y
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hyInj, Finset.card_univ, Fintype.card_fin]
  have hSzeros : ∀ x ∈ S, ∀ i, aeval x (criticalLower ell (fun _ => 0) u F i) = x i ^ ell := by
    intro x hx i
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hyCrit j i
  have hbound := card_commonZeros_purePower_le hell (criticalLower ell (fun _ => 0) u F)
    (criticalLower_degree ell hell (fun _ => 0) u F hF) S hSzeros
  omega

/-- The common real zero set of any finite family of polynomials of total degree at most `d` in `n`
variables contains at most `(2 * d + 1) ^ n` pairwise disjoint nonempty relatively clopen subsets.
-/
theorem card_clopen_commonZeroSet_le {n d m : ℕ} {ι : Type*} (I : Finset ι)
    (Q : ι → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i ∈ I, (Q i).totalDegree ≤ d)
    (C : Fin m → Set (commonRealZeroSet I Q))
    (hClopen : ∀ j, IsClopen (C j)) (hNonempty : ∀ j, (C j).Nonempty)
    (hDisj : Pairwise fun j k => Disjoint (C j) (C k)) :
    m ≤ (2 * d + 1) ^ n := by
  classical
  let F : MvPolynomial (Fin n) ℝ := ∑ i ∈ I, (Q i) ^ 2
  have hFeval (x : Fin n → ℝ) : eval x F = ∑ i ∈ I, (eval x (Q i)) ^ 2 := by
    simp only [F, map_sum, map_pow]
  have hFn (x : Fin n → ℝ) : 0 ≤ eval x F := by
    rw [hFeval]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hFdeg : F.totalDegree ≤ 2 * d + 1 := by
    have hle : F.totalDegree ≤ 2 * d := totalDegree_finsetSum_le fun i hi =>
      (totalDegree_pow (Q i) 2).trans (Nat.mul_le_mul_left 2 (hdeg i hi))
    omega
  have hzero_iff (x : Fin n → ℝ) : eval x F = 0 ↔ ∀ i ∈ I, eval x (Q i) = 0 := by
    rw [hFeval, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    constructor
    · intro h i hi
      exact sq_eq_zero_iff.mp (h i hi)
    · intro h i hi
      rw [h i hi, sq, mul_zero]
  let e : commonRealZeroSet I Q ≃ₜ realZeroSet F :=
    { toFun := fun z => ⟨z.1, (hzero_iff z.1).mpr z.2⟩
      invFun := fun z => ⟨z.1, (hzero_iff z.1).mp z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let C' (j : Fin m) : Set (realZeroSet F) := e '' C j
  refine card_clopen_zeroSet_le (ell := 2 * d + 1) (by omega) ⟨d + 1, by omega⟩ F hFdeg hFn C'
    (fun j => ?_) (fun j => (hNonempty j).image e) (fun j k hjk => ?_)
  · exact ⟨e.isClosedMap _ (hClopen j).isClosed, e.isOpenMap _ (hClopen j).isOpen⟩
  · exact Set.disjoint_image_of_injective e.injective (hDisj hjk)

/-- If the common real zero set of a finite family of polynomials of total degree at most `d` in `n`
variables is locally connected, then it has finitely many connected components, at most
`(2 * d + 1) ^ n`. -/
theorem finite_and_card_connectedComponents_commonZeroSet_le {n d : ℕ} {ι : Type*} (I : Finset ι)
    (Q : ι → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i ∈ I, (Q i).totalDegree ≤ d)
    [LocallyConnectedSpace (commonRealZeroSet I Q)] :
    Finite (ConnectedComponents (commonRealZeroSet I Q)) ∧
      Nat.card (ConnectedComponents (commonRealZeroSet I Q)) ≤
        (2 * d + 1) ^ n := by
  classical
  let Z := commonRealZeroSet I Q
  have hfin_bound : ∀ (m : ℕ) (f : Fin m → ConnectedComponents Z),
      Function.Injective f → m ≤ (2 * d + 1) ^ n := by
    intro m f hf
    let C (j : Fin m) : Set Z := ConnectedComponents.mk ⁻¹' {f j}
    have hClopen (j : Fin m) : IsClopen (C j) := by
      obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (f j)
      have hEq : C j = connectedComponent z := by
        ext w
        simp only [C, Set.mem_preimage, Set.mem_singleton_iff, ← hz,
          ConnectedComponents.coe_eq_coe]
        exact ⟨fun h => h.symm ▸ mem_connectedComponent,
          fun h => (connectedComponent_eq h).symm⟩
      rw [hEq]
      exact isClopen_connectedComponent
    have hNonempty (j : Fin m) : (C j).Nonempty := by
      obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (f j)
      exact ⟨z, hz⟩
    have hDisj : Pairwise fun j k => Disjoint (C j) (C k) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro z hzj hzk
      exact hjk (hf (hzj.symm.trans hzk))
    exact card_clopen_commonZeroSet_le I Q hdeg C hClopen hNonempty hDisj
  have hFin : Finite (ConnectedComponents Z) := by
    by_contra hInf
    have : Infinite (ConnectedComponents Z) := not_finite_iff_infinite.mp hInf
    let emb := Infinite.natEmbedding (ConnectedComponents Z)
    have hbad := hfin_bound ((2 * d + 1) ^ n + 1)
      (fun j : Fin ((2 * d + 1) ^ n + 1) => emb j.1)
      (fun a b hab => Fin.ext (emb.injective hab))
    omega
  refine ⟨hFin, ?_⟩
  have : Fintype (ConnectedComponents Z) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact hfin_bound (Fintype.card (ConnectedComponents Z))
    (Fintype.equivFin (ConnectedComponents Z)).symm
    (Fintype.equivFin (ConnectedComponents Z)).symm.injective

end Cslib.Circuits.Arithmetic
