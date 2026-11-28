/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.Data.Code.Sudan
public import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local list-decoding of multivariate low-degree polynomials over finite fields

This module develops combinatorial and local list-decoding theory for Reed–Muller codes
(`Cslib.Code.reedMuller`) of multivariate low-degree polynomials over finite fields.

1. **Reed–Muller parameters and list-size bounds**: exact dimension and cardinality
   `C(d + n, n)` and `q ^ C(d + n, n)` of `reedMuller F n d` for `1 ≤ n` and `d < q`;
   inclusion-exclusion and `q`-ary Johnson list-size bounds; combinatorial `IsListDecodable`
   guarantees for Reed–Muller codes; the `O(1 / ε ^ 2)` bound for affine-linear polynomials;
   and an exponential `q ^ (n - 1)` list-size lower bound at the `d / q` agreement threshold.
2. **Restrictions to affine lines, affine planes, and quadratic curves**: restriction of
   multivariate polynomials to 2D affine planes (`restrictAffinePlane`) and quadratic curves
   (`restrictQuadCurve`), compatibility with `MvPolynomial.restrictAffineLine`, exact
   Cramer's-rule pairwise independence (`twoPointLinearEquiv`), and Chebyshev agreement
   concentration along pairwise-independent plane samples (`planeSamples_agreement_chebyshev`,
   specializing to lines in random planes and quadratic curves through a target point).
3. **Univariate list-decoding consistency checks and local curve recovery**: integration with
   `Cslib.Code.sudan` along lines and quadratic curves, plane-line consistency checking
   (`plane_line_consistency_eq`), anchor-point collision bounds (`card_anchor_collisions_le`),
   local quadratic-curve list-decoding error/agreement bounds (`local_quadCurve_list_decoding`),
   and a converse showing unique self-correction is impossible at agreement `1 / 2`.
4. **Coordinate-extension reconstruction and random affine subspace concentration**: linear
   two-point slope recovery over arbitrary finite fields, last-variable slice restriction
   (`polyLastVarRestrict`), the slice-difference degree drop (`slice_diff_totalDegree_drop`),
   Lagrange slice interpolation (`interpolateLastVar`) with exact formal recovery and
   deterministic extension completeness, rank-incrementing agreement bounds, exact counting
   of full-row-rank matrices (`not_full_row_rank_prob_le`), random nonsingular affine-transform
   agreement preservation (`random_nonsingular_transform_agreement_bound`), union bounds below
   `2 / 3`, and uniform `O(1 / δ₀ ^ 2)` recursive list-size bounds.
5. **Semi-random noise uniqueness** and **concrete finite-field non-vacuity and sharpness
   witnesses** over `ZMod 3`, `ZMod 4`, `ZMod 5`, and `ZMod 7`.

## Main definitions

* `Cslib.Code.monomialsLe`: the finite set of exponent vectors of weight at most `d`.
* `Cslib.Code.mvPolyAgreeCount`: agreement count between a multivariate polynomial and an oracle.
* `Cslib.Code.restrictAffinePlane`, `Cslib.Code.restrictQuadCurve`: restriction of a multivariate
  polynomial to an affine plane or quadratic curve.
* `Cslib.Code.twoPointLinearEquiv`: Cramer's-rule bijection establishing pairwise independence.
* `Cslib.Code.joinVec`, `Cslib.Code.twoPointSlopeSolve`: prefix-suffix concatenation and linear
  two-point slope recovery.
* `Cslib.Code.polyLastVarRestrict`, `Cslib.Code.liftCastSucc`, `Cslib.Code.interpolateLastVar`:
  last-variable specialization, lifting, and Lagrange slice interpolation.
* `Cslib.Code.evalFieldAffine`: affine map `x ↦ R' x + b'` over a commutative ring.
* `Cslib.Code.semiRandomFunc`: oracle agreeing with a target function on a set and taking
  specified noise values outside it.

## Main results

* `Cslib.Code.finrank_reedMuller`, `Cslib.Code.card_reedMuller`: exact dimension and cardinality
  of Reed–Muller codes for `1 ≤ n` and `d < |F|`.
* `Cslib.Code.incExc_list_bound`, `Cslib.Code.qary_johnson_list_bound`,
  `Cslib.Code.reedMuller_list_bounds`, `Cslib.Code.isListDecodable_reedMuller`,
  `Cslib.Code.linear_poly_list_bound`: combinatorial list-size bounds for general and
  Reed–Muller codes.
* `Cslib.Code.reedMuller_exponential_list_at_threshold`: exponential list blowup at `d / q`.
* `Cslib.Code.restrictAffineLine_restrictAffinePlane`,
  `Cslib.Code.planeSamples_agreement_chebyshev`,
  `Cslib.Code.quadCurve_agreement_chebyshev`: plane-line compatibility and concentration bounds.
* `Cslib.Code.restrictAffineLine_mem_sudan_of_agree`, `Cslib.Code.plane_line_consistency_eq`,
  `Cslib.Code.card_anchor_collisions_le`, `Cslib.Code.local_quadCurve_list_decoding`,
  `Cslib.Code.unique_self_correction_impossible_at_half`: univariate list-decoding consistency
  checks, local quadratic-curve list-decoding bounds, and the `1 / 2`-agreement ambiguity converse.
* `Cslib.Code.linear_good_suffix_markov`, `Cslib.Code.linear_two_point_slope_solver`,
  `Cslib.Code.slice_diff_totalDegree_drop`, `Cslib.Code.interpolateLastVar_eq_self`,
  `Cslib.Code.extend_deterministic_completeness`, `Cslib.Code.rank_increment_step_agree_bound`:
  coordinate-extension reconstruction primitives.
* `Cslib.Code.affine_subspace_agreement_chebyshev`, `Cslib.Code.not_full_row_rank_prob_le`,
  `Cslib.Code.random_nonsingular_transform_agreement_bound`,
  `Cslib.Code.bad_transform_union_bound_lt_two_thirds`,
  `Cslib.Code.recursive_list_decoding_recurrence_and_list_bound`: random nonsingular subspace
  agreement preservation and recursive list-decoding bounds.
* `Cslib.Code.semi_random_noise_uniqueness`: high-probability uniqueness under uniform outside
  noise.
-/

public section

namespace Cslib.Code

open Finset MvPolynomial
open scoped BigOperators

/-! ## 1. Monomials of bounded total degree and Reed–Muller code parameters -/

section ReedMullerParams

/-- Append exponent `k` at the last coordinate `Fin.last n` of `β : Fin n →₀ ℕ`. -/
private noncomputable def snocFinsupp {n : ℕ} (β : Fin n →₀ ℕ) (k : ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc (fun j => β j) k)

/-- Drop the last coordinate `Fin.last n` of `α : Fin (n + 1) →₀ ℕ`. -/
private noncomputable def initFinsupp {n : ℕ} (α : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => α j.castSucc)

private theorem snocFinsupp_castSucc {n : ℕ} (β : Fin n →₀ ℕ) (k : ℕ) (j : Fin n) :
    snocFinsupp β k j.castSucc = β j := by
  simp [snocFinsupp]

private theorem snocFinsupp_last {n : ℕ} (β : Fin n →₀ ℕ) (k : ℕ) :
    snocFinsupp β k (Fin.last n) = k := by
  simp [snocFinsupp]

private theorem initFinsupp_apply {n : ℕ} (α : Fin (n + 1) →₀ ℕ) (j : Fin n) :
    initFinsupp α j = α j.castSucc := by
  simp [initFinsupp]

private theorem initFinsupp_snocFinsupp {n : ℕ} (β : Fin n →₀ ℕ) (k : ℕ) :
    initFinsupp (snocFinsupp β k) = β := by
  ext j
  simp [initFinsupp_apply, snocFinsupp_castSucc]

private theorem snocFinsupp_initFinsupp {n : ℕ} (α : Fin (n + 1) →₀ ℕ) :
    snocFinsupp (initFinsupp α) (α (Fin.last n)) = α := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocFinsupp_last]
  · intro j
    simp [snocFinsupp_castSucc, initFinsupp_apply]

private theorem sum_snocFinsupp {n : ℕ} (β : Fin n →₀ ℕ) (k : ℕ) :
    (∑ i : Fin (n + 1), snocFinsupp β k i) = (∑ j : Fin n, β j) + k := by
  rw [Fin.sum_univ_castSucc]
  simp [snocFinsupp_castSucc, snocFinsupp_last]

private theorem finsupp_sum_eq_univ_sum {n : ℕ} (α : Fin n →₀ ℕ) :
    α.sum (fun _ e => e) = ∑ i : Fin n, α i :=
  Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)

/-- Finite set of all `n`-variable exponent vectors `α : Fin n →₀ ℕ` of total weight at most `d`.
-/
noncomputable def monomialsLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Finset.univ : Finset (Fin n → Fin (d + 1))).image
      (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).val))).filter
    fun α => (∑ i : Fin n, α i) ≤ d

/-- An exponent vector lies in `monomialsLe n d` iff its coordinate sum is at most `d`. -/
@[simp]
theorem mem_monomialsLe {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monomialsLe n d ↔ (∑ i : Fin n, α i) ≤ d := by
  simp only [monomialsLe, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  intro hle
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans hle)⟩, ?_⟩
  ext i
  simp

private theorem sum_choose_add (n : ℕ) :
    ∀ d : ℕ, ∑ k ∈ range (d + 1), (k + n).choose n = (d + (n + 1)).choose (n + 1)
  | 0 => by simp
  | d + 1 => by
    rw [sum_range_succ, sum_choose_add n d, show d + 1 + (n + 1) = (d + (n + 1)) + 1 by omega,
      Nat.choose_succ_succ, show d + 1 + n = d + (n + 1) by omega, add_comm]

/-- **Stars-and-bars count**: there are exactly `Nat.choose (d + n) n` monomials of total degree
at most `d` in `n` variables. -/
theorem card_monomialsLe (n d : ℕ) : #(monomialsLe n d) = (d + n).choose n := by
  induction n generalizing d with
  | zero =>
    have h0 : monomialsLe 0 d = {0} := by
      ext α
      simp only [mem_monomialsLe, Finset.univ_eq_empty, sum_empty, Nat.zero_le, mem_singleton,
        true_iff]
      ext i
      exact Fin.elim0 i
    rw [h0, card_singleton]
    simp
  | succ n ih =>
    have hfib : #(monomialsLe (n + 1) d) =
        ∑ k ∈ range (d + 1), #(monomialsLe n (d - k)) := by
      rw [← card_sigma]
      refine card_bij (fun α _ => ⟨α (Fin.last n), initFinsupp α⟩) ?_ ?_ ?_
      · intro α hα
        rw [mem_monomialsLe, Fin.sum_univ_castSucc] at hα
        simp only [mem_sigma, mem_range, mem_monomialsLe, initFinsupp_apply]
        exact ⟨by omega, by omega⟩
      · intro α₁ _ α₂ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rw [← snocFinsupp_initFinsupp α₁, ← snocFinsupp_initFinsupp α₂, heq.1, heq.2]
      · rintro ⟨k, β⟩ hkb
        simp only [mem_sigma, mem_range, mem_monomialsLe] at hkb
        rcases hkb with ⟨hk, hβ⟩
        refine ⟨snocFinsupp β k, mem_monomialsLe.mpr ?_, ?_⟩
        · rw [sum_snocFinsupp]
          omega
        · exact Sigma.ext (snocFinsupp_last β k) (heq_of_eq (initFinsupp_snocFinsupp β k))
    rw [hfib]
    simp_rw [ih]
    have hrev : ∑ k ∈ range (d + 1), ((d - k) + n).choose n =
        ∑ j ∈ range (d + 1), (j + n).choose n := by
      refine Finset.sum_bij (fun k _ => d - k)
        (fun k hk => mem_range.mpr (by have := mem_range.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have := mem_range.mp hk₁
          have := mem_range.mp hk₂
          omega)
        (fun j hj => ⟨d - j, mem_range.mpr (by have := mem_range.mp hj; omega),
          by have := mem_range.mp hj; omega⟩)
        (fun _ _ => rfl)
    rw [hrev, sum_choose_add]

/-- Linear equivalence between polynomials of total degree at most `d` in `n` variables and
coefficient vectors indexed by `monomialsLe n d`. -/
noncomputable def restrictTotalDegreeEquiv (F : Type*) [Field F] (n d : ℕ) :
    restrictTotalDegree (Fin n) F d ≃ₗ[F] (monomialsLe n d → F) where
  toFun P α := P.1.coeff α.1
  map_add' P Q := funext fun α => by
    change (P.1 + Q.1).coeff α.1 = P.1.coeff α.1 + Q.1.coeff α.1
    simp [AddMonoidAlgebra.coeff_add]
  map_smul' _ _ := funext fun _ => MvPolynomial.coeff_smul _ _ _
  invFun c :=
    ⟨∑ α ∈ (monomialsLe n d).attach, MvPolynomial.monomial α.1 (c α), by
      rw [mem_restrictTotalDegree]
      refine MvPolynomial.totalDegree_finsetSum_le fun α _ => ?_
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      change (α.1.sum fun _ e => e) ≤ d
      rw [finsupp_sum_eq_univ_sum]
      exact mem_monomialsLe.mp α.2⟩
  left_inv P := by
    apply Subtype.ext
    ext α
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ monomialsLe n d
    · rw [Finset.sum_eq_single ⟨α, hα⟩]
      · simp
      · intro β _ hne
        exact ite_eq_right fun heq => hne (Subtype.ext heq)
      · intro hnot
        exact absurd (mem_attach _ _) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne0
        have hsupp : α ∈ P.1.support := MvPolynomial.mem_support_iff.mpr hne0
        have hle : α.sum (fun _ e => e) ≤ d :=
          (MvPolynomial.le_totalDegree hsupp).trans ((mem_restrictTotalDegree _ _ _).mp P.2)
        rw [finsupp_sum_eq_univ_sum] at hle
        exact hα (mem_monomialsLe.mpr hle)
      · intro β _
        exact ite_eq_right fun (heq : β.1 = α) => hα (heq ▸ β.2)
  right_inv c := by
    funext α
    dsimp only
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne
      exact ite_eq_right fun heq => hne (Subtype.ext heq)
    · intro hnot
      exact absurd (mem_attach _ _) hnot

/-- Exact vector-space dimension of polynomials of total degree at most `d` in `n` variables. -/
theorem finrank_restrictTotalDegree (F : Type*) [Field F] (n d : ℕ) :
    Module.finrank F (restrictTotalDegree (Fin n) F d) = (d + n).choose n := by
  rw [(restrictTotalDegreeEquiv F n d).finrank_eq, Module.finrank_fintype_fun_eq_card F,
    Fintype.card_coe, card_monomialsLe]

/-- Number of inputs `x : Fin n → F` where `P` agrees with an oracle `f`. -/
@[expose] noncomputable def mvPolyAgreeCount {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) (f : (Fin n → F) → F) : ℕ :=
  #{x : Fin n → F | MvPolynomial.eval x P = f x}

/-- Agreement count plus Hamming distance equals the domain size `|F| ^ n`. -/
theorem mvPolyAgreeCount_add_hammingDist {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) (f : (Fin n → F) → F) :
    mvPolyAgreeCount P f + hammingDist (fun x => MvPolynomial.eval x P) f =
      Fintype.card F ^ n := by
  simpa only [mvPolyAgreeCount, Fintype.card_fun, Fintype.card_fin] using
    card_filter_eq_add_hammingDist (fun x => MvPolynomial.eval x P) f

/-- Two distinct `n`-variable polynomials (`1 ≤ n`) of total degree at most `d` over a finite
field agree on at most `d * |F| ^ (n - 1)` inputs. -/
theorem mvPoly_agree_le_deg_mul_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) {P Q : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (hne : P ≠ Q) :
    #{x : Fin n → F | MvPolynomial.eval x P = MvPolynomial.eval x Q} ≤
      d * Fintype.card F ^ (n - 1) := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).totalDegree ≤ d := by
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add P (-Q)).trans
      (max_le hP (by simpa only [MvPolynomial.totalDegree_neg] using hQ))
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hsub_ne hdeg
  have hfilt : #{x : Fin n → F | MvPolynomial.eval x P = MvPolynomial.eval x Q} =
      #{x : Fin n → F | MvPolynomial.eval x (P - Q) = 0} := by
    congr 1
    ext x
    simp [sub_eq_zero]
  rw [hfilt]
  have hpow : Fintype.card F ^ n = Fintype.card F ^ (n - 1) * Fintype.card F := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow, ← Nat.mul_assoc] at hsz
  exact Nat.le_of_mul_le_mul_right hsz Fintype.card_pos

/-- Evaluation on `Fin n → F` is injective on polynomials of total degree at most `d` whenever
`1 ≤ n` and `d < |F|`. -/
theorem eval_injective_of_totalDegree_lt {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hn : 1 ≤ n) (hdq : d < Fintype.card F) :
    Function.Injective (fun P : restrictTotalDegree (Fin n) F d =>
      fun x : Fin n → F => MvPolynomial.eval x P.1) := by
  classical
  intro P Q hPQ
  by_contra hne
  have hne1 : P.1 ≠ Q.1 := fun h => hne (Subtype.ext h)
  have hag := mvPoly_agree_le_deg_mul_pow hn ((mem_restrictTotalDegree _ _ _).mp P.2)
    ((mem_restrictTotalDegree _ _ _).mp Q.2) hne1
  have hall : #{x : Fin n → F | MvPolynomial.eval x P.1 = MvPolynomial.eval x Q.1} =
      Fintype.card F ^ n := by
    rw [Finset.filter_true_of_mem (fun x _ => congrFun hPQ x), card_univ, Fintype.card_fun,
      Fintype.card_fin]
  rw [hall] at hag
  have hpow : Fintype.card F ^ n = Fintype.card F * Fintype.card F ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow] at hag
  have hlt : d * Fintype.card F ^ (n - 1) < Fintype.card F * Fintype.card F ^ (n - 1) :=
    (Nat.mul_lt_mul_right (pow_pos Fintype.card_pos (n - 1))).mpr hdq
  omega

/-- **Dimension of Reed–Muller codes**: for `1 ≤ n` and `d < |F|`, `reedMuller F n d` has
vector-space dimension `Nat.choose (d + n) n`. -/
theorem finrank_reedMuller {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hn : 1 ≤ n) (hdq : d < Fintype.card F) :
    Module.finrank F (reedMuller F n d) = (d + n).choose n := by
  have hinj :
      Function.Injective ((evalₗ F (Fin n)).domRestrict (restrictTotalDegree (Fin n) F d)) :=
    eval_injective_of_totalDegree_lt hn hdq
  rw [reedMuller, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj,
    finrank_restrictTotalDegree]

/-- **Cardinality of Reed–Muller codes**: for `1 ≤ n` and `d < |F|`, `reedMuller F n d` has
exactly `|F| ^ Nat.choose (d + n) n` codewords. -/
theorem card_reedMuller {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hn : 1 ≤ n) (hdq : d < Fintype.card F) :
    Nat.card (reedMuller F n d) = Fintype.card F ^ (d + n).choose n := by
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), finrank_reedMuller hn hdq]

end ReedMullerParams

/-! ## 2. Inclusion-exclusion and `q`-ary Johnson list-size bounds -/

section ListSizeBounds

private theorem two_mul_le_two_add_mul_pred (k : ℕ) : 2 * k ≤ 2 + k * (k - 1) := by
  rcases k with _ | _ | k
  · omega
  · omega
  · simp only [Nat.add_sub_cancel]
    nlinarith

private theorem sum_coord_ordered_pairs_agree {ι : Type*} [Fintype ι] {m : ℕ}
    {α : Type*} [DecidableEq α] (C : Fin m → ι → α) (R : ι → α) :
    (∑ i : ι,
      let k := #{j : Fin m | C j i = R i}
      k * (k - 1)) =
    ∑ j₁ : Fin m, ∑ j₂ ∈ univ.erase j₁, #{i : ι | C j₁ i = R i ∧ C j₂ i = R i} := by
  have hper_i : ∀ i : ι,
      (let k := #{j : Fin m | C j i = R i}; k * (k - 1)) =
      ∑ j₁ : Fin m, ∑ j₂ ∈ univ.erase j₁,
        if C j₁ i = R i ∧ C j₂ i = R i then 1 else 0 := by
    intro i
    set S := univ.filter (fun j : Fin m => C j i = R i)
    have h1 : ∑ j₁ : Fin m, ∑ j₂ ∈ univ.erase j₁,
        (if C j₁ i = R i ∧ C j₂ i = R i then (1 : ℕ) else 0) =
        ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, 1 := by
      rw [← sum_subset (subset_univ S)]
      · refine sum_congr rfl fun j₁ hj₁ => ?_
        have hj₁R : C j₁ i = R i := (mem_filter.mp hj₁).2
        simp_rw [hj₁R, true_and]
        rw [← sum_filter]
        congr 1
        ext j₂
        simp [S, mem_erase, mem_filter]
      · intro j₁ _ hj₁not
        have hj₁ne : C j₁ i ≠ R i := fun h => hj₁not (mem_filter.mpr ⟨mem_univ j₁, h⟩)
        refine sum_eq_zero fun j₂ _ => ?_
        simp [hj₁ne]
    rw [h1]
    have h2 : ∀ j₁ ∈ S, (∑ _j₂ ∈ S.erase j₁, (1 : ℕ)) = #S - 1 := by
      intro j₁ hj₁
      simp [card_erase_of_mem hj₁]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  simp_rw [hper_i]
  rw [sum_comm]
  refine sum_congr rfl fun j₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j₂ _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]

/-- Quadratic polynomial `(γ / 2) * y ^ 2 - (δ + γ / 2) * y + 1` arising in inclusion-exclusion
list-size bounds. -/
@[expose] noncomputable def incExcQuadPoly (γ δ y : ℝ) : ℝ :=
  (γ / 2) * y ^ 2 - (δ + γ / 2) * y + 1

private theorem incExcQuadPoly_nonneg_of_prefix {ι : Type*} [Fintype ι] {D m : ℕ}
    {α : Type*} [DecidableEq α] (hN : 1 ≤ Fintype.card ι) (hDN : D ≤ Fintype.card ι)
    (C : Fin m → ι → α) (R : ι → α) {δ : ℝ}
    (hPair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → D ≤ hammingDist (C j₁) (C j₂))
    (hAgree : ∀ j : Fin m, δ * (Fintype.card ι : ℝ) ≤ (#{i : ι | C j i = R i} : ℝ))
    {m' : ℕ} (hm' : m' ≤ m) :
    0 ≤ incExcQuadPoly (((Fintype.card ι - D : ℕ) : ℝ) / (Fintype.card ι : ℝ)) δ (m' : ℝ) := by
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let emb : Fin m' → Fin m := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm'⟩
  have hemb_inj : Function.Injective emb := fun _ _ h => Fin.ext (Fin.mk.inj h)
  let C' : Fin m' → ι → α := fun j => C (emb j)
  let k : ι → ℕ := fun i => #{j : Fin m' | C' j i = R i}
  have hsum_k : ((∑ i : ι, k i : ℕ) : ℝ) = ∑ j : Fin m', (#{i : ι | C' j i = R i} : ℝ) := by
    have hnat : (∑ i : ι, k i) = ∑ j : Fin m', #{i : ι | C' j i = R i} := by
      dsimp only [k]
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    exact_mod_cast hnat
  have hlow_r : (m' : ℝ) * (δ * (N : ℝ)) ≤ ((∑ i : ι, k i : ℕ) : ℝ) := by
    rw [hsum_k]
    calc
      (m' : ℝ) * (δ * (N : ℝ)) = ∑ _j : Fin m', δ * (N : ℝ) := by simp
      _ ≤ ∑ j : Fin m', (#{i : ι | C' j i = R i} : ℝ) :=
          sum_le_sum fun j _ => hAgree (emb j)
  have hpairs_nat : (∑ i : ι, k i * (k i - 1)) ≤ m' * (m' - 1) * (N - D) := by
    rw [sum_coord_ordered_pairs_agree]
    have hle_per : ∀ j₁ : Fin m', ∀ j₂ ∈ univ.erase j₁,
        #{i : ι | C' j₁ i = R i ∧ C' j₂ i = R i} ≤ N - D := by
      intro j₁ j₂ hj₂
      have hne : emb j₁ ≠ emb j₂ := fun h => (ne_of_mem_erase hj₂) (hemb_inj h).symm
      have hd := hPair (emb j₁) (emb j₂) hne
      have hsum := card_filter_eq_add_hammingDist (C (emb j₁)) (C (emb j₂))
      have hag : #{i : ι | C (emb j₁) i = C (emb j₂) i} ≤ N - D := by omega
      refine (card_le_card ?_).trans hag
      intro i hi
      rcases (mem_filter.mp hi).2 with ⟨h1, h2⟩
      exact mem_filter.mpr ⟨mem_univ i, h1.trans h2.symm⟩
    calc
      (∑ j₁ : Fin m', ∑ j₂ ∈ univ.erase j₁, #{i : ι | C' j₁ i = R i ∧ C' j₂ i = R i})
        ≤ ∑ j₁ : Fin m', ∑ _j₂ ∈ univ.erase j₁, (N - D) :=
          sum_le_sum fun j₁ _ => sum_le_sum (hle_per j₁)
      _ = m' * (m' - 1) * (N - D) := by
          have herase : ∀ j₁ : Fin m',
              (∑ _j₂ ∈ univ.erase j₁, (N - D)) = (m' - 1) * (N - D) := by
            intro j₁
            simp [card_erase_of_mem (mem_univ j₁)]
          rw [sum_congr rfl fun j₁ _ => herase j₁]
          simp [Nat.mul_assoc]
  have hpt_nat : 2 * (∑ i : ι, k i) ≤ 2 * N + ∑ i : ι, k i * (k i - 1) := by
    have h := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => two_mul_le_two_add_mul_pred (k i)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, Nat.mul_comm N 2] at h
    exact h
  have hcomb_nat : 2 * (∑ i : ι, k i) ≤ 2 * N + m' * (m' - 1) * (N - D) :=
    le_trans hpt_nat (Nat.add_le_add_left hpairs_nat (2 * N))
  have hcomb_r : (2 : ℝ) * ((∑ i : ι, k i : ℕ) : ℝ) ≤
      (2 : ℝ) * (N : ℝ) + ((m' * (m' - 1) : ℕ) : ℝ) * ((N - D : ℕ) : ℝ) := by
    exact_mod_cast hcomb_nat
  have hm'_sub : ((m' * (m' - 1) : ℕ) : ℝ) = (m' : ℝ) * ((m' : ℝ) - 1) := by
    rcases m' with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [hm'_sub] at hcomb_r
  have hmulN :
      0 ≤ (2 : ℝ) * (N : ℝ) * incExcQuadPoly (((N - D : ℕ) : ℝ) / (N : ℝ)) δ (m' : ℝ) := by
    unfold incExcQuadPoly
    have hsimp :
        (2 : ℝ) * (N : ℝ) *
          (((((N - D : ℕ) : ℝ) / (N : ℝ)) / 2) * (m' : ℝ) ^ 2 -
            (δ + (((N - D : ℕ) : ℝ) / (N : ℝ)) / 2) * (m' : ℝ) + 1) =
        (2 : ℝ) * (N : ℝ) + (m' : ℝ) * ((m' : ℝ) - 1) * ((N - D : ℕ) : ℝ) -
          (2 : ℝ) * ((m' : ℝ) * (δ * (N : ℝ))) := by
      field_simp [ne_of_gt hNpos]
      ring
    rw [hsimp]
    linarith
  nlinarith

/-- **Inclusion-exclusion quadratic list-size bound**: let `γ = (N - D) / N` where `N = |ι| ≥ 1`
and `D ≤ N`. If `m` distinct codewords `C : Fin m → ι → α` of pairwise Hamming distance at least
`D` each agree with `R` on at least `δ * N` coordinates (`δ > 0`), then:
1. Whenever strict root-gap inequality `√(2 + γ / 4) * √γ - γ / 2 < δ` holds,
   `m < 2 / (δ + γ / 2)`.
2. Even at the weak boundary `√(2 + γ / 4) * √γ - γ / 2 ≤ δ`, `m < 2 / (δ + γ / 2) + 1`. -/
theorem incExc_list_bound {ι : Type*} [Fintype ι] {D m : ℕ} {α : Type*} [DecidableEq α]
    (hN : 1 ≤ Fintype.card ι) (hDN : D ≤ Fintype.card ι)
    (C : Fin m → ι → α) (hInj : Function.Injective C)
    (R : ι → α) {δ : ℝ} (hδ : 0 < δ)
    (hPair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → D ≤ hammingDist (C j₁) (C j₂))
    (hAgree : ∀ j : Fin m, δ * (Fintype.card ι : ℝ) ≤ (#{i : ι | C j i = R i} : ℝ)) :
    let γ : ℝ := ((Fintype.card ι - D : ℕ) : ℝ) / (Fintype.card ι : ℝ)
    (Real.sqrt (2 + γ / 4) * Real.sqrt γ - γ / 2 < δ → (m : ℝ) < 2 / (δ + γ / 2)) ∧
    (Real.sqrt (2 + γ / 4) * Real.sqrt γ - γ / 2 ≤ δ → (m : ℝ) < 2 / (δ + γ / 2) + 1) := by
  intro γ
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγ_nonneg : 0 ≤ γ := by dsimp only [γ]; positivity
  have hpref : ∀ m' ≤ m, 0 ≤ incExcQuadPoly γ δ (m' : ℝ) := fun m' hm' =>
    incExcQuadPoly_nonneg_of_prefix hN hDN C R hPair hAgree hm'
  by_cases hγ0 : γ = 0
  · have hm_le : (m : ℝ) ≤ 1 / δ := by
      have hg := hpref m le_rfl
      unfold incExcQuadPoly at hg
      rw [hγ0] at hg
      have h1 : δ * (m : ℝ) ≤ 1 := by linarith
      rwa [le_div_iff₀ hδ, mul_comm]
    have hlt2 : 1 / δ < 2 / (δ + γ / 2) := by
      rw [hγ0]
      simp only [zero_div, add_zero]
      exact div_lt_div_of_pos_right (by norm_num) hδ
    exact ⟨fun _ => lt_of_le_of_lt hm_le hlt2,
      fun _ => lt_trans (lt_of_le_of_lt hm_le hlt2) (by linarith)⟩
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nonneg (Ne.symm hγ0)
    set β : ℝ := γ / 2
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    have hsqrt_id : Real.sqrt (2 + γ / 4) * Real.sqrt γ = Real.sqrt (β ^ 2 + 4 * β) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      dsimp only [β]
      ring
    have hStrictFn : Real.sqrt (2 + γ / 4) * Real.sqrt γ - γ / 2 < δ → (m : ℝ) < 2 / (δ + β) := by
      intro hStrict
      rw [hsqrt_id] at hStrict
      have hβ_def : β = γ / 2 := rfl
      have hsum_gt : Real.sqrt (β ^ 2 + 4 * β) < δ + β := by linarith only [hStrict, hβ_def]
      have hsq_gt : β ^ 2 + 4 * β < (δ + β) ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (β ^ 2 + 4 * β) := Real.sqrt_nonneg _
        have hsq := pow_lt_pow_left₀ hsum_gt hnn (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at hsq
      set ζ : ℝ := (β + δ) ^ 2 - 4 * β
      have hζ_def : ζ = (β + δ) ^ 2 - 4 * β := rfl
      have hζ_gt_β2 : β ^ 2 < ζ := by nlinarith only [hsq_gt, hζ_def]
      have hζ_pos : 0 < ζ := lt_trans (pow_pos hβ_pos 2) hζ_gt_β2
      have hsqrt_ζ_gt_β : β < Real.sqrt ζ := by
        rw [← Real.sqrt_sq (le_of_lt hβ_pos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg β) hζ_gt_β2
      have hsqrt_ζ_lt_sum : Real.sqrt ζ < β + δ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ β + δ)]
        exact Real.sqrt_lt_sqrt (le_of_lt hζ_pos) (by linarith only [hζ_def, hβ_pos])
      set α₁ : ℝ := (β + δ - Real.sqrt ζ) / (2 * β)
      set α₂ : ℝ := (β + δ + Real.sqrt ζ) / (2 * β)
      have hα₁_pos : 0 < α₁ := div_pos (by linarith only [hsqrt_ζ_lt_sum]) (by positivity)
      have hgap : 1 < α₂ - α₁ := by
        have hdiff : α₂ - α₁ = Real.sqrt ζ / β := by
          dsimp only [α₁, α₂]; field_simp [ne_of_gt hβ_pos]; ring
        rw [hdiff, one_lt_div hβ_pos]
        exact hsqrt_ζ_gt_β
      let m₀ : ℕ := Nat.floor α₁ + 1
      have hm₀_gt_α₁ : α₁ < (m₀ : ℝ) := by
        dsimp only [m₀]; push_cast; exact Nat.lt_floor_add_one α₁
      have hm₀_lt_α₂ : (m₀ : ℝ) < α₂ := by
        have hfl : (Nat.floor α₁ : ℝ) ≤ α₁ := Nat.floor_le (le_of_lt hα₁_pos)
        dsimp only [m₀]; push_cast; linarith only [hfl, hgap]
      have hfactor : ∀ y : ℝ, incExcQuadPoly γ δ y = β * (y - α₁) * (y - α₂) := by
        intro y
        have hsum_r : α₁ + α₂ = (δ + β) / β := by
          dsimp only [α₁, α₂]; field_simp [ne_of_gt hβ_pos]; ring
        have hmul_r : α₁ * α₂ = 1 / β := by
          dsimp only [α₁, α₂]
          have hnum : (β + δ - Real.sqrt ζ) * (β + δ + Real.sqrt ζ) = 4 * β := by
            have hd2 : (β + δ - Real.sqrt ζ) * (β + δ + Real.sqrt ζ) =
                (β + δ) ^ 2 - Real.sqrt ζ ^ 2 := by ring
            rw [hd2, Real.sq_sqrt (le_of_lt hζ_pos), hζ_def]
            ring
          calc
            (β + δ - Real.sqrt ζ) / (2 * β) * ((β + δ + Real.sqrt ζ) / (2 * β))
              = ((β + δ - Real.sqrt ζ) * (β + δ + Real.sqrt ζ)) / (4 * β ^ 2) := by ring
            _ = (4 * β) / (4 * β ^ 2) := by rw [hnum]
            _ = 1 / β := by field_simp [ne_of_gt hβ_pos]
        unfold incExcQuadPoly
        rw [← hβ_def]
        calc
          β * y ^ 2 - (δ + β) * y + 1
            = β * (y ^ 2 - ((δ + β) / β) * y + 1 / β) := by
                field_simp [ne_of_gt hβ_pos]
          _ = β * (y ^ 2 - (α₁ + α₂) * y + α₁ * α₂) := by rw [hsum_r, hmul_r]
          _ = β * (y - α₁) * (y - α₂) := by ring
      have hneg_m₀ : incExcQuadPoly γ δ (m₀ : ℝ) < 0 := by
        rw [hfactor]
        have h1 : 0 < β * ((m₀ : ℝ) - α₁) := mul_pos hβ_pos (by linarith only [hm₀_gt_α₁])
        have h2 : (m₀ : ℝ) - α₂ < 0 := by linarith only [hm₀_lt_α₂]
        exact mul_neg_of_pos_of_neg h1 h2
      have hm_lt_m₀ : m < m₀ := by
        by_contra hge
        linarith only [hpref m₀ (Nat.le_of_not_lt hge), hneg_m₀]
      have hm_le_α₁ : (m : ℝ) ≤ α₁ := by
        have hm_le_fl : m ≤ Nat.floor α₁ := Nat.lt_succ_iff.mp hm_lt_m₀
        exact le_trans (by exact_mod_cast hm_le_fl) (Nat.floor_le (le_of_lt hα₁_pos))
      have hα₁_lt : α₁ < 2 / (δ + β) := by
        dsimp only [α₁]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hmul_id : (β + δ - Real.sqrt ζ) * (δ + β) = (β + δ) ^ 2 - (β + δ) * Real.sqrt ζ := by
          ring
        rw [hmul_id]
        have hζ_lt : ζ < (β + δ) * Real.sqrt ζ := by
          have := mul_lt_mul_of_pos_right hsqrt_ζ_lt_sum (Real.sqrt_pos.mpr hζ_pos)
          rwa [Real.mul_self_sqrt (le_of_lt hζ_pos)] at this
        linarith only [hζ_lt, hζ_def]
      exact lt_of_le_of_lt hm_le_α₁ hα₁_lt
    refine ⟨hStrictFn, fun hWeak => ?_⟩
    have hβ_def : β = γ / 2 := rfl
    rcases lt_or_eq_of_le hWeak with hLt | hEq
    · exact lt_trans (hStrictFn hLt) (by linarith)
    · by_cases hD0 : D = 0
      · have hγ1 : γ = 1 := by dsimp only [γ]; rw [hD0, Nat.sub_zero, div_self (ne_of_gt hNpos)]
        have hβ_half : β = 1 / 2 := by rw [hβ_def, hγ1]
        have hδ1 : δ = 1 := by
          rw [hsqrt_id, hβ_half] at hEq
          have h94 : ((1 / 2 : ℝ) ^ 2 + 4 * (1 / 2)) = (3 / 2) ^ 2 := by norm_num
          have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 4 * (1 / 2)) = 3 / 2 := by
            rw [h94, Real.sqrt_sq (by norm_num)]
          rw [hs] at hEq
          linarith only [hEq]
        have hm_le_1 : m ≤ 1 := by
          by_contra hgt1
          have hm2 : 2 ≤ m := by omega
          let j₀ : Fin m := ⟨0, by omega⟩
          let j₁ : Fin m := ⟨1, by omega⟩
          have heq_of_ge : ∀ j : Fin m, C j = R := fun j => by
            have ha := hAgree j
            rw [hδ1, one_mul] at ha
            have haN : N ≤ #{i : ι | C j i = R i} := by exact_mod_cast ha
            have hsum := card_filter_eq_add_hammingDist (C j) R
            have hd0 : hammingDist (C j) R = 0 := by omega
            exact hammingDist_eq_zero.mp hd0
          have hj_eq : j₀ = j₁ := hInj ((heq_of_ge j₀).trans (heq_of_ge j₁).symm)
          have h01 : (0 : ℕ) = 1 := congrArg Fin.val hj_eq
          omega
        rw [hδ1, hβ_half]
        have hm_r : (m : ℝ) ≤ 1 := by exact_mod_cast hm_le_1
        linarith only [hm_r]
      · have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD0
        have hγ_lt_1 : γ < 1 := by
          dsimp only [γ]
          rw [div_lt_one hNpos]
          exact_mod_cast (show N - D < N by omega)
        have hβ_lt_half : β < 1 / 2 := by linarith only [hβ_def, hγ_lt_1]
        have hEq' : δ + β = Real.sqrt (β ^ 2 + 4 * β) := by
          rw [hsqrt_id] at hEq; linarith only [hEq, hβ_def]
        have hsq_eq : (δ + β) ^ 2 = β ^ 2 + 4 * β := by
          rw [hEq', Real.sq_sqrt (by positivity)]
        have hquad : δ ^ 2 + 2 * β * δ = 4 * β := by nlinarith only [hsq_eq]
        have hδ_lt_1 : δ < 1 := by
          by_contra hge1
          have h1 : 1 ≤ δ := not_lt.mp hge1
          nlinarith only [hquad, hβ_lt_half, hβ_pos, h1]
        have hdenom_eq : δ ^ 2 - γ = 2 * β * (1 - δ) := by
          linarith only [hquad, hβ_def]
        have hdenom_pos : 0 < δ ^ 2 - γ := by
          rw [hdenom_eq]; exact mul_pos (by positivity) (by linarith only [hδ_lt_1])
        let k : ι → ℕ := fun i => #{j : Fin m | C j i = R i}
        set S₁ : ℝ := ((∑ i : ι, k i : ℕ) : ℝ)
        have hS₁_ge : (m : ℝ) * δ * (N : ℝ) ≤ S₁ := by
          have hsum_k : S₁ = ∑ j : Fin m, (#{i : ι | C j i = R i} : ℝ) := by
            have hnat : (∑ i : ι, k i) = ∑ j : Fin m, #{i : ι | C j i = R i} := by
              dsimp only [k]
              simp_rw [card_eq_sum_ones, sum_filter]
              exact sum_comm
            dsimp only [S₁]; exact_mod_cast hnat
          rw [hsum_k]
          calc
            (m : ℝ) * δ * (N : ℝ) = ∑ _j : Fin m, δ * (N : ℝ) := by simp; ring
            _ ≤ ∑ j : Fin m, (#{i : ι | C j i = R i} : ℝ) := sum_le_sum fun j _ => hAgree j
        have hpairs_nat : (∑ i : ι, k i * (k i - 1)) ≤ m * (m - 1) * (N - D) := by
          rw [sum_coord_ordered_pairs_agree]
          have hle_per : ∀ j₁ : Fin m, ∀ j₂ ∈ univ.erase j₁,
              #{i : ι | C j₁ i = R i ∧ C j₂ i = R i} ≤ N - D := by
            intro j₁ j₂ hj₂
            have hne : j₁ ≠ j₂ := (ne_of_mem_erase hj₂).symm
            have hd := hPair j₁ j₂ hne
            have hsum := card_filter_eq_add_hammingDist (C j₁) (C j₂)
            have hag : #{i : ι | C j₁ i = C j₂ i} ≤ N - D := by omega
            refine (card_le_card ?_).trans hag
            intro i hi
            rcases (mem_filter.mp hi).2 with ⟨h1, h2⟩
            exact mem_filter.mpr ⟨mem_univ i, h1.trans h2.symm⟩
          calc
            (∑ j₁ : Fin m, ∑ j₂ ∈ univ.erase j₁, #{i : ι | C j₁ i = R i ∧ C j₂ i = R i})
              ≤ ∑ j₁ : Fin m, ∑ _j₂ ∈ univ.erase j₁, (N - D) :=
                sum_le_sum fun j₁ _ => sum_le_sum (hle_per j₁)
            _ = m * (m - 1) * (N - D) := by
                have herase : ∀ j₁ : Fin m,
                    (∑ _j₂ ∈ univ.erase j₁, (N - D)) = (m - 1) * (N - D) := by
                  intro j₁
                  simp [card_erase_of_mem (mem_univ j₁)]
                rw [sum_congr rfl fun j₁ _ => herase j₁]
                simp [Nat.mul_assoc]
        have hcs : (∑ i : ι, (k i : ℝ)) ^ 2 ≤ (N : ℝ) * ∑ i : ι, (k i : ℝ) ^ 2 := by
          simpa only [card_univ] using
            sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => (k i : ℝ))
        have hS₁_eq : (∑ i : ι, (k i : ℝ)) = S₁ := by dsimp only [S₁]; push_cast; rfl
        have hsq_nat : (∑ i : ι, k i ^ 2) = (∑ i : ι, k i * (k i - 1)) + ∑ i : ι, k i := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rcases k i with _ | n'
          · simp
          · simp only [Nat.add_sub_cancel]; ring
        have hS₂_le : (∑ i : ι, (k i : ℝ) ^ 2) ≤
            (m : ℝ) * ((m : ℝ) - 1) * (γ * (N : ℝ)) + S₁ := by
          have hcast_sq : (∑ i : ι, (k i : ℝ) ^ 2) = ((∑ i : ι, k i ^ 2 : ℕ) : ℝ) := by
            push_cast; rfl
          have hm_sub : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
            rcases m with _ | m'
            · simp
            · simp only [Nat.add_sub_cancel]; push_cast; ring
          have hγN : ((N - D : ℕ) : ℝ) = γ * (N : ℝ) := by
            change ((N - D : ℕ) : ℝ) = ((N - D : ℕ) : ℝ) / (N : ℝ) * (N : ℝ)
            field_simp [ne_of_gt hNpos]
          rw [hcast_sq, hsq_nat, Nat.cast_add]
          have hp_r : ((∑ i : ι, k i * (k i - 1) : ℕ) : ℝ) ≤
              ((m * (m - 1) : ℕ) : ℝ) * ((N - D : ℕ) : ℝ) := by
            exact_mod_cast hpairs_nat
          rw [hm_sub, hγN] at hp_r
          linarith only [hp_r]
        rw [hS₁_eq] at hcs
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · simp only [Nat.cast_zero]
          positivity
        · have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hdiv : S₁ * δ ≤ (N : ℝ) * δ + (N : ℝ) * ((m : ℝ) - 1) * γ := by
            by_cases hSN : S₁ ≤ (N : ℝ)
            · have hmul1 : S₁ * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hSN (le_of_lt hδ)
              have hnn2 : 0 ≤ (N : ℝ) * ((m : ℝ) - 1) * γ :=
                mul_nonneg (mul_nonneg (le_of_lt hNpos) (by linarith only [hm1])) hγ_nonneg
              linarith only [hmul1, hnn2]
            · have hSN_gt : 0 < S₁ - (N : ℝ) := by linarith only [hSN]
              have hcs' : S₁ ^ 2 ≤ (N : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) * (γ * (N : ℝ)) + S₁) :=
                le_trans hcs (mul_le_mul_of_nonneg_left hS₂_le (le_of_lt hNpos))
              have h1 : (S₁ - (N : ℝ)) * S₁ ≤
                  ((m : ℝ) * (N : ℝ)) * (((m : ℝ) - 1) * γ * (N : ℝ)) := by
                have hidL : (S₁ - (N : ℝ)) * S₁ = S₁ ^ 2 - S₁ * (N : ℝ) := by ring
                have hidR : (N : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) * (γ * (N : ℝ)) + S₁) =
                    ((m : ℝ) * (N : ℝ)) * (((m : ℝ) - 1) * γ * (N : ℝ)) + S₁ * (N : ℝ) := by ring
                linarith only [hcs', hidL, hidR]
              have h2 : ((m : ℝ) * (N : ℝ)) * ((S₁ - (N : ℝ)) * δ) ≤ (S₁ - (N : ℝ)) * S₁ := by
                have hmul := mul_le_mul_of_nonneg_left hS₁_ge (le_of_lt hSN_gt)
                calc
                  ((m : ℝ) * (N : ℝ)) * ((S₁ - (N : ℝ)) * δ)
                    = (S₁ - (N : ℝ)) * ((m : ℝ) * δ * (N : ℝ)) := by ring
                  _ ≤ (S₁ - (N : ℝ)) * S₁ := hmul
              have h3 := le_of_mul_le_mul_left (le_trans h2 h1) (mul_pos hm_pos_r hNpos)
              linarith only [h3, (show (S₁ - (N : ℝ)) * δ = S₁ * δ - (N : ℝ) * δ by ring),
                (show ((m : ℝ) - 1) * γ * (N : ℝ) = (N : ℝ) * ((m : ℝ) - 1) * γ by ring)]
          have hlow2 : ((m : ℝ) * δ * (N : ℝ)) * δ ≤
              (N : ℝ) * δ + (N : ℝ) * ((m : ℝ) - 1) * γ :=
            le_trans (mul_le_mul_of_nonneg_right hS₁_ge (le_of_lt hδ)) hdiv
          have h4 : (N : ℝ) * ((m : ℝ) * (δ ^ 2 - γ)) ≤ (N : ℝ) * (δ - γ) := by
            have hidL : ((m : ℝ) * δ * (N : ℝ)) * δ = (N : ℝ) * ((m : ℝ) * δ ^ 2) := by ring
            have hidR : (N : ℝ) * δ + (N : ℝ) * ((m : ℝ) - 1) * γ =
                (N : ℝ) * (δ - γ) + (N : ℝ) * ((m : ℝ) * γ) := by ring
            have hidM : (N : ℝ) * ((m : ℝ) * (δ ^ 2 - γ)) =
                (N : ℝ) * ((m : ℝ) * δ ^ 2) - (N : ℝ) * ((m : ℝ) * γ) := by ring
            linarith only [hlow2, hidL, hidR, hidM]
          have hm_cs : (m : ℝ) * (δ ^ 2 - γ) ≤ δ - γ := le_of_mul_le_mul_left h4 hNpos
          have hm_le_2_div_δ : (m : ℝ) ≤ 2 / δ := by
            rw [le_div_iff₀ hδ]
            have hid : (δ - γ) * δ = 2 * (δ ^ 2 - γ) := by
              have hγ2 : γ = 2 * β := by linarith only [hβ_def]
              rw [hγ2]
              linear_combination -hquad
            have hmulδ := mul_le_mul_of_nonneg_right hm_cs (le_of_lt hδ)
            have h5 : ((m : ℝ) * δ) * (δ ^ 2 - γ) ≤ 2 * (δ ^ 2 - γ) := by
              linarith only [hmulδ, hid,
                (show (m : ℝ) * (δ ^ 2 - γ) * δ = ((m : ℝ) * δ) * (δ ^ 2 - γ) by ring)]
            exact le_of_mul_le_mul_right h5 hdenom_pos
          have h2_lt : 2 / δ < 2 / (δ + β) + 1 := by
            have hsum_pos : 0 < δ + β := by positivity
            rw [div_lt_iff₀ hδ]
            have hrhs : (2 / (δ + β) + 1) * δ * (δ + β) = 2 * δ + δ * (δ + β) := by
              field_simp [ne_of_gt hsum_pos]
            have hgt : 2 * (δ + β) < 2 * δ + δ * (δ + β) := by
              nlinarith only [hquad, hδ_lt_1, hβ_pos]
            have hlt_mul : 2 * (δ + β) < (2 / (δ + β) + 1) * δ * (δ + β) := by
              linarith only [hrhs, hgt]
            exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hsum_pos)
          exact lt_of_le_of_lt hm_le_2_div_δ h2_lt

private theorem johnson_pointwise_cancel_id {α : Type*} [DecidableEq α] (c₁ c₂ r : α) :
    (if c₁ ≠ r ∧ c₂ ≠ r then (1 : ℤ) else 0) +
      (if c₁ ≠ r ∧ c₁ = c₂ then (1 : ℤ) else 0) + 1 =
    (if c₁ ≠ r then (1 : ℤ) else 0) +
      (if c₂ ≠ r then (1 : ℤ) else 0) +
      (if c₁ = c₂ then (1 : ℤ) else 0) := by
  by_cases h1 : c₁ = r <;> by_cases h2 : c₂ = r <;> by_cases h12 : c₁ = c₂ <;> simp_all

/-- Fundamental division-free `q`-ary Johnson inequality: over any finite alphabet `α` with
`q = |α| ≥ 2`, if `m` words `C : Fin m → ι → α` have pairwise Hamming distance at least `D`
and total distance `W = ∑ j, hammingDist (C j) R` to `R`, then
`q * W ^ 2 ≤ (q - 1) * |ι| * (2 * m * W - m * (m - 1) * D)`. -/
theorem qary_johnson_master_ineq {ι : Type*} [Fintype ι] {D m : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) (C : Fin m → ι → α) (R : ι → α)
    (hPair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → D ≤ hammingDist (C j₁) (C j₂)) :
    let q : ℝ := (Fintype.card α : ℝ)
    let W : ℝ := ∑ j : Fin m, (hammingDist (C j) R : ℝ)
    q * W ^ 2 ≤
      (q - 1) * (Fintype.card ι : ℝ) *
        (2 * (m : ℝ) * W - (m : ℝ) * ((m : ℝ) - 1) * (D : ℝ)) := by
  intro q W
  set N := Fintype.card ι
  rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hNpos
  · have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0.symm
    have hW0 : W = 0 := by
      dsimp only [W, hammingDist]
      simp [Finset.univ_eq_empty]
    rw [hW0, ← hN0]
    simp
  · have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
    have hq1_pos : (0 : ℝ) < q - 1 := by linarith
    let Ni : ι → ℝ := fun i => (#{j : Fin m | C j i ≠ R i} : ℝ)
    let S : ℝ := ∑ i : ι, (Ni i) ^ 2
    let S' : ℝ := ∑ i : ι, ∑ a ∈ univ.erase (R i), ((#{j : Fin m | C j i = a} : ℝ) ^ 2)
    have hsum_Ni : (∑ i : ι, Ni i) = W := by
      dsimp only [Ni, W, hammingDist]
      simp_rw [← Nat.cast_sum]
      congr 1
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    have hfiber_i : ∀ i : ι,
        (∑ a ∈ univ.erase (R i), (#{j : Fin m | C j i = a} : ℝ)) = Ni i := by
      intro i
      dsimp only [Ni]
      rw [← Nat.cast_sum]
      congr 1
      have hpart := card_biUnion
        (s := univ.erase (R i))
        (t := fun a => univ.filter fun j : Fin m => C j i = a)
        (fun a₁ _ a₂ _ hne => disjoint_left.mpr fun j hj₁ hj₂ =>
          hne ((mem_filter.mp hj₁).2.symm.trans (mem_filter.mp hj₂).2))
      rw [← hpart]
      congr 1
      ext j
      simp [mem_biUnion, mem_erase]
    have hS_lb : W ^ 2 ≤ (N : ℝ) * S := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := Ni)
      simpa only [card_univ, hsum_Ni, S] using hcs
    have hS'_per_i : ∀ i : ι,
        (Ni i) ^ 2 ≤ (q - 1) * ∑ a ∈ univ.erase (R i),
          ((#{j : Fin m | C j i = a} : ℝ) ^ 2) := by
      intro i
      have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase (R i))
        (f := fun a => (#{j : Fin m | C j i = a} : ℝ))
      have hcard_er : (#(univ.erase (R i)) : ℝ) = q - 1 := by
        rw [card_erase_of_mem (mem_univ (R i)), card_univ]
        have h1 : 1 ≤ Fintype.card α := by omega
        exact (Nat.cast_sub (R := ℝ) h1).trans (by dsimp only [q]; norm_num)
      rwa [hfiber_i i, hcard_er] at hcs
    have hS'_lb : W ^ 2 ≤ (q - 1) * (N : ℝ) * S' := by
      have hsum_i : S ≤ (q - 1) * S' := by
        dsimp only [S, S']
        rw [mul_sum]
        exact sum_le_sum fun i _ => hS'_per_i i
      have hmul := mul_le_mul_of_nonneg_left hsum_i (le_of_lt hN_r)
      calc
        W ^ 2 ≤ (N : ℝ) * S := hS_lb
        _ ≤ (N : ℝ) * ((q - 1) * S') := hmul
        _ = (q - 1) * (N : ℝ) * S' := by ring
    have hQuadLb : q * W ^ 2 ≤ (q - 1) * (N : ℝ) * (S + S') := by
      have h1 : (q - 1) * W ^ 2 ≤ (q - 1) * ((N : ℝ) * S) :=
        mul_le_mul_of_nonneg_left hS_lb (le_of_lt hq1_pos)
      linarith [h1, hS'_lb]
    have hS_pair : S = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        ∑ i : ι, if C j₁ i ≠ R i ∧ C j₂ i ≠ R i then (1 : ℝ) else 0 := by
      dsimp only [S, Ni]
      have hsq_i : ∀ i : ι,
          ((#{j : Fin m | C j i ≠ R i} : ℝ) ^ 2) =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m, if C j₁ i ≠ R i ∧ C j₂ i ≠ R i then (1 : ℝ) else 0 := by
        intro i
        have hc : (#{j : Fin m | C j i ≠ R i} : ℝ) =
            ∑ j : Fin m, if C j i ≠ R i then (1 : ℝ) else 0 := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [hc, sq, sum_mul]
        refine sum_congr rfl fun j₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j₂ _ => ?_
        by_cases h1 : C j₁ i ≠ R i <;> by_cases h2 : C j₂ i ≠ R i <;> simp [h1, h2]
      simp_rw [hsq_i]
      rw [sum_comm]
      refine sum_congr rfl fun j₁ _ => sum_comm
    have hS'_pair : S' = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        ∑ i : ι, if C j₁ i ≠ R i ∧ C j₁ i = C j₂ i then (1 : ℝ) else 0 := by
      dsimp only [S']
      have hsq_ia : ∀ i : ι,
          (∑ a ∈ univ.erase (R i), ((#{j : Fin m | C j i = a} : ℝ) ^ 2)) =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            if C j₁ i ≠ R i ∧ C j₁ i = C j₂ i then (1 : ℝ) else 0 := by
        intro i
        have hper_a : ∀ a : α,
            ((#{j : Fin m | C j i = a} : ℝ) ^ 2) =
            ∑ j₁ : Fin m, ∑ j₂ : Fin m, if C j₁ i = a ∧ C j₂ i = a then (1 : ℝ) else 0 := by
          intro a
          have hc : (#{j : Fin m | C j i = a} : ℝ) =
              ∑ j : Fin m, if C j i = a then (1 : ℝ) else 0 := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          rw [hc, sq, sum_mul]
          refine sum_congr rfl fun j₁ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j₂ _ => ?_
          by_cases h1 : C j₁ i = a <;> by_cases h2 : C j₂ i = a <;> simp [h1, h2]
        simp_rw [hper_a]
        rw [sum_comm]
        refine sum_congr rfl fun j₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j₂ _ => ?_
        by_cases hcond : C j₁ i ≠ R i ∧ C j₁ i = C j₂ i
        · rcases hcond with ⟨hneR, heq12⟩
          rw [ite_eq_left ⟨hneR, heq12⟩, sum_eq_single (C j₁ i)]
          · simp [heq12.symm]
          · intro a _ hnea
            simp [hnea.symm]
          · intro hnot
            exact absurd (mem_erase.mpr ⟨hneR, mem_univ _⟩) hnot
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun a ha => ?_
          rw [ite_eq_right]
          rintro ⟨h1, h2⟩
          exact hcond ⟨h1.symm ▸ (mem_erase.mp ha).1, h1.trans h2.symm⟩
      simp_rw [hsq_ia]
      rw [sum_comm]
      refine sum_congr rfl fun j₁ _ => sum_comm
    have hpair_ub : ∀ j₁ j₂ : Fin m,
        (∑ i : ι,
          ((if C j₁ i ≠ R i ∧ C j₂ i ≠ R i then (1 : ℝ) else 0) +
           (if C j₁ i ≠ R i ∧ C j₁ i = C j₂ i then (1 : ℝ) else 0))) ≤
        (hammingDist (C j₁) R : ℝ) + (hammingDist (C j₂) R : ℝ) -
          (if j₁ = j₂ then 0 else (D : ℝ)) := by
      intro j₁ j₂
      by_cases hjj : j₁ = j₂
      · subst hjj
        have hdiag : ∀ i : ι,
            (if C j₁ i ≠ R i ∧ C j₁ i ≠ R i then (1 : ℝ) else 0) +
              (if C j₁ i ≠ R i ∧ C j₁ i = C j₁ i then (1 : ℝ) else 0) =
            (if C j₁ i ≠ R i then 1 else 0) + (if C j₁ i ≠ R i then 1 else 0) := by
          intro i; by_cases h : C j₁ i = R i <;> simp [h]
        rw [ite_eq_left rfl, sub_zero, sum_congr rfl fun i _ => hdiag i, sum_add_distrib]
        have hw : (∑ i : ι, if C j₁ i ≠ R i then (1 : ℝ) else 0) =
            (hammingDist (C j₁) R : ℝ) := by
          rw [hammingDist, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [hw]
      · simp only [hjj, ↓reduceIte]
        have hpt : ∀ i : ι,
            (if C j₁ i ≠ R i ∧ C j₂ i ≠ R i then (1 : ℝ) else 0) +
              (if C j₁ i ≠ R i ∧ C j₁ i = C j₂ i then (1 : ℝ) else 0) =
            (if C j₁ i ≠ R i then (1 : ℝ) else 0) +
              (if C j₂ i ≠ R i then (1 : ℝ) else 0) +
              (if C j₁ i = C j₂ i then (1 : ℝ) else 0) - 1 := by
          intro i
          have hz := johnson_pointwise_cancel_id (C j₁ i) (C j₂ i) (R i)
          have hr : ((if C j₁ i ≠ R i ∧ C j₂ i ≠ R i then (1 : ℤ) else 0) +
              (if C j₁ i ≠ R i ∧ C j₁ i = C j₂ i then (1 : ℤ) else 0) + 1 : ℝ) =
              ((if C j₁ i ≠ R i then (1 : ℤ) else 0) +
                (if C j₂ i ≠ R i then (1 : ℤ) else 0) +
                (if C j₁ i = C j₂ i then (1 : ℤ) else 0) : ℝ) := by
            exact_mod_cast hz
          push_cast at hr
          split_ifs at hr ⊢ <;> linarith
        simp_rw [hpt, sum_sub_distrib, sum_add_distrib]
        have hw1 : (∑ i : ι, if C j₁ i ≠ R i then (1 : ℝ) else 0) =
            (hammingDist (C j₁) R : ℝ) := by
          rw [hammingDist, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hw2 : (∑ i : ι, if C j₂ i ≠ R i then (1 : ℝ) else 0) =
            (hammingDist (C j₂) R : ℝ) := by
          rw [hammingDist, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hag12 : (∑ i : ι, if C j₁ i = C j₂ i then (1 : ℝ) else 0) =
            (#{i : ι | C j₁ i = C j₂ i} : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hd12 : D ≤ hammingDist (C j₁) (C j₂) := hPair j₁ j₂ hjj
        have hsum12 := card_filter_eq_add_hammingDist (C j₁) (C j₂)
        have hag_r : (#{i : ι | C j₁ i = C j₂ i} : ℝ) + (D : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show #{i : ι | C j₁ i = C j₂ i} + D ≤ N by omega)
        rw [hw1, hw2, hag12]
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
        linarith
    have hPairUb : S + S' ≤ 2 * (m : ℝ) * W - (m : ℝ) * ((m : ℝ) - 1) * (D : ℝ) := by
      rw [hS_pair, hS'_pair, ← sum_add_distrib]
      simp_rw [← sum_add_distrib]
      calc
        (∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ i : ι,
            ((if C j₁ i ≠ R i ∧ C j₂ i ≠ R i then (1 : ℝ) else 0) +
             (if C j₁ i ≠ R i ∧ C j₁ i = C j₂ i then (1 : ℝ) else 0)))
          ≤ ∑ j₁ : Fin m, ∑ j₂ : Fin m,
              ((hammingDist (C j₁) R : ℝ) + (hammingDist (C j₂) R : ℝ) -
                (if j₁ = j₂ then 0 else (D : ℝ))) :=
            sum_le_sum fun j₁ _ => sum_le_sum fun j₂ _ => hpair_ub j₁ j₂
        _ = 2 * (m : ℝ) * W - (m : ℝ) * ((m : ℝ) - 1) * (D : ℝ) := by
            simp_rw [sum_sub_distrib, sum_add_distrib]
            have hA : (∑ j₁ : Fin m, ∑ _j₂ : Fin m, (hammingDist (C j₁) R : ℝ)) =
                (m : ℝ) * W := by
              simp [W, mul_sum]
            have hB : (∑ _j₁ : Fin m, ∑ j₂ : Fin m, (hammingDist (C j₂) R : ℝ)) =
                (m : ℝ) * W := by
              simp [W]
            have hC : (∑ j₁ : Fin m, ∑ j₂ : Fin m, if j₁ = j₂ then (0 : ℝ) else (D : ℝ)) =
                (m : ℝ) * ((m : ℝ) - 1) * (D : ℝ) := by
              have hper : ∀ j₁ : Fin m,
                  (∑ j₂ : Fin m, if j₁ = j₂ then (0 : ℝ) else (D : ℝ)) =
                  ((m : ℝ) - 1) * (D : ℝ) := by
                intro j₁
                have her := add_sum_erase (univ : Finset (Fin m))
                  (fun j₂ => if j₁ = j₂ then (0 : ℝ) else (D : ℝ)) (mem_univ j₁)
                rw [← her, ite_eq_left rfl, zero_add]
                have hcongr : ∑ j₂ ∈ univ.erase j₁,
                    (if j₁ = j₂ then (0 : ℝ) else (D : ℝ)) =
                    ∑ _j₂ ∈ univ.erase j₁, (D : ℝ) :=
                  sum_congr rfl fun j₂ hj₂ => ite_eq_right (ne_of_mem_erase hj₂).symm
                rw [hcongr, sum_const, card_erase_of_mem (mem_univ j₁),
                  card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hm1 : 1 ≤ m := Fin.pos j₁
                rw [Nat.cast_sub hm1, Nat.cast_one]
              rw [sum_congr rfl fun j₁ _ => hper j₁, sum_const,
                card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
            linarith [hA, hB, hC]
    exact le_trans hQuadLb (mul_le_mul_of_nonneg_left hPairUb (by positivity))

/-- **Real-valued `q`-ary and alphabet-free Johnson list-size bounds**: for `m` words over an
alphabet of size `q ≥ 2` with pairwise Hamming distance at least `D ≤ N = |ι|` and agreement at
least `δ * N` with `R`, setting `γ = (N - D) / N`:
1. Whenever `1 / q < δ` and `(1 - 1 / q) * (γ - 1 / q) < (δ - 1 / q) ^ 2`,
   `m ≤ (1 - γ) * (1 - 1 / q) / ((δ - 1 / q) ^ 2 - (1 - 1 / q) * (γ - 1 / q))`.
2. Whenever `√γ < δ`, `m ≤ (1 - γ) / (δ ^ 2 - γ)`. -/
theorem qary_johnson_list_bound {ι : Type*} [Fintype ι] {D m : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α]
    (hN : 1 ≤ Fintype.card ι) (hDN : D ≤ Fintype.card ι) (hq : 2 ≤ Fintype.card α)
    (C : Fin m → ι → α) (R : ι → α) {δ : ℝ}
    (hPair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → D ≤ hammingDist (C j₁) (C j₂))
    (hAgree : ∀ j : Fin m, δ * (Fintype.card ι : ℝ) ≤ (#{i : ι | C j i = R i} : ℝ)) :
    let q : ℝ := (Fintype.card α : ℝ)
    let γ : ℝ := ((Fintype.card ι - D : ℕ) : ℝ) / (Fintype.card ι : ℝ)
    let denom : ℝ := (δ - 1 / q) ^ 2 - (1 - 1 / q) * (γ - 1 / q)
    (1 / q < δ → 0 < denom → (m : ℝ) ≤ (1 - γ) * (1 - 1 / q) / denom) ∧
    (Real.sqrt γ < δ → (m : ℝ) ≤ (1 - γ) / (δ ^ 2 - γ)) := by
  intro q γ denom
  set N := Fintype.card ι
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq1_pos : (0 : ℝ) < q - 1 := by linarith
  have h1_sub_γ : 1 - γ = (D : ℝ) / (N : ℝ) := by
    change 1 - ((N - D : ℕ) : ℝ) / (N : ℝ) = (D : ℝ) / (N : ℝ)
    rw [Nat.cast_sub hDN]
    field_simp [ne_of_gt hN_pos]
    ring
  have h1_sub_γ_nn : 0 ≤ 1 - γ := by rw [h1_sub_γ]; positivity
  set W : ℝ := ∑ j : Fin m, (hammingDist (C j) R : ℝ)
  have hW_ub : W ≤ (m : ℝ) * (1 - δ) * (N : ℝ) := by
    have hper : ∀ j : Fin m, (hammingDist (C j) R : ℝ) ≤ (1 - δ) * (N : ℝ) := by
      intro j
      have hsum : (#{i : ι | C j i = R i} : ℝ) + (hammingDist (C j) R : ℝ) = (N : ℝ) := by
        exact_mod_cast card_filter_eq_add_hammingDist (C j) R
      linarith [hAgree j, hsum]
    calc
      W ≤ ∑ _j : Fin m, (1 - δ) * (N : ℝ) := sum_le_sum fun j _ => hper j
      _ = (m : ℝ) * (1 - δ) * (N : ℝ) := by simp [mul_assoc]
  have hMaster := qary_johnson_master_ineq hq C R hPair
  change q * W ^ 2 ≤ (q - 1) * (N : ℝ) * (2 * (m : ℝ) * W - (m : ℝ) * ((m : ℝ) - 1) * (D : ℝ))
    at hMaster
  have hCoreSqrt : 1 ≤ m → 0 ≤ δ → (m : ℝ) * (δ ^ 2 - γ) ≤ 1 - γ := by
    intro hm1 hδ_nn
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hD_eq : (D : ℝ) = (1 - γ) * (N : ℝ) := by
      rw [h1_sub_γ]; field_simp [ne_of_gt hN_pos]
    set x : ℝ := W / ((m : ℝ) * (N : ℝ))
    have hx_le : x ≤ 1 - δ := by
      dsimp only [x]
      rw [div_le_iff₀ (mul_pos hm_pos hN_pos)]
      linarith [hW_ub]
    have hW_eq : W = (m : ℝ) * (N : ℝ) * x := by
      dsimp only [x]; field_simp [ne_of_gt hm_pos, ne_of_gt hN_pos]
    have hx_ineq : (m : ℝ) * (q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ)) ≤
        (q - 1) * (1 - γ) := by
      have hScaled : (m : ℝ) * (N : ℝ) ^ 2 *
          ((m : ℝ) * (q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ)) -
            (q - 1) * (1 - γ)) ≤ 0 := by
        rw [hW_eq, hD_eq] at hMaster
        nlinarith [hMaster]
      have hmN2_pos : 0 < (m : ℝ) * (N : ℝ) ^ 2 := by positivity
      by_contra hgt
      have := mul_pos hmN2_pos
        (show 0 < (m : ℝ) * (q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ)) -
          (q - 1) * (1 - γ) by linarith)
      linarith
    have h1mx_sq : δ ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ hδ_nn (by linarith) 2
    have hquad_lb : (q - 1) * (δ ^ 2 - γ) ≤
        q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ) := by
      have hid : q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ) =
          (q - 1) * ((1 - x) ^ 2 - γ) + x ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg x, h1mx_sq, hq1_pos]
    have hmul := le_trans (mul_le_mul_of_nonneg_left hquad_lb (le_of_lt hm_pos)) hx_ineq
    have hrew : (q - 1) * ((m : ℝ) * (δ ^ 2 - γ)) ≤ (q - 1) * (1 - γ) := by linarith
    exact le_of_mul_le_mul_left hrew hq1_pos
  constructor
  · intro h1q hdenom
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp only [Nat.cast_zero]
      have h1q_sub : 0 ≤ 1 - 1 / q := by
        rw [sub_nonneg, div_le_one hq_pos]; linarith
      exact div_nonneg (mul_nonneg h1_sub_γ_nn h1q_sub) (le_of_lt hdenom)
    · have hquad_eq_qdenom :
          q * (1 - δ) ^ 2 - 2 * (q - 1) * (1 - δ) + (q - 1) * (1 - γ) = q * denom := by
        dsimp only [denom]
        field_simp [ne_of_gt hq_pos]
        ring
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hD_eq : (D : ℝ) = (1 - γ) * (N : ℝ) := by
        rw [h1_sub_γ]; field_simp [ne_of_gt hN_pos]
      set x : ℝ := W / ((m : ℝ) * (N : ℝ))
      have hx_le : x ≤ 1 - δ := by
        dsimp only [x]
        rw [div_le_iff₀ (mul_pos hm_pos hN_pos)]
        linarith [hW_ub]
      have hW_eq : W = (m : ℝ) * (N : ℝ) * x := by
        dsimp only [x]; field_simp [ne_of_gt hm_pos, ne_of_gt hN_pos]
      have hx_ineq : (m : ℝ) * (q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ)) ≤
          (q - 1) * (1 - γ) := by
        have hScaled : (m : ℝ) * (N : ℝ) ^ 2 *
            ((m : ℝ) * (q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ)) -
              (q - 1) * (1 - γ)) ≤ 0 := by
          rw [hW_eq, hD_eq] at hMaster
          nlinarith [hMaster]
        have hmN2_pos : 0 < (m : ℝ) * (N : ℝ) ^ 2 := by positivity
        by_contra hgt
        have := mul_pos hmN2_pos
          (show 0 < (m : ℝ) * (q * x ^ 2 - 2 * (q - 1) * x + (q - 1) * (1 - γ)) -
            (q - 1) * (1 - γ) by linarith)
        linarith
      have hmono : q * (1 - δ) ^ 2 - 2 * (q - 1) * (1 - δ) ≤ q * x ^ 2 - 2 * (q - 1) * x := by
        have h1d : q * (1 - δ) ≤ q - 1 := by
          have := mul_le_mul_of_nonneg_left (le_of_lt h1q) (le_of_lt hq_pos)
          rw [mul_one_div_cancel (ne_of_gt hq_pos)] at this
          linarith
        have hqx : q * x ≤ q - 1 :=
          le_trans (mul_le_mul_of_nonneg_left hx_le (le_of_lt hq_pos)) h1d
        have hdiff_id : (q * x ^ 2 - 2 * (q - 1) * x) -
            (q * (1 - δ) ^ 2 - 2 * (q - 1) * (1 - δ)) =
            (1 - δ - x) * (2 * (q - 1) - q * (x + (1 - δ))) := by ring
        have hprod_nn : 0 ≤ (1 - δ - x) * (2 * (q - 1) - q * (x + (1 - δ))) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hstep : (m : ℝ) * (q * denom) ≤ (q - 1) * (1 - γ) := by
        rw [← hquad_eq_qdenom]
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos)) hx_ineq
      rw [le_div_iff₀ hdenom]
      have hrhs : (q - 1) * (1 - γ) / q = (1 - γ) * (1 - 1 / q) := by
        field_simp [ne_of_gt hq_pos]
      rw [← hrhs, le_div_iff₀ hq_pos]
      linarith
  · intro hsqrt
    have hδ_nn : 0 ≤ δ := le_trans (Real.sqrt_nonneg γ) (le_of_lt hsqrt)
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
    have hsq_gt : γ < δ ^ 2 := by
      have hsq := pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg γ) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt hγ_nn] at hsq
    have hden_pos : 0 < δ ^ 2 - γ := by linarith
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp only [Nat.cast_zero]
      exact div_nonneg h1_sub_γ_nn (le_of_lt hden_pos)
    · rw [le_div_iff₀ hden_pos]
      exact hCoreSqrt hm1 hδ_nn

/-- **Multivariate polynomial list-size bounds**: let `p : Fin m → MvPolynomial (Fin n) F` be
`m` distinct polynomials of total degree at most `d ≤ |F|` (`1 ≤ n`), each agreeing with `f` on
at least `δ * |F| ^ n` inputs (`δ > 0`). Setting `q = |F|` and `γ = d / q`:
1. If `√(2 + γ / 4) * √γ - γ / 2 < δ`, then `m < 2 / (δ + γ / 2)`.
2. If `1 ≤ d`, `1 / q < δ`, and `(q - 1) * (d - 1) / q ^ 2 < (δ - 1 / q) ^ 2`, then
   `m ≤ ((q - d) * (q - 1) / q ^ 2) / ((δ - 1 / q) ^ 2 - (q - 1) * (d - 1) / q ^ 2)`.
3. If `√γ < δ`, then `m ≤ (1 - γ) / (δ ^ 2 - γ)`. -/
theorem reedMuller_list_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d m : ℕ} (hn : 1 ≤ n) (hdq : d ≤ Fintype.card F)
    (p : Fin m → MvPolynomial (Fin n) F) (hInj : Function.Injective p)
    (hDeg : ∀ j : Fin m, (p j).totalDegree ≤ d)
    (f : (Fin n → F) → F) {δ : ℝ} (hδ : 0 < δ)
    (hAgree : ∀ j : Fin m, δ * ((Fintype.card F : ℝ) ^ n) ≤ (mvPolyAgreeCount (p j) f : ℝ)) :
    let q : ℝ := (Fintype.card F : ℝ)
    let γ : ℝ := (d : ℝ) / q
    (Real.sqrt (2 + γ / 4) * Real.sqrt γ - γ / 2 < δ → (m : ℝ) < 2 / (δ + γ / 2)) ∧
    (1 ≤ d → 1 / q < δ → ((q - 1) * ((d : ℝ) - 1)) / q ^ 2 < (δ - 1 / q) ^ 2 →
      (m : ℝ) ≤ (((q - (d : ℝ)) * (q - 1)) / q ^ 2) /
        ((δ - 1 / q) ^ 2 - ((q - 1) * ((d : ℝ) - 1)) / q ^ 2)) ∧
    (Real.sqrt γ < δ → (m : ℝ) ≤ (1 - γ) / (δ ^ 2 - γ)) := by
  intro q γ
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Fintype.card (Fin n → F) = Fintype.card F ^ n := by simp
  let D : ℕ := (Fintype.card F - d) * Fintype.card F ^ (n - 1)
  have hN1 : 1 ≤ Fintype.card (Fin n → F) := by rw [hcard]; exact Nat.one_le_pow n _ (by omega)
  have hDN : D ≤ Fintype.card (Fin n → F) := by
    rw [hcard]
    dsimp only [D]
    have hqn : Fintype.card F ^ n = Fintype.card F * Fintype.card F ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hqn]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hγ_eq : ((Fintype.card (Fin n → F) - D : ℕ) : ℝ) / (Fintype.card (Fin n → F) : ℝ) = γ := by
    have hsub : Fintype.card (Fin n → F) - D = d * Fintype.card F ^ (n - 1) := by
      rw [hcard]
      dsimp only [D]
      have hqn : Fintype.card F ^ n =
          d * Fintype.card F ^ (n - 1) + (Fintype.card F - d) * Fintype.card F ^ (n - 1) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hdq]
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      omega
    rw [hsub, hcard]
    dsimp only [γ, q]
    have hqn_r : (Fintype.card F : ℝ) ^ n =
        (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    push_cast
    rw [hqn_r]
    have hpow_ne : (Fintype.card F : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hq_pos)
    field_simp [ne_of_gt hq_pos, hpow_ne]
  let C : Fin m → (Fin n → F) → F := fun j x => MvPolynomial.eval x (p j)
  have hPair : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → D ≤ hammingDist (C j₁) (C j₂) := by
    intro j₁ j₂ hne
    have hpne : p j₁ ≠ p j₂ := fun h => hne (hInj h)
    have hag := mvPoly_agree_le_deg_mul_pow hn (hDeg j₁) (hDeg j₂) hpne
    have hsum := card_filter_eq_add_hammingDist (C j₁) (C j₂)
    rw [hcard] at hsum
    have hND : Fintype.card F ^ n = d * Fintype.card F ^ (n - 1) + D := by
      dsimp only [D]
      rw [← Nat.add_mul, Nat.add_sub_of_le hdq]
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    change #{x : Fin n → F | C j₁ x = C j₂ x} ≤ d * Fintype.card F ^ (n - 1) at hag
    omega
  have hAgreeC : ∀ j : Fin m, δ * (Fintype.card (Fin n → F) : ℝ) ≤
      (#{x : Fin n → F | C j x = f x} : ℝ) := by
    intro j
    rw [hcard, Nat.cast_pow]
    exact hAgree j
  have hPart1 : Real.sqrt (2 + γ / 4) * Real.sqrt γ - γ / 2 < δ → (m : ℝ) < 2 / (δ + γ / 2) := by
    intro hSt
    by_cases hd_lt : d < Fintype.card F
    · have hInjC : Function.Injective C := by
        intro j₁ j₂ hCj
        apply hInj
        have hSubEq := eval_injective_of_totalDegree_lt hn hd_lt
          (a₁ := ⟨p j₁, (mem_restrictTotalDegree _ _ _).mpr (hDeg j₁)⟩)
          (a₂ := ⟨p j₂, (mem_restrictTotalDegree _ _ _).mpr (hDeg j₂)⟩) hCj
        exact congrArg Subtype.val hSubEq
      have h15 := (incExc_list_bound hN1 hDN C hInjC f hδ hPair hAgreeC).1
      rw [hγ_eq] at h15
      exact h15 hSt
    · have hd_eq : d = Fintype.card F := by omega
      have hγ1 : γ = 1 := by dsimp only [γ, q]; rw [hd_eq, div_self (ne_of_gt hq_pos)]
      have hδ_gt_1 : 1 < δ := by
        rw [hγ1] at hSt
        have h94 : Real.sqrt (2 + (1 : ℝ) / 4) * Real.sqrt 1 = 3 / 2 := by
          have : (2 + (1 : ℝ) / 4) = (3 / 2) ^ 2 := by norm_num
          rw [this, Real.sqrt_one, mul_one, Real.sqrt_sq (by norm_num)]
        linarith
      have hm0 : m = 0 := by
        by_contra hne0
        let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hne0⟩
        have hag_le : (#{x : Fin n → F | C j₀ x = f x} : ℝ) ≤ (Fintype.card (Fin n → F) : ℝ) := by
          exact_mod_cast card_le_univ _
        have hN_r : (0 : ℝ) < (Fintype.card (Fin n → F) : ℝ) := Nat.cast_pos.mpr hN1
        nlinarith [hAgreeC j₀, hag_le]
      rw [hm0, Nat.cast_zero]
      have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
      positivity
  have hJ := qary_johnson_list_bound hN1 hDN hq_nat C f hPair hAgreeC
  refine ⟨hPart1, ?_, ?_⟩
  · intro _hd1 h1q hden
    have hp2 := hJ.1 h1q
    have hden_eq : (1 - 1 / q) *
        ((((Fintype.card (Fin n → F) - D : ℕ) : ℝ) / (Fintype.card (Fin n → F) : ℝ)) - 1 / q) =
        ((q - 1) * ((d : ℝ) - 1)) / q ^ 2 := by
      rw [hγ_eq]
      dsimp only [γ]
      field_simp [ne_of_gt hq_pos]
    have hnum_eq : (1 -
        (((Fintype.card (Fin n → F) - D : ℕ) : ℝ) / (Fintype.card (Fin n → F) : ℝ))) *
          (1 - 1 / q) =
        ((q - (d : ℝ)) * (q - 1)) / q ^ 2 := by
      rw [hγ_eq]
      dsimp only [γ]
      field_simp [ne_of_gt hq_pos]
    have hden_pos : 0 < (δ - 1 / q) ^ 2 -
        (1 - 1 / q) *
          ((((Fintype.card (Fin n → F) - D : ℕ) : ℝ) /
            (Fintype.card (Fin n → F) : ℝ)) - 1 / q) := by
      rw [hden_eq]; linarith only [hden]
    have hres := hp2 hden_pos
    rwa [hden_eq, hnum_eq] at hres
  · intro hsqrt
    have hp3 := hJ.2
    rw [hγ_eq] at hp3
    exact hp3 hsqrt

/-- **Combinatorial list-decodability of Reed–Muller codes**: for `1 ≤ n`, `d ≤ |F|`, and
`√(d / |F|) < δ`, `reedMuller F n d` is combinatorially
`(1 - δ, ⌊(1 - d / |F|) / (δ ^ 2 - d / |F|)⌋₊)`-list-decodable in the sense of
`Cslib.Code.IsListDecodable`. -/
theorem isListDecodable_reedMuller {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) (hdq : d ≤ Fintype.card F) {δ : ℝ}
    (hsqrt : Real.sqrt ((d : ℝ) / Fintype.card F) < δ) :
    IsListDecodable (reedMuller F n d : Set ((Fin n → F) → F)) (1 - δ)
      ⌊(1 - (d : ℝ) / Fintype.card F) / (δ ^ 2 - (d : ℝ) / Fintype.card F)⌋₊ := by
  classical
  refine isListDecodable_iff_forall_finset.mpr fun w B hB => ?_
  have hδ : 0 < δ := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt
  let e : Fin #B ≃ B := (B.equivFin).symm
  choose poly hpoly_deg hpoly_eval using fun j : Fin #B =>
    mem_reedMuller.mp (hB (e j).2).1
  have hInj : Function.Injective poly := fun j₁ j₂ h => by
    apply e.injective
    apply Subtype.ext
    rw [← hpoly_eval j₁, ← hpoly_eval j₂, h]
  have hAgree : ∀ j : Fin #B, δ * ((Fintype.card F : ℝ) ^ n) ≤
      (mvPolyAgreeCount (poly j) w : ℝ) := by
    intro j
    have hdist : (hammingDist (fun x => MvPolynomial.eval x (poly j)) w : ℝ) ≤
        (1 - δ) * (Fintype.card (Fin n → F) : ℝ) := by
      simpa only [hpoly_eval j] using (hB (e j).2).2
    have hsum : (mvPolyAgreeCount (poly j) w : ℝ) +
        (hammingDist (fun x => MvPolynomial.eval x (poly j)) w : ℝ) =
        (Fintype.card F : ℝ) ^ n := by
      exact_mod_cast mvPolyAgreeCount_add_hammingDist (poly j) w
    have hcard_r : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by simp
    rw [hcard_r] at hdist
    linarith
  have hbound := (reedMuller_list_bounds hn hdq poly hInj hpoly_deg w hδ hAgree).2.2 hsqrt
  exact Nat.le_floor hbound

/-- **Linear polynomial list-size bound**: at most `(1 - 1 / q) ^ 2 / ε ^ 2` distinct affine-linear
polynomials in `n ≥ 1` variables over a finite field of size `q` agree with an oracle on at least
`(1 / q + ε) * q ^ n` inputs (`ε > 0`). -/
theorem linear_poly_list_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hn : 1 ≤ n)
    (p : Fin m → MvPolynomial (Fin n) F) (hInj : Function.Injective p)
    (hLin : ∀ j : Fin m, (p j).totalDegree ≤ 1)
    (f : (Fin n → F) → F) {ε : ℝ} (hε : 0 < ε)
    (hAgree : ∀ j : Fin m,
      (1 / (Fintype.card F : ℝ) + ε) * ((Fintype.card F : ℝ) ^ n) ≤
        (mvPolyAgreeCount (p j) f : ℝ)) :
    (m : ℝ) ≤ (1 - 1 / (Fintype.card F : ℝ)) ^ 2 / ε ^ 2 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h1q : 1 ≤ Fintype.card F := by omega
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < 1 / q + ε := by positivity
  have hden_pos : ((q - 1) * (((1 : ℕ) : ℝ) - 1)) / q ^ 2 < (1 / q + ε - 1 / q) ^ 2 := by
    have h1 : (((1 : ℕ) : ℝ) - 1) = 0 := by norm_num
    have h2 : 1 / q + ε - 1 / q = ε := by ring
    rw [h1, mul_zero, zero_div, h2]
    exact pow_pos hε 2
  have h17 := (reedMuller_list_bounds hn h1q p hInj hLin f hδ_pos hAgree).2.1 le_rfl
    (by linarith only [hε]) hden_pos
  have hsimp : (((q - ((1 : ℕ) : ℝ)) * (q - 1)) / q ^ 2) /
      ((1 / q + ε - 1 / q) ^ 2 - ((q - 1) * (((1 : ℕ) : ℝ) - 1)) / q ^ 2) =
      (1 - 1 / q) ^ 2 / ε ^ 2 := by
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero]
    have h2 : 1 / q + ε - 1 / q = ε := by ring
    rw [h2]
    field_simp [ne_of_gt hq_pos, ne_of_gt hε]
  exact le_trans h17 (le_of_eq hsimp)

/-- Degree-`≤ d` perturbation family `f + (∏_{a ∈ S} (X_0 - a)) * ∑_j c_j X_{j+1}` demonstrating
exponential list-size blowup at the `d / q` agreement threshold. -/
@[expose] noncomputable def thresholdPerturbPoly {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (f : MvPolynomial (Fin n) F) (S : Finset F) (c : Fin (n - 1) → F) :
    MvPolynomial (Fin n) F :=
  let i0 : Fin n := ⟨0, hn⟩
  let rootProd : MvPolynomial (Fin n) F := ∏ a ∈ S, (MvPolynomial.X i0 - MvPolynomial.C a)
  let linTail : MvPolynomial (Fin n) F :=
    ∑ j : Fin (n - 1), MvPolynomial.C (c j) * MvPolynomial.X (⟨j.val + 1, by omega⟩ : Fin n)
  f + rootProd * linTail

/-- **Exponential list blowup at the `d / q` threshold**: over any finite field `F` with
`1 ≤ d < q = |F|`, `1 ≤ n`, and any `S ⊆ F` of size `d - 1`, every base polynomial `f` of total
degree at most `d` has `q ^ (n - 1)` pairwise-distinct degree-`≤ d` perturbations
`thresholdPerturbPoly hn f S c`, each agreeing with `f` on at least
`(d / q - (d - 1) / q ^ 2) * q ^ n` inputs. -/
theorem reedMuller_exponential_list_at_threshold {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdq : d < Fintype.card F)
    (f : MvPolynomial (Fin n) F) (hf : f.totalDegree ≤ d)
    (S : Finset F) (hScard : #S = d - 1) :
    let q : ℝ := (Fintype.card F : ℝ)
    let δ : ℝ := (d : ℝ) / q - ((d : ℝ) - 1) / q ^ 2
    (∀ c : Fin (n - 1) → F, (thresholdPerturbPoly hn f S c).totalDegree ≤ d) ∧
    Function.Injective (fun c : Fin (n - 1) → F =>
      fun x : Fin n → F => MvPolynomial.eval x (thresholdPerturbPoly hn f S c)) ∧
    (∀ c : Fin (n - 1) → F,
      δ * (q ^ n) ≤
        (mvPolyAgreeCount (thresholdPerturbPoly hn f S c)
          (fun x => MvPolynomial.eval x f) : ℝ)) := by
  intro q δ
  let i0 : Fin n := ⟨0, hn⟩
  have hdeg_factor : ∀ a : F,
      (MvPolynomial.X i0 - MvPolynomial.C a : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    intro a
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X_le i0) ?_)
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  have hdeg_prod : (∏ a ∈ S, (MvPolynomial.X i0 - MvPolynomial.C a)).totalDegree ≤ #S := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ a ∈ S, (MvPolynomial.X i0 - MvPolynomial.C a : MvPolynomial (Fin n) F).totalDegree
        ≤ ∑ _a ∈ S, 1 := sum_le_sum fun a _ => hdeg_factor a
      _ = #S := by simp
  have hdeg_tail : ∀ c : Fin (n - 1) → F,
      (∑ j : Fin (n - 1),
        MvPolynomial.C (c j) * MvPolynomial.X (⟨j.val + 1, by omega⟩ : Fin n)).totalDegree ≤ 1 := by
    intro c
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact MvPolynomial.totalDegree_X_le _
  have hex_notS : ∃ x0 : F, x0 ∉ S := by
    by_contra hall
    push Not at hall
    have hle := card_le_card (show (univ : Finset F) ⊆ S from fun x _ => hall x)
    rw [card_univ, hScard] at hle
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro c
    unfold thresholdPerturbPoly
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hf ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hp := hdeg_prod
    dsimp only [i0] at hp
    rw [hScard] at hp
    have ht := hdeg_tail c
    omega
  · intro c₁ c₂ heval_eq
    rcases hex_notS with ⟨x0, hx0⟩
    have hprod_ne0 : (∏ a ∈ S, (x0 - a)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => hx0 (h ▸ ha)
    funext j
    let xTest : Fin n → F := fun k =>
      if k.val = 0 then x0 else if k.val = j.val + 1 then 1 else 0
    have hxTest0 : xTest ⟨0, hn⟩ = x0 := by simp [xTest]
    have heq_at := congrFun heval_eq xTest
    unfold thresholdPerturbPoly at heq_at
    simp only [map_add, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      map_sum, hxTest0] at heq_at
    have hcancel_f : (∏ a ∈ S, (x0 - a)) * (∑ k : Fin (n - 1), c₁ k * xTest ⟨k.val + 1, by omega⟩) =
        (∏ a ∈ S, (x0 - a)) * (∑ k : Fin (n - 1), c₂ k * xTest ⟨k.val + 1, by omega⟩) := by
      linear_combination heq_at
    have hsum_eq := mul_left_cancel₀ hprod_ne0 hcancel_f
    have hval_c : ∀ c : Fin (n - 1) → F,
        (∑ k : Fin (n - 1), c k * xTest ⟨k.val + 1, by omega⟩) = c j := by
      intro c
      rw [sum_eq_single j]
      · simp [xTest]
      · intro k _ hkj
        have hne_val : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simp [xTest, hne_val]
      · intro hnot; exact absurd (mem_univ j) hnot
    rw [hval_c c₁, hval_c c₂] at hsum_eq
    exact hsum_eq
  · intro c
    have hq_pos : (0 : ℝ) < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
    let splitEqv : (Fin n → F) ≃ F × (Fin (n - 1) → F) :=
      { toFun := fun x => (x i0, fun j => x ⟨j.val + 1, by omega⟩)
        invFun := fun p k => if hk : k.val = 0 then p.1 else p.2 ⟨k.val - 1, by omega⟩
        left_inv := fun x => by
          funext k
          by_cases hk : k.val = 0
          · have hki0 : k = i0 := Fin.ext hk
            subst hki0; simp [i0]
          · simp only [hk, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨x0, y⟩ => by
          refine Prod.ext (by simp [i0]) ?_
          funext j
          simp }
    let zeroSetY : Finset (Fin (n - 1) → F) :=
      univ.filter fun y => (∑ j : Fin (n - 1), c j * y j) = 0
    have hzeroSetY_card : (Fintype.card F : ℝ) ^ (n - 1) ≤ q * (#zeroSetY : ℝ) := by
      by_cases hc0 : ∀ j : Fin (n - 1), c j = 0
      · have huniv : zeroSetY = univ := by
          ext y; simp [zeroSetY, hc0]
        rw [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have hq1 : (1 : ℝ) ≤ q := by
          dsimp only [q]
          exact_mod_cast (show 1 ≤ Fintype.card F by omega)
        nlinarith [pow_nonneg (le_of_lt hq_pos) (n - 1)]
      · push Not at hc0
        rcases hc0 with ⟨j₀, hj₀⟩
        let Rest := {j : Fin (n - 1) // j ≠ j₀} → F
        let buildZero : Rest → (Fin (n - 1) → F) := fun r j =>
          if hj : j = j₀ then
            -(c j₀)⁻¹ * ∑ k ∈ univ.erase j₀,
              c k * (if hk : k = j₀ then 0 else r ⟨k, hk⟩)
          else r ⟨j, hj⟩
        have himg_eq : zeroSetY = univ.image buildZero := by
          ext y
          simp only [zeroSetY, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hy
            refine ⟨fun u => y u.1, ?_⟩
            funext j
            by_cases hj : j = j₀
            · subst hj
              simp only [buildZero, ↓reduceDIte]
              rw [← add_sum_erase _ _ (mem_univ j)] at hy
              have her : ∑ k ∈ univ.erase j,
                  c k * (if hk : k = j then 0 else y k) =
                  ∑ k ∈ univ.erase j, c k * y k :=
                sum_congr rfl fun k hk => by simp [ne_of_mem_erase hk]
              rw [her]
              have hcj : c j * y j = -∑ k ∈ univ.erase j, c k * y k :=
                eq_neg_of_add_eq_zero_left hy
              calc
                -(c j)⁻¹ * ∑ k ∈ univ.erase j, c k * y k
                  = (c j)⁻¹ * (c j * y j) := by rw [hcj]; ring
                _ = y j := inv_mul_cancel_left₀ hj₀ (y j)
            · simp [buildZero, hj]
          · rintro ⟨r, rfl⟩
            rw [← add_sum_erase _ _ (mem_univ j₀)]
            have hj0 : buildZero r j₀ = -(c j₀)⁻¹ * ∑ k ∈ univ.erase j₀,
                c k * (if hk : k = j₀ then 0 else r ⟨k, hk⟩) := by simp [buildZero]
            have her : ∑ k ∈ univ.erase j₀, c k * buildZero r k =
                ∑ k ∈ univ.erase j₀,
                  c k * (if hk : k = j₀ then 0 else r ⟨k, hk⟩) :=
              sum_congr rfl fun k hk => by simp [buildZero, ne_of_mem_erase hk]
            rw [hj0, her]
            set S_er := ∑ k ∈ univ.erase j₀, c k * (if hk : k = j₀ then 0 else r ⟨k, hk⟩)
            calc
              c j₀ * (-(c j₀)⁻¹ * S_er) + S_er
                = -(c j₀ * (c j₀)⁻¹) * S_er + S_er := by ring
              _ = -S_er + S_er := by rw [mul_inv_cancel₀ hj₀, neg_one_mul]
              _ = 0 := neg_add_cancel S_er
        have hinj_bz : Function.Injective buildZero := by
          intro r₁ r₂ h
          funext u
          have hu := congrFun h u.1
          simpa [buildZero, u.2] using hu
        have hcard_z : #zeroSetY = Fintype.card Rest := by
          rw [himg_eq, card_image_of_injective _ hinj_bz, card_univ]
        have hn2 : 2 ≤ n := by have := j₀.isLt; omega
        have hcard_sub : Fintype.card {j : Fin (n - 1) // j ≠ j₀} = n - 2 := by
          have heqv : {j : Fin (n - 1) // j ≠ j₀} ≃
              {j : Fin (n - 1) // j ∈ (univ : Finset (Fin (n - 1))).erase j₀} :=
            { toFun := fun u => ⟨u.1, mem_erase.mpr ⟨u.2, mem_univ u.1⟩⟩
              invFun := fun u => ⟨u.1, (mem_erase.mp u.2).1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr heqv, Fintype.card_coe,
            card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]
          omega
        have hcard_rest : Fintype.card Rest = Fintype.card F ^ (n - 2) := by
          dsimp only [Rest]
          rw [Fintype.card_fun, hcard_sub]
        rw [hcard_z, hcard_rest, Nat.cast_pow]
        dsimp only [q]
        have hpow_split : (Fintype.card F : ℝ) ^ (n - 1) =
            (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (n - 2) := by
          have hexp : n - 1 = (n - 2) + 1 := by omega
          rw [hexp, pow_succ']
        linarith
    let goodProd : Finset (F × (Fin (n - 1) → F)) :=
      (S ×ˢ univ) ∪ ((univ \ S) ×ˢ zeroSetY)
    have hdisj : Disjoint (S ×ˢ (univ : Finset (Fin (n - 1) → F)))
        ((univ \ S) ×ˢ zeroSetY) :=
      disjoint_left.mpr fun _ hp1 hp2 =>
        (mem_sdiff.mp (mem_product.mp hp2).1).2 (mem_product.mp hp1).1
    have hgood_card : #goodProd =
        (d - 1) * Fintype.card F ^ (n - 1) + (Fintype.card F - (d - 1)) * #zeroSetY := by
      dsimp only [goodProd]
      rw [card_union_of_disjoint hdisj, card_product, card_product,
        hScard, card_univ, Fintype.card_fun, Fintype.card_fin,
        card_sdiff_of_subset (subset_univ S), card_univ, hScard]
    have hgood_agrees : goodProd.map splitEqv.symm.toEmbedding ⊆
        (univ : Finset (Fin n → F)).filter (fun x =>
          MvPolynomial.eval x (thresholdPerturbPoly hn f S c) = MvPolynomial.eval x f) := by
      intro x hx
      rcases mem_map.mp hx with ⟨⟨x0, y⟩, hmem, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      let xVec : Fin n → F := splitEqv.symm (x0, y)
      change MvPolynomial.eval xVec (thresholdPerturbPoly hn f S c) = MvPolynomial.eval xVec f
      have hx0_eval : xVec ⟨0, hn⟩ = x0 :=
        congrArg Prod.fst (splitEqv.apply_symm_apply (x0, y))
      have hy_eval : ∀ j : Fin (n - 1), xVec ⟨j.val + 1, by omega⟩ = y j :=
        fun j => congrFun (congrArg Prod.snd (splitEqv.apply_symm_apply (x0, y))) j
      have heval_pert : MvPolynomial.eval xVec (thresholdPerturbPoly hn f S c) =
          MvPolynomial.eval xVec f + (∏ a ∈ S, (x0 - a)) * ∑ j : Fin (n - 1), c j * y j := by
        unfold thresholdPerturbPoly
        simp only [map_add, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          map_sum]
        rw [prod_congr rfl fun a _ => by rw [hx0_eval],
            sum_congr rfl fun j _ => by rw [hy_eval j]]
      rw [heval_pert]
      rcases mem_union.mp hmem with h1 | h2
      · have hxS : x0 ∈ S := (mem_product.mp h1).1
        rw [prod_eq_zero hxS (sub_self x0), zero_mul, add_zero]
      · have hz : (∑ j : Fin (n - 1), c j * y j) = 0 :=
          (mem_filter.mp (mem_product.mp h2).2).2
        rw [hz, mul_zero, add_zero]
    have hcard_le : #goodProd ≤
        mvPolyAgreeCount (thresholdPerturbPoly hn f S c) (fun x => MvPolynomial.eval x f) := by
      unfold mvPolyAgreeCount
      rw [← card_map splitEqv.symm.toEmbedding]
      exact card_le_card hgood_agrees
    have hd1_r : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 :=
      (Nat.cast_sub (R := ℝ) hd1).trans (by norm_num)
    have hqd1_r : ((Fintype.card F - (d - 1) : ℕ) : ℝ) = q - ((d : ℝ) - 1) := by
      dsimp only [q]
      rw [Nat.cast_sub (by omega), hd1_r]
    have hgood_r : δ * q ^ n ≤ (#goodProd : ℝ) := by
      rw [hgood_card]
      push_cast
      rw [hd1_r, hqd1_r]
      have hqn_r : q ^ n = q * (Fintype.card F : ℝ) ^ (n - 1) := by
        dsimp only [q]
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have hnonneg_q : 0 ≤ q - ((d : ℝ) - 1) := by
        rw [← hqd1_r]; positivity
      have hδq : δ * q ^ n =
          ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (n - 1) +
            (q - ((d : ℝ) - 1)) * ((Fintype.card F : ℝ) ^ (n - 1) / q) := by
        dsimp only [δ]
        rw [hqn_r]
        field_simp [ne_of_gt hq_pos]
        ring
      rw [hδq]
      have hdiv_y : (Fintype.card F : ℝ) ^ (n - 1) / q ≤ (#zeroSetY : ℝ) := by
        rw [div_le_iff₀ hq_pos]
        linarith only [hzeroSetY_card,
          (show (#zeroSetY : ℝ) * q = q * (#zeroSetY : ℝ) by ring)]
      have hdiv_z : (q - ((d : ℝ) - 1)) * ((Fintype.card F : ℝ) ^ (n - 1) / q) ≤
          (q - ((d : ℝ) - 1)) * (#zeroSetY : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv_y hnonneg_q
      linarith only [hdiv_z]
    exact le_trans hgood_r (by exact_mod_cast hcard_le)

end ListSizeBounds

/-! ## 3. Restrictions to affine planes and quadratic curves; pairwise-independent concentration -/

section PlaneAndCurveRestrictions

/-- Restriction of `P : MvPolynomial (Fin m) F` to the 2D affine plane
`(s, t) ↦ x + s • u + t • v`. -/
@[expose] noncomputable def restrictAffinePlane {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval
    (fun j => MvPolynomial.C (x j) +
      MvPolynomial.C (u j) * MvPolynomial.X 0 +
      MvPolynomial.C (v j) * MvPolynomial.X 1) P

/-- Evaluating `restrictAffinePlane P x u v` at `(s, t)` equals `P(x + s • u + t • v)`. -/
theorem eval_restrictAffinePlane {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) (st : Fin 2 → F) :
    MvPolynomial.eval st (restrictAffinePlane P x u v) =
      MvPolynomial.eval (x + st 0 • u + st 1 • v) P := by
  unfold restrictAffinePlane
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
theorem eval_restrictAffinePlane_zero {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) :
    MvPolynomial.eval 0 (restrictAffinePlane P x u v) = MvPolynomial.eval x P := by
  rw [eval_restrictAffinePlane]
  simp

/-- Restricting to an affine plane does not increase total degree. -/
theorem totalDegree_restrictAffinePlane_le {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) :
    (restrictAffinePlane P x u v).totalDegree ≤ P.totalDegree := by
  unfold restrictAffinePlane
  refine MvPolynomial.totalDegree_aeval_le (fun j => ?_) P
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le 0)
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact MvPolynomial.totalDegree_X_le 1)

/-- **Plane-to-line restriction compatibility**: restricting `restrictAffinePlane P x u v` to any
line `a + T • b` in `F ^ 2` coincides formally as a univariate polynomial with
`MvPolynomial.restrictAffineLine P (x + a 0 • u + a 1 • v) (b 0 • u + b 1 • v)`. -/
theorem restrictAffineLine_restrictAffinePlane {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) (a b : Fin 2 → F) :
    (restrictAffinePlane P x u v).restrictAffineLine a b =
      P.restrictAffineLine (x + a 0 • u + a 1 • v) (b 0 • u + b 1 • v) := by
  unfold restrictAffinePlane MvPolynomial.restrictAffineLine MvPolynomial.affineLineHom
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp, map_add, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring

/-- Restriction of `P : MvPolynomial (Fin m) F` to the degree-2 curve
`t ↦ x + t • u + t ^ 2 • v`. -/
@[expose] noncomputable def restrictQuadCurve {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) : Polynomial F :=
  MvPolynomial.aeval
    (fun j => Polynomial.C (x j) + Polynomial.C (u j) * Polynomial.X +
      Polynomial.C (v j) * Polynomial.X ^ 2) P

/-- Evaluating `restrictQuadCurve P x u v` at `t` equals `P(x + t • u + t ^ 2 • v)`. -/
theorem eval_restrictQuadCurve {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) (t : F) :
    (restrictQuadCurve P x u v).eval t = MvPolynomial.eval (x + t • u + (t ^ 2) • v) P := by
  rw [restrictQuadCurve, MvPolynomial.eval_polynomial_aeval]
  congr 2
  funext j
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem eval_restrictQuadCurve_zero {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) :
    (restrictQuadCurve P x u v).eval 0 = MvPolynomial.eval x P := by
  rw [eval_restrictQuadCurve]
  simp

/-- Restricting to a quadratic curve at most doubles the degree. -/
theorem natDegree_restrictQuadCurve_le {F : Type*} [CommRing F] {m : ℕ}
    (P : MvPolynomial (Fin m) F) (x u v : Fin m → F) :
    (restrictQuadCurve P x u v).natDegree ≤ 2 * P.totalDegree := by
  rw [restrictQuadCurve, Nat.mul_comm]
  refine MvPolynomial.natDegree_aeval_le_mul (fun j => ?_) P
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le.trans (by decide))
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_pow_le.trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left 2 Polynomial.natDegree_X_le)

/-- Explicit `2 × 2` Cramer's-rule bijection on `(Fin m → F) × (Fin m → F)` for any linearly
independent plane-coordinate pair `(c₁, d₁), (c₂, d₂)` (`c₁ * d₂ - d₁ * c₂ ≠ 0`). -/
noncomputable def twoPointLinearEquiv {F : Type*} [Field F] {m : ℕ}
    (x : Fin m → F) {c₁ d₁ c₂ d₂ : F} (hdet : c₁ * d₂ - d₁ * c₂ ≠ 0) :
    ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) where
  toFun uv := (x + c₁ • uv.1 + d₁ • uv.2, x + c₂ • uv.1 + d₂ • uv.2)
  invFun y :=
    let detInv := (c₁ * d₂ - d₁ * c₂)⁻¹
    (fun j => detInv * (d₂ * (y.1 j - x j) - d₁ * (y.2 j - x j)),
     fun j => detInv * (-c₂ * (y.1 j - x j) + c₁ * (y.2 j - x j)))
  left_inv := by
    rintro ⟨u, v⟩
    set det := c₁ * d₂ - d₁ * c₂
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid : d₂ * (x j + c₁ * u j + d₁ * v j - x j) -
          d₁ * (x j + c₂ * u j + d₂ * v j - x j) = det * u j := by dsimp only [det]; ring
      rw [hid, inv_mul_cancel_left₀ hdet]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid : -c₂ * (x j + c₁ * u j + d₁ * v j - x j) +
          c₁ * (x j + c₂ * u j + d₂ * v j - x j) = det * v j := by dsimp only [det]; ring
      rw [hid, inv_mul_cancel_left₀ hdet]
  right_inv := by
    rintro ⟨y₁, y₂⟩
    set det := c₁ * d₂ - d₁ * c₂
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid : c₁ * (det⁻¹ * (d₂ * (y₁ j - x j) - d₁ * (y₂ j - x j))) +
          d₁ * (det⁻¹ * (-c₂ * (y₁ j - x j) + c₁ * (y₂ j - x j))) =
          (det * det⁻¹) * (y₁ j - x j) := by dsimp only [det]; ring
      rw [add_assoc, hid, mul_inv_cancel₀ hdet, one_mul, add_sub_cancel]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid : c₂ * (det⁻¹ * (d₂ * (y₁ j - x j) - d₁ * (y₂ j - x j))) +
          d₂ * (det⁻¹ * (-c₂ * (y₁ j - x j) + c₁ * (y₂ j - x j))) =
          (det * det⁻¹) * (y₂ j - x j) := by dsimp only [det]; ring
      rw [add_assoc, hid, mul_inv_cancel₀ hdet, one_mul, add_sub_cancel]

/-- **Pairwise-independent affine-plane sampling and Chebyshev agreement concentration**:
let `S : Finset (F × F)` be a nonempty set of nonzero plane coordinates whose pairwise
determinants `p₁.1 * p₂.2 - p₁.2 * p₂.1` are nonzero for distinct `p₁, p₂ ∈ S`. For any target
point `x : Fin m → F`, subset `G ⊆ F ^ m`, and deviation `η > 0`:
1. Every `p ∈ S` hits `G` on exactly `#G * q ^ m` planes `(u, v)`.
2. Every distinct pair `p₁ ≠ p₂ ∈ S` hits `G × G` on exactly `#G ^ 2` planes `(u, v)`.
3. The fraction of planes `(u, v)` on which fewer than `(#G / q ^ m - η) * #S` samples land in `G`
   is at most `(#G / q ^ m) / (#S * η ^ 2)`. -/
theorem planeSamples_agreement_chebyshev {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (x : Fin m → F) (G : Finset (Fin m → F))
    (S : Finset (F × F)) (hS_ne : S.Nonempty)
    (hS_nz : ∀ p ∈ S, p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hS_det : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    let q : ℝ := (Fintype.card F : ℝ)
    let PlaneSpace := (Fin m → F) × (Fin m → F)
    let hits (uv : PlaneSpace) : ℕ :=
      (S.filter fun p => x + p.1 • uv.1 + p.2 • uv.2 ∈ G).card
    (∀ p ∈ S,
      ((univ : Finset PlaneSpace).filter fun uv =>
        x + p.1 • uv.1 + p.2 • uv.2 ∈ G).card = #G * Fintype.card F ^ m) ∧
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      ((univ : Finset PlaneSpace).filter fun uv =>
        x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧
        x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G).card = #G ^ 2) ∧
    (let δG : ℝ := (#G : ℝ) / q ^ m
     let badPlanes := (univ : Finset PlaneSpace).filter fun uv =>
       (hits uv : ℝ) < (δG - η) * (#S : ℝ)
     (#badPlanes : ℝ) / (Fintype.card PlaneSpace : ℝ) ≤ δG / ((#S : ℝ) * η ^ 2)) := by
  intro q PlaneSpace hits
  have hMarg : ∀ p ∈ S,
      ((univ : Finset PlaneSpace).filter fun uv =>
        x + p.1 • uv.1 + p.2 • uv.2 ∈ G).card = #G * Fintype.card F ^ m := by
    intro p hp
    have hcard_prod : #(G ×ˢ (univ : Finset (Fin m → F))) = #G * Fintype.card F ^ m := by simp
    rw [← hcard_prod]
    rcases hS_nz p hp with hp1 | hp2
    · let margEqv : PlaneSpace ≃ PlaneSpace :=
        { toFun := fun uv => (x + p.1 • uv.1 + p.2 • uv.2, uv.2)
          invFun := fun yv => (p.1⁻¹ • (yv.1 - x - p.2 • yv.2), yv.2)
          left_inv := fun ⟨u, v⟩ => Prod.ext (funext fun j => by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : x j + p.1 * u j + p.2 * v j - x j - p.2 * v j = p.1 * u j := by ring
            rw [h1, inv_mul_cancel_left₀ hp1]) rfl
          right_inv := fun ⟨y, v⟩ => Prod.ext (funext fun j => by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [mul_inv_cancel_left₀ hp1]; ring) rfl }
      refine card_bij (fun uv _ => margEqv uv)
        (fun uv huv => mem_product.mpr ⟨(mem_filter.mp huv).2, mem_univ _⟩)
        (fun _ _ _ _ h => margEqv.injective h)
        (fun yv hyv => ⟨margEqv.symm yv, by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have heq : x + p.1 • (margEqv.symm yv).1 + p.2 • (margEqv.symm yv).2 = yv.1 :=
            congrArg Prod.fst (margEqv.apply_symm_apply yv)
          rw [heq]
          exact (mem_product.mp hyv).1, margEqv.apply_symm_apply yv⟩)
    · let margEqv : PlaneSpace ≃ PlaneSpace :=
        { toFun := fun uv => (x + p.1 • uv.1 + p.2 • uv.2, uv.1)
          invFun := fun yu => (yu.2, p.2⁻¹ • (yu.1 - x - p.1 • yu.2))
          left_inv := fun ⟨u, v⟩ => Prod.ext rfl (funext fun j => by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : x j + p.1 * u j + p.2 * v j - x j - p.1 * u j = p.2 * v j := by ring
            rw [h1, inv_mul_cancel_left₀ hp2])
          right_inv := fun ⟨y, u⟩ => Prod.ext (funext fun j => by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [mul_inv_cancel_left₀ hp2]; ring) rfl }
      refine card_bij (fun uv _ => margEqv uv)
        (fun uv huv => mem_product.mpr ⟨(mem_filter.mp huv).2, mem_univ _⟩)
        (fun _ _ _ _ h => margEqv.injective h)
        (fun yu hyu => ⟨margEqv.symm yu, by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have heq : x + p.1 • (margEqv.symm yu).1 + p.2 • (margEqv.symm yu).2 = yu.1 :=
            congrArg Prod.fst (margEqv.apply_symm_apply yu)
          rw [heq]
          exact (mem_product.mp hyu).1, margEqv.apply_symm_apply yu⟩)
  have hPair : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      ((univ : Finset PlaneSpace).filter fun uv =>
        x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧
        x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G).card = #G ^ 2 := by
    intro p₁ hp₁ p₂ hp₂ hne
    let pairEqv := twoPointLinearEquiv x (hS_det p₁ hp₁ p₂ hp₂ hne)
    have hgg : #(G ×ˢ G) = #G ^ 2 := by rw [card_product, sq]
    rw [← hgg]
    refine card_bij (fun uv _ => pairEqv uv)
      (fun uv huv => by
        rcases (mem_filter.mp huv).2 with ⟨h1, h2⟩
        exact mem_product.mpr ⟨h1, h2⟩)
      (fun _ _ _ _ h => pairEqv.injective h)
      (fun yy hyy => ⟨pairEqv.symm yy, by
        rcases mem_product.mp hyy with ⟨hy1, hy2⟩
        have hf1 : x + p₁.1 • (pairEqv.symm yy).1 + p₁.2 • (pairEqv.symm yy).2 = yy.1 :=
          congrArg Prod.fst (pairEqv.apply_symm_apply yy)
        have hf2 : x + p₂.1 • (pairEqv.symm yy).1 + p₂.2 • (pairEqv.symm yy).2 = yy.2 :=
          congrArg Prod.snd (pairEqv.apply_symm_apply yy)
        rw [mem_filter]
        exact ⟨mem_univ _, hf1.symm ▸ hy1, hf2.symm ▸ hy2⟩,
        pairEqv.apply_symm_apply yy⟩)
  refine ⟨hMarg, hPair, ?_⟩
  dsimp only
  set δG : ℝ := (#G : ℝ) / q ^ m
  have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
  have hPS_card : (Fintype.card PlaneSpace : ℝ) = q ^ (2 * m) := by
    dsimp only [PlaneSpace, q]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, two_mul, pow_add, Nat.cast_mul,
      Nat.cast_pow]
  have hPS_pos : 0 < (Fintype.card PlaneSpace : ℝ) := by rw [hPS_card]; positivity
  set μ : ℝ := δG * (#S : ℝ)
  have hsum_X : (∑ uv : PlaneSpace, (hits uv : ℝ)) = (Fintype.card PlaneSpace : ℝ) * μ := by
    have hrew : ∀ uv : PlaneSpace, (hits uv : ℝ) =
        ∑ p ∈ S, if x + p.1 • uv.1 + p.2 • uv.2 ∈ G then (1 : ℝ) else 0 := fun _ => by
      dsimp only [hits]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hrew]
    rw [sum_comm]
    have hper_p : ∀ p ∈ S,
        (∑ uv : PlaneSpace, if x + p.1 • uv.1 + p.2 • uv.2 ∈ G then (1 : ℝ) else 0) =
        (#G : ℝ) * q ^ m := by
      intro p hp
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hMarg p hp, Nat.cast_mul, Nat.cast_pow]
    rw [sum_congr rfl hper_p, sum_const, nsmul_eq_mul, hPS_card]
    dsimp only [μ, δG]
    rw [two_mul, pow_add]
    field_simp [ne_of_gt hqm_pos]
  have hsum_X2 : (∑ uv : PlaneSpace, (hits uv : ℝ) ^ 2) ≤
      (Fintype.card PlaneSpace : ℝ) * (μ + μ ^ 2) := by
    have hrew2 : ∀ uv : PlaneSpace, (hits uv : ℝ) ^ 2 =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧ x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G
          then (1 : ℝ) else 0 := by
      intro uv
      have h1 : (hits uv : ℝ) =
          ∑ p ∈ S, if x + p.1 • uv.1 + p.2 • uv.2 ∈ G then (1 : ℝ) else 0 := by
        dsimp only [hits]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rw [h1, sq, sum_mul]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p₂ _ => ?_
      by_cases c1 : x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G <;>
        by_cases c2 : x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G <;> simp [c1, c2]
    simp_rw [hrew2]
    rw [sum_comm]
    have hswap : (∑ p₁ ∈ S, ∑ uv : PlaneSpace, ∑ p₂ ∈ S,
        if x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧ x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G
        then (1 : ℝ) else 0) =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ uv : PlaneSpace,
          if x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧ x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G
          then (1 : ℝ) else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hswap]
    have hper_pp : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
        (∑ uv : PlaneSpace,
          if x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧ x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G
          then (1 : ℝ) else 0) ≤
        (if p₁ = p₂ then (#G : ℝ) * q ^ m else 0) + (#G : ℝ) ^ 2 := by
      intro p₁ hp₁ p₂ hp₂
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      by_cases hpp : p₁ = p₂
      · subst hpp
        have hsame : ((univ : Finset PlaneSpace).filter fun uv =>
            x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧ x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G) =
            (univ : Finset PlaneSpace).filter fun uv =>
              x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G := by ext uv; simp
        rw [hsame, hMarg p₁ hp₁, ite_eq_left rfl, Nat.cast_mul, Nat.cast_pow]
        linarith [sq_nonneg (#G : ℝ)]
      · rw [ite_eq_right hpp, zero_add, hPair p₁ hp₁ p₂ hp₂ hpp, Nat.cast_pow]
    calc
      (∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ uv : PlaneSpace,
          if x + p₁.1 • uv.1 + p₁.2 • uv.2 ∈ G ∧ x + p₂.1 • uv.1 + p₂.2 • uv.2 ∈ G
          then (1 : ℝ) else 0)
        ≤ ∑ p₁ ∈ S, ∑ p₂ ∈ S,
            ((if p₁ = p₂ then (#G : ℝ) * q ^ m else 0) + (#G : ℝ) ^ 2) :=
          sum_le_sum fun p₁ hp₁ => sum_le_sum fun p₂ hp₂ => hper_pp p₁ hp₁ p₂ hp₂
      _ = (Fintype.card PlaneSpace : ℝ) * (μ + μ ^ 2) := by
          simp_rw [sum_add_distrib]
          have hdiag : (∑ p₁ ∈ S, ∑ p₂ ∈ S,
              if p₁ = p₂ then (#G : ℝ) * q ^ m else 0) =
              (#S : ℝ) * ((#G : ℝ) * q ^ m) := by
            have hp : ∀ p₁ ∈ S,
                (∑ p₂ ∈ S, if p₁ = p₂ then (#G : ℝ) * q ^ m else 0) =
                (#G : ℝ) * q ^ m := fun p₁ hp₁ => by simp [hp₁]
            rw [sum_congr rfl hp, sum_const, nsmul_eq_mul]
          have hoff : (∑ _p₁ ∈ S, ∑ _p₂ ∈ S, (#G : ℝ) ^ 2) =
              (#S : ℝ) ^ 2 * (#G : ℝ) ^ 2 := by
            simp [sq, mul_assoc]
          rw [hdiag, hoff, hPS_card]
          dsimp only [μ, δG]
          rw [two_mul, pow_add]
          field_simp [ne_of_gt hqm_pos]
  have hvar : (∑ uv : PlaneSpace, ((hits uv : ℝ) - μ) ^ 2) ≤
      (Fintype.card PlaneSpace : ℝ) * μ := by
    have hexp : ∀ uv : PlaneSpace,
        ((hits uv : ℝ) - μ) ^ 2 = (hits uv : ℝ) ^ 2 - 2 * μ * (hits uv : ℝ) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum_X]
    linarith [hsum_X2,
      (show (Fintype.card PlaneSpace : ℝ) * (μ + μ ^ 2) -
        2 * μ * ((Fintype.card PlaneSpace : ℝ) * μ) +
        (Fintype.card PlaneSpace : ℝ) * μ ^ 2 =
        (Fintype.card PlaneSpace : ℝ) * μ by ring)]
  let badPlanes := (univ : Finset PlaneSpace).filter fun uv =>
    (hits uv : ℝ) < (δG - η) * (#S : ℝ)
  have hcheb : (#badPlanes : ℝ) * (η * (#S : ℝ)) ^ 2 ≤ (Fintype.card PlaneSpace : ℝ) * μ := by
    calc
      (#badPlanes : ℝ) * (η * (#S : ℝ)) ^ 2
        = ∑ _uv ∈ badPlanes, (η * (#S : ℝ)) ^ 2 := by simp
      _ ≤ ∑ uv ∈ badPlanes, ((hits uv : ℝ) - μ) ^ 2 := by
            refine sum_le_sum fun uv huv => ?_
            have hlt : (hits uv : ℝ) < (δG - η) * (#S : ℝ) := (mem_filter.mp huv).2
            have hdiff : η * (#S : ℝ) ≤ μ - (hits uv : ℝ) := by dsimp only [μ]; linarith
            have hsq := pow_le_pow_left₀ (by positivity) hdiff 2
            simpa only [show (μ - (hits uv : ℝ)) ^ 2 = ((hits uv : ℝ) - μ) ^ 2 by ring] using hsq
      _ ≤ ∑ uv : PlaneSpace, ((hits uv : ℝ) - μ) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ (Fintype.card PlaneSpace : ℝ) * μ := hvar
  rw [div_le_div_iff₀ hPS_pos (by positivity)]
  have hmul2 : ((#badPlanes : ℝ) * ((#S : ℝ) * η ^ 2)) * (#S : ℝ) ≤
      (δG * (Fintype.card PlaneSpace : ℝ)) * (#S : ℝ) := by
    have hl : ((#badPlanes : ℝ) * ((#S : ℝ) * η ^ 2)) * (#S : ℝ) =
        (#badPlanes : ℝ) * (η * (#S : ℝ)) ^ 2 := by ring
    have hr : (δG * (Fintype.card PlaneSpace : ℝ)) * (#S : ℝ) =
        (Fintype.card PlaneSpace : ℝ) * μ := by dsimp only [μ]; ring
    linarith
  exact le_of_mul_le_mul_right hmul2 hS_pos

/-- **Chebyshev agreement concentration on quadratic curves**: specializing
`planeSamples_agreement_chebyshev` to `{(t, t ^ 2) | t ∈ F \ {0}}`, the fraction of quadratic
curves `t ↦ x + t • u + t ^ 2 • v` through `x` with fewer than `(#G / q ^ m - η) * (q - 1)`
nonzero points in `G` is at most `(#G / q ^ m) / ((q - 1) * η ^ 2)`. -/
theorem quadCurve_agreement_chebyshev {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (x : Fin m → F) (G : Finset (Fin m → F)) {η : ℝ} (hη : 0 < η) :
    let q : ℝ := (Fintype.card F : ℝ)
    let CurveSpace := (Fin m → F) × (Fin m → F)
    let Tset : Finset F := univ.erase 0
    let curveHits (uv : CurveSpace) : ℕ :=
      (Tset.filter fun t => x + t • uv.1 + (t ^ 2) • uv.2 ∈ G).card
    let δG : ℝ := (#G : ℝ) / q ^ m
    let badCurves := (univ : Finset CurveSpace).filter fun uv =>
      (curveHits uv : ℝ) < (δG - η) * (q - 1)
    (#badCurves : ℝ) / (Fintype.card CurveSpace : ℝ) ≤ δG / ((q - 1) * η ^ 2) := by
  intro q CurveSpace Tset curveHits δG badCurves
  let S : Finset (F × F) := Tset.image fun t => (t, t ^ 2)
  have hinjS : Function.Injective (fun t : F => (t, t ^ 2)) := fun _ _ h => (Prod.mk.inj h).1
  have hS_card : #S = Fintype.card F - 1 := by
    dsimp only [S, Tset]
    rw [card_image_of_injective _ hinjS, card_erase_of_mem (mem_univ 0), card_univ]
  have hS_card_r : (#S : ℝ) = q - 1 := by
    rw [hS_card, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hS_ne : S.Nonempty := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact card_pos.mp (by omega)
  have hS_nz : ∀ p ∈ S, p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    intro p hp
    rcases mem_image.mp hp with ⟨t, ht, rfl⟩
    exact Or.inl (ne_of_mem_erase ht)
  have hS_det : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases mem_image.mp hp₁ with ⟨t₁, ht₁, rfl⟩
    rcases mem_image.mp hp₂ with ⟨t₂, ht₂, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
    have hfac : t₁ * t₂ ^ 2 - t₁ ^ 2 * t₂ = t₁ * t₂ * (t₂ - t₁) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (ne_of_mem_erase ht₁) (ne_of_mem_erase ht₂))
      (sub_ne_zero.mpr htne.symm)
  have hCheb := (planeSamples_agreement_chebyshev x G S hS_ne hS_nz hS_det hη).2.2
  have hhits_eq : ∀ uv : CurveSpace,
      (S.filter fun p => x + p.1 • uv.1 + p.2 • uv.2 ∈ G).card = curveHits uv := by
    intro uv
    dsimp only [S, curveHits]
    rw [filter_image, card_image_of_injective _ hinjS]
  dsimp only at hCheb
  simp_rw [hhits_eq, hS_card_r] at hCheb
  exact hCheb

/-- **Chebyshev agreement concentration on a random affine line inside a random plane**:
specializing `planeSamples_agreement_chebyshev` to `{(1, t) | t ∈ F}`, the fraction of planes
`(u, v)` on which the shifted line `t ↦ (x + u) + t • v` has fewer than `(#G / q ^ m - η) * q`
points in `G` is at most `(#G / q ^ m) / (q * η ^ 2)`. -/
theorem affinePlane_line_agreement_chebyshev {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (x : Fin m → F) (G : Finset (Fin m → F)) {η : ℝ} (hη : 0 < η) :
    let q : ℝ := (Fintype.card F : ℝ)
    let PlaneSpace := (Fin m → F) × (Fin m → F)
    let lineHits (uv : PlaneSpace) : ℕ :=
      ((univ : Finset F).filter fun t => x + uv.1 + t • uv.2 ∈ G).card
    let δG : ℝ := (#G : ℝ) / q ^ m
    let badPlanes := (univ : Finset PlaneSpace).filter fun uv =>
      (lineHits uv : ℝ) < (δG - η) * q
    (#badPlanes : ℝ) / (Fintype.card PlaneSpace : ℝ) ≤ δG / (q * η ^ 2) := by
  intro q PlaneSpace lineHits δG badPlanes
  let S : Finset (F × F) := (univ : Finset F).image fun t => (1, t)
  have hinjS : Function.Injective (fun t : F => ((1 : F), t)) := fun _ _ h => (Prod.mk.inj h).2
  have hS_card : #S = Fintype.card F := by
    dsimp only [S]
    rw [card_image_of_injective _ hinjS, card_univ]
  have hS_ne : S.Nonempty := card_pos.mp (hS_card ▸ Fintype.card_pos)
  have hS_nz : ∀ p ∈ S, p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    intro p hp
    rcases mem_image.mp hp with ⟨_, _, rfl⟩
    exact Or.inl one_ne_zero
  have hS_det : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁.1 * p₂.2 - p₁.2 * p₂.1 ≠ 0 := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases mem_image.mp hp₁ with ⟨t₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨t₂, _, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
    simp only [one_mul, mul_one]
    exact sub_ne_zero.mpr htne.symm
  have hCheb := (planeSamples_agreement_chebyshev x G S hS_ne hS_nz hS_det hη).2.2
  have hhits_eq : ∀ uv : PlaneSpace,
      (S.filter fun p => x + p.1 • uv.1 + p.2 • uv.2 ∈ G).card = lineHits uv := by
    intro uv
    dsimp only [S, lineHits]
    rw [filter_image, card_image_of_injective _ hinjS]
    simp only [one_smul]
  dsimp only at hCheb
  simp_rw [hhits_eq, hS_card] at hCheb
  exact hCheb

end PlaneAndCurveRestrictions

/-! ## 4. Univariate list-decoding consistency checks and local curve recovery -/

section ConsistencyAndLocalCurveDecoding

/-- Lift a univariate polynomial `h : Polynomial F` into `MvPolynomial (Fin 1) F`. -/
@[expose] noncomputable def uniToMvPoly1 {F : Type*} [CommSemiring F]
    (h : Polynomial F) : MvPolynomial (Fin 1) F :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) h

private theorem eval_uniToMvPoly1 {F : Type*} [CommSemiring F]
    (h : Polynomial F) (x : Fin 1 → F) :
    MvPolynomial.eval x (uniToMvPoly1 h) = h.eval (x 0) := by
  unfold uniToMvPoly1
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial k c => simp [Polynomial.eval₂_monomial]

private theorem totalDegree_uniToMvPoly1_le {F : Type*} [CommSemiring F]
    (h : Polynomial F) : (uniToMvPoly1 h).totalDegree ≤ h.natDegree := by
  classical
  conv_lhs =>
    unfold uniToMvPoly1
    rw [h.as_sum_range' (h.natDegree + 1) (Nat.lt_succ_self _), Polynomial.eval₂_finsetSum]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
  rw [Polynomial.eval₂_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc
    k * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F).totalDegree
      ≤ k * 1 := Nat.mul_le_mul_left k (MvPolynomial.totalDegree_X_le (0 : Fin 1))
    _ = k := Nat.mul_one k
    _ ≤ h.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)

private theorem uniToMvPoly1_injective {F : Type*} [CommSemiring F] :
    Function.Injective (@uniToMvPoly1 F _) := by
  intro h₁ h₂ heq
  ext k
  have hc : ∀ h : Polynomial F,
      (uniToMvPoly1 h).coeff (Finsupp.single 0 k) = h.coeff k := by
    intro h
    classical
    let N := max h.natDegree k + 1
    conv_lhs =>
      unfold uniToMvPoly1
      rw [h.as_sum_range' N (by omega), Polynomial.eval₂_finsetSum, MvPolynomial.coeff_sum]
    simp_rw [Polynomial.eval₂_monomial]
    have hmon : ∀ j, MvPolynomial.C (h.coeff j) * MvPolynomial.X (0 : Fin 1) ^ j =
        MvPolynomial.monomial (Finsupp.single 0 j) (h.coeff j) := fun j => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hmon, MvPolynomial.coeff_monomial]
    rw [sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : Finsupp.single (0 : Fin 1) j ≠ Finsupp.single 0 k := fun hs =>
        hjk (by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) hs)
      exact ite_eq_right hne
    · intro hnot
      exact absurd (mem_range.mpr (by dsimp only [N]; omega)) hnot
  rw [← hc h₁, ← hc h₂, heq]

/-- **Univariate Sudan list-decoding completeness along an affine line**: if `P` has total degree
at most `d ≥ 1` and agrees with `g` at more than `D` points of the line `t ↦ x + t • v` with
`2 * d * |F| < (D + 1) * (D + 2)`, then `P.restrictAffineLine x v` appears in
`Cslib.Code.sudan id (fun t => g (x + t • v)) (d + 1) D`, and the list has size at most `D / d`. -/
theorem restrictAffineLine_mem_sudan_of_agree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} (hd : 1 ≤ d) (hD : 2 * d * Fintype.card F < (D + 1) * (D + 2))
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ d) (g : (Fin m → F) → F)
    (x v : Fin m → F) (hAgree : D < #{t : F | MvPolynomial.eval (x + t • v) P = g (x + t • v)}) :
    P.restrictAffineLine x v ∈ sudan id (fun t => g (x + t • v)) (d + 1) D ∧
      #(sudan id (fun t => g (x + t • v)) (d + 1) D) * d ≤ D := by
  have hk : 2 ≤ d + 1 := by omega
  have hmem := (mem_sudan_iff_of_lt (α := (id : F → F)) (w := fun t => g (x + t • v))
    Function.injective_id hk (by simpa only [Nat.add_sub_cancel] using hD)
    (P := P.restrictAffineLine x v)).mpr
  have hdeg_lt : (P.restrictAffineLine x v).degree < (d + 1 : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr (Nat.lt_succ_of_le ((P.natDegree_restrictAffineLine_le x v).trans hP)))
  have hag : D < #{t : F | (P.restrictAffineLine x v).eval t = g (x + t • v)} := by
    simpa only [MvPolynomial.eval_restrictAffineLine] using hAgree
  refine ⟨hmem ⟨hdeg_lt, hag⟩, ?_⟩
  simpa only [Nat.add_sub_cancel] using card_sudan_mul_le (α := id) (w := fun t => g (x + t • v))
    (k := d + 1) (D := D)

/-- **Univariate Sudan list-decoding completeness along a quadratic curve**: if `P` has total
degree at most `d ≥ 1` and agrees with `g` at more than `D` points of the quadratic curve
`t ↦ x + t • u + t ^ 2 • v` with `4 * d * |F| < (D + 1) * (D + 2)`, then
`restrictQuadCurve P x u v` appears in
`Cslib.Code.sudan id (fun t => g (x + t • u + t ^ 2 • v)) (2 * d + 1) D`, and the list has
size at most `D / (2 * d)`. -/
theorem restrictQuadCurve_mem_sudan_of_agree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} (hd : 1 ≤ d) (hD : 2 * (2 * d) * Fintype.card F < (D + 1) * (D + 2))
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ d) (g : (Fin m → F) → F)
    (x u v : Fin m → F)
    (hAgree : D < #{t : F | MvPolynomial.eval (x + t • u + (t ^ 2) • v) P =
      g (x + t • u + (t ^ 2) • v)}) :
    restrictQuadCurve P x u v ∈
      sudan id (fun t => g (x + t • u + (t ^ 2) • v)) (2 * d + 1) D ∧
      #(sudan id (fun t => g (x + t • u + (t ^ 2) • v)) (2 * d + 1) D) * (2 * d) ≤ D := by
  have hk : 2 ≤ 2 * d + 1 := by omega
  have hmem := (mem_sudan_iff_of_lt (α := (id : F → F))
    (w := fun t => g (x + t • u + (t ^ 2) • v)) Function.injective_id hk
    (by simpa only [Nat.add_sub_cancel] using hD) (P := restrictQuadCurve P x u v)).mpr
  have hdeg_le : (restrictQuadCurve P x u v).natDegree ≤ 2 * d :=
    (natDegree_restrictQuadCurve_le P x u v).trans (Nat.mul_le_mul_left 2 hP)
  have hdeg_lt : (restrictQuadCurve P x u v).degree < (2 * d + 1 : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hdeg_le))
  have hag : D < #{t : F | (restrictQuadCurve P x u v).eval t =
      g (x + t • u + (t ^ 2) • v)} := by
    simpa only [eval_restrictQuadCurve] using hAgree
  refine ⟨hmem ⟨hdeg_lt, hag⟩, ?_⟩
  simpa only [Nat.add_sub_cancel] using card_sudan_mul_le (α := id)
    (w := fun t => g (x + t • u + (t ^ 2) • v)) (k := 2 * d + 1) (D := D)

/-- **Plane-line consistency check**: if a bivariate candidate `Q : MvPolynomial (Fin 2) F` of
total degree at most `d` and a univariate candidate `h : Polynomial F` of degree at most `d` agree
on strictly more than `d` points along a line `a + t • b` in the plane, then `Q`'s restriction to
that line equals `h` identically (and in particular `Q(a) = h(0)`). -/
theorem plane_line_consistency_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} {Q : MvPolynomial (Fin 2) F} {h : Polynomial F}
    (hQ : Q.totalDegree ≤ d) (hh : h.natDegree ≤ d) (a b : Fin 2 → F)
    (hAgree : d < #{t : F | MvPolynomial.eval (a + t • b) Q = h.eval t}) :
    Q.restrictAffineLine a b = h ∧ MvPolynomial.eval a Q = h.eval 0 := by
  have hdegQ : (Q.restrictAffineLine a b).natDegree ≤ d :=
    (Q.natDegree_restrictAffineLine_le a b).trans hQ
  have heq : Q.restrictAffineLine a b = h := by
    by_contra hne
    have hle := card_filter_eval_eq_eval_le (α := (id : F → F)) Function.injective_id hdegQ hh hne
    simp only [id_eq, MvPolynomial.eval_restrictAffineLine] at hle
    omega
  refine ⟨heq, ?_⟩
  have h0 := congrArg (fun p : Polynomial F => p.eval 0) heq
  simpa only [MvPolynomial.eval_restrictAffineLine, zero_smul, add_zero] using h0

/-- **Univariate list anchor-consistency bound**: given a candidate list `L : Finset (Polynomial F)`
of polynomials of degree at most `d` containing `h₀`, at most `d * (#L - 1)` field points `τ`
have a distinct rival `h ∈ L` agreeing with `h₀` at `τ`. Equivalently, testing consistency with
the advice `h₀.eval τ` uniquely recovers `h₀` for all remaining anchors `τ`. -/
theorem card_anchor_collisions_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (L : Finset (Polynomial F)) (hDeg : ∀ h ∈ L, h.natDegree ≤ d)
    {h₀ : Polynomial F} (hh₀ : h₀ ∈ L) :
    #{τ : F | ∃ h ∈ L, h ≠ h₀ ∧ h.eval τ = h₀.eval τ} ≤ d * (#L - 1) := by
  have hsub : ({τ : F | ∃ h ∈ L, h ≠ h₀ ∧ h.eval τ = h₀.eval τ} : Finset F) ⊆
      (L.erase h₀).biUnion fun h => (univ : Finset F).filter fun τ => h.eval τ = h₀.eval τ := by
    intro τ hτ
    rcases (mem_filter.mp hτ).2 with ⟨h, hhL, hne, hev⟩
    exact mem_biUnion.mpr ⟨h, mem_erase.mpr ⟨hne, hhL⟩, mem_filter.mpr ⟨mem_univ τ, hev⟩⟩
  calc
    #{τ : F | ∃ h ∈ L, h ≠ h₀ ∧ h.eval τ = h₀.eval τ}
      ≤ #((L.erase h₀).biUnion fun h => (univ : Finset F).filter fun τ =>
          h.eval τ = h₀.eval τ) := card_le_card hsub
    _ ≤ ∑ h ∈ L.erase h₀, #{τ : F | h.eval τ = h₀.eval τ} := card_biUnion_le
    _ ≤ ∑ _h ∈ L.erase h₀, d := sum_le_sum fun h hh =>
          card_filter_eval_eq_eval_le (α := (id : F → F)) Function.injective_id
            (hDeg h (mem_of_mem_erase hh)) (hDeg h₀ hh₀) (ne_of_mem_erase hh)
    _ = d * (#L - 1) := by
          rw [sum_const, card_erase_of_mem hh₀, smul_eq_mul, Nat.mul_comm]

/-- **Local quadratic-curve list-decoding error and agreement bound**:
let `P : MvPolynomial (Fin m) F` have total degree at most `d` with `1 ≤ d` and `2 * d ≤ |F|`,
and suppose a received oracle `g : (Fin m → F) → F` agrees with `P` on at least `δ * |F| ^ m`
inputs. For every target point `x : Fin m → F` and deviation `η > 0`:
1. At most a `1 / ((q - 1) * η ^ 2)` fraction of quadratic curves `(u, v)` through `x` fail to
   achieve `(δ - η) * (q - 1)` agreements on nonzero points `t ≠ 0`.
2. On every good curve `(u, v)`, `q_true = restrictQuadCurve P x u v` has `natDegree ≤ 2 * d`,
   evaluates at `0` to `MvPolynomial.eval x P`, agrees with `t ↦ g (x + t • u + t ^ 2 • v)` on
   at least `(δ - η) * (q - 1)` points, appears in `Cslib.Code.sudan` whenever Sudan's threshold
   holds, satisfies the Johnson list-size bound whenever `√(2 * d / q) < (δ - η) * (1 - 1 / q)`,
   and any degree-`≤ 2 * d` candidate list `L` containing `q_true` has at most `2 * d * (#L - 1)`
   ambiguous anchor points `τ ∈ F`. -/
theorem local_quadCurve_list_decoding {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (hd : 1 ≤ d) (h2dq : 2 * d ≤ Fintype.card F)
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ d)
    (g : (Fin m → F) → F) {δ η : ℝ}
    (hAgreeG : δ * ((Fintype.card F : ℝ) ^ m) ≤ (mvPolyAgreeCount P g : ℝ))
    (hη : 0 < η) (x : Fin m → F) :
    let q : ℝ := (Fintype.card F : ℝ)
    let G := (univ : Finset (Fin m → F)).filter fun y => MvPolynomial.eval y P = g y
    let CurveSpace := (Fin m → F) × (Fin m → F)
    let curveOracle (uv : CurveSpace) (t : F) : F := g (x + t • uv.1 + (t ^ 2) • uv.2)
    let badCurves := (univ : Finset CurveSpace).filter fun uv =>
      (((univ.erase (0 : F)).filter fun t =>
          x + t • uv.1 + (t ^ 2) • uv.2 ∈ G).card : ℝ) < (δ - η) * (q - 1)
    ((#badCurves : ℝ) / (Fintype.card CurveSpace : ℝ) ≤ 1 / ((q - 1) * η ^ 2)) ∧
    (∀ uv : CurveSpace, uv ∉ badCurves →
      let q_true := restrictQuadCurve P x uv.1 uv.2
      q_true.natDegree ≤ 2 * d ∧
      q_true.eval 0 = MvPolynomial.eval x P ∧
      (δ - η) * (q - 1) ≤ (#{t : F | q_true.eval t = curveOracle uv t} : ℝ) ∧
      (∀ D : ℕ, (D : ℝ) < (δ - η) * (q - 1) →
        2 * (2 * d) * Fintype.card F < (D + 1) * (D + 2) →
        q_true ∈ sudan id (curveOracle uv) (2 * d + 1) D) ∧
      (Real.sqrt (((2 * d : ℕ) : ℝ) / q) < (δ - η) * (1 - 1 / q) →
        ∀ {M : ℕ} (cand : Fin M → Polynomial F),
          Function.Injective cand →
          (∀ j : Fin M, (cand j).natDegree ≤ 2 * d) →
          (∀ j : Fin M, (δ - η) * (q - 1) ≤
            (#{t : F | (cand j).eval t = curveOracle uv t} : ℝ)) →
          (M : ℝ) ≤ (1 - ((2 * d : ℕ) : ℝ) / q) /
            ((((δ - η) * (1 - 1 / q)) ^ 2) - ((2 * d : ℕ) : ℝ) / q)) ∧
      (∀ L : Finset (Polynomial F), (∀ h ∈ L, h.natDegree ≤ 2 * d) → q_true ∈ L →
        #{τ : F | ∃ h ∈ L, h ≠ q_true ∧ h.eval τ = q_true.eval τ} ≤ 2 * d * (#L - 1))) := by
  intro q G CurveSpace curveOracle badCurves
  have hq2_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2_nat
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hCheb := quadCurve_agreement_chebyshev x G hη
  set δG : ℝ := (#G : ℝ) / q ^ m
  have hδ_le_δG : δ ≤ δG := by
    dsimp only [δG]
    rw [le_div_iff₀ (pow_pos hq_pos _)]
    simpa only [G, mvPolyAgreeCount, q] using hAgreeG
  have hδG_le_1 : δG ≤ 1 := by
    dsimp only [δG]
    rw [div_le_one (pow_pos hq_pos _)]
    have hcard : #G ≤ Fintype.card F ^ m := by simpa using card_le_univ G
    have hq_pow : q ^ m = ((Fintype.card F ^ m : ℕ) : ℝ) := by dsimp only [q]; rw [Nat.cast_pow]
    rw [hq_pow]
    exact_mod_cast hcard
  have hbad_sub : badCurves ⊆ (univ : Finset CurveSpace).filter fun uv =>
      (((univ.erase (0 : F)).filter fun t =>
          x + t • uv.1 + (t ^ 2) • uv.2 ∈ G).card : ℝ) < (δG - η) * (q - 1) := by
    intro uv huv
    refine mem_filter.mpr ⟨mem_univ uv, ?_⟩
    have hlt := (mem_filter.mp huv).2
    nlinarith [hδ_le_δG, hq1_pos]
  have : Nonempty CurveSpace := ⟨(0, 0)⟩
  have hCS_pos : 0 < (Fintype.card CurveSpace : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPart1 : (#badCurves : ℝ) / (Fintype.card CurveSpace : ℝ) ≤ 1 / ((q - 1) * η ^ 2) := by
    calc
      (#badCurves : ℝ) / (Fintype.card CurveSpace : ℝ)
        ≤ (((univ : Finset CurveSpace).filter fun uv =>
            (((univ.erase (0 : F)).filter fun t =>
              x + t • uv.1 + (t ^ 2) • uv.2 ∈ G).card : ℝ) < (δG - η) * (q - 1)).card : ℝ) /
            (Fintype.card CurveSpace : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hbad_sub) (le_of_lt hCS_pos)
      _ ≤ δG / ((q - 1) * η ^ 2) := hCheb
      _ ≤ 1 / ((q - 1) * η ^ 2) := div_le_div_of_nonneg_right hδG_le_1 (by positivity)
  refine ⟨hPart1, ?_⟩
  intro uv huv_good
  set q_true := restrictQuadCurve P x uv.1 uv.2
  have hdeg_true : q_true.natDegree ≤ 2 * d :=
    (natDegree_restrictQuadCurve_le P x uv.1 uv.2).trans (Nat.mul_le_mul_left 2 hP)
  have heval0 : q_true.eval 0 = MvPolynomial.eval x P :=
    eval_restrictQuadCurve_zero P x uv.1 uv.2
  have hge_hits : (δ - η) * (q - 1) ≤
      (((univ.erase (0 : F)).filter fun t => x + t • uv.1 + (t ^ 2) • uv.2 ∈ G).card : ℝ) := by
    by_contra hlt
    exact huv_good (mem_filter.mpr ⟨mem_univ uv, lt_of_not_ge hlt⟩)
  have hsub_agree : ((univ.erase (0 : F)).filter fun t =>
      x + t • uv.1 + (t ^ 2) • uv.2 ∈ G) ⊆
      (univ : Finset F).filter fun t => q_true.eval t = curveOracle uv t := by
    intro t ht
    have hmemG := (mem_filter.mp ht).2
    have heqG := (mem_filter.mp hmemG).2
    refine mem_filter.mpr ⟨mem_univ t, ?_⟩
    dsimp only [q_true, curveOracle]
    rw [eval_restrictQuadCurve, heqG]
  have hag_true : (δ - η) * (q - 1) ≤ (#{t : F | q_true.eval t = curveOracle uv t} : ℝ) :=
    le_trans hge_hits (by exact_mod_cast card_le_card hsub_agree)
  refine ⟨hdeg_true, heval0, hag_true, ?_, ?_, ?_⟩
  · intro D hD_lt hD_sudan
    have hD_nat : D < #{t : F | MvPolynomial.eval (x + t • uv.1 + (t ^ 2) • uv.2) P =
        curveOracle uv t} := by
      have hlt_r : (D : ℝ) < (#{t : F | q_true.eval t = curveOracle uv t} : ℝ) :=
        lt_of_lt_of_le hD_lt hag_true
      have hlt_n : D < #{t : F | q_true.eval t = curveOracle uv t} := by exact_mod_cast hlt_r
      simpa only [q_true, eval_restrictQuadCurve] using hlt_n
    exact (restrictQuadCurve_mem_sudan_of_agree hd hD_sudan hP g x uv.1 uv.2 hD_nat).1
  · intro hsqrt M cand hInjC hDegC hAgC
    set δ_c : ℝ := (δ - η) * (1 - 1 / q)
    have hδc_pos : 0 < δ_c := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt
    let pMv : Fin M → MvPolynomial (Fin 1) F := fun j => uniToMvPoly1 (cand j)
    have hpMv_inj : Function.Injective pMv := fun _ _ h => hInjC (uniToMvPoly1_injective h)
    have hpMv_deg : ∀ j : Fin M, (pMv j).totalDegree ≤ 2 * d := fun j =>
      (totalDegree_uniToMvPoly1_le (cand j)).trans (hDegC j)
    let f1 : (Fin 1 → F) → F := fun z => curveOracle uv (z 0)
    have hpMv_agree : ∀ j : Fin M, δ_c * (q ^ 1) ≤ (mvPolyAgreeCount (pMv j) f1 : ℝ) := by
      intro j
      have hcard_eq : mvPolyAgreeCount (pMv j) f1 =
          #{t : F | (cand j).eval t = curveOracle uv t} := by
        unfold mvPolyAgreeCount
        refine card_bij (fun z _ => z 0)
          (fun z hz => by
            have heq := (mem_filter.mp hz).2
            rw [eval_uniToMvPoly1] at heq
            exact mem_filter.mpr ⟨mem_univ _, heq⟩)
          (fun _ _ _ _ h => funext fun i => by fin_cases i; exact h)
          (fun t ht => ⟨fun _ => t, mem_filter.mpr ⟨mem_univ _, by
            rw [eval_uniToMvPoly1]; exact (mem_filter.mp ht).2⟩, rfl⟩)
      have hδc_q : δ_c * (q ^ 1) = (δ - η) * (q - 1) := by
        dsimp only [δ_c]; rw [pow_one]; field_simp [ne_of_gt hq_pos]
      rw [hcard_eq, hδc_q]
      exact hAgC j
    exact (reedMuller_list_bounds (F := F) (n := 1) (d := 2 * d) (m := M)
      le_rfl h2dq pMv hpMv_inj hpMv_deg f1 hδc_pos hpMv_agree).2.2 hsqrt
  · intro L hLDeg hq_mem
    exact card_anchor_collisions_le L hLDeg hq_mem

/-- **Ambiguity converse at agreement `1 / 2`**: for any `1 ≤ m` and `1 ≤ d`, there exist two
degree-`≤ d` polynomials `P₀, P₁`, a point `x_star` where `P₀(x_star) ≠ P₁(x_star)`, and a single
received oracle `g` with which both `P₀` and `P₁` agree on at least `|F| ^ m / 2` inputs. Thus
unique self-correction is impossible at agreement `1 / 2` and list-decoding is necessary. -/
theorem unique_self_correction_impossible_at_half {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) :
    ∃ (P₀ P₁ : MvPolynomial (Fin m) F) (x_star : Fin m → F) (g : (Fin m → F) → F),
      P₀.totalDegree ≤ d ∧ P₁.totalDegree ≤ d ∧
      MvPolynomial.eval x_star P₀ ≠ MvPolynomial.eval x_star P₁ ∧
      Fintype.card F ^ m / 2 ≤ mvPolyAgreeCount P₀ g ∧
      Fintype.card F ^ m / 2 ≤ mvPolyAgreeCount P₁ g ∧
      ¬∃ y : F, y = MvPolynomial.eval x_star P₀ ∧ y = MvPolynomial.eval x_star P₁ := by
  let i0 : Fin m := ⟨0, hm⟩
  let P₀ : MvPolynomial (Fin m) F := 0
  let P₁ : MvPolynomial (Fin m) F := MvPolynomial.X i0
  let x_star : Fin m → F := fun _ => 1
  let eqv : (Fin m → F) ≃ Fin (Fintype.card F ^ m) := Fintype.equivFinOfCardEq (by simp)
  let half : ℕ := Fintype.card F ^ m / 2
  let g : (Fin m → F) → F := fun x => if (eqv x).val < half then 0 else MvPolynomial.eval x P₁
  have hP₁_deg : P₁.totalDegree ≤ d := (MvPolynomial.totalDegree_X_le i0).trans hd1
  let S₀ : Finset (Fin m → F) := univ.filter fun x => (eqv x).val < half
  let S₁ : Finset (Fin m → F) := univ.filter fun x => ¬((eqv x).val < half)
  have hS₀_card : #S₀ = half := by
    have hle : half ≤ Fintype.card F ^ m := Nat.div_le_self _ 2
    rw [← Fintype.card_fin half, ← card_univ]
    refine card_bij (fun x hx => (⟨(eqv x).val, (mem_filter.mp hx).2⟩ : Fin half))
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => eqv.injective (Fin.ext (Fin.mk.inj h)))
      (fun idx _ => ⟨eqv.symm ⟨idx.val, lt_of_lt_of_le idx.isLt hle⟩,
        mem_filter.mpr ⟨mem_univ _, by simp⟩, by simp⟩)
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
    (p := fun x => (eqv x).val < half)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
  change #S₀ + #S₁ = Fintype.card F ^ m at hpart
  refine ⟨P₀, P₁, x_star, g, by simp [P₀], hP₁_deg, by simp [P₀, P₁, x_star], ?_, ?_, ?_⟩
  · have hsub : S₀ ⊆ (univ : Finset (Fin m → F)).filter
        (fun x => MvPolynomial.eval x P₀ = g x) := fun x hx => by
      have hlt := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ x, by simp [P₀, g, hlt]⟩
    calc
      half = #S₀ := hS₀_card.symm
      _ ≤ mvPolyAgreeCount P₀ g := card_le_card hsub
  · have hsub : S₁ ⊆ (univ : Finset (Fin m → F)).filter
        (fun x => MvPolynomial.eval x P₁ = g x) := fun x hx => by
      have hnlt := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ x, by simp [g, hnlt]⟩
    have hhalf_le : half ≤ #S₁ := by dsimp only [half] at hS₀_card ⊢; omega
    exact hhalf_le.trans (card_le_card hsub)
  · rintro ⟨y, h0, h1⟩
    have : (0 : F) = 1 := by simpa [P₀, P₁, x_star] using h0.symm.trans h1
    exact zero_ne_one this

end ConsistencyAndLocalCurveDecoding

/-! ## 5. Coordinate-extension reconstruction and slice interpolation -/

section CoordinateExtension

/-- Concatenate an `i`-coordinate prefix and an `(n - i)`-coordinate suffix into `Fin n → α`. -/
@[expose] def joinVec {α : Type*} {n i : ℕ} (hi : i ≤ n) (r : Fin i → α) (s : Fin (n - i) → α) :
    Fin n → α :=
  fun k => if h : k.val < i then r ⟨k.val, h⟩ else s ⟨k.val - i, by omega⟩

/-- Bijection between `(Fin i → α) × (Fin (n - i) → α)` and `Fin n → α`. -/
def joinVecEquiv (α : Type*) {n i : ℕ} (hi : i ≤ n) :
    ((Fin i → α) × (Fin (n - i) → α)) ≃ (Fin n → α) where
  toFun p := joinVec hi p.1 p.2
  invFun x := (fun k => x ⟨k.val, Nat.lt_of_lt_of_le k.isLt hi⟩,
               fun l => x ⟨i + l.val, by omega⟩)
  left_inv := by
    rintro ⟨r, s⟩
    refine Prod.ext (funext fun k => by simp [joinVec, k.isLt]) (funext fun l => ?_)
    have hnot : ¬(i + l.val < i) := by omega
    simp [joinVec, hnot]
  right_inv x := by
    funext k
    by_cases h : k.val < i
    · simp [joinVec, h]
    · simp only [joinVec, dite_eq_right h]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- **Markov good-suffix bound**: if `G ⊆ F ^ n` has density at least `1 / q + ε` (`ε > 0`), then
at least `(ε / 2) * q ^ (n - i)` suffixes `s : Fin (n - i) → F` retain conditional agreement at
least `(1 / q + ε / 2) * q ^ i` over prefixes `r : Fin i → F`. -/
theorem linear_good_suffix_markov {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    {n i : ℕ} (hi : i ≤ n) (G : Finset (Fin n → F)) {ε : ℝ} (hε : 0 < ε)
    (hG : (1 / (Fintype.card F : ℝ) + ε) * ((Fintype.card F : ℝ) ^ n) ≤ (#G : ℝ)) :
    let q : ℝ := (Fintype.card F : ℝ)
    let goodSuf := (univ : Finset (Fin (n - i) → F)).filter fun s =>
      (1 / q + ε / 2) * (q ^ i) ≤ (#{r : Fin i → F | joinVec hi r s ∈ G} : ℝ)
    (ε / 2) * (q ^ (n - i)) ≤ (#goodSuf : ℝ) := by
  intro q goodSuf
  have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hqi_pos : 0 < q ^ i := pow_pos hq_pos i
  let cnt (s : Fin (n - i) → F) : ℝ := (#{r : Fin i → F | joinVec hi r s ∈ G} : ℝ)
  have hcnt_le : ∀ s, cnt s ≤ q ^ i := fun s => by
    dsimp only [cnt, q]
    have hle : #{r : Fin i → F | joinVec hi r s ∈ G} ≤ Fintype.card F ^ i :=
      (card_filter_le _ _).trans (by simp)
    exact_mod_cast hle
  have hsum_cnt : (∑ s : Fin (n - i) → F, cnt s) = (#G : ℝ) := by
    dsimp only [cnt]
    rw [← Nat.cast_sum]
    congr 1
    have hprod : #G = ((univ : Finset ((Fin i → F) × (Fin (n - i) → F))).filter
        fun p => joinVec hi p.1 p.2 ∈ G).card := by
      refine card_bij (fun x _ => (joinVecEquiv F hi).symm x)
        (fun x hx => by
          simp only [mem_filter, mem_univ, true_and]
          change (joinVecEquiv F hi) ((joinVecEquiv F hi).symm x) ∈ G
          rwa [Equiv.apply_symm_apply])
        (fun _ _ _ _ h => (joinVecEquiv F hi).symm.injective h)
        (fun p hp => ⟨joinVec hi p.1 p.2, (mem_filter.mp hp).2,
          (joinVecEquiv F hi).symm_apply_apply p⟩)
    rw [hprod, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  have hsplit := (sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n - i) → F)))
    (p := fun s => (1 / q + ε / 2) * (q ^ i) ≤ cnt s) (f := cnt)).symm
  have hgood_ub : (∑ s ∈ goodSuf, cnt s) ≤ (#goodSuf : ℝ) * (q ^ i) := by
    calc
      (∑ s ∈ goodSuf, cnt s) ≤ ∑ _s ∈ goodSuf, q ^ i := sum_le_sum fun s _ => hcnt_le s
      _ = (#goodSuf : ℝ) * (q ^ i) := by simp
  let badSuf := (univ : Finset (Fin (n - i) → F)).filter
    fun s => ¬((1 / q + ε / 2) * (q ^ i) ≤ cnt s)
  have hbad_ub : (∑ s ∈ badSuf, cnt s) ≤ (#badSuf : ℝ) * ((1 / q + ε / 2) * (q ^ i)) := by
    calc
      (∑ s ∈ badSuf, cnt s) ≤ ∑ _s ∈ badSuf, (1 / q + ε / 2) * (q ^ i) :=
        sum_le_sum fun s hs => le_of_not_ge (mem_filter.mp hs).2
      _ = (#badSuf : ℝ) * ((1 / q + ε / 2) * (q ^ i)) := by simp
  have hcard_part : (#goodSuf : ℝ) + (#badSuf : ℝ) = q ^ (n - i) := by
    have hnat := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - i) → F)))
      (p := fun s => (1 / q + ε / 2) * (q ^ i) ≤ cnt s)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hnat
    dsimp only [q]; exact_mod_cast hnat
  have hqn_split : q ^ n = q ^ i * q ^ (n - i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hi, pow_add]
  have hub_tot : (#G : ℝ) ≤
      (#goodSuf : ℝ) * (q ^ i) + (q ^ (n - i) - (#goodSuf : ℝ)) * ((1 / q + ε / 2) * q ^ i) := by
    have hb : (#badSuf : ℝ) = q ^ (n - i) - (#goodSuf : ℝ) := by linarith
    rw [← hsum_cnt, hsplit, ← hb]
    linarith
  have hdiv_qi : (1 / q + ε) * q ^ (n - i) ≤
      (#goodSuf : ℝ) + (q ^ (n - i) - (#goodSuf : ℝ)) * (1 / q + ε / 2) := by
    have hmul : ((1 / q + ε) * q ^ (n - i)) * q ^ i ≤
        ((#goodSuf : ℝ) + (q ^ (n - i) - (#goodSuf : ℝ)) * (1 / q + ε / 2)) * q ^ i := by
      have hL : ((1 / q + ε) * q ^ (n - i)) * q ^ i = (1 / q + ε) * q ^ n := by
        rw [hqn_split]; ring
      have hR : ((#goodSuf : ℝ) + (q ^ (n - i) - (#goodSuf : ℝ)) * (1 / q + ε / 2)) * q ^ i =
          (#goodSuf : ℝ) * (q ^ i) +
            (q ^ (n - i) - (#goodSuf : ℝ)) * ((1 / q + ε / 2) * q ^ i) := by ring
      rw [hL, hR]
      exact le_trans hG hub_tot
    exact le_of_mul_le_mul_right hmul hqi_pos
  have hcoef_le1 : 1 - (1 / q + ε / 2) ≤ 1 := by
    have : 0 ≤ 1 / q + ε / 2 := by positivity
    linarith
  have hstep1 : (ε / 2) * q ^ (n - i) ≤ (#goodSuf : ℝ) * (1 - (1 / q + ε / 2)) := by linarith
  have hstep2 : (#goodSuf : ℝ) * (1 - (1 / q + ε / 2)) ≤ (#goodSuf : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hcoef_le1 (Nat.cast_nonneg _)
  linarith

/-- Two-point linear slope solver `(b₁ - b₂) * (r₁ - r₂)⁻¹`. -/
@[expose] noncomputable def twoPointSlopeSolve {F : Type*} [Field F] (r₁ r₂ b₁ b₂ : F) : F :=
  (b₁ - b₂) * (r₁ - r₂)⁻¹

/-- **Two-point slope solver soundness and `Ω(ε ^ 3)` hit count**:
1. For distinct `r₁ ≠ r₂`, `r₁ * c + y = b₁` and `r₂ * c + y = b₂` uniquely determine
   `twoPointSlopeSolve r₁ r₂ b₁ b₂ = c`.
2. If `G ⊆ (Fin m₁ → F) × F × (Fin m₂ → F)` has density at least `1 / q + ε` (`ε > 0`), then at
   least `(ε ^ 3 / 16) * q ^ (m₁ + m₂ + 2)` tuples `(rPref, sSuf, r₁, r₂)` satisfy `r₁ ≠ r₂`
   with both `(rPref, r₁, sSuf)` and `(rPref, r₂, sSuf)` in `G`. -/
theorem linear_two_point_slope_solver {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m₁ m₂ : ℕ} :
    (∀ (r₁ r₂ c_mid y b₁ b₂ : F), r₁ ≠ r₂ →
      r₁ * c_mid + y = b₁ → r₂ * c_mid + y = b₂ →
      twoPointSlopeSolve r₁ r₂ b₁ b₂ = c_mid) ∧
    (∀ (G : Finset ((Fin m₁ → F) × F × (Fin m₂ → F))) {ε : ℝ},
      0 < ε →
      (1 / (Fintype.card F : ℝ) + ε) * ((Fintype.card F : ℝ) ^ (m₁ + 1 + m₂)) ≤ (#G : ℝ) →
      let q : ℝ := (Fintype.card F : ℝ)
      let hitTuples := (univ : Finset ((Fin m₁ → F) × (Fin m₂ → F) × F × F)).filter
        fun t => t.2.2.1 ≠ t.2.2.2 ∧
          (t.1, t.2.2.1, t.2.1) ∈ G ∧ (t.1, t.2.2.2, t.2.1) ∈ G
      (ε ^ 3 / 16) * (q ^ (m₁ + m₂ + 2)) ≤ (#hitTuples : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ c_mid y b₁ b₂ hne h1 h2
    unfold twoPointSlopeSolve
    have hdiff : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsub : b₁ - b₂ = c_mid * (r₁ - r₂) := by linear_combination -(h1 - h2)
    rw [hsub]
    exact mul_inv_cancel_right₀ hdiff c_mid
  · intro G ε hε hG
    set q : ℝ := (Fintype.card F : ℝ)
    have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
    let Ctx := (Fin m₁ → F) × (Fin m₂ → F)
    let lineCnt (ctx : Ctx) : ℕ :=
      ((univ : Finset F).filter fun r => (ctx.1, r, ctx.2) ∈ G).card
    have hsum_line : (∑ ctx : Ctx, (lineCnt ctx : ℝ)) = (#G : ℝ) := by
      have hbij : #G = ((univ : Finset (Ctx × F)).filter
          fun cr => (cr.1.1, cr.2, cr.1.2) ∈ G).card := by
        refine card_bij (fun p _ => ((p.1, p.2.2), p.2.1))
          (fun p hp => mem_filter.mpr ⟨mem_univ _, hp⟩)
          (fun a _ b _ h => by
            rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
            rcases Prod.mk.inj h with ⟨hc, hr⟩
            rcases Prod.mk.inj hc with ⟨h1, h3⟩
            subst h1; subst hr; subst h3; rfl)
          (fun cr hcr => ⟨(cr.1.1, cr.2, cr.1.2), (mem_filter.mp hcr).2, rfl⟩)
      have hsum_nat : (∑ ctx : Ctx, lineCnt ctx) = #G := by
        symm
        rw [hbij, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun ctx _ => ?_
        dsimp only [lineCnt]
        rw [card_eq_sum_ones, sum_filter]
      exact_mod_cast hsum_nat
    let goodCtx : Finset Ctx := univ.filter fun ctx => (1 / q + ε / 2) * q ≤ (lineCnt ctx : ℝ)
    have hctx_card : (Fintype.card Ctx : ℝ) = q ^ (m₁ + m₂) := by
      dsimp only [Ctx, q]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← pow_add, Nat.cast_pow]
    have hgoodCtx_lb : (ε / 2) * q ^ (m₁ + m₂) ≤ (#goodCtx : ℝ) := by
      let badCtx : Finset Ctx := univ.filter fun ctx => ¬((1 / q + ε / 2) * q ≤ (lineCnt ctx : ℝ))
      have hsplit := (sum_filter_add_sum_filter_not (s := (univ : Finset Ctx))
        (p := fun ctx => (1 / q + ε / 2) * q ≤ (lineCnt ctx : ℝ))
        (f := fun ctx => (lineCnt ctx : ℝ))).symm
      have hg_ub : (∑ ctx ∈ goodCtx, (lineCnt ctx : ℝ)) ≤ (#goodCtx : ℝ) * q := by
        calc
          _ ≤ ∑ _ctx ∈ goodCtx, q := sum_le_sum fun ctx _ => by
                dsimp only [lineCnt, q]; exact_mod_cast card_filter_le _ _
          _ = (#goodCtx : ℝ) * q := by simp
      have hb_ub : (∑ ctx ∈ badCtx, (lineCnt ctx : ℝ)) ≤
          (#badCtx : ℝ) * ((1 / q + ε / 2) * q) := by
        calc
          _ ≤ ∑ _ctx ∈ badCtx, (1 / q + ε / 2) * q :=
              sum_le_sum fun ctx hc => le_of_not_ge (mem_filter.mp hc).2
          _ = _ := by simp
      have hpart : (#goodCtx : ℝ) + (#badCtx : ℝ) = q ^ (m₁ + m₂) := by
        have hn := card_filter_add_card_filter_not (s := (univ : Finset Ctx))
          (p := fun ctx => (1 / q + ε / 2) * q ≤ (lineCnt ctx : ℝ))
        rw [card_univ] at hn
        have hr : (#goodCtx : ℝ) + (#badCtx : ℝ) = (Fintype.card Ctx : ℝ) := by exact_mod_cast hn
        rwa [hctx_card] at hr
      have hpow_tot : q ^ (m₁ + 1 + m₂) = q * q ^ (m₁ + m₂) := by
        have hexp : m₁ + 1 + m₂ = 1 + (m₁ + m₂) := by omega
        rw [hexp, pow_add, pow_one]
      have htot_le : (1 / q + ε) * (q * q ^ (m₁ + m₂)) ≤
          (#goodCtx : ℝ) * q + (q ^ (m₁ + m₂) - (#goodCtx : ℝ)) * ((1 / q + ε / 2) * q) := by
        rw [← hpow_tot]
        have hb_eq : (#badCtx : ℝ) = q ^ (m₁ + m₂) - (#goodCtx : ℝ) := by linarith
        rw [hb_eq] at hb_ub
        change (∑ ctx : Ctx, (lineCnt ctx : ℝ)) =
          (∑ ctx ∈ goodCtx, (lineCnt ctx : ℝ)) + (∑ ctx ∈ badCtx, (lineCnt ctx : ℝ)) at hsplit
        linarith [hG, hsum_line, hsplit, hg_ub, hb_ub]
      have hdiv_q : (1 / q + ε) * q ^ (m₁ + m₂) ≤
          (#goodCtx : ℝ) + (q ^ (m₁ + m₂) - (#goodCtx : ℝ)) * (1 / q + ε / 2) :=
        le_of_mul_le_mul_right (by linarith) hq_pos
      have hcoef : 1 - (1 / q + ε / 2) ≤ 1 := by
        have : 0 ≤ 1 / q + ε / 2 := by positivity
        linarith
      have h1 : (ε / 2) * q ^ (m₁ + m₂) ≤ (#goodCtx : ℝ) * (1 - (1 / q + ε / 2)) := by linarith
      have h2 : (#goodCtx : ℝ) * (1 - (1 / q + ε / 2)) ≤ (#goodCtx : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg _)
      linarith
    have hpair_per_ctx : ∀ ctx ∈ goodCtx,
        (ε ^ 2 / 8) * q ^ 2 ≤ ((lineCnt ctx * (lineCnt ctx - 1) : ℕ) : ℝ) := by
      intro ctx hctx
      have hge : (1 / q + ε / 2) * q ≤ (lineCnt ctx : ℝ) := (mem_filter.mp hctx).2
      have hge1 : 1 + (ε / 2) * q ≤ (lineCnt ctx : ℝ) := by
        have : (1 / q + ε / 2) * q = 1 + (ε / 2) * q := by field_simp [ne_of_gt hq_pos]
        linarith
      have hlc_ge1 : 1 ≤ lineCnt ctx := by
        have : (1 : ℝ) ≤ (lineCnt ctx : ℝ) := by nlinarith
        exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_sub hlc_ge1, Nat.cast_one]
      have hsub1 : (ε / 2) * q ≤ (lineCnt ctx : ℝ) - 1 := by linarith
      have hself : (ε / 2) * q ≤ (lineCnt ctx : ℝ) := by linarith
      have hprod := mul_le_mul hself hsub1 (by positivity) (by positivity)
      nlinarith [hprod]
    let hitTuples := (univ : Finset ((Fin m₁ → F) × (Fin m₂ → F) × F × F)).filter
      fun t => t.2.2.1 ≠ t.2.2.2 ∧ (t.1, t.2.2.1, t.2.1) ∈ G ∧ (t.1, t.2.2.2, t.2.1) ∈ G
    have htotal_eq : #hitTuples = ∑ ctx : Ctx, lineCnt ctx * (lineCnt ctx - 1) := by
      have hbij : #hitTuples =
          ((univ : Finset (Ctx × (F × F))).filter fun t =>
            t.2.1 ≠ t.2.2 ∧ (t.1.1, t.2.1, t.1.2) ∈ G ∧ (t.1.1, t.2.2, t.1.2) ∈ G).card := by
        refine card_bij (fun t _ => ((t.1, t.2.1), t.2.2))
          (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
          (fun a _ b _ h => by
            rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
            rcases Prod.mk.inj h with ⟨hc, hr⟩
            rcases Prod.mk.inj hc with ⟨h1, h2⟩
            rcases Prod.mk.inj hr with ⟨h3, h4⟩
            subst h1; subst h2; subst h3; subst h4; rfl)
          (fun t ht => ⟨(t.1.1, t.1.2, t.2.1, t.2.2),
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩)
      rw [hbij, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun ctx _ => ?_
      set S_ctx := (univ : Finset F).filter fun r => (ctx.1, r, ctx.2) ∈ G
      have hfib : (∑ rr : F × F,
          if rr.1 ≠ rr.2 ∧ (ctx.1, rr.1, ctx.2) ∈ G ∧ (ctx.1, rr.2, ctx.2) ∈ G then 1 else 0) =
          #(S_ctx.offDiag) := by
        rw [card_eq_sum_ones, ← sum_filter]
        congr 1
        ext ⟨r₁, r₂⟩
        simp [S_ctx, mem_offDiag, and_comm, and_left_comm]
      rw [hfib, offDiag_card]
      change #S_ctx * #S_ctx - #S_ctx = #S_ctx * (#S_ctx - 1)
      rcases #S_ctx with _ | k
      · rfl
      · simp [Nat.mul_succ]
    have hcast_tot : (#hitTuples : ℝ) =
        ∑ ctx : Ctx, ((lineCnt ctx * (lineCnt ctx - 1) : ℕ) : ℝ) := by
      rw [htotal_eq, Nat.cast_sum]
    calc
      (ε ^ 3 / 16) * q ^ (m₁ + m₂ + 2)
        = ((ε / 2) * q ^ (m₁ + m₂)) * ((ε ^ 2 / 8) * q ^ 2) := by rw [pow_add]; ring
      _ ≤ (#goodCtx : ℝ) * ((ε ^ 2 / 8) * q ^ 2) :=
            mul_le_mul_of_nonneg_right hgoodCtx_lb (by positivity)
      _ = ∑ _ctx ∈ goodCtx, (ε ^ 2 / 8) * q ^ 2 := by simp
      _ ≤ ∑ ctx ∈ goodCtx, ((lineCnt ctx * (lineCnt ctx - 1) : ℕ) : ℝ) :=
            sum_le_sum hpair_per_ctx
      _ ≤ ∑ ctx : Ctx, ((lineCnt ctx * (lineCnt ctx - 1) : ℕ) : ℝ) :=
            sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = (#hitTuples : ℝ) := hcast_tot.symm

/-- Specialize the last variable `X (Fin.last n)` of `P : MvPolynomial (Fin (n + 1)) R` to `r`. -/
@[expose] noncomputable def polyLastVarRestrict {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (r : R) : MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X (MvPolynomial.C r)) P

/-- Evaluating `polyLastVarRestrict P r` at `x` equals evaluating `P` at `Fin.snoc x r`. -/
theorem eval_polyLastVarRestrict {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (r : R) (x : Fin n → R) :
    MvPolynomial.eval x (polyLastVarRestrict P r) = MvPolynomial.eval (Fin.snoc x r) P := by
  unfold polyLastVarRestrict
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', hp]
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private theorem polyLastVarRestrict_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin (n + 1) →₀ ℕ) (c r : R) :
    polyLastVarRestrict (MvPolynomial.monomial α c) r =
      MvPolynomial.monomial (initFinsupp α) (c * r ^ α (Fin.last n)) := by
  unfold polyLastVarRestrict
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have hprod : (α.prod fun i k =>
      (@Fin.snoc n (fun _ => MvPolynomial (Fin n) R) MvPolynomial.X (MvPolynomial.C r) i) ^ k) =
      (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ α j.castSucc) *
        MvPolynomial.C (r ^ α (Fin.last n)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
    simp [map_pow]
  have hmon : (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ α j.castSucc) =
      MvPolynomial.monomial (initFinsupp α) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact prod_congr rfl fun j _ => by simp [initFinsupp_apply]
  rw [hprod, hmon]
  calc
    MvPolynomial.C c *
        (MvPolynomial.monomial (initFinsupp α) 1 * MvPolynomial.C (r ^ α (Fin.last n)))
      = MvPolynomial.C (c * r ^ α (Fin.last n)) * MvPolynomial.monomial (initFinsupp α) 1 := by
          rw [map_mul]; ring
    _ = MvPolynomial.monomial (initFinsupp α) (c * r ^ α (Fin.last n)) := by
          rw [MvPolynomial.C_mul_monomial, mul_one]

private theorem coeff_polyLastVarRestrict_eq_sum {R : Type*} [CommSemiring R] {n d : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (hd : ∀ α ∈ P.support, α (Fin.last n) ≤ d)
    (r : R) (β : Fin n →₀ ℕ) :
    (polyLastVarRestrict P r).coeff β =
      ∑ k ∈ range (d + 1), P.coeff (snocFinsupp β k) * r ^ k := by
  classical
  conv_lhs => rw [P.as_sum]
  unfold polyLastVarRestrict
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [show ∀ α, (MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.snoc MvPolynomial.X (MvPolynomial.C r)))
        (MvPolynomial.monomial α (P.coeff α)) =
      polyLastVarRestrict (MvPolynomial.monomial α (P.coeff α)) r from fun _ => rfl,
    polyLastVarRestrict_monomial, MvPolynomial.coeff_monomial]
  have hfilt : (∑ α ∈ P.support,
      if initFinsupp α = β then P.coeff α * r ^ α (Fin.last n) else 0) =
      ∑ α ∈ P.support.filter (fun α => initFinsupp α = β),
        P.coeff α * r ^ α (Fin.last n) := (sum_filter _ _).symm
  rw [hfilt]
  symm
  rw [← sum_subset (s₁ := (P.support.filter fun α => initFinsupp α = β).image
      (fun α => α (Fin.last n)))]
  · rw [sum_image]
    · refine sum_congr rfl fun α hα => ?_
      have hinit : initFinsupp α = β := (mem_filter.mp hα).2
      rw [← hinit, snocFinsupp_initFinsupp]
    · intro α₁ h₁ α₂ h₂ hk
      dsimp only at hk
      have hi₁ : initFinsupp α₁ = β := (mem_filter.mp h₁).2
      have hi₂ : initFinsupp α₂ = β := (mem_filter.mp h₂).2
      rw [← snocFinsupp_initFinsupp α₁, ← snocFinsupp_initFinsupp α₂, hi₁, hi₂, hk]
  · intro k hk
    rcases mem_image.mp hk with ⟨α, hα, rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (hd α (mem_filter.mp hα).1))
  · intro k _ hnot
    have hnotSupp : snocFinsupp β k ∉ P.support := fun hs =>
      hnot (mem_image.mpr ⟨snocFinsupp β k,
        mem_filter.mpr ⟨hs, initFinsupp_snocFinsupp β k⟩, snocFinsupp_last β k⟩)
    rw [MvPolynomial.notMem_support_iff.mp hnotSupp, zero_mul]

/-- Specializing the last variable to `0` preserves every monomial coefficient in the first `n`
variables. -/
private theorem coeff_polyLastVarRestrict_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (β : Fin n →₀ ℕ) :
    (polyLastVarRestrict P 0).coeff β =
      P.coeff (snocFinsupp β 0) := by
  have hd : ∀ α ∈ P.support, α (Fin.last n) ≤ P.totalDegree := fun α hα => by
    have hwt : ∑ i : Fin (n + 1), α i ≤ P.totalDegree := by
      rw [← finsupp_sum_eq_univ_sum]; exact MvPolynomial.le_totalDegree hα
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))).trans hwt
  rw [coeff_polyLastVarRestrict_eq_sum P hd 0 β, sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [zero_pow hk0, mul_zero]
  · intro hnot
    exact absurd (mem_range.mpr (Nat.succ_pos _)) hnot

/-- Specializing the last variable does not increase total degree. -/
theorem totalDegree_polyLastVarRestrict_le {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (r : R) :
    (polyLastVarRestrict P r).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro β hβ
  have hd : ∀ α ∈ P.support, α (Fin.last n) ≤ P.totalDegree := fun α hα => by
    have hwt : ∑ i : Fin (n + 1), α i ≤ P.totalDegree := by
      rw [← finsupp_sum_eq_univ_sum]; exact MvPolynomial.le_totalDegree hα
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))).trans hwt
  have hne0 := MvPolynomial.mem_support_iff.mp hβ
  rw [coeff_polyLastVarRestrict_eq_sum P hd r β] at hne0
  obtain ⟨k, _, hk_ne⟩ := exists_ne_zero_of_sum_ne_zero hne0
  have hsupp : snocFinsupp β k ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr fun hc0 => hk_ne (by simp [hc0])
  have hwt := MvPolynomial.le_totalDegree hsupp
  rw [finsupp_sum_eq_univ_sum, sum_snocFinsupp] at hwt
  rw [finsupp_sum_eq_univ_sum]
  omega

/-- **Slice-difference degree drop**: for every polynomial `P` of total degree at most `d ≥ 1` and
every scalar `r`, the slice difference `P|_r - P|_0` has total degree at most `d - 1`. -/
theorem slice_diff_totalDegree_drop {R : Type*} [CommRing R] {n d : ℕ}
    (hd1 : 1 ≤ d) (P : MvPolynomial (Fin (n + 1)) R) (hP : P.totalDegree ≤ d) (r : R) :
    (polyLastVarRestrict P r - polyLastVarRestrict P 0).totalDegree ≤ d - 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro β hβ
  rw [finsupp_sum_eq_univ_sum]
  by_contra hgt
  have hβ_ge_d : d ≤ ∑ j : Fin n, β j := by omega
  have hd_last : ∀ α ∈ P.support, α (Fin.last n) ≤ d := fun α hα => by
    have hwt : ∑ i : Fin (n + 1), α i ≤ d := by
      rw [← finsupp_sum_eq_univ_sum]; exact (MvPolynomial.le_totalDegree hα).trans hP
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))).trans hwt
  have hcoeff_zero :
      (polyLastVarRestrict P r - polyLastVarRestrict P 0).coeff β = 0 := by
    rw [MvPolynomial.coeff_sub, coeff_polyLastVarRestrict_eq_sum P hd_last r β,
      coeff_polyLastVarRestrict_zero]
    rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos d))]
    simp only [pow_zero, mul_one]
    have her0 : (∑ k ∈ (range (d + 1)).erase 0,
        P.coeff (snocFinsupp β k) * r ^ k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk_ne0 : k ≠ 0 := ne_of_mem_erase hk
      have hwt_gt : d < ∑ i : Fin (n + 1), snocFinsupp β k i := by
        rw [sum_snocFinsupp]; omega
      have hnotSupp : snocFinsupp β k ∉ P.support := fun hs => by
        have hle := (MvPolynomial.le_totalDegree hs).trans hP
        rw [finsupp_sum_eq_univ_sum] at hle
        omega
      rw [MvPolynomial.notMem_support_iff.mp hnotSupp, zero_mul]
    rw [her0, add_zero, sub_self]
  exact MvPolynomial.mem_support_iff.mp hβ hcoeff_zero

/-- Embed a univariate polynomial `h : Polynomial F` in the last variable `X (Fin.last n)`. -/
@[expose] noncomputable def polyInLastVar {F : Type*} [CommSemiring F] (n : ℕ)
    (h : Polynomial F) : MvPolynomial (Fin (n + 1)) F :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Fin.last n)) h

/-- Lift `Q : MvPolynomial (Fin n) F` into the first `n` variables of `Fin (n + 1)`. -/
@[expose] noncomputable def liftCastSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (Q : MvPolynomial (Fin n) F) : MvPolynomial (Fin (n + 1)) F :=
  MvPolynomial.rename Fin.castSucc Q

/-- Lagrange interpolation across `d + 1` last-variable slices `r : Fin (d + 1) → F`. -/
@[expose] noncomputable def interpolateLastVar {F : Type*} [Field F] {n d : ℕ}
    (r : Fin (d + 1) → F) (pSlice : Fin (d + 1) → MvPolynomial (Fin n) F) :
    MvPolynomial (Fin (n + 1)) F :=
  ∑ j : Fin (d + 1), polyInLastVar n (Lagrange.basis univ r j) * liftCastSucc (pSlice j)

private theorem polyLastVarRestrict_polyInLastVar {F : Type*} [CommSemiring F] {n : ℕ}
    (h : Polynomial F) (s : F) :
    polyLastVarRestrict (polyInLastVar n h) s = MvPolynomial.C (h.eval s) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold polyInLastVar polyLastVarRestrict at hp hq ⊢
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval_add, map_add]
  | monomial k a =>
    unfold polyInLastVar polyLastVarRestrict
    simp [Polynomial.eval₂_monomial, map_mul, map_pow]

private theorem polyLastVarRestrict_liftCastSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (Q : MvPolynomial (Fin n) F) (s : F) :
    polyLastVarRestrict (liftCastSucc Q) s = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [liftCastSucc, polyLastVarRestrict]
  | add p q hp hq =>
    unfold liftCastSucc polyLastVarRestrict at hp hq ⊢
    rw [map_add, map_add, hp, hq]
  | mul_X p j hp =>
    unfold liftCastSucc polyLastVarRestrict at hp ⊢
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp]
    congr 1
    simp

/-- **Multivariate last-variable slice interpolation and exact formal recovery**:
for any `d + 1` pairwise-distinct scalars `r : Fin (d + 1) → F`:
1. `polyLastVarRestrict (interpolateLastVar r pSlice) (r i) = pSlice i` for every `i`.
2. For every `Q : MvPolynomial (Fin (n + 1)) F` of total degree at most `d`,
   `interpolateLastVar r (fun j => polyLastVarRestrict Q (r j)) = Q`. -/
theorem interpolateLastVar_eq_self {F : Type*} [Field F] {n d : ℕ}
    {r : Fin (d + 1) → F} (hInj : Function.Injective r) :
    (∀ (pSlice : Fin (d + 1) → MvPolynomial (Fin n) F) (i : Fin (d + 1)),
      polyLastVarRestrict (interpolateLastVar r pSlice) (r i) = pSlice i) ∧
    (∀ (Q : MvPolynomial (Fin (n + 1)) F),
      Q.totalDegree ≤ d →
      interpolateLastVar r (fun j => polyLastVarRestrict Q (r j)) = Q) := by
  have hSlice : ∀ (pSlice : Fin (d + 1) → MvPolynomial (Fin n) F) (i : Fin (d + 1)),
      polyLastVarRestrict (interpolateLastVar r pSlice) (r i) = pSlice i := by
    intro pSlice i
    unfold interpolateLastVar
    change (MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.snoc MvPolynomial.X (MvPolynomial.C (r i)))) _ = pSlice i
    rw [map_sum]
    simp_rw [map_mul, show ∀ P, (MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.snoc MvPolynomial.X (MvPolynomial.C (r i)))) P = polyLastVarRestrict P (r i)
        from fun _ => rfl,
      polyLastVarRestrict_polyInLastVar, polyLastVarRestrict_liftCastSucc]
    rw [sum_eq_single i]
    · rw [Lagrange.eval_basis_self hInj.injOn (mem_univ i), map_one, one_mul]
    · intro j _ hji
      rw [Lagrange.eval_basis_of_ne hji (mem_univ i), map_zero, zero_mul]
    · intro hnot; exact absurd (mem_univ i) hnot
  refine ⟨hSlice, fun Q hQ => ?_⟩
  have hlast_polyInLast : ∀ (h : Polynomial F), h.natDegree ≤ d →
      ∀ α ∈ (polyInLastVar n h).support, α (Fin.last n) ≤ d := by
    intro h hh
    classical
    rw [h.as_sum_range' (d + 1) (Nat.lt_succ_of_le hh)]
    unfold polyInLastVar
    rw [Polynomial.eval₂_finsetSum]
    intro α hα
    rcases mem_biUnion.mp (MvPolynomial.support_sum hα) with ⟨k, hk_mem, hαk⟩
    rw [Polynomial.eval₂_monomial] at hαk
    have hmon : MvPolynomial.C (h.coeff k) * MvPolynomial.X (Fin.last n) ^ k =
        MvPolynomial.monomial (Finsupp.single (Fin.last n) k) (h.coeff k) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon] at hαk
    have hα_eq : α = Finsupp.single (Fin.last n) k :=
      MvPolynomial.support_monomial_subset hαk |> mem_singleton.mp
    subst hα_eq
    simp only [Finsupp.single_eq_same]
    exact Nat.lt_succ_iff.mp (mem_range.mp hk_mem)
  have hlast_lift : ∀ (P₀ : MvPolynomial (Fin n) F),
      ∀ α ∈ (liftCastSucc P₀).support, α (Fin.last n) = 0 := by
    intro P₀ α hα
    classical
    unfold liftCastSucc at hα
    rw [P₀.as_sum, map_sum] at hα
    rcases mem_biUnion.mp (MvPolynomial.support_sum hα) with ⟨β, _, hαβ⟩
    rw [MvPolynomial.rename_monomial] at hαβ
    have hα_eq : α = β.mapDomain Fin.castSucc :=
      MvPolynomial.support_monomial_subset hαβ |> mem_singleton.mp
    subst hα_eq
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  set C_rec := interpolateLastVar r (fun j => polyLastVarRestrict Q (r j))
  have hlast_C : ∀ α ∈ C_rec.support, α (Fin.last n) ≤ d := by
    classical
    intro α hα
    rcases mem_biUnion.mp (MvPolynomial.support_sum hα) with ⟨j, _, hαj⟩
    rcases mem_add.mp (MvPolynomial.support_mul _ _ hαj) with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
    have hdeg_b : (Lagrange.basis univ r j).natDegree ≤ d := by
      rw [Lagrange.natDegree_basis hInj.injOn (mem_univ j), card_univ, Fintype.card_fin]
      omega
    have h1 := hlast_polyInLast (Lagrange.basis univ r j) hdeg_b α₁ hα₁
    have h2 := hlast_lift (polyLastVarRestrict Q (r j)) α₂ hα₂
    simp [h2, h1]
  have hlast_Q : ∀ α ∈ Q.support, α (Fin.last n) ≤ d := fun α hα => by
    have hwt : ∑ i : Fin (n + 1), α i ≤ d := by
      rw [← finsupp_sum_eq_univ_sum]; exact (MvPolynomial.le_totalDegree hα).trans hQ
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))).trans hwt
  set D := C_rec - Q
  have hlast_D : ∀ α ∈ D.support, α (Fin.last n) ≤ d := by
    classical
    intro α hα
    have hsub : D = C_rec + (-Q) := sub_eq_add_neg _ _
    rw [hsub] at hα
    rcases mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
    · exact hlast_C α h1
    · rw [MvPolynomial.support_neg] at h2
      exact hlast_Q α h2
  have hD_slices : ∀ i : Fin (d + 1), polyLastVarRestrict D (r i) = 0 := by
    intro i
    dsimp only [D, C_rec]
    change (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X (MvPolynomial.C (r i))))
      (interpolateLastVar r (fun j => polyLastVarRestrict Q (r j)) - Q) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (hSlice (fun j => polyLastVarRestrict Q (r j)) i)
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  ext α
  rw [show (0 : MvPolynomial (Fin (n + 1)) F).coeff α = 0 by simp]
  by_cases hle : α (Fin.last n) ≤ d
  · set β := initFinsupp α
    set k₀ := α (Fin.last n)
    have hα_eq : α = snocFinsupp β k₀ := (snocFinsupp_initFinsupp α).symm
    let gβ : Polynomial F :=
      ∑ k ∈ range (d + 1), Polynomial.monomial k (D.coeff (snocFinsupp β k))
    have hgβ_deg : gβ.natDegree ≤ d := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [fold_max_le]
      refine ⟨Nat.zero_le d, fun k hk => (Polynomial.natDegree_monomial_le _).trans ?_⟩
      exact Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hgβ_roots : ∀ i : Fin (d + 1), gβ.eval (r i) = 0 := by
      intro i
      dsimp only [gβ]
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_monomial]
      rw [← coeff_polyLastVarRestrict_eq_sum D hlast_D (r i) β, hD_slices i]
      simp
    have hgβ_zero : gβ = 0 := by
      classical
      by_contra hne
      let rSet : Finset F := univ.image r
      have hrSet_card : #rSet = d + 1 := by
        dsimp only [rSet]; rw [card_image_of_injective _ hInj, card_univ, Fintype.card_fin]
      have hsub_roots : rSet ⊆ gβ.roots.toFinset := by
        intro x hx
        rcases mem_image.mp hx with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hgβ_roots i
      have hcard_le : d + 1 ≤ gβ.natDegree := by
        calc
          d + 1 = #rSet := hrSet_card.symm
          _ ≤ #gβ.roots.toFinset := card_le_card hsub_roots
          _ ≤ Multiset.card gβ.roots := Multiset.toFinset_card_le _
          _ ≤ gβ.natDegree := Polynomial.card_roots' gβ
      omega
    have hcoeff_k₀ : gβ.coeff k₀ = D.coeff (snocFinsupp β k₀) := by
      dsimp only [gβ]
      rw [Polynomial.finsetSum_coeff, sum_eq_single k₀]
      · simp
      · intro k _ hkk₀; simp [Polynomial.coeff_monomial, hkk₀]
      · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    rw [hα_eq, ← hcoeff_k₀, hgβ_zero, Polynomial.coeff_zero]
  · by_contra hne0
    exact hle (hlast_D α (MvPolynomial.mem_support_iff.mpr hne0))

/-- **Deterministic completeness of coordinate extension**: given `p = polyLastVarRestrict P_star 0`
(`1 ≤ d`, `P_star.totalDegree ≤ d`) and `d + 1` distinct scalars `r` with `r 0 = 0`, if every
degree-`(d - 1)` candidate list `L j` contains the slice difference `P_star|_{r j} - p`, then
`liftCastSucc p + interpolateLastVar r cand = P_star` recovers `P_star` identically for a tuple
`cand j ∈ L j` with `cand 0 = 0` and `(cand j).totalDegree ≤ d - 1`. -/
theorem extend_deterministic_completeness {F : Type*} [Field F] {n d : ℕ}
    (hd1 : 1 ≤ d) (P_star : MvPolynomial (Fin (n + 1)) F) (hP : P_star.totalDegree ≤ d)
    {r : Fin (d + 1) → F} (hInj : Function.Injective r) (hr0 : r 0 = 0)
    (L : Fin (d + 1) → Finset (MvPolynomial (Fin n) F))
    (hFound : ∀ j : Fin (d + 1),
      polyLastVarRestrict P_star (r j) - polyLastVarRestrict P_star 0 ∈ L j) :
    let p := polyLastVarRestrict P_star 0
    ∃ cand : Fin (d + 1) → MvPolynomial (Fin n) F,
      (∀ j : Fin (d + 1), cand j ∈ L j ∧ (cand j).totalDegree ≤ d - 1) ∧
      cand 0 = 0 ∧
      liftCastSucc p + interpolateLastVar r cand = P_star := by
  intro p
  let cand : Fin (d + 1) → MvPolynomial (Fin n) F :=
    fun j => polyLastVarRestrict P_star (r j) - p
  refine ⟨cand, fun j => ⟨hFound j, slice_diff_totalDegree_drop hd1 P_star hP (r j)⟩, ?_, ?_⟩
  · dsimp only [cand, p]; rw [hr0, sub_self]
  · set Q := P_star - liftCastSucc p
    have hQ_deg : Q.totalDegree ≤ d := by
      dsimp only [Q]
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hP ?_)
      rw [MvPolynomial.totalDegree_neg]
      unfold liftCastSucc
      refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
      exact (totalDegree_polyLastVarRestrict_le P_star 0).trans hP
    have hQ_slices : (fun j : Fin (d + 1) => polyLastVarRestrict Q (r j)) = cand := by
      funext j
      dsimp only [Q, cand]
      change (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X (MvPolynomial.C (r j))))
        (P_star - liftCastSucc p) = _
      rw [map_sub]
      congr 1
      exact polyLastVarRestrict_liftCastSucc p (r j)
    have hrec := (interpolateLastVar_eq_self (n := n) hInj).2 Q hQ_deg
    rw [hQ_slices] at hrec
    rw [hrec]
    dsimp only [Q]
    abel

/-- **Rank-increment agreement step**: if `P` (`totalDegree ≤ d`) agrees with `f` on at least
`δ * q ^ n` inputs (`1 ≤ n`), then for any rival `P₂ ≠ P` of total degree at most `d`, at least
`(δ - d / q) * q ^ n` inputs `x` satisfy both `P(x) = f(x)` and `P₂(x) ≠ P(x)`. -/
theorem rank_increment_step_agree_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n)
    {P P₂ : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) (hP₂ : P₂.totalDegree ≤ d)
    (hne : P₂ ≠ P) (f : (Fin n → F) → F) {δ : ℝ}
    (hAgree : δ * ((Fintype.card F : ℝ) ^ n) ≤ (mvPolyAgreeCount P f : ℝ)) :
    let q : ℝ := (Fintype.card F : ℝ)
    (δ - (d : ℝ) / q) * (q ^ n) ≤
      (#{x : Fin n → F |
        MvPolynomial.eval x P = f x ∧ MvPolynomial.eval x P₂ ≠ MvPolynomial.eval x P} : ℝ) := by
  intro q
  have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  let Good := (univ : Finset (Fin n → F)).filter fun x => MvPolynomial.eval x P = f x
  let Coll := (univ : Finset (Fin n → F)).filter fun x =>
    MvPolynomial.eval x P₂ = MvPolynomial.eval x P
  have hColl_le : #Coll ≤ d * Fintype.card F ^ (n - 1) :=
    mvPoly_agree_le_deg_mul_pow hn hP₂ hP hne
  have hpart := card_filter_add_card_filter_not (s := Good)
    (p := fun x => MvPolynomial.eval x P₂ = MvPolynomial.eval x P)
  have hInColl : #(Good.filter fun x => MvPolynomial.eval x P₂ = MvPolynomial.eval x P) ≤
      d * Fintype.card F ^ (n - 1) := by
    refine (card_le_card (t := Coll) ?_).trans hColl_le
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
  have hTarget_eq : (Good.filter fun x => ¬(MvPolynomial.eval x P₂ = MvPolynomial.eval x P)) =
      (univ : Finset (Fin n → F)).filter fun x =>
        MvPolynomial.eval x P = f x ∧ MvPolynomial.eval x P₂ ≠ MvPolynomial.eval x P := by
    ext x; simp [Good]
  rw [hTarget_eq] at hpart
  have hnat_ineq : #Good ≤
      #{x : Fin n → F |
        MvPolynomial.eval x P = f x ∧ MvPolynomial.eval x P₂ ≠ MvPolynomial.eval x P} +
      d * Fintype.card F ^ (n - 1) := by omega
  have hr_ineq : (mvPolyAgreeCount P f : ℝ) ≤
      (#{x : Fin n → F |
        MvPolynomial.eval x P = f x ∧ MvPolynomial.eval x P₂ ≠ MvPolynomial.eval x P} : ℝ) +
      (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
    unfold mvPolyAgreeCount
    exact_mod_cast hnat_ineq
  have hqn_r : q ^ n = q * (Fintype.card F : ℝ) ^ (n - 1) := by
    dsimp only [q]; conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hd_eq : ((d : ℝ) / q) * (q ^ n) = (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
    rw [hqn_r]; field_simp [ne_of_gt hq_pos]
  linarith [hAgree, hr_ineq, hd_eq]

end CoordinateExtension

/-! ## 6. Random nonsingular affine transformations and recursive list-decoding bounds -/

section RandomAffineSubspaces

/-- Matrix-vector affine evaluation `(R' x + b')_i = (∑_j R'_{i, j} * x_j) + b'_i`. -/
@[expose] def evalFieldAffine {F : Type*} [CommRing F] {m n : ℕ}
    (R' : Fin m → Fin n → F) (b' : Fin m → F) (x : Fin n → F) : Fin m → F :=
  fun i => (∑ j : Fin n, R' i j * x j) + b' i

/-- Marginal and pairwise uniformity of `evalFieldAffine` over all `(R', b')`:
1. For every `x` and `s`, `#{(R', b') | R' x + b' = s} = q ^ (m * n)`.
2. For every `x₁ ≠ x₂` and `s`, `#{(R', b') | R' x₁ + b' = s ∧ R' x₂ + b' = s} = q ^ (m * (n - 1))`.
-/
theorem evalFieldAffine_marginal_and_pairwise {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (s : Fin m → F) :
    let Space := (Fin m → Fin n → F) × (Fin m → F)
    (∀ x : Fin n → F,
      ((univ : Finset Space).filter fun Rb => evalFieldAffine Rb.1 Rb.2 x = s).card =
        Fintype.card F ^ (m * n)) ∧
    (∀ {x₁ x₂ : Fin n → F}, x₁ ≠ x₂ →
      ((univ : Finset Space).filter fun Rb =>
        evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₂ = s).card =
        Fintype.card F ^ (m * (n - 1))) := by
  intro Space
  refine ⟨?_, ?_⟩
  · intro x
    let Mat := Fin m → Fin n → F
    have hcardM : #(univ : Finset Mat) = Fintype.card F ^ (m * n) := by
      simp only [Mat, card_univ, Fintype.card_pi, Fintype.card_fin, prod_const]
      rw [← pow_mul, Nat.mul_comm]
    rw [← hcardM]
    symm
    refine card_bij (fun (A : Mat) _ => (A, fun i => s i - ∑ j : Fin n, A i j * x j))
      (fun A _ => by
        refine mem_filter.mpr ⟨mem_univ _, funext fun i => ?_⟩
        simp [evalFieldAffine])
      (fun _ _ _ _ h => congrArg Prod.fst h)
      (fun Rb hRb => ⟨Rb.1, mem_univ _, Prod.ext rfl (funext fun i => by
        have hi := congrFun (mem_filter.mp hRb).2 i
        simp only [evalFieldAffine] at hi
        linear_combination -hi)⟩)
  · intro x₁ x₂ hne
    have hex : ∃ j₀ : Fin n, x₂ j₀ - x₁ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun j => (sub_eq_zero.mp (hall j)).symm)
    rcases hex with ⟨j₀, hj₀⟩
    let SubCoord := {j : Fin n // j ≠ j₀}
    let FreeMat := Fin m → SubCoord → F
    have hSubCard : Fintype.card SubCoord = n - 1 := by
      have heqv : SubCoord ≃ {j : Fin n // j ∈ (univ : Finset (Fin n)).erase j₀} :=
        { toFun := fun u => ⟨u.1, mem_erase.mpr ⟨u.2, mem_univ u.1⟩⟩
          invFun := fun u => ⟨u.1, (mem_erase.mp u.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heqv, Fintype.card_coe, card_erase_of_mem (mem_univ j₀), card_univ,
        Fintype.card_fin]
    have hCardFree : #(univ : Finset FreeMat) = Fintype.card F ^ (m * (n - 1)) := by
      simp only [FreeMat, card_univ, Fintype.card_pi, hSubCard, prod_const, Fintype.card_fin]
      rw [← pow_mul, Nat.mul_comm]
    rw [← hCardFree]
    symm
    let buildMat (M : FreeMat) : Fin m → Fin n → F := fun i j =>
      if h : j = j₀ then
        -(x₂ j₀ - x₁ j₀)⁻¹ * ∑ u : SubCoord, M i u * (x₂ u.1 - x₁ u.1)
      else M i ⟨j, h⟩
    have hSumSub : ∀ (A : Fin m → Fin n → F) (i : Fin m),
        ∑ j ∈ univ.erase j₀, A i j * (x₂ j - x₁ j) =
          ∑ u : SubCoord, A i u.1 * (x₂ u.1 - x₁ u.1) := fun A i =>
      sum_bij (fun j hj => ⟨j, ne_of_mem_erase hj⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.1, mem_erase.mpr ⟨u.2, mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    refine card_bij
      (fun (M : FreeMat) _ =>
        let A := buildMat M
        (A, fun i => s i - ∑ j : Fin n, A i j * x₁ j))
      (fun M _ => by
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · funext i; simp [evalFieldAffine]
        · funext i
          let A := buildMat M
          have hSubEq : ∑ u : SubCoord, A i u.1 * (x₂ u.1 - x₁ u.1) =
              ∑ u : SubCoord, M i u * (x₂ u.1 - x₁ u.1) :=
            sum_congr rfl fun u _ => by simp [A, buildMat, u.2]
          have hDotDiff : ∑ j : Fin n, A i j * (x₂ j - x₁ j) = 0 := by
            rw [← add_sum_erase _ _ (mem_univ j₀), hSumSub A i, hSubEq]
            have hj₀Val : A i j₀ =
                -(x₂ j₀ - x₁ j₀)⁻¹ * ∑ u : SubCoord, M i u * (x₂ u.1 - x₁ u.1) := by
              simp [A, buildMat]
            rw [hj₀Val]
            set S_u := ∑ u : SubCoord, M i u * (x₂ u.1 - x₁ u.1)
            calc
              (-(x₂ j₀ - x₁ j₀)⁻¹ * S_u) * (x₂ j₀ - x₁ j₀) + S_u
                = -S_u * ((x₂ j₀ - x₁ j₀)⁻¹ * (x₂ j₀ - x₁ j₀)) + S_u := by ring
              _ = -S_u + S_u := by rw [inv_mul_cancel₀ hj₀, mul_one]
              _ = 0 := neg_add_cancel S_u
          change (∑ j : Fin n, A i j * x₂ j) + (s i - ∑ j : Fin n, A i j * x₁ j) = s i
          have hLin : (∑ j : Fin n, A i j * x₂ j) - (∑ j : Fin n, A i j * x₁ j) =
              ∑ j : Fin n, A i j * (x₂ j - x₁ j) := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun j _ => by ring
          rw [hDotDiff] at hLin
          linear_combination hLin)
      (fun M₁ _ M₂ _ hEq => by
        have hA : buildMat M₁ = buildMat M₂ := congrArg Prod.fst hEq
        funext i u
        have hu := congrFun (congrFun hA i) u.1
        simpa [buildMat, u.2] using hu)
      (fun Rb hRb => by
        rcases (mem_filter.mp hRb).2 with ⟨h1, h2⟩
        let M : FreeMat := fun i u => Rb.1 i u.1
        refine ⟨M, mem_univ _, ?_⟩
        have hAeq : buildMat M = Rb.1 := by
          funext i j
          by_cases hj : j = j₀
          · subst hj
            have hi1 := congrFun h1 i
            have hi2 := congrFun h2 i
            simp only [evalFieldAffine] at hi1 hi2
            have hDiffZero : ∑ t : Fin n, Rb.1 i t * (x₂ t - x₁ t) = 0 := by
              have hSub : (∑ t : Fin n, Rb.1 i t * x₂ t) - (∑ t : Fin n, Rb.1 i t * x₁ t) = 0 := by
                linear_combination hi2 - hi1
              rwa [← sum_sub_distrib,
                sum_congr rfl fun t _ => (mul_sub (Rb.1 i t) (x₂ t) (x₁ t)).symm] at hSub
            rw [← add_sum_erase _ _ (mem_univ j), hSumSub Rb.1 i] at hDiffZero
            simp only [buildMat, ↓reduceDIte, M]
            have hmul : Rb.1 i j * (x₂ j - x₁ j) =
                -∑ u : SubCoord, Rb.1 i u.1 * (x₂ u.1 - x₁ u.1) :=
              eq_neg_of_add_eq_zero_left hDiffZero
            calc
              -(x₂ j - x₁ j)⁻¹ * ∑ u : SubCoord, Rb.1 i u.1 * (x₂ u.1 - x₁ u.1)
                = (Rb.1 i j * (x₂ j - x₁ j)) * (x₂ j - x₁ j)⁻¹ := by rw [hmul]; ring
              _ = Rb.1 i j := mul_inv_cancel_right₀ hj₀ (Rb.1 i j)
          · simp [buildMat, hj, M]
        refine Prod.ext hAeq (funext fun i => ?_)
        rw [hAeq]
        have hi1 := congrFun h1 i
        simp only [evalFieldAffine] at hi1
        linear_combination -hi1)

/-- **Affine-subspace Chebyshev agreement concentration**: over uniformly chosen
`(R', b') ∈ (Fin m → Fin n → F) × (Fin m → F)`, for any target `s : Fin m → F`, nonempty
`G ⊆ F ^ n`, and `α < 1`:
`Pr[ #{x ∈ G | R' x + b' = s} < α * |G| / q ^ m ] ≤ q ^ m / ((1 - α) ^ 2 * |G|)`. -/
theorem affine_subspace_agreement_chebyshev {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (s : Fin m → F) (G : Finset (Fin n → F)) (hG_ne : G.Nonempty)
    {α : ℝ} (hα : α < 1) :
    let q : ℝ := (Fintype.card F : ℝ)
    let Space := (Fin m → Fin n → F) × (Fin m → F)
    let bad := (univ : Finset Space).filter fun Rb =>
      (((G.filter fun x => evalFieldAffine Rb.1 Rb.2 x = s).card : ℝ) < α * ((#G : ℝ) / q ^ m))
    (#bad : ℝ) / (Fintype.card Space : ℝ) ≤ q ^ m / ((1 - α) ^ 2 * (#G : ℝ)) := by
  intro q Space bad
  have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
  have hG_pos : (0 : ℝ) < (#G : ℝ) := Nat.cast_pos.mpr hG_ne.card_pos
  have h1mα_pos : 0 < 1 - α := by linarith
  have hSpace_card : (Fintype.card Space : ℝ) = q ^ (m * (n + 1)) := by
    dsimp only [Space, q]
    simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, Nat.cast_pow]
    congr 2
    exact Nat.mul_comm n m
  have hSpace_pos : 0 < (Fintype.card Space : ℝ) := by rw [hSpace_card]; positivity
  obtain ⟨hMarg, hPair⟩ := evalFieldAffine_marginal_and_pairwise (F := F) (m := m) (n := n) s
  let hits (Rb : Space) : ℝ := ((G.filter fun x => evalFieldAffine Rb.1 Rb.2 x = s).card : ℝ)
  have hsum_hits : (∑ Rb : Space, hits Rb) = (Fintype.card Space : ℝ) * ((#G : ℝ) / q ^ m) := by
    dsimp only [hits]
    have hrew : ∀ Rb : Space,
        ((G.filter fun x => evalFieldAffine Rb.1 Rb.2 x = s).card : ℝ) =
        ∑ x ∈ G, if evalFieldAffine Rb.1 Rb.2 x = s then (1 : ℝ) else 0 := fun _ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hrew]
    rw [sum_comm]
    have hper_x : ∀ x ∈ G,
        (∑ Rb : Space, if evalFieldAffine Rb.1 Rb.2 x = s then (1 : ℝ) else 0) = q ^ (m * n) := by
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hMarg x]
      dsimp only [q]; rw [Nat.cast_pow]
    rw [sum_congr rfl hper_x, sum_const, nsmul_eq_mul, hSpace_card]
    have hexp : m * (n + 1) = m * n + m := by ring
    rw [hexp, pow_add]
    field_simp [ne_of_gt hqm_pos]
  have hsum_sq : (∑ Rb : Space, (hits Rb) ^ 2) ≤
      (Fintype.card Space : ℝ) * (((#G : ℝ) / q ^ m) + ((#G : ℝ) / q ^ m) ^ 2) := by
    have hrew_sq : ∀ Rb : Space,
        (hits Rb) ^ 2 = ∑ x₁ ∈ G, ∑ x₂ ∈ G,
          if evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₂ = s
          then (1 : ℝ) else 0 := by
      intro Rb
      dsimp only [hits]
      have h1 : ((G.filter fun x => evalFieldAffine Rb.1 Rb.2 x = s).card : ℝ) =
          ∑ x ∈ G, if evalFieldAffine Rb.1 Rb.2 x = s then (1 : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rw [h1, sq, sum_mul]
      refine sum_congr rfl fun x₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x₂ _ => ?_
      by_cases c1 : evalFieldAffine Rb.1 Rb.2 x₁ = s <;>
        by_cases c2 : evalFieldAffine Rb.1 Rb.2 x₂ = s <;> simp [c1, c2]
    simp_rw [hrew_sq]
    rw [sum_comm]
    have hstep : (∑ x₁ ∈ G, ∑ Rb : Space, ∑ x₂ ∈ G,
        if evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₂ = s
        then (1 : ℝ) else 0) =
        ∑ x₁ ∈ G, ∑ x₂ ∈ G, ∑ Rb : Space,
          if evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₂ = s
          then (1 : ℝ) else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hstep]
    have hper_pair : ∀ x₁ ∈ G, ∀ x₂ ∈ G,
        (∑ Rb : Space,
          if evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₂ = s
          then (1 : ℝ) else 0) ≤
        (if x₁ = x₂ then (Fintype.card Space : ℝ) / q ^ m else 0) +
          (Fintype.card Space : ℝ) / q ^ (2 * m) := by
      intro x₁ _ x₂ _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      by_cases h12 : x₁ = x₂
      · subst h12
        have hsame : ((univ : Finset Space).filter fun Rb =>
            evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₁ = s) =
            (univ : Finset Space).filter fun Rb => evalFieldAffine Rb.1 Rb.2 x₁ = s := by
          ext Rb; simp
        rw [hsame, hMarg x₁, ite_eq_left rfl, hSpace_card]
        have hexp : m * (n + 1) = m * n + m := by ring
        have hdiv1 : q ^ (m * (n + 1)) / q ^ m = (Fintype.card F : ℝ) ^ (m * n) := by
          rw [hexp, pow_add]; dsimp only [q]; field_simp [ne_of_gt hqm_pos]
        rw [hdiv1, Nat.cast_pow]
        have hnn : 0 ≤ q ^ (m * (n + 1)) / q ^ (2 * m) := by positivity
        linarith
      · rw [ite_eq_right h12, zero_add, hPair h12, hSpace_card]
        have hn1 : 1 ≤ n := by
          by_contra hn0
          have : n = 0 := by omega
          subst this
          exact h12 (funext fun j => Fin.elim0 j)
        have hexp : m * (n + 1) = m * (n - 1) + 2 * m := by zify [hn1]; ring
        rw [hexp, pow_add, Nat.cast_pow]
        dsimp only [q]
        have hq2m : 0 < (Fintype.card F : ℝ) ^ (2 * m) := by positivity
        field_simp [ne_of_gt hq2m]
        exact le_rfl
    calc
      (∑ x₁ ∈ G, ∑ x₂ ∈ G, ∑ Rb : Space,
          if evalFieldAffine Rb.1 Rb.2 x₁ = s ∧ evalFieldAffine Rb.1 Rb.2 x₂ = s
          then (1 : ℝ) else 0)
        ≤ ∑ x₁ ∈ G, ∑ x₂ ∈ G,
            ((if x₁ = x₂ then (Fintype.card Space : ℝ) / q ^ m else 0) +
              (Fintype.card Space : ℝ) / q ^ (2 * m)) :=
          sum_le_sum fun x₁ hx₁ => sum_le_sum fun x₂ hx₂ => hper_pair x₁ hx₁ x₂ hx₂
      _ = (Fintype.card Space : ℝ) * (((#G : ℝ) / q ^ m) + ((#G : ℝ) / q ^ m) ^ 2) := by
          simp_rw [sum_add_distrib]
          have hdiag : (∑ x₁ ∈ G, ∑ x₂ ∈ G,
              if x₁ = x₂ then (Fintype.card Space : ℝ) / q ^ m else 0) =
              (#G : ℝ) * ((Fintype.card Space : ℝ) / q ^ m) := by
            have hp : ∀ x₁ ∈ G, (∑ x₂ ∈ G,
                if x₁ = x₂ then (Fintype.card Space : ℝ) / q ^ m else 0) =
                (Fintype.card Space : ℝ) / q ^ m := fun x₁ hx₁ => by simp [hx₁]
            rw [sum_congr rfl hp, sum_const, nsmul_eq_mul]
          have hoff : (∑ _x₁ ∈ G, ∑ _x₂ ∈ G, (Fintype.card Space : ℝ) / q ^ (2 * m)) =
              (#G : ℝ) ^ 2 * ((Fintype.card Space : ℝ) / q ^ (2 * m)) := by
            simp [sq, mul_assoc]
          rw [hdiag, hoff, two_mul, pow_add]
          field_simp [ne_of_gt hqm_pos]
  set μ : ℝ := (#G : ℝ) / q ^ m
  have hμ_pos : 0 < μ := div_pos hG_pos hqm_pos
  have hvar : (∑ Rb : Space, (hits Rb - μ) ^ 2) ≤ (Fintype.card Space : ℝ) * μ := by
    have hexp : ∀ Rb : Space, (hits Rb - μ) ^ 2 = (hits Rb) ^ 2 - 2 * μ * hits Rb + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum_hits]
    linarith [hsum_sq,
      (show (Fintype.card Space : ℝ) * (μ + μ ^ 2) -
        2 * μ * ((Fintype.card Space : ℝ) * μ) + (Fintype.card Space : ℝ) * μ ^ 2 =
        (Fintype.card Space : ℝ) * μ by ring)]
  have hcheb : (#bad : ℝ) * ((1 - α) * μ) ^ 2 ≤ (Fintype.card Space : ℝ) * μ := by
    calc
      (#bad : ℝ) * ((1 - α) * μ) ^ 2
        = ∑ _Rb ∈ bad, ((1 - α) * μ) ^ 2 := by simp
      _ ≤ ∑ Rb ∈ bad, (hits Rb - μ) ^ 2 := by
            refine sum_le_sum fun Rb hRb => ?_
            have hlt : hits Rb < α * μ := (mem_filter.mp hRb).2
            have h1 : (1 - α) * μ ≤ μ - hits Rb := by linarith
            have hsq := pow_le_pow_left₀ (by positivity) h1 2
            simpa only [show (μ - hits Rb) ^ 2 = (hits Rb - μ) ^ 2 by ring] using hsq
      _ ≤ ∑ Rb : Space, (hits Rb - μ) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ (Fintype.card Space : ℝ) * μ := hvar
  rw [div_le_div_iff₀ hSpace_pos (by positivity)]
  have hmul_qm := mul_le_mul_of_nonneg_right hcheb (le_of_lt hqm_pos)
  have hμ_qm : μ * q ^ m = (#G : ℝ) := div_mul_cancel₀ _ (ne_of_gt hqm_pos)
  have hL : (#bad : ℝ) * ((1 - α) * μ) ^ 2 * q ^ m =
      (#bad : ℝ) * ((1 - α) ^ 2 * (#G : ℝ)) * μ := by
    calc
      (#bad : ℝ) * ((1 - α) * μ) ^ 2 * q ^ m
        = (#bad : ℝ) * (1 - α) ^ 2 * (μ * q ^ m) * μ := by ring
      _ = (#bad : ℝ) * ((1 - α) ^ 2 * (#G : ℝ)) * μ := by rw [hμ_qm]; ring
  have hR : (Fintype.card Space : ℝ) * μ * q ^ m = q ^ m * (Fintype.card Space : ℝ) * μ := by ring
  rw [hL, hR] at hmul_qm
  exact le_of_mul_le_mul_right hmul_qm hμ_pos

private noncomputable def rowSpanFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (R' : Fin m → Fin n → F) : Finset (Fin n → F) :=
  (univ : Finset (Fin m → F)).image (fun c => ∑ i : Fin m, c i • R' i)

private theorem mem_rowSpanFinset_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (R' : Fin m → Fin n → F) (v : Fin n → F) :
    v ∈ rowSpanFinset R' ↔ ∃ c : Fin m → F, (∑ i : Fin m, c i • R' i) = v := by
  simp [rowSpanFinset]

private theorem card_rowSpanFinset_of_linearIndependent {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m n : ℕ} {R' : Fin m → Fin n → F} (hLI : LinearIndependent F R') :
    #(rowSpanFinset R') = Fintype.card F ^ m := by
  unfold rowSpanFinset
  have hinj : Function.Injective (fun c : Fin m → F => ∑ i : Fin m, c i • R' i) := by
    intro c₁ c₂ heq
    have hdiff : (∑ i : Fin m, (c₁ i - c₂ i) • R' i) = 0 := by
      simp_rw [sub_smul, sum_sub_distrib, heq, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hLI (fun i => c₁ i - c₂ i) hdiff
    funext i
    exact sub_eq_zero.mp (hzero i)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin]

private theorem linearIndependent_finSnoc_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (R' : Fin m → Fin n → F) (v : Fin n → F) :
    LinearIndependent F (Fin.snoc R' v) ↔ LinearIndependent F R' ∧ v ∉ rowSpanFinset R' := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff, mem_rowSpanFinset_iff]
  constructor
  · intro hSnoc
    refine ⟨fun c hc => ?_, ?_⟩
    · have h0 := hSnoc (Fin.snoc c 0) (by rw [Fin.sum_univ_castSucc]; simp [hc])
      intro i
      simpa using h0 i.castSucc
    · rintro ⟨c, rfl⟩
      have h0 := hSnoc (Fin.snoc c (-1)) (by rw [Fin.sum_univ_castSucc]; simp)
      have hlast := h0 (Fin.last m)
      simp at hlast
  · rintro ⟨hLI, hnot⟩ g hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hg_last : g (Fin.last m) = 0 := by
      by_contra hne
      apply hnot
      let c_inv : F := -(g (Fin.last m))⁻¹
      refine ⟨fun i => c_inv * g i.castSucc, ?_⟩
      have h1 : g (Fin.last m) • v = -∑ i : Fin m, g i.castSucc • R' i :=
        eq_neg_of_add_eq_zero_right hg
      calc
        (∑ i : Fin m, (c_inv * g i.castSucc) • R' i)
          = c_inv • ∑ i : Fin m, g i.castSucc • R' i := by
              funext j
              simp [mul_assoc, mul_sum]
        _ = (g (Fin.last m))⁻¹ • (-∑ i : Fin m, g i.castSucc • R' i) := by
              dsimp only [c_inv]; rw [neg_smul, smul_neg]
        _ = (g (Fin.last m))⁻¹ • (g (Fin.last m) • v) := by rw [← h1]
        _ = v := inv_smul_smul₀ hne v
    rw [hg_last, zero_smul, add_zero] at hg
    have hinit := hLI (fun i => g i.castSucc) hg
    intro i
    exact Fin.lastCases hg_last hinit i

/-- Exact number of linearly independent `k`-row extensions of a linearly independent `m`-row
matrix in `F ^ n` (`m + k ≤ n`). -/
theorem card_linearIndependent_extensions {F : Type*} [Field F] [Fintype F] :
    ∀ {m k n : ℕ} (_hmk : m + k ≤ n) {R' : Fin m → Fin n → F} (_hLI : LinearIndependent F R'),
      open Classical in
      ((univ : Finset (Fin k → Fin n → F)).filter fun E =>
        LinearIndependent F (fun idx : Fin (m + k) =>
          if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩)).card =
      ∏ j : Fin k, (Fintype.card F ^ n - Fintype.card F ^ (m + j.val))
  | m, 0, n, _, R', hLI => by
    classical
    have hfilt : ((univ : Finset (Fin 0 → Fin n → F)).filter fun E =>
        LinearIndependent F (fun idx : Fin (m + 0) =>
          if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩)) = univ := by
      ext E
      simp only [mem_filter, mem_univ, true_and]
      have heq : (fun idx : Fin (m + 0) =>
          if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩) = R' := by
        funext idx; simp
      rw [heq]
      exact iff_of_true hLI trivial
    rw [hfilt, card_univ, Fintype.card_unique, Fin.prod_univ_zero]
  | m, k + 1, n, hmk, R', hLI => by
    classical
    let V := Fin n → F
    let Valid0 : Finset V := univ \ rowSpanFinset R'
    have hValid0_card : #Valid0 = Fintype.card F ^ n - Fintype.card F ^ m := by
      dsimp only [Valid0]
      rw [card_sdiff_of_subset (subset_univ _), card_univ,
        card_rowSpanFinset_of_linearIndependent hLI, Fintype.card_fun, Fintype.card_fin]
    let snocV (R₀ : Fin m → V) (v : V) : Fin (m + 1) → V := @Fin.snoc m (fun _ => V) R₀ v
    let consV (v : V) (Er : Fin k → V) : Fin (k + 1) → V := @Fin.cons k (fun _ => V) v Er
    let hcons_equiv : V × (Fin k → V) ≃ (Fin (k + 1) → V) :=
      { toFun := fun p => consV p.1 p.2
        invFun := fun E => (E 0, Fin.tail E)
        left_inv := fun ⟨v, Er⟩ =>
          Prod.ext (show consV v Er 0 = v from @Fin.cons_zero k (fun _ => V) v Er)
            (show Fin.tail (consV v Er) = Er from @Fin.tail_cons k (fun _ => V) v Er)
        right_inv := fun E => Fin.cons_self_tail E }
    have hbij : ((univ : Finset (Fin (k + 1) → V)).filter fun E =>
        LinearIndependent F (fun idx : Fin (m + (k + 1)) =>
          if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩)).card =
        ∑ v ∈ Valid0, ((univ : Finset (Fin k → V)).filter fun Er =>
          LinearIndependent F (fun idx : Fin ((m + 1) + k) =>
            if h : idx.val < m + 1 then snocV R' v ⟨idx.val, h⟩
            else Er ⟨idx.val - (m + 1), by omega⟩)).card := by
      have hcast_li : ∀ (v : V) (Er : Fin k → V),
          LinearIndependent F (fun idx : Fin (m + (k + 1)) =>
            if h : idx.val < m then R' ⟨idx.val, h⟩
            else consV v Er ⟨idx.val - m, by omega⟩) ↔
          LinearIndependent F (fun idx : Fin ((m + 1) + k) =>
            if h : idx.val < m + 1 then snocV R' v ⟨idx.val, h⟩
            else Er ⟨idx.val - (m + 1), by omega⟩) := by
        intro v Er
        let eIdx : Fin (m + (k + 1)) ≃ Fin ((m + 1) + k) := finCongr (by omega)
        have hfun_eq : (fun idx : Fin (m + (k + 1)) =>
            if h : idx.val < m then R' ⟨idx.val, h⟩
            else consV v Er ⟨idx.val - m, by omega⟩) =
            (fun idx : Fin ((m + 1) + k) =>
              if h : idx.val < m + 1 then snocV R' v ⟨idx.val, h⟩
              else Er ⟨idx.val - (m + 1), by omega⟩) ∘ eIdx := by
          funext idx
          dsimp only [Function.comp_apply, eIdx, snocV, consV]
          by_cases h1 : idx.val < m
          · have h2 : idx.val < m + 1 := by omega
            simp only [h1, h2, ↓reduceDIte, finCongr_apply, Fin.val_cast]
            have hcs : (⟨idx.val, h2⟩ : Fin (m + 1)) = (⟨idx.val, h1⟩ : Fin m).castSucc := rfl
            rw [hcs, Fin.snoc_castSucc]
          · by_cases h2 : idx.val < m + 1
            · have heq_m : idx.val = m := by omega
              simp only [h1, h2, ↓reduceDIte, finCongr_apply, Fin.val_cast]
              have hzero : (⟨idx.val - m, by omega⟩ : Fin (k + 1)) = 0 :=
                Fin.ext (by change idx.val - m = 0; omega)
              have hlast : (⟨idx.val, h2⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq_m
              rw [hzero, Fin.cons_zero, hlast, Fin.snoc_last]
            · simp only [h1, h2, ↓reduceDIte, finCongr_apply, Fin.val_cast]
              have hsucc : (⟨idx.val - m, by omega⟩ : Fin (k + 1)) =
                  (⟨idx.val - (m + 1), by omega⟩ : Fin k).succ :=
                Fin.ext (by change idx.val - m = idx.val - (m + 1) + 1; omega)
              rw [hsucc, Fin.cons_succ]
        rw [hfun_eq]
        exact linearIndependent_equiv eIdx
      have hbad_v : ∀ (v : V) (Er : Fin k → V), v ∉ Valid0 →
          ¬LinearIndependent F (fun idx : Fin ((m + 1) + k) =>
            if h : idx.val < m + 1 then snocV R' v ⟨idx.val, h⟩
            else Er ⟨idx.val - (m + 1), by omega⟩) := by
        intro v Er hvnot hFullLI
        have hSnocLI : LinearIndependent F (snocV R' v) := by
          let emb : Fin (m + 1) ↪ Fin ((m + 1) + k) :=
            ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
          have hcomp := hFullLI.comp emb emb.injective
          have heq : ((fun idx : Fin ((m + 1) + k) =>
              if h : idx.val < m + 1 then snocV R' v ⟨idx.val, h⟩
              else Er ⟨idx.val - (m + 1), by omega⟩) ∘ emb) = snocV R' v := by
            funext i
            change (if h : i.val < m + 1 then snocV R' v ⟨i.val, h⟩
              else Er ⟨i.val - (m + 1), by omega⟩) = snocV R' v i
            rw [dite_eq_left i.isLt]
          rwa [heq] at hcomp
        have hv_notin := (linearIndependent_finSnoc_iff R' v).mp hSnocLI |>.2
        exact hvnot (mem_sdiff.mpr ⟨mem_univ v, hv_notin⟩)
      have hprod_card : ((univ : Finset (Fin (k + 1) → V)).filter fun E =>
          LinearIndependent F (fun idx : Fin (m + (k + 1)) =>
            if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩)).card =
          ((univ : Finset (V × (Fin k → V))).filter fun p =>
            LinearIndependent F (fun idx : Fin ((m + 1) + k) =>
              if h : idx.val < m + 1 then snocV R' p.1 ⟨idx.val, h⟩
              else p.2 ⟨idx.val - (m + 1), by omega⟩)).card := by
        refine card_bij (fun E _ => hcons_equiv.symm E)
          (fun E hE => by
            have hli := (mem_filter.mp hE).2
            have hce : consV (hcons_equiv.symm E).1 (hcons_equiv.symm E).2 = E :=
              hcons_equiv.apply_symm_apply E
            rw [← hce, hcast_li] at hli
            exact mem_filter.mpr ⟨mem_univ _, hli⟩)
          (fun _ _ _ _ h => hcons_equiv.symm.injective h)
          (fun p hp => ⟨hcons_equiv p, by
            have hli := (mem_filter.mp hp).2
            refine mem_filter.mpr ⟨mem_univ _, (hcast_li p.1 p.2).mpr hli⟩,
            hcons_equiv.symm_apply_apply p⟩)
      rw [hprod_card, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      rw [← sum_subset (subset_univ Valid0)]
      · refine sum_congr rfl fun v _ => ?_
        rw [card_eq_sum_ones, sum_filter]
      · intro v _ hvnot
        refine sum_eq_zero fun Er _ => ?_
        rw [ite_eq_right (hbad_v v Er hvnot)]
    rw [hbij]
    have hper_v : ∀ v ∈ Valid0,
        ((univ : Finset (Fin k → V)).filter fun Er =>
          LinearIndependent F (fun idx : Fin ((m + 1) + k) =>
            if h : idx.val < m + 1 then snocV R' v ⟨idx.val, h⟩
            else Er ⟨idx.val - (m + 1), by omega⟩)).card =
        ∏ j : Fin k, (Fintype.card F ^ n - Fintype.card F ^ ((m + 1) + j.val)) := by
      intro v hv
      have hv_notin : v ∉ rowSpanFinset R' := (mem_sdiff.mp hv).2
      have hSnocLI : LinearIndependent F (snocV R' v) :=
        (linearIndependent_finSnoc_iff R' v).mpr ⟨hLI, hv_notin⟩
      exact card_linearIndependent_extensions (by omega) hSnocLI
    rw [sum_congr rfl hper_v, sum_const, smul_eq_mul, hValid0_card,
      Fin.prod_univ_succ, Nat.add_zero]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    congr 2
    simp only [Fin.val_succ]
    omega

/-- **Full-row-rank matrix count and rank-deficiency bound**: for `m ≤ n` over a finite field `F`
of size `q`:
1. Exactly `∏ j : Fin m, (q ^ n - q ^ j.val)` matrices of size `m × n` have full row rank.
2. A uniformly random `m × n` matrix fails to have full row rank with probability at most
   `1 / q ^ (n - m)`. -/
theorem not_full_row_rank_prob_le {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (hmn : m ≤ n) :
    open Classical in
    let q : ℝ := (Fintype.card F : ℝ)
    let Mat := Fin m → Fin n → F
    let fullSet := (univ : Finset Mat).filter fun R' => LinearIndependent F R'
    let badSet := (univ : Finset Mat).filter fun R' => ¬LinearIndependent F R'
    (#fullSet = ∏ j : Fin m, (Fintype.card F ^ n - Fintype.card F ^ j.val)) ∧
    ((#badSet : ℝ) / (Fintype.card Mat : ℝ) ≤ 1 / q ^ (n - m)) := by
  classical
  intro q Mat fullSet badSet
  have hEmptyLI : LinearIndependent F (Fin.elim0 : Fin 0 → Fin n → F) :=
    linearIndependent_empty_type
  have hExt := card_linearIndependent_extensions (m := 0) (k := m) (n := n) (by omega) hEmptyLI
  have hfull_eq : #fullSet = ∏ j : Fin m, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
    have hfilt_eq : fullSet =
        ((univ : Finset (Fin m → Fin n → F)).filter fun E =>
          LinearIndependent F (fun idx : Fin (0 + m) =>
            if h : idx.val < 0 then Fin.elim0 ⟨idx.val, h⟩ else E ⟨idx.val - 0, by omega⟩)) := by
      ext E
      simp only [fullSet, mem_filter, mem_univ, true_and]
      let e0 : Fin (0 + m) ≃ Fin m := finCongr (Nat.zero_add m)
      have hfn : (fun idx : Fin (0 + m) =>
          if h : idx.val < 0 then Fin.elim0 ⟨idx.val, h⟩ else E ⟨idx.val - 0, by omega⟩) =
          E ∘ e0 := by
        funext idx
        rw [dite_eq_right (Nat.not_lt_zero _)]
        dsimp only [Function.comp_apply, e0, finCongr_apply]
        congr 1
      rw [hfn, linearIndependent_equiv e0]
    rw [hfilt_eq, hExt]
    simp
  refine ⟨hfull_eq, ?_⟩
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
  have hq_pos : 0 < q := by linarith
  have hMat_card : (Fintype.card Mat : ℝ) = q ^ (m * n) := by
    dsimp only [Mat, q]
    rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm, Nat.cast_pow]
  have hMat_pos : 0 < (Fintype.card Mat : ℝ) := by rw [hMat_card]; positivity
  have hpart_nat := card_filter_add_card_filter_not (s := (univ : Finset Mat))
    (p := fun R' => LinearIndependent F R')
  rw [card_univ] at hpart_nat
  have hbad_eq : (#badSet : ℝ) / (Fintype.card Mat : ℝ) =
      1 - (#fullSet : ℝ) / (Fintype.card Mat : ℝ) := by
    have hr : (#fullSet : ℝ) + (#badSet : ℝ) = (Fintype.card Mat : ℝ) := by exact_mod_cast hpart_nat
    field_simp [ne_of_gt hMat_pos]
    linarith
  have hratio_prod : (#fullSet : ℝ) / (Fintype.card Mat : ℝ) =
      ∏ j : Fin m, (1 - q ^ j.val / q ^ n) := by
    rw [hfull_eq, hMat_card, Nat.cast_prod]
    have hqn_prod : q ^ (m * n) = ∏ _j : Fin m, q ^ n := by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    rw [hqn_prod, ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    have hj_le : Fintype.card F ^ j.val ≤ Fintype.card F ^ n :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_of_lt j.isLt) hmn)
    rw [Nat.cast_sub hj_le, Nat.cast_pow, Nat.cast_pow]
    dsimp only [q]
    have hqn_pos : 0 < (Fintype.card F : ℝ) ^ n := pow_pos hq_pos n
    field_simp [ne_of_gt hqn_pos]
  have hweier : ∀ (k : ℕ) (u : ℕ → ℝ), (∀ j < k, 0 ≤ u j ∧ u j ≤ 1) →
      0 ≤ (∏ j ∈ range k, (1 - u j)) ∧ (∏ j ∈ range k, (1 - u j)) ≤ 1 ∧
        1 - (∏ j ∈ range k, (1 - u j)) ≤ ∑ j ∈ range k, u j := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro u hu
      rw [prod_range_succ, sum_range_succ]
      rcases ih u (fun j hj => hu j (Nat.lt_succ_of_lt hj)) with ⟨hPk0, hPk1, hik⟩
      rcases hu k (Nat.lt_succ_self k) with ⟨hk0, hk1⟩
      refine ⟨mul_nonneg hPk0 (by linarith), ?_, ?_⟩
      · nlinarith
      · nlinarith
  have hsum_geom : (∑ j ∈ range m, q ^ j / q ^ n) ≤ 1 / q ^ (n - m) := by
    have hdiv_eq : (∑ j ∈ range m, q ^ j / q ^ n) = (∑ j ∈ range m, q ^ j) / q ^ n := by
      simp_rw [div_eq_mul_inv]
      rw [sum_mul]
    rw [hdiv_eq]
    have hgeom : ∀ k : ℕ, (q - 1) * (∑ j ∈ range k, q ^ j) = q ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
    have hsum_le_qm : (∑ j ∈ range m, q ^ j) ≤ q ^ m := by
      have h1 : (q - 1) * (∑ j ∈ range m, q ^ j) ≤ (q - 1) * q ^ m := by
        rw [hgeom m]
        have : (1 : ℝ) ≤ q - 1 := by linarith
        nlinarith [pow_pos hq_pos m]
      exact le_of_mul_le_mul_left h1 (by linarith)
    calc
      (∑ j ∈ range m, q ^ j) / q ^ n
        ≤ q ^ m / q ^ n := div_le_div_of_nonneg_right hsum_le_qm (by positivity)
      _ = 1 / q ^ (n - m) := by
          have hexp : q ^ n = q ^ m * q ^ (n - m) := by
            conv_lhs => rw [← Nat.add_sub_of_le hmn, pow_add]
          rw [hexp]
          have hqm_ne : q ^ m ≠ 0 := ne_of_gt (pow_pos hq_pos m)
          have hqnm_ne : q ^ (n - m) ≠ 0 := ne_of_gt (pow_pos hq_pos (n - m))
          field_simp [hqm_ne, hqnm_ne]
  rw [hbad_eq, hratio_prod, Fin.prod_univ_eq_prod_range (fun j => 1 - q ^ j / q ^ n) m]
  refine le_trans (hweier m (fun j => q ^ j / q ^ n) fun j hj => ?_).2.2 hsum_geom
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (pow_pos hq_pos n)]
  exact pow_le_pow_right₀ (by linarith) (le_trans (le_of_lt hj) hmn)

/-- Any nonsingular `n × n` affine map `x ↦ R x + b` is a bijection on `Fin n → F`. -/
theorem evalFieldAffine_bijective_of_linearIndependent {F : Type*} [Field F] [Finite F]
    {n : ℕ} {R : Fin n → Fin n → F} (hLI : LinearIndependent F R)
    (b : Fin n → F) :
    Function.Bijective (evalFieldAffine R b) := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  have hSpanAll : rowSpanFinset R = univ :=
    eq_univ_of_card _ (by
      rw [card_rowSpanFinset_of_linearIndependent hLI, Fintype.card_fun, Fintype.card_fin])
  have hLinInj :
      Function.Injective (fun x : Fin n → F => fun i : Fin n => ∑ j : Fin n, R i j * x j) := by
    intro x y hxy
    funext k
    let ek : Fin n → F := fun j => if j = k then 1 else 0
    have hek_mem : ek ∈ rowSpanFinset R := by rw [hSpanAll]; exact mem_univ ek
    rcases (mem_rowSpanFinset_iff R ek).mp hek_mem with ⟨c, hc⟩
    have hdiff_i : ∀ i : Fin n, (∑ j : Fin n, R i j * (x j - y j)) = 0 := by
      intro i
      have hi := congrFun hxy i
      dsimp only at hi
      simp_rw [mul_sub, sum_sub_distrib, hi, sub_self]
    have hzero : x k - y k = 0 := by
      calc
        x k - y k = ∑ j : Fin n, ek j * (x j - y j) := by simp [ek]
        _ = ∑ j : Fin n, (∑ i : Fin n, c i * R i j) * (x j - y j) := by
              refine sum_congr rfl fun j _ => ?_
              have hcj := congrFun hc j
              rw [Finset.sum_apply] at hcj
              simp only [Pi.smul_apply, smul_eq_mul] at hcj
              rw [← hcj]
        _ = ∑ i : Fin n, c i * (∑ j : Fin n, R i j * (x j - y j)) := by
              simp_rw [sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              exact sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [hdiff_i]
    exact sub_eq_zero.mp hzero
  have hAffInj : Function.Injective (evalFieldAffine R b) := by
    intro x y hxy
    apply hLinInj
    funext i
    have hi := congrFun hxy i
    simp only [evalFieldAffine] at hi
    linear_combination hi
  exact Finite.injective_iff_bijective.mp hAffInj

/-- Exact fiber cardinality `#{x | first_m (R x + b) = s} = q ^ (n - m)` for any nonsingular
`n × n` matrix `R` (`m ≤ n`). -/
theorem card_nonsingular_subspace_fiber {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hmn : m ≤ n) {R : Fin n → Fin n → F} (hLI : LinearIndependent F R)
    (b : Fin n → F) (s : Fin m → F) :
    ((univ : Finset (Fin n → F)).filter fun x =>
      (fun i : Fin m => evalFieldAffine R b x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩) = s).card =
    Fintype.card F ^ (n - m) := by
  let affEqv : (Fin n → F) ≃ (Fin n → F) :=
    Equiv.ofBijective (evalFieldAffine R b) (evalFieldAffine_bijective_of_linearIndependent hLI b)
  let tailSet : Finset (Fin (n - m) → F) := univ
  have htail_card : #tailSet = Fintype.card F ^ (n - m) := by simp [tailSet]
  rw [← htail_card]
  symm
  refine card_bij (fun (t : Fin (n - m) → F) _ => affEqv.symm (joinVec hmn s t))
    (fun t _ => by
      simp only [mem_filter, mem_univ, true_and]
      have hev : evalFieldAffine R b (affEqv.symm (joinVec hmn s t)) = joinVec hmn s t :=
        affEqv.apply_symm_apply _
      rw [hev]
      funext i
      simp [joinVec, i.isLt])
    (fun t₁ _ t₂ _ h => by
      have hj := affEqv.symm.injective h
      have hp := (joinVecEquiv F hmn).injective (a₁ := (s, t₁)) (a₂ := (s, t₂)) hj
      exact (Prod.mk.inj hp).2)
    (fun x hx => by
      have hsx := (mem_filter.mp hx).2
      let y := evalFieldAffine R b x
      let t : Fin (n - m) → F := fun l => y ⟨m + l.val, by omega⟩
      refine ⟨t, mem_univ t, ?_⟩
      have hy : joinVec hmn s t = y := by
        funext k
        by_cases hk : k.val < m
        · have hi := congrFun hsx ⟨k.val, hk⟩
          simpa [joinVec, hk, y] using hi.symm
        · simp only [joinVec, dite_eq_right hk, t]
          congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hy]
      exact affEqv.symm_apply_apply x)

private theorem cond_prob_le_add_compl {a p x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hxa : x ≤ a) (hxp : x ≤ p) :
    x / p ≤ a + (1 - p) := by
  rw [div_le_iff₀ hp]
  by_cases hap : a ≤ p
  · have hnn : 0 ≤ (p - a) * (1 - p) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · nlinarith

/-- **Random nonsingular affine transformation agreement preservation**:
let `G ⊆ F ^ n` be nonempty with density `δ = #G / q ^ n` (`1 ≤ i ≤ n`, `α < 1`). Over a uniformly
chosen nonsingular `n × n` matrix `R` and shift `b`, for any target suffix
`s : Fin (n - i + 1) → F`, the fraction of pairs `(R, b)` whose fiber `S_{R, b}` has relative
intersection with `G` below `α * δ` is at most
`(1 / q ^ (i - 1)) * (1 + 1 / (δ * (1 - α) ^ 2))`. -/
theorem random_nonsingular_transform_agreement_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (G : Finset (Fin n → F)) (hG_ne : G.Nonempty)
    (s : Fin (n - i + 1) → F) {α : ℝ} (hα : α < 1) :
    open Classical in
    let m := n - i + 1
    let q : ℝ := (Fintype.card F : ℝ)
    let δ : ℝ := (#G : ℝ) / (q ^ n)
    let NonsingSpace := {R : Fin n → Fin n → F // LinearIndependent F R} × (Fin n → F)
    let badNonsing := (univ : Finset NonsingSpace).filter fun Rb =>
      let S_Rb := (univ : Finset (Fin n → F)).filter fun x =>
        (fun k : Fin m => evalFieldAffine Rb.1.1 Rb.2 x ⟨k.val, by omega⟩) = s
      ((#(S_Rb ∩ G) : ℝ) / (#S_Rb : ℝ)) < α * δ
    (#badNonsing : ℝ) / (Fintype.card NonsingSpace : ℝ) ≤
      (1 / q ^ (i - 1)) * (1 + 1 / (δ * (1 - α) ^ 2)) := by
  classical
  intro m q δ NonsingSpace badNonsing
  have hm_le_n : m ≤ n := by dsimp only [m]; omega
  have hnm_eq : n - m = i - 1 := by dsimp only [m]; omega
  have hq_pos : 0 < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hG_pos : 0 < (#G : ℝ) := Nat.cast_pos.mpr hG_ne.card_pos
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let AllSubSpace := (Fin m → Fin n → F) × (Fin m → F)
  let FullSubSet : Finset AllSubSpace := univ.filter fun Rb' => LinearIndependent F Rb'.1
  let BadSubSet : Finset AllSubSpace :=
    univ.filter fun Rb' =>
      (((G.filter fun x => evalFieldAffine Rb'.1 Rb'.2 x = s).card : ℝ) < α * ((#G : ℝ) / q ^ m))
  let extFactor : ℕ :=
    (∏ j : Fin (n - m), (Fintype.card F ^ n - Fintype.card F ^ (m + j.val))) *
      Fintype.card F ^ (n - m)
  have hextFactor_pos : 0 < extFactor := by
    dsimp only [extFactor]
    refine Nat.mul_pos (prod_pos fun j _ => ?_) (pow_pos Fintype.card_pos _)
    have hlt : m + j.val < n := by omega
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card hlt)
  let projSub (Rb : NonsingSpace) : AllSubSpace :=
    (fun k : Fin m => Rb.1.1 ⟨k.val, by omega⟩, fun k : Fin m => Rb.2 ⟨k.val, by omega⟩)
  have hproj_fiber : ∀ Rb' ∈ FullSubSet,
      ((univ : Finset NonsingSpace).filter fun Rb => projSub Rb = Rb').card = extFactor := by
    intro ⟨R', b'⟩ hRb'
    have hLI' : LinearIndependent F R' := (mem_filter.mp hRb').2
    have hExtCard := card_linearIndependent_extensions (k := n - m) (by omega) hLI'
    let ValidExt := (univ : Finset (Fin (n - m) → Fin n → F)).filter fun E =>
      LinearIndependent F (fun idx : Fin (m + (n - m)) =>
        if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩)
    let TailB := univ (α := Fin (n - m) → F)
    have hprod_ext : #(ValidExt ×ˢ TailB) = extFactor := by
      rw [card_product, hExtCard]
      simp [TailB, extFactor]
    rw [← hprod_ext]
    symm
    let eMN : Fin n ≃ Fin (m + (n - m)) := finCongr (Nat.add_sub_of_le hm_le_n).symm
    refine card_bij
      (fun (Et : (Fin (n - m) → Fin n → F) × (Fin (n - m) → F)) hEt =>
        let R_full : Fin n → Fin n → F := fun idx =>
          if h : idx.val < m then R' ⟨idx.val, h⟩ else Et.1 ⟨idx.val - m, by omega⟩
        have hLI_full : LinearIndependent F R_full := by
          have hli0 := (mem_filter.mp (mem_product.mp hEt).1).2
          have heq : (fun idx : Fin (m + (n - m)) =>
              if h : idx.val < m then R' ⟨idx.val, h⟩ else Et.1 ⟨idx.val - m, by omega⟩) =
              R_full ∘ eMN.symm := by funext idx; rfl
          rw [heq, linearIndependent_equiv eMN.symm] at hli0
          exact hli0
        (⟨R_full, hLI_full⟩, joinVec hm_le_n b' Et.2))
      (fun Et _ => by
        refine mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ ?_⟩
        · funext k; simp [projSub, k.isLt]
        · funext k; simp [projSub, joinVec, k.isLt])
      (fun Et₁ _ Et₂ _ heq => by
        have hR := congrArg (fun z : NonsingSpace => z.1.1) heq
        have hb := congrArg Prod.snd heq
        refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
        · have hl := congrFun hR ⟨m + l.val, by omega⟩
          have hnot : ¬(m + l.val < m) := by omega
          have hsub : (⟨m + l.val - m, by omega⟩ : Fin (n - m)) = l :=
            Fin.ext (by dsimp only; omega)
          simpa [hnot, hsub] using hl
        · have hl := congrFun hb ⟨m + l.val, by omega⟩
          have hnot : ¬(m + l.val < m) := by omega
          have hsub : (⟨m + l.val - m, by omega⟩ : Fin (n - m)) = l :=
            Fin.ext (by dsimp only; omega)
          simpa [joinVec, hnot, hsub] using hl)
      (fun Rb hRb => by
        have hp := (mem_filter.mp hRb).2
        have hR_proj : (fun k : Fin m => Rb.1.1 ⟨k.val, by omega⟩) = R' := congrArg Prod.fst hp
        have hb_proj : (fun k : Fin m => Rb.2 ⟨k.val, by omega⟩) = b' := congrArg Prod.snd hp
        let E : Fin (n - m) → Fin n → F := fun l => Rb.1.1 ⟨m + l.val, by omega⟩
        let tb : Fin (n - m) → F := fun l => Rb.2 ⟨m + l.val, by omega⟩
        have hR_eq : (fun idx : Fin (m + (n - m)) =>
            if h : idx.val < m then R' ⟨idx.val, h⟩ else E ⟨idx.val - m, by omega⟩) =
            Rb.1.1 ∘ eMN.symm := by
          funext idx
          by_cases h : idx.val < m
          · rw [dite_eq_left h, ← hR_proj]; rfl
          · rw [dite_eq_right h]
            dsimp only [Function.comp_apply, E, eMN, finCongr_symm]
            exact congrArg Rb.1.1 (Fin.ext (by simp only [finCongr_apply, Fin.val_cast]; omega))
        have hE_mem : E ∈ ValidExt := by
          refine mem_filter.mpr ⟨mem_univ E, ?_⟩
          rw [hR_eq]
          exact (linearIndependent_equiv eMN.symm).mpr Rb.1.2
        refine ⟨(E, tb), mem_product.mpr ⟨hE_mem, mem_univ tb⟩, ?_⟩
        refine Prod.ext (Subtype.ext (funext fun idx => ?_)) (funext fun idx => ?_)
        · by_cases h : idx.val < m
          · dsimp only; rw [dite_eq_left h, ← hR_proj]
          · dsimp only [E]; rw [dite_eq_right h]
            exact congrArg Rb.1.1 (Fin.ext (by dsimp only; omega))
        · by_cases h : idx.val < m
          · simp [joinVec, h, ← hb_proj]
          · simp only [joinVec, dite_eq_right h, tb]
            exact congrArg Rb.2 (Fin.ext (by dsimp only; omega)))
  have hproj_in_full : ∀ Rb : NonsingSpace, projSub Rb ∈ FullSubSet := by
    intro Rb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    let emb : Fin m ↪ Fin n := ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    exact Rb.1.2.comp emb emb.injective
  have hbad_iff : ∀ Rb : NonsingSpace, Rb ∈ badNonsing ↔ projSub Rb ∈ BadSubSet := by
    intro Rb
    simp only [badNonsing, BadSubSet, mem_filter, mem_univ, true_and]
    have hcard_S : ((univ : Finset (Fin n → F)).filter fun x =>
        (fun k : Fin m => evalFieldAffine Rb.1.1 Rb.2 x ⟨k.val, by omega⟩) = s).card =
        Fintype.card F ^ (n - m) :=
      card_nonsingular_subspace_fiber hm_le_n Rb.1.2 Rb.2 s
    have hinter_eq : (((univ : Finset (Fin n → F)).filter fun x =>
        (fun k : Fin m => evalFieldAffine Rb.1.1 Rb.2 x ⟨k.val, by omega⟩) = s) ∩ G) =
        G.filter fun x => evalFieldAffine (projSub Rb).1 (projSub Rb).2 x = s := by
      ext x
      simp only [mem_inter, mem_filter, mem_univ, true_and, and_comm]
      refine and_congr_right fun _ => ?_
      simp [projSub, evalFieldAffine, funext_iff]
    rw [hinter_eq, hcard_S, Nat.cast_pow]
    have hqnm_pos : 0 < q ^ (n - m) := pow_pos hq_pos (n - m)
    have hratio_eq : α * δ * q ^ (n - m) = α * ((#G : ℝ) / q ^ m) := by
      dsimp only [δ, q]
      have hexp : (Fintype.card F : ℝ) ^ n =
          (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ (n - m) := by
        conv_lhs => rw [← Nat.add_sub_of_le hm_le_n, pow_add]
      rw [hexp]
      have hqm_pos : 0 < (Fintype.card F : ℝ) ^ m := pow_pos hq_pos m
      field_simp [ne_of_gt hqm_pos, ne_of_gt hqnm_pos]
    change _ / q ^ (n - m) < α * δ ↔ _ < α * ((#G : ℝ) / q ^ m)
    rw [div_lt_iff₀ hqnm_pos, hratio_eq]
  have htot_nonsing : Fintype.card NonsingSpace = #FullSubSet * extFactor := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset NonsingSpace)) (t := FullSubSet)
      (f := projSub) (fun Rb _ => hproj_in_full Rb)
    rw [card_univ, sum_congr rfl (fun Rb' hRb' => hproj_fiber Rb' hRb'), sum_const,
      smul_eq_mul] at h
    exact h
  have hbad_nonsing : #badNonsing = #(BadSubSet ∩ FullSubSet) * extFactor := by
    have h := card_eq_sum_card_fiberwise (s := badNonsing) (t := BadSubSet ∩ FullSubSet)
      (f := projSub) (fun Rb hRb => mem_inter.mpr ⟨(hbad_iff Rb).mp hRb, hproj_in_full Rb⟩)
    have hfib_bad : ∀ Rb' ∈ BadSubSet ∩ FullSubSet,
        (badNonsing.filter fun Rb => projSub Rb = Rb').card = extFactor := by
      intro Rb' hRb'
      rcases mem_inter.mp hRb' with ⟨hB, hF⟩
      have hfeq : (badNonsing.filter fun Rb => projSub Rb = Rb') =
          (univ : Finset NonsingSpace).filter fun Rb => projSub Rb = Rb' := by
        ext Rb
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun hp => ⟨(hbad_iff Rb).mpr (hp ▸ hB), hp⟩⟩
      rw [hfeq]
      exact hproj_fiber Rb' hF
    rw [sum_congr rfl hfib_bad, sum_const, smul_eq_mul] at h
    exact h
  have hFull_nonempty : FullSubSet.Nonempty := by
    let idSub : Fin m → Fin n → F := fun k j => if k.val = j.val then 1 else 0
    refine ⟨(idSub, 0), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hk := congrFun hg ⟨k.val, by omega⟩
    rw [Finset.sum_apply] at hk
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, idSub] at hk
    rw [sum_eq_single k] at hk
    · simpa using hk
    · intro k' _ hne
      have hne_val : k'.val ≠ k.val := fun h => hne (Fin.ext h)
      simp [hne_val]
    · intro hnot; exact absurd (mem_univ k) hnot
  have : Nonempty AllSubSpace := ⟨(0, 0)⟩
  have hAll_pos : 0 < (Fintype.card AllSubSpace : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFull_pos : 0 < (#FullSubSet : ℝ) := Nat.cast_pos.mpr hFull_nonempty.card_pos
  have hext_pos_r : 0 < (extFactor : ℝ) := Nat.cast_pos.mpr hextFactor_pos
  have hratio_eq_cond : (#badNonsing : ℝ) / (Fintype.card NonsingSpace : ℝ) =
      ((#(BadSubSet ∩ FullSubSet) : ℝ) / (Fintype.card AllSubSpace : ℝ)) /
        ((#FullSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ)) := by
    rw [htot_nonsing, hbad_nonsing]
    push_cast
    field_simp [ne_of_gt hAll_pos, ne_of_gt hFull_pos, ne_of_gt hext_pos_r]
  rw [hratio_eq_cond]
  have hp_le1 : (#FullSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ) ≤ 1 := by
    rw [div_le_one hAll_pos]
    exact_mod_cast card_le_univ FullSubSet
  have hcond := cond_prob_le_add_compl
    (a := (#BadSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ))
    (p := (#FullSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ))
    (x := (#(BadSubSet ∩ FullSubSet) : ℝ) / (Fintype.card AllSubSpace : ℝ))
    (div_pos hFull_pos hAll_pos) hp_le1
    (div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card inter_subset_left) (le_of_lt hAll_pos))
    (div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card inter_subset_right) (le_of_lt hAll_pos))
  have hCheb := affine_subspace_agreement_chebyshev (F := F) (m := m) (n := n) s G hG_ne hα
  have hRankDef := (not_full_row_rank_prob_le (F := F) hm_le_n).2
  have hCompl_le : 1 - (#FullSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ) ≤ 1 / q ^ (n - m) := by
    let Mat := Fin m → Fin n → F
    have hFullProd : FullSubSet =
        ((univ : Finset Mat).filter fun R' => LinearIndependent F R') ×ˢ
          (univ : Finset (Fin m → F)) := by
      ext ⟨R', b'⟩
      dsimp only [FullSubSet, AllSubSpace, Mat]
      simp
    have : Nonempty Mat := ⟨0⟩
    have : Nonempty (Fin m → F) := ⟨0⟩
    have hMat_pos : 0 < (Fintype.card Mat : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hB_pos : 0 < (Fintype.card (Fin m → F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hfrac : (#FullSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ) =
        (((univ : Finset Mat).filter fun R' => LinearIndependent F R').card : ℝ) /
          (Fintype.card Mat : ℝ) := by
      dsimp only [AllSubSpace, Mat] at *
      rw [hFullProd, card_product, card_univ, Fintype.card_prod]
      push_cast
      field_simp [ne_of_gt hMat_pos, ne_of_gt hB_pos]
    have hpartM := card_filter_add_card_filter_not (s := (univ : Finset Mat))
      (p := fun R' => LinearIndependent F R')
    rw [card_univ] at hpartM
    have hpart_r :
        (((univ : Finset Mat).filter fun R' => LinearIndependent F R').card : ℝ) +
        (((univ : Finset Mat).filter fun R' => ¬LinearIndependent F R').card : ℝ) =
        (Fintype.card Mat : ℝ) := by exact_mod_cast hpartM
    have hsub_eq : 1 - (#FullSubSet : ℝ) / (Fintype.card AllSubSpace : ℝ) =
        (((univ : Finset Mat).filter fun R' => ¬LinearIndependent F R').card : ℝ) /
          (Fintype.card Mat : ℝ) := by
      rw [hfrac]
      field_simp [ne_of_gt hMat_pos]
      linarith
    rw [hsub_eq]
    exact hRankDef
  have hqm_term : q ^ m / ((1 - α) ^ 2 * (#G : ℝ)) =
      (1 / q ^ (i - 1)) * (1 / (δ * (1 - α) ^ 2)) := by
    dsimp only [δ]
    have hexp : q ^ n = q ^ m * q ^ (i - 1) := by
      rw [← hnm_eq]
      conv_lhs => rw [← Nat.add_sub_of_le hm_le_n, pow_add]
    rw [hexp]
    have hqm_ne : q ^ m ≠ 0 := ne_of_gt (pow_pos hq_pos m)
    have hqi_ne : q ^ (i - 1) ≠ 0 := ne_of_gt (pow_pos hq_pos (i - 1))
    have h1a_ne : (1 - α) ^ 2 ≠ 0 := ne_of_gt (pow_pos (by linarith) 2)
    field_simp [hqm_ne, hqi_ne, h1a_ne, ne_of_gt hG_pos]
  rw [hnm_eq] at hCompl_le
  have hsum_target : (1 / q ^ (i - 1)) * (1 + 1 / (δ * (1 - α) ^ 2)) =
      q ^ m / ((1 - α) ^ 2 * (#G : ℝ)) + 1 / q ^ (i - 1) := by
    rw [hqm_term]; ring
  linarith [hcond, hCheb, hCompl_le, hsum_target]

/-- **Bad-transform union bound below `2 / 3`**: for `q ≥ 3`, `d + 1 ≤ q`, `δ ≥ (d + 1) / q`,
`α < 1`, and `α ≤ 1 - 1 / q`, the union bound across all extension levels and `d + 1` slices
satisfies `(d + 1) * (1 + 1 / (δ * (1 - α) ^ 2)) * ∑_{k < steps} (1 / q ^ (4 + k)) < 2 / 3`. -/
theorem bad_transform_union_bound_lt_two_thirds {q δ α : ℝ} {d steps : ℕ}
    (hq3 : 3 ≤ q) (hdq : (d : ℝ) + 1 ≤ q)
    (hδ : ((d : ℝ) + 1) / q ≤ δ) (hα_lt1 : α < 1) (hα : α ≤ 1 - 1 / q) :
    ((d : ℝ) + 1) * (1 + 1 / (δ * (1 - α) ^ 2)) *
      (∑ k ∈ range steps, 1 / q ^ (4 + k)) < 2 / 3 := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hgeom_lt : (∑ k ∈ range steps, 1 / q ^ (4 + k)) < 1 / (q ^ 3 * (q - 1)) := by
    have hfactor : (∑ k ∈ range steps, 1 / q ^ (4 + k)) =
        (1 / q ^ 4) * ∑ k ∈ range steps, (1 / q) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, one_div_pow]
      field_simp [ne_of_gt hq_pos]
    have htel : ∀ M : ℕ, (1 - 1 / q) * (∑ k ∈ range M, (1 / q) ^ k) = 1 - (1 / q) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsum_lt : (∑ k ∈ range steps, (1 / q) ^ k) < q / (q - 1) := by
      have h1q_pos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq_pos]; linarith
      have hpow_pos : 0 < (1 / q) ^ steps := by positivity
      have hmul_lt : (1 - 1 / q) * (∑ k ∈ range steps, (1 / q) ^ k) < 1 := by
        rw [htel steps]; linarith
      have hdiv_eq : 1 / (1 - 1 / q) = q / (q - 1) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
      rw [← hdiv_eq, lt_div_iff₀ h1q_pos, mul_comm]
      exact hmul_lt
    rw [hfactor]
    calc
      (1 / q ^ 4) * (∑ k ∈ range steps, (1 / q) ^ k)
        < (1 / q ^ 4) * (q / (q - 1)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = 1 / (q ^ 3 * (q - 1)) := by field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
  have h1a_ge : 1 / q ≤ 1 - α := by linarith
  have h1a_sq : (1 / q) ^ 2 ≤ (1 - α) ^ 2 := pow_le_pow_left₀ (by positivity) h1a_ge 2
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hdenom_lb : ((d : ℝ) + 1) / q ^ 3 ≤ δ * (1 - α) ^ 2 := by
    calc
      ((d : ℝ) + 1) / q ^ 3 = (((d : ℝ) + 1) / q) * (1 / q) ^ 2 := by
          field_simp [ne_of_gt hq_pos]
      _ ≤ δ * (1 - α) ^ 2 := mul_le_mul hδ h1a_sq (by positivity) (le_of_lt hδ_pos)
  have hterm_ub : ((d : ℝ) + 1) * (1 + 1 / (δ * (1 - α) ^ 2)) ≤ (d : ℝ) + 1 + q ^ 3 := by
    have hdiv_le : 1 / (δ * (1 - α) ^ 2) ≤ q ^ 3 / ((d : ℝ) + 1) := by
      rw [one_div_le (by positivity) (by positivity), one_div_div]
      exact hdenom_lb
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    calc
      ((d : ℝ) + 1) * (1 + 1 / (δ * (1 - α) ^ 2))
        ≤ ((d : ℝ) + 1) * (1 + q ^ 3 / ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hd1_pos)
      _ = (d : ℝ) + 1 + q ^ 3 := by field_simp [ne_of_gt hd1_pos]
  have hsum_nn : 0 ≤ ∑ k ∈ range steps, 1 / q ^ (4 + k) := sum_nonneg fun _ _ => by positivity
  calc
    ((d : ℝ) + 1) * (1 + 1 / (δ * (1 - α) ^ 2)) * (∑ k ∈ range steps, 1 / q ^ (4 + k))
      ≤ ((d : ℝ) + 1 + q ^ 3) * (∑ k ∈ range steps, 1 / q ^ (4 + k)) :=
        mul_le_mul_of_nonneg_right hterm_ub hsum_nn
    _ < ((d : ℝ) + 1 + q ^ 3) * (1 / (q ^ 3 * (q - 1))) :=
        mul_lt_mul_of_pos_left hgeom_lt (by positivity)
    _ ≤ (q + q ^ 3) * (1 / (q ^ 3 * (q - 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / (q ^ 2 * (q - 1)) + 1 / (q - 1) := by
        field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
    _ ≤ 1 / 18 + 1 / 2 := by
        have h18 : (18 : ℝ) ≤ q ^ 2 * (q - 1) := by nlinarith
        have h2 : (2 : ℝ) ≤ q - 1 := by linarith
        exact add_le_add (one_div_le_one_div_of_le (by norm_num) h18)
          (one_div_le_one_div_of_le (by norm_num) h2)
    _ < 2 / 3 := by norm_num

/-- Elementary decay lower bound `(1 / 3 : ℝ) ≤ (1 - 1 / (d₀ + 1)) ^ d₀` for all `d₀ : ℕ`. -/
theorem one_third_le_one_sub_inv_succ_pow (d₀ : ℕ) :
    (1 / 3 : ℝ) ≤ (1 - 1 / ((d₀ : ℝ) + 1)) ^ d₀ := by
  rcases d₀ with _ | d₀
  · norm_num
  · set m : ℕ := d₀ + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbase : 1 - 1 / ((m : ℝ) + 1) = 1 / (1 + 1 / (m : ℝ)) := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1_pos
      have h1m_ne : 1 + 1 / (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne, hm1_ne, h1m_ne]
      ring
    change (1 / 3 : ℝ) ≤ (1 - 1 / ((m : ℝ) + 1)) ^ m
    rw [hbase, one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hbinom_term : ∀ k ≤ m,
        (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k ≤
          if k = 0 then 1 else (1 / 2 : ℝ) ^ (k - 1) := by
      intro k _
      rcases k with _ | _ | k'
      · simp
      · simp [Nat.choose_one_right]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have h2pow_all : ∀ r : ℕ, 2 ^ (r + 1) ≤ Nat.factorial (r + 2) := by
          intro r
          induction r with
          | zero => decide
          | succ j ih =>
            rw [pow_succ', Nat.factorial_succ (j + 2)]
            exact Nat.mul_le_mul (by omega) ih
        have hchoose_all : ∀ M r : ℕ, Nat.choose M r * Nat.factorial r ≤ M ^ r := by
          intro M
          induction M with
          | zero => intro r; rcases r with _ | r' <;> simp
          | succ M ihM =>
            intro r
            rcases r with _ | r'
            · simp
            · have hc := Nat.add_one_mul_choose_eq M r'
              have hid : Nat.choose (M + 1) (r' + 1) * Nat.factorial (r' + 1) =
                  (M + 1) * (Nat.choose M r' * Nat.factorial r') := by
                rw [Nat.factorial_succ]
                calc
                  Nat.choose (M + 1) (r' + 1) * ((r' + 1) * Nat.factorial r')
                    = (Nat.choose (M + 1) (r' + 1) * (r' + 1)) * Nat.factorial r' := by ring
                  _ = ((M + 1) * Nat.choose M r') * Nat.factorial r' := by rw [← hc]
                  _ = (M + 1) * (Nat.choose M r' * Nat.factorial r') := by ring
              rw [hid, pow_succ']
              exact (Nat.mul_le_mul_left (M + 1) (ihM r')).trans
                (Nat.mul_le_mul_left (M + 1) (Nat.pow_le_pow_left (Nat.le_succ M) r'))
        have hmul_nat : Nat.choose m (k' + 2) * 2 ^ (k' + 1) ≤ m ^ (k' + 2) :=
          le_trans (Nat.mul_le_mul_left _ (h2pow_all k')) (hchoose_all m (k' + 2))
        have hmul_r : (Nat.choose m (k' + 2) : ℝ) * (2 : ℝ) ^ (k' + 1) ≤ (m : ℝ) ^ (k' + 2) := by
          exact_mod_cast hmul_nat
        rw [one_div_pow, one_div_pow]
        change (Nat.choose m (k' + 2) : ℝ) * (1 / (m : ℝ) ^ (k' + 2)) ≤ 1 / (2 : ℝ) ^ (k' + 1)
        rw [mul_one_div, div_le_div_iff₀ (pow_pos hm_pos (k' + 2)) (by positivity)]
        linarith only [hmul_r]
    have hexpand : (1 + 1 / (m : ℝ)) ^ m =
        ∑ k ∈ range (m + 1), (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k := by
      rw [add_comm, add_pow]
      exact sum_congr rfl fun k _ => by simp [mul_comm]
    have hgeom2 : ∀ K : ℕ, (∑ j ∈ range K, (1 / 2 : ℝ) ^ j) ≤ 2 := by
      intro K
      have htel : ∀ J : ℕ, (∑ j ∈ range J, (1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ J := by
        intro J
        induction J with
        | zero => norm_num
        | succ J ih => rw [sum_range_succ, ih, pow_succ]; ring
      rw [htel K]
      have : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
      linarith
    rw [hexpand]
    calc
      (∑ k ∈ range (m + 1), (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k)
        ≤ ∑ k ∈ range (m + 1), (if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (k - 1)) :=
          sum_le_sum fun k hk => hbinom_term k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      _ = 1 + ∑ j ∈ range m, (1 / 2 : ℝ) ^ j := by
          rw [sum_range_succ']
          simp [add_comm]
      _ ≤ 3 := by linarith [hgeom2 m]

/-- **Recursive list-decoding recurrence and uniform `72 / δ₀ ^ 2` list-size bound**:
1. Closed-form upper bound `(A * (d₀ + 2) * M) ^ (d + 1) * T` (and `* φ`) for recursive
   cost and failure-probability recurrences across degrees `0 ≤ d ≤ d₀`.
2. When `α ≥ 1 - 1 / (d₀ + 1)` and `δ₀ ≥ 6 * √(2 * d₀ / q)`, every recursive level `1 ≤ d ≤ d₀`
   satisfies `√(d / q) < δ_half` and `(1 - d / q) / (δ_half ^ 2 - d / q) ≤ 72 / δ₀ ^ 2` for
   `δ_half = α ^ (d₀ - d) * (δ₀ / 2)`. -/
theorem recursive_list_decoding_recurrence_and_list_bound :
    (∀ {d₀ : ℕ} {A M T φ : ℝ} (F P : ℕ → ℝ),
      1 ≤ A → 1 ≤ M → 0 ≤ T → 0 ≤ φ →
      (∀ d ≤ d₀, 0 ≤ F d ∧ 0 ≤ P d) →
      F 0 ≤ T → P 0 = 0 →
      (∀ d < d₀,
        F (d + 1) ≤ A * (((d : ℝ) + 2) * F d + M ^ (d + 2) * T) ∧
        P (d + 1) ≤ A * (((d : ℝ) + 2) * P d + M ^ (d + 2) * φ)) →
      ∀ d ≤ d₀,
        F d ≤ (A * ((d₀ : ℝ) + 2) * M) ^ (d + 1) * T ∧
        P d ≤ (A * ((d₀ : ℝ) + 2) * M) ^ (d + 1) * φ) ∧
    (∀ {d₀ d : ℕ} {q α δ₀ : ℝ},
      1 ≤ d → d ≤ d₀ → 0 < q →
      1 - 1 / ((d₀ : ℝ) + 1) ≤ α → α ≤ 1 →
      6 * Real.sqrt (2 * (d₀ : ℝ) / q) ≤ δ₀ →
      let δ_half := α ^ (d₀ - d) * (δ₀ / 2)
      Real.sqrt ((d : ℝ) / q) < δ_half ∧
      (1 - (d : ℝ) / q) / (δ_half ^ 2 - (d : ℝ) / q) ≤ 72 / δ₀ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro d₀ A M T φ F P hA hM hT hφ hNN hF0 hP0 hStep d hd
    set B : ℝ := A * ((d₀ : ℝ) + 2) * M
    have hd₀_nn : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
    have hM_le_B : M ≤ B := by
      dsimp only [B]
      have h12 : 1 ≤ A * ((d₀ : ℝ) + 2) := by
        have hd2 : (2 : ℝ) ≤ (d₀ : ℝ) + 2 := by linarith only [hd₀_nn]
        nlinarith only [hA, hd2]
      exact le_mul_of_one_le_left (by positivity) h12
    have hStrong : ∀ k ≤ d₀, F k ≤ B ^ k * M * T ∧ P k ≤ B ^ k * M * φ := by
      intro k hk
      induction k with
      | zero =>
        simp only [pow_zero, one_mul]
        refine ⟨le_trans hF0 (le_mul_of_one_le_left hT hM), ?_⟩
        rw [hP0]; positivity
      | succ k ihk =>
        obtain ⟨hFk, hPk⟩ := ihk (Nat.le_of_succ_le hk)
        obtain ⟨hFstep, hPstep⟩ := hStep k (Nat.lt_of_succ_le hk)
        have hk1_le : (k : ℝ) + 2 ≤ (d₀ : ℝ) + 1 := by
          have hr : (k : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast hk
          linarith
        have hMk_le_Bk : M ^ k ≤ B ^ k := pow_le_pow_left₀ (by positivity) hM_le_B k
        have hCoeff : A * ((k : ℝ) + 2) * B ^ k + A * M ^ (k + 1) ≤ B ^ (k + 1) := by
          have h1 : A * ((k : ℝ) + 2) ≤ B - A * M := by
            have hAM : A * ((d₀ : ℝ) + 1) ≤ A * ((d₀ : ℝ) + 1) * M :=
              le_mul_of_one_le_right (by positivity) hM
            have hB_split : B = A * ((d₀ : ℝ) + 1) * M + A * M := by dsimp only [B]; ring
            nlinarith
          have h2 : A * ((k : ℝ) + 2) * B ^ k ≤ (B - A * M) * B ^ k :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (by positivity) k)
          have h3 : A * M ^ (k + 1) ≤ A * M * B ^ k := by
            rw [pow_succ']
            have : A * (M * M ^ k) = (A * M) * M ^ k := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hMk_le_Bk (by positivity)
          have h4 : (B - A * M) * B ^ k + A * M * B ^ k = B ^ (k + 1) := by
            rw [pow_succ']; ring
          linarith
        have hStepBound : ∀ {X val : ℝ}, 0 ≤ X → 0 ≤ val → val ≤ B ^ k * M * X →
            A * (((k : ℝ) + 2) * val + M ^ (k + 2) * X) ≤ B ^ (k + 1) * M * X := by
          intro X val hX _hval hval_ub
          calc
            A * (((k : ℝ) + 2) * val + M ^ (k + 2) * X)
              ≤ A * (((k : ℝ) + 2) * (B ^ k * M * X) + M ^ (k + 2) * X) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hmul_k := mul_le_mul_of_nonneg_left hval_ub
                  (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
                linarith only [hmul_k]
            _ = (A * ((k : ℝ) + 2) * B ^ k + A * M ^ (k + 1)) * M * X := by
                rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ M (k + 1)]
                ring
            _ ≤ B ^ (k + 1) * M * X :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCoeff (by positivity)) hX
        exact ⟨le_trans hFstep (hStepBound hT (hNN k (Nat.le_of_succ_le hk)).1 hFk),
               le_trans hPstep (hStepBound hφ (hNN k (Nat.le_of_succ_le hk)).2 hPk)⟩
    obtain ⟨hFs2, hPs2⟩ := hStrong d hd
    have hBM : B ^ d * M ≤ B ^ (d + 1) := by
      rw [pow_succ B d]
      exact mul_le_mul_of_nonneg_left hM_le_B (pow_nonneg (by positivity) _)
    exact ⟨le_trans hFs2 (mul_le_mul_of_nonneg_right hBM hT),
           le_trans hPs2 (mul_le_mul_of_nonneg_right hBM hφ)⟩
  · intro d₀ d q α δ₀ hd1 hdd₀ hq hα_lb hα_ub hδ₀
    dsimp only
    have hα_pos : 0 < α := by
      have : (0 : ℝ) < 1 - 1 / ((d₀ : ℝ) + 1) := by
        rw [sub_pos, div_lt_one (by positivity)]
        have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (le_trans hd1 hdd₀)
        linarith
      linarith
    have hpow_ge : (1 / 3 : ℝ) ≤ α ^ (d₀ - d) := by
      calc
        (1 / 3 : ℝ) ≤ (1 - 1 / ((d₀ : ℝ) + 1)) ^ d₀ := one_third_le_one_sub_inv_succ_pow d₀
        _ ≤ α ^ d₀ := pow_le_pow_left₀ (by
              rw [sub_nonneg, div_le_one (by positivity)]; linarith) hα_lb d₀
        _ ≤ α ^ (d₀ - d) := pow_le_pow_of_le_one (le_of_lt hα_pos) hα_ub (Nat.sub_le d₀ d)
    have hδ₀_pos : 0 < δ₀ := by
      have hd₀_pos : (0 : ℝ) < 2 * (d₀ : ℝ) / q := by
        have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (le_trans hd1 hdd₀)
        positivity
      exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd₀_pos)) hδ₀
    set δ_half := α ^ (d₀ - d) * (δ₀ / 2)
    have hδ_half_lb : δ₀ / 6 ≤ δ_half := by dsimp only [δ_half]; nlinarith [hpow_ge, hδ₀_pos]
    have h2dq_le : 2 * (d : ℝ) / q ≤ 2 * (d₀ : ℝ) / q := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hq)
      have : (d : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hdd₀
      linarith
    have hsqrt_2d : Real.sqrt (2 * (d : ℝ) / q) ≤ δ_half := by
      calc
        Real.sqrt (2 * (d : ℝ) / q)
          ≤ Real.sqrt (2 * (d₀ : ℝ) / q) := Real.sqrt_le_sqrt h2dq_le
        _ ≤ δ₀ / 6 := by linarith
        _ ≤ δ_half := hδ_half_lb
    have hdq_pos : 0 < (d : ℝ) / q := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      positivity
    have hsqrt_strict : Real.sqrt ((d : ℝ) / q) < δ_half := by
      have hlt : Real.sqrt ((d : ℝ) / q) < Real.sqrt (2 * (d : ℝ) / q) :=
        Real.sqrt_lt_sqrt (le_of_lt hdq_pos) (by
          rw [div_lt_div_iff_of_pos_right hq]
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          linarith)
      exact lt_of_lt_of_le hlt hsqrt_2d
    refine ⟨hsqrt_strict, ?_⟩
    have hsq_half : 2 * (d : ℝ) / q ≤ δ_half ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_2d 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hden_lb : δ₀ ^ 2 / 72 ≤ δ_half ^ 2 - (d : ℝ) / q := by
      have hsq_half' : 2 * ((d : ℝ) / q) ≤ δ_half ^ 2 := by rwa [← mul_div_assoc]
      have h1 : δ_half ^ 2 / 2 ≤ δ_half ^ 2 - (d : ℝ) / q := by linarith only [hsq_half']
      have h2 : (δ₀ / 6) ^ 2 ≤ δ_half ^ 2 := pow_le_pow_left₀ (by positivity) hδ_half_lb 2
      linarith only [h1, h2]
    have hnum_le1 : 1 - (d : ℝ) / q ≤ 1 := by linarith
    calc
      (1 - (d : ℝ) / q) / (δ_half ^ 2 - (d : ℝ) / q)
        ≤ 1 / (δ_half ^ 2 - (d : ℝ) / q) :=
          div_le_div_of_nonneg_right hnum_le1 (by linarith [pow_pos hδ₀_pos 2])
      _ ≤ 1 / (δ₀ ^ 2 / 72) := one_div_le_one_div_of_le (by positivity) hden_lb
      _ = 72 / δ₀ ^ 2 := by field_simp [ne_of_gt hδ₀_pos]

end RandomAffineSubspaces

/-! ## 7. Semi-random noise uniqueness -/

section SemiRandomNoise

/-- Semi-random noisy oracle agreeing with `p` on `D` and returning noise `η` outside `D`. -/
@[expose] def semiRandomFunc {X F : Type*} [DecidableEq X]
    (D : Finset X) (p : X → F) (η : {x : X // x ∉ D} → F) (x : X) : F :=
  if hx : x ∈ D then p x else η ⟨x, hx⟩

private theorem semiRandom_per_rival_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) (D : Finset (Fin n → F))
    (P Q : restrictTotalDegree (Fin n) F d) (hQP : Q ≠ P) {δ : ℝ}
    (hδ_strict : 2 * ((d : ℝ) + 1) / (Fintype.card F : ℝ) < δ) :
    let q : ℝ := (Fintype.card F : ℝ)
    let Noise := {x : Fin n → F // x ∉ D} → F
    let rivalBad : Finset Noise :=
      (univ : Finset Noise).filter fun η =>
        (δ / 2) * (q ^ n) ≤
          (mvPolyAgreeCount Q.1 (semiRandomFunc D (fun x => MvPolynomial.eval x P.1) η) : ℝ)
    (#rivalBad : ℝ) / (Fintype.card Noise : ℝ) ≤
      (q - 1) / (q ^ n * (δ / 2 - ((d : ℝ) + 1) / q) ^ 2) := by
  classical
  intro q Noise rivalBad
  have hq_pos : (0 : ℝ) < q := by dsimp only [q]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hPdeg : P.1.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp P.2
  have hQdeg : Q.1.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp Q.2
  have hne1 : Q.1 ≠ P.1 := fun h => hQP (Subtype.ext h)
  set Dc := {x : Fin n → F // x ∉ D}
  set M_dc : ℕ := Fintype.card Dc
  have : Nonempty Noise := ⟨fun _ => 0⟩
  have hM_dc_le : (M_dc : ℝ) ≤ q ^ n := by
    have hcard_dc : M_dc = Fintype.card (Fin n → F) - #D := by
      dsimp only [M_dc, Dc]
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have : M_dc ≤ Fintype.card F ^ n := by
      rw [hcard_dc, Fintype.card_fun, Fintype.card_fin]
      exact Nat.sub_le _ _
    dsimp only [q]; exact_mod_cast this
  have hgap_pos : 0 < δ / 2 - ((d : ℝ) + 1) / q := by
    have h1 : ((d : ℝ) + 1) / q < δ / 2 := by
      rw [div_lt_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_lt_iff₀ hq_pos] at hδ_strict
      linarith
    linarith
  let hitsDc (η : Noise) : ℝ :=
    ((univ.filter fun u : Dc => η u = MvPolynomial.eval u.1 Q.1).card : ℝ)
  have hag_split : ∀ η : Noise,
      (mvPolyAgreeCount Q.1 (semiRandomFunc D (fun x => MvPolynomial.eval x P.1) η) : ℝ) ≤
        (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) + hitsDc η := by
    intro η
    have hpart := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n → F)).filter fun x =>
        MvPolynomial.eval x Q.1 = semiRandomFunc D (fun y => MvPolynomial.eval y P.1) η x)
      (p := fun x => x ∈ D)
    have hInD : (((univ : Finset (Fin n → F)).filter (fun x =>
        MvPolynomial.eval x Q.1 =
          semiRandomFunc D (fun y => MvPolynomial.eval y P.1) η x)).filter
        (fun x => x ∈ D)).card ≤ d * Fintype.card F ^ (n - 1) := by
      refine (card_le_card (t := (univ : Finset (Fin n → F)).filter fun x =>
          MvPolynomial.eval x Q.1 = MvPolynomial.eval x P.1) ?_).trans
        (mvPoly_agree_le_deg_mul_pow hn hQdeg hPdeg hne1)
      intro x hx
      rcases mem_filter.mp hx with ⟨hx1, hxD⟩
      have heq := (mem_filter.mp hx1).2
      simp only [semiRandomFunc, hxD, ↓reduceDIte] at heq
      exact mem_filter.mpr ⟨mem_univ x, heq⟩
    have hOutD : (((univ : Finset (Fin n → F)).filter (fun x =>
        MvPolynomial.eval x Q.1 =
          semiRandomFunc D (fun y => MvPolynomial.eval y P.1) η x)).filter
        (fun x => x ∉ D)).card =
        (univ.filter fun u : Dc => η u = MvPolynomial.eval u.1 Q.1).card := by
      refine card_bij (fun x hx => ⟨x, (mem_filter.mp hx).2⟩)
        (fun x hx => by
          rcases mem_filter.mp hx with ⟨hx1, hxnotD⟩
          have heq := (mem_filter.mp hx1).2
          simp only [semiRandomFunc, hxnotD, ↓reduceDIte] at heq
          exact mem_filter.mpr ⟨mem_univ _, heq.symm⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u hu => ⟨u.1, by
          have heq := (mem_filter.mp hu).2
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, u.2⟩
          simp [semiRandomFunc, u.2, heq], Subtype.ext rfl⟩)
    have htot_nat : mvPolyAgreeCount Q.1
          (semiRandomFunc D (fun y => MvPolynomial.eval y P.1) η) ≤
        d * Fintype.card F ^ (n - 1) +
          (univ.filter fun u : Dc => η u = MvPolynomial.eval u.1 Q.1).card := by
      unfold mvPolyAgreeCount
      omega
    have htot_r :
        (mvPolyAgreeCount Q.1 (semiRandomFunc D (fun y => MvPolynomial.eval y P.1) η) : ℝ) ≤
        ((d * Fintype.card F ^ (n - 1) +
          (univ.filter fun u : Dc => η u = MvPolynomial.eval u.1 Q.1).card : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    push_cast at htot_r
    exact htot_r
  have hdev : ∀ η ∈ rivalBad,
      (δ / 2 - ((d : ℝ) + 1) / q) * q ^ n ≤ hitsDc η - (M_dc : ℝ) / q := by
    intro η hη
    have hag := (mem_filter.mp hη).2
    have hsp := hag_split η
    have hqn_r : q ^ n = q * (Fintype.card F : ℝ) ^ (n - 1) := by
      dsimp only [q]; conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hd_term : (d : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) = ((d : ℝ) / q) * q ^ n := by
      rw [hqn_r]; field_simp [ne_of_gt hq_pos]
    have hM_div : (M_dc : ℝ) / q ≤ (1 / q) * q ^ n := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hM_dc_le (le_of_lt hq_pos)
    have : ((d : ℝ) + 1) / q * q ^ n = ((d : ℝ) / q) * q ^ n + (1 / q) * q ^ n := by ring
    linarith
  let targetVal : Dc → F := fun u => MvPolynomial.eval u.1 Q.1
  let centered (η : Noise) (u : Dc) : ℝ :=
    (if η u = targetVal u then (1 : ℝ) else 0) - 1 / q
  have hhits_eq : ∀ η : Noise, hitsDc η - (M_dc : ℝ) / q = ∑ u : Dc, centered η u := by
    intro η
    dsimp only [hitsDc, centered, M_dc]
    rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  have hcardN_pos : (0 : ℝ) < (Fintype.card Noise : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvar_sum :
      (∑ η : Noise, (∑ u : Dc, centered η u) ^ 2) =
        (Fintype.card Noise : ℝ) * (M_dc : ℝ) * (q - 1) / q ^ 2 := by
    have hexp_sq : ∀ η : Noise,
        (∑ u : Dc, centered η u) ^ 2 = ∑ u₁ : Dc, ∑ u₂ : Dc, centered η u₁ * centered η u₂ := by
      intro η
      rw [sq, sum_mul]
      exact sum_congr rfl fun u₁ _ => mul_sum _ _ _
    simp_rw [hexp_sq]
    rw [sum_comm]
    have hpair_u : ∀ u₁ u₂ : Dc,
        (∑ η : Noise, centered η u₁ * centered η u₂) =
        if u₁ = u₂ then (Fintype.card Noise : ℝ) * (q - 1) / q ^ 2 else 0 := by
      intro u₁ u₂
      let splitU : Noise ≃ F × ({w : Dc // w ≠ u₁} → F) :=
        { toFun := fun η => (η u₁, fun w => η w.1)
          invFun := fun p w => if hw : w = u₁ then p.1 else p.2 ⟨w, hw⟩
          left_inv := fun η => by funext w; by_cases hw : w = u₁ <;> simp [hw]
          right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun w => by simp [w.2]) }
      by_cases hu : u₁ = u₂
      · subst hu
        rw [← Equiv.sum_comp splitU.symm (fun η => centered η u₁ * centered η u₁),
          Fintype.sum_prod_type]
        have heval_u : ∀ (a : F) (r : {w : Dc // w ≠ u₁} → F),
            centered (splitU.symm (a, r)) u₁ =
              (if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q := fun _ _ => by
          simp [centered, splitU]
        simp_rw [heval_u]
        have hsum_a : (∑ a : F,
            ((if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q) *
            ((if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q)) = (q - 1) / q := by
          rw [← add_sum_erase _ _ (mem_univ (targetVal u₁)), ite_eq_left rfl]
          have her : ∑ a ∈ univ.erase (targetVal u₁),
              ((if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q) *
              ((if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q) =
              ∑ _a ∈ univ.erase (targetVal u₁), (1 / q) ^ 2 :=
            sum_congr rfl fun a ha => by rw [ite_eq_right (ne_of_mem_erase ha)]; ring
          rw [her, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
          have hq1_nat : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
            exact (Nat.cast_sub (R := ℝ) Fintype.card_pos).trans (by dsimp only [q]; norm_num)
          rw [hq1_nat]
          field_simp [ne_of_gt hq_pos]
          ring
        have hcard_split : (Fintype.card Noise : ℝ) =
            q * (Fintype.card ({w : Dc // w ≠ u₁} → F) : ℝ) := by
          rw [Fintype.card_congr splitU, Fintype.card_prod, Nat.cast_mul]
        rw [sum_comm]
        simp only [sum_const, card_univ, nsmul_eq_mul, hsum_a, ite_true]
        rw [hcard_split]
        field_simp [ne_of_gt hq_pos]
      · rw [ite_eq_right hu, ← Equiv.sum_comp splitU.symm (fun η => centered η u₁ * centered η u₂),
          Fintype.sum_prod_type, sum_comm]
        refine sum_eq_zero fun r _ => ?_
        have h12 : ∀ a : F,
            centered (splitU.symm (a, r)) u₁ * centered (splitU.symm (a, r)) u₂ =
            ((if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q) *
              ((if r ⟨u₂, Ne.symm hu⟩ = targetVal u₂ then (1 : ℝ) else 0) - 1 / q) := fun a => by
          simp [centered, splitU, Ne.symm hu]
        simp_rw [h12, ← sum_mul]
        have hzero_a : (∑ a : F, ((if a = targetVal u₁ then (1 : ℝ) else 0) - 1 / q)) = 0 := by
          rw [sum_sub_distrib, ← sum_filter, filter_eq', ite_eq_left (mem_univ _), sum_singleton,
            sum_const, card_univ, nsmul_eq_mul]
          change (1 : ℝ) - q * (1 / q) = 0
          field_simp [ne_of_gt hq_pos]
          ring
        rw [hzero_a, zero_mul]
    have hstep1 : (∑ u₁ : Dc, ∑ η : Noise, ∑ u₂ : Dc, centered η u₁ * centered η u₂) =
        ∑ u₁ : Dc, ∑ u₂ : Dc, ∑ η : Noise, centered η u₁ * centered η u₂ :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hstep1]
    simp_rw [hpair_u]
    have hdiag : ∀ u₁ : Dc,
        (∑ u₂ : Dc, if u₁ = u₂ then (Fintype.card Noise : ℝ) * (q - 1) / q ^ 2 else 0) =
        (Fintype.card Noise : ℝ) * (q - 1) / q ^ 2 := fun _ => by simp
    rw [sum_congr rfl fun u₁ _ => hdiag u₁, sum_const, card_univ, nsmul_eq_mul]
    dsimp only [M_dc]
    ring
  have hcheb : (#rivalBad : ℝ) * ((δ / 2 - ((d : ℝ) + 1) / q) * q ^ n) ^ 2 ≤
      (Fintype.card Noise : ℝ) * (M_dc : ℝ) * (q - 1) / q ^ 2 := by
    calc
      (#rivalBad : ℝ) * ((δ / 2 - ((d : ℝ) + 1) / q) * q ^ n) ^ 2
        = ∑ _η ∈ rivalBad, ((δ / 2 - ((d : ℝ) + 1) / q) * q ^ n) ^ 2 := by simp
      _ ≤ ∑ η ∈ rivalBad, (∑ u : Dc, centered η u) ^ 2 := by
            refine sum_le_sum fun η hη => ?_
            rw [← hhits_eq η]
            exact pow_le_pow_left₀ (by positivity) (hdev η hη) 2
      _ ≤ ∑ η : Noise, (∑ u : Dc, centered η u) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (Fintype.card Noise : ℝ) * (M_dc : ℝ) * (q - 1) / q ^ 2 := hvar_sum
  have hq1_nn : 0 ≤ q - 1 := by
    have : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
    linarith
  have hM_bound : (Fintype.card Noise : ℝ) * (M_dc : ℝ) * (q - 1) / q ^ 2 ≤
      (Fintype.card Noise : ℝ) * q ^ n * (q - 1) := by
    have h1 : (Fintype.card Noise : ℝ) * (M_dc : ℝ) * (q - 1) ≤
        (Fintype.card Noise : ℝ) * q ^ n * (q - 1) := by
      have := mul_le_mul_of_nonneg_left hM_dc_le (le_of_lt hcardN_pos)
      exact mul_le_mul_of_nonneg_right this hq1_nn
    have hq2_ge1 : (1 : ℝ) ≤ q ^ 2 := by
      have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
      nlinarith
    exact (div_le_self (by positivity) hq2_ge1).trans h1
  have hcomb : (#rivalBad : ℝ) * ((δ / 2 - ((d : ℝ) + 1) / q) ^ 2 * q ^ n) * q ^ n ≤
      (Fintype.card Noise : ℝ) * (q - 1) * q ^ n := by
    have h1 := le_trans hcheb hM_bound
    have hL : (#rivalBad : ℝ) * ((δ / 2 - ((d : ℝ) + 1) / q) * q ^ n) ^ 2 =
        (#rivalBad : ℝ) * ((δ / 2 - ((d : ℝ) + 1) / q) ^ 2 * q ^ n) * q ^ n := by ring
    have hR : (Fintype.card Noise : ℝ) * q ^ n * (q - 1) =
        (Fintype.card Noise : ℝ) * (q - 1) * q ^ n := by ring
    linarith
  have hdiv := le_of_mul_le_mul_right hcomb (pow_pos hq_pos n)
  rw [div_le_div_iff₀ hcardN_pos (by positivity)]
  linarith

/-- **High-probability uniqueness under semi-random noise**:
let `D ⊆ F ^ n` (`1 ≤ n`, `d < q = |F|`) have size at least `δ * q ^ n`, and let
`P ∈ restrictTotalDegree (Fin n) F d`. Over uniform noise `η : {x // x ∉ D} → F`:
1. `P` agrees with `semiRandomFunc D (eval · P) η` on at least `δ * q ^ n` inputs for every `η`.
2. Every rival `Q ≠ P` of total degree at most `d` agrees with `P` on at most `d * q ^ (n - 1)`
   points of `D`.
3. Whenever `2 * (d + 1) / q < δ`, the fraction of noise draws `η` for which any rival `Q ≠ P`
   achieves agreement at least `(δ / 2) * q ^ n` is at most
   `(q ^ C(d + n, n) - 1) * (q - 1) / (q ^ n * (δ / 2 - (d + 1) / q) ^ 2)`. -/
theorem semi_random_noise_uniqueness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) (_hdq : d < Fintype.card F)
    (D : Finset (Fin n → F)) (P : restrictTotalDegree (Fin n) F d) {δ : ℝ}
    (hD : δ * ((Fintype.card F : ℝ) ^ n) ≤ (#D : ℝ)) :
    open Classical in
    let q : ℝ := (Fintype.card F : ℝ)
    let Noise := {x : Fin n → F // x ∉ D} → F
    (∀ η : Noise,
      δ * (q ^ n) ≤
        (mvPolyAgreeCount P.1 (semiRandomFunc D (fun x => MvPolynomial.eval x P.1) η) : ℝ)) ∧
    (∀ Q : restrictTotalDegree (Fin n) F d, Q ≠ P →
      (D.filter fun x => MvPolynomial.eval x Q.1 = MvPolynomial.eval x P.1).card ≤
        d * Fintype.card F ^ (n - 1)) ∧
    (2 * ((d : ℝ) + 1) / q < δ →
      let badNoise := (univ : Finset Noise).filter fun η =>
        ∃ Q : restrictTotalDegree (Fin n) F d, Q ≠ P ∧
          (δ / 2) * (q ^ n) ≤
            (mvPolyAgreeCount Q.1 (semiRandomFunc D (fun x => MvPolynomial.eval x P.1) η) : ℝ)
      (#badNoise : ℝ) / (Fintype.card Noise : ℝ) ≤
        ((q ^ (d + n).choose n - 1) * (q - 1)) /
          (q ^ n * (δ / 2 - ((d : ℝ) + 1) / q) ^ 2)) := by
  classical
  intro q Noise
  have hPdeg : P.1.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp P.2
  refine ⟨?_, ?_, ?_⟩
  · intro η
    have hsub : D ⊆ (univ : Finset (Fin n → F)).filter (fun x =>
        MvPolynomial.eval x P.1 = semiRandomFunc D (fun y => MvPolynomial.eval y P.1) η x) := by
      intro x hx
      simp [semiRandomFunc, hx]
    exact le_trans hD (by exact_mod_cast card_le_card hsub)
  · intro Q hQP
    have hne1 : Q.1 ≠ P.1 := fun h => hQP (Subtype.ext h)
    have hQdeg : Q.1.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp Q.2
    refine (card_le_card (s := D.filter _)
      (t := (univ : Finset (Fin n → F)).filter fun x =>
        MvPolynomial.eval x Q.1 = MvPolynomial.eval x P.1) ?_).trans
      (mvPoly_agree_le_deg_mul_pow hn hQdeg hPdeg hne1)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
  · intro hδ_strict badNoise
    have hbad_mem : ∀ η ∈ badNoise, ∃ Q : restrictTotalDegree (Fin n) F d, Q ≠ P ∧
        (δ / 2) * (q ^ n) ≤
          (mvPolyAgreeCount Q.1 (semiRandomFunc D (fun x => MvPolynomial.eval x P.1) η) : ℝ) :=
      fun η hη => (mem_filter.mp hη).2
    have : Nonempty Noise := ⟨fun _ => 0⟩
    let _ : Fintype (restrictTotalDegree (Fin n) F d) :=
      Fintype.ofEquiv (monomialsLe n d → F) (restrictTotalDegreeEquiv F n d).symm.toEquiv
    have hcard_poly : Fintype.card (restrictTotalDegree (Fin n) F d) =
        Fintype.card F ^ (d + n).choose n := by
      rw [Fintype.card_congr (restrictTotalDegreeEquiv F n d).toEquiv, Fintype.card_fun,
        Fintype.card_coe, card_monomialsLe]
    let rivalBad (Q : restrictTotalDegree (Fin n) F d) : Finset Noise :=
      (univ : Finset Noise).filter fun η =>
        (δ / 2) * (q ^ n) ≤
          (mvPolyAgreeCount Q.1 (semiRandomFunc D (fun x => MvPolynomial.eval x P.1) η) : ℝ)
    have hunion_sub : badNoise ⊆ (univ.erase P).biUnion rivalBad := by
      intro η hη
      rcases hbad_mem η hη with ⟨Q, hQP, hAg⟩
      exact mem_biUnion.mpr ⟨Q, mem_erase.mpr ⟨hQP, mem_univ Q⟩, mem_filter.mpr ⟨mem_univ η, hAg⟩⟩
    have hcardN_pos : (0 : ℝ) < (Fintype.card Noise : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_er : (#(univ.erase P) : ℝ) = q ^ (d + n).choose n - 1 := by
      rw [card_erase_of_mem (mem_univ P), card_univ, hcard_poly]
      have hpos : 1 ≤ Fintype.card F ^ (d + n).choose n :=
        Nat.one_le_pow _ _ Fintype.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]
    calc
      (#badNoise : ℝ) / (Fintype.card Noise : ℝ)
        ≤ (#((univ.erase P).biUnion rivalBad) : ℝ) / (Fintype.card Noise : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast card_le_card hunion_sub) (le_of_lt hcardN_pos)
      _ ≤ (∑ Q ∈ univ.erase P, (#(rivalBad Q) : ℝ)) / (Fintype.card Noise : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hcardN_pos)
          exact_mod_cast card_biUnion_le
      _ = ∑ Q ∈ univ.erase P, (#(rivalBad Q) : ℝ) / (Fintype.card Noise : ℝ) := by
          simp_rw [div_eq_mul_inv]
          rw [sum_mul]
      _ ≤ ∑ _Q ∈ univ.erase P, (q - 1) / (q ^ n * (δ / 2 - ((d : ℝ) + 1) / q) ^ 2) :=
          sum_le_sum fun Q hQ => semiRandom_per_rival_bound hn D P Q (ne_of_mem_erase hQ) hδ_strict
      _ = ((q ^ (d + n).choose n - 1) * (q - 1)) /
            (q ^ n * (δ / 2 - ((d : ℝ) + 1) / q) ^ 2) := by
          rw [sum_const, nsmul_eq_mul, hcard_er, mul_div_assoc]

end SemiRandomNoise

/-! ## 8. Concrete finite-field non-vacuity and sharpness witnesses -/

section ConcreteWitnesses

/-- Explicit `ZMod 4` (`N = 3, D = 2`) codeword family witnessing that strict `>` in
`incExc_list_bound` is load-bearing. -/
@[expose] def boundaryCodeZMod4 : Fin 3 → Fin 3 → ZMod 4
  | ⟨0, _⟩ => ![0, 0, 1]
  | ⟨1, _⟩ => ![0, 2, 0]
  | ⟨_ + 2, _⟩ => ![3, 0, 0]

/-- **Sharpness witness for `incExc_list_bound`**: at `N = 3, D = 2` (`γ = 1 / 3`),
1. Strict agreement `δ = 3 / 4 > 2 / 3` forces `m ≤ 2`.
2. At exact boundary `δ = 2 / 3 = √(2 + γ / 4) * √γ - γ / 2`, `boundaryCodeZMod4` exhibits
   `m = 3 > 12 / 5 = 2 / (δ + γ / 2)` distinct codewords of pairwise Hamming distance `2`. -/
theorem incExc_boundary_sharpness :
    (∀ (m : ℕ) (C : Fin m → Fin 3 → ZMod 4),
      Function.Injective C →
      (∀ j₁ j₂, j₁ ≠ j₂ → 2 ≤ hammingDist (C j₁) (C j₂)) →
      (∀ j, (3 / 4 : ℝ) * 3 ≤ (#{i : Fin 3 | C j i = 0} : ℝ)) →
      m ≤ 2) ∧
    Function.Injective boundaryCodeZMod4 ∧
    (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      2 ≤ hammingDist (boundaryCodeZMod4 j₁) (boundaryCodeZMod4 j₂)) ∧
    (∀ j : Fin 3, #{i : Fin 3 | boundaryCodeZMod4 j i = 0} = 2) ∧
    (let γ : ℝ := (1 / 3 : ℝ)
     let δ : ℝ := (2 / 3 : ℝ)
     Real.sqrt (2 + γ / 4) * Real.sqrt γ - γ / 2 = δ ∧
     ¬((3 : ℝ) < 2 / (δ + γ / 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m C hInj hPair hAgree
    have h15 := (incExc_list_bound (ι := Fin 3) (D := 2) (by decide) (by decide)
      C hInj (fun _ => 0) (by norm_num : (0 : ℝ) < 3 / 4) hPair
      (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hAgree)).1
    have hgt : Real.sqrt (2 + (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) / 4) *
        Real.sqrt (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) -
        (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) / 2 < 3 / 4 := by
      have hmul : Real.sqrt (2 + (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) / 4) *
          Real.sqrt (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) = 5 / 6 := by
        rw [← Real.sqrt_mul (by norm_num)]
        have h25 : (2 + (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) / 4) *
            (((3 - 2 : ℕ) : ℝ) / (3 : ℝ)) = (5 / 6 : ℝ) ^ 2 := by norm_num
        rw [h25, Real.sqrt_sq (by norm_num)]
      rw [hmul]
      norm_num
    have hlt := h15 (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hgt)
    have hlt3 : (m : ℝ) < 3 := by simp only [Fintype.card_fin] at hlt; norm_num at hlt; linarith
    have hm_lt3 : m < 3 := by exact_mod_cast hlt3
    omega
  · intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; have := congrFun h 1; revert this; decide
    · exfalso; have := congrFun h 0; revert this; decide
    · exfalso; have := congrFun h 1; revert this; decide
    · rfl
    · exfalso; have := congrFun h 0; revert this; decide
    · exfalso; have := congrFun h 0; revert this; decide
    · exfalso; have := congrFun h 0; revert this; decide
    · rfl
  · intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
  · intro j
    fin_cases j <;> decide
  · dsimp only
    have hmul : Real.sqrt (2 + (1 / 3 : ℝ) / 4) * Real.sqrt (1 / 3 : ℝ) = 5 / 6 := by
      rw [← Real.sqrt_mul (by norm_num)]
      have h25 : (2 + (1 / 3 : ℝ) / 4) * (1 / 3 : ℝ) = (5 / 6 : ℝ) ^ 2 := by norm_num
      rw [h25, Real.sqrt_sq (by norm_num)]
    rw [hmul]
    constructor <;> norm_num

/-- Concrete `[9, 3, 6]_3` Reed–Muller code witness for `reedMuller (ZMod 3) 2 1`. -/
theorem reedMuller_ZMod3_witness :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Module.finrank (ZMod 3) (reedMuller (ZMod 3) 2 1) = 3 ∧
    Nat.card (reedMuller (ZMod 3) 2 1) = 27 ∧
    minDist (reedMuller (ZMod 3) 2 1 : Set ((Fin 2 → ZMod 3) → ZMod 3)) = 6 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h13 : 1 < Fintype.card (ZMod 3) := by rw [ZMod.card]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_reedMuller (by decide) h13]; decide
  · rw [card_reedMuller (by decide) h13, ZMod.card]; decide
  · have hm := minDist_reedMuller (F := ZMod 3) (m := 1) (d := 1) h13
    rw [ZMod.card] at hm
    simpa only [show ((3 - 1) * 3 ^ 1 : ℕ) = 6 by decide, Nat.cast_ofNat] using hm

/-- Concrete bivariate quadratic `X 0 ^ 2 + 2 * X 0 * X 1 + 3 * X 1 ^ 2` over `ZMod 5` witnessing
the slice-difference degree drop, exact Lagrange slice interpolation, and extension completeness. -/
theorem bivariate_quad_ZMod5_recovery_witness :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let P : MvPolynomial (Fin 2) (ZMod 5) :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C 3 * MvPolynomial.X 1 ^ 2
    P.totalDegree ≤ 2 ∧
    (∀ r : ZMod 5, (polyLastVarRestrict P r - polyLastVarRestrict P 0).totalDegree ≤ 1) ∧
    interpolateLastVar (![0, 1, 2] : Fin 3 → ZMod 5)
      (fun j => polyLastVarRestrict P (![0, 1, 2] j)) = P ∧
    (∃ cand : Fin 3 → MvPolynomial (Fin 1) (ZMod 5),
      (∀ j, (cand j).totalDegree ≤ 1) ∧ cand 0 = 0 ∧
      liftCastSucc (polyLastVarRestrict P 0) +
        interpolateLastVar (![0, 1, 2] : Fin 3 → ZMod 5) cand = P) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro P
  have hPdeg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 :=
      fun i => MvPolynomial.totalDegree_X_le i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans
          (by have := Nat.mul_le_mul_left 2 (hX 0); omega)
      · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hX 1))
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 0)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans
        (by have := Nat.mul_le_mul_left 2 (hX 1); omega)
  have hInjR : Function.Injective (![0, 1, 2] : Fin 3 → ZMod 5) := by
    intro i j h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  refine ⟨hPdeg,
    fun r => slice_diff_totalDegree_drop (by decide : 1 ≤ 2) P hPdeg r,
    (interpolateLastVar_eq_self (n := 1) (d := 2) hInjR).2 P hPdeg, ?_⟩
  classical
  obtain ⟨cand, hcand, hc0, hrec⟩ := extend_deterministic_completeness (n := 1) (d := 2)
    (by decide) P hPdeg hInjR rfl
    (fun j => {polyLastVarRestrict P (![0, 1, 2] j) - polyLastVarRestrict P 0})
    (fun _ => mem_singleton_self _)
  exact ⟨cand, fun j => (hcand j).2, hc0, hrec⟩

/-- Concrete `ZMod 5` (`n = 3, d = 2`) witness for `reedMuller_exponential_list_at_threshold`:
`25` pairwise-distinct degree-`≤ 2` polynomials each agreeing with `0` on at least `45` of `125`
inputs (`δ = 9 / 25`). -/
theorem exponential_list_ZMod5_witness :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Function.Injective (fun c : Fin 2 → ZMod 5 =>
      fun x : Fin 3 → ZMod 5 =>
        MvPolynomial.eval x
          (thresholdPerturbPoly (by decide : 1 ≤ 3) 0 ({0} : Finset (ZMod 5)) c)) ∧
    (∀ c : Fin 2 → ZMod 5,
      45 ≤ mvPolyAgreeCount
        (thresholdPerturbPoly (by decide : 1 ≤ 3) 0 ({0} : Finset (ZMod 5)) c) (fun _ => 0)) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp := reedMuller_exponential_list_at_threshold (F := ZMod 5) (n := 3) (d := 2)
    (by decide) (by decide) (by rw [ZMod.card]; decide) 0 (by simp)
    ({0} : Finset (ZMod 5)) (by simp)
  refine ⟨hp.2.1, fun c => ?_⟩
  have hc := hp.2.2 c
  have hfun0 : (fun x : Fin 3 → ZMod 5 => MvPolynomial.eval x (0 : MvPolynomial (Fin 3) (ZMod 5))) =
      fun _ => 0 := funext fun x => map_zero (MvPolynomial.eval x)
  rw [hfun0, ZMod.card] at hc
  norm_num at hc
  exact_mod_cast hc

/-- Concrete `ZMod 7` witness exercising plane-line restriction compatibility, quadratic-curve
degree/anchor evaluation, and the `1 / 2`-agreement unique self-correction converse. -/
theorem plane_curve_local_list_decoding_ZMod7_witness :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let P : MvPolynomial (Fin 3) (ZMod 7) := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2
    (∀ (x u v : Fin 3 → ZMod 7) (a b : Fin 2 → ZMod 7),
      (restrictAffinePlane P x u v).restrictAffineLine a b =
        P.restrictAffineLine (x + a 0 • u + a 1 • v) (b 0 • u + b 1 • v) ∧
      (restrictAffinePlane P x u v).totalDegree ≤ 2) ∧
    (∀ (x : Fin 3 → ZMod 7),
      (restrictQuadCurve P x 0 0).natDegree ≤ 4 ∧
      (restrictQuadCurve P x 0 0).eval 0 = MvPolynomial.eval x P) ∧
    (∃ (P₀ P₁ : MvPolynomial (Fin 3) (ZMod 7)) (x_star : Fin 3 → ZMod 7)
        (g : (Fin 3 → ZMod 7) → ZMod 7),
      P₀.totalDegree ≤ 2 ∧ P₁.totalDegree ≤ 2 ∧
      MvPolynomial.eval x_star P₀ ≠ MvPolynomial.eval x_star P₁ ∧
      171 ≤ mvPolyAgreeCount P₀ g ∧ 171 ≤ mvPolyAgreeCount P₁ g) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro P
  have hPdeg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (MvPolynomial.totalDegree_X_le 0) (MvPolynomial.totalDegree_X_le 1))
    · exact (MvPolynomial.totalDegree_X_le 2).trans (by decide)
  refine ⟨fun x u v a b =>
      ⟨restrictAffineLine_restrictAffinePlane P x u v a b,
       (totalDegree_restrictAffinePlane_le P x u v).trans hPdeg⟩,
    fun x =>
      ⟨(natDegree_restrictQuadCurve_le P x 0 0).trans (Nat.mul_le_mul_left 2 hPdeg),
       eval_restrictQuadCurve_zero P x 0 0⟩,
    ?_⟩
  obtain ⟨P₀, P₁, xs, g, hd0, hd1, hne, ha0, ha1, _⟩ :=
    unique_self_correction_impossible_at_half (F := ZMod 7) (m := 3) (d := 2)
      (by decide) (by decide)
  have h171 : 171 ≤ Fintype.card (ZMod 7) ^ 3 / 2 := by rw [ZMod.card]; decide
  exact ⟨P₀, P₁, xs, g, hd0, hd1, hne, h171.trans ha0, h171.trans ha1⟩

end ConcreteWitnesses

end Cslib.Code
