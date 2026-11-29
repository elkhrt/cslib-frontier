module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear programming duality for approximate degree

This module establishes the linear programming duality characterization of polynomial approximation
and approximate degree on the Boolean cube `{0, 1}^n` in terms of `j`-wise indistinguishable
probability distributions.

Two probability distributions `μ, ν` on `{0, 1}^n` are `j`-wise indistinguishable
(`IsIndistinguishable j μ ν`) if their marginals coincide on every subset of coordinates of size at
most `j`. Equivalently (`isIndistinguishable_iff_expect_lowDegree`), `μ` and `ν` assign the same
expectation to every multilinear polynomial of degree at most `j`.

By strong linear programming duality (`lowDegree_approx_duality`) and Farkas' lemma
(`approxDegree_ge_iff_exists_indistinguishable`), a real function `f : BitString n → ℝ` cannot be
uniformly approximated within error `< ε / 2` by any degree-`≤ j` polynomial if and only if there
exist `j`-wise indistinguishable distributions `μ, ν` with signed distinguishing advantage
`𝔼_μ[f] - 𝔼_ν[f] ≥ ε`, and for any Boolean function `F : BooleanFunction n` and `k ≥ 1`,
`approxDegree (ε / 2) F ≥ k` if and only if there exist `(k - 1)`-wise indistinguishable
distributions achieving distinguishing advantage strictly greater than `ε`.

## Main definitions

* `Cslib.QueryComplexity.restrictBits`: coordinate restriction of a bitstring to a subset `S`.
* `Cslib.QueryComplexity.marginal`: marginal distribution of a `PMF (BitString n)` on a subset `S`.
* `Cslib.QueryComplexity.IsIndistinguishable`: `j`-wise indistinguishability of two distributions.
* `Cslib.QueryComplexity.pmfExpect`: expectation of a real-valued function under a `PMF`.
* `Cslib.QueryComplexity.signedAdvantage`: signed distinguishing advantage `𝔼_μ[f] - 𝔼_ν[f]`.

## Main results

* `Cslib.QueryComplexity.isIndistinguishable_iff_expect_lowDegree`: `j`-wise indistinguishability
  characterization via `lowDegree ℝ (Fin n) j`.
* `Cslib.QueryComplexity.lowDegree_approx_duality`: non-strict LP duality between uniform
  approximation error by degree-`≤ j` polynomials and `j`-wise indistinguishable distributions.
* `Cslib.QueryComplexity.approxDegree_ge_iff_exists_indistinguishable`: exact LP duality
  characterization of `k ≤ approxDegree (ε / 2) F` via `(k - 1)`-wise indistinguishable
  distributions.
-/

public section

namespace Cslib.QueryComplexity

open Finset Matrix Cslib.BitString
open scoped BigOperators NNReal

/-- Restrict a bitstring `x : BitString n` to the coordinates in `S : Finset (Fin n)`. -/
def restrictBits {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : S → Bool :=
  fun i => x i.1

/-- The marginal distribution of `μ : PMF (BitString n)` on a subset `S : Finset (Fin n)` of
coordinates. -/
noncomputable def marginal {n : ℕ} (μ : PMF (BitString n)) (S : Finset (Fin n)) :
    PMF (S → Bool) :=
  μ.map (restrictBits S)

/-- Two distributions `μ, ν` on `{0, 1}^n` are `j`-wise indistinguishable if they have identical
marginals on every subset `S` of coordinates of size at most `j`. -/
def IsIndistinguishable {n : ℕ} (j : ℕ) (μ ν : PMF (BitString n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ j → marginal μ S = marginal ν S

/-- Real-valued expectation of `f : α → ℝ` under a probability distribution `μ : PMF α` on a finite
type `α`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * f a

/-- The signed distinguishing advantage `𝔼_μ[f] - 𝔼_ν[f]` of a real-valued function `f` between
two distributions `μ, ν`. -/
noncomputable def signedAdvantage {α : Type*} [Fintype α] (μ ν : PMF α) (f : α → ℝ) : ℝ :=
  pmfExpect μ f - pmfExpect ν f

private lemma pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a => f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

private lemma pmfExpect_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a => f a - g a) = pmfExpect μ f - pmfExpect μ g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

private lemma pmfExpect_const_mul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a => c * f a) = c * pmfExpect μ f := by
  simp only [pmfExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma pmfExpect_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (f ∘ g) := by
  classical
  simp only [pmfExpect, PMF.map_apply, Function.comp]
  have hterm : ∀ b : β,
      (∑' a : α, if b = g a then μ a else 0).toReal * f b =
        ∑ a ∈ Finset.univ.filter (fun a : α => b = g a), (μ a).toReal * f (g a) := by
    intro b
    rw [tsum_fintype, ← Finset.sum_filter,
      ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hbg : b = g a := (Finset.mem_filter.mp ha).2
    rw [hbg]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun a _ => Finset.mem_univ (g a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

private lemma restrictBits_indicator_mem_lowDegree {n : ℕ} (S : Finset (Fin n)) (u : S → Bool) :
    (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) ∈
      lowDegree ℝ (Fin n) S.card := by
  have hprod :
      (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) =
        ∏ i ∈ S.attach, fun x : BitString n =>
          if u i = true then bitVal ℝ (x i.1) else 1 - bitVal ℝ (x i.1) := by
    funext x
    rw [Finset.prod_apply]
    by_cases h : restrictBits S x = u
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : x i.1 = u i := congr_fun h i
      cases hu : u i <;> simp [hi, hu, bitVal]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : S, x i.1 ≠ u i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_attach S i) ?_
      cases hu : u i <;> cases hx : x i.1 <;> simp_all [bitVal]
  rw [hprod]
  have hcard : S.attach.card * 1 = S.card := by simp
  rw [← hcard]
  refine prod_mem_lowDegree (a := 1) S.attach fun i _ => ?_
  by_cases hu : u i = true
  · simp only [hu, ↓reduceIte]
    exact bitVal_mem_lowDegree i.1
  · simp only [hu]
    exact Submodule.sub_mem _ (one_mem_lowDegree 1) (bitVal_mem_lowDegree i.1)

/-- Two distributions `μ, ν` on `{0, 1}^n` are `j`-wise indistinguishable if and only if they agree
in expectation on every multilinear polynomial of degree at most `j`. -/
theorem isIndistinguishable_iff_expect_lowDegree {n j : ℕ} (μ ν : PMF (BitString n)) :
    IsIndistinguishable j μ ν ↔
      ∀ p ∈ lowDegree ℝ (Fin n) j, pmfExpect μ p = pmfExpect ν p := by
  constructor
  · intro hind p hp
    induction hp using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      have hmar := hind S hS
      let g : (S → Bool) → ℝ := fun u => ∏ i : S, bitVal ℝ (u i)
      have hcomp : BitString.monomial ℝ S = g ∘ restrictBits S := by
        funext x
        simp only [BitString.monomial, g, Function.comp, restrictBits]
        exact (Finset.prod_coe_sort S (fun i => bitVal ℝ (x i))).symm
      rw [hcomp, ← pmfExpect_map, ← pmfExpect_map]
      exact congrArg (fun m => pmfExpect m g) hmar
    | zero => simp [pmfExpect]
    | add f₁ f₂ _ _ h1 h2 =>
      change pmfExpect μ (fun x => f₁ x + f₂ x) = pmfExpect ν (fun x => f₁ x + f₂ x)
      rw [pmfExpect_add, pmfExpect_add, h1, h2]
    | smul a f _ hf =>
      change pmfExpect μ (fun x => a * f x) = pmfExpect ν (fun x => a * f x)
      rw [pmfExpect_const_mul, pmfExpect_const_mul, hf]
  · intro hexp S hS
    ext u
    have hmem : (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) ∈
        lowDegree ℝ (Fin n) j :=
      lowDegree_mono hS (restrictBits_indicator_mem_lowDegree S u)
    have heq := hexp _ hmem
    have hμ : pmfExpect μ (fun x => if restrictBits S x = u then (1 : ℝ) else 0) =
        (marginal μ S u).toReal := by
      have hcomp : (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) =
          (fun v : S → Bool => if v = u then (1 : ℝ) else 0) ∘ restrictBits S := rfl
      rw [hcomp, ← pmfExpect_map]
      simp only [pmfExpect, marginal]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu]
      · intro h; exact (h (Finset.mem_univ u)).elim
    have hν : pmfExpect ν (fun x => if restrictBits S x = u then (1 : ℝ) else 0) =
        (marginal ν S u).toReal := by
      have hcomp : (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) =
          (fun v : S → Bool => if v = u then (1 : ℝ) else 0) ∘ restrictBits S := rfl
      rw [hcomp, ← pmfExpect_map]
      simp only [pmfExpect, marginal]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu]
      · intro h; exact (h (Finset.mem_univ u)).elim
    rw [hμ, hν] at heq
    exact (ENNReal.toReal_eq_toReal_iff' ((marginal μ S).apply_ne_top u)
      ((marginal ν S).apply_ne_top u)).mp heq

private noncomputable def pmfOfNonnegSumOne {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), hsum, ENNReal.ofReal_one]

private lemma pmfOfNonnegSumOne_toReal {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) (x : α) :
    (pmfOfNonnegSumOne w hw hsum x).toReal = w x := by
  simp [pmfOfNonnegSumOne, ENNReal.toReal_ofReal (hw x)]

private lemma mem_lowDegree_iff_exists_coeffs {n j : ℕ} (p : BitString n → ℝ) :
    p ∈ lowDegree ℝ (Fin n) j ↔
      ∃ c : {S : Finset (Fin n) // S.card ≤ j} → ℝ,
        p = fun x =>
          ∑ S : {S : Finset (Fin n) // S.card ≤ j}, c S * BitString.monomial ℝ S.1 x := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      classical
      refine ⟨fun T => if T = ⟨S, hS⟩ then 1 else 0, funext fun x => ?_⟩
      rw [Finset.sum_eq_single ⟨S, hS⟩]
      · simp
      · intro T _ hT; simp [hT]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | zero => exact ⟨0, funext fun x => by simp⟩
    | add f₁ f₂ _ _ h1 h2 =>
      obtain ⟨c₁, rfl⟩ := h1
      obtain ⟨c₂, rfl⟩ := h2
      refine ⟨fun S => c₁ S + c₂ S, funext fun x => ?_⟩
      simp [add_mul, Finset.sum_add_distrib]
    | smul a f _ hf =>
      obtain ⟨c, rfl⟩ := hf
      refine ⟨fun S => a * c S, funext fun x => ?_⟩
      simp [Finset.mul_sum, mul_assoc]
  · rintro ⟨c, rfl⟩
    have hfun :
        (fun x => ∑ S : {S : Finset (Fin n) // S.card ≤ j}, c S * BitString.monomial ℝ S.1 x) =
          ∑ S : {S : Finset (Fin n) // S.card ≤ j}, c S • BitString.monomial ℝ S.1 := by
      funext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree S.2)

/-- **LP duality for uniform low-degree approximation**: for any `f : BitString n → ℝ`, degree
bound `j : ℕ`, and `ε : ℝ`, every degree-`≤ j` polynomial approximation to `f` incurs maximum
error at least `ε / 2` if and only if there exist `j`-wise indistinguishable distributions `μ, ν`
on `{0, 1}^n` with `𝔼_μ[f] - 𝔼_ν[f] ≥ ε`. -/
theorem lowDegree_approx_duality {n j : ℕ} (f : BitString n → ℝ) (ε : ℝ) :
    (∀ p ∈ lowDegree ℝ (Fin n) j, ∃ x : BitString n, ε / 2 ≤ |p x - f x|) ↔
      ∃ μ ν : PMF (BitString n), IsIndistinguishable j μ ν ∧ ε ≤ signedAdvantage μ ν f := by
  classical
  constructor
  · intro hlb
    let A : Matrix (BitString n ⊕ BitString n)
        ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) ℝ := fun r v =>
      match r, v with
      | Sum.inl x, Sum.inl S => BitString.monomial ℝ S.1 x
      | Sum.inl _, Sum.inr () => -1
      | Sum.inr x, Sum.inl S => -BitString.monomial ℝ S.1 x
      | Sum.inr _, Sum.inr () => -1
    let b : (BitString n ⊕ BitString n) → ℝ := Sum.elim f (fun x => -f x)
    let cObj : ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) → ℝ := Sum.elim 0 (fun () => -1)
    have hP : ∃ v : ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) → ℝ, A *ᵥ v ≤ b := by
      let t₀ : ℝ := ∑ x : BitString n, |f x|
      refine ⟨Sum.elim 0 (fun () => t₀), fun r => ?_⟩
      cases r with
      | inl x =>
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          neg_mul, one_mul]
        have hle : |f x| ≤ t₀ :=
          Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
        linarith [neg_abs_le (f x)]
      | inr x =>
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          neg_mul, one_mul]
        have hle : |f x| ≤ t₀ :=
          Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
        linarith [le_abs_self (f x)]
    have hbound : ∀ v : ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) → ℝ,
        A *ᵥ v ≤ b → cObj ⬝ᵥ v ≤ -(ε / 2) := by
      intro v hv
      let p : BitString n → ℝ := fun x =>
        ∑ S : {S : Finset (Fin n) // S.card ≤ j}, v (Sum.inl S) * BitString.monomial ℝ S.1 x
      have hp : p ∈ lowDegree ℝ (Fin n) j :=
        (mem_lowDegree_iff_exists_coeffs p).mpr ⟨fun S => v (Sum.inl S), rfl⟩
      obtain ⟨x, hx⟩ := hlb p hp
      have h1 : p x - v (Sum.inr ()) ≤ f x := by
        have h := hv (Sum.inl x)
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, neg_mul, one_mul] at h
        have hcomm :
            ∑ S : {S : Finset (Fin n) // S.card ≤ j},
              BitString.monomial ℝ S.1 x * v (Sum.inl S) = p x :=
          Finset.sum_congr rfl fun S _ => mul_comm _ _
        linarith
      have h2 : -p x - v (Sum.inr ()) ≤ -f x := by
        have h := hv (Sum.inr x)
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inr, neg_mul, one_mul, Finset.sum_neg_distrib] at h
        have hcomm :
            ∑ S : {S : Finset (Fin n) // S.card ≤ j},
              BitString.monomial ℝ S.1 x * v (Sum.inl S) = p x :=
          Finset.sum_congr rfl fun S _ => mul_comm _ _
        linarith
      have htv : |p x - f x| ≤ v (Sum.inr ()) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hobj : cObj ⬝ᵥ v = -v (Sum.inr ()) := by
        simp [cObj, dotProduct, Fintype.sum_sum_type]
      rw [hobj]
      linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := exists_dual_le_of_forall_le A b cObj (-(ε / 2)) hP hbound
    let y₁ : BitString n → ℝ := fun x => y (Sum.inl x)
    let y₂ : BitString n → ℝ := fun x => y (Sum.inr x)
    have hy₁ : ∀ x, 0 ≤ y₁ x := fun x => hy0 (Sum.inl x)
    have hy₂ : ∀ x, 0 ≤ y₂ x := fun x => hy0 (Sum.inr x)
    have hsum_tot : ∑ x : BitString n, y₁ x + ∑ x : BitString n, y₂ x = 1 := by
      have h := congr_fun hyA (Sum.inr ())
      simp only [vecMul, dotProduct, A, cObj, Fintype.sum_sum_type, Sum.elim_inr,
        mul_neg, mul_one, Finset.sum_neg_distrib] at h
      linarith
    have hortho : ∀ S : Finset (Fin n), S.card ≤ j →
        ∑ x : BitString n, y₁ x * BitString.monomial ℝ S x =
          ∑ x : BitString n, y₂ x * BitString.monomial ℝ S x := by
      intro S hS
      have h := congr_fun hyA (Sum.inl ⟨S, hS⟩)
      simp only [vecMul, dotProduct, A, cObj, Fintype.sum_sum_type, Sum.elim_inl,
        Pi.zero_apply, mul_neg, Finset.sum_neg_distrib] at h
      linarith
    have hsum_eq : ∑ x : BitString n, y₁ x = ∑ x : BitString n, y₂ x := by
      have h := hortho ∅ (Nat.zero_le j)
      simpa [monomial_empty] using h
    have hsum1 : ∑ x : BitString n, (2 * y₁ x) = 1 := by
      rw [← Finset.mul_sum]; linarith
    have hsum2 : ∑ x : BitString n, (2 * y₂ x) = 1 := by
      rw [← Finset.mul_sum]; linarith
    let μ : PMF (BitString n) :=
      pmfOfNonnegSumOne (fun x => 2 * y₂ x) (fun x => by linarith [hy₂ x]) hsum2
    let ν : PMF (BitString n) :=
      pmfOfNonnegSumOne (fun x => 2 * y₁ x) (fun x => by linarith [hy₁ x]) hsum1
    refine ⟨μ, ν, ?_, ?_⟩
    · rw [isIndistinguishable_iff_expect_lowDegree]
      intro p hp
      obtain ⟨c, rfl⟩ := (mem_lowDegree_iff_exists_coeffs p).mp hp
      simp only [pmfExpect, μ, ν, pmfOfNonnegSumOne_toReal, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hS := hortho S.1 S.2
      calc
        ∑ x : BitString n, 2 * y₂ x * (c S * BitString.monomial ℝ S.1 x)
            = 2 * c S * ∑ x : BitString n, y₂ x * BitString.monomial ℝ S.1 x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = 2 * c S * ∑ x : BitString n, y₁ x * BitString.monomial ℝ S.1 x := by rw [hS]
        _ = ∑ x : BitString n, 2 * y₁ x * (c S * BitString.monomial ℝ S.1 x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [dotProduct, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        mul_neg, Finset.sum_neg_distrib] at hyb
      simp only [signedAdvantage, pmfExpect, μ, ν, pmfOfNonnegSumOne_toReal]
      have h1 : ∑ x : BitString n, 2 * y₂ x * f x = 2 * ∑ x : BitString n, y₂ x * f x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : ∑ x : BitString n, 2 * y₁ x * f x = 2 * ∑ x : BitString n, y₁ x * f x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      linarith
  · rintro ⟨μ, ν, hind, hadv⟩ p hp
    by_contra hcontra
    push Not at hcontra
    have hpeq : pmfExpect μ p = pmfExpect ν p :=
      (isIndistinguishable_iff_expect_lowDegree μ ν).mp hind p hp
    have hdiff : signedAdvantage μ ν f =
        pmfExpect μ (fun x => f x - p x) - pmfExpect ν (fun x => f x - p x) := by
      rw [signedAdvantage, pmfExpect_sub, pmfExpect_sub, hpeq]
      ring
    have hμ_lt : pmfExpect μ (fun x => f x - p x) < ε / 2 := by
      have hsum1 : ∑ x : BitString n, (μ x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
      have hne : ∃ x₀ : BitString n, 0 < (μ x₀).toReal := by
        by_contra hall
        push Not at hall
        have h0 : ∑ x : BitString n, (μ x).toReal = 0 :=
          Finset.sum_eq_zero fun x _ => le_antisymm (hall x) ENNReal.toReal_nonneg
        linarith
      obtain ⟨x₀, hx₀⟩ := hne
      have hlt : ∑ x : BitString n, (μ x).toReal * (f x - p x) <
          ∑ x : BitString n, (μ x).toReal * (ε / 2) := by
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
        · have hx := hcontra x
          have : f x - p x < ε / 2 := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_le_mul_of_nonneg_left this.le ENNReal.toReal_nonneg
        · have hx := hcontra x₀
          have : f x₀ - p x₀ < ε / 2 := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_lt_mul_of_pos_left this hx₀
      rw [← Finset.sum_mul, hsum1, one_mul] at hlt
      exact hlt
    have hν_gt : -(ε / 2) < pmfExpect ν (fun x => f x - p x) := by
      have hsum1 : ∑ x : BitString n, (ν x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← ν.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => ν.apply_ne_top a]
      have hne : ∃ x₀ : BitString n, 0 < (ν x₀).toReal := by
        by_contra hall
        push Not at hall
        have h0 : ∑ x : BitString n, (ν x).toReal = 0 :=
          Finset.sum_eq_zero fun x _ => le_antisymm (hall x) ENNReal.toReal_nonneg
        linarith
      obtain ⟨x₀, hx₀⟩ := hne
      have hlt : ∑ x : BitString n, (ν x).toReal * (-(ε / 2)) <
          ∑ x : BitString n, (ν x).toReal * (f x - p x) := by
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
        · have hx := hcontra x
          have : -(ε / 2) < f x - p x := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_le_mul_of_nonneg_left this.le ENNReal.toReal_nonneg
        · have hx := hcontra x₀
          have : -(ε / 2) < f x₀ - p x₀ := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_lt_mul_of_pos_left this hx₀
      rw [← Finset.sum_mul, hsum1, one_mul] at hlt
      exact hlt
    linarith

/-- **LP duality for approximate degree**: for `1 ≤ k`, `ε : ℝ≥0`, and a Boolean function
`F : BooleanFunction n`, `approxDegree (ε / 2) F ≥ k` if and only if there exist `(k - 1)`-wise
indistinguishable distributions `μ, ν` on `{0, 1}^n` with signed distinguishing advantage strictly
greater than `ε`. -/
theorem approxDegree_ge_iff_exists_indistinguishable {n k : ℕ} (hk : 1 ≤ k) (ε : ℝ≥0)
    (F : BooleanFunction n) :
    k ≤ approxDegree (ε / 2) F ↔
      ∃ μ ν : PMF (BitString n), IsIndistinguishable (k - 1) μ ν ∧
        (ε : ℝ) < signedAdvantage μ ν (fun x => bitVal ℝ (F x)) := by
  classical
  let f : BitString n → ℝ := fun x => bitVal ℝ (F x)
  have hiff_approx :
      k ≤ approxDegree (ε / 2) F ↔
        ¬∃ p ∈ lowDegree ℝ (Fin n) (k - 1), ∀ x, |p x - f x| ≤ (ε : ℝ) / 2 := by
    constructor
    · rintro hle ⟨p, hp, hpf⟩
      have h := approxDegree_le_of_mem_lowDegree (ε := ε / 2) (f := F) hp
        (by simpa [f] using hpf)
      omega
    · intro hno
      by_contra hlt
      have hle : approxDegree (ε / 2) F ≤ k - 1 := by omega
      obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε / 2) (f := F)
      exact hno ⟨p, lowDegree_mono hle hp, by simpa [f] using hpf⟩
  rw [hiff_approx]
  constructor
  · intro hno
    let A : Matrix (BitString n ⊕ BitString n) {S : Finset (Fin n) // S.card ≤ k - 1} ℝ :=
      fun r S =>
        match r with
        | Sum.inl x => BitString.monomial ℝ S.1 x
        | Sum.inr x => -BitString.monomial ℝ S.1 x
    let b : (BitString n ⊕ BitString n) → ℝ :=
      Sum.elim (fun x => f x + (ε : ℝ) / 2) (fun x => -f x + (ε : ℝ) / 2)
    have hinf : ¬∃ c : {S : Finset (Fin n) // S.card ≤ k - 1} → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      apply hno
      refine ⟨fun x => ∑ S : {S : Finset (Fin n) // S.card ≤ k - 1},
          c S * BitString.monomial ℝ S.1 x,
        (mem_lowDegree_iff_exists_coeffs _).mpr ⟨c, rfl⟩, fun x => ?_⟩
      have h1 := hc (Sum.inl x)
      have h2 := hc (Sum.inr x)
      simp only [A, b, mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      have hcomm :
          ∑ S : {S : Finset (Fin n) // S.card ≤ k - 1},
            BitString.monomial ℝ S.1 x * c S =
          ∑ S : {S : Finset (Fin n) // S.card ≤ k - 1},
            c S * BitString.monomial ℝ S.1 x :=
        Finset.sum_congr rfl fun S _ => mul_comm _ _
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinf
    let y₁ : BitString n → ℝ := fun x => y (Sum.inl x)
    let y₂ : BitString n → ℝ := fun x => y (Sum.inr x)
    have hy₁ : ∀ x, 0 ≤ y₁ x := fun x => hy0 (Sum.inl x)
    have hy₂ : ∀ x, 0 ≤ y₂ x := fun x => hy0 (Sum.inr x)
    have hortho : ∀ S : Finset (Fin n), S.card ≤ k - 1 →
        ∑ x : BitString n, y₁ x * BitString.monomial ℝ S x =
          ∑ x : BitString n, y₂ x * BitString.monomial ℝ S x := by
      intro S hS
      have h := congr_fun hyA ⟨S, hS⟩
      simp only [vecMul, dotProduct, A, Fintype.sum_sum_type, Pi.zero_apply, mul_neg,
        Finset.sum_neg_distrib] at h
      linarith
    have hsum_eq : ∑ x : BitString n, y₁ x = ∑ x : BitString n, y₂ x := by
      simpa [monomial_empty] using hortho ∅ (Nat.zero_le _)
    set M : ℝ := ∑ x : BitString n, y₁ x
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun x _ => hy₁ x
    have hM_pos : 0 < M := by
      rcases lt_or_eq_of_le hM_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hy₁0 : ∀ x, y₁ x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy₁ a)).mp hzero.symm x (Finset.mem_univ x)
        have hy₂0 : ∀ x, y₂ x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy₂ a)).mp (hsum_eq.symm.trans hzero.symm)
            x (Finset.mem_univ x)
        have hdot0 : y ⬝ᵥ b = 0 := by
          simp only [dotProduct, Fintype.sum_sum_type]
          have h1 : ∑ x : BitString n, y₁ x * b (Sum.inl x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hy₁0 x]
          have h2 : ∑ x : BitString n, y₂ x * b (Sum.inr x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hy₂0 x]
          linarith
        linarith
    have hsum1 : ∑ x : BitString n, (y₁ x / M) = 1 := by
      rw [← Finset.sum_div, div_self hM_pos.ne']
    have hsum2 : ∑ x : BitString n, (y₂ x / M) = 1 := by
      rw [← Finset.sum_div, ← hsum_eq, div_self hM_pos.ne']
    let μ := pmfOfNonnegSumOne (fun x => y₂ x / M) (fun x => div_nonneg (hy₂ x) hM_pos.le) hsum2
    let ν := pmfOfNonnegSumOne (fun x => y₁ x / M) (fun x => div_nonneg (hy₁ x) hM_pos.le) hsum1
    refine ⟨μ, ν, ?_, ?_⟩
    · rw [isIndistinguishable_iff_expect_lowDegree]
      intro p hp
      obtain ⟨c, rfl⟩ := (mem_lowDegree_iff_exists_coeffs p).mp hp
      simp only [pmfExpect, μ, ν, pmfOfNonnegSumOne_toReal, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hS := hortho S.1 S.2
      calc
        ∑ x : BitString n, (y₂ x / M) * (c S * BitString.monomial ℝ S.1 x)
            = (c S / M) * ∑ x : BitString n, y₂ x * BitString.monomial ℝ S.1 x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (c S / M) * ∑ x : BitString n, y₁ x * BitString.monomial ℝ S.1 x := by rw [hS]
        _ = ∑ x : BitString n, (y₁ x / M) * (c S * BitString.monomial ℝ S.1 x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [dotProduct, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add,
        mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul] at hyb
      simp only [signedAdvantage, pmfExpect, μ, ν, pmfOfNonnegSumOne_toReal]
      have h1 : ∑ x : BitString n, (y₂ x / M) * f x = (∑ x : BitString n, y₂ x * f x) / M := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : ∑ x : BitString n, (y₁ x / M) * f x = (∑ x : BitString n, y₁ x * f x) / M := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h2, ← sub_div, lt_div_iff₀ hM_pos]
      have hM1 : ∑ x : BitString n, y₁ x = M := rfl
      have hM2 : ∑ x : BitString n, y₂ x = M := hsum_eq.symm
      rw [hM1, hM2] at hyb
      linarith
  · rintro ⟨μ, ν, hind, hadv⟩ ⟨p, hp, hpf⟩
    have hpeq : pmfExpect μ p = pmfExpect ν p :=
      (isIndistinguishable_iff_expect_lowDegree μ ν).mp hind p hp
    have hdiff : signedAdvantage μ ν f =
        pmfExpect μ (fun x => f x - p x) - pmfExpect ν (fun x => f x - p x) := by
      rw [signedAdvantage, pmfExpect_sub, pmfExpect_sub, hpeq]
      ring
    have hμ_le : pmfExpect μ (fun x => f x - p x) ≤ (ε : ℝ) / 2 := by
      have hsum1 : ∑ x : BitString n, (μ x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
      calc
        ∑ x : BitString n, (μ x).toReal * (f x - p x)
            ≤ ∑ x : BitString n, (μ x).toReal * ((ε : ℝ) / 2) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (by linarith [(abs_le.mp (hpf x)).1]) ENNReal.toReal_nonneg
        _ = (ε : ℝ) / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
    have hν_ge : -((ε : ℝ) / 2) ≤ pmfExpect ν (fun x => f x - p x) := by
      have hsum1 : ∑ x : BitString n, (ν x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← ν.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => ν.apply_ne_top a]
      calc
        -((ε : ℝ) / 2) = ∑ x : BitString n, (ν x).toReal * (-((ε : ℝ) / 2)) := by
              rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ x : BitString n, (ν x).toReal * (f x - p x) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (by linarith [(abs_le.mp (hpf x)).2]) ENNReal.toReal_nonneg
    linarith

end Cslib.QueryComplexity
