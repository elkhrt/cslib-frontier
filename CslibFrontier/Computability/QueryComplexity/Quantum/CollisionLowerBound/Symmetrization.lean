/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Quantum value-query polynomial method and two-block symmetrization

This module develops the algebraic and combinatorial core of the polynomial method for
non-Boolean quantum value-query algorithms (`Cslib.Quantum.runValue`):

* **One-hot indicator encoding and quantum polynomial method** (`Cslib.Quantum.funcIndicator`,
  `Cslib.Quantum.valueAmplitude_exists_mem_lowDegree`,
  `Cslib.Quantum.measureProb_runValue_exists_mem_lowDegree`,
  `Cslib.Quantum.measureProb_runValue_exists_mvPolynomial`): encoding an input function
  `f : ι → α` by its Boolean indicators `funcIndicator f (i, a) = decide (f i = a)`, every
  basis amplitude after `t` calls to an arbitrary unitary value oracle `valueOracle step f` is
  computed on all inputs `f : ι → α` by a complex multilinear function in
  `Cslib.BitString.lowDegree ℂ (ι × α) t`, and every outcome-set measurement probability after
  `T` queries is computed by a real multilinear function in
  `Cslib.BitString.lowDegree ℝ (ι × α) (2 * T)` (equivalently a real multivariate polynomial of
  total degree at most `2 * T`).
* **Domain/codomain permutation symmetrization and range extension**
  (`Cslib.Quantum.exists_rangeExtension_mem_lowDegree`): averaging any degree-`≤ D` multilinear
  polynomial on `Fin n → Fin M` over all domain permutations `π ∈ S_n` and codomain permutations
  `τ ∈ S_M` depends only on the kernel equivalence relation `f i = f j`, and extends without
  increasing degree to a multilinear polynomial on `Fin n → Fin M'` for any codomain size `M'`.
* **Two-block `(m, a, b)` symmetrization** (`Cslib.Quantum.twoBlockTemplate`,
  `Cslib.Quantum.twoBlockAvg`, `Cslib.Quantum.exists_mvPolynomial_twoBlockAvg`): for `N ≤ M` and
  valid parameters `m ≤ N`, `0 < a`, `0 < b`, `a ∣ m`, `b ∣ (N - m)`, the template function
  partitioning `Fin N` into `m / a` fibers of size `a` and `(N - m) / b` fibers of size `b`
  induces an orbit average `twoBlockAvg P m a b` that agrees on all valid integer triples
  `(m, a, b)` with a real trivariate polynomial `Q : MvPolynomial (Fin 3) ℝ` of total degree at
  most `D`.

## Main definitions

* `Cslib.Quantum.funcIndicator`: one-hot Boolean indicator encoding of `f : ι → α`.
* `Cslib.Quantum.IsRToOne`: predicate that every nonempty fiber of `f` has cardinality `r`.
* `Cslib.Quantum.twoBlockTemplate`: canonical function `Fin N → Fin M` with `m / a` fibers of
  size `a` and `(N - m) / b` fibers of size `b`.
* `Cslib.Quantum.twoBlockAvg`: uniform orbit average of a function over domain and codomain
  permutations of `twoBlockTemplate`.

## Main results

* `Cslib.Quantum.valueAmplitude_exists_mem_lowDegree`: amplitudes after `t` value queries have
  multilinear degree at most `t` in the one-hot indicators.
* `Cslib.Quantum.measureProb_runValue_exists_mem_lowDegree`: measurement probabilities after `T`
  value queries have multilinear degree at most `2 * T` in the one-hot indicators.
* `Cslib.Quantum.measureProb_runValue_exists_mvPolynomial`: `MvPolynomial` form of the degree
  `≤ 2 * T` bound.
* `Cslib.Quantum.exists_rangeExtension_mem_lowDegree`: degree-preserving range extension via
  permutation symmetrization.
* `Cslib.Quantum.exists_mvPolynomial_twoBlockAvg`: two-block symmetrization into a trivariate
  polynomial of total degree at most `D`.
-/

public section

namespace Cslib.Quantum

open Finset BitString Polynomial
open scoped BigOperators

/-! ### One-hot indicator encoding and quantum value-query polynomial method -/

section ValuePolynomialMethod

/-- One-hot Boolean indicator encoding of a function `f : ι → α`: coordinate `(i, a)` is `true`
iff `f i = a`. -/
@[expose] def funcIndicator {ι α : Type*} [DecidableEq α] (f : ι → α) : ι × α → Bool :=
  fun p => decide (f p.1 = p.2)

@[simp] theorem funcIndicator_apply {ι α : Type*} [DecidableEq α] (f : ι → α) (i : ι) (a : α) :
    funcIndicator f (i, a) = decide (f i = a) := rfl

private theorem linearMap_apply_eq_sum {γ : Type*} [Fintype γ] [DecidableEq γ]
    (L : EuclideanSpace ℂ γ →ₗ[ℂ] EuclideanSpace ℂ γ) (ψ : EuclideanSpace ℂ γ) (p : γ) :
    (L ψ).ofLp p = ∑ q, (L (EuclideanSpace.single q 1)).ofLp p * ψ.ofLp q := by
  conv_lhs => rw [← (EuclideanSpace.basisFun γ ℂ).sum_repr ψ]
  simp [map_sum, map_smul, mul_comm]

/-- **Amplitudes after `t` value queries have degree at most `t`**: for any finite index set `ι`,
finite alphabet `α`, value register `V`, workspace `W`, and arbitrary unitary per-symbol oracle
`step`, each computational-basis amplitude of `runValue step U ψ₀ f t` agrees on all inputs
`f : ι → α` with a complex multilinear function in `lowDegree ℂ (ι × α) t` evaluated at
`funcIndicator f`. -/
theorem valueAmplitude_exists_mem_lowDegree {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Finite α] [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ₀ : ValueState ι V W) (t : ℕ)
    (p : ι × V × W) :
    ∃ g ∈ lowDegree ℂ (ι × α) t,
      ∀ f : ι → α, (runValue step U ψ₀ f t).ofLp p = g (funcIndicator f) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  induction t generalizing p with
  | zero =>
    refine ⟨fun _ => (U 0 ψ₀).ofLp p,
      const_mem_lowDegree (R := ℂ) (ι := ι × α) 0 _, fun _ => rfl⟩
  | succ t ih =>
    choose g hg_mem hg_eq using ih
    let coeff : (ι × V × W) → α → V → ℂ := fun q a v' =>
      (U (t + 1) (EuclideanSpace.single q 1)).ofLp p *
        (step a (EuclideanSpace.single v' 1)).ofLp q.2.1
    let g_next : (ι × α → Bool) → ℂ :=
      ∑ q : ι × V × W, ∑ a : α, ∑ v' : V,
        coeff q a v' • ((fun x => bitVal ℂ (x (q.1, a))) * g (q.1, v', q.2.2))
    refine ⟨g_next, ?_, ?_⟩
    · refine sum_mem_lowDegree _ fun q _ => sum_mem_lowDegree _ fun a _ =>
        sum_mem_lowDegree _ fun v' _ => Submodule.smul_mem _ _ ?_
      have hmul := mul_mem_lowDegree (bitVal_mem_lowDegree (R := ℂ) (q.1, a))
        (hg_mem (q.1, v', q.2.2))
      rwa [Nat.add_comm 1 t] at hmul
    · intro f
      have hU := linearMap_apply_eq_sum (U (t + 1)).toLinearMap
        (valueOracle step f (runValue step U ψ₀ f t)) p
      simp only [LinearIsometry.coe_toLinearMap] at hU
      rw [runValue, hU]
      simp only [g_next, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      refine sum_congr rfl fun ⟨i, v, w⟩ _ => ?_
      have hV := linearMap_apply_eq_sum (step (f i)).toLinearIsometry.toLinearMap
        (WithLp.toLp 2 fun v' => (runValue step U ψ₀ f t).ofLp (i, v', w)) v
      simp only [LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] at hV
      rw [valueOracle_apply, hV]
      rw [Finset.sum_eq_single (f i)]
      · simp only [funcIndicator_apply, decide_true, bitVal_true, one_mul, coeff, Finset.mul_sum]
        refine sum_congr rfl fun v' _ => ?_
        rw [hg_eq (i, v', w) f, mul_assoc]
      · intro a _ hne
        simp only [funcIndicator_apply, decide_eq_false (Ne.symm hne), bitVal_false, zero_mul,
          mul_zero, sum_const_zero]
      · intro hmem; exact absurd (mem_univ _) hmem

/-- **Measurement probabilities after `T` value queries have degree at most `2 * T`**: for every
outcome set `S`, the acceptance probability `measureProb (runValue step U ψ₀ f T) S` agrees on
all inputs `f : ι → α` with a real multilinear function in `lowDegree ℝ (ι × α) (2 * T)`
evaluated at `funcIndicator f`. -/
theorem measureProb_runValue_exists_mem_lowDegree {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Finite α] [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ₀ : ValueState ι V W) (T : ℕ)
    (S : Finset (ι × V × W)) :
    ∃ P ∈ lowDegree ℝ (ι × α) (2 * T),
      ∀ f : ι → α, measureProb (runValue step U ψ₀ f T) S = P (funcIndicator f) := by
  classical
  choose g hg_mem hg_eq using valueAmplitude_exists_mem_lowDegree step U ψ₀ T
  let P : (ι × α → Bool) → ℝ := ∑ p ∈ S,
    ((fun x => (g p x).re) ^ 2 + (fun x => (g p x).im) ^ 2)
  refine ⟨P, ?_, ?_⟩
  · refine sum_mem_lowDegree S fun p _ => Submodule.add_mem _
      (pow_mem_lowDegree (re_mem_lowDegree (hg_mem p)) 2)
      (pow_mem_lowDegree (im_mem_lowDegree (hg_mem p)) 2)
  · intro f
    simp only [P, measureProb, Finset.sum_apply, Pi.add_apply, Pi.pow_apply, Complex.sq_norm,
      Complex.normSq_apply]
    refine sum_congr rfl fun p _ => ?_
    rw [hg_eq p f]
    ring

/-- **Multivariate polynomial form of the value-query polynomial method**: for every outcome set
`S`, there exists a real multivariate polynomial `P : MvPolynomial (ι × α) ℝ` of total degree at
most `2 * T` whose evaluation on the one-hot indicator bits equals
`measureProb (runValue step U ψ₀ f T) S` for every input `f : ι → α`. -/
theorem measureProb_runValue_exists_mvPolynomial {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [Finite α] [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ₀ : ValueState ι V W) (T : ℕ)
    (S : Finset (ι × V × W)) :
    ∃ P : MvPolynomial (ι × α) ℝ, P.totalDegree ≤ 2 * T ∧
      ∀ f : ι → α, measureProb (runValue step U ψ₀ f T) S =
        MvPolynomial.eval (fun p => bitVal ℝ (funcIndicator f p)) P := by
  obtain ⟨Q, hQ_mem, hQ_eq⟩ := measureProb_runValue_exists_mem_lowDegree step U ψ₀ T S
  rw [lowDegree_eq_map_restrictTotalDegree] at hQ_mem
  obtain ⟨P, hP_deg, hP_eq⟩ := hQ_mem
  rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hP_deg
  refine ⟨P, hP_deg, fun f => ?_⟩
  rw [hQ_eq f, ← hP_eq]
  change (MvPolynomial.aeval (fun i (x : ι × α → Bool) => bitVal ℝ (x i)) P) (funcIndicator f) = _
  clear hP_deg hP_eq hQ_eq Q
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, Pi.add_apply, ihp, ihq]
  | mul_X p i ih => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Pi.mul_apply, ih]

/-- For a unit initial state, every measurement probability of `runValue` lies in `[0, 1]`. -/
theorem measureProb_runValue_mem_Icc {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S : Finset (ι × V × W)) (f : ι → α) :
    measureProb (runValue step U ψ₀ f T) S ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨measureProb_nonneg _ S, ?_⟩
  have h := measureProb_le_measureProb_univ (runValue step U ψ₀ f T) S
  rw [measureProb_univ, norm_runValue, hψ₀, one_pow] at h
  exact h

end ValuePolynomialMethod

/-! ### `r`-to-`1` functions and permutation-extension counting -/

section RToOneAndPerms

/-- A function `f : ι → α` is **`r`-to-`1`** when every nonempty fiber of `f` has cardinality
exactly `r`. -/
@[expose] def IsRToOne {ι α : Type*} [Fintype ι] [DecidableEq α] (r : ℕ) (f : ι → α) : Prop :=
  ∀ a : α, #{i : ι | f i = a} = 0 ∨ #{i : ι | f i = a} = r

/-- A function is `1`-to-`1` iff it is injective. -/
theorem isRToOne_one_iff_injective {ι α : Type*} [Fintype ι] [DecidableEq α] (f : ι → α) :
    IsRToOne 1 f ↔ Function.Injective f := by
  constructor
  · intro hr i j hij
    have hpos : 0 < #{k : ι | f k = f i} := card_pos.mpr ⟨i, by simp⟩
    have h1 : #{k : ι | f k = f i} = 1 := (hr (f i)).resolve_left hpos.ne'
    have hi : i ∈ ({k : ι | f k = f i} : Finset ι) := by simp
    have hj : j ∈ ({k : ι | f k = f i} : Finset ι) := by simp [hij]
    exact Finset.card_le_one.mp h1.le i hi j hj
  · intro hinj a
    by_cases h : ∃ i, f i = a
    · right
      obtain ⟨i, rfl⟩ := h
      have hset : ({k : ι | f k = f i} : Finset ι) = {i} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hk => hinj hk, fun hk => hk ▸ rfl⟩
      rw [hset, card_singleton]
    · left
      push Not at h
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => h i)

/-- Being `r`-to-`1` is invariant under pre- and post-composition by permutations. -/
theorem IsRToOne.comp_perm {ι α : Type*} [Fintype ι] [DecidableEq α] {r : ℕ} {f : ι → α}
    (hf : IsRToOne r f) (π : Equiv.Perm ι) (τ : Equiv.Perm α) :
    IsRToOne r (fun i => τ (f (π i))) := by
  intro a
  have hcard : #{i : ι | τ (f (π i)) = a} = #{j : ι | f j = τ.symm a} := by
    refine Finset.card_bij (fun i _ => π i)
      (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact (Equiv.eq_symm_apply τ).mpr hi)
      (fun _ _ _ _ h => π.injective h)
      (fun j hj => ⟨π.symm j, by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        rw [Equiv.apply_symm_apply, (Equiv.eq_symm_apply τ).mp hj],
        Equiv.apply_symm_apply π j⟩)
  rw [hcard]
  exact hf (τ.symm a)

/-- The number of permutations of a finite type `α` agreeing with a given injection `φ : s ↪ α` on
a subset `s : Finset α` is `(|α| - #s)!`. -/
private theorem card_perm_agreeOn {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (φ : s ↪ α) :
    #{σ : Equiv.Perm α | ∀ x : s, σ x.1 = φ x} = (Fintype.card α - #s).factorial := by
  classical
  set t : Finset α := univ.image φ
  have hcard_t : #t = #s := by
    rw [card_image_of_injective _ φ.injective, card_univ, Fintype.card_coe]
  have hcard_compl : Fintype.card {a : α // a ∉ s} = Fintype.card {a : α // a ∉ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hcard_t]
  let eS : {a : α // a ∈ s} ≃ {a : α // a ∈ t} :=
    { toFun := fun x => ⟨φ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩
      invFun := fun y => Classical.choose (mem_image.mp y.2)
      left_inv := fun x => by
        have hspec := Classical.choose_spec
          (mem_image.mp (mem_image.mpr ⟨x, mem_univ x, rfl⟩ : φ x ∈ t))
        exact φ.injective hspec.2
      right_inv := fun y => Subtype.ext (Classical.choose_spec (mem_image.mp y.2)).2 }
  let eC : {a : α // a ∉ s} ≃ {a : α // a ∉ t} := Fintype.equivOfCardEq hcard_compl
  let σ₀ : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ t)))
  have hσ₀ : ∀ x : s, σ₀ x.1 = φ x := fun x => by
    simp only [σ₀, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos x.2,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  have hbij : #{σ : Equiv.Perm α | ∀ x : s, σ x.1 = φ x} =
      Fintype.card (Equiv.Perm {a : α // a ∉ s}) := by
    rw [← card_univ]
    refine Finset.card_bij
      (fun σ hσ => Equiv.Perm.subtypePerm (σ₀⁻¹ * σ) fun a => by
        have hfix : ∀ x : s, (σ₀⁻¹ * σ) x.1 = x.1 := fun x => by
          rw [Equiv.Perm.mul_apply, (mem_filter.mp hσ).2 x, ← hσ₀ x,
            Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        constructor
        · intro hnot ha
          exact hnot (by rw [hfix ⟨a, ha⟩]; exact ha)
        · intro ha hmem
          exact ha (by
            have h1 := (σ₀⁻¹ * σ).injective (hfix ⟨(σ₀⁻¹ * σ) a, hmem⟩).symm
            rw [h1]
            exact hmem))
      (fun _ _ => mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
        have h1 : ∀ a : α, (σ₀⁻¹ * σ₁) a = (σ₀⁻¹ * σ₂) a := fun a => by
          by_cases ha : a ∈ s
          · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              (mem_filter.mp hσ₁).2 ⟨a, ha⟩, (mem_filter.mp hσ₂).2 ⟨a, ha⟩]
          · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨a, ha⟩)
        exact mul_left_cancel (Equiv.Perm.ext h1))
      (fun ρ _ => ⟨σ₀ * Equiv.Perm.ofSubtype ρ, by
        refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem ρ (by simp [x.2]),
          hσ₀ x], by
        ext ⟨a, ha⟩
        simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply, Equiv.Perm.ofSubtype_apply_of_mem ρ ha]⟩)
  rw [hbij, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe]

end RToOneAndPerms

/-! ### Kernel symmetrization and degree-preserving range extension -/

section RangeExtension

/-- A set of `(input, output)` pairs `S` is **functional** if no input coordinate appears with two
different output values. -/
private def IsFunctional {ι α : Type*} (S : Finset (ι × α)) : Prop :=
  ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁.2 = p₂.2

/-- If `S` is not functional, its monomial vanishes on the indicator of every function. -/
private theorem monomial_funcIndicator_eq_zero_of_not_functional {ι α : Type*} [DecidableEq α]
    {S : Finset (ι × α)} (hS : ¬ IsFunctional S) (f : ι → α) :
    monomial ℝ S (funcIndicator f) = 0 := by
  rw [IsFunctional] at hS
  push Not at hS
  obtain ⟨p₁, hp₁, p₂, hp₂, h1, h2⟩ := hS
  rw [monomial_apply]
  split_ifs with hall
  · exfalso
    have he1 : f p₁.1 = p₁.2 := of_decide_eq_true (hall p₁ hp₁)
    have he2 : f p₂.1 = p₂.2 := of_decide_eq_true (hall p₂ hp₂)
    exact h2 (by rw [← he1, h1, he2])
  · rfl

/-- Given a functional finset `S : Finset (ι × α)` and `i ∈ S.image Prod.fst`, extract the unique
value `a` such that `(i, a) ∈ S`. -/
private noncomputable def functionalVal {ι α : Type*} [DecidableEq ι] (S : Finset (ι × α))
    (i : {i : ι // i ∈ S.image Prod.fst}) : α :=
  (Classical.choose (mem_image.mp i.2)).2

private theorem functionalVal_mem {ι α : Type*} [DecidableEq ι] (S : Finset (ι × α))
    (i : {i : ι // i ∈ S.image Prod.fst}) : (i.1, functionalVal S i) ∈ S := by
  have hspec := Classical.choose_spec (mem_image.mp i.2)
  have hpair :
      (i.1, (Classical.choose (mem_image.mp i.2)).2) = Classical.choose (mem_image.mp i.2) :=
    Prod.ext hspec.2.symm rfl
  rw [functionalVal, hpair]
  exact hspec.1

private theorem monomial_funcIndicator_eq_iff_functional {ι α : Type*} [DecidableEq ι]
    [DecidableEq α] {S : Finset (ι × α)} (hS : IsFunctional S) (f : ι → α) :
    monomial ℝ S (funcIndicator f) =
      if ∀ i : {i : ι // i ∈ S.image Prod.fst}, f i.1 = functionalVal S i then 1 else 0 := by
  rw [monomial_apply]
  refine if_congr ⟨fun hall i => ?_, fun hall p hp => ?_⟩ rfl rfl
  · exact of_decide_eq_true (hall (i.1, functionalVal S i) (functionalVal_mem S i))
  · have hi : p.1 ∈ S.image Prod.fst := mem_image.mpr ⟨p, hp, rfl⟩
    have hval : p.2 = functionalVal S ⟨p.1, hi⟩ :=
      hS p hp (p.1, functionalVal S ⟨p.1, hi⟩) (functionalVal_mem S ⟨p.1, hi⟩) rfl
    rw [funcIndicator, decide_eq_true_iff, hval]
    exact hall ⟨p.1, hi⟩

private theorem card_image_fst_of_functional {ι α : Type*} [DecidableEq ι] {S : Finset (ι × α)}
    (hS : IsFunctional S) : #(S.image Prod.fst) = #S :=
  card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h1 => Prod.ext h1 (hS p₁ hp₁ p₂ hp₂ h1)

/-- Kernel-pattern polynomial on `Fin n × Fin M'` associated with a partial function `h : I → Fin M`
with image `A = univ.image h`. -/
private noncomputable def kernelPatternPoly {n M : ℕ} (M' : ℕ) (I : Finset (Fin n))
    (h : I → Fin M) : (Fin n × Fin M' → Bool) → ℝ :=
  fun x => ∑ ψ : (univ.image h) ↪ Fin M', ∑ φ : I ↪ Fin n,
    ∏ i : I, bitVal ℝ (x (φ i, ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩))

private theorem kernelPatternPoly_mem_lowDegree {n M : ℕ} (M' : ℕ) (I : Finset (Fin n))
    (h : I → Fin M) :
    kernelPatternPoly M' I h ∈ lowDegree ℝ (Fin n × Fin M') #I := by
  have hfun : kernelPatternPoly M' I h =
      ∑ ψ : (univ.image h) ↪ Fin M', ∑ φ : I ↪ Fin n,
        ∏ i : I, fun x => bitVal ℝ (x (φ i, ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩)) := by
    funext x
    simp only [kernelPatternPoly, Finset.sum_apply, Finset.prod_apply]
  rw [hfun]
  refine sum_mem_lowDegree _ fun ψ _ => sum_mem_lowDegree _ fun φ _ => ?_
  have hprod := prod_mem_lowDegree (R := ℝ) (ι := Fin n × Fin M') (a := 1) (univ : Finset I)
    (f := fun i x => bitVal ℝ (x (φ i, ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩)))
    fun i _ => bitVal_mem_lowDegree _
  simpa only [card_univ, Fintype.card_coe, mul_one] using hprod

/-- Evaluating `kernelPatternPoly M' I h` on `funcIndicator f` counts kernel-preserving embeddings
`φ : I ↪ Fin n` regardless of `M'`. -/
private theorem kernelPatternPoly_funcIndicator {n M M' : ℕ} (I : Finset (Fin n)) (h : I → Fin M)
    (f : Fin n → Fin M') :
    kernelPatternPoly M' I h (funcIndicator f) =
      (#(univ.filter fun φ : I ↪ Fin n => ∀ i j : I, f (φ i) = f (φ j) ↔ h i = h j) : ℝ) := by
  classical
  rw [kernelPatternPoly, Finset.sum_comm, natCast_card_filter]
  refine sum_congr rfl fun φ _ => ?_
  have hprod_eq (ψ : (univ.image h) ↪ Fin M') :
      (∏ i : I, bitVal ℝ (funcIndicator f (φ i, ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩))) =
        if ∀ i : I, f (φ i) = ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩ then 1 else 0 := by
    split_ifs with hall
    · exact Finset.prod_eq_one fun i _ => by
        simp only [funcIndicator_apply, hall i, decide_true, bitVal_true]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Finset.prod_eq_zero (mem_univ i) (by
        simp only [funcIndicator_apply, decide_eq_false hi, bitVal_false])
  simp_rw [hprod_eq]
  split_ifs with hker
  · let ψ₀ : (univ.image h) ↪ Fin M' :=
      { toFun := fun a => f (φ (Classical.choose (mem_image.mp a.2)))
        inj' := fun a₁ a₂ heq => by
          have h1 := (Classical.choose_spec (mem_image.mp a₁.2)).2
          have h2 := (Classical.choose_spec (mem_image.mp a₂.2)).2
          exact Subtype.ext (by rw [← h1, ← h2]; exact (hker _ _).mp heq) }
    have hψ₀ : ∀ i : I, f (φ i) = ψ₀ ⟨h i, mem_image_of_mem h (mem_univ i)⟩ := fun i => by
      have hspec := (Classical.choose_spec (mem_image.mp (mem_image_of_mem h (mem_univ i)))).2
      exact (hker i _).mpr hspec.symm
    rw [Finset.sum_eq_single ψ₀]
    · simp only [hψ₀, implies_true, ↓reduceIte]
    · intro ψ _ hne
      split_ifs with hall
      · exfalso
        exact hne (Function.Embedding.ext fun a => by
          obtain ⟨i, -, hi⟩ := mem_image.mp a.2
          have ha : a = ⟨h i, mem_image_of_mem h (mem_univ i)⟩ := Subtype.ext hi.symm
          rw [ha, ← hall i, hψ₀ i])
      · rfl
    · intro hmem; exact absurd (mem_univ _) hmem
  · refine Finset.sum_eq_zero fun ψ _ => ?_
    split_ifs with hall
    · exfalso
      exact hker fun i j => by
        rw [hall i, hall j]
        exact ⟨fun heq => congrArg Subtype.val (ψ.injective heq),
          fun heq => by congr 1; exact Subtype.ext heq⟩
    · rfl

/-- **Orbit average of a functional monomial**: averaging `monomial ℝ S (funcIndicator (τ ∘ g ∘ π))`
over `π ∈ S_n` and `τ ∈ S_M` equals `((M - #A)! (n - #I)! / (M! n!))` times the number of
kernel-preserving embeddings `φ : I ↪ Fin n`. -/
private theorem expect_perm_monomial_functional {n M : ℕ} {S : Finset (Fin n × Fin M)}
    (hS : IsFunctional S) (g : Fin n → Fin M) :
    (𝔼 π : Equiv.Perm (Fin n), 𝔼 τ : Equiv.Perm (Fin M),
      monomial ℝ S (funcIndicator (fun i => τ (g (π i))))) =
      (((M - #(univ.image (functionalVal S))).factorial * (n - #(S.image Prod.fst)).factorial : ℝ) /
        (M.factorial * n.factorial)) *
        (#(univ.filter fun φ : (S.image Prod.fst) ↪ Fin n =>
          ∀ i j : S.image Prod.fst,
            g (φ i) = g (φ j) ↔ functionalVal S i = functionalVal S j) : ℝ) := by
  classical
  set I := S.image Prod.fst
  set h := functionalVal S
  set A := univ.image h
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_perm, Fintype.card_fin]
  have hinner (π : Equiv.Perm (Fin n)) :
      (∑ τ : Equiv.Perm (Fin M), monomial ℝ S (funcIndicator (fun i => τ (g (π i))))) =
        if ∀ i j : I, g (π i.1) = g (π j.1) ↔ h i = h j then
          ((M - #A).factorial : ℝ)
        else 0 := by
    simp_rw [monomial_funcIndicator_eq_iff_functional hS]
    rw [← natCast_card_filter]
    split_ifs with hker
    · let ψ : A ↪ Fin M :=
        { toFun := fun a => g (π (Classical.choose (mem_image.mp a.2)).1)
          inj' := fun a₁ a₂ heq => by
            have h1 := (Classical.choose_spec (mem_image.mp a₁.2)).2
            have h2 := (Classical.choose_spec (mem_image.mp a₂.2)).2
            exact Subtype.ext (by rw [← h1, ← h2]; exact (hker _ _).mp heq) }
      have hψ (i : I) : g (π i.1) = ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩ := by
        have hspec := (Classical.choose_spec (mem_image.mp (mem_image_of_mem h (mem_univ i)))).2
        exact (hker i _).mpr hspec.symm
      have hcard : #{τ : Equiv.Perm (Fin M) | ∀ i : I, τ (g (π i.1)) = h i} =
          #{ρ : Equiv.Perm (Fin M) | ∀ a : A, ρ a.1 = ψ a} := by
        refine Finset.card_bij (fun τ _ => τ⁻¹)
          (fun τ hτ => mem_filter.mpr ⟨mem_univ _, fun a => by
            obtain ⟨i, -, hi⟩ := mem_image.mp a.2
            have ha : a = ⟨h i, mem_image_of_mem h (mem_univ i)⟩ := Subtype.ext hi.symm
            rw [ha, ← hψ i]
            exact (Equiv.symm_apply_eq τ).mpr ((mem_filter.mp hτ).2 i).symm⟩)
          (fun _ _ _ _ heq => inv_injective heq)
          (fun ρ hρ => ⟨ρ⁻¹, mem_filter.mpr ⟨mem_univ _, fun i => by
            rw [hψ i, ← (mem_filter.mp hρ).2 ⟨h i, mem_image_of_mem h (mem_univ i)⟩,
              Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩, inv_inv ρ⟩)
      rw [hcard, card_perm_agreeOn A ψ, Fintype.card_fin]
    · have hempty :
          (univ.filter fun τ : Equiv.Perm (Fin M) => ∀ i : I, τ (g (π i.1)) = h i) = ∅ := by
        refine filter_eq_empty_iff.mpr fun τ _ hall => hker fun i j => ?_
        rw [← hall i, ← hall j]
        exact ⟨fun heq => by rw [heq], fun heq => τ.injective heq⟩
      rw [hempty, card_empty, Nat.cast_zero]
  simp_rw [hinner]
  rw [← Finset.sum_div, div_div]
  have hsum_pi :
      (∑ π : Equiv.Perm (Fin n),
        if ∀ i j : I, g (π i.1) = g (π j.1) ↔ h i = h j then ((M - #A).factorial : ℝ) else 0) =
      ((M - #A).factorial : ℝ) * ((n - #I).factorial : ℝ) *
        (#(univ.filter fun φ : I ↪ Fin n => ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
    congr 1
    let restrict : Equiv.Perm (Fin n) → (I ↪ Fin n) :=
      fun π => ⟨fun i => π i.1, fun i j heq => Subtype.ext (π.injective heq)⟩
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (s := univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ i j : I, g (π i.1) = g (π j.1) ↔ h i = h j)
      (t := univ.filter fun φ : I ↪ Fin n => ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j)
      (f := restrict)
      (fun π hπ => mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hπ)).2⟩))
    have hconst : ∀ φ ∈ (univ.filter fun φ : I ↪ Fin n =>
        ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j),
        #((univ.filter fun π : Equiv.Perm (Fin n) =>
            ∀ i j : I, g (π i.1) = g (π j.1) ↔ h i = h j).filter fun π => restrict π = φ) =
          (n - #I).factorial := fun φ hφ => by
      have hfeq : ((univ.filter fun π : Equiv.Perm (Fin n) =>
            ∀ i j : I, g (π i.1) = g (π j.1) ↔ h i = h j).filter fun π => restrict π = φ) =
          univ.filter fun π : Equiv.Perm (Fin n) => ∀ i : I, π i.1 = φ i := by
        ext π
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro ⟨_, hres⟩ i
          exact congrArg (fun e : I ↪ Fin n => e i) hres
        · intro hall
          refine ⟨fun i j => by rw [hall i, hall j]; exact (mem_filter.mp hφ).2 i j, ?_⟩
          exact Function.Embedding.ext fun i => hall i
      rw [hfeq, card_perm_agreeOn I φ, Fintype.card_fin]
    rw [hfiber, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
  rw [hsum_pi]
  ring

/-- For `n ≤ M`, every function `f : Fin n → Fin M'` admits a function `g : Fin n → Fin M` with
the exact same kernel equivalence relation `g i = g j ↔ f i = f j`. -/
theorem exists_sameKernel_fin {n M M' : ℕ} (hnM : n ≤ M) (f : Fin n → Fin M') :
    ∃ g : Fin n → Fin M, ∀ i j : Fin n, g i = g j ↔ f i = f j := by
  set img := univ.image f
  have hcard : #img ≤ M := (card_image_le.trans (by simp)).trans hnM
  let e : img ≃ Fin #img := img.equivFin
  refine ⟨fun i => Fin.castLE hcard (e ⟨f i, mem_image_of_mem f (mem_univ i)⟩), fun i j => ?_⟩
  constructor
  · intro heq
    have h1 := Fin.castLE_injective hcard heq
    have h2 := e.injective h1
    exact congrArg Subtype.val h2
  · intro heq
    exact congrArg (fun x => Fin.castLE hcard (e x)) (Subtype.ext heq)

/-- **Degree-preserving range extension via permutation symmetrization**: every real multilinear
function `P ∈ lowDegree ℝ (Fin n × Fin M) D` induces a real multilinear function
`P_ext ∈ lowDegree ℝ (Fin n × Fin M') D` of the same degree bound such that for any
`f : Fin n → Fin M'` and any `g : Fin n → Fin M` with the same kernel, `P_ext (funcIndicator f)`
equals the uniform `(S_n × S_M)`-orbit average of `P` at `g`. -/
theorem exists_rangeExtension_mem_lowDegree {n M M' D : ℕ} {P : (Fin n × Fin M → Bool) → ℝ}
    (hP : P ∈ lowDegree ℝ (Fin n × Fin M) D) :
    ∃ P_ext ∈ lowDegree ℝ (Fin n × Fin M') D,
      ∀ (f : Fin n → Fin M') (g : Fin n → Fin M), (∀ i j, g i = g j ↔ f i = f j) →
        P_ext (funcIndicator f) =
          𝔼 π : Equiv.Perm (Fin n), 𝔼 τ : Equiv.Perm (Fin M),
            P (funcIndicator (fun i => τ (g (π i)))) := by
  classical
  induction hP using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨S, hS_card, rfl⟩ := hq
    by_cases hfunc : IsFunctional S
    · set I := S.image Prod.fst
      set h := functionalVal S
      set A := univ.image h
      set c : ℝ :=
        ((M - #A).factorial * (n - #I).factorial : ℝ) / (M.factorial * n.factorial)
      refine ⟨c • kernelPatternPoly M' I h, ?_, fun f g hker => ?_⟩
      · refine Submodule.smul_mem _ c (lowDegree_mono ?_ (kernelPatternPoly_mem_lowDegree M' I h))
        rwa [card_image_fst_of_functional hfunc]
      · simp only [Pi.smul_apply, smul_eq_mul, kernelPatternPoly_funcIndicator]
        rw [expect_perm_monomial_functional hfunc g]
        congr 1
        congr 1
        refine congrArg Finset.card (Finset.filter_congr fun φ _ => ?_)
        exact forall₂_congr fun i j => by rw [hker (φ i) (φ j)]
    · refine ⟨0, Submodule.zero_mem _, fun f g _ => ?_⟩
      simp only [Pi.zero_apply]
      have hz : ∀ (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin M)),
          monomial ℝ S (funcIndicator (fun i => τ (g (π i)))) = 0 := fun π τ =>
        monomial_funcIndicator_eq_zero_of_not_functional hfunc _
      simp_rw [hz, expect_const_zero]
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun _ _ _ => by simp⟩
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁_mem, hQ₁_eq⟩ := ih₁
    obtain ⟨Q₂, hQ₂_mem, hQ₂_eq⟩ := ih₂
    refine ⟨Q₁ + Q₂, Submodule.add_mem _ hQ₁_mem hQ₂_mem, fun f g hker => ?_⟩
    simp only [Pi.add_apply, hQ₁_eq f g hker, hQ₂_eq f g hker, ← expect_add_distrib]
  | smul r q _ ih =>
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := ih
    refine ⟨r • Q, Submodule.smul_mem _ r hQ_mem, fun f g hker => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hQ_eq f g hker, mul_expect]

end RangeExtension

/-! ### Two-block template and trivariate polynomial symmetrization -/

section TwoBlockSymmetrization

/-- Canonical two-block function `Fin N → Fin M` partitioning `Fin N` into `m / a` fibers of size
`a` followed by `(N - m) / b` fibers of size `b`, valid whenever `N ≤ M`, `m ≤ N`, `a ∣ m`, and
`b ∣ (N - m)`. -/
@[expose] def twoBlockTemplate (N M m a b : ℕ) (hNM : N ≤ M) (hm : m ≤ N)
    (ham : a ∣ m) (hbm : b ∣ (N - m)) (i : Fin N) : Fin M :=
  if h : i.1 < m then
    ⟨i.1 / a, by
      have h1 : i.1 / a < m / a := by
        by_contra hge
        have hle : m / a ≤ i.1 / a := not_lt.mp hge
        have : m ≤ i.1 := by
          calc m = a * (m / a) := (Nat.mul_div_cancel' ham).symm
            _ ≤ a * (i.1 / a) := Nat.mul_le_mul_left a hle
            _ ≤ i.1 := Nat.mul_div_le i.1 a
        omega
      have h2 : m / a ≤ m := Nat.div_le_self m a
      omega⟩
  else
    ⟨m / a + (i.1 - m) / b, by
      have h1 : (i.1 - m) / b < (N - m) / b := by
        by_contra hge
        have hle : (N - m) / b ≤ (i.1 - m) / b := not_lt.mp hge
        have : N - m ≤ i.1 - m := by
          calc N - m = b * ((N - m) / b) := (Nat.mul_div_cancel' hbm).symm
            _ ≤ b * ((i.1 - m) / b) := Nat.mul_le_mul_left b hle
            _ ≤ i.1 - m := Nat.mul_div_le (i.1 - m) b
        omega
      have h2 : m / a ≤ m := Nat.div_le_self m a
      have h3 : (N - m) / b ≤ N - m := Nat.div_le_self (N - m) b
      omega⟩

/-- Uniform `(S_N × S_M)`-orbit average of `P` on `twoBlockTemplate N M m a b`. -/
@[expose] noncomputable def twoBlockAvg {N M : ℕ} (P : (Fin N × Fin M → Bool) → ℝ)
    (m a b : ℕ) (hNM : N ≤ M) (hm : m ≤ N) (ham : a ∣ m) (hbm : b ∣ (N - m)) : ℝ :=
  𝔼 π : Equiv.Perm (Fin N), 𝔼 τ : Equiv.Perm (Fin M),
    P (funcIndicator (fun i => τ (twoBlockTemplate N M m a b hNM hm ham hbm (π i))))

/-- Exact fiber cardinalities of `twoBlockTemplate`. -/
private theorem card_fiber_twoBlockTemplate {N M m a b : ℕ} (hNM : N ≤ M) (hm : m ≤ N)
    (ha : 0 < a) (hb : 0 < b) (ham : a ∣ m) (hbm : b ∣ (N - m)) (y : Fin M) :
    #{i : Fin N | twoBlockTemplate N M m a b hNM hm ham hbm i = y} =
      if y.1 < m / a then a
      else if y.1 < m / a + (N - m) / b then b
      else 0 := by
  have hma : a * (m / a) = m := Nat.mul_div_cancel' ham
  have hmb : b * ((N - m) / b) = N - m := Nat.mul_div_cancel' hbm
  split_ifs with hy1 hy2
  · have hbij : #{i : Fin N | twoBlockTemplate N M m a b hNM hm ham hbm i = y} =
        Fintype.card (Fin a) := by
      rw [← card_univ]
      refine Finset.card_bij
        (fun i _ => ⟨i.1 % a, Nat.mod_lt i.1 ha⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 := (mem_filter.mp hi₁).2
          have h2 := (mem_filter.mp hi₂).2
          have hlt1 : i₁.1 < m := by
            by_contra hge
            simp only [twoBlockTemplate, hge, ↓reduceDIte, Fin.ext_iff] at h1
            have : m / a ≤ y.1 := h1 ▸ Nat.le_add_right _ _
            omega
          have hlt2 : i₂.1 < m := by
            by_contra hge
            simp only [twoBlockTemplate, hge, ↓reduceDIte, Fin.ext_iff] at h2
            have : m / a ≤ y.1 := h2 ▸ Nat.le_add_right _ _
            omega
          simp only [twoBlockTemplate, hlt1, ↓reduceDIte, Fin.ext_iff] at h1
          simp only [twoBlockTemplate, hlt2, ↓reduceDIte, Fin.ext_iff] at h2
          have hdiv : i₁.1 / a = i₂.1 / a := h1.trans h2.symm
          have hmod : i₁.1 % a = i₂.1 % a := congrArg Fin.val heq
          exact Fin.ext (by
            rw [← Nat.div_add_mod i₁.1 a, ← Nat.div_add_mod i₂.1 a, hdiv, hmod]))
        (fun r _ => by
          have hlt : a * y.1 + r.1 < m := by
            have hy_le : y.1 + 1 ≤ m / a := hy1
            nlinarith [r.2]
          refine ⟨⟨a * y.1 + r.1, by omega⟩, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simp only [twoBlockTemplate, hlt, ↓reduceDIte]
            refine Fin.ext ?_
            change (a * y.1 + r.1) / a = y.1
            rw [Nat.mul_add_div ha, Nat.div_eq_of_lt r.2, add_zero]
          · refine Fin.ext ?_
            change (a * y.1 + r.1) % a = r.1
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
    rw [hbij, Fintype.card_fin]
  · have hbij : #{i : Fin N | twoBlockTemplate N M m a b hNM hm ham hbm i = y} =
        Fintype.card (Fin b) := by
      rw [← card_univ]
      refine Finset.card_bij
        (fun i _ => ⟨(i.1 - m) % b, Nat.mod_lt _ hb⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 := (mem_filter.mp hi₁).2
          have h2 := (mem_filter.mp hi₂).2
          have hge1 : ¬ i₁.1 < m := by
            intro hlt
            simp only [twoBlockTemplate, hlt, ↓reduceDIte, Fin.ext_iff] at h1
            have : i₁.1 / a < m / a := by
              by_contra hc; have := Nat.mul_div_le i₁.1 a; nlinarith
            omega
          have hge2 : ¬ i₂.1 < m := by
            intro hlt
            simp only [twoBlockTemplate, hlt, ↓reduceDIte, Fin.ext_iff] at h2
            have : i₂.1 / a < m / a := by
              by_contra hc; have := Nat.mul_div_le i₂.1 a; nlinarith
            omega
          simp only [twoBlockTemplate, hge1, ↓reduceDIte, Fin.ext_iff] at h1
          simp only [twoBlockTemplate, hge2, ↓reduceDIte, Fin.ext_iff] at h2
          have hdiv : (i₁.1 - m) / b = (i₂.1 - m) / b := by omega
          have hmod : (i₁.1 - m) % b = (i₂.1 - m) % b := congrArg Fin.val heq
          have hsub_eq : i₁.1 - m = i₂.1 - m := by
            rw [← Nat.div_add_mod (i₁.1 - m) b, ← Nat.div_add_mod (i₂.1 - m) b, hdiv, hmod]
          exact Fin.ext (by omega))
        (fun r _ => by
          have hsub_lt : b * (y.1 - m / a) + r.1 < N - m := by
            have hy_le : (y.1 - m / a) + 1 ≤ (N - m) / b := by omega
            nlinarith [r.2]
          have hge : ¬ (m + (b * (y.1 - m / a) + r.1) < m) := by omega
          refine ⟨⟨m + (b * (y.1 - m / a) + r.1), by omega⟩, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            simp only [twoBlockTemplate, hge, ↓reduceDIte]
            refine Fin.ext ?_
            change m / a + (m + (b * (y.1 - m / a) + r.1) - m) / b = y.1
            rw [Nat.add_sub_cancel_left, Nat.mul_add_div hb, Nat.div_eq_of_lt r.2, add_zero]
            omega
          · refine Fin.ext ?_
            change (m + (b * (y.1 - m / a) + r.1) - m) % b = r.1
            rw [Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
    rw [hbij, Fintype.card_fin]
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ heq => ?_)
    by_cases hlt : i.1 < m
    · simp only [twoBlockTemplate, hlt, ↓reduceDIte, Fin.ext_iff] at heq
      have : i.1 / a < m / a := by
        by_contra hc; have := Nat.mul_div_le i.1 a; nlinarith
      omega
    · simp only [twoBlockTemplate, hlt, ↓reduceDIte, Fin.ext_iff] at heq
      have : (i.1 - m) / b < (N - m) / b := by
        by_contra hc
        have h1 : (N - m) / b ≤ (i.1 - m) / b := not_lt.mp hc
        have h2 : b * ((i.1 - m) / b) ≤ i.1 - m := Nat.mul_div_le (i.1 - m) b
        have h3 : N - m ≤ i.1 - m := by nlinarith
        omega
      omega

/-- When `a = b = 1`, `twoBlockTemplate` is injective (`1`-to-`1`). -/
theorem twoBlockTemplate_injective_one_one {N M m : ℕ} (hNM : N ≤ M) (hm : m ≤ N) :
    Function.Injective
      (twoBlockTemplate N M m 1 1 hNM hm (one_dvd m) (one_dvd (N - m))) := by
  rw [← isRToOne_one_iff_injective]
  intro y
  rw [card_fiber_twoBlockTemplate hNM hm Nat.one_pos Nat.one_pos]
  split_ifs <;> simp

/-- When `a = b = r`, `twoBlockTemplate` is `r`-to-`1`. -/
theorem twoBlockTemplate_isRToOne_same {N M m r : ℕ} (hNM : N ≤ M) (hm : m ≤ N) (hr : 0 < r)
    (hrm : r ∣ m) (hrsub : r ∣ (N - m)) :
    IsRToOne r (twoBlockTemplate N M m r r hNM hm hrm hrsub) := by
  intro y
  rw [card_fiber_twoBlockTemplate hNM hm hr hr]
  split_ifs <;> simp

/-- Counting kernel-preserving embeddings into `twoBlockTemplate N M m a b` by splitting `A` into
values mapping to the `a`-block region vs the `b`-block region. -/
private theorem card_kernelCompat_twoBlockTemplate {N M m a b : ℕ} (hNM : N ≤ M) (hm : m ≤ N)
    (ha : 0 < a) (hb : 0 < b) (ham : a ∣ m) (hbm : b ∣ (N - m))
    (I : Finset (Fin N)) (h : I → Fin M) :
    #(univ.filter fun φ : I ↪ Fin N =>
        ∀ i j : I,
          twoBlockTemplate N M m a b hNM hm ham hbm (φ i) =
            twoBlockTemplate N M m a b hNM hm ham hbm (φ j) ↔ h i = h j) =
      ∑ A₁ ∈ (univ.image h).powerset,
        (m / a).descFactorial #A₁ * (∏ y ∈ A₁, a.descFactorial #{i : I | h i = y}) *
        ((N - m) / b).descFactorial #((univ.image h) \ A₁) *
        (∏ y ∈ (univ.image h) \ A₁, b.descFactorial #{i : I | h i = y}) := by
  classical
  set g := twoBlockTemplate N M m a b hNM hm ham hbm
  set A := univ.image h
  set U : Finset (Fin M) := univ.filter fun y => y.1 < m / a + (N - m) / b
  set U₁ : Finset (Fin M) := univ.filter fun y => y.1 < m / a
  set U₂ : Finset (Fin M) := univ.filter fun y => m / a ≤ y.1 ∧ y.1 < m / a + (N - m) / b
  have hcard_U₁ : #U₁ = m / a := by
    have hma_le : m / a ≤ M := (Nat.div_le_self m a).trans (hm.trans hNM)
    rw [← Fintype.card_fin (m / a), ← card_univ]
    refine Finset.card_bij (fun y hy => (⟨y.1, (mem_filter.mp hy).2⟩ : Fin (m / a)))
      (fun _ _ => mem_univ _)
      (fun y₁ _ y₂ _ heq => Fin.ext (congrArg (Fin.val : Fin (m / a) → ℕ) heq))
      (fun k _ => ⟨⟨k.1, lt_of_lt_of_le k.2 hma_le⟩,
        mem_filter.mpr ⟨mem_univ _, k.2⟩, Fin.ext rfl⟩)
  have hcard_U₂ : #U₂ = (N - m) / b := by
    have hsum_le : m / a + (N - m) / b ≤ M := by
      have := Nat.div_le_self m a
      have := Nat.div_le_self (N - m) b
      omega
    rw [← Fintype.card_fin ((N - m) / b), ← card_univ]
    refine Finset.card_bij
      (fun y hy => (⟨y.1 - m / a, by have := (mem_filter.mp hy).2; omega⟩ : Fin ((N - m) / b)))
      (fun _ _ => mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => Fin.ext (by
        have h1 := (mem_filter.mp hy₁).2
        have h2 := (mem_filter.mp hy₂).2
        have hv : y₁.1 - m / a = y₂.1 - m / a := congrArg (Fin.val : Fin ((N - m) / b) → ℕ) heq
        omega))
      (fun k _ => ⟨⟨m / a + k.1, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, by
          change m / a ≤ m / a + k.1 ∧ m / a + k.1 < m / a + (N - m) / b; omega⟩,
        Fin.ext (by change m / a + k.1 - m / a = k.1; omega)⟩)
  have hg_mem_U (x : Fin N) : g x ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hpos : 0 < #{i : Fin N | g i = g x} := card_pos.mpr ⟨x, by simp⟩
    rw [card_fiber_twoBlockTemplate hNM hm ha hb] at hpos
    by_contra hge
    have h1 : ¬ (g x).1 < m / a := by omega
    simp only [h1, hge, ↓reduceIte] at hpos
    omega
  let toPsi : {φ : I ↪ Fin N // ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j} → (A ↪ U) :=
    fun ⟨φ, hφ⟩ =>
      { toFun := fun y => ⟨g (φ (Classical.choose (mem_image.mp y.2))), hg_mem_U _⟩
        inj' := fun y₁ y₂ heq => by
          have h1 := (Classical.choose_spec (mem_image.mp y₁.2)).2
          have h2 := (Classical.choose_spec (mem_image.mp y₂.2)).2
          exact Subtype.ext (by rw [← h1, ← h2]; exact (hφ _ _).mp (congrArg Subtype.val heq)) }
  have hstep1 :
      #(univ.filter fun φ : I ↪ Fin N => ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j) =
        ∑ ψ : A ↪ U,
          ∏ y : A, (#{x : Fin N | g x = (ψ y).1}).descFactorial #{i : I | h i = y.1} := by
    have hcard_sub :
        #(univ.filter fun φ : I ↪ Fin N => ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j) =
          Fintype.card {φ : I ↪ Fin N // ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j} :=
      (Fintype.card_subtype _).symm
    rw [hcard_sub, ← card_univ, Finset.card_eq_sum_card_fiberwise (t := univ) (f := toPsi)
      (fun _ _ => mem_coe.mpr (mem_univ _))]
    refine sum_congr rfl fun ψ _ => ?_
    have hfib_eq :
        #(univ.filter fun φ : {φ : I ↪ Fin N // ∀ i j : I, g (φ i) = g (φ j) ↔ h i = h j} =>
            toPsi φ = ψ) =
          Fintype.card (∀ y : A, {i : I // h i = y.1} ↪ {x : Fin N // g x = (ψ y).1}) := by
      rw [← card_univ]
      refine Finset.card_bij
        (fun φ hφ => fun y =>
          { toFun := fun i => ⟨φ.1 i.1, by
              have hpsi : toPsi φ = ψ := (mem_filter.mp hφ).2
              have hspec := (Classical.choose_spec (mem_image.mp y.2)).2
              have hval : (toPsi φ y).1 = (ψ y).1 := congrArg (fun e : A ↪ U => (e y).1) hpsi
              rw [← hval]
              exact (φ.2 i.1 _).mpr (i.2.trans hspec.symm)⟩
            inj' := fun i₁ i₂ heq => Subtype.ext (φ.1.injective (congrArg Subtype.val heq)) })
        (fun _ _ => mem_univ _)
        (fun φ₁ hφ₁ φ₂ hφ₂ heq => by
          refine Subtype.ext (Function.Embedding.ext fun i => ?_)
          let y : A := ⟨h i, mem_image_of_mem h (mem_univ i)⟩
          have hy := congrFun heq y
          exact congrArg Subtype.val (congrArg (fun e => e ⟨i, rfl⟩) hy))
        (fun F _ => by
          let φfun : I → Fin N := fun i => (F ⟨h i, mem_image_of_mem h (mem_univ i)⟩ ⟨i, rfl⟩).1
          have hgφ (i : I) : g (φfun i) = (ψ ⟨h i, mem_image_of_mem h (mem_univ i)⟩).1 :=
            (F ⟨h i, mem_image_of_mem h (mem_univ i)⟩ ⟨i, rfl⟩).2
          have hF_eq_of_eq : ∀ (y : A) (i : I) (hi : h i = y.1),
              (F y ⟨i, hi⟩).1 = φfun i := by
            intro y i hi
            cases y with
            | mk yv hyv =>
              dsimp only at hi
              subst hi
              rfl
          have hφ_inj : Function.Injective φfun := fun i₁ i₂ heq => by
            have hpsi_eq : (ψ ⟨h i₁, mem_image_of_mem h (mem_univ i₁)⟩).1 =
                (ψ ⟨h i₂, mem_image_of_mem h (mem_univ i₂)⟩).1 := by
              rw [← hgφ i₁, ← hgφ i₂, heq]
            have hh_eq : h i₁ = h i₂ :=
              congrArg Subtype.val (ψ.injective (Subtype.ext hpsi_eq))
            let y : A := ⟨h i₁, mem_image_of_mem h (mem_univ i₁)⟩
            have hF_eq : F y ⟨i₁, rfl⟩ = F y ⟨i₂, hh_eq.symm⟩ := by
              refine Subtype.ext ?_
              rw [hF_eq_of_eq y i₁ rfl, hF_eq_of_eq y i₂ hh_eq.symm, heq]
            exact congrArg Subtype.val ((F y).injective hF_eq)
          let φemb : I ↪ Fin N := ⟨φfun, hφ_inj⟩
          have hφ_ker : ∀ i j : I, g (φemb i) = g (φemb j) ↔ h i = h j := fun i j => by
            change g (φfun i) = g (φfun j) ↔ h i = h j
            rw [hgφ i, hgφ j]
            exact ⟨fun heq => congrArg Subtype.val (ψ.injective (Subtype.ext heq)),
              fun heq => by congr 1; congr 1; exact Subtype.ext heq⟩
          refine ⟨⟨φemb, hφ_ker⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · refine Function.Embedding.ext fun y => Subtype.ext ?_
            have hspec := (Classical.choose_spec (mem_image.mp y.2)).2
            change g (φfun (Classical.choose (mem_image.mp y.2))) = (ψ y).1
            rw [hgφ]
            congr 1; congr 1; exact Subtype.ext hspec
          · funext y
            refine Function.Embedding.ext fun ⟨i, hi⟩ => Subtype.ext ?_
            exact (hF_eq_of_eq y i hi).symm)
    rw [hfib_eq, Fintype.card_pi]
    refine prod_congr rfl fun y _ => ?_
    rw [Fintype.card_embedding_eq, Fintype.card_subtype, Fintype.card_subtype]
  rw [hstep1]
  let splitA : (A ↪ U) → Finset (Fin M) := fun ψ =>
    A.filter fun y => ∃ hy : y ∈ A, (ψ ⟨y, hy⟩).1.1 < m / a
  have hsplit_mem (ψ : A ↪ U) : splitA ψ ∈ A.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to (g := splitA) (t := A.powerset) fun ψ _ => hsplit_mem ψ]
  refine sum_congr rfl fun A₁ hA₁ => ?_
  have hA₁_sub : A₁ ⊆ A := mem_powerset.mp hA₁
  have hsummand : ∀ ψ ∈ univ.filter (fun ψ : A ↪ U => splitA ψ = A₁),
      (∏ y : A, (#{x : Fin N | g x = (ψ y).1}).descFactorial #{i : I | h i = y.1}) =
        (∏ y ∈ A₁, a.descFactorial #{i : I | h i = y}) *
        (∏ y ∈ A \ A₁, b.descFactorial #{i : I | h i = y}) := fun ψ hψ => by
    have hsp : splitA ψ = A₁ := (mem_filter.mp hψ).2
    have hterm : ∀ y : A,
        (#{x : Fin N | g x = (ψ y).1}).descFactorial #{i : I | h i = y.1} =
          (if y.1 ∈ A₁ then a else b).descFactorial #{i : I | h i = y.1} := fun y => by
      congr 1
      rw [card_fiber_twoBlockTemplate hNM hm ha hb]
      have hyU : (ψ y).1.1 < m / a + (N - m) / b := (mem_filter.mp (ψ y).2).2
      have hiff : y.1 ∈ A₁ ↔ (ψ y).1.1 < m / a := by
        rw [← hsp, mem_filter]
        exact ⟨fun ⟨_, _, hlt⟩ => hlt, fun hlt => ⟨y.2, y.2, hlt⟩⟩
      by_cases hlt : (ψ y).1.1 < m / a
      · have hmem : y.1 ∈ A₁ := hiff.mpr hlt
        simp only [hlt, hmem, ↓reduceIte]
      · have hnot : y.1 ∉ A₁ := mt hiff.mp hlt
        simp only [hlt, hyU, hnot, ↓reduceIte]
    rw [prod_congr rfl fun y _ => hterm y,
      Finset.prod_coe_sort A (fun y => (if y ∈ A₁ then a else b).descFactorial #{i : I | h i = y}),
      ← Finset.prod_sdiff hA₁_sub, mul_comm]
    congr 1
    · exact prod_congr rfl fun y hy => by simp only [hy, ↓reduceIte]
    · exact prod_congr rfl fun y hy => by simp only [(mem_sdiff.mp hy).2, ↓reduceIte]
  rw [Finset.sum_congr rfl hsummand, Finset.sum_const, smul_eq_mul]
  have hcount : #(univ.filter fun ψ : A ↪ U => splitA ψ = A₁) =
      (m / a).descFactorial #A₁ * ((N - m) / b).descFactorial #(A \ A₁) := by
    have hbij : #(univ.filter fun ψ : A ↪ U => splitA ψ = A₁) =
        Fintype.card ((A₁ ↪ U₁) × ((A \ A₁ : Finset (Fin M)) ↪ U₂)) := by
      rw [← card_univ]
      refine Finset.card_bij
        (fun ψ hψ =>
          let hsp : splitA ψ = A₁ := (mem_filter.mp hψ).2
          ( { toFun := fun y => ⟨(ψ ⟨y.1, hA₁_sub y.2⟩).1, mem_filter.mpr ⟨mem_univ _, by
                have hy' : y.1 ∈ splitA ψ := hsp.symm ▸ y.2
                obtain ⟨_, hlt⟩ := (mem_filter.mp hy').2
                exact hlt⟩⟩
              inj' := fun y₁ y₂ heq => by
                dsimp only at heq
                have hAeq : (⟨y₁.1, hA₁_sub y₁.2⟩ : A) = ⟨y₂.1, hA₁_sub y₂.2⟩ :=
                  ψ.injective (Subtype.ext (congrArg (Subtype.val : U₁ → Fin M) heq))
                exact Subtype.ext (congrArg (Subtype.val : A → Fin M) hAeq) },
            { toFun := fun y => ⟨(ψ ⟨y.1, (mem_sdiff.mp y.2).1⟩).1, mem_filter.mpr ⟨mem_univ _, by
                have hyA := (mem_sdiff.mp y.2).1
                have hy_not : y.1 ∉ splitA ψ := hsp.symm ▸ (mem_sdiff.mp y.2).2
                have hge : m / a ≤ (ψ ⟨y.1, hyA⟩).1.1 := by
                  by_contra hlt
                  exact hy_not (mem_filter.mpr ⟨hyA, hyA, not_le.mp hlt⟩)
                exact ⟨hge, (mem_filter.mp (ψ ⟨y.1, hyA⟩).2).2⟩⟩⟩
              inj' := fun y₁ y₂ heq => by
                dsimp only at heq
                have hAeq : (⟨y₁.1, (mem_sdiff.mp y₁.2).1⟩ : A) = ⟨y₂.1, (mem_sdiff.mp y₂.2).1⟩ :=
                  ψ.injective (Subtype.ext (congrArg (Subtype.val : U₂ → Fin M) heq))
                exact Subtype.ext (congrArg (Subtype.val : A → Fin M) hAeq) } ))
        (fun _ _ => mem_univ _)
        (fun ψ₁ hψ₁ ψ₂ hψ₂ heq => by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2
          refine Function.Embedding.ext fun y => Subtype.ext ?_
          by_cases hy : y.1 ∈ A₁
          · exact congrArg (Subtype.val : U₁ → Fin M)
              (congrArg (fun e : A₁ ↪ U₁ => e ⟨y.1, hy⟩) h1)
          · exact congrArg (Subtype.val : U₂ → Fin M)
              (congrArg (fun e : (A \ A₁ : Finset (Fin M)) ↪ U₂ =>
                e ⟨y.1, mem_sdiff.mpr ⟨y.2, hy⟩⟩) h2))
        (fun ⟨ψ₁, ψ₂⟩ _ => by
          let ψfun : A → U := fun y =>
            if hy : y.1 ∈ A₁ then
              ⟨(ψ₁ ⟨y.1, hy⟩).1, mem_filter.mpr ⟨mem_univ _,
                lt_of_lt_of_le (mem_filter.mp (ψ₁ ⟨y.1, hy⟩).2).2 (Nat.le_add_right _ _)⟩⟩
            else
              ⟨(ψ₂ ⟨y.1, mem_sdiff.mpr ⟨y.2, hy⟩⟩).1, mem_filter.mpr ⟨mem_univ _,
                (mem_filter.mp (ψ₂ ⟨y.1, mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).2.2⟩⟩
          have hψ_inj : Function.Injective ψfun := fun y₁ y₂ heq => by
            dsimp only [ψfun] at heq
            by_cases hy₁ : y₁.1 ∈ A₁
            · by_cases hy₂ : y₂.1 ∈ A₁
              · simp only [hy₁, hy₂, ↓reduceDIte] at heq
                have hsub : (⟨y₁.1, hy₁⟩ : A₁) = ⟨y₂.1, hy₂⟩ :=
                  ψ₁.injective (Subtype.ext (congrArg (Subtype.val : U → Fin M) heq))
                exact Subtype.ext (congrArg (Subtype.val : A₁ → Fin M) hsub)
              · simp only [hy₁, hy₂, ↓reduceDIte] at heq
                exfalso
                have hlt := (mem_filter.mp (ψ₁ ⟨y₁.1, hy₁⟩).2).2
                have hge := (mem_filter.mp (ψ₂ ⟨y₂.1, mem_sdiff.mpr ⟨y₂.2, hy₂⟩⟩).2).2.1
                have hv : (ψ₁ ⟨y₁.1, hy₁⟩).1.1 =
                    (ψ₂ ⟨y₂.1, mem_sdiff.mpr ⟨y₂.2, hy₂⟩⟩).1.1 :=
                  congrArg (fun u : U => u.1.1) heq
                omega
            · by_cases hy₂ : y₂.1 ∈ A₁
              · simp only [hy₁, hy₂, ↓reduceDIte] at heq
                exfalso
                have hlt := (mem_filter.mp (ψ₁ ⟨y₂.1, hy₂⟩).2).2
                have hge := (mem_filter.mp (ψ₂ ⟨y₁.1, mem_sdiff.mpr ⟨y₁.2, hy₁⟩⟩).2).2.1
                have hv : (ψ₂ ⟨y₁.1, mem_sdiff.mpr ⟨y₁.2, hy₁⟩⟩).1.1 =
                    (ψ₁ ⟨y₂.1, hy₂⟩).1.1 :=
                  congrArg (fun u : U => u.1.1) heq
                omega
              · simp only [hy₁, hy₂, ↓reduceDIte] at heq
                have hsub : (⟨y₁.1, mem_sdiff.mpr ⟨y₁.2, hy₁⟩⟩ : (A \ A₁ : Finset (Fin M))) =
                    ⟨y₂.1, mem_sdiff.mpr ⟨y₂.2, hy₂⟩⟩ :=
                  ψ₂.injective (Subtype.ext (congrArg (Subtype.val : U → Fin M) heq))
                exact Subtype.ext (congrArg (Subtype.val : (A \ A₁ : Finset (Fin M)) → Fin M) hsub)
          let ψ : A ↪ U := ⟨ψfun, hψ_inj⟩
          refine ⟨ψ, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · ext y
            simp only [splitA, mem_filter]
            constructor
            · rintro ⟨hyA, _, hlt⟩
              by_contra hy_not
              have hge := (mem_filter.mp (ψ₂ ⟨y, mem_sdiff.mpr ⟨hyA, hy_not⟩⟩).2).2.1
              have hv : (ψ ⟨y, hyA⟩).1.1 = (ψ₂ ⟨y, mem_sdiff.mpr ⟨hyA, hy_not⟩⟩).1.1 := by
                simp only [ψ, Function.Embedding.coeFn_mk, ψfun, hy_not, ↓reduceDIte]
              omega
            · intro hy
              refine ⟨hA₁_sub hy, hA₁_sub hy, ?_⟩
              have hv : (ψ ⟨y, hA₁_sub hy⟩).1.1 = (ψ₁ ⟨y, hy⟩).1.1 := by
                simp only [ψ, Function.Embedding.coeFn_mk, ψfun, hy, ↓reduceDIte]
              rw [hv]
              exact (mem_filter.mp (ψ₁ ⟨y, hy⟩).2).2
          · refine Prod.ext ?_ ?_
            · refine Function.Embedding.ext fun y => Subtype.ext ?_
              simp only [ψ, Function.Embedding.coeFn_mk, ψfun, y.2, ↓reduceDIte]
            · refine Function.Embedding.ext fun y => Subtype.ext ?_
              simp only [ψ, Function.Embedding.coeFn_mk, ψfun, (mem_sdiff.mp y.2).2, ↓reduceDIte])
    rw [hbij, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hcard_U₁, hcard_U₂]
  rw [hcount]
  ring

/-- Polynomial identity clearing the division `m / a` inside the falling factorial:
`((m / a).descFactorial u : ℝ) * a ^ u = ∏ i ∈ range u, (m - i * a)` whenever `a ∣ m`. -/
private theorem descFactorial_div_mul_pow_eq_prod {m a : ℕ} (ham : a ∣ m) (u : ℕ) :
    (((m / a).descFactorial u : ℕ) : ℝ) * (a : ℝ) ^ u =
      ∏ i ∈ range u, ((m : ℝ) - (i : ℝ) * (a : ℝ)) := by
  have hma : ((m / a : ℕ) : ℝ) * (a : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel ham
  by_cases hu : u ≤ m / a
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (a : ℝ) ^ u = ∏ _i ∈ range u, (a : ℝ) by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi_le : i ≤ m / a := (mem_range.mp hi).le.trans hu
    rw [Nat.cast_sub hi_le, sub_mul, hma]
  · push Not at hu
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hu, Nat.cast_zero, zero_mul]
    symm
    refine Finset.prod_eq_zero (mem_range.mpr hu) ?_
    linarith

/-- Falling factorial extraction of the leading factor:
`(a.descFactorial c : ℝ) = a * (descPochhammer ℝ (c - 1)).eval (a - 1)` for `0 < a` and `1 ≤ c`. -/
private theorem descFactorial_eq_mul_descPochhammer {a c : ℕ} (ha : 0 < a) (hc : 1 ≤ c) :
    (a.descFactorial c : ℝ) = (a : ℝ) * (descPochhammer ℝ (c - 1)).eval ((a : ℝ) - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have hnat : a.descFactorial (r + 1) = a * (a - 1).descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Finset.prod_range_succ']
    simp only [Nat.sub_zero, mul_comm]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    omega
  rw [Nat.succ_sub_one, hnat, Nat.cast_mul, ← descPochhammer_eval_eq_descFactorial,
    Nat.cast_sub ha, Nat.cast_one]

private theorem totalDegree_neg_le {σ : Type*} (q : MvPolynomial σ ℝ) :
    (-q).totalDegree ≤ q.totalDegree := by
  rw [← neg_one_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [show (-1 : MvPolynomial σ ℝ) = MvPolynomial.C (-1) by simp,
    MvPolynomial.totalDegree_C, zero_add]

private theorem totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left _ (totalDegree_neg_le q))

/-- Degree bound for evaluating a univariate polynomial `q` at a degree-`≤ 1` multivariate
polynomial `L`. -/
private theorem totalDegree_aeval_mv_le {σ : Type*} (q : ℝ[X]) {L : MvPolynomial σ ℝ}
    (hL : L.totalDegree ≤ 1) :
    (Polynomial.aeval L q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow L i).trans (by
    have := Nat.mul_le_mul_left i hL; omega)

/-- **Two-block symmetrization into a trivariate polynomial**: for every `N ≤ M` and every real
multilinear function `P ∈ lowDegree ℝ (Fin N × Fin M) D`, there exists a real trivariate
polynomial `Q : MvPolynomial (Fin 3) ℝ` of total degree at most `D` that agrees with
`twoBlockAvg P m a b` on all valid integer triples `(m, a, b)` (`m ≤ N`, `0 < a`, `0 < b`,
`a ∣ m`, `b ∣ (N - m)`). -/
theorem exists_mvPolynomial_twoBlockAvg {N M D : ℕ} (hNM : N ≤ M)
    {P : (Fin N × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin N × Fin M) D) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q.totalDegree ≤ D ∧
      ∀ (m a b : ℕ) (hm : m ≤ N) (_ha : 0 < a) (_hb : 0 < b) (ham : a ∣ m) (hbm : b ∣ (N - m)),
        MvPolynomial.eval ![(m : ℝ), (a : ℝ), (b : ℝ)] Q =
          twoBlockAvg P m a b hNM hm ham hbm := by
  classical
  induction hP using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS_card, rfl⟩ := hg
    by_cases hfunc : IsFunctional S
    · set I := S.image Prod.fst
      set h := functionalVal S
      set A := univ.image h
      set c : Fin M → ℕ := fun y => #{i : I | h i = y}
      have hc_pos : ∀ y ∈ A, 1 ≤ c y := fun y hy => by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hy
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
      have hsum_c : ∑ y ∈ A, c y = #I := by
        have hpart := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset I)) (t := A) (f := h)
          (fun i _ => mem_coe.mpr (mem_image_of_mem h (mem_univ i)))
        simpa only [card_univ, Fintype.card_coe] using hpart.symm
      set scale : ℝ :=
        ((M - #A).factorial * (N - #I).factorial : ℝ) / (M.factorial * N.factorial)
      let X0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
      let X1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
      let X2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
      let term : Finset (Fin M) → MvPolynomial (Fin 3) ℝ := fun A₁ =>
        (∏ i ∈ range #A₁, (X0 - MvPolynomial.C (i : ℝ) * X1)) *
        (∏ y ∈ A₁, Polynomial.aeval (X1 - 1) (descPochhammer ℝ (c y - 1))) *
        (∏ i ∈ range #(A \ A₁), (MvPolynomial.C (N : ℝ) - X0 - MvPolynomial.C (i : ℝ) * X2)) *
        (∏ y ∈ A \ A₁, Polynomial.aeval (X2 - 1) (descPochhammer ℝ (c y - 1)))
      let Q : MvPolynomial (Fin 3) ℝ := MvPolynomial.C scale * ∑ A₁ ∈ A.powerset, term A₁
      have hX_deg (j : Fin 3) : (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_X]
      have hX1_sub : (X1 - 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
        (totalDegree_sub_le _ _).trans (max_le (hX_deg 1) (by simp))
      have hX2_sub : (X2 - 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
        (totalDegree_sub_le _ _).trans (max_le (hX_deg 2) (by simp))
      have hQ_deg : Q.totalDegree ≤ D := by
        have hI_card : #I = #S := card_image_fst_of_functional hfunc
        have hS_le : #S ≤ D := hS_card
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun A₁ hA₁ => ?_)
        have hA₁_sub : A₁ ⊆ A := mem_powerset.mp hA₁
        have hd1 : (∏ i ∈ range #A₁, (X0 - MvPolynomial.C (i : ℝ) * X1)).totalDegree ≤ #A₁ := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            ∑ i ∈ range #A₁, (X0 - MvPolynomial.C (i : ℝ) * X1).totalDegree ≤
                ∑ _i ∈ range #A₁, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact (totalDegree_sub_le _ _).trans (max_le (hX_deg 0)
                ((MvPolynomial.totalDegree_mul _ _).trans
                  (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX_deg 1)))
            _ = #A₁ := by simp
        have hd2 :
            (∏ y ∈ A₁, Polynomial.aeval (X1 - 1) (descPochhammer ℝ (c y - 1))).totalDegree ≤
              ∑ y ∈ A₁, (c y - 1) := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          exact (totalDegree_aeval_mv_le _ hX1_sub).trans (descPochhammer_natDegree _ _).le
        have hd3 : (∏ i ∈ range #(A \ A₁),
            (MvPolynomial.C (N : ℝ) - X0 - MvPolynomial.C (i : ℝ) * X2)).totalDegree ≤
              #(A \ A₁) := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            ∑ i ∈ range #(A \ A₁),
                (MvPolynomial.C (N : ℝ) - X0 - MvPolynomial.C (i : ℝ) * X2).totalDegree ≤
                ∑ _i ∈ range #(A \ A₁), 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact (totalDegree_sub_le _ _).trans (max_le
                ((totalDegree_sub_le _ _).trans (max_le
                  (by rw [MvPolynomial.totalDegree_C]; exact zero_le_one) (hX_deg 0)))
                ((MvPolynomial.totalDegree_mul _ _).trans
                  (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX_deg 2)))
            _ = #(A \ A₁) := by simp
        have hd4 :
            (∏ y ∈ A \ A₁, Polynomial.aeval (X2 - 1) (descPochhammer ℝ (c y - 1))).totalDegree ≤
              ∑ y ∈ A \ A₁, (c y - 1) := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          exact (totalDegree_aeval_mv_le _ hX2_sub).trans (descPochhammer_natDegree _ _).le
        have hsum1 : #A₁ + ∑ y ∈ A₁, (c y - 1) = ∑ y ∈ A₁, c y := by
          rw [show #A₁ = ∑ _y ∈ A₁, 1 from by simp, ← Finset.sum_add_distrib]
          exact sum_congr rfl fun y hy => by
            have := hc_pos y (hA₁_sub hy); omega
        have hsum2 : #(A \ A₁) + ∑ y ∈ A \ A₁, (c y - 1) = ∑ y ∈ A \ A₁, c y := by
          rw [show #(A \ A₁) = ∑ _y ∈ A \ A₁, 1 from by simp, ← Finset.sum_add_distrib]
          exact sum_congr rfl fun y hy => by
            have := hc_pos y (mem_sdiff.mp hy).1; omega
        have htot : (∑ y ∈ A₁, c y) + (∑ y ∈ A \ A₁, c y) = #I := by
          rw [add_comm, Finset.sum_sdiff hA₁_sub, hsum_c]
        have hterm_deg : (term A₁).totalDegree ≤ #I := by
          have h12 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hd1 hd2)
          have h123 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h12 hd3)
          have h1234 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h123 hd4)
          dsimp only [term]
          omega
        omega
      refine ⟨Q, hQ_deg, fun m a b hm ha hb ham hbm => ?_⟩
      rw [twoBlockAvg, expect_perm_monomial_functional hfunc,
        card_kernelCompat_twoBlockTemplate hNM hm ha hb ham hbm]
      simp only [Q, map_mul, MvPolynomial.eval_C, map_sum, Nat.cast_sum]
      congr 1
      refine sum_congr rfl fun A₁ hA₁ => ?_
      have hA₁_sub : A₁ ⊆ A := mem_powerset.mp hA₁
      have heval_aeval : ∀ (q : ℝ[X]) (L : MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℝ),
          MvPolynomial.eval v (Polynomial.aeval L q) = q.eval (MvPolynomial.eval v L) := by
        intro q L v
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp only [map_add, eval_add, ih₁, ih₂]
        | monomial k r => simp [Polynomial.aeval_monomial]
      set v : Fin 3 → ℝ := ![(m : ℝ), (a : ℝ), (b : ℝ)]
      have hv0 : v 0 = (m : ℝ) := rfl
      have hv1 : v 1 = (a : ℝ) := rfl
      have hv2 : v 2 = (b : ℝ) := rfl
      have hP1 : MvPolynomial.eval v (∏ i ∈ range #A₁, (X0 - MvPolynomial.C (i : ℝ) * X1)) =
          (((m / a).descFactorial #A₁ : ℕ) : ℝ) * (a : ℝ) ^ #A₁ := by
        rw [map_prod, descFactorial_div_mul_pow_eq_prod ham]
        refine prod_congr rfl fun i _ => ?_
        simp only [X0, X1, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hv0, hv1]
      have hP2 : MvPolynomial.eval v
          (∏ y ∈ A₁, Polynomial.aeval (X1 - 1) (descPochhammer ℝ (c y - 1))) * (a : ℝ) ^ #A₁ =
          (∏ y ∈ A₁, (a.descFactorial (c y) : ℝ)) := by
        rw [map_prod,
          show (a : ℝ) ^ #A₁ = ∏ _y ∈ A₁, (a : ℝ) by rw [Finset.prod_const],
          ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun y hy => ?_
        rw [heval_aeval, map_sub, MvPolynomial.eval_X, map_one, hv1, mul_comm,
          descFactorial_eq_mul_descPochhammer ha (hc_pos y (hA₁_sub hy))]
      have hP3 : MvPolynomial.eval v (∏ i ∈ range #(A \ A₁),
          (MvPolynomial.C (N : ℝ) - X0 - MvPolynomial.C (i : ℝ) * X2)) =
          ((((N - m) / b).descFactorial #(A \ A₁) : ℕ) : ℝ) * (b : ℝ) ^ #(A \ A₁) := by
        rw [map_prod, descFactorial_div_mul_pow_eq_prod hbm]
        refine prod_congr rfl fun i _ => ?_
        simp only [X0, X2, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hv0, hv2,
          Nat.cast_sub hm]
      have hP4 : MvPolynomial.eval v
          (∏ y ∈ A \ A₁, Polynomial.aeval (X2 - 1) (descPochhammer ℝ (c y - 1))) *
            (b : ℝ) ^ #(A \ A₁) =
          (∏ y ∈ A \ A₁, (b.descFactorial (c y) : ℝ)) := by
        rw [map_prod,
          show (b : ℝ) ^ #(A \ A₁) = ∏ _y ∈ A \ A₁, (b : ℝ) by rw [Finset.prod_const],
          ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun y hy => ?_
        rw [heval_aeval, map_sub, MvPolynomial.eval_X, map_one, hv2, mul_comm,
          descFactorial_eq_mul_descPochhammer hb (hc_pos y (mem_sdiff.mp hy).1)]
      set E2 := MvPolynomial.eval v
        (∏ y ∈ A₁, Polynomial.aeval (X1 - 1) (descPochhammer ℝ (c y - 1)))
      set E4 := MvPolynomial.eval v
        (∏ y ∈ A \ A₁, Polynomial.aeval (X2 - 1) (descPochhammer ℝ (c y - 1)))
      set F1 : ℝ := ((m / a).descFactorial #A₁ : ℝ)
      set F3 : ℝ := (((N - m) / b).descFactorial #(A \ A₁) : ℝ)
      simp only [term, map_mul, Nat.cast_mul, Nat.cast_prod]
      rw [hP1, hP3]
      calc
        F1 * (a : ℝ) ^ #A₁ * E2 * (F3 * (b : ℝ) ^ #(A \ A₁)) * E4
          = F1 * (E2 * (a : ℝ) ^ #A₁) * F3 * (E4 * (b : ℝ) ^ #(A \ A₁)) := by ring
        _ = F1 * (∏ y ∈ A₁, (a.descFactorial (c y) : ℝ)) *
              F3 * (∏ y ∈ A \ A₁, (b.descFactorial (c y) : ℝ)) := by
            rw [hP2, hP4]
    · refine ⟨0, by simp, fun m a b hm _ _ ham hbm => ?_⟩
      rw [map_zero, twoBlockAvg]
      have hz : ∀ (π : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin M)),
          monomial ℝ S (funcIndicator (fun i =>
            τ (twoBlockTemplate N M m a b hNM hm ham hbm (π i)))) = 0 := fun π τ =>
        monomial_funcIndicator_eq_zero_of_not_functional hfunc _
      simp_rw [hz, expect_const_zero]
  | zero =>
    refine ⟨0, by simp, fun m a b hm _ _ ham hbm => by simp [twoBlockAvg]⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁_deg, hQ₁_eq⟩ := ih₁
    obtain ⟨Q₂, hQ₂_deg, hQ₂_eq⟩ := ih₂
    refine ⟨Q₁ + Q₂, (MvPolynomial.totalDegree_add Q₁ Q₂).trans (max_le hQ₁_deg hQ₂_deg),
      fun m a b hm ha hb ham hbm => ?_⟩
    simp only [map_add, hQ₁_eq m a b hm ha hb ham hbm, hQ₂_eq m a b hm ha hb ham hbm,
      twoBlockAvg, Pi.add_apply, ← expect_add_distrib]
  | smul r g _ ih =>
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := ih
    refine ⟨MvPolynomial.C r * Q, (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hQ_deg),
      fun m a b hm ha hb ham hbm => ?_⟩
    simp only [map_mul, MvPolynomial.eval_C, hQ_eq m a b hm ha hb ham hbm,
      twoBlockAvg, Pi.smul_apply, smul_eq_mul, mul_expect]

end TwoBlockSymmetrization

end Cslib.Quantum
