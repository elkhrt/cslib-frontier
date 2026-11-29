/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.PolynomialBounds
public import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound.Symmetrization
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantum query and polynomial degree lower bounds for Collision and Element Distinctness

This module assembles the quantum value-query polynomial method, two-block `(m, a, b)`
symmetrization, permutation range extension, birthday sampling, and localized discrete
Bernstein/Markov polynomial bounds into unconditional lower bounds for the Collision and Element
Distinctness problems over arbitrary codomains `Fin M` of size `M ≥ N`:

* **Collision approximate-degree and quantum query lower bounds**
  (`Cslib.Quantum.collision_poly_degree_lower_bound`,
  `Cslib.Quantum.collision_twoToOne_poly_degree_lower_bound`,
  `Cslib.Quantum.collision_quantum_query_lower_bound`,
  `Cslib.Quantum.collision_twoToOne_quantum_query_lower_bound`):
  any real multilinear polynomial `P ∈ lowDegree ℝ (Fin N × Fin M) D` (`N ≤ M`) bounded in `[0, 1]`
  on all functions `Fin N → Fin M` that separates injective (`1`-to-`1`) functions from `r₀`-to-`1`
  functions (`2 ≤ r₀`, `r₀ ∣ N`) by error `ε < 1/2` satisfies
  `(1 - 2 ε) N ≤ 1440 r₀ D³`; at `r₀ = 2` and `ε = 1/3`, `N ≤ 8640 D³`, and any `T`-query
  quantum value-query algorithm (`Cslib.Quantum.runValue` with arbitrary unitary oracle `step`)
  satisfies `N ≤ 69120 T³`, i.e., `T = Ω(N^{1/3})`.
* **Birthday sampling and Element Distinctness lower bounds**
  (`Cslib.Quantum.card_embedding_injective_comp_of_isRToOne`,
  `Cslib.Quantum.birthday_noCollision_prob_le_exp`,
  `Cslib.Quantum.elementDistinctness_poly_degree_lower_bound_of_err`,
  `Cslib.Quantum.elementDistinctness_poly_degree_lower_bound`,
  `Cslib.Quantum.elementDistinctness_quantum_query_lower_bound`):
  for any `2 ≤ n ≤ M` (including the minimal range `M = n`), combining permutation range extension
  to a larger codomain `M' = max N n` with averaging over uniform injective samples
  `φ : Fin n ↪ Fin N` reduces `2`-to-`1` Collision on `N = Θ(n²)` inputs to Element Distinctness
  on `n` inputs without increasing polynomial degree. Consequently, any degree-`D` multilinear
  polynomial bounded in `[0, 1]` solving Element Distinctness on `Fin n → Fin M` satisfies
  `(1 - 2 ε)² n² ≤ 57600 D³` (and `n² ≤ 138240 D³` at `ε = 1/3`), and any `T`-query quantum
  value-query algorithm with error `≤ 1/3` satisfies `n² ≤ 1105920 T³`, i.e., `T = Ω(n^{2/3})`.
* **Non-vacuity witnesses** (`Cslib.Quantum.exactCollisionPoly`,
  `Cslib.Quantum.exactCollisionQuantumUnitaries`,
  `Cslib.Quantum.exists_exact_collision_poly`,
  `Cslib.Quantum.exists_exact_quantum_collision_alg`): explicit degree-`N` exact collision
  polynomials and `N`-query exact quantum value-query algorithms witnessing satisfiability of the
  lower-bound hypotheses for all finite sizes.

## Main definitions

* `Cslib.Quantum.HasCollision`: predicate that `f : ι → α` maps two distinct inputs to the same
  value.
* `Cslib.Quantum.ApproximatesCollision`: bounded-error multilinear polynomial approximation of
  `r₀`-to-`1` Collision.
* `Cslib.Quantum.ApproximatesElementDistinctness`: bounded-error multilinear polynomial
  approximation of Element Distinctness.
* `Cslib.Quantum.birthdaySampleAvg`: degree-preserving averaging operator over uniform embeddings
  `Fin n ↪ Fin N`.
* `Cslib.Quantum.exactCollisionPoly`: explicit degree-`N` multilinear polynomial computing
  Collision and Element Distinctness exactly.
* `Cslib.Quantum.exactCollisionStepPerm`, `Cslib.Quantum.exactCollisionQuantumUnitaries`,
  `Cslib.Quantum.exactCollisionOutcomeSet`: explicit `N`-query quantum value-query algorithm
  solving Collision and Element Distinctness exactly.

## Main results

* `Cslib.Quantum.collision_poly_degree_lower_bound`: `(1 - 2 ε) N ≤ 1440 r₀ D³` for `r₀`-to-`1`
  Collision on `Fin N → Fin M` (`N ≤ M`).
* `Cslib.Quantum.collision_twoToOne_poly_degree_lower_bound`: `N ≤ 8640 D³` for `2`-to-`1`
  Collision at error `1/3`.
* `Cslib.Quantum.collision_quantum_query_lower_bound`: `(1 - 2 ε) N ≤ 11520 r₀ T³` for quantum
  value-query algorithms.
* `Cslib.Quantum.collision_twoToOne_quantum_query_lower_bound`: `N ≤ 69120 T³` for `2`-to-`1`
  Collision at error `1/3`.
* `Cslib.Quantum.birthday_noCollision_prob_le_exp`: exact birthday collision-avoidance upper bound
  for `2`-to-`1` functions under uniform injective sampling.
* `Cslib.Quantum.elementDistinctness_poly_degree_lower_bound_of_err`:
  `(1 - 2 ε)² n² ≤ 57600 D³` for Element Distinctness on `Fin n → Fin M` (`2 ≤ n ≤ M`).
* `Cslib.Quantum.elementDistinctness_poly_degree_lower_bound`: `n² ≤ 138240 D³` at error `1/3`.
* `Cslib.Quantum.elementDistinctness_quantum_query_lower_bound`: `n² ≤ 1105920 T³` for quantum
  value-query algorithms solving Element Distinctness at error `1/3`.
* `Cslib.Quantum.exists_exact_collision_poly`,
  `Cslib.Quantum.exists_exact_quantum_collision_alg`: constructive non-vacuity witnesses.
-/

public section

namespace Cslib.Quantum

open Finset BitString Polynomial
open scoped BigOperators

/-! ### Collision and Element Distinctness predicates -/

section ProblemDefinitions

/-- **Collision predicate**: a function `f : ι → α` has a collision if there exist two distinct
inputs mapping to the same output. -/
@[expose] def HasCollision {ι α : Type*} (f : ι → α) : Prop :=
  ∃ i j : ι, i ≠ j ∧ f i = f j

/-- A function has a collision if and only if it is not injective. -/
theorem hasCollision_iff_not_injective {ι α : Type*} {f : ι → α} :
    HasCollision f ↔ ¬ Function.Injective f := by
  simp only [HasCollision, Function.Injective, not_forall, exists_prop, and_comm]

/-- **Approximate polynomial for `r₀`-to-`1` Collision**: a real function `P` on one-hot
indicators of `Fin N → Fin M` approximates `r₀`-to-`1` Collision with error `ε` if `P` takes
values in `[0, 1]` on all functions, is at most `ε` on injective functions, and is at least
`1 - ε` on `r₀`-to-`1` functions. -/
@[expose] def ApproximatesCollision {N M : ℕ} (r₀ : ℕ) (ε : ℝ)
    (P : (Fin N × Fin M → Bool) → ℝ) : Prop :=
  (∀ f : Fin N → Fin M, P (funcIndicator f) ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ f : Fin N → Fin M, Function.Injective f → P (funcIndicator f) ≤ ε) ∧
  (∀ f : Fin N → Fin M, IsRToOne r₀ f → 1 - ε ≤ P (funcIndicator f))

/-- **Approximate polynomial for Element Distinctness**: a real function `P` on one-hot
indicators of `Fin n → Fin M` approximates Element Distinctness with error `ε` if `P` takes values
in `[0, 1]` on all functions, is at most `ε` on injective functions, and is at least `1 - ε` on
functions with a collision (`HasCollision`). -/
@[expose] def ApproximatesElementDistinctness {n M : ℕ} (ε : ℝ)
    (P : (Fin n × Fin M → Bool) → ℝ) : Prop :=
  (∀ g : Fin n → Fin M, P (funcIndicator g) ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ g : Fin n → Fin M, Function.Injective g → P (funcIndicator g) ≤ ε) ∧
  (∀ g : Fin n → Fin M, HasCollision g → 1 - ε ≤ P (funcIndicator g))

end ProblemDefinitions

/-! ### Collision approximate-degree and quantum query lower bounds -/

section CollisionBounds

/-- **Collision polynomial degree lower bound (gap form)**: if `P ∈ lowDegree ℝ (Fin N × Fin M) D`
(`N ≤ M`) takes values in `[0, 1]` on all functions `Fin N → Fin M`, is at most `a` on all
injective functions, and is at least `b` on all `r₀`-to-`1` functions (`2 ≤ r₀`, `r₀ ∣ N`) with
`0 < b - a`, then `(b - a) * N ≤ 1440 * r₀ * D³`. -/
theorem collision_poly_degree_lower_bound_of_gap {N M r₀ D : ℕ} (hNM : N ≤ M) (hr₀ : 2 ≤ r₀)
    (hdvd : r₀ ∣ N) {P : (Fin N × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin N × Fin M) D)
    (hIcc : ∀ f : Fin N → Fin M, P (funcIndicator f) ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (hgap : 0 < b - a)
    (h1 : ∀ f : Fin N → Fin M, Function.Injective f → P (funcIndicator f) ≤ a)
    (hr : ∀ f : Fin N → Fin M, IsRToOne r₀ f → b ≤ P (funcIndicator f)) :
    (b - a) * (N : ℝ) ≤ 1440 * (r₀ : ℝ) * (D : ℝ) ^ 3 := by
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_mvPolynomial_twoBlockAvg hNM hP
  have hgrid : ∀ m c d : ℕ, IsDivisibilityGridPoint N m c d →
      MvPolynomial.eval ![(m : ℝ), (c : ℝ), (d : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1 := by
    intro m c d ⟨hm, hc, hd, hcm, hdn⟩
    rw [hQ_eq m c d hm hc hd hcm hdn, twoBlockAvg]
    refine ⟨le_expect univ_nonempty fun π _ => le_expect univ_nonempty fun τ _ => (hIcc _).1,
      expect_le univ_nonempty fun π _ => expect_le univ_nonempty fun τ _ => (hIcc _).2⟩
  set m₀ : ℕ := N / r₀ / 2 * r₀
  have hN_eq : N / r₀ * r₀ = N := Nat.div_mul_cancel hdvd
  have hm₀_le : m₀ ≤ N := by
    calc
      m₀ = N / r₀ / 2 * r₀ := rfl
      _ ≤ N / r₀ * r₀ := Nat.mul_le_mul_right r₀ (Nat.div_le_self (N / r₀) 2)
      _ = N := hN_eq
  have hm₀_dvd : r₀ ∣ m₀ := ⟨N / r₀ / 2, by dsimp only [m₀]; ring⟩
  have hsub_dvd : r₀ ∣ (N - m₀) := by
    refine ⟨N / r₀ - N / r₀ / 2, ?_⟩
    calc
      N - m₀ = N / r₀ * r₀ - N / r₀ / 2 * r₀ := by rw [hN_eq]
      _ = (N / r₀ - N / r₀ / 2) * r₀ := (Nat.sub_mul _ _ _).symm
      _ = r₀ * (N / r₀ - N / r₀ / 2) := mul_comm _ _
  have hr₀_pos : 0 < r₀ := by omega
  have hQ_one : MvPolynomial.eval ![(m₀ : ℝ), 1, 1] Q ≤ a := by
    have h := hQ_eq m₀ 1 1 hm₀_le Nat.one_pos Nat.one_pos (one_dvd m₀) (one_dvd (N - m₀))
    rw [Nat.cast_one] at h
    rw [h, twoBlockAvg]
    refine expect_le univ_nonempty fun π _ => expect_le univ_nonempty fun τ _ => h1 _ ?_
    exact τ.injective.comp ((twoBlockTemplate_injective_one_one hNM hm₀_le).comp π.injective)
  have hQ_r₀ : b ≤ MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ), (r₀ : ℝ)] Q := by
    rw [hQ_eq m₀ r₀ r₀ hm₀_le hr₀_pos hr₀_pos hm₀_dvd hsub_dvd, twoBlockAvg]
    refine le_expect univ_nonempty fun π _ => le_expect univ_nonempty fun τ _ => hr _ ?_
    exact (twoBlockTemplate_isRToOne_same hNM hm₀_le hr₀_pos hm₀_dvd hsub_dvd).comp_perm π τ
  have hsep : b - a ≤ |MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ), (r₀ : ℝ)] Q -
      MvPolynomial.eval ![(m₀ : ℝ), 1, 1] Q| :=
    (by linarith : b - a ≤ MvPolynomial.eval ![(m₀ : ℝ), (r₀ : ℝ), (r₀ : ℝ)] Q -
      MvPolynomial.eval ![(m₀ : ℝ), 1, 1] Q).trans (le_abs_self _)
  exact trivariate_grid_degree_lower_bound hr₀ hdvd hQ_deg hgrid hgap hsep

/-- **Collision approximate-degree lower bound (`Ω((N / r₀)^{1/3})`)**: any real multilinear
function `P ∈ lowDegree ℝ (Fin N × Fin M) D` (`N ≤ M`) approximating `r₀`-to-`1` Collision with
error `ε` (`2 ≤ r₀`, `r₀ ∣ N`, `2 * ε < 1`) satisfies `(1 - 2 ε) * N ≤ 1440 * r₀ * D³`. -/
theorem collision_poly_degree_lower_bound {N M r₀ D : ℕ} (hNM : N ≤ M) (hr₀ : 2 ≤ r₀)
    (hdvd : r₀ ∣ N) {P : (Fin N × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin N × Fin M) D)
    {ε : ℝ} (hε : 2 * ε < 1) (happrox : ApproximatesCollision r₀ ε P) :
    (1 - 2 * ε) * (N : ℝ) ≤ 1440 * (r₀ : ℝ) * (D : ℝ) ^ 3 := by
  have hgap : 0 < (1 - ε) - ε := by linarith
  have h := collision_poly_degree_lower_bound_of_gap hNM hr₀ hdvd hP happrox.1 hgap
    happrox.2.1 happrox.2.2
  linarith

/-- **Two-to-one Collision approximate-degree lower bound at error `1/3`**: `N ≤ 8640 * D³`
whenever `2 ∣ N` and `N ≤ M`. -/
theorem collision_twoToOne_poly_degree_lower_bound {N M D : ℕ} (hNM : N ≤ M) (heven : 2 ∣ N)
    {P : (Fin N × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin N × Fin M) D)
    (happrox : ApproximatesCollision 2 (1 / 3) P) :
    N ≤ 8640 * D ^ 3 := by
  have h := collision_poly_degree_lower_bound hNM (le_refl 2) heven hP (by norm_num) happrox
  have hR : (N : ℝ) ≤ 8640 * (D : ℝ) ^ 3 := by norm_num at h; linarith
  exact_mod_cast hR

/-- **Quantum query lower bound for `r₀`-to-`1` Collision (`Ω((N / r₀)^{1/3})`)**: any `T`-query
quantum value-query algorithm (`Cslib.Quantum.runValue` with arbitrary unitary oracle `step` and
unit initial state `ψ₀`) distinguishing injective from `r₀`-to-`1` functions `Fin N → Fin M`
(`N ≤ M`, `2 ≤ r₀`, `r₀ ∣ N`) with error `ε < 1/2` satisfies
`(1 - 2 ε) * N ≤ 11520 * r₀ * T³`. -/
theorem collision_quantum_query_lower_bound {N M r₀ : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (hNM : N ≤ M) (hr₀ : 2 ≤ r₀) (hdvd : r₀ ∣ N)
    (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin N) V W →ₗᵢ[ℂ] ValueState (Fin N) V W)
    {ψ₀ : ValueState (Fin N) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin N × V × W)) {ε : ℝ} (hε : 2 * ε < 1)
    (h1 : ∀ f : Fin N → Fin M, Function.Injective f → measureProb (runValue step U ψ₀ f T) S ≤ ε)
    (hr : ∀ f : Fin N → Fin M, IsRToOne r₀ f → 1 - ε ≤ measureProb (runValue step U ψ₀ f T) S) :
    (1 - 2 * ε) * (N : ℝ) ≤ 11520 * (r₀ : ℝ) * (T : ℝ) ^ 3 := by
  obtain ⟨P, hP_mem, hP_eq⟩ := measureProb_runValue_exists_mem_lowDegree step U ψ₀ T S
  have happrox : ApproximatesCollision r₀ ε P :=
    ⟨fun f => hP_eq f ▸ measureProb_runValue_mem_Icc step U hψ₀ T S f,
     fun f hf => hP_eq f ▸ h1 f hf,
     fun f hf => hP_eq f ▸ hr f hf⟩
  have h := collision_poly_degree_lower_bound hNM hr₀ hdvd hP_mem hε happrox
  push_cast at h
  linarith

/-- **Quantum query lower bound for `2`-to-`1` Collision at error `1/3` (`Ω(N^{1/3})`)**:
`N ≤ 69120 * T³` for any `T`-query quantum value-query algorithm on `Fin N → Fin M`
(`2 ∣ N`, `N ≤ M`). -/
theorem collision_twoToOne_quantum_query_lower_bound {N M : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (hNM : N ≤ M) (heven : 2 ∣ N)
    (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin N) V W →ₗᵢ[ℂ] ValueState (Fin N) V W)
    {ψ₀ : ValueState (Fin N) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin N × V × W))
    (h1 : ∀ f : Fin N → Fin M, Function.Injective f →
      measureProb (runValue step U ψ₀ f T) S ≤ 1 / 3)
    (h2 : ∀ f : Fin N → Fin M, IsRToOne 2 f →
      2 / 3 ≤ measureProb (runValue step U ψ₀ f T) S) :
    N ≤ 69120 * T ^ 3 := by
  have h := collision_quantum_query_lower_bound hNM (le_refl 2) heven step U hψ₀ T S
    (ε := 1 / 3) (by norm_num) h1 (fun f hf => by linarith [h2 f hf])
  have hR : (N : ℝ) ≤ 69120 * (T : ℝ) ^ 3 := by norm_num at h; linarith
  exact_mod_cast hR

end CollisionBounds

/-! ### Birthday sampling and Element Distinctness lower bounds -/

section ElementDistinctnessBounds

/-- **Exact birthday collision-free embedding count**: for any `r`-to-`1` function `f : Fin N → α`,
the number of embeddings `φ : Fin n ↪ Fin N` such that `f ∘ φ` is injective equals
`∏ j ∈ range n, (N - r * j)`. -/
theorem card_embedding_injective_comp_of_isRToOne {N r : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin N → α} (hf : IsRToOne r f) (n : ℕ) :
    #(univ.filter fun φ : Fin n ↪ Fin N => Function.Injective (f ∘ φ)) =
      ∏ j ∈ range n, (N - r * j) := by
  classical
  induction n with
  | zero =>
    have huniq : (univ.filter fun φ : Fin 0 ↪ Fin N => Function.Injective (f ∘ φ)) = univ :=
      filter_true_of_mem fun φ _ i => i.elim0
    rw [huniq, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_zero, prod_range_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Restrict `φ : Fin (n + 1) ↪ Fin N` to `φ' : Fin n ↪ Fin N` via `Fin.castSucc`.
    let restrict : (Fin (n + 1) ↪ Fin N) → (Fin n ↪ Fin N) :=
      fun φ => Fin.castSuccEmb.trans φ
    let S_succ := univ.filter fun φ : Fin (n + 1) ↪ Fin N => Function.Injective (f ∘ φ)
    let S_n := univ.filter fun φ' : Fin n ↪ Fin N => Function.Injective (f ∘ φ')
    have hmaps : ∀ φ ∈ S_succ, restrict φ ∈ S_n := fun φ hφ => by
      refine mem_filter.mpr ⟨mem_univ _, fun i j heq => ?_⟩
      exact Fin.castSucc_injective n ((mem_filter.mp hφ).2 heq)
    rw [Finset.card_eq_sum_card_fiberwise (t := S_n) (f := restrict)
      (fun φ hφ => mem_coe.mpr (hmaps φ (mem_coe.mp hφ)))]
    have hfib : ∀ φ' ∈ S_n, #(S_succ.filter fun φ => restrict φ = φ') = N - r * n := by
      intro φ' hφ'
      have hinj' : Function.Injective (f ∘ φ') := (mem_filter.mp hφ').2
      set bad : Finset (Fin N) := univ.biUnion fun j : Fin n => univ.filter fun x => f x = f (φ' j)
      have hbad_card : #bad = r * n := by
        rw [Finset.card_biUnion]
        · have hterm (j : Fin n) : #{x : Fin N | f x = f (φ' j)} = r := by
            have hpos : 0 < #{x : Fin N | f x = f (φ' j)} := card_pos.mpr ⟨φ' j, by simp⟩
            exact (hf (f (φ' j))).resolve_left hpos.ne'
          simp only [hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 : f x = f (φ' j₁) := (mem_filter.mp hx₁).2
          have h2 : f x = f (φ' j₂) := (mem_filter.mp hx₂).2
          exact hne (hinj' (h1.symm.trans h2))
      have hgood_card : #(badᶜ : Finset (Fin N)) = N - r * n := by
        rw [Finset.card_compl, Fintype.card_fin, hbad_card]
      rw [← hgood_card]
      refine Finset.card_bij
        (fun φ _ => φ (Fin.last n))
        (fun φ hφ => by
          rw [mem_compl, mem_biUnion]
          rintro ⟨j, -, hj⟩
          have hres : restrict φ = φ' := (mem_filter.mp hφ).2
          have hphi_j : φ j.castSucc = φ' j := congrArg (fun e : Fin n ↪ Fin N => e j) hres
          have heq : f (φ (Fin.last n)) = f (φ j.castSucc) := by
            rw [hphi_j]; exact (mem_filter.mp hj).2
          have hlast := (mem_filter.mp (mem_filter.mp hφ).1).2 heq
          exact (Fin.castSucc_lt_last j).ne' hlast)
        (fun φ₁ hφ₁ φ₂ hφ₂ heq => by
          have hr₁ : restrict φ₁ = φ' := (mem_filter.mp hφ₁).2
          have hr₂ : restrict φ₂ = φ' := (mem_filter.mp hφ₂).2
          refine Function.Embedding.ext fun i => ?_
          refine Fin.lastCases heq (fun j => ?_) i
          have h1 : φ₁ j.castSucc = φ' j := congrArg (fun e : Fin n ↪ Fin N => e j) hr₁
          have h2 : φ₂ j.castSucc = φ' j := congrArg (fun e : Fin n ↪ Fin N => e j) hr₂
          rw [h1, h2])
        (fun x hx => by
          have hx_ne : ∀ j : Fin n, f x ≠ f (φ' j) := fun j heq =>
            (mem_compl.mp hx) (mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ x, heq⟩⟩)
          let φfun : Fin (n + 1) → Fin N := Fin.snoc φ' x
          have hφ_f_inj : Function.Injective (f ∘ φfun) := by
            intro i₁ i₂
            refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
            · refine Fin.lastCases (fun _ => rfl) (fun j₂ heq => ?_) i₂
              exfalso
              simp only [Function.comp_apply, φfun, Fin.snoc_last, Fin.snoc_castSucc] at heq
              exact hx_ne j₂ heq
            · refine Fin.lastCases (fun heq => ?_) (fun j₂ heq => ?_) i₂
              · exfalso
                simp only [Function.comp_apply, φfun, Fin.snoc_last, Fin.snoc_castSucc] at heq
                exact hx_ne j₁ heq.symm
              · simp only [Function.comp_apply, φfun, Fin.snoc_castSucc] at heq
                exact congrArg Fin.castSucc (hinj' heq)
          let φ : Fin (n + 1) ↪ Fin N := ⟨φfun, Function.Injective.of_comp hφ_f_inj⟩
          refine ⟨φ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hφ_f_inj⟩, ?_⟩, ?_⟩
          · refine Function.Embedding.ext fun j => ?_
            simp only [restrict, Function.Embedding.trans_apply, Fin.castSuccEmb_apply, φ,
              Function.Embedding.coeFn_mk, φfun, Fin.snoc_castSucc]
          · simp only [φ, Function.Embedding.coeFn_mk, φfun, Fin.snoc_last])
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- **Birthday no-collision probability upper bound**: for any `2`-to-`1` function `f : Fin N → α`
(`0 < N`, `n ≤ N`), the fraction of embeddings `φ : Fin n ↪ Fin N` for which `f ∘ φ` is injective
is at most `exp (- n (n - 1) / (2 N))`. -/
theorem birthday_noCollision_prob_le_exp {N n : ℕ} {α : Type*} [DecidableEq α] {f : Fin N → α}
    (hf : IsRToOne 2 f) (hN : 0 < N) (hnN : n ≤ N) :
    (#(univ.filter fun φ : Fin n ↪ Fin N => Function.Injective (f ∘ φ)) : ℝ) /
        (Fintype.card (Fin n ↪ Fin N) : ℝ) ≤
      Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ))) := by
  rw [card_embedding_injective_comp_of_isRToOne hf n, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin]
  have hdesc_pos : (0 : ℝ) < (N.descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hnN)
  by_cases h2n : 2 * n ≤ N + 1
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    have hfactor : ∀ j ∈ range n,
        ((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ Real.exp (-(j : ℝ) / (N : ℝ)) := by
      intro j hj
      have hj_lt : j < n := mem_range.mp hj
      have h2j_le : 2 * j ≤ N := by omega
      have hj_le : j ≤ N := by omega
      have hden_pos : (0 : ℝ) < (N : ℝ) - (j : ℝ) := by
        rw [← Nat.cast_sub hj_le]; exact Nat.cast_pos.mpr (by omega)
      have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have h1 : ((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ 1 - (j : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub h2j_le, Nat.cast_sub hj_le, Nat.cast_mul, Nat.cast_ofNat]
        rw [div_le_iff₀ hden_pos]
        have hsub : (1 - (j : ℝ) / (N : ℝ)) * ((N : ℝ) - j) =
            (N : ℝ) - 2 * j + (j : ℝ) ^ 2 / (N : ℝ) := by
          field_simp [hNR_pos.ne']
          ring
        rw [hsub]
        have : (0 : ℝ) ≤ (j : ℝ) ^ 2 / (N : ℝ) := by positivity
        linarith
      have h2 : 1 - (j : ℝ) / (N : ℝ) ≤ Real.exp (-(j : ℝ) / (N : ℝ)) := by
        rw [neg_div]
        linarith [Real.add_one_le_exp (-((j : ℝ) / (N : ℝ)))]
      exact h1.trans h2
    calc
      ∏ j ∈ range n, ((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)
          ≤ ∏ j ∈ range n, Real.exp (-(j : ℝ) / (N : ℝ)) := by
        gcongr with j hj
        exact hfactor j hj
      _ = Real.exp (∑ j ∈ range n, (-(j : ℝ) / (N : ℝ))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ))) := by
        congr 1
        have hsum_id : (∑ j ∈ range n, (j : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
          have h2 := Finset.sum_range_id_mul_two n
          have h2R : ((∑ j ∈ range n, j : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
            exact_mod_cast h2
          rw [Nat.cast_sum] at h2R
          linarith
        have h1 : ∑ j ∈ range n, (-(j : ℝ) / (N : ℝ)) = -(∑ j ∈ range n, (j : ℝ)) / (N : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
        rw [h1, hsum_id]
        ring
  · -- Pigeonhole: `N + 1 < 2 * n`, so `j = n - 1` has `2 * j ≥ N` and the product vanishes.
    push Not at h2n
    have hzero : ∏ j ∈ range n, (N - 2 * j) = 0 :=
      Finset.prod_eq_zero (mem_range.mpr (by omega : n - 1 < n)) (by omega)
    rw [hzero, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- **Birthday sampling average**: averages a function `P` on `Fin n × Fin M → Bool` over all
embeddings `φ : Fin n ↪ Fin N`, yielding a function on `Fin N × Fin M → Bool`. -/
noncomputable def birthdaySampleAvg {n N M : ℕ} (P : (Fin n × Fin M → Bool) → ℝ) :
    (Fin N × Fin M → Bool) → ℝ :=
  fun x => 𝔼 φ : Fin n ↪ Fin N, P (fun p => x (φ p.1, p.2))

/-- Averaging over embeddings `Fin n ↪ Fin N` preserves multilinear degree at most `D`. -/
theorem birthdaySampleAvg_mem_lowDegree {n N M D : ℕ} {P : (Fin n × Fin M → Bool) → ℝ}
    (hP : P ∈ lowDegree ℝ (Fin n × Fin M) D) :
    birthdaySampleAvg (N := N) P ∈ lowDegree ℝ (Fin N × Fin M) D := by
  classical
  have hQ_eq : birthdaySampleAvg (N := N) P =
      ((Fintype.card (Fin n ↪ Fin N) : ℝ)⁻¹) •
        ∑ φ : Fin n ↪ Fin N, fun x => P (fun p => x (φ p.1, p.2)) := by
    funext x
    simp only [birthdaySampleAvg, expect_eq_sum_div_card, card_univ, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hQ_eq]
  refine Submodule.smul_mem _ _ (sum_mem_lowDegree _ fun φ _ => ?_)
  clear hQ_eq
  induction hP using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hmon : (fun x : Fin N × Fin M → Bool =>
        monomial ℝ S (fun p => x (φ p.1, p.2))) =
        ∏ p ∈ S, fun x : Fin N × Fin M → Bool => bitVal ℝ (x (φ p.1, p.2)) :=
      funext fun x => by rw [Finset.prod_apply]; rfl
    rw [hmon]
    exact lowDegree_mono (by simpa using hS)
      (prod_mem_lowDegree S fun p _ => bitVal_mem_lowDegree (φ p.1, p.2))
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih => exact Submodule.smul_mem _ c ih

/-- **Birthday reduction from Collision to Element Distinctness**: given
`P ∈ lowDegree ℝ (Fin n × Fin M) D` (`n ≤ M`) approximating Element Distinctness with error
`ε ≤ 1`, averaging the range-extended polynomial over uniform embeddings `φ : Fin n ↪ Fin N`
(`n ≤ N`, `0 < N`) via `birthdaySampleAvg` yields a degree-`≤ D` polynomial on
`Fin N × Fin (max N n)` separating injective functions from `2`-to-`1` functions. -/
theorem elementDistinctness_to_collision_poly {n M N D : ℕ} (hnM : n ≤ M) (hnN : n ≤ N)
    (hN : 0 < N) {P : (Fin n × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin n × Fin M) D)
    {ε : ℝ} (hε_le : ε ≤ 1) (happrox : ApproximatesElementDistinctness ε P) :
    ∃ Q ∈ lowDegree ℝ (Fin N × Fin (max N n)) D,
      (∀ f : Fin N → Fin (max N n), Q (funcIndicator f) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ f : Fin N → Fin (max N n), Function.Injective f → Q (funcIndicator f) ≤ ε) ∧
      (∀ f : Fin N → Fin (max N n), IsRToOne 2 f →
        (1 - Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)))) * (1 - ε) ≤
          Q (funcIndicator f)) := by
  classical
  have hIcc := happrox.1
  have hinj := happrox.2.1
  have hcoll : ∀ g : Fin n → Fin M, ¬ Function.Injective g → 1 - ε ≤ P (funcIndicator g) :=
    fun g hg => happrox.2.2 g (hasCollision_iff_not_injective.mpr hg)
  set M' := max N n
  obtain ⟨P_ext, hP_ext_mem, hP_ext_eq⟩ := exists_rangeExtension_mem_lowDegree (M' := M') hP
  have hP_ext_Icc (g : Fin n → Fin M') : P_ext (funcIndicator g) ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨g0, hker⟩ := exists_sameKernel_fin hnM g
    rw [hP_ext_eq g g0 hker]
    exact ⟨le_expect univ_nonempty fun π _ => le_expect univ_nonempty fun τ _ => (hIcc _).1,
      expect_le univ_nonempty fun π _ => expect_le univ_nonempty fun τ _ => (hIcc _).2⟩
  have hP_ext_inj (g : Fin n → Fin M') (hg : Function.Injective g) :
      P_ext (funcIndicator g) ≤ ε := by
    obtain ⟨g0, hker⟩ := exists_sameKernel_fin hnM g
    have hg0 : Function.Injective g0 := fun i j heq => hg ((hker i j).mp heq)
    rw [hP_ext_eq g g0 hker]
    exact expect_le univ_nonempty fun π _ => expect_le univ_nonempty fun τ _ =>
      hinj _ (τ.injective.comp (hg0.comp π.injective))
  have hP_ext_coll (g : Fin n → Fin M') (hg : ¬ Function.Injective g) :
      1 - ε ≤ P_ext (funcIndicator g) := by
    obtain ⟨g0, hker⟩ := exists_sameKernel_fin hnM g
    have hg0 : ¬ Function.Injective g0 := fun h => hg fun i j heq => h ((hker i j).mpr heq)
    rw [hP_ext_eq g g0 hker]
    refine le_expect univ_nonempty fun π _ => le_expect univ_nonempty fun τ _ => hcoll _ ?_
    intro hcomp
    apply hg0
    intro i j heq
    have h1 : τ (g0 (π (π.symm i))) = τ (g0 (π (π.symm j))) := by
      simp only [Equiv.apply_symm_apply, heq]
    exact π.symm.injective (hcomp h1)
  -- Average `P_ext` over all embeddings `φ : Fin n ↪ Fin N`.
  let Q : (Fin N × Fin M' → Bool) → ℝ := birthdaySampleAvg (N := N) P_ext
  have hEmb_nonempty : (univ : Finset (Fin n ↪ Fin N)).Nonempty :=
    ⟨Fin.castLEEmb hnN, mem_univ _⟩
  have hQ_mem : Q ∈ lowDegree ℝ (Fin N × Fin M') D := birthdaySampleAvg_mem_lowDegree hP_ext_mem
  have hQ_eval (f : Fin N → Fin M') :
      Q (funcIndicator f) = 𝔼 φ : Fin n ↪ Fin N, P_ext (funcIndicator (f ∘ φ)) := rfl
  refine ⟨Q, hQ_mem, fun f => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hQ_eval]
    exact ⟨le_expect hEmb_nonempty fun φ _ => (hP_ext_Icc _).1,
      expect_le hEmb_nonempty fun φ _ => (hP_ext_Icc _).2⟩
  · rw [hQ_eval]
    exact expect_le hEmb_nonempty fun φ _ => hP_ext_inj _ (hf.comp φ.injective)
  · rw [hQ_eval, expect_eq_sum_div_card, card_univ]
    set good := univ.filter fun φ : Fin n ↪ Fin N => Function.Injective (f ∘ φ)
    set bad := univ.filter fun φ : Fin n ↪ Fin N => ¬ Function.Injective (f ∘ φ)
    have hcard_tot : Fintype.card (Fin n ↪ Fin N) = #good + #bad := by
      rw [← card_univ]
      exact (card_filter_add_card_filter_not (s := univ)
        (fun φ : Fin n ↪ Fin N => Function.Injective (f ∘ φ))).symm
    have htot_pos : (0 : ℝ) < Fintype.card (Fin n ↪ Fin N) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hnN)
    have hsum_ge : (#bad : ℝ) * (1 - ε) ≤
        ∑ φ : Fin n ↪ Fin N, P_ext (funcIndicator (f ∘ φ)) := by
      calc
        (#bad : ℝ) * (1 - ε) = ∑ _φ ∈ bad, (1 - ε) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ φ ∈ bad, P_ext (funcIndicator (f ∘ φ)) :=
          sum_le_sum fun φ hφ => hP_ext_coll _ (mem_filter.mp hφ).2
        _ ≤ ∑ φ : Fin n ↪ Fin N, P_ext (funcIndicator (f ∘ φ)) :=
          sum_le_univ_sum_of_nonneg fun φ => (hP_ext_Icc _).1
    have hprob := birthday_noCollision_prob_le_exp hf hN hnN
    have hbad_frac : 1 - (#good : ℝ) / (Fintype.card (Fin n ↪ Fin N) : ℝ) =
        (#bad : ℝ) / (Fintype.card (Fin n ↪ Fin N) : ℝ) := by
      have hcast : (Fintype.card (Fin n ↪ Fin N) : ℝ) = (#good : ℝ) + (#bad : ℝ) := by
        exact_mod_cast hcard_tot
      field_simp [htot_pos.ne']
      linarith
    calc
      (1 - Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)))) * (1 - ε)
          ≤ (1 - (#good : ℝ) / (Fintype.card (Fin n ↪ Fin N) : ℝ)) * (1 - ε) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = (#bad : ℝ) * (1 - ε) / (Fintype.card (Fin n ↪ Fin N) : ℝ) := by
        rw [hbad_frac]; ring
      _ ≤ (∑ φ : Fin n ↪ Fin N, P_ext (funcIndicator (f ∘ φ))) /
            (Fintype.card (Fin n ↪ Fin N) : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge htot_pos.le

/-- Any polynomial distinguishing injective from colliding functions on `Fin n → Fin M`
(`2 ≤ n ≤ M`) with error `< 1/2` has degree at least `1`. -/
private theorem one_le_degree_of_elementDistinctness {n M D : ℕ} (hn2 : 2 ≤ n) (hnM : n ≤ M)
    {P : (Fin n × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin n × Fin M) D)
    {ε : ℝ} (hε : 2 * ε < 1)
    (hinj : ∀ g : Fin n → Fin M, Function.Injective g → P (funcIndicator g) ≤ ε)
    (hcoll : ∀ g : Fin n → Fin M, ¬ Function.Injective g → 1 - ε ≤ P (funcIndicator g)) :
    1 ≤ D := by
  by_contra hD0
  have hD_eq : D = 0 := by omega
  subst hD_eq
  have hconst : ∀ x y : Fin n × Fin M → Bool, P x = P y := by
    clear hinj hcoll
    induction hP using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      have hSe : S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hS)
      subst hSe
      intro x y; simp
    | zero => intro _ _; rfl
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      intro x y; simp only [Pi.add_apply, ih₁ x y, ih₂ x y]
    | smul c g _ ih =>
      intro x y; simp only [Pi.smul_apply, smul_eq_mul, ih x y]
  let g₀ : Fin n → Fin M := Fin.castLE hnM
  let g₁ : Fin n → Fin M := fun _ => ⟨0, by omega⟩
  have hg₀ : Function.Injective g₀ := Fin.castLE_injective hnM
  have hg₁ : ¬ Function.Injective g₁ := fun h => by
    have := h (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) rfl
    simp [Fin.ext_iff] at this
  have h1 := hinj g₀ hg₀
  have h2 := hcoll g₁ hg₁
  rw [hconst (funcIndicator g₁) (funcIndicator g₀)] at h2
  linarith

/-- **Element Distinctness approximate-degree lower bound (general bounded error, `Ω(n^{2/3})`)**:
for any `2 ≤ n ≤ M` (including `M = n`), any real multilinear function
`P ∈ lowDegree ℝ (Fin n × Fin M) D` approximating Element Distinctness with error `ε`
(`0 ≤ ε`, `2 * ε < 1`) satisfies `(1 - 2 ε)² * n² ≤ 57600 * D³`. -/
theorem elementDistinctness_poly_degree_lower_bound_of_err {n M D : ℕ} (hn2 : 2 ≤ n) (hnM : n ≤ M)
    {P : (Fin n × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin n × Fin M) D)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε < 1)
    (happrox : ApproximatesElementDistinctness ε P) :
    (1 - 2 * ε) ^ 2 * (n : ℝ) ^ 2 ≤ 57600 * (D : ℝ) ^ 3 := by
  have hD_pos : 1 ≤ D := one_le_degree_of_elementDistinctness hn2 hnM hP hε happrox.2.1
    (fun g hg => happrox.2.2 g (hasCollision_iff_not_injective.mpr hg))
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD_pos
  have hD3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith [sq_nonneg ((D : ℝ) - 1)]
  set γ : ℝ := 1 - 2 * ε
  have hγ_pos : 0 < γ := by linarith
  have hγ_le1 : γ ≤ 1 := by linarith
  set K : ℕ := Nat.ceil (4 / γ)
  have hK_ge4 : 4 ≤ K := by
    have h4 : (4 : ℝ) ≤ 4 / γ := by
      rw [le_div_iff₀ hγ_pos]; nlinarith
    exact (Nat.cast_le (α := ℝ)).mp (h4.trans (Nat.le_ceil (4 / γ)))
  have hK_ge : 4 / γ ≤ (K : ℝ) := Nat.le_ceil (4 / γ)
  have hK_lt : (K : ℝ) < 5 / γ := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / γ by positivity)
    have h1 : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ_pos).mpr hγ_le1
    have hsum : 4 / γ + 1 / γ = 5 / γ := by ring
    linarith
  by_cases hn_small : n < 2 * K + 2
  · have hn_le : (n : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * K + 1)
    have hγn : γ * (n : ℝ) ≤ 11 := by
      have h1 : γ * (K : ℝ) ≤ 5 := by
        have := (lt_div_iff₀ hγ_pos).mp hK_lt
        linarith
      nlinarith
    have hsq : (γ * (n : ℝ)) ^ 2 ≤ 121 := by
      nlinarith [mul_nonneg hγ_pos.le (Nat.cast_nonneg n)]
    have hsq' : γ ^ 2 * (n : ℝ) ^ 2 ≤ 121 := by
      linarith [show (γ * (n : ℝ)) ^ 2 = γ ^ 2 * (n : ℝ) ^ 2 by ring]
    nlinarith
  · push Not at hn_small
    set q : ℕ := n * (n - 1) / (2 * K)
    set N : ℕ := 2 * q
    have h2K_pos : 0 < 2 * K := by omega
    have hq_ge_n : n ≤ q := by
      rw [Nat.le_div_iff_mul_le h2K_pos]
      exact Nat.mul_le_mul_left n (by omega : 2 * K ≤ n - 1)
    have hnN : n ≤ N := by omega
    have hN_pos : 0 < N := by omega
    have hN_even : 2 ∣ N := dvd_mul_right 2 q
    obtain ⟨Q, hQ_mem, hQ_Icc, hQ_inj, hQ_2to1⟩ :=
      elementDistinctness_to_collision_poly hnM hnN hN_pos hP (by linarith) happrox
    have hKN_le : K * N ≤ n * (n - 1) := by
      have h1 : 2 * K * q ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) (2 * K)
      dsimp only [N]; nlinarith
    have hexp_arg : 2 / γ ≤ ((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)) := by
      have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have h1 : (K : ℝ) * (N : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hKN_le
      have h2 : (4 / γ) * (N : ℝ) ≤ (K : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hK_ge hNR_pos.le
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
      calc
        2 / γ * (2 * (N : ℝ)) = 4 / γ * (N : ℝ) := by ring
        _ ≤ ((n * (n - 1) : ℕ) : ℝ) := h2.trans h1
    have hexp_le : Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ))) ≤ γ / 2 := by
      set x : ℝ := ((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ))
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hexp_arg
      have hneg : -((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)) = -x := by dsimp only [x]; ring
      rw [hneg, Real.exp_neg]
      have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h2 : 2 / γ ≤ Real.exp x := hexp_arg.trans h1
      calc
        (Real.exp x)⁻¹ ≤ (2 / γ)⁻¹ := inv_anti₀ (by positivity) h2
        _ = γ / 2 := by field_simp [hγ_pos.ne']
    have hQ_2to1' : ∀ f : Fin N → Fin (max N n), IsRToOne 2 f →
        ε + γ / 2 ≤ Q (funcIndicator f) := fun f hf => by
      have h := hQ_2to1 f hf
      have h1e_le : 1 - ε ≤ 1 := by linarith
      have h1e_nn : 0 ≤ 1 - ε := by linarith
      have hlow : (1 - γ / 2) * (1 - ε) ≤
          (1 - Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)))) * (1 - ε) :=
        mul_le_mul_of_nonneg_right (by linarith) h1e_nn
      have halg : ε + γ / 2 ≤ (1 - γ / 2) * (1 - ε) := by
        dsimp only [γ]; nlinarith
      exact halg.trans (hlow.trans h)
    have hcoll_lb := collision_poly_degree_lower_bound_of_gap (le_max_left N n) (le_refl 2)
      hN_even hQ_mem hQ_Icc (a := ε) (b := ε + γ / 2) (by linarith) hQ_inj hQ_2to1'
    have hγN : γ * (N : ℝ) ≤ 5760 * (D : ℝ) ^ 3 := by
      rw [add_sub_cancel_left, Nat.cast_ofNat] at hcoll_lb
      linarith
    -- Relate `n²` to `K * N`: `n² ≤ 2 * K * N`.
    have hn2_le_2KN : n ^ 2 ≤ 2 * K * N := by
      have hdiv_lt : n * (n - 1) < 2 * K * (q + 1) := by
        have h := Nat.lt_div_mul_add h2K_pos (a := n * (n - 1))
        dsimp only [q]; nlinarith
      have hKN_gt : n * (n - 1) < K * N + 2 * K := by dsimp only [N]; linarith
      have h1 : 2 * K + 2 ≤ n := hn_small
      zify [show 1 ≤ n by omega] at hKN_gt h1 ⊢
      nlinarith [sq_nonneg ((n : ℤ) - 2)]
    have hn2_R : (n : ℝ) ^ 2 ≤ 2 * (K : ℝ) * (N : ℝ) := by exact_mod_cast hn2_le_2KN
    have hγK : γ * (K : ℝ) ≤ 5 := by
      have := (lt_div_iff₀ hγ_pos).mp hK_lt
      linarith
    have hγ2n2 : γ ^ 2 * (n : ℝ) ^ 2 ≤ 10 * (γ * (N : ℝ)) := by
      calc
        γ ^ 2 * (n : ℝ) ^ 2 ≤ γ ^ 2 * (2 * (K : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hn2_R (sq_nonneg γ)
        _ = 2 * (γ * (K : ℝ)) * (γ * (N : ℝ)) := by ring
        _ ≤ 2 * 5 * (γ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hγ_pos.le (Nat.cast_nonneg N))
        _ = 10 * (γ * (N : ℝ)) := by ring
    linarith

/-- **Element Distinctness approximate-degree lower bound at error `1/3` (`Ω(n^{2/3})`)**: for any
`2 ≤ n ≤ M` (including `M = n`), `n² ≤ 138240 * D³`. -/
theorem elementDistinctness_poly_degree_lower_bound {n M D : ℕ} (hn2 : 2 ≤ n) (hnM : n ≤ M)
    {P : (Fin n × Fin M → Bool) → ℝ} (hP : P ∈ lowDegree ℝ (Fin n × Fin M) D)
    (happrox : ApproximatesElementDistinctness (1 / 3) P) :
    n ^ 2 ≤ 138240 * D ^ 3 := by
  have hD_pos : 1 ≤ D := one_le_degree_of_elementDistinctness hn2 hnM hP
    (ε := 1 / 3) (by norm_num) happrox.2.1
    (fun g hg => happrox.2.2 g (hasCollision_iff_not_injective.mpr hg))
  by_cases hn14 : n < 14
  · have : n ^ 2 ≤ 169 := by nlinarith
    have : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
    nlinarith
  · push Not at hn14
    set q : ℕ := n * (n - 1) / 12
    set N : ℕ := 2 * q
    have hq_ge_n : n ≤ q := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 12)]
      exact Nat.mul_le_mul_left n (by omega : 12 ≤ n - 1)
    have hnN : n ≤ N := by omega
    have hN_pos : 0 < N := by omega
    have hN_even : 2 ∣ N := dvd_mul_right 2 q
    obtain ⟨Q, hQ_mem, hQ_Icc, hQ_inj, hQ_2to1⟩ :=
      elementDistinctness_to_collision_poly hnM hnN hN_pos hP (ε := 1 / 3) (by norm_num) happrox
    have h6N : 6 * N ≤ n * (n - 1) := by
      have h1 : 12 * q ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 12
      dsimp only [N]; omega
    have hexp_le : Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ))) ≤ 1 / 8 := by
      have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have h3 : (3 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : (6 * N : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h6N
        linarith
      have hneg : -((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)) ≤ -3 := by
        rw [neg_div]; linarith
      have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      calc
        Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ))) ≤ Real.exp (-3) :=
          Real.exp_le_exp.mpr hneg
        _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
        _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hexp3
    have hQ_2to1' : ∀ f : Fin N → Fin (max N n), IsRToOne 2 f →
        7 / 12 ≤ Q (funcIndicator f) := fun f hf => by
      have h := hQ_2to1 f hf
      have hlow : (7 / 12 : ℝ) ≤
          (1 - Real.exp (-((n * (n - 1) : ℕ) : ℝ) / (2 * (N : ℝ)))) * (1 - 1 / 3) := by
        linarith
      exact hlow.trans h
    have hcoll_lb := collision_poly_degree_lower_bound_of_gap (le_max_left N n) (le_refl 2)
      hN_even hQ_mem hQ_Icc (a := 1 / 3) (b := 7 / 12) (by norm_num) hQ_inj hQ_2to1'
    have hN_le : N ≤ 11520 * D ^ 3 := by
      have hR : (N : ℝ) ≤ 11520 * (D : ℝ) ^ 3 := by norm_num at hcoll_lb; linarith
      exact_mod_cast hR
    have hn2_le_12N : n ^ 2 ≤ 12 * N := by
      have hdiv_lt : n * (n - 1) < 12 * (q + 1) := by
        have h := Nat.lt_div_mul_add (by omega : 0 < 12) (a := n * (n - 1))
        dsimp only [q]; omega
      have h6N_gt : n * (n - 1) < 6 * N + 12 := by dsimp only [N]; omega
      have hsq : n ^ 2 ≤ 2 * (n * (n - 1) - 11) := by
        have h1 : 11 ≤ n * (n - 1) := by nlinarith
        zify [show 1 ≤ n by omega, h1] at hn14 ⊢
        nlinarith
      omega
    exact hn2_le_12N.trans (by nlinarith)

/-- **Quantum query lower bound for Element Distinctness (`Ω(n^{2/3})`)**: for any `2 ≤ n ≤ M`
(including `M = n`), any `T`-query quantum value-query algorithm (`Cslib.Quantum.runValue` with
arbitrary unitary oracle `step` and unit initial state `ψ₀`) distinguishing injective from
colliding functions `Fin n → Fin M` with error at most `1/3` satisfies `n² ≤ 1105920 * T³`. -/
theorem elementDistinctness_quantum_query_lower_bound {n M : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (hn2 : 2 ≤ n) (hnM : n ≤ M)
    (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin n × V × W))
    (hinj : ∀ f : Fin n → Fin M, Function.Injective f →
      measureProb (runValue step U ψ₀ f T) S ≤ 1 / 3)
    (hcoll : ∀ f : Fin n → Fin M, HasCollision f →
      2 / 3 ≤ measureProb (runValue step U ψ₀ f T) S) :
    n ^ 2 ≤ 1105920 * T ^ 3 := by
  obtain ⟨P, hP_mem, hP_eq⟩ := measureProb_runValue_exists_mem_lowDegree step U ψ₀ T S
  have happrox : ApproximatesElementDistinctness (1 / 3) P :=
    ⟨fun f => hP_eq f ▸ measureProb_runValue_mem_Icc step U hψ₀ T S f,
     fun f hf => hP_eq f ▸ hinj f hf,
     fun f hf => by linarith [hP_eq f ▸ hcoll f hf]⟩
  have h := elementDistinctness_poly_degree_lower_bound hn2 hnM hP_mem happrox
  calc
    n ^ 2 ≤ 138240 * (2 * T) ^ 3 := h
    _ = 1105920 * T ^ 3 := by ring

end ElementDistinctnessBounds

/-! ### Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- **Exact degree-`N` collision polynomial**: the multilinear function
`1 - ∑_{φ : Fin N ↪ Fin M} ∏_{i : Fin N} x_{i, φ(i)}`, evaluating to `0` on injective functions
and `1` on functions with a collision. -/
noncomputable def exactCollisionPoly (N M : ℕ) : (Fin N × Fin M → Bool) → ℝ :=
  fun x => 1 - ∑ φ : Fin N ↪ Fin M, ∏ i : Fin N, bitVal ℝ (x (i, φ i))

/-- `exactCollisionPoly N M` has multilinear degree at most `N`. -/
theorem exactCollisionPoly_mem_lowDegree (N M : ℕ) :
    exactCollisionPoly N M ∈ lowDegree ℝ (Fin N × Fin M) N := by
  classical
  let P_inj : (Fin N × Fin M → Bool) → ℝ := fun x =>
    ∑ φ : Fin N ↪ Fin M, ∏ i : Fin N, bitVal ℝ (x (i, φ i))
  have hPinj_mem : P_inj ∈ lowDegree ℝ (Fin N × Fin M) N := by
    have hfun : P_inj = ∑ φ : Fin N ↪ Fin M, ∏ i : Fin N, fun x => bitVal ℝ (x (i, φ i)) := by
      funext x; simp only [P_inj, Finset.sum_apply, Finset.prod_apply]
    rw [hfun]
    refine sum_mem_lowDegree _ fun φ _ => ?_
    have hprod := prod_mem_lowDegree (R := ℝ) (ι := Fin N × Fin M) (a := 1) (univ : Finset (Fin N))
      (f := fun i x => bitVal ℝ (x (i, φ i))) fun i _ => bitVal_mem_lowDegree (i, φ i)
    simpa only [card_univ, Fintype.card_fin, mul_one] using hprod
  exact one_sub_mem_lowDegree hPinj_mem

/-- Pointwise evaluation of `exactCollisionPoly N M` on `funcIndicator f`: `0` when `f` is
injective and `1` when `f` has a collision. -/
theorem exactCollisionPoly_eval (N M : ℕ) (f : Fin N → Fin M) :
    exactCollisionPoly N M (funcIndicator f) = if Function.Injective f then 0 else 1 := by
  classical
  have hterm (φ : Fin N ↪ Fin M) :
      (∏ i : Fin N, bitVal ℝ (funcIndicator f (i, φ i))) = if ∀ i, f i = φ i then 1 else 0 := by
    split_ifs with hall
    · exact Finset.prod_eq_one fun i _ => by
        simp only [funcIndicator_apply, hall i, decide_true, bitVal_true]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Finset.prod_eq_zero (mem_univ i) (by
        simp only [funcIndicator_apply, decide_eq_false hi, bitVal_false])
  simp only [exactCollisionPoly]
  simp_rw [hterm]
  split_ifs with hinj
  · let φ₀ : Fin N ↪ Fin M := ⟨f, hinj⟩
    rw [Finset.sum_eq_single φ₀]
    · simp [φ₀]
    · intro φ _ hne
      split_ifs with hall
      · exfalso; exact hne (Function.Embedding.ext fun i => (hall i).symm)
      · rfl
    · intro h; exact absurd (mem_univ _) h
  · have hzero : (∑ φ : Fin N ↪ Fin M, if ∀ i : Fin N, f i = φ i then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun φ _ => ?_
      split_ifs with hall
      · exfalso
        exact hinj fun i j heq => φ.injective (by rw [← hall i, ← hall j, heq])
      · rfl
    rw [hzero, sub_zero]

/-- `exactCollisionPoly N M` solves Element Distinctness with zero error. -/
theorem exactCollisionPoly_approximatesElementDistinctness (N M : ℕ) :
    ApproximatesElementDistinctness 0 (exactCollisionPoly N M) := by
  refine ⟨fun f => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · rw [exactCollisionPoly_eval]; split_ifs <;> norm_num
  · simp only [exactCollisionPoly_eval, hf, ↓reduceIte, le_refl]
  · simp only [exactCollisionPoly_eval, hasCollision_iff_not_injective.mp hf, ↓reduceIte,
      sub_zero, le_refl]

/-- `exactCollisionPoly N M` solves `r₀`-to-`1` Collision with zero error whenever `2 ≤ r₀` and
`0 < N`. -/
theorem exactCollisionPoly_approximatesCollision {N M r₀ : ℕ} (hN : 0 < N) (hr₀ : 2 ≤ r₀) :
    ApproximatesCollision r₀ 0 (exactCollisionPoly N M) := by
  refine ⟨(exactCollisionPoly_approximatesElementDistinctness N M).1,
    (exactCollisionPoly_approximatesElementDistinctness N M).2.1, fun f hf => ?_⟩
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hcard : #{i : Fin N | f i = f ⟨0, hN⟩} = 1 := by
      have hfilt : (univ.filter fun i : Fin N => f i = f ⟨0, hN⟩) = {⟨0, hN⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
      rw [hfilt, card_singleton]
    have hpos : 0 < #{i : Fin N | f i = f ⟨0, hN⟩} := by omega
    have hr := (hf (f ⟨0, hN⟩)).resolve_left hpos.ne'
    omega
  exact (exactCollisionPoly_approximatesElementDistinctness N M).2.2 f
    (hasCollision_iff_not_injective.mpr hnot_inj)

/-- **Exact degree-`N` collision polynomial existence witness**: for any `N, M`, there exists a
multilinear function `P ∈ lowDegree ℝ (Fin N × Fin M) N` taking value `0` on every injective
function and `1` on every function with a collision. -/
theorem exists_exact_collision_poly (N M : ℕ) :
    ∃ P ∈ lowDegree ℝ (Fin N × Fin M) N,
      (∀ f : Fin N → Fin M, P (funcIndicator f) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ f : Fin N → Fin M, Function.Injective f → P (funcIndicator f) = 0) ∧
      (∀ f : Fin N → Fin M, HasCollision f → P (funcIndicator f) = 1) :=
  ⟨exactCollisionPoly N M, exactCollisionPoly_mem_lowDegree N M,
    (exactCollisionPoly_approximatesElementDistinctness N M).1,
    fun f hf => by simp only [exactCollisionPoly_eval, hf, ↓reduceIte],
    fun f hf => by simp only [exactCollisionPoly_eval, hasCollision_iff_not_injective.mp hf,
      ↓reduceIte]⟩

/-- Basis permutation advancing the query register `i ↦ i + 1` while swapping the value register
with slot `i` of the workspace table `Fin N → ZMod M`. -/
def exactCollisionStepPerm (N M : ℕ) [NeZero N] [NeZero M] :
    Equiv.Perm (Fin N × ZMod M × (Fin N → ZMod M)) where
  toFun := fun ⟨i, v, w⟩ => (i + 1, w i, Function.update w i v)
  invFun := fun ⟨i, v, w⟩ => (i - 1, w (i - 1), Function.update w (i - 1) v)
  left_inv := fun ⟨i, v, w⟩ => by
    simp only [add_sub_cancel_right, Function.update_self, Function.update_idem,
      Function.update_eq_self]
  right_inv := fun ⟨i, v, w⟩ => by
    simp only [sub_add_cancel, Function.update_self, Function.update_idem,
      Function.update_eq_self]

/-- Unitary sequence for the exact `N`-query quantum value-query algorithm computing Collision and
Element Distinctness: identity before the first oracle call, then `exactCollisionStepPerm` after
each additive query. -/
noncomputable def exactCollisionQuantumUnitaries (N M : ℕ) [NeZero N] [NeZero M] :
    ℕ → ValueState (Fin N) (ZMod M) (Fin N → ZMod M) →ₗᵢ[ℂ]
      ValueState (Fin N) (ZMod M) (Fin N → ZMod M) := fun t =>
  if t = 0 then LinearIsometry.id
  else (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (exactCollisionStepPerm N M)).toLinearIsometry

open Classical in
/-- Accepting computational-basis outcomes for the exact `N`-query collision algorithm: states
whose recorded input table `w : Fin N → ZMod M` satisfies `HasCollision w`. -/
noncomputable def exactCollisionOutcomeSet (N M : ℕ) [NeZero M] :
    Finset (Fin N × ZMod M × (Fin N → ZMod M)) :=
  univ.filter fun p => HasCollision p.2.2

/-- **Exact `N`-query quantum value-query algorithm for Collision / Element Distinctness**: for any
`0 < N` and `0 < M`, the unit initial state `ket (0, 0, 0)`, unitary sequence
`exactCollisionQuantumUnitaries N M`, and outcome set `exactCollisionOutcomeSet N M` using
`addStep` on `ZMod M` make `N` value queries and accept with probability `0` on injective inputs
and `1` on colliding inputs. -/
theorem exists_exact_quantum_collision_alg {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    letI : NeZero N := ⟨hN.ne'⟩
    letI : NeZero M := ⟨hM.ne'⟩
    ∃ (U : ℕ → ValueState (Fin N) (ZMod M) (Fin N → ZMod M) →ₗᵢ[ℂ]
        ValueState (Fin N) (ZMod M) (Fin N → ZMod M))
      (ψ₀ : ValueState (Fin N) (ZMod M) (Fin N → ZMod M))
      (S : Finset (Fin N × ZMod M × (Fin N → ZMod M))),
      ‖ψ₀‖ = 1 ∧
      (∀ f : Fin N → ZMod M, Function.Injective f →
        measureProb (runValue addStep U ψ₀ f N) S = 0) ∧
      (∀ f : Fin N → ZMod M, HasCollision f →
        measureProb (runValue addStep U ψ₀ f N) S = 1) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have hofNat_succ (t : ℕ) : Fin.ofNat N t + 1 = Fin.ofNat N (t + 1) := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one']
    simp [Nat.add_mod]
  let stepPerm := exactCollisionStepPerm N M
  let stepIso : ValueState (Fin N) (ZMod M) (Fin N → ZMod M) →ₗᵢ[ℂ]
      ValueState (Fin N) (ZMod M) (Fin N → ZMod M) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ stepPerm).toLinearIsometry
  let U := exactCollisionQuantumUnitaries N M
  let ψ₀ : ValueState (Fin N) (ZMod M) (Fin N → ZMod M) :=
    ket (Fin.ofNat N 0, (0 : ZMod M), fun _ => 0)
  let S := exactCollisionOutcomeSet N M
  have hnorm : ‖ψ₀‖ = 1 := norm_ket _
  have hstate (f : Fin N → ZMod M) :
      ∀ t : ℕ, t ≤ N →
        runValue addStep U ψ₀ f t =
          ket (Fin.ofNat N t, (0 : ZMod M), fun j : Fin N => if j.1 < t then f j else 0) := by
    intro t ht
    induction t with
    | zero =>
      simp only [runValue, U, exactCollisionQuantumUnitaries, ↓reduceIte,
        LinearIsometry.id_apply, ψ₀, Nat.not_lt_zero]
    | succ t ih =>
      have ht_lt : t < N := by omega
      rw [runValue, ih ht_lt.le]
      have hU : U (t + 1) = stepIso := by
        simp only [U, exactCollisionQuantumUnitaries, stepIso, stepPerm,
          Nat.succ_ne_zero, ↓reduceIte]
      rw [hU]
      -- First compute the effect of `valueOracle addStep f` on the computational-basis state.
      have hval : valueOracle addStep f
            (ket (Fin.ofNat N t, (0 : ZMod M), fun j : Fin N => if j.1 < t then f j else 0)) =
          ket (Fin.ofNat N t, f (Fin.ofNat N t),
            fun j : Fin N => if j.1 < t then f j else 0) := by
        ext ⟨i, v, w⟩
        rw [valueOracle_apply, addStep_apply]
        simp only [ket_apply, Prod.mk.injEq]
        by_cases hi : i = Fin.ofNat N t
        · subst hi
          by_cases hw : w = fun j : Fin N => if j.1 < t then f j else 0
          · subst hw
            simp only [true_and, and_true, sub_eq_zero]
          · simp only [hw, and_false, ↓reduceIte]
        · simp only [hi, false_and, ↓reduceIte]
      rw [hval]
      -- Next compute the effect of `stepIso` on `ket p`, which equals `ket (stepPerm p)`.
      have hstep : ∀ p, stepIso (ket p) = ket (stepPerm p) := fun p => by
        ext q
        change (ket p).ofLp (stepPerm.symm q) = (ket (stepPerm p)).ofLp q
        simp only [ket_apply, Equiv.symm_apply_eq]
      rw [hstep]
      congr 1
      have ht_val : (Fin.ofNat N t).1 = t := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt ht_lt]
      refine Prod.ext (hofNat_succ t) (Prod.ext ?_ ?_)
      · change (if (Fin.ofNat N t).1 < t then f (Fin.ofNat N t) else 0) = 0
        simp only [ht_val, lt_self_iff_false, ↓reduceIte]
      · funext j
        change Function.update (fun k : Fin N => if k.1 < t then f k else 0)
            (Fin.ofNat N t) (f (Fin.ofNat N t)) j =
          if j.1 < t + 1 then f j else 0
        by_cases hj : j = Fin.ofNat N t
        · subst hj
          rw [Function.update_self, ht_val]
          simp only [Nat.lt_succ_self, ↓reduceIte]
        · rw [Function.update_of_ne hj]
          have hj_ne : j.1 ≠ t := fun h => hj (Fin.ext (by rw [h, ht_val]))
          have hiff : j.1 < t ↔ j.1 < t + 1 := by omega
          simp only [hiff]
  have hfinal (f : Fin N → ZMod M) :
      runValue addStep U ψ₀ f N = ket (Fin.ofNat N N, (0 : ZMod M), f) := by
    have h := hstate f N le_rfl
    have hf : (fun j : Fin N => if j.1 < N then f j else 0) = f :=
      funext fun j => by simp only [j.2, ↓reduceIte]
    rwa [hf] at h
  have hprob (f : Fin N → ZMod M) :
      measureProb (runValue addStep U ψ₀ f N) S = if HasCollision f then 1 else 0 := by
    rw [hfinal f, measureProb]
    have hket (p : Fin N × ZMod M × (Fin N → ZMod M)) :
        ‖(ket (Fin.ofNat N N, (0 : ZMod M), f)).ofLp p‖ ^ 2 =
          if p = (Fin.ofNat N N, (0 : ZMod M), f) then 1 else 0 := by
      rw [ket_apply]
      split_ifs <;> simp
    simp_rw [hket]
    rw [Finset.sum_boole, Finset.filter_eq']
    by_cases hf : HasCollision f
    · have hmem : (Fin.ofNat N N, (0 : ZMod M), f) ∈ S := by
        simp only [S, exactCollisionOutcomeSet, mem_filter, mem_univ, true_and]
        exact hf
      simp only [hmem, hf, ↓reduceIte, card_singleton, Nat.cast_one]
    · have hmem : (Fin.ofNat N N, (0 : ZMod M), f) ∉ S := by
        simp only [S, exactCollisionOutcomeSet, mem_filter, mem_univ, true_and]
        exact hf
      simp only [hmem, hf, ↓reduceIte, card_empty, Nat.cast_zero]
  refine ⟨U, ψ₀, S, hnorm, fun f hf => ?_, fun f hf => ?_⟩
  · have hnc : ¬ HasCollision f := fun h => (hasCollision_iff_not_injective.mp h) hf
    simp [hprob f, hnc]
  · simp [hprob f, hf]

end NonVacuityWitnesses

end Cslib.Quantum
