module

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.KWiseIndependent

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Ring

/-!
# Quantum Query Indistinguishability for `k`-Wise Independent Hash Families

This module establishes basic expectation and quantum query indistinguishability results for
`k`-wise independent hash families (`Cslib.Probability.IsKWiseIndependentHash`).

Specifically, any function of a `k`-wise independent hash family restricted to at most `k` inputs
has the exact same expectation as under a uniformly random function, pointwise XOR masking on
Boolean vector spaces preserves `k`-wise independence, and any fixed unitary applied to a `q`-query
oracle state and measured on an `r`-query event yields identical average measurement probability
under a `(2 * q + r)`-wise independent hash family as under a truly uniform random oracle.

## Main results

* `CslibFrontier.Probability.KWiseIndependent.isKWiseIndependentHash_xorShift`: pointwise XOR
  masking on `Fin d → Bool` preserves `k`-wise independence.
* `CslibFrontier.Probability.KWiseIndependent.isKWiseIndependentHash_expect_eq_uniform`: any
  function of at most `k` coordinates of a `k`-wise independent family has the same expectation as
  under a uniformly random function.
* `CslibFrontier.Probability.KWiseIndependent.expect_measureProb_eq_uniform_of_kWiseIndependent`:
  `(2 * q + r)`-wise independent hash families are indistinguishable from uniform random oracles
  for any fixed unitary applied to a `q`-query quantum oracle state and measured on an `r`-query
  event.
-/

public section

noncomputable section

namespace CslibFrontier.Probability.KWiseIndependent

open Finset
open Cslib.Quantum Cslib.Probability
open scoped BigOperators ComplexConjugate

/-- Pointwise XOR with any fixed Boolean-vector map `H₀ : X → (Fin d → Bool)` preserves `k`-wise
independence. -/
theorem isKWiseIndependentHash_xorShift {ι X : Type*} [Fintype ι]
    {k d : ℕ} {h : ι → X → (Fin d → Bool)} (hh : IsKWiseIndependentHash k h)
    (H₀ : X → (Fin d → Bool)) :
    IsKWiseIndependentHash k (fun i x r => xor (H₀ x r) (h i x r)) where
  dens_filter_restrict_eq {T} hT y := by
    let y' : T → (Fin d → Bool) := fun x r => xor (H₀ x.1 r) (y x r)
    rw [← hh.dens_filter_restrict_eq hT y']
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Finset.restrict, y']
    constructor
    · intro hi x r
      have hx := hi x r
      rw [← hx]
      cases H₀ x.1 r <;> cases h i x.1 r <;> rfl
    · intro hi x r
      have hx := hi x r
      rw [hx]
      cases H₀ x.1 r <;> cases y x r <;> rfl

/-- Any function of the restriction of a `k`-wise independent family to at most `k` points has the
exact same expectation as under a uniformly random function. -/
theorem isKWiseIndependentHash_expect_eq_uniform {ι X Y 𝕜 : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Semifield 𝕜] [CharZero 𝕜] {k : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash k h) {T : Finset X} (hT : #T ≤ k) (F : (T → Y) → 𝕜) :
    𝔼 i : ι, F (T.restrict (h i)) = 𝔼 g : X → Y, F (T.restrict g) := by
  rw [hh.expect_restrict hT F,
    ← (isKWiseIndependentHash_id (X := X) (Y := Y) k).expect_restrict hT F]
  rfl

/-- `(2 * q + r)`-wise independent quantum query indistinguishability: let `U : ℂ^{S₀} ≃ₗᵢ ℂ^Ω` be
any fixed unitary independent of the oracle, let `ψ g ∈ ℂ^{S₀}` be a `q`-query oracle state (every
basis amplitude `(ψ g).ofLp s` depends only on `g` restricted to a set `Q s` of at most `q` inputs),
and let `E g ⊆ Ω` be an `r`-query event (membership `z ∈ E g` depends only on `g` restricted to a
set `R z` of at most `r` inputs). Then for any `(2 * q + r)`-wise independent hash family
`h : ι → X → Y`, the average measurement probability under `h` equals the average under a truly
uniform random oracle. -/
theorem expect_measureProb_eq_uniform_of_kWiseIndependent {ι X Y S₀ Ω : Type*}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype S₀] [Fintype Ω] [DecidableEq Ω]
    {k q r : ℕ} (hkr : 2 * q + r ≤ k)
    {h : ι → X → Y} (hh : IsKWiseIndependentHash k h)
    (U : EuclideanSpace ℂ S₀ ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ω)
    (ψ : (X → Y) → EuclideanSpace ℂ S₀)
    (Q : S₀ → Finset X) (hQ : ∀ s, #(Q s) ≤ q)
    (fψ : ∀ s : S₀, (Q s → Y) → ℂ)
    (hψ : ∀ (g : X → Y) (s : S₀), (ψ g).ofLp s = fψ s ((Q s).restrict g))
    (E : (X → Y) → Finset Ω)
    (R : Ω → Finset X) (hR : ∀ z, #(R z) ≤ r)
    (fE : ∀ z : Ω, (R z → Y) → Bool)
    (hE : ∀ (g : X → Y) (z : Ω), decide (z ∈ E g) = fE z ((R z).restrict g)) :
    (𝔼 i : ι, Cslib.Quantum.measureProb (U (ψ (h i))) (E (h i))) =
      𝔼 g : X → Y, Cslib.Quantum.measureProb (U (ψ g)) (E g) := by
  classical
  have hU_apply : ∀ (g : X → Y) (z : Ω),
      (U (ψ g)).ofLp z = ∑ s : S₀, (ψ g).ofLp s * (U (ket s)).ofLp z := by
    intro g z
    have hdecomp : ψ g = ∑ s : S₀, (ψ g).ofLp s • ket s :=
      (Cslib.Quantum.sum_smul_ket (ψ g)).symm
    conv_lhs => rw [hdecomp, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
  have hexpand : ∀ g : X → Y,
      ((Cslib.Quantum.measureProb (U (ψ g)) (E g) : ℝ) : ℂ) =
        ∑ z : Ω, ∑ s₁ : S₀, ∑ s₂ : S₀,
          ((U (ket s₁)).ofLp z * conj ((U (ket s₂)).ofLp z)) *
            ((if fE z ((R z).restrict g) then (1 : ℂ) else 0) *
              (fψ s₁ ((Q s₁).restrict g) * conj (fψ s₂ ((Q s₂).restrict g)))) := by
    intro g
    unfold Cslib.Quantum.measureProb
    have hfilt : (Finset.univ.filter fun z : Ω => z ∈ E g) = E g := by ext z; simp
    rw [Complex.ofReal_sum, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hdec : (if z ∈ E g then ((‖(U (ψ g)).ofLp z‖ ^ 2 : ℝ) : ℂ) else 0) =
        (if fE z ((R z).restrict g) then (1 : ℂ) else 0) *
          ((U (ψ g)).ofLp z * conj ((U (ψ g)).ofLp z)) := by
      rw [← hE g z, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      by_cases hz : z ∈ E g <;> simp [hz]
    rw [hdec, hU_apply g z, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [map_mul, hψ g s₁, hψ g s₂]
    ring
  have hC :
      (𝔼 i : ι, ((Cslib.Quantum.measureProb (U (ψ (h i))) (E (h i)) : ℝ) : ℂ)) =
        𝔼 g : X → Y, ((Cslib.Quantum.measureProb (U (ψ g)) (E g) : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [← Finset.mul_expect, ← Finset.mul_expect]
    congr 1
    let T : Finset X := R z ∪ Q s₁ ∪ Q s₂
    have hT : #T ≤ k := by
      have h1 : #(R z ∪ Q s₁ ∪ Q s₂) ≤ #(R z ∪ Q s₁) + #(Q s₂) := Finset.card_union_le _ _
      have h2 : #(R z ∪ Q s₁) ≤ #(R z) + #(Q s₁) := Finset.card_union_le _ _
      have hRz := hR z
      have hQ1 := hQ s₁
      have hQ2 := hQ s₂
      dsimp only [T]
      omega
    have hsubR : R z ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
    have hsub1 : Q s₁ ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
    have hsub2 : Q s₂ ⊆ T := Finset.subset_union_right
    let F : (T → Y) → ℂ := fun y =>
      (if fE z (fun x => y ⟨x.1, hsubR x.2⟩) then (1 : ℂ) else 0) *
        (fψ s₁ (fun x => y ⟨x.1, hsub1 x.2⟩) * conj (fψ s₂ (fun x => y ⟨x.1, hsub2 x.2⟩)))
    exact isKWiseIndependentHash_expect_eq_uniform hh hT F
  have hre := congrArg Complex.re hC
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re] at hre
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact hre

end CslibFrontier.Probability.KWiseIndependent
