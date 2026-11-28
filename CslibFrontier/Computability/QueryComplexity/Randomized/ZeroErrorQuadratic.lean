/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import CslibFrontier.Computability.DecisionTree.Certificate
import Mathlib.Tactic.Ring

/-!
# Quadratic relation between deterministic and zero-error randomized query complexity

For any total function `f : (ι → Bool) → β` on a finite coordinate domain `ι` with arbitrary
codomain `β`, the deterministic decision tree complexity `D(f)` is at most the square of the
zero-error (Las Vegas) randomized query complexity `R₀(f)`:

`R_ε(f) ≤ D(f) ≤ R₀(f)²`.

This extends the quadratic relation between deterministic complexity and certificate complexity
from Boolean-valued functions to arbitrary codomains `β` and connects certificate complexity to
zero-error expected randomized query complexity: every always-correct randomized decision tree
produces a certificate of size at most the executed query cost on every input, so `C(f) ≤ R₀(f)`,
and a two-parameter induction on the uniform certificate bound yields `D(f) ≤ C(f)²`.

## Main results

* `Cslib.QueryComplexity.certificateComplexity_le_zeroErrorComplexity`:
  `C(f) ≤ R₀(f)` for every Boolean function `f : BooleanFunction n`.
* `Cslib.DecisionTree.complexity_le_zeroErrorComplexity_sq`:
  `D(f) ≤ R₀(f)²` for every function `f : (ι → Bool) → β` on a finite coordinate type `ι`.
* `Cslib.QueryComplexity.randomizedComplexity_le_zeroErrorComplexity_sq`:
  `R_ε(f) ≤ R₀(f)²` for every error tolerance `ε : NNReal` and every `f : (ι → Bool) → β`.
-/

public section

open scoped NNReal

namespace Cslib

open Convexity Finset

section GeneralCertificate

variable {ι β : Type*}

/-- A set of coordinates `S` certifies `f` at `x` if agreeing with `x` on `S` determines `f`. -/
private def IsGeneralCert (f : (ι → Bool) → β) (x : ι → Bool) (S : Finset ι) : Prop :=
  ∀ y : ι → Bool, (∀ i ∈ S, y i = x i) → f y = f x

private theorem isGeneralCert_inter_nonempty [DecidableEq ι] {f : (ι → Bool) → β}
    {x w : ι → Bool} {S T : Finset ι} (hS : IsGeneralCert f x S) (hT : IsGeneralCert f w T)
    (hne : f x ≠ f w) : (T ∩ S).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  let u : ι → Bool := S.piecewise x w
  have huS : ∀ i ∈ S, u i = x i := fun i hi => by simp [u, hi]
  have huT : ∀ i ∈ T, u i = w i := fun i hi => by
    have hiS : i ∉ S := fun h => by
      have : i ∈ T ∩ S := mem_inter.mpr ⟨hi, h⟩
      rw [hemp] at this
      exact notMem_empty i this
    simp [u, hiS]
  exact hne ((hS u huS).symm.trans (hT u huT))

private theorem isGeneralCert_restrict [DecidableEq ι] {f : (ι → Bool) → β}
    {S T : Finset ι} {a z : ι → Bool} (hT : IsGeneralCert f (S.piecewise a z) T) :
    IsGeneralCert (fun y => f (S.piecewise a y)) z (T \ S) := by
  intro y hy
  refine hT (S.piecewise a y) fun i hi => ?_
  by_cases hiS : i ∈ S
  · simp [hiS]
  · simp [hiS, hy i (mem_sdiff.mpr ⟨hi, hiS⟩)]

/-- Two-parameter induction bounding deterministic decision tree complexity by `c * k` when every
input has a certificate of size at most `c` and every input with value other than `z₀` has a
certificate of size at most `k`. -/
private theorem complexity_le_mul_of_certs [Finite ι] (c : ℕ) :
    ∀ k : ℕ, ∀ (f : (ι → Bool) → β) (z₀ : β),
      (∀ x, ∃ S : Finset ι, #S ≤ c ∧ IsGeneralCert f x S) →
      (∀ y, f y ≠ z₀ → ∃ T : Finset ι, #T ≤ k ∧ IsGeneralCert f y T) →
      DecisionTree.complexity f ≤ c * k := by
  classical
  intro k
  induction k with
  | zero =>
    intro f z₀ _ hdiff
    refine (DecisionTree.complexity_eq_zero_iff.2 fun x y => ?_).trans_le (Nat.zero_le _)
    by_cases hex : ∃ w, f w ≠ z₀
    · obtain ⟨w, hfw⟩ := hex
      obtain ⟨T, hTcard, hT⟩ := hdiff w hfw
      have hTempty : T = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero hTcard)
      have hx : f x = f w := hT x fun _ hi => absurd hi (hTempty ▸ notMem_empty _)
      have hy : f y = f w := hT y fun _ hi => absurd hi (hTempty ▸ notMem_empty _)
      exact hx.trans hy.symm
    · push Not at hex
      exact (hex x).trans (hex y).symm
  | succ k ih =>
    intro f z₀ hall hdiff
    have hstep : ∀ (z₁ : β) (x₀ : ι → Bool), f x₀ = z₁ →
        (∀ y, f y ≠ z₁ → ∃ T : Finset ι, #T ≤ k + 1 ∧ IsGeneralCert f y T) →
        DecisionTree.complexity f ≤ c * (k + 1) := by
      intro z₁ x₀ hfx₀ hdiff₁
      obtain ⟨S, hScard, hS⟩ := hall x₀
      refine (DecisionTree.complexity_le_card_add S (d := c * k) fun a => ?_).trans ?_
      · refine ih (fun y => f (S.piecewise a y)) z₁ ?_ ?_
        · intro y
          obtain ⟨U, hUcard, hU⟩ := hall (S.piecewise a y)
          exact ⟨U \ S, (card_le_card sdiff_subset).trans hUcard, isGeneralCert_restrict hU⟩
        · intro y hfy
          obtain ⟨T, hTcard, hT⟩ := hdiff₁ (S.piecewise a y) hfy
          have hinter := isGeneralCert_inter_nonempty hS hT (by rw [hfx₀]; exact Ne.symm hfy)
          have hadd := card_sdiff_add_card_inter T S
          have hpos := card_pos.2 hinter
          exact ⟨T \ S, by omega, isGeneralCert_restrict hT⟩
      · calc #S + c * k ≤ c + c * k := Nat.add_le_add_right hScard _
          _ = c * (k + 1) := by ring
    by_cases hex : ∃ x₀, f x₀ = z₀
    · obtain ⟨x₀, hx₀⟩ := hex
      exact hstep z₀ x₀ hx₀ hdiff
    · push Not at hex
      exact hstep (f fun _ => false) (fun _ => false) rfl fun y _ => hdiff y (hex y)

/-- General-codomain certificate complexity at a single input `x`. -/
private noncomputable def generalCertAt (f : (ι → Bool) → β) (x : ι → Bool) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ι, #S ≤ k ∧ IsGeneralCert f x S}

/-- General-codomain certificate complexity `C(f) = max_x C(f, x)`. -/
private noncomputable def generalCert [Finite ι] (f : (ι → Bool) → β) : ℕ :=
  (@Finset.univ (ι → Bool) (Fintype.ofFinite _)).sup (generalCertAt f)

private theorem generalCertAt_le_generalCert [Finite ι] (f : (ι → Bool) → β) (x : ι → Bool) :
    generalCertAt f x ≤ generalCert f :=
  Finset.le_sup (f := generalCertAt f) (@Finset.mem_univ _ (Fintype.ofFinite _) x)

private theorem generalCert_le_zeroErrorComplexity [Finite ι] (f : (ι → Bool) → β) :
    (generalCert f : ℝ) ≤ QueryComplexity.zeroErrorComplexity f := by
  classical
  refine QueryComplexity.le_zeroErrorComplexity fun μ c hμ hc => ?_
  have hne : (@Finset.univ (ι → Bool) (Fintype.ofFinite _)).Nonempty :=
    ⟨fun _ => false, @Finset.mem_univ _ (Fintype.ofFinite _) _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup _ hne (generalCertAt f)
  rw [show generalCert f = generalCertAt f x from hx]
  have hcert_le : ∀ t ∈ μ.weights.support, generalCertAt f x ≤ t.cost x := by
    intro t ht
    have hcomp : t.Computes f := RandomizedDecisionTree.computes_zero_iff.1 hμ t ht
    refine Nat.sInf_le ⟨t.queries x, t.card_queries_le_cost x, fun y hy => ?_⟩
    rw [← hcomp y, ← hcomp x]
    exact t.eval_eq_of_forall_mem_queries hy
  calc (generalCertAt f x : ℝ)
      = μ.weights.sum fun _ w => w * (generalCertAt f x : ℝ) := by
        rw [← Finsupp.sum_mul, μ.total, one_mul]
    _ ≤ μ.weights.sum fun t w => w * (t.cost x : ℝ) :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hcert_le t ht)) (μ.weights_nonneg t)
    _ = μ.expectedCost x := (RandomizedDecisionTree.expectedCost_eq_sum μ x).symm
    _ ≤ c := hc x

end GeneralCertificate

namespace QueryComplexity

/-- Certificate complexity is bounded above by zero-error randomized query complexity:
`C(f) ≤ R₀(f)` for every Boolean function `f : BooleanFunction n`. -/
theorem certificateComplexity_le_zeroErrorComplexity {n : ℕ} (f : BooleanFunction n) :
    (certificateComplexity f : ℝ) ≤ zeroErrorComplexity f := by
  refine le_zeroErrorComplexity fun μ c hμ hc => ?_
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (certificateComplexityAt f)
  rw [show certificateComplexity f = certificateComplexityAt f x from hx]
  have hcert_le : ∀ t ∈ μ.weights.support, certificateComplexityAt f x ≤ t.cost x := by
    intro t ht
    have hcomp : t.Computes f := RandomizedDecisionTree.computes_zero_iff.1 hμ t ht
    refine (certificateComplexityAt_le (S := t.queries x) fun y hy => ?_).trans
      (t.card_queries_le_cost x)
    rw [← hcomp y, ← hcomp x]
    exact t.eval_eq_of_forall_mem_queries hy
  calc (certificateComplexityAt f x : ℝ)
      = μ.weights.sum fun _ w => w * (certificateComplexityAt f x : ℝ) := by
        rw [← Finsupp.sum_mul, μ.total, one_mul]
    _ ≤ μ.weights.sum fun t w => w * (t.cost x : ℝ) :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hcert_le t ht)) (μ.weights_nonneg t)
    _ = μ.expectedCost x := (RandomizedDecisionTree.expectedCost_eq_sum μ x).symm
    _ ≤ c := hc x

end QueryComplexity

namespace DecisionTree

/-- Deterministic decision tree complexity is at most the square of zero-error randomized query
complexity, `D(f) ≤ R₀(f)²`, for any function `f : (ι → Bool) → β` on a finite coordinate type `ι`
and arbitrary codomain `β`. -/
theorem complexity_le_zeroErrorComplexity_sq {ι β : Type*} [Finite ι] (f : (ι → Bool) → β) :
    (complexity f : ℝ) ≤ QueryComplexity.zeroErrorComplexity f ^ 2 := by
  classical
  have := Fintype.ofFinite ι
  have hall : ∀ x : ι → Bool, ∃ S : Finset ι, #S ≤ generalCert f ∧ IsGeneralCert f x S := by
    intro x
    have hne : {k : ℕ | ∃ S : Finset ι, #S ≤ k ∧ IsGeneralCert f x S}.Nonempty :=
      ⟨Fintype.card ι, Finset.univ, by simp, fun y hy => by
        have : y = x := funext fun i => hy i (mem_univ i)
        rw [this]⟩
    obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
    exact ⟨S, hScard.trans (generalCertAt_le_generalCert f x), hS⟩
  have hD : complexity f ≤ generalCert f ^ 2 := by
    simpa [sq] using complexity_le_mul_of_certs (generalCert f) (generalCert f) f
      (f fun _ => false) hall fun y _ => hall y
  have hD_real : (complexity f : ℝ) ≤ (generalCert f : ℝ) ^ 2 := by exact_mod_cast hD
  exact hD_real.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (generalCert_le_zeroErrorComplexity f) 2)

end DecisionTree

namespace QueryComplexity

/-- Bounded-error randomized decision tree complexity is at most the square of zero-error
randomized query complexity: `R_ε(f) ≤ R₀(f)²`. -/
theorem randomizedComplexity_le_zeroErrorComplexity_sq {ι β : Type*} [Finite ι]
    (ε : ℝ≥0) (f : (ι → Bool) → β) :
    (randomizedComplexity ε f : ℝ) ≤ zeroErrorComplexity f ^ 2 :=
  (Nat.cast_le.2 (DecisionTree.randomizedComplexity_le_complexity f)).trans
    (DecisionTree.complexity_le_zeroErrorComplexity_sq f)

end QueryComplexity

end Cslib
