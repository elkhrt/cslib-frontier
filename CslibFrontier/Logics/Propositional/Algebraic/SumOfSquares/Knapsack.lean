module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear sum-of-squares degree lower bound for Boolean knapsack

For `n ≥ 1` and `0 < ε < 1`, the Boolean knapsack constraint `∑_{j : Fin (2n)} x_j = n + ε`
together with the Boolean axioms `x_j^2 - x_j = 0` has no real `0/1` solution, yet admits a
degree-`2n` sum-of-squares pseudo-expectation (`knapsackPseudoExpectation`) and therefore has no
sum-of-squares refutation of degree at most `2n` (`not_refutableInDegree_knapsack`).

The construction defines the symmetric falling-factorial moment sequence
`e_t = k^{↓t} / N^{↓t}` (`knapsackMoment`) and extends `X ^ m ↦ e_{|supp(m)|}` linearly to a
functional on `MvPolynomial (Fin N) ℝ` (`knapsackFunctional`). This functional vanishes identically
on all multiples of the Boolean axioms `x_j^2 - x_j` and on all multiples `q * (k - ∑_j x_j)` with
`deg q < N`. On squares `s^2` of polynomials of degree at most `n`, nonnegativity follows from the
harmonic decomposition of functions on the Boolean lattice `Finset (Fin (2n))` with respect to the
raising and lowering operators, which diagonalizes the induced symmetric bilinear form with
strictly positive eigenvalues when `k = n + ε` (`0 < ε < 1`).

## Main definitions

* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.knapsackMoment`: the falling-factorial
  symmetric moment sequence `k^{↓t} / N^{↓t}`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.knapsackFunctional`: the symmetric
  linear functional `MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ` induced by `knapsackMoment`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.knapsackPseudoExpectation`: a
  degree-`2n` `Cslib.Logic.PL.SOS.PseudoExpectation` for the unit-coefficient subset-sum polynomial
  with target `n + ε` and Boolean axioms.

## Main results

* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.knapsackFunctional_one`:
  `knapsackFunctional N k 1 = 1`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.knapsackFunctional_mul_boolAxiom`:
  `knapsackFunctional` annihilates every multiple of a Boolean axiom.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.knapsackFunctional_mul_subsetSumPoly`:
  `knapsackFunctional` annihilates `p * subsetSumPoly (fun _ => 1) k` whenever `p.totalDegree < N`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.not_refutableInDegree_knapsack`:
  for `n ≥ 1` and `0 < ε < 1`, the unit-coefficient subset-sum polynomial with target `n + ε` and
  Boolean axioms has no sum-of-squares refutation of degree at most `2n`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

open MvPolynomial Cslib.Logic.PL

/-- Recursive symmetric moment sequence `e_t = k^{↓t} / N^{↓t}` for `t ≤ N` (and `0` for `t > N`).
-/
noncomputable def knapsackMoment (N : ℕ) (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => if t < N then ((k - (t : ℝ)) / ((N : ℝ) - (t : ℝ))) * knapsackMoment N k t else 0

/-- The zeroth moment equals `1`. -/
theorem knapsackMoment_zero (N : ℕ) (k : ℝ) : knapsackMoment N k 0 = 1 := by rfl

/-- Recurrence step for `knapsackMoment` when `t < N`. -/
theorem knapsackMoment_succ_of_lt {N : ℕ} {k : ℝ} {t : ℕ} (ht : t < N) :
    knapsackMoment N k (t + 1) =
      ((k - (t : ℝ)) / ((N : ℝ) - (t : ℝ))) * knapsackMoment N k t := by
  simp [knapsackMoment, ht]

private theorem knapsackMoment_closed_form {N : ℕ} {k : ℝ} :
    ∀ t ≤ N,
      knapsackMoment N k t =
        (∏ j ∈ Finset.range t, (k - (j : ℝ))) /
        (∏ j ∈ Finset.range t, ((N : ℝ) - (j : ℝ))) := by
  intro t
  induction t with
  | zero => intro _; simp [knapsackMoment]
  | succ t ih =>
    intro ht
    rw [knapsackMoment_succ_of_lt (Nat.lt_of_succ_le ht), ih (Nat.le_of_succ_le ht),
      Finset.prod_range_succ, Finset.prod_range_succ, div_mul_div_comm]
    congr 1 <;> ring

private theorem knapsackMoment_step {N : ℕ} {k : ℝ} {t : ℕ} (ht : t < N) :
    (t : ℝ) * knapsackMoment N k t + ((N : ℝ) - (t : ℝ)) * knapsackMoment N k (t + 1) =
      k * knapsackMoment N k t := by
  rw [knapsackMoment_succ_of_lt ht]
  have hne : ((N : ℝ) - (t : ℝ)) ≠ 0 := by
    have : (t : ℝ) < (N : ℝ) := by exact_mod_cast ht
    linarith
  field_simp
  ring

private theorem card_filter_not_fin {N : ℕ} (A : Finset (Fin N)) :
    ((Finset.univ.filter fun j : Fin N => j ∉ A).card : ℝ) = (N : ℝ) - (A.card : ℝ) := by
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun j => j ∈ A) (f := fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
  have hf : (Finset.univ.filter fun j : Fin N => j ∈ A).card = A.card := by
    congr 1; ext j; simp
  have hR : (A.card : ℝ) + ((Finset.univ.filter fun j : Fin N => j ∉ A).card : ℝ) = (N : ℝ) := by
    exact_mod_cast (by omega : A.card + (Finset.univ.filter fun j : Fin N => j ∉ A).card = N)
  linarith

/-- The symmetric linear functional sending each monomial `c * X^m` to
`c * knapsackMoment N k m.support.card`. -/
noncomputable def knapsackFunctional (N : ℕ) (k : ℝ) : MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m ∈ p.support, p.coeff m * knapsackMoment N k m.support.card
  map_add' p q := by
    classical
    have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hsub3 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hsub3 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset hsub1 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        Finset.sum_subset hsub2 (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (c • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0
      apply hm
      rw [MvPolynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- Evaluation of `knapsackFunctional` on a single monomial. -/
theorem knapsackFunctional_monomial {N : ℕ} {k : ℝ} (m : Fin N →₀ ℕ) (c : ℝ) :
    knapsackFunctional N k (monomial m c) = c * knapsackMoment N k m.support.card := by
  classical
  change ∑ s ∈ (monomial m c).support,
    (monomial m c).coeff s * knapsackMoment N k s.support.card = _
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- `knapsackFunctional` is normalized to take value `1` on `1`. -/
theorem knapsackFunctional_one {N : ℕ} {k : ℝ} : knapsackFunctional N k 1 = 1 := by
  rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', knapsackFunctional_monomial]
  simp [knapsackMoment]

/-- `knapsackFunctional` annihilates every multiple of a Boolean axiom `X j ^ 2 - X j`. -/
theorem knapsackFunctional_mul_boolAxiom {N : ℕ} {k : ℝ}
    (p : MvPolynomial (Fin N) ℝ) (j : Fin N) :
    knapsackFunctional N k (p * Algebraic.boolAxiom j) = 0 := by
  rw [Algebraic.boolAxiom]
  conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_sub, map_sub]
  have h2 : monomial m (p.coeff m) * X j ^ 2 =
      monomial (m + Finsupp.single j 2) (p.coeff m) := by
    rw [sq, X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      mul_one, ← Finsupp.single_add]
  have h1 : monomial m (p.coeff m) * X j =
      monomial (m + Finsupp.single j 1) (p.coeff m) := by
    rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hsupp : (m + Finsupp.single j 2).support = (m + Finsupp.single j 1).support := by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hv : j = v <;> simp [hv]
  rw [h2, h1, knapsackFunctional_monomial, knapsackFunctional_monomial, hsupp, sub_self]

/-- `knapsackFunctional` annihilates every multiple `p * subsetSumPoly (fun _ => 1) k` with
`p.totalDegree < N`. -/
theorem knapsackFunctional_mul_subsetSumPoly {N : ℕ} {k : ℝ} {p : MvPolynomial (Fin N) ℝ}
    (hp : p.totalDegree < N) :
    knapsackFunctional N k (p * Algebraic.subsetSumPoly (fun _ : Fin N => (1 : ℝ)) k) = 0 := by
  have hpoly : Algebraic.subsetSumPoly (fun _ : Fin N => (1 : ℝ)) k =
      -(∑ j : Fin N, X j - C k) := by
    simp [Algebraic.subsetSumPoly]
  rw [hpoly, mul_neg, map_neg, neg_eq_zero]
  conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmd : m.degree < N :=
    lt_of_le_of_lt
      ((Finsupp.degree_apply m).trans_le
        (Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hm)) hp
  have hcard_lt : m.support.card < N := by
    have hle : m.support.card ≤ m.degree := by
      rw [Finsupp.degree_apply]
      calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
        _ ≤ ∑ v ∈ m.support, m v :=
          Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    omega
  rw [mul_sub, Finset.mul_sum, map_sub, map_sum]
  have hterm : ∀ j : Fin N,
      knapsackFunctional N k (monomial m (p.coeff m) * X j) =
        p.coeff m * knapsackMoment N k (insert j m.support).card := fun j => by
    rw [X, MvPolynomial.monomial_mul_monomial, mul_one, knapsackFunctional_monomial]
    have hsupp : (m + Finsupp.single j 1).support = insert j m.support := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases hv : j = v
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    rw [hsupp]
  have hC : knapsackFunctional N k (monomial m (p.coeff m) * C k) =
      p.coeff m * k * knapsackMoment N k m.support.card := by
    rw [mul_comm, C_mul_monomial, knapsackFunctional_monomial]
    ring
  simp only [hterm, hC, ← Finset.mul_sum]
  have hsplit : ∑ j : Fin N, knapsackMoment N k (insert j m.support).card =
      (m.support.card : ℝ) * knapsackMoment N k m.support.card +
      ((N : ℝ) - (m.support.card : ℝ)) * knapsackMoment N k (m.support.card + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j ∈ m.support)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∈ m.support),
        knapsackMoment N k (insert j m.support).card =
        (m.support.card : ℝ) * knapsackMoment N k m.support.card := by
      have hf : Finset.univ.filter (fun j : Fin N => j ∈ m.support) = m.support := by
        ext j; simp
      rw [hf]
      calc ∑ j ∈ m.support, knapsackMoment N k (insert j m.support).card
          = ∑ _j ∈ m.support, knapsackMoment N k m.support.card :=
            Finset.sum_congr rfl fun j hj => by rw [Finset.insert_eq_of_mem hj]
        _ = (m.support.card : ℝ) * knapsackMoment N k m.support.card := by simp
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ m.support),
        knapsackMoment N k (insert j m.support).card =
        ((N : ℝ) - (m.support.card : ℝ)) * knapsackMoment N k (m.support.card + 1) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ m.support),
            knapsackMoment N k (insert j m.support).card
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => j ∉ m.support),
              knapsackMoment N k (m.support.card + 1) :=
            Finset.sum_congr rfl fun j hj => by
              rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
        _ = ((Finset.univ.filter (fun j : Fin N => j ∉ m.support)).card : ℝ) *
              knapsackMoment N k (m.support.card + 1) := by simp
        _ = ((N : ℝ) - (m.support.card : ℝ)) * knapsackMoment N k (m.support.card + 1) := by
            rw [card_filter_not_fin]
    rw [h1, h2]
  rw [hsplit, knapsackMoment_step hcard_lt]
  ring

section HarmonicPositivity

private noncomputable def mlinCoeff {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (A : Finset (Fin N)) :
    ℝ :=
  ∑ m ∈ p.support.filter (fun m => m.support = A), p.coeff m

private noncomputable def momentBilin (N : ℕ) (k : ℝ) (f g : Finset (Fin N) → ℝ) : ℝ :=
  ∑ A : Finset (Fin N), ∑ B : Finset (Fin N), f A * g B * knapsackMoment N k (A ∪ B).card

private theorem functional_sq_eq_momentBilin {N : ℕ} {k : ℝ} (p : MvPolynomial (Fin N) ℝ) :
    knapsackFunctional N k (p ^ 2) = momentBilin N k (mlinCoeff p) (mlinCoeff p) := by
  classical
  have hsq : p ^ 2 = ∑ m₁ ∈ p.support, ∑ m₂ ∈ p.support,
      monomial (m₁ + m₂) (p.coeff m₁ * p.coeff m₂) := by
    rw [sq]
    conv_lhs => arg 1; rw [p.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    conv_lhs => arg 2; rw [p.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hsq, map_sum]
  have hinner : ∀ m₁ ∈ p.support,
      knapsackFunctional N k (∑ m₂ ∈ p.support, monomial (m₁ + m₂) (p.coeff m₁ * p.coeff m₂)) =
        ∑ m₂ ∈ p.support,
          p.coeff m₁ * p.coeff m₂ * knapsackMoment N k (m₁.support ∪ m₂.support).card := by
    intro m₁ _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [knapsackFunctional_monomial]
    have hsupp : (m₁ + m₂).support = m₁.support ∪ m₂.support := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
      omega
    rw [hsupp]
  rw [Finset.sum_congr rfl hinner]
  have hgroup : ∀ (F : Finset (Fin N) → ℝ),
      ∑ m ∈ p.support, p.coeff m * F m.support =
        ∑ A : Finset (Fin N), mlinCoeff p A * F A := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin N →₀ ℕ => m.support)
      (t := (Finset.univ : Finset (Finset (Fin N)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mlinCoeff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]
  calc ∑ m₁ ∈ p.support, ∑ m₂ ∈ p.support,
          p.coeff m₁ * p.coeff m₂ * knapsackMoment N k (m₁.support ∪ m₂.support).card
      = ∑ m₁ ∈ p.support, p.coeff m₁ *
          (∑ m₂ ∈ p.support, p.coeff m₂ * knapsackMoment N k (m₁.support ∪ m₂.support).card) :=
        Finset.sum_congr rfl fun m₁ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ => by ring
    _ = ∑ A : Finset (Fin N), mlinCoeff p A *
          (∑ m₂ ∈ p.support, p.coeff m₂ * knapsackMoment N k (A ∪ m₂.support).card) :=
        hgroup (fun A => ∑ m₂ ∈ p.support, p.coeff m₂ * knapsackMoment N k (A ∪ m₂.support).card)
    _ = ∑ A : Finset (Fin N), mlinCoeff p A *
          (∑ B : Finset (Fin N), mlinCoeff p B * knapsackMoment N k (A ∪ B).card) :=
        Finset.sum_congr rfl fun A _ => by rw [hgroup (fun B => knapsackMoment N k (A ∪ B).card)]
    _ = momentBilin N k (mlinCoeff p) (mlinCoeff p) := by
        unfold momentBilin
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring

private theorem momentBilin_symm {N : ℕ} {k : ℝ} (f g : Finset (Fin N) → ℝ) :
    momentBilin N k f g = momentBilin N k g f := by
  unfold momentBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.union_comm]; ring

private theorem momentBilin_zero_left {N : ℕ} {k : ℝ} (g : Finset (Fin N) → ℝ) :
    momentBilin N k 0 g = 0 := by simp [momentBilin]

private theorem momentBilin_zero_right {N : ℕ} {k : ℝ} (f : Finset (Fin N) → ℝ) :
    momentBilin N k f 0 = 0 := by simp [momentBilin]

private theorem momentBilin_add_left {N : ℕ} {k : ℝ} (f₁ f₂ g : Finset (Fin N) → ℝ) :
    momentBilin N k (f₁ + f₂) g = momentBilin N k f₁ g + momentBilin N k f₂ g := by
  unfold momentBilin; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem momentBilin_smul_left {N : ℕ} {k : ℝ} (c : ℝ) (f g : Finset (Fin N) → ℝ) :
    momentBilin N k (c • f) g = c * momentBilin N k f g := by
  unfold momentBilin
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem momentBilin_smul_right {N : ℕ} {k : ℝ} (c : ℝ) (f g : Finset (Fin N) → ℝ) :
    momentBilin N k f (c • g) = c * momentBilin N k f g := by
  rw [momentBilin_symm, momentBilin_smul_left, momentBilin_symm]

private theorem momentBilin_sum_left {α : Type*} {N : ℕ} {k : ℝ} (s : Finset α)
    (F : α → Finset (Fin N) → ℝ) (g : Finset (Fin N) → ℝ) :
    momentBilin N k (∑ a ∈ s, F a) g = ∑ a ∈ s, momentBilin N k (F a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [momentBilin]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, momentBilin_add_left, ih]

private theorem momentBilin_sum_right {α : Type*} {N : ℕ} {k : ℝ} (s : Finset α)
    (f : Finset (Fin N) → ℝ) (G : α → Finset (Fin N) → ℝ) :
    momentBilin N k f (∑ a ∈ s, G a) = ∑ a ∈ s, momentBilin N k f (G a) := by
  rw [momentBilin_symm, momentBilin_sum_left]
  exact Finset.sum_congr rfl fun _ _ => momentBilin_symm _ _

private def downOp {N : ℕ} (f : Finset (Fin N) → ℝ) : Finset (Fin N) → ℝ :=
  fun A => ∑ j ∈ Finset.univ.filter (fun j => j ∉ A), f (insert j A)

private def upOp {N : ℕ} (f : Finset (Fin N) → ℝ) : Finset (Fin N) → ℝ :=
  fun B => ∑ j ∈ B, f (B.erase j)

private def IsHomog {N : ℕ} (t : ℕ) (f : Finset (Fin N) → ℝ) : Prop :=
  ∀ A : Finset (Fin N), A.card ≠ t → f A = 0

private theorem downOp_zero {N : ℕ} : downOp (0 : Finset (Fin N) → ℝ) = 0 := by
  ext A; simp [downOp]

private theorem downOp_add {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    downOp (f + g) = downOp f + downOp g := by
  ext A; simp [downOp, Finset.sum_add_distrib]

private theorem downOp_sub {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    downOp (f - g) = downOp f - downOp g := by
  ext A; simp [downOp, Finset.sum_sub_distrib]

private theorem downOp_smul {N : ℕ} (c : ℝ) (f : Finset (Fin N) → ℝ) :
    downOp (c • f) = c • downOp f := by
  ext A; simp [downOp, Finset.mul_sum]

private theorem upOp_add {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    upOp (f + g) = upOp f + upOp g := by
  ext B; simp [upOp, Finset.sum_add_distrib]

private theorem upOp_smul {N : ℕ} (c : ℝ) (f : Finset (Fin N) → ℝ) :
    upOp (c • f) = c • upOp f := by
  ext B; simp [upOp, Finset.mul_sum]

private theorem isHomog_upOp {N t : ℕ} {f : Finset (Fin N) → ℝ} (hf : IsHomog t f) :
    IsHomog (t + 1) (upOp f) := by
  intro B hB
  refine Finset.sum_eq_zero fun j hj => hf (B.erase j) ?_
  have := Finset.card_erase_add_one hj
  omega

private theorem isHomog_upOp_iter {N t : ℕ} :
    ∀ (a : ℕ) {f : Finset (Fin N) → ℝ}, IsHomog t f → IsHomog (t + a) (upOp^[a] f) := by
  intro a
  induction a with
  | zero => intro f hf; simpa using hf
  | succ a ih =>
    intro f hf
    rw [Function.iterate_succ_apply']
    have h1 := isHomog_upOp (ih hf)
    simpa [Nat.add_assoc] using h1

private theorem isHomog_downOp {N t : ℕ} {f : Finset (Fin N) → ℝ} (hf : IsHomog (t + 1) f) :
    IsHomog t (downOp f) := by
  intro A hA
  refine Finset.sum_eq_zero fun j hj => hf (insert j A) ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
  omega

private theorem sum_upOp_mul {N : ℕ} (f g : Finset (Fin N) → ℝ) :
    ∑ B : Finset (Fin N), upOp f B * g B = ∑ A : Finset (Fin N), f A * downOp g A := by
  have hL : ∑ B : Finset (Fin N), upOp f B * g B =
      ∑ j : Fin N, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin N) => j ∈ B),
        f (B.erase j) * g B := by
    calc ∑ B : Finset (Fin N), (∑ j ∈ B, f (B.erase j)) * g B
        = ∑ B : Finset (Fin N), ∑ j : Fin N, if j ∈ B then f (B.erase j) * g B else 0 :=
          Finset.sum_congr rfl fun B _ => by
            rw [Finset.sum_mul, ← Finset.sum_filter]
            congr 1; ext j; simp
      _ = ∑ j : Fin N, ∑ B : Finset (Fin N), if j ∈ B then f (B.erase j) * g B else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
  have hR : ∑ A : Finset (Fin N), f A * downOp g A =
      ∑ j : Fin N, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => j ∉ A),
        f A * g (insert j A) := by
    calc ∑ A : Finset (Fin N), f A * (∑ j ∈ Finset.univ.filter (fun j => j ∉ A), g (insert j A))
        = ∑ A : Finset (Fin N), ∑ j : Fin N, if j ∉ A then f A * g (insert j A) else 0 :=
          Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ A : Finset (Fin N), if j ∉ A then f A * g (insert j A) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_nbij' (fun B => B.erase j) (fun A => insert j A) ?_ ?_ ?_ ?_ ?_
  · intro B hB; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase j B⟩
  · intro A hA; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self j A⟩
  · intro B hB; exact Finset.insert_erase (Finset.mem_filter.1 hB).2
  · intro A hA; exact Finset.erase_insert (Finset.mem_filter.1 hA).2
  · intro B hB; rw [Finset.insert_erase (Finset.mem_filter.1 hB).2]

private theorem downOp_upOp_sub_upOp_downOp {N : ℕ} (f : Finset (Fin N) → ℝ) (A : Finset (Fin N)) :
    downOp (upOp f) A - upOp (downOp f) A = ((N : ℝ) - 2 * (A.card : ℝ)) * f A := by
  let Ac := Finset.univ.filter fun j : Fin N => j ∉ A
  have h1 : downOp (upOp f) A =
      (Ac.card : ℝ) * f A + ∑ j ∈ Ac, ∑ i ∈ A, f (insert j (A.erase i)) := by
    change ∑ j ∈ Ac, ∑ i ∈ insert j A, f ((insert j A).erase i) = _
    have hsplit : ∀ j ∈ Ac, ∑ i ∈ insert j A, f ((insert j A).erase i) =
        f A + ∑ i ∈ A, f (insert j (A.erase i)) := by
      intro j hj
      have hjA : j ∉ A := (Finset.mem_filter.1 hj).2
      rw [Finset.sum_insert hjA, Finset.erase_insert hjA]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : j ≠ i := fun h => hjA (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have h2 : upOp (downOp f) A =
      (A.card : ℝ) * f A + ∑ i ∈ A, ∑ j ∈ Ac, f (insert j (A.erase i)) := by
    change ∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A.erase i),
      f (insert j (A.erase i)) = _
    have hsplit : ∀ i ∈ A,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ A.erase i), f (insert j (A.erase i)) =
          f A + ∑ j ∈ Ac, f (insert j (A.erase i)) := by
      intro i hi
      have hfilt : Finset.univ.filter (fun j => j ∉ A.erase i) = insert i Ac := by
        ext j
        simp only [Ac, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
          Finset.mem_erase, not_and_or, not_not]
      have hiAc : i ∉ Ac := fun h => (Finset.mem_filter.1 h).2 hi
      rw [hfilt, Finset.sum_insert hiAc, Finset.insert_erase hi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have hAc_card : (Ac.card : ℝ) = (N : ℝ) - (A.card : ℝ) := card_filter_not_fin A
  rw [h1, h2, Finset.sum_comm (s := A) (t := Ac), hAc_card]
  ring

private theorem exists_homog_downOp_upOp_eq {N t : ℕ} (ht : 2 * t < N)
    {b : Finset (Fin N) → ℝ} (hb : IsHomog t b) :
    ∃ g : Finset (Fin N) → ℝ, IsHomog t g ∧ downOp (upOp g) = b := by
  let V : Submodule ℝ (Finset (Fin N) → ℝ) :=
    { carrier := {f | IsHomog t f}
      add_mem' := fun ha hb A hA => by simp [ha A hA, hb A hA]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ hf A hA => by simp [hf A hA] }
  let L : V →ₗ[ℝ] V :=
    { toFun := fun g => ⟨downOp (upOp g.1), isHomog_downOp (isHomog_upOp g.2)⟩
      map_add' := fun _ _ => by ext A; simp [upOp_add, downOp_add]
      map_smul' := fun _ _ => by ext A; simp [upOp_smul, downOp_smul] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 : downOp (upOp g.1) = 0 := congrArg Subtype.val hg
    have hquad : ∑ A : Finset (Fin N), g.1 A * downOp (upOp g.1) A = 0 := by simp [h0]
    have hcomm : ∑ A : Finset (Fin N), g.1 A * downOp (upOp g.1) A =
        (∑ A : Finset (Fin N), (downOp g.1 A) ^ 2) +
        ((N : ℝ) - 2 * (t : ℝ)) * ∑ A : Finset (Fin N), (g.1 A) ^ 2 := by
      have hsub : ∑ A : Finset (Fin N), g.1 A * downOp (upOp g.1) A -
          ∑ A : Finset (Fin N), g.1 A * upOp (downOp g.1) A =
          ((N : ℝ) - 2 * (t : ℝ)) * ∑ A : Finset (Fin N), (g.1 A) ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases hA : A.card = t
        · have h := downOp_upOp_sub_upOp_downOp g.1 A
          rw [hA] at h
          linear_combination g.1 A * h
        · have hg0 : g.1 A = 0 := g.2 A hA
          simp [hg0]
      have hadj : ∑ A : Finset (Fin N), g.1 A * upOp (downOp g.1) A =
          ∑ A : Finset (Fin N), (downOp g.1 A) ^ 2 := by
        calc ∑ A : Finset (Fin N), g.1 A * upOp (downOp g.1) A
            = ∑ A : Finset (Fin N), upOp (downOp g.1) A * g.1 A :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ A : Finset (Fin N), downOp g.1 A * downOp g.1 A := sum_upOp_mul _ _
          _ = ∑ A : Finset (Fin N), (downOp g.1 A) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => (sq _).symm
      linarith
    have hcoeff_pos : (0 : ℝ) < (N : ℝ) - 2 * (t : ℝ) := by
      have : 2 * (t : ℝ) < (N : ℝ) := by exact_mod_cast ht
      linarith
    have hsum1_nn : 0 ≤ ∑ A : Finset (Fin N), (downOp g.1 A) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_nn : 0 ≤ ∑ A : Finset (Fin N), (g.1 A) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_zero : ∑ A : Finset (Fin N), (g.1 A) ^ 2 = 0 := by nlinarith
    ext A
    have hsq0 : (g.1 A) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum2_zero A (Finset.mem_univ A)
    exact sq_eq_zero_iff.1 hsq0
  obtain ⟨⟨g, hg⟩, hLg⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨b, hb⟩
  exact ⟨g, hg, congrArg Subtype.val hLg⟩

private theorem exists_harmonic_decomp {N : ℕ} :
    ∀ t : ℕ, 2 * t ≤ N → ∀ f : Finset (Fin N) → ℝ, IsHomog t f →
      ∃ h : ℕ → (Finset (Fin N) → ℝ),
        (∀ r ≤ t, IsHomog r (h r) ∧ downOp (h r) = 0) ∧
        f = ∑ r ∈ Finset.range (t + 1), upOp^[t - r] (h r) := by
  intro t
  induction t with
  | zero =>
    intro _ f hf
    refine ⟨fun _ => f, fun r hr => ?_, by simp⟩
    have hr0 : r = 0 := by omega
    subst hr0
    refine ⟨hf, ?_⟩
    ext A
    refine Finset.sum_eq_zero fun j hj => hf (insert j A) ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
    omega
  | succ t ih =>
    intro ht f hf
    obtain ⟨g, hg, hDUg⟩ := exists_homog_downOp_upOp_eq (by omega : 2 * t < N) (isHomog_downOp hf)
    obtain ⟨h₀, hh₀, hg_eq⟩ := ih (by omega) g hg
    let h_top : Finset (Fin N) → ℝ := f - upOp g
    have hh_top_hom : IsHomog (t + 1) h_top := fun A hA => by
      simp [h_top, hf A hA, isHomog_upOp hg A hA]
    have hh_top_ker : downOp h_top = 0 := by simp [h_top, downOp_sub, hDUg]
    refine ⟨fun r => if r = t + 1 then h_top else h₀ r, fun r hr => ?_, ?_⟩
    · by_cases hrt : r = t + 1
      · subst hrt; simp [hh_top_hom, hh_top_ker]
      · simp only [ite_eq_right hrt]; exact hh₀ r (by omega)
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Function.iterate_zero_apply, ↓reduceIte]
      have hup_sum : upOp g = ∑ r ∈ Finset.range (t + 1),
          upOp^[t + 1 - r] (if r = t + 1 then h_top else h₀ r) := by
        rw [hg_eq]
        have hup_finset : ∀ (s : Finset ℕ) (F : ℕ → Finset (Fin N) → ℝ),
            upOp (∑ r ∈ s, F r) = ∑ r ∈ s, upOp (F r) := by
          intro s F
          induction s using Finset.induction_on with
          | empty => ext B; simp [upOp]
          | insert a s' ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, upOp_add, ihs]
        rw [hup_finset]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r < t + 1 := Finset.mem_range.1 hr
        rw [ite_eq_right (by omega), show t + 1 - r = (t - r) + 1 by omega,
          Function.iterate_succ_apply']
      rw [← hup_sum]
      simp [h_top]

private theorem momentBilin_upOp_left {N t s : ℕ} {k : ℝ} (hts : t + s < N)
    {f g : Finset (Fin N) → ℝ} (hf : IsHomog t f) (hg : IsHomog s g) :
    momentBilin N k (upOp f) g = (k - (t : ℝ)) * momentBilin N k f g := by
  have h1 : momentBilin N k (upOp f) g =
      ∑ A : Finset (Fin N), ∑ C : Finset (Fin N), f A * g C *
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ A), knapsackMoment N k (insert j (A ∪ C)).card) :=
    by
    unfold momentBilin
    calc ∑ B : Finset (Fin N), ∑ C : Finset (Fin N),
            upOp f B * g C * knapsackMoment N k (B ∪ C).card
        = ∑ C : Finset (Fin N), ∑ B : Finset (Fin N),
            upOp f B * (g C * knapsackMoment N k (B ∪ C).card) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ C : Finset (Fin N), ∑ A : Finset (Fin N),
            f A * downOp (fun B => g C * knapsackMoment N k (B ∪ C).card) A :=
          Finset.sum_congr rfl fun C _ =>
            sum_upOp_mul f (fun B => g C * knapsackMoment N k (B ∪ C).card)
      _ = ∑ A : Finset (Fin N), ∑ C : Finset (Fin N),
            f A * ∑ j ∈ Finset.univ.filter (fun j => j ∉ A),
              g C * knapsackMoment N k (insert j A ∪ C).card := by
            simp only [downOp]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by
            rw [← Finset.mul_sum]; simp only [Finset.insert_union]; ring
  rw [h1]
  unfold momentBilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hA : A.card = t
  · by_cases hC : C.card = s
    · let W := A ∪ C
      have hW_lt : W.card < N := by
        dsimp only [W]; have hle := Finset.card_union_le A C; omega
      have hfull : ∑ j : Fin N, knapsackMoment N k (insert j W).card =
          k * knapsackMoment N k W.card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j ∈ W)]
        have hW1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∈ W),
            knapsackMoment N k (insert j W).card = (W.card : ℝ) * knapsackMoment N k W.card := by
          have hfW : Finset.univ.filter (fun j : Fin N => j ∈ W) = W := by ext j; simp
          rw [hfW]
          calc ∑ j ∈ W, knapsackMoment N k (insert j W).card
              = ∑ _j ∈ W, knapsackMoment N k W.card :=
                Finset.sum_congr rfl fun j hj => by rw [Finset.insert_eq_of_mem hj]
            _ = (W.card : ℝ) * knapsackMoment N k W.card := by simp
        have hW2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
            knapsackMoment N k (insert j W).card =
            ((N : ℝ) - (W.card : ℝ)) * knapsackMoment N k (W.card + 1) := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
                knapsackMoment N k (insert j W).card
              = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
                  knapsackMoment N k (W.card + 1) :=
                Finset.sum_congr rfl fun j hj => by
                  rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]
            _ = ((Finset.univ.filter (fun j : Fin N => j ∉ W)).card : ℝ) *
                  knapsackMoment N k (W.card + 1) := by simp
            _ = ((N : ℝ) - (W.card : ℝ)) * knapsackMoment N k (W.card + 1) := by
                rw [card_filter_not_fin]
        rw [hW1, hW2, knapsackMoment_step hW_lt]
      have hA_part : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∈ A),
          knapsackMoment N k (insert j W).card = (t : ℝ) * knapsackMoment N k W.card := by
        have hfA : Finset.univ.filter (fun j : Fin N => j ∈ A) = A := by ext j; simp
        rw [hfA]
        calc ∑ j ∈ A, knapsackMoment N k (insert j W).card
            = ∑ _j ∈ A, knapsackMoment N k W.card :=
              Finset.sum_congr rfl fun j hj => by
                rw [Finset.insert_eq_of_mem (Finset.mem_union_left C hj)]
          _ = (t : ℝ) * knapsackMoment N k W.card := by simp [hA]
      have hsplitA := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j => j ∈ A) (f := fun j => knapsackMoment N k (insert j W).card)
      have hAc_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ A),
          knapsackMoment N k (insert j W).card = (k - (t : ℝ)) * knapsackMoment N k W.card := by
        linarith
      rw [show (∑ j ∈ Finset.univ.filter (fun j => j ∉ A),
            knapsackMoment N k (insert j (A ∪ C)).card) =
          (k - (t : ℝ)) * knapsackMoment N k (A ∪ C).card from hAc_sum]
      ring
    · rw [hg C hC]; ring
  · rw [hf A hA]; ring

private theorem momentBilin_upOp_iter_left {N r s : ℕ} {k : ℝ} :
    ∀ (a : ℕ), r + a + s ≤ N → ∀ {f g : Finset (Fin N) → ℝ},
      IsHomog r f → IsHomog s g →
      momentBilin N k (upOp^[a] f) g =
        (∏ j ∈ Finset.range a, (k - ((r + j : ℕ) : ℝ))) * momentBilin N k f g := by
  intro a
  induction a with
  | zero => intro _ _ _ _ _; simp
  | succ a ih =>
    intro hle f g hf hg
    rw [Function.iterate_succ_apply',
      momentBilin_upOp_left (t := r + a) (s := s) (by omega) (isHomog_upOp_iter a hf) hg,
      ih (by omega) hf hg, Finset.prod_range_succ]
    ring

private theorem harmonic_sum_superset_eq_zero {N r : ℕ} {h : Finset (Fin N) → ℝ}
    (hh : IsHomog r h) (hker : downOp h = 0) :
    ∀ (d : ℕ) (W : Finset (Fin N)), W.card + d + 1 = r →
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A = 0 := by
  intro d
  induction d with
  | zero =>
    intro W hW
    have h0 : downOp h W = 0 := by rw [hker]; rfl
    have heq : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A = downOp h W := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun A => W ⊆ A)
        (fun A : Finset (Fin N) => A.card = r)]
      have hrest : ∑ A ∈ (Finset.univ.filter fun A => W ⊆ A).filter (fun A => A.card ≠ r),
          h A = 0 :=
        Finset.sum_eq_zero fun A hA => hh A (Finset.mem_filter.1 hA).2
      rw [hrest, add_zero, downOp]
      symm
      refine Finset.sum_nbij (fun j => insert j W) ?_ ?_ ?_ ?_
      · intro j hj
        have hjW : j ∉ W := (Finset.mem_filter.1 hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_insert j W, by rw [Finset.card_insert_of_notMem hjW]; omega⟩
      · intro j₁ hj₁ j₂ _ heq
        dsimp only at heq
        have h1 : j₁ ∉ W := (Finset.mem_filter.1 hj₁).2
        have hmem : j₁ ∈ insert j₂ W := heq ▸ Finset.mem_insert_self j₁ W
        exact (Finset.mem_insert.1 hmem).resolve_right h1
      · intro A hA
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        obtain ⟨hWA, hAr⟩ := hA
        have hcard : (A \ W).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hWA]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (A \ W).card)
        obtain ⟨hjA, hjW⟩ := Finset.mem_sdiff.1 hj
        refine ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjW⟩), ?_⟩
        exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2 ⟨hjA, hWA⟩)
          (by rw [Finset.card_insert_of_notMem hjW]; omega)
      · intro _ _; rfl
    rw [heq, h0]
  | succ d ih =>
    intro W hW
    have hdouble : ((d + 2 : ℕ) : ℝ) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A := by
      have hswap :
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A),
            ((A \ W).card : ℝ) * h A := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A
            = ∑ j : Fin N, ∑ A : Finset (Fin N),
                if j ∉ W ∧ insert j W ⊆ A then h A else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j ∉ W
              · simp [hj, Finset.sum_filter]
              · simp [hj]
          _ = ∑ A : Finset (Fin N), ∑ j : Fin N,
                if j ∉ W ∧ insert j W ⊆ A then h A else 0 := Finset.sum_comm
          _ = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A),
                ((A \ W).card : ℝ) * h A := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun A _ => ?_
              by_cases hWA : W ⊆ A
              · rw [ite_eq_left hWA]
                have hf : Finset.univ.filter (fun j : Fin N => j ∉ W ∧ insert j W ⊆ A) =
                    A \ W := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
                    Finset.insert_subset_iff]
                  exact ⟨fun ⟨hjW, hjA, _⟩ => ⟨hjA, hjW⟩, fun ⟨hjA, hjW⟩ => ⟨hjW, hjA, hWA⟩⟩
                rw [← Finset.sum_filter, hf]
                simp
              · rw [ite_eq_right hWA]
                refine Finset.sum_eq_zero fun j _ => ?_
                rw [ite_eq_right]
                intro ⟨_, hsub⟩
                exact hWA ((Finset.subset_insert j W).trans hsub)
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      by_cases hAr : A.card = r
      · have hWA : W ⊆ A := (Finset.mem_filter.1 hA).2
        have hsdiff : (A \ W).card = d + 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hWA]; omega
        rw [hsdiff]
      · rw [hh A hAr, mul_zero, mul_zero]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A = 0 :=
      Finset.sum_eq_zero fun j hj => ih (insert j W) (by
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]; omega)
    rw [hzero] at hdouble
    exact (mul_eq_zero.1 hdouble).resolve_left (by positivity)

private def binomInvCoeff (F : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (u + 1), (-1 : ℝ) ^ (u - j) * (Nat.choose u j : ℝ) * F j

private theorem binom_inversion_nat (F : ℕ → ℝ) (t : ℕ) :
    ∑ u ∈ Finset.range (t + 1), (Nat.choose t u : ℝ) * binomInvCoeff F u = F t := by
  have hinner : ∀ u ∈ Finset.range (t + 1),
      (Nat.choose t u : ℝ) * binomInvCoeff F u =
        ∑ j ∈ Finset.range (t + 1),
          if j ≤ u then (-1 : ℝ) ^ (u - j) * (Nat.choose t u : ℝ) * (Nat.choose u j : ℝ) * F j
          else 0 := by
    intro u hu
    unfold binomInvCoeff
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (t + 1)).filter (fun j => j ≤ u) = Finset.range (u + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (∑ u ∈ Finset.range (t + 1),
        if j ≤ u then (-1 : ℝ) ^ (u - j) * (Nat.choose t u : ℝ) * (Nat.choose u j : ℝ) * F j
        else 0) = if j = t then F t else 0 := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Finset.sum_filter]
    have hreindex :
        ∑ u ∈ (Finset.range (t + 1)).filter (fun u => j ≤ u),
          (-1 : ℝ) ^ (u - j) * (Nat.choose t u : ℝ) * (Nat.choose u j : ℝ) * F j =
        (Nat.choose t j : ℝ) * F j *
          ∑ v ∈ Finset.range (t - j + 1), (-1 : ℝ) ^ v * (Nat.choose (t - j) v : ℝ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun v => j + v) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; omega
      · intro v₁ _ v₂ _ h; dsimp only at h; omega
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu
        exact ⟨u - j, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp only; omega⟩
      · intro v hv
        have hv' : v ≤ t - j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)
        have hmul : Nat.choose t (j + v) * Nat.choose (j + v) j =
            Nat.choose t j * Nat.choose (t - j) v := by
          have h1 := Nat.choose_mul (n := t) (k := j + v) (s := j) (by omega)
          have hsub : j + v - j = v := by omega
          rwa [hsub] at h1
        have hmulR : (Nat.choose t (j + v) : ℝ) * (Nat.choose (j + v) j : ℝ) =
            (Nat.choose t j : ℝ) * (Nat.choose (t - j) v : ℝ) := by exact_mod_cast hmul
        have hsub : j + v - j = v := by omega
        rw [hsub]
        linear_combination (-1 : ℝ) ^ v * F j * hmulR.symm
    rw [hreindex]
    have halt : ∑ v ∈ Finset.range (t - j + 1), (-1 : ℝ) ^ v * (Nat.choose (t - j) v : ℝ) =
        ((-1 : ℝ) + 1) ^ (t - j) := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
    rw [halt, neg_add_cancel]
    by_cases hjeq : j = t
    · subst hjeq; simp
    · rw [zero_pow (by omega : t - j ≠ 0), mul_zero, ite_eq_right hjeq]
  rw [Finset.sum_congr rfl hterm]
  simp

private theorem subset_binom_inversion {N : ℕ} (F : ℕ → ℝ) (B I : Finset (Fin N)) (hIB : I ⊆ B) :
    ∑ W ∈ B.powerset, (if W ⊆ I then binomInvCoeff F W.card else 0) = F I.card := by
  rw [← Finset.sum_filter]
  have hfilt : B.powerset.filter (fun W => W ⊆ I) = I.powerset := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hIB, h⟩⟩
  rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (I.card + 1))
    (fun W hW => Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hW))))]
  have hslice : ∀ u ∈ Finset.range (I.card + 1),
      ∑ W ∈ I.powerset.filter (fun W => W.card = u), binomInvCoeff F W.card =
        (Nat.choose I.card u : ℝ) * binomInvCoeff F u := by
    intro u _
    have hp : I.powerset.filter (fun W => W.card = u) = I.powersetCard u := by
      ext W; simp [Finset.mem_powersetCard]
    rw [hp]
    calc ∑ W ∈ I.powersetCard u, binomInvCoeff F W.card
        = ∑ _W ∈ I.powersetCard u, binomInvCoeff F u :=
          Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_powersetCard.1 hW).2]
      _ = ((I.powersetCard u).card : ℝ) * binomInvCoeff F u := by simp
      _ = (Nat.choose I.card u : ℝ) * binomInvCoeff F u := by rw [Finset.card_powersetCard]
  rw [Finset.sum_congr rfl hslice, binom_inversion_nat]

private noncomputable def momentDiff (N : ℕ) (k : ℝ) (t m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * knapsackMoment N k (t + i)

private theorem momentDiff_succ (N : ℕ) (k : ℝ) (t m : ℕ) :
    momentDiff N k t (m + 1) = momentDiff N k t m - momentDiff N k (t + 1) m := by
  unfold momentDiff
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, add_zero]
  have hsplit : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℝ) * knapsackMoment N k (t + (j + 1)) =
      (-1 : ℝ) ^ (j + 1) * (Nat.choose m (j + 1) : ℝ) * knapsackMoment N k (t + (j + 1)) -
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * knapsackMoment N k (t + 1 + j) := by
    intro j _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show t + (j + 1) = t + 1 + j by omega]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have hfirst :
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (j + 1) * (Nat.choose m (j + 1) : ℝ) * knapsackMoment N k (t + (j + 1))) +
        knapsackMoment N k t =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * knapsackMoment N k (t + i) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp
  linarith

private theorem momentDiff_closed_form {N : ℕ} {k : ℝ} :
    ∀ m t : ℕ, t + m ≤ N →
      momentDiff N k t m =
        ((∏ j ∈ Finset.range t, (k - (j : ℝ))) *
         (∏ j ∈ Finset.range m, ((N : ℝ) - k - (j : ℝ)))) /
        (∏ j ∈ Finset.range (t + m), ((N : ℝ) - (j : ℝ))) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simp only [momentDiff, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, add_zero, Finset.prod_range_zero]
    exact knapsackMoment_closed_form t (by omega)
  | succ m ih =>
    intro t ht
    rw [momentDiff_succ, ih t (by omega), ih (t + 1) (by omega)]
    have hden_ne : (∏ j ∈ Finset.range (t + m), ((N : ℝ) - (j : ℝ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjlt : j < N := lt_of_lt_of_le (Finset.mem_range.1 hj) (by omega)
      have : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjlt
      linarith
    have hlast_ne : ((N : ℝ) - (t : ℝ) - (m : ℝ)) ≠ 0 := by
      have : (t : ℝ) + (m : ℝ) < (N : ℝ) := by exact_mod_cast (show t + m < N by omega)
      linarith
    have hidx : t + 1 + m = t + m + 1 := by omega
    have hidx2 : t + (m + 1) = t + m + 1 := by omega
    rw [hidx, hidx2, Finset.prod_range_succ (f := fun j => (N : ℝ) - (j : ℝ)) (t + m),
      Finset.prod_range_succ (f := fun j => k - (j : ℝ)) t,
      Finset.prod_range_succ (f := fun j => (N : ℝ) - k - (j : ℝ)) m]
    push_cast
    have hsub : (N : ℝ) - ((t : ℝ) + (m : ℝ)) = (N : ℝ) - (t : ℝ) - (m : ℝ) := by ring
    rw [hsub]
    field_simp [hden_ne, hlast_ne]
    ring

private theorem momentDiff_pos {n r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hrn : r ≤ n) :
    0 < momentDiff (2 * n) ((n : ℝ) + ε) r r := by
  rw [momentDiff_closed_form r r (by omega)]
  apply div_pos
  · apply mul_pos
    · refine Finset.prod_pos fun j hj => ?_
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Finset.mem_range.1 hj) hrn
      linarith
    · refine Finset.prod_pos fun j hj => ?_
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Finset.mem_range.1 hj) hrn
      push_cast
      linarith
  · refine Finset.prod_pos fun j hj => ?_
    have : (j : ℝ) < (2 * n : ℕ) := by
      exact_mod_cast lt_of_lt_of_le (Finset.mem_range.1 hj) (by omega)
    linarith

private theorem momentBilin_harmonic {N r₁ r₂ : ℕ} {k : ℝ} {h₁ h₂ : Finset (Fin N) → ℝ}
    (hh₁ : IsHomog r₁ h₁) (hker₁ : downOp h₁ = 0)
    (hh₂ : IsHomog r₂ h₂) (hker₂ : downOp h₂ = 0) :
    momentBilin N k h₁ h₂ =
      if r₁ = r₂ then momentDiff N k r₁ r₁ * ∑ B : Finset (Fin N), h₁ B * h₂ B else 0 := by
  have hpair : ∀ {r s : ℕ} {h : Finset (Fin N) → ℝ}, IsHomog r h → downOp h = 0 →
      ∀ B : Finset (Fin N), B.card = s → s ≤ r →
      ∑ A : Finset (Fin N), h A * knapsackMoment N k (A ∪ B).card =
        if s = r then momentDiff N k r r * h B else 0 := by
    intro r s h hh hker B hB hsr
    let F : ℕ → ℝ := fun j => knapsackMoment N k (r + s - j)
    have hrew : ∑ A : Finset (Fin N), h A * knapsackMoment N k (A ∪ B).card =
        ∑ A : Finset (Fin N), h A *
          ∑ W ∈ B.powerset, if W ⊆ A then binomInvCoeff F W.card else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hAr : A.card = r
      · congr 1
        have hunion : (A ∪ B).card = r + s - (A ∩ B).card := by
          have hcu := Finset.card_union_add_card_inter A B; omega
        rw [hunion]
        have hinv := subset_binom_inversion F B (A ∩ B) Finset.inter_subset_right
        change F (A ∩ B).card = _
        rw [← hinv]
        refine Finset.sum_congr rfl fun W hW => ?_
        have hWB : W ⊆ B := Finset.mem_powerset.1 hW
        have hiff : W ⊆ A ∩ B ↔ W ⊆ A :=
          ⟨fun h => h.trans Finset.inter_subset_left, fun h => Finset.subset_inter h hWB⟩
        simp only [hiff]
      · rw [hh A hAr, zero_mul, zero_mul]
    rw [hrew]
    have hswap : ∑ A : Finset (Fin N), h A *
          (∑ W ∈ B.powerset, if W ⊆ A then binomInvCoeff F W.card else 0) =
        ∑ W ∈ B.powerset, binomInvCoeff F W.card *
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A := by
      calc ∑ A : Finset (Fin N), h A *
              (∑ W ∈ B.powerset, if W ⊆ A then binomInvCoeff F W.card else 0)
          = ∑ A : Finset (Fin N), ∑ W ∈ B.powerset,
              if W ⊆ A then binomInvCoeff F W.card * h A else 0 :=
            Finset.sum_congr rfl fun A _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun W _ => by split_ifs <;> ring
        _ = ∑ W ∈ B.powerset, ∑ A : Finset (Fin N),
              if W ⊆ A then binomInvCoeff F W.card * h A else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun W _ => by
              rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hswap]
    by_cases hsr_eq : s = r
    · subst s
      rw [ite_eq_left hsr_eq, Finset.sum_eq_single B]
      · have hsup : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => B ⊆ A), h A = h B := by
          rw [Finset.sum_eq_single B]
          · intro A hA hne
            have hBA : B ⊆ A := (Finset.mem_filter.1 hA).2
            have hcard : B.card < A.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBA, hne.symm⟩)
            exact hh A (by omega)
          · intro h'
            exact (h' (Finset.mem_filter.2 ⟨Finset.mem_univ B, Finset.Subset.refl B⟩)).elim
        rw [hsup, hsr_eq]
        have hcoeff : binomInvCoeff F r = momentDiff N k r r := by
          unfold binomInvCoeff momentDiff
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have h1 : r + 1 - 1 - i = r - i := by omega
          have h2 : r - (r - i) = i := by omega
          have h3 : r + r - (r - i) = r + i := by omega
          rw [h1, h2, Nat.choose_symm hir]
          simp only [F, hsr_eq, h3]
        rw [hcoeff]
      · intro W hW hne
        have hlt : W.card < r := by
          have := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hW, hne⟩)
          omega
        rw [harmonic_sum_superset_eq_zero hh hker (r - 1 - W.card) W (by omega), mul_zero]
      · intro h'; exact (h' (Finset.mem_powerset.2 (Finset.Subset.refl B))).elim
    · rw [ite_eq_right hsr_eq]
      refine Finset.sum_eq_zero fun W hW => ?_
      have hlt : W.card < r := by
        have := Finset.card_le_card (Finset.mem_powerset.1 hW); omega
      rw [harmonic_sum_superset_eq_zero hh hker (r - 1 - W.card) W (by omega), mul_zero]
  by_cases hle : r₂ ≤ r₁
  · have hrew : momentBilin N k h₁ h₂ =
        ∑ B : Finset (Fin N), h₂ B *
          ∑ A : Finset (Fin N), h₁ A * knapsackMoment N k (A ∪ B).card := by
      rw [momentBilin, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [hrew]
    by_cases heq : r₁ = r₂
    · subst heq
      rw [ite_eq_left rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : B.card = r₁
      · rw [hpair hh₁ hker₁ B hB le_rfl, ite_eq_left rfl]; ring
      · rw [hh₂ B hB]; ring
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun B _ => ?_
      by_cases hB : B.card = r₂
      · rw [hpair hh₁ hker₁ B hB hle, ite_eq_right (Ne.symm heq), mul_zero]
      · rw [hh₂ B hB, zero_mul]
  · push Not at hle
    rw [momentBilin_symm, ite_eq_right (by omega : r₁ ≠ r₂)]
    have hrew : momentBilin N k h₂ h₁ =
        ∑ A : Finset (Fin N), h₁ A *
          ∑ B : Finset (Fin N), h₂ B * knapsackMoment N k (B ∪ A).card := by
      rw [momentBilin, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => by ring
    rw [hrew]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : A.card = r₁
    · rw [hpair hh₂ hker₂ A hA hle.le, ite_eq_right (by omega : r₁ ≠ r₂), mul_zero]
    · rw [hh₁ A hA, zero_mul]

private theorem momentBilin_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f : Finset (Fin (2 * n)) → ℝ} (hf : ∀ A : Finset (Fin (2 * n)), n < A.card → f A = 0) :
    0 ≤ momentBilin (2 * n) ((n : ℝ) + ε) f f := by
  let N := 2 * n
  let k := (n : ℝ) + ε
  let fSlice (t : ℕ) : Finset (Fin N) → ℝ := fun A => if A.card = t then f A else 0
  have hf_eq : f = ∑ t ∈ Finset.range (n + 1), fSlice t := by
    ext A
    rw [Finset.sum_apply]
    by_cases hAn : A.card ≤ n
    · rw [Finset.sum_eq_single A.card]
      · simp [fSlice]
      · intro t _ ht; simp [fSlice, Ne.symm ht]
      · intro h'; exact (h' (Finset.mem_range.2 (Nat.lt_succ_of_le hAn))).elim
    · push Not at hAn
      rw [hf A hAn]
      symm
      refine Finset.sum_eq_zero fun t ht => ?_
      have htn : t ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      simp [fSlice, show A.card ≠ t by omega]
  have hdecomp : ∀ t ∈ Finset.range (n + 1),
      ∃ h : ℕ → (Finset (Fin N) → ℝ),
        (∀ r ≤ t, IsHomog r (h r) ∧ downOp (h r) = 0) ∧
        fSlice t = ∑ r ∈ Finset.range (t + 1), upOp^[t - r] (h r) := fun t ht =>
    exists_harmonic_decomp t (by have := Finset.mem_range.1 ht; omega) (fSlice t)
      (fun A hA => by simp [fSlice, hA])
  choose h hh hslice_eq using hdecomp
  let Htot (r : ℕ) : Finset (Fin N) → ℝ :=
    ∑ t ∈ (Finset.range (n + 1)).attach,
      if r ≤ t.1 then
        (∏ j ∈ Finset.range (t.1 - r), (k - ((r + j : ℕ) : ℝ))) • h t.1 t.2 r
      else 0
  have hHtot_prop : ∀ r ≤ n, IsHomog r (Htot r) ∧ downOp (Htot r) = 0 := by
    intro r _
    refine ⟨fun A hA => ?_, ?_⟩
    · simp only [Htot, Finset.sum_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hrt
      · simp [(hh t.1 t.2 r hrt).1 A hA]
      · rfl
    · have hdown_sum : ∀ (s : Finset {t // t ∈ Finset.range (n + 1)})
          (G : {t // t ∈ Finset.range (n + 1)} → Finset (Fin N) → ℝ),
          downOp (∑ t ∈ s, G t) = ∑ t ∈ s, downOp (G t) := by
        intro s G
        induction s using Finset.induction_on with
        | empty => exact downOp_zero
        | insert a s' ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, downOp_add, ihs]
      rw [hdown_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hrt
      · rw [downOp_smul, (hh t.1 t.2 r hrt).2, smul_zero]
      · exact downOp_zero
  have hcollapse : momentBilin N k f f =
      ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
        momentBilin N k (Htot r₁) (Htot r₂) := by
    have hstep1 : ∀ (t₁ : ℕ) (ht₁ : t₁ ∈ Finset.range (n + 1))
        (t₂ : ℕ) (ht₂ : t₂ ∈ Finset.range (n + 1)),
        momentBilin N k (fSlice t₁) (fSlice t₂) =
        ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
          (if r₁ ≤ t₁ then
            (if r₂ ≤ t₂ then
              (∏ j ∈ Finset.range (t₁ - r₁), (k - ((r₁ + j : ℕ) : ℝ))) *
              (∏ j ∈ Finset.range (t₂ - r₂), (k - ((r₂ + j : ℕ) : ℝ))) *
              momentBilin N k (h t₁ ht₁ r₁) (h t₂ ht₂ r₂)
            else 0)
          else 0) := by
      intro t₁ ht₁ t₂ ht₂
      have ht1n : t₁ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₁)
      have ht2n : t₂ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₂)
      rw [hslice_eq t₁ ht₁, hslice_eq t₂ ht₂, momentBilin_sum_left]
      have hsub1 : Finset.range (t₁ + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ ht1n)
      have hsub2 : Finset.range (t₂ + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ ht2n)
      symm
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        have hr1t1 : r₁ ≤ t₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁)
        rw [momentBilin_sum_right, ← Finset.sum_subset hsub2]
        · refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
          have hr2t2 : r₂ ≤ t₂ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)
          rw [ite_eq_left hr1t1, ite_eq_left hr2t2]
          have h1 := momentBilin_upOp_iter_left (N := N) (k := k) (t₁ - r₁) (by omega)
            (hh t₁ ht₁ r₁ hr1t1).1 (isHomog_upOp_iter (t₂ - r₂) (hh t₂ ht₂ r₂ hr2t2).1)
          have h2 := momentBilin_upOp_iter_left (N := N) (k := k) (t₂ - r₂) (by omega)
            (hh t₂ ht₂ r₂ hr2t2).1 (hh t₁ ht₁ r₁ hr1t1).1
          rw [h1]
          conv_rhs => rw [momentBilin_symm (h t₁ ht₁ r₁), h2, momentBilin_symm (h t₂ ht₂ r₂)]
          ring
        · intro r₂ _ hnot
          have hnotle : ¬ r₂ ≤ t₂ := by simp [Finset.mem_range] at hnot; omega
          simp [hnotle]
      · intro r₁ _ hnot
        have hnotle : ¬ r₁ ≤ t₁ := by simp [Finset.mem_range] at hnot; omega
        exact Finset.sum_eq_zero fun _ _ => by simp [hnotle]
    have hlhs : momentBilin N k f f =
        ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
          momentBilin N k (fSlice t₁.1) (fSlice t₂.1) := by
      conv_lhs => rw [hf_eq]
      rw [momentBilin_sum_left, ← Finset.sum_attach (s := Finset.range (n + 1))]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [momentBilin_sum_right, ← Finset.sum_attach (s := Finset.range (n + 1))]
    rw [hlhs]
    let term (t₁ t₂ : {t // t ∈ Finset.range (n + 1)}) (r₁ r₂ : ℕ) : ℝ :=
      if r₁ ≤ t₁.1 then
        if r₂ ≤ t₂.1 then
          (∏ j ∈ Finset.range (t₁.1 - r₁), (k - ((r₁ + j : ℕ) : ℝ))) *
          (∏ j ∈ Finset.range (t₂.1 - r₂), (k - ((r₂ + j : ℕ) : ℝ))) *
          momentBilin N k (h t₁.1 t₁.2 r₁) (h t₂.1 t₂.2 r₂)
        else 0
      else 0
    have hlhs2 : ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
          momentBilin N k (fSlice t₁.1) (fSlice t₂.1) =
        ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
          ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
            term t₁ t₂ r₁ r₂ := by
      calc ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
              momentBilin N k (fSlice t₁.1) (fSlice t₂.1)
          = ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
              ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1), term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
              hstep1 t₁.1 t₁.2 t₂.1 t₂.2
        _ = ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ r₁ ∈ Finset.range (n + 1),
              ∑ t₂ ∈ (Finset.range (n + 1)).attach, ∑ r₂ ∈ Finset.range (n + 1),
                term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range (n + 1), ∑ t₁ ∈ (Finset.range (n + 1)).attach,
              ∑ t₂ ∈ (Finset.range (n + 1)).attach, ∑ r₂ ∈ Finset.range (n + 1),
                term t₁ t₂ r₁ r₂ := Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range (n + 1), ∑ t₁ ∈ (Finset.range (n + 1)).attach,
              ∑ r₂ ∈ Finset.range (n + 1), ∑ t₂ ∈ (Finset.range (n + 1)).attach,
                term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
              ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
                term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hlhs2]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    dsimp only [Htot]
    rw [momentBilin_sum_left]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [momentBilin_sum_right]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    dsimp only [term]
    by_cases h1 : r₁ ≤ t₁.1 <;> by_cases h2 : r₂ ≤ t₂.1
    · simp only [ite_eq_left h1, ite_eq_left h2, momentBilin_smul_left, momentBilin_smul_right]
      ring
    · simp only [ite_eq_left h1, ite_eq_right h2, momentBilin_zero_right]
    · simp only [ite_eq_right h1, momentBilin_zero_left]
    · simp only [ite_eq_right h1, momentBilin_zero_left]
  rw [hcollapse]
  have hdiag : ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
        momentBilin N k (Htot r₁) (Htot r₂) =
      ∑ r ∈ Finset.range (n + 1),
        momentDiff N k r r * ∑ B : Finset (Fin N), (Htot r B) ^ 2 := by
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    have hr1n : r₁ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁)
    rw [Finset.sum_eq_single r₁]
    · rw [momentBilin_harmonic (hHtot_prop r₁ hr1n).1 (hHtot_prop r₁ hr1n).2
        (hHtot_prop r₁ hr1n).1 (hHtot_prop r₁ hr1n).2, ite_eq_left rfl]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    · intro r₂ hr₂ hne
      have hr2n : r₂ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)
      rw [momentBilin_harmonic (hHtot_prop r₁ hr1n).1 (hHtot_prop r₁ hr1n).2
        (hHtot_prop r₂ hr2n).1 (hHtot_prop r₂ hr2n).2, ite_eq_right (Ne.symm hne)]
    · intro h'; exact (h' hr₁).elim
  rw [hdiag]
  refine Finset.sum_nonneg fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  exact mul_nonneg (momentDiff_pos hε0 hε1 hrn).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem totalDegree_unitSubsetSumPoly_eq {N : ℕ} (hN : 0 < N) (k : ℝ) :
    (Algebraic.subsetSumPoly (fun _ : Fin N => (1 : ℝ)) k).totalDegree = 1 := by
  classical
  let f := Algebraic.subsetSumPoly (fun _ : Fin N => (1 : ℝ)) k
  have hle : f.totalDegree ≤ 1 := Algebraic.totalDegree_subsetSumPoly_le _ _
  let j0 : Fin N := ⟨0, hN⟩
  have hcoeff : f.coeff (Finsupp.single j0 1) = -1 := by
    simp only [f, Algebraic.subsetSumPoly, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
      MvPolynomial.coeff_sum, MvPolynomial.C_1, one_mul, MvPolynomial.coeff_X]
    have hne0 : (0 : Fin N →₀ ℕ) ≠ Finsupp.single j0 1 :=
      (Finsupp.single_ne_zero.2 (by decide)).symm
    rw [ite_eq_right hne0, zero_sub, Finset.sum_eq_single j0]
    · simp
    · intro j _ hne
      have hne' : Finsupp.single j 1 ≠ Finsupp.single j0 1 := fun h =>
        hne (by have := congrArg (fun g : Fin N →₀ ℕ => g j) h; simp [hne] at this)
      simp [hne']
    · intro h'; exact (h' (Finset.mem_univ j0)).elim
  have hge : 1 ≤ f.totalDegree := by
    have hmem : Finsupp.single j0 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.2 (by rw [hcoeff]; norm_num)
    have hdeg := (Finsupp.degree_apply (Finsupp.single j0 1)).trans_le
      (Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) hmem)
    rwa [Finsupp.degree_single] at hdeg
  exact le_antisymm hle hge

end HarmonicPositivity

/-- A degree-`2n` sum-of-squares pseudo-expectation for the unit-coefficient Boolean knapsack
constraint `∑_{j : Fin (2n)} x_j = n + ε` (`n ≥ 1`, `0 < ε < 1`) with Boolean axioms. -/
noncomputable def knapsackPseudoExpectation {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    SOS.PseudoExpectation
      ([Algebraic.subsetSumPoly (fun _ : Fin (2 * n) => (1 : ℝ)) ((n : ℝ) + ε)] ++
        Algebraic.boolAxioms (Fin (2 * n)) ℝ) (2 * n) where
  toLinearMap := knapsackFunctional (2 * n) ((n : ℝ) + ε)
  map_one := knapsackFunctional_one
  map_sq_nonneg s hs := by
    rw [functional_sq_eq_momentBilin]
    refine momentBilin_nonneg hε0 hε1 fun A hAn => ?_
    refine Finset.sum_eq_zero fun m hm => ?_
    exfalso
    have hm_supp := (Finset.mem_filter.1 hm).1
    have hm_A := (Finset.mem_filter.1 hm).2
    have hcard_le : m.support.card ≤ m.degree := by
      rw [Finsupp.degree_apply]
      calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
        _ ≤ ∑ v ∈ m.support, m v :=
          Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    have hmd : m.degree ≤ s.totalDegree :=
      (Finsupp.degree_apply m).trans_le
        (Finset.le_sup (f := fun t : Fin (2 * n) →₀ ℕ => t.sum fun _ e => e) hm_supp)
    rw [hm_A] at hcard_le
    omega
  map_mul_eq_zero f hf q hdeg := by
    rcases List.mem_append.1 hf with hf | hf
    · obtain rfl := List.mem_singleton.1 hf
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hf_ne : Algebraic.subsetSumPoly (fun _ : Fin (2 * n) => (1 : ℝ)) ((n : ℝ) + ε) ≠ 0 :=
          fun h0 => by
            have := totalDegree_unitSubsetSumPoly_eq (N := 2 * n) (by omega) ((n : ℝ) + ε)
            rw [h0, totalDegree_zero] at this
            omega
        rw [totalDegree_mul_of_isDomain hq0 hf_ne,
          totalDegree_unitSubsetSumPoly_eq (by omega)] at hdeg
        exact knapsackFunctional_mul_subsetSumPoly (by omega)
    · obtain ⟨j, rfl⟩ := Algebraic.mem_boolAxioms.1 hf
      exact knapsackFunctional_mul_boolAxiom q j

/-- **Linear sum-of-squares degree lower bound for Boolean knapsack**: for every `n ≥ 1` and
`0 < ε < 1`, the unit-coefficient subset-sum polynomial with target `n + ε`, together with the
Boolean axioms, has no sum-of-squares refutation of degree at most `2n`. -/
theorem not_refutableInDegree_knapsack {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ SOS.RefutableInDegree
        ([Algebraic.subsetSumPoly (fun _ : Fin (2 * n) => (1 : ℝ)) ((n : ℝ) + ε)] ++
          Algebraic.boolAxioms (Fin (2 * n)) ℝ) (2 * n) :=
  (knapsackPseudoExpectation hn hε0 hε1).not_refutableInDegree

end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares
