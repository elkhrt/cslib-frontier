module

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moment Matrices for Scaled Boolean Sum-of-Squares Pseudo-Expectations

This module develops the multilinear moment-matrix characterization of degree-`2D` sum-of-squares
(SoS) pseudo-expectations over scaled Boolean hypercubes `{±√c}^n` (`x_i^2 = c` for `i : Fin n`,
covering both the standard Boolean hypercube `c = 1` and the unit-sphere-scaled hypercube
`c = 1 / n`).

Under the degree-`2D` Booleanity ideal conditions `pE(q * (x_i^2 - c)) = 0`, every polynomial `p`
of total degree at most `D` reduces modulo the ideal to a multilinear polynomial of degree at most
`D`, equating SoS positivity `pE(p^2) ≥ 0` with positive semidefiniteness of the finite
subset-indexed moment matrix `M_{pE}(I, J) = pE(x^I x^J)` (`|I|, |J| ≤ D`). Consequently, any
normalized Booleanity-respecting linear functional with a positive semidefinite moment matrix
yields a canonical `Cslib.Logic.PL.SOS.PseudoExpectation` and rules out degree-`2D` sum-of-squares
refutations of the scaled Booleanity system.

## Main definitions

* `scaledBooleanEquations`: the list of scaled Booleanity equations `X i ^ 2 - C c` for `i : Fin n`.
* `MonomialIdx`: subsets `I : Finset (Fin n)` of cardinality at most `D`.
* `subsetMonomial`: the multilinear monomial `∏ i ∈ I, X i`.
* `momentMatrix`: the degree-`D` pseudo-moment matrix `M_{pE}(I, J) = pE(x^I x^J)`.
* `SatisfiesScaledBooleanity`: the degree-`d` Booleanity vanishing predicate for linear functionals
  on `MvPolynomial (Fin n) ℝ`.
* `pseudoExpectationOfMomentMatrixPosSemidef`: canonical construction of a
  `Cslib.Logic.PL.SOS.PseudoExpectation` from a PSD moment matrix.

## Main results

* `positivity_iff_momentMatrix_posSemidef`: equivalence between degree-`D` square positivity and
  positive semidefiniteness of `momentMatrix`.
* `not_refutableInDegree_of_momentMatrix_posSemidef`: a normalized Booleanity-respecting functional
  with PSD moment matrix rules out degree-`2D` SoS refutations.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

open Finset MvPolynomial
open scoped BigOperators Matrix

/-- The scaled Booleanity polynomial constraints `X i ^ 2 - C c = 0` for `i : Fin n`. -/
noncomputable def scaledBooleanEquations (n : ℕ) (c : ℝ) : List (MvPolynomial (Fin n) ℝ) :=
  (List.finRange n).map fun i => MvPolynomial.X i ^ 2 - MvPolynomial.C c

/-- Characterization of membership in `scaledBooleanEquations n c`. -/
theorem mem_scaledBooleanEquations_iff {n : ℕ} {c : ℝ} {f : MvPolynomial (Fin n) ℝ} :
    f ∈ scaledBooleanEquations n c ↔ ∃ i : Fin n, f = MvPolynomial.X i ^ 2 - MvPolynomial.C c := by
  simp [scaledBooleanEquations, eq_comm]

/-- The index set `{I : Finset (Fin n) // I.card ≤ D}` of degree-`≤ D` multilinear monomials. -/
abbrev MonomialIdx (n D : ℕ) := {I : Finset (Fin n) // I.card ≤ D}

/-- The multilinear monomial `∏ i ∈ I, X i` associated to a subset `I : Finset (Fin n)`. -/
noncomputable def subsetMonomial {n : ℕ} (I : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ I, MvPolynomial.X i

/-- Unfolding formula for `subsetMonomial`. -/
theorem subsetMonomial_eq {n : ℕ} (I : Finset (Fin n)) :
    subsetMonomial I = ∏ i ∈ I, MvPolynomial.X i := by
  unfold subsetMonomial; rfl

private lemma totalDegree_C_mul_le' {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- The total degree of `subsetMonomial I` is at most `I.card`. -/
theorem totalDegree_subsetMonomial_le {n : ℕ} (I : Finset (Fin n)) :
    (subsetMonomial I).totalDegree ≤ I.card := by
  unfold subsetMonomial
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree
      ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum fun i _ => by rw [MvPolynomial.totalDegree_X]
    _ = I.card := by simp

/-- The degree-`D` pseudo-moment matrix `M_{pE}(I, J) = pE(x^I x^J)`. -/
noncomputable def momentMatrix (n D : ℕ) (pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    Matrix (MonomialIdx n D) (MonomialIdx n D) ℝ :=
  Matrix.of fun I J => pE (subsetMonomial I.1 * subsetMonomial J.1)

/-- Entry formula for `momentMatrix`. -/
theorem momentMatrix_apply (n D : ℕ) (pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (I J : MonomialIdx n D) :
    momentMatrix n D pE I J = pE (subsetMonomial I.1 * subsetMonomial J.1) := by
  unfold momentMatrix; rfl

/-- The pseudo-moment matrix `momentMatrix n D pE` is symmetric. -/
theorem momentMatrix_isSymm (n D : ℕ) (pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix n D pE).IsSymm := by
  ext I J
  simp [momentMatrix, mul_comm]

/-- A linear functional `pE` satisfies the scaled Booleanity constraints `X i ^ 2 = c` up to degree
`d` if `pE(q * f) = 0` for every `f ∈ scaledBooleanEquations n c` and `q` with
`deg(q * f) ≤ d`. -/
def SatisfiesScaledBooleanity (n d : ℕ) (c : ℝ) (pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ f ∈ scaledBooleanEquations n c, ∀ q : MvPolynomial (Fin n) ℝ,
    (q * f).totalDegree ≤ d → pE (q * f) = 0

/-- Multilinear reduction of a monomial exponent `m : Fin n →₀ ℕ` modulo `X i ^ 2 = c`. -/
noncomputable def reduceMonomialModScaledBool (n : ℕ) (c : ℝ) (m : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (c ^ (∑ i : Fin n, m i / 2)) *
    subsetMonomial (Finset.univ.filter fun i : Fin n => m i % 2 = 1)

private lemma totalDegree_monomial_one_eq {n : ℕ} (m : Fin n →₀ ℕ) :
    (MvPolynomial.monomial m (1 : ℝ)).totalDegree = ∑ i : Fin n, m i := by
  rw [MvPolynomial.totalDegree_monomial m one_ne_zero]
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

private lemma totalDegree_reduceMonomialModScaledBool_le {n : ℕ} (c : ℝ) (m : Fin n →₀ ℕ) :
    (reduceMonomialModScaledBool n c m).totalDegree ≤ ∑ i : Fin n, m i := by
  unfold reduceMonomialModScaledBool
  refine (totalDegree_C_mul_le' _ _).trans ?_
  refine (totalDegree_subsetMonomial_le _).trans ?_
  calc (Finset.univ.filter fun i : Fin n => m i % 2 = 1).card
      = ∑ i ∈ Finset.univ.filter (fun i : Fin n => m i % 2 = 1), 1 := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => m i % 2 = 1), m i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mem_filter] at hi
        omega
    _ ≤ ∑ i : Fin n, m i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Every monomial `X^m` differs from `reduceMonomialModScaledBool n c m` by a linear combination
of scaled Booleanity equations of degree at most `|m|`. -/
private lemma monomial_sub_reduceMonomialModScaledBool {n : ℕ} (c : ℝ) (m : Fin n →₀ ℕ) :
    ∃ (L : List (MvPolynomial (Fin n) ℝ × Fin n)),
      MvPolynomial.monomial m (1 : ℝ) - reduceMonomialModScaledBool n c m =
        (L.map fun p => p.1 * (MvPolynomial.X p.2 ^ 2 - MvPolynomial.C c)).sum ∧
      ∀ p ∈ L, (p.1 * (MvPolynomial.X p.2 ^ 2 - MvPolynomial.C c)).totalDegree ≤
        ∑ i : Fin n, m i := by
  induction hk : (∑ i : Fin n, m i / 2) generalizing m with
  | zero =>
    have hlt2 : ∀ i : Fin n, m i < 2 := fun i => by
      have hle : m i / 2 ≤ ∑ j : Fin n, m j / 2 :=
        Finset.single_le_sum (f := fun j => m j / 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have heq : MvPolynomial.monomial m (1 : ℝ) = reduceMonomialModScaledBool n c m := by
      unfold reduceMonomialModScaledBool subsetMonomial
      rw [hk, pow_zero, MvPolynomial.C_1, one_mul, MvPolynomial.monomial_eq, MvPolynomial.C_1,
        one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => m i % 2 = 1)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => m i % 2 = 1),
          (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ m i =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => m i % 2 = 1), MvPolynomial.X i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [mem_filter] at hi
        have hmi := hlt2 i
        have : m i = 1 := by omega
        rw [this, pow_one]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ m i % 2 = 1),
          (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ m i = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        rw [mem_filter] at hi
        have hmi := hlt2 i
        have : m i = 0 := by omega
        rw [this, pow_zero]
      rw [h1, h2, mul_one]
    exact ⟨[], by simp [heq], by simp⟩
  | succ k ih =>
    have hpos : 0 < ∑ i : Fin n, m i / 2 := by omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hmj : 2 ≤ m j := by omega
    let m' : Fin n →₀ ℕ := m - Finsupp.single j 2
    have hm'_apply : ∀ i, m' i = if i = j then m j - 2 else m i := fun i => by
      by_cases hij : i = j
      · subst hij; simp [m', Finsupp.tsub_apply]
      · simp [m', Finsupp.tsub_apply, hij]
    have hm_eq : m = m' + Finsupp.single j 2 := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [Finsupp.add_apply, hm'_apply]; omega
      · simp [Finsupp.add_apply, hm'_apply, hij]
    have hk' : ∑ i : Fin n, m' i / 2 = k := by
      have hsplit : ∑ i : Fin n, m i / 2 = m j / 2 + ∑ i ∈ Finset.univ.erase j, m i / 2 :=
        (Finset.add_sum_erase _ _ (mem_univ j)).symm
      have hsplit' : ∑ i : Fin n, m' i / 2 = m' j / 2 + ∑ i ∈ Finset.univ.erase j, m' i / 2 :=
        (Finset.add_sum_erase _ _ (mem_univ j)).symm
      have herase : ∑ i ∈ Finset.univ.erase j, m' i / 2 = ∑ i ∈ Finset.univ.erase j, m i / 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hm'_apply, (mem_erase.mp hi).1]
      have hj' : m' j / 2 = m j / 2 - 1 := by simp [hm'_apply]; omega
      omega
    have hsum_m' : ∑ i : Fin n, m' i + 2 = ∑ i : Fin n, m i := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun i => m i) (mem_univ j)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun i => m' i) (mem_univ j)).symm
      have herase : ∑ i ∈ Finset.univ.erase j, m' i = ∑ i ∈ Finset.univ.erase j, m i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hm'_apply, (mem_erase.mp hi).1]
      have hj' : m' j = m j - 2 := by simp [hm'_apply]
      omega
    obtain ⟨L', hL'eq, hL'deg⟩ := ih m' hk'
    have hmon_mul : MvPolynomial.monomial m (1 : ℝ) =
        MvPolynomial.monomial m' 1 * MvPolynomial.X j ^ 2 := by
      rw [hm_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    have hred_eq : reduceMonomialModScaledBool n c m =
        MvPolynomial.C c * reduceMonomialModScaledBool n c m' := by
      unfold reduceMonomialModScaledBool
      have hfilt : (Finset.univ.filter fun i : Fin n => m i % 2 = 1) =
          (Finset.univ.filter fun i : Fin n => m' i % 2 = 1) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, hm'_apply]
        split_ifs with h
        · subst h; omega
        · rfl
      rw [hfilt, hk, hk', pow_succ', map_mul, mul_assoc]
    refine ⟨(MvPolynomial.monomial m' 1, j) ::
        L'.map (fun p => (MvPolynomial.C c * p.1, p.2)), ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have hmap : ∀ (M : List (MvPolynomial (Fin n) ℝ × Fin n)),
          (M.map fun p => MvPolynomial.C c * p.1 *
              (MvPolynomial.X p.2 ^ 2 - MvPolynomial.C c)).sum =
          MvPolynomial.C c *
            (M.map fun p => p.1 * (MvPolynomial.X p.2 ^ 2 - MvPolynomial.C c)).sum := by
        intro M
        induction M with
        | nil => simp
        | cons x xs ihs =>
          simp only [List.map_cons, List.sum_cons, ihs, mul_add]
          ring
      rw [hmap L', ← hL'eq, hmon_mul, hred_eq]
      ring
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [totalDegree_monomial_one_eq]
        have hdeg2 : (MvPolynomial.X j ^ 2 - MvPolynomial.C c :
            MvPolynomial (Fin n) ℝ).totalDegree ≤ 2 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          simp [MvPolynomial.totalDegree_X]
        omega
      · rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
        dsimp only
        rw [mul_assoc]
        refine (totalDegree_C_mul_le' _ _).trans ?_
        exact (hL'deg q hq).trans (by omega)

/-- Under scaled Booleanity `X i ^ 2 = c` up to degree `2D`, the positivity condition
`pE(p^2) ≥ 0` for all `p` of total degree at most `D` is equivalent to `momentMatrix n D pE ⪰ 0`. -/
theorem positivity_iff_momentMatrix_posSemidef {n D : ℕ} {c : ℝ}
    {pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hbool : SatisfiesScaledBooleanity n (2 * D) c pE) :
    (∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ D → 0 ≤ pE (p ^ 2)) ↔
      (momentMatrix n D pE).PosSemidef := by
  constructor
  · intro hpos
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact momentMatrix_isSymm n D pE
    · let p : MvPolynomial (Fin n) ℝ :=
        ∑ I : MonomialIdx n D, MvPolynomial.C (x I) * subsetMonomial I.1
      have hp_deg : p.totalDegree ≤ D := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
        refine Finset.sup_le fun I _ => ?_
        exact (totalDegree_C_mul_le' _ _).trans
          ((totalDegree_subsetMonomial_le I.1).trans I.2)
      have hquad : star x ⬝ᵥ (momentMatrix n D pE) *ᵥ x = pE (p ^ 2) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply,
          Finset.mul_sum, sq, p, Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        have hcmul : MvPolynomial.C (x J) * subsetMonomial J.1 *
            (MvPolynomial.C (x I) * subsetMonomial I.1) =
            (x I * x J) • (subsetMonomial I.1 * subsetMonomial J.1) := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
        rw [hcmul, map_smul, smul_eq_mul]
        ring
      rw [hquad]
      exact hpos p hp_deg
  · intro hpsd p hp_deg
    let red : MvPolynomial (Fin n) ℝ :=
      ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * reduceMonomialModScaledBool n c m
    have hred_deg : red.totalDegree ≤ D := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_C_mul_le' _ _).trans ?_
      refine (totalDegree_reduceMonomialModScaledBool_le c m).trans ?_
      have hle := MvPolynomial.le_totalDegree hm
      have hsum : m.sum (fun _ k => k) = ∑ i : Fin n, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
      omega
    have hdiff_zero : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ D → pE ((p - red) * q) = 0 := by
      intro q hq_deg
      have hp_eq : p - red =
          ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
            (MvPolynomial.monomial m (1 : ℝ) - reduceMonomialModScaledBool n c m) := by
        conv_lhs => rw [p.as_sum]
        dsimp only [red]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
      rw [hp_eq, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨L, hLeq, hLdeg⟩ := monomial_sub_reduceMonomialModScaledBool c m
      have hm_le : ∑ i : Fin n, m i ≤ D := by
        have hle := MvPolynomial.le_totalDegree hm
        have hsum : m.sum (fun _ k => k) = ∑ i : Fin n, m i :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        omega
      rw [hLeq, mul_assoc, MvPolynomial.C_mul', map_smul, smul_eq_mul]
      suffices hL0 : pE ((L.map fun r => r.1 *
          (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c)).sum * q) = 0 by
        rw [hL0, mul_zero]
      have hlist_mul : ∀ (M : List (MvPolynomial (Fin n) ℝ × Fin n)),
          (∀ r ∈ M, (r.1 * (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c)).totalDegree ≤ D) →
          pE ((M.map fun r => r.1 * (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c)).sum * q) = 0 := by
        intro M hM
        induction M with
        | nil => simp
        | cons r rs ihrs =>
          simp only [List.map_cons, List.sum_cons, add_mul, map_add]
          have hr_eq : r.1 * (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c) * q =
              (r.1 * q) * (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c) := by ring
          have hr_deg : ((r.1 * q) * (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c)).totalDegree ≤
              2 * D := by
            rw [← hr_eq]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have h1 := hM r (List.mem_cons_self ..)
            omega
          have hr0 : pE ((r.1 * q) * (MvPolynomial.X r.2 ^ 2 - MvPolynomial.C c)) = 0 :=
            hbool _ (mem_scaledBooleanEquations_iff.mpr ⟨r.2, rfl⟩) (r.1 * q) hr_deg
          rw [hr_eq, hr0, zero_add]
          exact ihrs fun s hs => hM s (List.mem_cons_of_mem _ hs)
      exact hlist_mul L fun r hr => (hLdeg r hr).trans hm_le
    have hsq_eq : pE (p ^ 2) = pE (red ^ 2) := by
      have hsub : p ^ 2 - red ^ 2 = (p - red) * (p + red) := by ring
      have hdeg_add : (p + red).totalDegree ≤ D :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le hp_deg hred_deg)
      have h0 : pE (p ^ 2 - red ^ 2) = 0 := by
        rw [hsub]
        exact hdiff_zero (p + red) hdeg_add
      rw [map_sub] at h0
      linarith
    rw [hsq_eq]
    let coef : MonomialIdx n D → ℝ := fun I =>
      ∑ m ∈ p.support.filter (fun m => (Finset.univ.filter fun i : Fin n => m i % 2 = 1) = I.1),
        p.coeff m * c ^ (∑ i : Fin n, m i / 2)
    have hred_eq : red = ∑ I : MonomialIdx n D, MvPolynomial.C (coef I) * subsetMonomial I.1 := by
      have hcard_le : ∀ m ∈ p.support,
          (Finset.univ.filter fun i : Fin n => m i % 2 = 1).card ≤ D := by
        intro m hm
        have hle := MvPolynomial.le_totalDegree hm
        have hsum : m.sum (fun _ k => k) = ∑ i : Fin n, m i :=
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        calc (Finset.univ.filter fun i : Fin n => m i % 2 = 1).card
            = ∑ i ∈ Finset.univ.filter (fun i : Fin n => m i % 2 = 1), 1 := by simp
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => m i % 2 = 1), m i := by
              refine Finset.sum_le_sum fun i hi => by rw [mem_filter] at hi; omega
          _ ≤ ∑ i : Fin n, m i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ D := by omega
      dsimp only [red, coef, reduceMonomialModScaledBool]
      simp_rw [map_sum, Finset.sum_mul, map_mul, mul_assoc]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin n →₀ ℕ =>
          if h : (Finset.univ.filter fun i : Fin n => m i % 2 = 1).card ≤ D then
            (⟨Finset.univ.filter fun i : Fin n => m i % 2 = 1, h⟩ : MonomialIdx n D)
          else ⟨∅, Nat.zero_le D⟩) (fun m _ => mem_univ _)]
      refine Finset.sum_congr rfl fun I _ => ?_
      refine Finset.sum_congr ?_ fun m hm => ?_
      · ext m
        simp only [mem_filter, and_congr_right_iff]
        intro hm
        simp [hcard_le m hm, Subtype.ext_iff]
      · rw [mem_filter] at hm
        rw [hm.2]
    have hquad : pE (red ^ 2) = star coef ⬝ᵥ (momentMatrix n D pE) *ᵥ coef := by
      rw [hred_eq]
      simp only [star_trivial, dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply,
        Finset.mul_sum, sq, Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      have hcmul : MvPolynomial.C (coef J) * subsetMonomial J.1 *
          (MvPolynomial.C (coef I) * subsetMonomial I.1) =
          (coef I * coef J) • (subsetMonomial I.1 * subsetMonomial J.1) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
      rw [hcmul, map_smul, smul_eq_mul]
      ring
    rw [hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 coef

/-- A normalized degree-`2D` scaled-Booleanity-respecting linear map with a PSD moment matrix yields
a canonical `Cslib.Logic.PL.SOS.PseudoExpectation`. -/
noncomputable def pseudoExpectationOfMomentMatrixPosSemidef {n D : ℕ} {c : ℝ}
    (pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (h1 : pE 1 = 1)
    (hbool : SatisfiesScaledBooleanity n (2 * D) c pE) (hpsd : (momentMatrix n D pE).PosSemidef) :
    Cslib.Logic.PL.SOS.PseudoExpectation (scaledBooleanEquations n c) (2 * D) where
  toLinearMap := pE
  map_one := h1
  map_sq_nonneg s hs :=
    (positivity_iff_momentMatrix_posSemidef hbool).mpr hpsd s (by omega)
  map_mul_eq_zero f hf q hq := hbool f hf q hq

/-- Any normalized scaled-Booleanity-respecting linear map with a PSD degree-`D` moment matrix rules
out degree-`2D` sum-of-squares refutations of `scaledBooleanEquations n c`. -/
theorem not_refutableInDegree_of_momentMatrix_posSemidef {n D : ℕ} {c : ℝ}
    (pE : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (h1 : pE 1 = 1)
    (hbool : SatisfiesScaledBooleanity n (2 * D) c pE) (hpsd : (momentMatrix n D pE).PosSemidef) :
    ¬ Cslib.Logic.PL.SOS.RefutableInDegree (scaledBooleanEquations n c) (2 * D) :=
  (pseudoExpectationOfMomentMatrixPosSemidef pE h1 hbool hpsd).not_refutableInDegree

end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares
