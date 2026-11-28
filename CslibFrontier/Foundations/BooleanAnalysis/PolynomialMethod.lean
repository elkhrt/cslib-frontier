module

public import CslibFrontier.Computability.Circuit.Boolean.Braverman.Approximation
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeParity
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic
import Cslib.Probability.PMF
import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Method Circuit Lower Bounds over Finite Fields and the Reals

This module develops polynomial-method tools over prime fields `𝔽_p` and over `ℝ` for bounding
the size of constant-depth Boolean circuits computing `PARITY`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.finite_field_unique_poly_rep`: unique representation
  of functions `𝔽_p^n → 𝔽_p` by multivariate polynomials of individual degree at most `p - 1`.
* `CslibFrontier.Foundations.BooleanAnalysis.prob_random_subsum_eq_zero_le_half`: random
  subset-sum anticoncentration over any additive commutative group.
* `CslibFrontier.Foundations.BooleanAnalysis.smolensky_or_approx_f3`,
  `smolensky_circuit_approx_f3`, `poly_f3_agree_parity_le`: quantitative `𝔽_3` approximators for
  OR gates and `AC^0[3]` circuits, and the `1/2 + 2 d / √n` parity-agreement bound for degree-`d`
  polynomials over `𝔽_3`.
* `CslibFrontier.Foundations.BooleanAnalysis.real_poly_approx_circuit`,
  `real_poly_agree_parity_degree_ge`: real polynomial approximation of constant-depth circuits
  with degree `O((log S)^(2 d))` and an `Ω(√n)` real-degree lower bound for approximating `PARITY`
  on at least `3/4` of the Boolean cube.
* `CslibFrontier.Foundations.BooleanAnalysis.parity_lower_bound_polynomial_method`,
  `parity_ac0_mod3_lower_bound`: explicit `2 ^ (Ω(n ^ (1 / (4 d))))` and
  `2 ^ (Ω(n ^ (1 / (2 d))))` size lower bounds for constant-depth unbounded fan-in and `AC^0[3]`
  circuits computing `PARITY`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset MvPolynomial
open scoped symmDiff

/-! ### Multivariate interpolation over `𝔽_p` -/

/-- Multivariate Lagrange indicator polynomial `1_a` over `𝔽_p`: takes value `1`
at `a : Fin n → ZMod p` and `0` at every other point of `𝔽_p^n`. -/
private noncomputable def lagrangeIndicator {p n : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∏ i : Fin n, ∏ z ∈ (Finset.univ.erase (a i)),
    (MvPolynomial.X i - MvPolynomial.C z) * MvPolynomial.C (a i - z)⁻¹

private theorem eval_lagrangeIndicator {p n : ℕ} [Fact p.Prime] (a b : Fin n → ZMod p) :
    MvPolynomial.eval b (lagrangeIndicator a) = if a = b then 1 else 0 := by
  simp only [lagrangeIndicator, map_prod, map_mul, map_sub, eval_X, eval_C]
  split_ifs with hab
  · subst hab
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun z hz => ?_
    have hne : a i - z ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hz).symm
    exact mul_inv_cancel₀ hne
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ _⟩) ?_
    simp

private theorem degreeOf_lagrangeIndicator_le {p n : ℕ} [Fact p.Prime]
    (a : Fin n → ZMod p) (j : Fin n) :
    (lagrangeIndicator a).degreeOf j ≤ p - 1 := by
  have hfactor (i : Fin n) (z : ZMod p) :
      ((MvPolynomial.X i - MvPolynomial.C z : MvPolynomial (Fin n) (ZMod p)) *
        MvPolynomial.C (a i - z)⁻¹).degreeOf j ≤ if j = i then 1 else 0 := by
    refine (MvPolynomial.degreeOf_mul_C_le _ _ _).trans ?_
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]
    split_ifs <;> simp
  have hstep1 : (lagrangeIndicator a).degreeOf j ≤
      ∑ i : Fin n, (∏ z ∈ Finset.univ.erase (a i),
        (MvPolynomial.X i - MvPolynomial.C z) * MvPolynomial.C (a i - z)⁻¹).degreeOf j :=
    MvPolynomial.degreeOf_prod_le j Finset.univ _
  have hstep2 : (∑ i : Fin n, (∏ z ∈ Finset.univ.erase (a i),
        (MvPolynomial.X i - MvPolynomial.C z) * MvPolynomial.C (a i - z)⁻¹).degreeOf j) ≤
      ∑ i : Fin n, ∑ _z ∈ Finset.univ.erase (a i), (if j = i then 1 else 0) :=
    Finset.sum_le_sum fun i _ =>
      (MvPolynomial.degreeOf_prod_le j _ _).trans (Finset.sum_le_sum fun z _ => hfactor i z)
  have hstep3 : (∑ i : Fin n, ∑ _z ∈ Finset.univ.erase (a i), (if j = i then 1 else 0)) =
      ∑ _z ∈ Finset.univ.erase (a j), 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hstep4 : (∑ _z ∈ Finset.univ.erase (a j), 1) = p - 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  exact (hstep1.trans hstep2).trans (hstep3.trans hstep4).le

/-- Uniqueness of multivariate polynomial representation over `𝔽_p`: a polynomial of individual
degree at most `p - 1` vanishing on all of `𝔽_p^n` is the zero polynomial. -/
private theorem eq_zero_of_eval_eq_zero_of_degreeOf_le {p : ℕ} [Fact p.Prime] :
    ∀ {n : ℕ} (Q : MvPolynomial (Fin n) (ZMod p)),
      (∀ i, Q.degreeOf i ≤ p - 1) → (∀ x, MvPolynomial.eval x Q = 0) → Q = 0
  | 0, Q, _, heval => by
    rw [MvPolynomial.eq_C_of_isEmpty Q]
    have h0 := heval Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty Q, MvPolynomial.eval_C] at h0
    simp [h0]
  | n + 1, Q, hdeg, heval => by
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    set P : Polynomial (MvPolynomial (Fin n) (ZMod p)) := MvPolynomial.finSuccEquiv (ZMod p) n Q
    suffices hP : P = 0 by
      exact (MvPolynomial.finSuccEquiv (ZMod p) n).injective (by simpa [P] using hP)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    -- Each coefficient `P.coeff k` has individual degree `≤ p - 1`
    have hcoeff_deg (i : Fin n) : (P.coeff k).degreeOf i ≤ p - 1 := by
      rw [MvPolynomial.degreeOf_le_iff]
      intro m hm
      have hsupp : m.cons k ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rwa [← MvPolynomial.finSuccEquiv_coeff_coeff]
      exact (MvPolynomial.degreeOf_le_iff.1 (hdeg i.succ) (m.cons k) hsupp)
    -- And `P.coeff k` vanishes at every `y : Fin n → ZMod p`
    refine eq_zero_of_eval_eq_zero_of_degreeOf_le (P.coeff k) hcoeff_deg fun y => ?_
    set q : Polynomial (ZMod p) := P.map (MvPolynomial.eval y)
    have hq_deg : q.natDegree ≤ p - 1 := by
      refine Polynomial.natDegree_map_le.trans ?_
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      ext d
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.finSuccEquiv_coeff_coeff]
      by_contra hne
      have hle := MvPolynomial.degreeOf_le_iff.1 (hdeg 0) (d.cons m)
        (MvPolynomial.mem_support_iff.2 hne)
      simp only [Finsupp.cons_zero] at hle
      omega
    have hq_eval (c : ZMod p) : q.eval c = 0 := by
      have he : q.eval c = Polynomial.eval c (Polynomial.map (MvPolynomial.eval y) P) := rfl
      rw [he, ← MvPolynomial.eval_eq_eval_mv_eval' y c Q]
      exact heval (Fin.cons c y)
    have hq_zero : q = 0 := by
      by_contra hqne
      have hroots : (Finset.univ : Finset (ZMod p)) ⊆ q.roots.toFinset := by
        intro c _
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hqne).2 (hq_eval c))
      have hcard : p ≤ q.roots.card := by
        calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
          _ = #(Finset.univ : Finset (ZMod p)) := rfl
          _ ≤ #q.roots.toFinset := Finset.card_le_card hroots
          _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      have hle := Polynomial.card_roots' q
      omega
    have := congrArg (fun r : Polynomial (ZMod p) => r.coeff k) hq_zero
    simpa [q] using this

/-- Every function `f : 𝔽_p^n → 𝔽_p` is computed by a unique
multivariate polynomial over `𝔽_p` of degree at most `p - 1` in each variable. -/
theorem finite_field_unique_poly_rep {p n : ℕ} [Fact p.Prime] (f : (Fin n → ZMod p) → ZMod p) :
    ∃! P : MvPolynomial (Fin n) (ZMod p),
      (∀ i, P.degreeOf i ≤ p - 1) ∧ ∀ x, MvPolynomial.eval x P = f x := by
  let P : MvPolynomial (Fin n) (ZMod p) :=
    ∑ a : Fin n → ZMod p, MvPolynomial.C (f a) * lagrangeIndicator a
  have hP_deg (i : Fin n) : P.degreeOf i ≤ p - 1 := by
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun a _ => ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_lagrangeIndicator_le a i)
  have hP_eval (x : Fin n → ZMod p) : MvPolynomial.eval x P = f x := by
    simp only [P, map_sum, map_mul, eval_C, eval_lagrangeIndicator, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨P, ⟨hP_deg, hP_eval⟩, fun Q ⟨hQ_deg, hQ_eval⟩ => ?_⟩
  have hsub : Q - P = 0 := eq_zero_of_eval_eq_zero_of_degreeOf_le (Q - P)
    (fun i => (MvPolynomial.degreeOf_sub_le i Q P).trans (max_le (hQ_deg i) (hP_deg i)))
    (fun x => by rw [map_sub, hQ_eval x, hP_eval x, sub_self])
  exact sub_eq_zero.1 hsub

/-! ### Random subset-sum anticoncentration and `𝔽_3` polynomial approximation -/

/-- If `f : Fin t → R` takes a nonzero value at some coordinate
`j`, then at most half of all subsets `S ⊆ Fin t` satisfy `∑ i ∈ S, f i = 0`. -/
theorem prob_random_subsum_eq_zero_le_half {R : Type*} [AddCommGroup R] [DecidableEq R] {t : ℕ}
    {f : Fin t → R} (h : ∃ j, f j ≠ 0) :
    (#(Finset.univ.filter fun S : Finset (Fin t) => ∑ i ∈ S, f i = 0) : ℝ) / 2 ^ t ≤ 1 / 2 := by
  classical
  obtain ⟨j, hj⟩ := h
  set Z : Finset (Finset (Fin t)) := Finset.univ.filter fun S => ∑ i ∈ S, f i = 0
  set NZ : Finset (Finset (Fin t)) := Finset.univ.filter fun S => ∑ i ∈ S, f i ≠ 0
  have htot : #Z + #NZ = 2 ^ t := by
    simpa [Z, NZ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset (Fin t)))) (fun S => ∑ i ∈ S, f i = 0)
  have hle : #Z ≤ #NZ :=
    Finset.card_le_card_of_injOn (· ∆ {j}) (fun S hS => by
      simp only [Z, NZ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      by_cases hjS : j ∈ S
      · rw [symmDiff_of_ge (Finset.singleton_subset_iff.2 hjS), Finset.sdiff_singleton_eq_erase,
          Finset.sum_erase_eq_sub hjS, hS, zero_sub]
        exact neg_ne_zero.2 hj
      · rw [(Finset.disjoint_singleton_right.2 hjS).symmDiff_eq_sup,
          Finset.sum_union (Finset.disjoint_singleton_right.2 hjS), Finset.sum_singleton, hS,
          zero_add]
        exact hj)
      fun _ _ _ _ hST => by simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ {j}) hST
  have h2Z : 2 * #Z ≤ 2 ^ t := by omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (by simpa [mul_comm] using h2Z : #Z * 2 ≤ 1 * 2 ^ t)

/-- Smolensky's randomized OR approximator over `𝔽_3`
(`g = 1 - ∏_{k < l} (1 - (∑_{i ∈ S_k} f_i)^2)`). Composing with degree-`r` polynomials has
degree at most `2 * l * r`, and on every Boolean input `u` it errs with probability at most
`2⁻¹ ^ l`. -/
theorem smolensky_or_approx_f3 {n t l r : ℕ}
    (T : Fin l → Finset (Fin t)) {v : Fin t → BitString n → ZMod 3}
    (hv : ∀ i, v i ∈ lowDegree (ZMod 3) (Fin n) r) (u : Fin t → Bool) :
    (fun x => Smolensky.orApprox 3 T fun i => v i x) ∈
        lowDegree (ZMod 3) (Fin n) (2 * l * r) ∧
      (#(Finset.univ.filter fun S : Fin l → Finset (Fin t) =>
          Smolensky.orApprox 3 S (fun i => bitVal (ZMod 3) (u i)) ≠
            bitVal (ZMod 3) (decide (∃ j, u j = true))) : ℝ) / ((2 : ℝ) ^ t) ^ l ≤
        (1 / 2 : ℝ) ^ l := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · have hdeg := Smolensky.orApprox_comp_mem (R := ZMod 3) 3 T hv
    have hmul : l * ((3 - 1) * r) = 2 * l * r := by ring
    rwa [hmul] at hdeg
  · have herr := Smolensky.card_orApprox_wrong_mul_le (R := ZMod 3) (p := 3) (ℓ := l) u
    have hR : (#(Finset.univ.filter fun S : Fin l → Finset (Fin t) =>
          Smolensky.orApprox 3 S (fun i => bitVal (ZMod 3) (u i)) ≠
            bitVal (ZMod 3) (decide (∃ j, u j = true))) : ℝ) * (2 : ℝ) ^ l ≤
        ((2 : ℝ) ^ t) ^ l := by exact_mod_cast herr
    rw [one_div, inv_pow, div_le_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ l)⁻¹, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact hR

/-- Every unbounded fan-in circuit with `MOD_3` gates
`C` of depth `h` and size `s` is approximated by a polynomial over `𝔽_3` of
degree at most `(2 * l) ^ h` that disagrees with `C` on at most an `s * 2⁻¹ ^ l` fraction of
inputs. -/
theorem smolensky_circuit_approx_f3 {n l : ℕ} (hl : 1 ≤ l)
    (C : Circuit Unbounded.extSignature n 1) :
    ∃ Q ∈ lowDegree (ZMod 3) (Fin n) ((2 * l) ^ C.depth),
      (#(Finset.univ.filter fun x =>
          Q x ≠ bitVal (ZMod 3) (C.eval (Unbounded.extInterpretation (modGate 3)) x 0)) : ℝ) /
        (2 : ℝ) ^ n ≤ (C.size : ℝ) * (1 / 2 : ℝ) ^ l := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨Q, hQ, herr⟩ := Smolensky.exists_lowDegree_approx (R := ZMod 3) (p := 3) hl C
  refine ⟨Q, hQ, ?_⟩
  have hR : (#(Finset.univ.filter fun x =>
      Q x ≠ bitVal (ZMod 3) (C.eval (Unbounded.extInterpretation (modGate 3)) x 0)) : ℝ) *
      (2 : ℝ) ^ l ≤ (C.size : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast herr
  rw [div_le_iff₀ (by positivity), one_div, inv_pow, mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hR

/-- Counting bound shared by the `𝔽_3` and `ℝ` parity inapproximability proofs: for `1 ≤ n` and
any `d : ℕ`, the number of subsets of `Fin n` of size at most `n / 2 + d` is at most
`2^n * (1/2 + (d + 1) / √n)`. -/
private theorem card_subsets_le_half_add_le {n d : ℕ} (hn : 1 ≤ n) :
    (#(Finset.univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 + d) : ℝ) ≤
      (2 : ℝ) ^ n * (1 / 2 + ((d : ℝ) + 1) / Real.sqrt n) := by
  set A := Finset.univ.filter fun S : Finset (Fin n) => 2 * #S < n
  set M := Finset.univ.filter fun S : Finset (Fin n) => n ≤ 2 * #S ∧ #S ≤ n / 2 + d
  have hsub : (Finset.univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 + d) ⊆ A ∪ M := by
    intro S hS
    simp only [A, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  have hA : (2 : ℝ) * (#A : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast two_mul_card_small_le n
  have hM : (#M : ℝ) ≤ ((d : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
    exact_mod_cast card_middle_le n d
  have hch_sq : (n.choose (n / 2) : ℝ) ^ 2 * (n : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have h := choose_half_sq_mul_le n
    have h4 : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at h
    have hR : (n.choose (n / 2) : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ ((2 : ℝ) ^ n) ^ 2 := by
      exact_mod_cast h
    nlinarith [sq_nonneg (n.choose (n / 2) : ℝ)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hch : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
    rw [le_div_iff₀ hsqrt_pos]
    have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnpos.le]
      exact hch_sq
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hunion : (#(Finset.univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 + d) : ℝ) ≤
      (#A : ℝ) + (#M : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A M)
  have hM_bound : (#M : ℝ) ≤ ((d : ℝ) + 1) * ((2 : ℝ) ^ n / Real.sqrt n) :=
    hM.trans (mul_le_mul_of_nonneg_left hch (by positivity))
  linarith [show (2 : ℝ) ^ n * (1 / 2 + ((d : ℝ) + 1) / Real.sqrt n) =
      (2 : ℝ) ^ n / 2 + ((d : ℝ) + 1) * ((2 : ℝ) ^ n / Real.sqrt n) by ring]

/-- Any polynomial `f` over `𝔽_3` in `n ≥ 1` variables of total
degree at most `d` agrees with `PARITY` on at most a `1 / 2 + 2 d / √n` fraction of `{0, 1}^n`. -/
theorem poly_f3_agree_parity_le {n d : ℕ} (hn : 1 ≤ n)
    {f : MvPolynomial (Fin n) (ZMod 3)} (hf : f.totalDegree ≤ d) :
    (#(Finset.univ.filter fun x : BitString n =>
        MvPolynomial.eval (bitPoint x) f = bitVal (ZMod 3) (parity n x)) : ℝ) / (2 : ℝ) ^ n ≤
      1 / 2 + 2 * (d : ℝ) / Real.sqrt n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Invertible (2 : ZMod 3) := Smolensky.invertibleTwo (p := 3) (by decide)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Constant polynomial: agrees with parity on at most `2^(n-1)` inputs
    have hdeg0 : f.totalDegree = 0 := Nat.le_zero.1 hf
    have hconst : f = MvPolynomial.C (f.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hdeg0
    have hcard_le : #(Finset.univ.filter fun x : BitString n =>
        MvPolynomial.eval (bitPoint x) f = bitVal (ZMod 3) (parity n x)) ≤ 2 ^ (n - 1) := by
      have heval (x : BitString n) : MvPolynomial.eval (bitPoint x) f = f.coeff 0 := by
        nth_rw 1 [hconst]
        rw [MvPolynomial.eval_C]
      simp_rw [heval]
      generalize f.coeff 0 = c
      have h01 : (0 : ZMod 3) ≠ 1 := zero_ne_one
      have h20 : (2 : ZMod 3) ≠ 0 := by
        intro h
        have h' : ZMod.val ((2 : ℕ) : ZMod 3) = ZMod.val (0 : ZMod 3) := by
          simpa using congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_zero] at h'
        omega
      have h21 : (2 : ZMod 3) ≠ 1 := by
        intro h
        have h' : ZMod.val ((2 : ℕ) : ZMod 3) = ZMod.val (1 : ZMod 3) := by
          simpa using congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_one] at h'
        omega
      have hc : c = (0 : ZMod 3) ∨ c = 1 ∨ c = 2 := match c with
        | ⟨0, _⟩ => Or.inl rfl
        | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr rfl)
      rcases hc with rfl | rfl | rfl
      · have hsub : (Finset.univ.filter fun x : BitString n =>
            (0 : ZMod 3) = bitVal (ZMod 3) (parity n x)) ⊆
            Finset.univ.filter fun x : BitString n => parity n x = false := by
          intro x hx
          have h := (Finset.mem_filter.1 hx).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          cases hp : parity n x
          · rfl
          · rw [hp, bitVal_true] at h; exact absurd h h01
        exact (Finset.card_le_card hsub).trans (card_filter_parity_eq_false hn).le
      · have hsub : (Finset.univ.filter fun x : BitString n =>
            (1 : ZMod 3) = bitVal (ZMod 3) (parity n x)) ⊆
            Finset.univ.filter fun x : BitString n => parity n x = true := by
          intro x hx
          have h := (Finset.mem_filter.1 hx).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          cases hp : parity n x
          · rw [hp, bitVal_false] at h; exact absurd h.symm h01
          · rfl
        exact (Finset.card_le_card hsub).trans (card_filter_parity_eq_true hn).le
      · have hemp : (Finset.univ.filter fun x : BitString n =>
            (2 : ZMod 3) = bitVal (ZMod 3) (parity n x)) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
          have h := (Finset.mem_filter.1 hx).2
          cases hp : parity n x
          · rw [hp, bitVal_false] at h; exact h20 h
          · rw [hp, bitVal_true] at h; exact h21 h
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    exact_mod_cast (by omega : #(Finset.univ.filter fun x : BitString n =>
        MvPolynomial.eval (bitPoint x) f = bitVal (ZMod 3) (parity n x)) * 2 ≤ 1 * 2 ^ n)
  · have hmem : (fun x : BitString n => MvPolynomial.eval (bitPoint x) f) ∈
        lowDegree (ZMod 3) (Fin n) d := BitString.eval_mem_lowDegree f hf
    have hagree := card_agree_parity_le hmem
    have hagreeR : (#(Finset.univ.filter fun x : BitString n =>
        MvPolynomial.eval (bitPoint x) f = bitVal (ZMod 3) (parity n x)) : ℝ) ≤
        (#(Finset.univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 + d) : ℝ) := by
      exact_mod_cast hagree
    have hbound := hagreeR.trans (card_subsets_le_half_add_le hn)
    rw [div_le_iff₀ (by positivity)]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    calc (#(Finset.univ.filter fun x : BitString n =>
            MvPolynomial.eval (bitPoint x) f = bitVal (ZMod 3) (parity n x)) : ℝ)
        ≤ (2 : ℝ) ^ n * (1 / 2 + ((d : ℝ) + 1) / Real.sqrt n) := hbound
      _ ≤ (2 : ℝ) ^ n * (1 / 2 + 2 * (d : ℝ) / Real.sqrt n) := by
          gcongr
          linarith
      _ = (1 / 2 + 2 * (d : ℝ) / Real.sqrt n) * (2 : ℝ) ^ n := mul_comm _ _

/-! ### Real polynomial approximation and degree lower bounds -/

/-- For every unbounded fan-in circuit `C` of total size at most
`S` (`n + C.size ≤ S`, `2 ≤ S`) and depth `≤ d`, there is a real function `g : {0, 1}^n → ℝ` of
degree `O((log S)^{2d})` (explicitly at most `(12 * (⌊log₂ S⌋ + 1)^2)^d`) that agrees with `C` on
at least a `3 / 4` fraction of `{0, 1}^n`. -/
theorem real_poly_approx_circuit {n d S : ℕ} (hS : 2 ≤ S)
    (C : Circuit Unbounded.signature n 1) (hsize : n + C.size ≤ S) (hdepth : C.depth ≤ d) :
    ∃ g : BitString n → ℝ,
      BitString.totalDegree g ≤ (12 * (Nat.log 2 S + 1) ^ 2) ^ d ∧
      (3 / 4 : ℝ) * (2 : ℝ) ^ n ≤
        (#(Finset.univ.filter fun x : BitString n =>
          g x = bitVal ℝ (C.eval Unbounded.interpretation x 0)) : ℝ) := by
  classical
  set C' := Unbounded.dedup C
  have hfan : C'.FanInAtMost S :=
    Program.fanInAtMost_iff.2 fun k => (Unbounded.arity_lines_dedup_le C k).trans hsize
  set ℓ : ℕ := Nat.log 2 S + 1
  set s : ℕ := 4 * (Nat.log 2 S + 3)
  have hℓs : 2 ≤ ℓ * s := by
    have hℓ1 : 1 ≤ ℓ := by omega
    have hs2 : 2 ≤ s := by omega
    nlinarith
  have hSr : S < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two S
  let ν : PMF (BitString n) := Cslib.Probability.PMF.uniformOfFintype (BitString n)
  obtain ⟨g, hg_mem, -, W, -, -, hW_err, hW_exact⟩ :=
    Braverman.exists_lowDegree_approx ν hℓs hSr C' hfan
  have hℓs_le : ℓ * s ≤ 12 * (Nat.log 2 S + 1) ^ 2 := by
    dsimp only [ℓ, s]
    nlinarith
  have hg_deg : BitString.totalDegree g ≤ (12 * (Nat.log 2 S + 1) ^ 2) ^ d := by
    refine (BitString.totalDegree_le_of_mem_lowDegree hg_mem).trans ?_
    have hC'_dep : C'.depth ≤ d := (Unbounded.depth_dedup_le C).trans hdepth
    calc (ℓ * s) ^ C'.depth ≤ (12 * (Nat.log 2 S + 1) ^ 2) ^ C'.depth :=
          Nat.pow_le_pow_left hℓs_le _
      _ ≤ (12 * (Nat.log 2 S + 1) ^ 2) ^ d :=
          Nat.pow_le_pow_right (by positivity) hC'_dep
  refine ⟨g, hg_deg, ?_⟩
  -- Bound `(41 / 50) ^ s * C'.size ≤ 1 / 4`
  have h41_4 : (41 / 50 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
  have hpow_err : (41 / 50 : ℝ) ^ s ≤ 1 / (4 * (S : ℝ)) := by
    have hSlt : (S : ℝ) < 2 * (2 : ℝ) ^ (Nat.log 2 S) := by
      have := Nat.lt_pow_succ_log_self one_lt_two S
      rw [pow_succ'] at this
      exact_mod_cast this
    calc (41 / 50 : ℝ) ^ s = ((41 / 50 : ℝ) ^ 4) ^ (Nat.log 2 S + 3) := by
          simp only [s, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 S + 3) := pow_le_pow_left₀ (by positivity) h41_4 _
      _ = 1 / (4 * (2 * (2 : ℝ) ^ (Nat.log 2 S))) := by
          rw [one_div, inv_pow, pow_add]; norm_num; ring
      _ ≤ 1 / (4 * (S : ℝ)) := by gcongr
  have hC'size : (C'.size : ℝ) ≤ S := by
    have : C'.size ≤ S := by rw [Unbounded.size_dedup]; omega
    exact_mod_cast this
  have hmiss_prob :
      (∑ x with W.eval Unbounded.interpretation x 0 = true, (ν x).toReal) ≤ 1 / 4 := by
    calc _ ≤ (41 / 50 : ℝ) ^ s * C'.size := hW_err
      _ ≤ (1 / (4 * (S : ℝ))) * S := mul_le_mul hpow_err hC'size (by positivity) (by positivity)
      _ = 1 / 4 := by
          have hS0 : (S : ℝ) ≠ 0 := by positivity
          field_simp [hS0]
  -- Convert `ν`-probability to counting over `BitString n`
  have hν_val (x : BitString n) : (ν x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
    simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hW_card : (#(Finset.univ.filter fun x : BitString n =>
      W.eval Unbounded.interpretation x 0 = true) : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
    simp_rw [hν_val] at hmiss_prob
    rw [Finset.sum_const, nsmul_eq_mul] at hmiss_prob
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hmiss_prob
    linarith
  have hsub : (Finset.univ.filter fun x : BitString n =>
      W.eval Unbounded.interpretation x 0 = false) ⊆
      Finset.univ.filter fun x : BitString n =>
        g x = bitVal ℝ (C.eval Unbounded.interpretation x 0) := by
    intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h1 := hW_exact x (Finset.mem_filter.1 hx).2
    simpa [C'] using h1
  have htot : #(Finset.univ.filter fun x : BitString n =>
        W.eval Unbounded.interpretation x 0 = true) +
      #(Finset.univ.filter fun x : BitString n =>
        W.eval Unbounded.interpretation x 0 = false) = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x => W.eval Unbounded.interpretation x 0 = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at h
    exact h
  have htotR : (#(Finset.univ.filter fun x : BitString n =>
        W.eval Unbounded.interpretation x 0 = true) : ℝ) +
      (#(Finset.univ.filter fun x : BitString n =>
        W.eval Unbounded.interpretation x 0 = false) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast htot
  have hle_ag : (#(Finset.univ.filter fun x : BitString n =>
        W.eval Unbounded.interpretation x 0 = false) : ℝ) ≤
      (#(Finset.univ.filter fun x : BitString n =>
        g x = bitVal ℝ (C.eval Unbounded.interpretation x 0)) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- Any real function `g : {0, 1}^n → ℝ` (`n ≥ 1`) that agrees
with `PARITY` on at least a `3 / 4` fraction of `{0, 1}^n` has total degree at least `√n / 8`
(i.e. `Ω(√n)`). -/
theorem real_poly_agree_parity_degree_ge {n : ℕ} (hn : 1 ≤ n) (g : BitString n → ℝ)
    (hagree : (3 / 4 : ℝ) * (2 : ℝ) ^ n ≤
      (#(Finset.univ.filter fun x : BitString n =>
        g x = bitVal ℝ (parity n x)) : ℝ)) :
    Real.sqrt n / 8 ≤ (BitString.totalDegree g : ℝ) := by
  classical
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  set t := BitString.totalDegree g
  have hg_mem : g ∈ lowDegree ℝ (Fin n) t := BitString.mem_lowDegree_totalDegree g
  -- First show `1 ≤ t` (a degree-0 constant agrees with parity on at most `1/2 < 3/4` of inputs)
  have ht1 : 1 ≤ t := by
    by_contra ht0
    have htz : t = 0 := by omega
    rw [htz] at hg_mem
    have hfc : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff g S = 0 := fun S hS =>
      BitString.mem_lowDegree_iff_fourierCoeff_eq_zero.1 hg_mem S
        (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS))
    have hconst : ∀ x : BitString n, g x = fourierCoeff g ∅ := fun x => by
      rw [← sum_fourierCoeff_mul_chi g x, Finset.sum_eq_single ∅
        (fun S _ hS => by rw [hfc S hS, zero_mul]) (by simp), chi_empty, mul_one]
    set c : ℝ := fourierCoeff g ∅
    have hle_half : (#(Finset.univ.filter fun x : BitString n =>
        g x = bitVal ℝ (parity n x)) : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
      have hcard_le : #(Finset.univ.filter fun x : BitString n =>
          g x = bitVal ℝ (parity n x)) ≤ 2 ^ (n - 1) := by
        simp_rw [hconst]
        by_cases hc0 : c = 0
        · refine (Finset.card_le_card fun x hx => ?_).trans (card_filter_parity_eq_false hn).le
          have h := (Finset.mem_filter.1 hx).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          cases hp : parity n x
          · rfl
          · rw [hc0, hp, bitVal_true] at h; norm_num at h
        · by_cases hc1 : c = 1
          · refine (Finset.card_le_card fun x hx => ?_).trans (card_filter_parity_eq_true hn).le
            have h := (Finset.mem_filter.1 hx).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            cases hp : parity n x
            · rw [hc1, hp, bitVal_false] at h; norm_num at h
            · rfl
          · have hemp : (Finset.univ.filter fun x : BitString n =>
                c = bitVal ℝ (parity n x)) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun x hx => by
                have h := (Finset.mem_filter.1 hx).2
                cases hp : parity n x <;> rw [hp] at h <;> simp [bitVal] at h <;> contradiction
            rw [hemp, Finset.card_empty]
            exact Nat.zero_le _
      have h2 : (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
        have hnat : 2 * 2 ^ (n - 1) = 2 ^ n := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
        have hR : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by exact_mod_cast hnat
        linarith
      rw [← h2]
      exact_mod_cast hcard_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  -- Apply Smolensky/Razborov counting bound over `ℝ`
  have hcard : (#(Finset.univ.filter fun x : BitString n =>
      g x = bitVal ℝ (parity n x)) : ℝ) ≤
      (2 : ℝ) ^ n * (1 / 2 + ((t : ℝ) + 1) / Real.sqrt n) :=
    (by exact_mod_cast card_agree_parity_le hg_mem :
      (#(Finset.univ.filter fun x : BitString n => g x = bitVal ℝ (parity n x)) : ℝ) ≤
        (#(Finset.univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 + t) : ℝ)).trans
      (card_subsets_le_half_add_le hn)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfrac : (1 / 4 : ℝ) ≤ ((t : ℝ) + 1) / Real.sqrt n := by nlinarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [le_div_iff₀ hsqrt] at hfrac
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  linarith

/-- **Real polynomial-method lower bound on `PARITY`**: for every depth `d ≥ 1`,
there exist `c > 0` and `N` such that for all `n ≥ N`, any unbounded fan-in circuit `C` of depth
at most `d` computing `PARITY` on `n` bits satisfies `n + C.size ≥ 2 ^ (c * n ^ (1 / (4 * d)))`. -/
theorem parity_lower_bound_polynomial_method {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (parity n)) → C.depth ≤ d →
      (2 : ℝ) ^ (c * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹)) ≤ (n + C.size : ℝ) := by
  -- Combining circuit approximation and parity degree bounds yields `log₂ S + 1 ≥ c₀ n^(1/(4d))`
  set c₀ : ℝ := (1 / 8 : ℝ) ^ (((2 * d : ℕ) : ℝ)⁻¹) / Real.sqrt 12
  have hc₀_pos : 0 < c₀ := by positivity
  set c : ℝ := c₀ / 2
  have hc_pos : 0 < c := by positivity
  -- Pick `N ≥ 2` large enough that `c * n^(1/(4d)) ≥ 2`, so `c₀ n^(1/(4d)) - 2 ≥ c n^(1/(4d))`
  have h4d_ne : (4 * d : ℕ) ≠ 0 := by omega
  set N : ℕ := max 2 (Nat.ceil ((2 / c) ^ (4 * d)))
  refine ⟨c, hc_pos, N, fun n hn C hC hCd => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn1 : 1 ≤ n := by omega
  set S : ℕ := n + C.size
  have hS2 : 2 ≤ S := by omega
  obtain ⟨g, hg_deg, hg_agree⟩ := real_poly_approx_circuit hS2 C le_rfl hCd
  have heval : ∀ x : BitString n, C.eval Unbounded.interpretation x 0 = parity n x :=
    fun x => congrFun (hC x) 0
  simp_rw [heval] at hg_agree
  have hdeg_ge := real_poly_agree_parity_degree_ge hn1 g hg_agree
  have hcomb : Real.sqrt n / 8 ≤ (12 * ((Nat.log 2 S : ℝ) + 1) ^ 2) ^ d := by
    have hdegR : (BitString.totalDegree g : ℝ) ≤ ((12 * (Nat.log 2 S + 1) ^ 2) ^ d : ℝ) := by
      exact_mod_cast hg_deg
    exact hdeg_ge.trans hdegR
  -- Take `(2 * d)`-th roots of both sides
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2d_ne : (2 * d : ℕ) ≠ 0 := by omega
  have hlhs_rpow : (Real.sqrt n / 8) ^ (((2 * d : ℕ) : ℝ)⁻¹) =
      (1 / 8 : ℝ) ^ (((2 * d : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hnR]
    congr 2
    push_cast
    ring
  have hrhs_rpow : ((12 * ((Nat.log 2 S : ℝ) + 1) ^ 2) ^ d) ^ (((2 * d : ℕ) : ℝ)⁻¹) =
      Real.sqrt 12 * ((Nat.log 2 S : ℝ) + 1) := by
    have hbase : (0 : ℝ) ≤ 12 * ((Nat.log 2 S : ℝ) + 1) ^ 2 := by positivity
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hbase]
    have hexp : (d : ℝ) * (((2 * d : ℕ) : ℝ)⁻¹) = 1 / 2 := by
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast; field_simp [hdR]
    rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]
  have hroot := Real.rpow_le_rpow (by positivity) hcomb
    (by positivity : (0 : ℝ) ≤ (((2 * d : ℕ) : ℝ)⁻¹))
  rw [hlhs_rpow, hrhs_rpow] at hroot
  have hlog_ge : c₀ * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹) ≤ (Nat.log 2 S : ℝ) + 1 := by
    simp only [c₀, div_mul_eq_mul_div]
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith
  have hbig : 2 / c ≤ (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹) := by
    have hceil : (2 / c) ^ (4 * d) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
    have hr := Real.rpow_le_rpow (by positivity) hceil
      (by positivity : (0 : ℝ) ≤ (((4 * d : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by positivity) h4d_ne] at hr
  have hlog_ge2 : c * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹) ≤ (Nat.log 2 S : ℝ) := by
    have h2le : 2 ≤ c * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹) := by
      have := mul_le_mul_of_nonneg_left hbig hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    have hc0 : c₀ = 2 * c := by simp only [c]; ring
    rw [hc0] at hlog_ge
    linarith
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 S : ℝ) ≤ (S : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : S ≠ 0)
  calc (2 : ℝ) ^ (c * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹))
      ≤ (2 : ℝ) ^ (Nat.log 2 S : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ge2
    _ ≤ (S : ℝ) := hpow_le
    _ = (n + C.size : ℝ) := by simp [S]

/-- **Explicit `AC^0[3]` size lower bound for `PARITY`**: for every depth `d ≥ 1`,
there exist `c > 0` and `N` such that for all `n ≥ N`, any `AC^0[3]` circuit of depth at most `d`
computing `PARITY` on `n` bits has size at least `2 ^ (c * n ^ (1 / (4 * d)))` (and in fact
`2 ^ (c * n ^ (1 / (2 * d)))`). -/
theorem parity_ac0_mod3_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate 3)) (single (parity n)) →
      C.depth ≤ d →
      (2 : ℝ) ^ (c * (n : ℝ) ^ (((2 * d : ℕ) : ℝ)⁻¹)) ≤ (C.size : ℝ) ∧
      (2 : ℝ) ^ (c * (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹)) ≤ (C.size : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set c₀ : ℝ := (1 / 20 : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  set c : ℝ := c₀ / 2
  have hc_pos : 0 < c := by positivity
  have h2d_ne : (2 * d : ℕ) ≠ 0 := by omega
  set N : ℕ := max 2 (Nat.ceil ((4 / c) ^ (2 * d)))
  refine ⟨c, hc_pos, N, fun n hn C hC hCd => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  set r : ℝ := (n : ℝ) ^ (((2 * d : ℕ) : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hbig : 4 / c ≤ r := by
    have hceil : (4 / c) ^ (2 * d) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
    have h := Real.rpow_le_rpow (by positivity) hceil
      (by positivity : (0 : ℝ) ≤ (((2 * d : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by positivity) h2d_ne] at h
  have h4le : 4 ≤ c * r := by
    have := mul_le_mul_of_nonneg_left hbig hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
  set ℓ : ℕ := Nat.floor (c₀ * r)
  have hc0_eq : c₀ * r = 2 * (c * r) := by simp only [c]; ring
  have hℓ1 : 1 ≤ ℓ := Nat.le_floor (by norm_num; linarith)
  have hℓ_le : (ℓ : ℝ) ≤ c₀ * r := Nat.floor_le (by positivity)
  have h2ℓ_pow : ((2 * ℓ) ^ d : ℝ) ≤ Real.sqrt n / 20 := by
    have h2ℓ : (2 * ℓ : ℝ) ≤ (1 / 20 : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) * r := by
      simp only [c₀] at hℓ_le; linarith
    have hpow := pow_le_pow_left₀ (by positivity) h2ℓ d
    have hright : ((1 / 20 : ℝ) ^ (((d : ℕ) : ℝ)⁻¹) * r) ^ d = Real.sqrt n / 20 := by
      rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega : d ≠ 0),
        ← Real.rpow_natCast r d, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : (((2 * d : ℕ) : ℝ)⁻¹) * (d : ℝ) = 1 / 2 := by
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast; field_simp [hdR]
      rw [hexp, ← Real.sqrt_eq_rpow]
      ring
    rw [hright] at hpow
    exact hpow
  have hsmol_hyp : 100 * (((3 - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 := by
    have hmono : ((2 * ℓ) ^ C.depth : ℝ) ≤ ((2 * ℓ) ^ d : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2 * ℓ) hCd
    have h1 : (1 : ℝ) ≤ ((2 * ℓ) ^ d : ℝ) := by
      exact_mod_cast Nat.one_le_pow d (2 * ℓ) (by omega)
    have hsum : ((2 * ℓ) ^ C.depth : ℝ) + 1 ≤ Real.sqrt n / 10 := by linarith
    have hsq : (((2 * ℓ) ^ C.depth : ℝ) + 1) ^ 2 ≤ (n : ℝ) / 100 := by
      calc (((2 * ℓ) ^ C.depth : ℝ) + 1) ^ 2 ≤ (Real.sqrt n / 10) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum 2
        _ = (n : ℝ) / 100 := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
    have hR : (100 : ℝ) * (((2 * ℓ) ^ C.depth : ℝ) + 1) ^ 2 ≤ (n : ℝ) + 1 := by linarith
    exact_mod_cast (by simpa using hR :
      ((100 * (((3 - 1) * ℓ) ^ C.depth + 1) ^ 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  have hbound := Smolensky.two_mul_two_pow_le_size_of_computes_parity (p := 3) (by decide)
    hC hℓ1 hsmol_hyp
  have hboundR : 2 * (2 : ℝ) ^ ℓ ≤ 5 * (C.size : ℝ) := by exact_mod_cast hbound
  have hcr_le : c * r + 3 ≤ (ℓ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c₀ * r)
    linarith
  have h2_2d : (2 : ℝ) ^ (c * r) ≤ (C.size : ℝ) := by
    have h1 : (2 : ℝ) ^ (c * r + 3) ≤ (2 : ℝ) ^ (ℓ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcr_le
    rw [Real.rpow_add two_pos, Real.rpow_natCast] at h1
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [h8] at h1
    linarith
  refine ⟨h2_2d, ?_⟩
  have h4le2 : (n : ℝ) ^ (((4 * d : ℕ) : ℝ)⁻¹) ≤ r := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
    exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : 2 * d ≤ 4 * d))
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left h4le2 hc_pos.le)).trans h2_2d


end CslibFrontier.Foundations.BooleanAnalysis
