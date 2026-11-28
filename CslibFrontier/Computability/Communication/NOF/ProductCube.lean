module

public import CslibFrontier.Computability.Communication.NOF.Cube
public import CslibFrontier.Computability.Communication.NOF.Protocol
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Measure Cube Bound and Real-Valued NOF Discrepancy

Generalizes the multiparty number-on-forehead (NOF) cube lemma and discrepancy bound from uniform
distributions on Boolean functions to arbitrary finite product probability distributions
`Cslib.Probability.PMF.pi μ` and arbitrary real-valued functions `F : (∀ i, X i) → ℝ`.

## Main results

* `CslibFrontier.Communication.NOF.pow_sum_pi_mul_prod_le`: product-measure cube inequality
  `(𝔼_{x ~ pi μ}[F(x) ∏_{i ∈ T} g_i(x)]) ^ (2 ^ #T) ≤`
  `𝔼_{a, b ~ pi μ}[∏_{S ⊆ T} F(S.piecewise b a)]`.
* `CslibFrontier.Communication.NOF.abs_sum_cylinderIntersection_pow_le_cube`: cylinder-intersection
  moment bound under arbitrary finite product distributions.
* `CslibFrontier.Communication.NOF.product_cube_nonneg`: nonnegativity of the product cube
  expectation whenever the party index set is nonempty.
* `CslibFrontier.Communication.NOF.real_protocol_abs_sum_le_cylinder`: correlation bound for any
  `NOF.Protocol X Bool` against any real-valued function over a cylinder intersection.
* `CslibFrontier.Communication.NOF.real_protocol_corr_le_cube`: full-domain correlation bound
  `|𝔼_{x ~ pi μ}[F(x) · signVal (p.run x)]| ≤ 2 ^ p.depth · R ^ (1 / 2 ^ #ι)`.
-/

public section

namespace CslibFrontier.Communication.NOF

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

section WeightedInequalities

variable {α : Type*} [Fintype α]

private theorem sq_sum_pmf_mul_le (p : PMF α) (f g : α → ℝ) :
    (∑ a, (p a).toReal * (f a * g a)) ^ 2 ≤
      (∑ a, (p a).toReal * f a ^ 2) * (∑ a, (p a).toReal * g a ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (p a).toReal * f a) (fun a => Real.sqrt (p a).toReal * g a)
  have hL : ∑ a, (Real.sqrt (p a).toReal * f a) * (Real.sqrt (p a).toReal * g a) =
      ∑ a, (p a).toReal * (f a * g a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsq : Real.sqrt (p a).toReal * Real.sqrt (p a).toReal = (p a).toReal :=
      Real.mul_self_sqrt ENNReal.toReal_nonneg
    calc (Real.sqrt (p a).toReal * f a) * (Real.sqrt (p a).toReal * g a)
        = (Real.sqrt (p a).toReal * Real.sqrt (p a).toReal) * (f a * g a) := by ring
      _ = (p a).toReal * (f a * g a) := by rw [hsq]
  have hR1 : ∑ a, (Real.sqrt (p a).toReal * f a) ^ 2 = ∑ a, (p a).toReal * f a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hR2 : ∑ a, (Real.sqrt (p a).toReal * g a) ^ 2 = ∑ a, (p a).toReal * g a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rwa [hL, hR1, hR2] at hcs

private theorem sq_sum_pmf_le (p : PMF α) (f : α → ℝ) :
    (∑ a, (p a).toReal * f a) ^ 2 ≤ ∑ a, (p a).toReal * f a ^ 2 := by
  have h := sq_sum_pmf_mul_le p (fun _ => 1) f
  simp only [one_mul, one_pow, mul_one, Cslib.Probability.PMF.sum_toReal] at h
  exact h

private theorem pow_two_pow_sum_pmf_le (p : PMF α) (f : α → ℝ) :
    ∀ k : ℕ, (∑ a, (p a).toReal * f a) ^ (2 ^ k) ≤ ∑ a, (p a).toReal * f a ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', pow_mul]
    have h1 := pow_le_pow_left₀ (sq_nonneg _) (sq_sum_pmf_le p f) (2 ^ k)
    have h2 := pow_two_pow_sum_pmf_le p (fun a => f a ^ 2) k
    refine h1.trans (h2.trans_eq ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pow_mul, ← pow_succ']

private theorem sum_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, PMF (X i)) (j : ι)
    (F : (∀ i, X i) → ℝ) :
    ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
        ∑ c : X j, (μ j c).toReal * F (update x j c) =
      ∑ x, (Cslib.Probability.PMF.pi μ x).toReal * F x := by
  classical
  have hker :
      ((Cslib.Probability.PMF.pi μ).bind fun x => (μ j).map fun c => update x j c) =
        Cslib.Probability.PMF.pi μ := by
    ext y
    rw [PMF.bind_apply]
    simp only [PMF.map_apply]
    have hinner (x : ∀ i, X i) :
        (∑' c : X j, if y = update x j c then μ j c else 0) =
          if ∀ i, i ≠ j → x i = y i then μ j (y j) else 0 := by
      rw [tsum_fintype]
      split_ifs with hmatch
      · rw [Finset.sum_eq_single (y j)]
        · have hy : y = update x j (y j) := funext fun i => by
            by_cases hi : i = j
            · subst hi; simp
            · simp [hi, (hmatch i hi).symm]
          rw [← hy]; simp
        · intro c _ hc
          have hne : y ≠ update x j c := fun h => hc (by simpa using (congrFun h j).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun c _ => ?_
        have hne : y ≠ update x j c := by
          intro h
          apply hmatch
          intro i hi
          simpa [hi] using (congrFun h i).symm
        simp [hne]
    trans (∑' x : ∀ i, X i, Cslib.Probability.PMF.pi μ x *
      if ∀ i, i ≠ j → x i = y i then μ j (y j) else 0)
    · refine tsum_congr fun x => congrArg (Cslib.Probability.PMF.pi μ x * ·) ?_
      refine (tsum_congr fun c => ?_).trans (hinner x)
      by_cases h : y = update x j c <;> simp [h]
    rw [tsum_fintype]
    have hfilt :
        ∑ x : ∀ i, X i, Cslib.Probability.PMF.pi μ x *
            (if ∀ i, i ≠ j → x i = y i then μ j (y j) else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : ∀ i, X i => ∀ i, i ≠ j → x i = y i),
            Cslib.Probability.PMF.pi μ x * μ j (y j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hfilt]
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : ∀ i, X i => ∀ i, i ≠ j → x i = y i),
            Cslib.Probability.PMF.pi μ x * μ j (y j) =
          ∑ d : X j, Cslib.Probability.PMF.pi μ (update y j d) * μ j (y j) := by
      refine Finset.sum_bij
        (fun x _ => x j)
        (fun _ _ => Finset.mem_univ _)
        ?_ ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext i
        by_cases hi : i = j
        · subst hi; exact heq
        · rw [hx₁ i hi, hx₂ i hi]
      · intro d _
        refine ⟨update y j d, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp [hi]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxu : update y j (x j) = x := funext fun i => by
          by_cases hi : i = j
          · subst hi; simp
          · simp [hi, hx i hi]
        rw [hxu]
    rw [hbij]
    have hfac (d : X j) :
        Cslib.Probability.PMF.pi μ (update y j d) * μ j (y j) =
          Cslib.Probability.PMF.pi μ y * μ j d := by
      simp only [Cslib.Probability.PMF.pi_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => μ i (update y j d i)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => μ i (y i)) (Finset.mem_univ j)]
      have herase :
          ∏ i ∈ Finset.univ.erase j, μ i (update y j d i) =
            ∏ i ∈ Finset.univ.erase j, μ i (y i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [herase, update_self]
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hsum1 : ∑ d : X j, μ j d = 1 := by simpa [tsum_fintype] using (μ j).tsum_coe
    rw [hsum1, mul_one]
  have hmap := Cslib.Probability.PMF.sum_bind_mul (Cslib.Probability.PMF.pi μ)
    (fun x => (μ j).map fun c => update x j c) F
  rw [hker] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg _ (Cslib.Probability.PMF.sum_map_mul (μ j) (fun c => update x j c) F).symm

end WeightedInequalities

section ProductCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

omit [Fintype ι] [(i : ι) → Fintype (X i)] in
private theorem piecewise_update_update {S : Finset ι} {j : ι} (hj : j ∉ S) (a b : ∀ i, X i)
    (c d : X j) :
    S.piecewise (update b j d) (update a j c) = update (S.piecewise b a) j c := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hj]
  · by_cases hi : i ∈ S <;> simp [hi, hij]

omit [Fintype ι] [(i : ι) → Fintype (X i)] in
private theorem piecewise_insert_update_update {S : Finset ι} {j : ι} (hj : j ∉ S)
    (a b : ∀ i, X i) (c d : X j) :
    (insert j S).piecewise (update b j d) (update a j c) = update (S.piecewise b a) j d := by
  rw [piecewise_insert, piecewise_update_update hj, update_idem, update_self]

/-- **Product-measure cube lemma**: for any product distribution `PMF.pi μ`, any real-valued
function `F`, and bounded functions `g i` not depending on coordinate `i`,
`(𝔼_{x ~ pi μ}[F(x) ∏_{i ∈ T} g_i(x)]) ^ (2 ^ #T) ≤
  𝔼_{a, b ~ pi μ}[∏_{S ⊆ T} F(S.piecewise b a)]`. -/
theorem pow_sum_pi_mul_prod_le (μ : ∀ i, PMF (X i)) (T : Finset ι)
    (F : (∀ i, X i) → ℝ) (g : ι → (∀ i, X i) → ℝ)
    (hg : ∀ i ∈ T, ∀ x (e : X i), g i (update x i e) = g i x)
    (hg1 : ∀ i ∈ T, ∀ x, |g i x| ≤ 1) :
    (∑ x, (Cslib.Probability.PMF.pi μ x).toReal * (F x * ∏ i ∈ T, g i x)) ^ (2 ^ #T) ≤
      ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
        ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
          ∏ S ∈ T.powerset, F (S.piecewise b a) := by
  induction T using Finset.induction_on generalizing F g with
  | empty =>
    simp only [card_empty, pow_zero, pow_one, prod_empty, mul_one, powerset_empty, prod_singleton,
      piecewise_empty]
    have hsum : ∀ a, ∑ b, (Cslib.Probability.PMF.pi μ b).toReal * F a = F a := fun a => by
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    simp_rw [hsum]
    exact le_rfl
  | @insert j T hj ih =>
    rw [card_insert_of_notMem hj, pow_succ', pow_mul]
    have hres :
        ∑ x, (Cslib.Probability.PMF.pi μ x).toReal * (F x * ∏ i ∈ insert j T, g i x) =
          ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
            (g j x * ∑ c : X j, (μ j c).toReal *
              (F (update x j c) * ∏ i ∈ T, g i (update x j c))) := by
      rw [← sum_pi_update μ j (fun x => F x * ∏ i ∈ insert j T, g i x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [prod_insert hj, hg j (mem_insert_self j T) x c]
      ring
    have hcs :
        (∑ x, (Cslib.Probability.PMF.pi μ x).toReal * (F x * ∏ i ∈ insert j T, g i x)) ^ 2 ≤
          ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
            (∑ c : X j, (μ j c).toReal *
              (F (update x j c) * ∏ i ∈ T, g i (update x j c))) ^ 2 := by
      rw [hres]
      refine (sq_sum_pmf_mul_le (Cslib.Probability.PMF.pi μ) (g j) _).trans ?_
      refine mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) ?_
      calc ∑ x, (Cslib.Probability.PMF.pi μ x).toReal * g j x ^ 2
          ≤ ∑ x, (Cslib.Probability.PMF.pi μ x).toReal := Finset.sum_le_sum fun x _ => by
            refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hg1 j (mem_insert_self j T) x)
        _ = 1 := Cslib.Probability.PMF.sum_toReal _
    have hexp :
        ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
            (∑ c : X j, (μ j c).toReal *
              (F (update x j c) * ∏ i ∈ T, g i (update x j c))) ^ 2 =
          ∑ c : X j, (μ j c).toReal *
            ∑ d : X j, (μ j d).toReal *
              ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
                ((F (update x j c) * F (update x j d)) *
                  ∏ i ∈ T, (g i (update x j c) * g i (update x j d))) := by
      have hsq (x : ∀ i, X i) :
          (∑ c : X j, (μ j c).toReal *
              (F (update x j c) * ∏ i ∈ T, g i (update x j c))) ^ 2 =
            ∑ c : X j, (μ j c).toReal *
              ∑ d : X j, (μ j d).toReal *
                ((F (update x j c) * F (update x j d)) *
                  ∏ i ∈ T, (g i (update x j c) * g i (update x j d))) := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [prod_mul_distrib]
        ring
      simp_rw [hsq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [mul_left_comm (Cslib.Probability.PMF.pi μ _).toReal (μ j c).toReal,
        ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun x _ => by ring
    have hih (c d : X j) :
        (∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
            ((F (update x j c) * F (update x j d)) *
              ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) ≤
          ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
            ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
              ∏ S ∈ T.powerset,
                (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) := by
      refine ih (fun x => F (update x j c) * F (update x j d))
        (fun i x => g i (update x j c) * g i (update x j d))
        (fun i hi x e => ?_) (fun i hi x => ?_)
      · by_cases hij : i = j
        · subst hij; simp only [update_idem]
        · rw [update_comm hij e c x, update_comm hij e d x,
            hg i (mem_insert_of_mem hi), hg i (mem_insert_of_mem hi)]
      · rw [abs_mul]
        have h1 := hg1 i (mem_insert_of_mem hi)
        exact (mul_le_mul (h1 _) (h1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hcube :
        ∑ c : X j, (μ j c).toReal *
          ∑ d : X j, (μ j d).toReal *
            ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
              ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
                ∏ S ∈ T.powerset,
                  (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) =
          ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
            ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
              ∏ S ∈ (insert j T).powerset, F (S.piecewise b a) := by
      symm
      calc _ = ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
            ∑ c : X j, (μ j c).toReal *
              ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
                ∑ d : X j, (μ j d).toReal *
                  ∏ S ∈ (insert j T).powerset,
                    F (S.piecewise (update b j d) (update a j c)) := by
            rw [← sum_pi_update μ j (fun a =>
              ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
                ∏ S ∈ (insert j T).powerset, F (S.piecewise b a))]
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            exact (sum_pi_update μ j (fun b =>
              ∏ S ∈ (insert j T).powerset, F (S.piecewise b (update a j c)))).symm
        _ = ∑ c : X j, (μ j c).toReal *
              ∑ d : X j, (μ j d).toReal *
                ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
                  ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
                    ∏ S ∈ (insert j T).powerset,
                      F (S.piecewise (update b j d) (update a j c)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            trans ∑ a, ∑ d : X j, ∑ b, (Cslib.Probability.PMF.pi μ a).toReal * ((μ j c).toReal *
              ((Cslib.Probability.PMF.pi μ b).toReal * ((μ j d).toReal *
                ∏ S ∈ (insert j T).powerset, F (S.piecewise (update b j d) (update a j c)))))
            · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => congrArg _ <|
              Finset.sum_congr rfl fun d _ => congrArg _ <|
              Finset.sum_congr rfl fun a _ => congrArg _ <|
              Finset.sum_congr rfl fun b _ => congrArg _ ?_
            rw [prod_powerset_insert hj, ← prod_mul_distrib]
            refine prod_congr rfl fun S hS => ?_
            have hjS : j ∉ S := fun h => hj (mem_powerset.mp hS h)
            rw [piecewise_update_update hjS, piecewise_insert_update_update hjS]
    calc ((∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
              (F x * ∏ i ∈ insert j T, g i x)) ^ 2) ^ (2 ^ #T)
        ≤ (∑ c : X j, (μ j c).toReal *
            ∑ d : X j, (μ j d).toReal *
              ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
                ((F (update x j c) * F (update x j d)) *
                  ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) :=
          hexp ▸ pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ ≤ ∑ c : X j, (μ j c).toReal *
            (∑ d : X j, (μ j d).toReal *
              ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
                ((F (update x j c) * F (update x j d)) *
                  ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) :=
          pow_two_pow_sum_pmf_le (μ j) _ #T
      _ ≤ ∑ c : X j, (μ j c).toReal *
            ∑ d : X j, (μ j d).toReal *
              (∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
                ((F (update x j c) * F (update x j d)) *
                  ∏ i ∈ T, (g i (update x j c) * g i (update x j d)))) ^ (2 ^ #T) :=
          Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (pow_two_pow_sum_pmf_le (μ j) _ #T) ENNReal.toReal_nonneg
      _ ≤ ∑ c : X j, (μ j c).toReal *
            ∑ d : X j, (μ j d).toReal *
              ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
                ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
                  ∏ S ∈ T.powerset,
                    (F (update (S.piecewise b a) j c) * F (update (S.piecewise b a) j d)) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_left (hih c d) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg
      _ = _ := hcube

/-- The signed sum of a real function `F` over a cylinder intersection under `pi μ` raised to the
`2 ^ card ι`-th power is bounded by the product cube expectation. -/
theorem abs_sum_cylinderIntersection_pow_le_cube [Nonempty ι] (μ : ∀ i, PMF (X i))
    (F : (∀ i, X i) → ℝ) (φ : ∀ i, NOF.View X i → Bool) :
    |∑ x with x ∈ NOF.cylinderIntersection φ,
        (Cslib.Probability.PMF.pi μ x).toReal * F x| ^ (2 ^ Fintype.card ι) ≤
      ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
        ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
          ∏ S : Finset ι, F (S.piecewise b a) := by
  rw [(Nat.even_pow' Fintype.card_ne_zero |>.mpr even_two).pow_abs]
  have hsum :
      ∑ x with x ∈ NOF.cylinderIntersection φ, (Cslib.Probability.PMF.pi μ x).toReal * F x =
        ∑ x, (Cslib.Probability.PMF.pi μ x).toReal *
          (F x * ∏ i, if φ i (NOF.view i x) = true then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ NOF.cylinderIntersection φ
    · simp only [hx, ↓reduceIte]
      rw [Finset.prod_eq_one fun i _ => by simp [NOF.mem_cylinderIntersection.mp hx i], mul_one]
    · simp only [hx, ↓reduceIte]
      obtain ⟨i, hi⟩ := not_forall.mp (NOF.mem_cylinderIntersection.not.mp hx)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero, mul_zero]
  rw [hsum]
  have h := pow_sum_pi_mul_prod_le μ Finset.univ F
    (fun i x => if φ i (NOF.view i x) = true then (1 : ℝ) else 0)
    (fun i _ x e => by rw [NOF.view_update_self])
    (fun i _ x => by split_ifs <;> simp)
  rwa [Finset.card_univ, Finset.powerset_univ] at h

/-- Nonnegativity of the product cube expectation whenever `ι` is nonempty. -/
theorem product_cube_nonneg [Nonempty ι] (μ : ∀ i, PMF (X i)) (F : (∀ i, X i) → ℝ) :
    0 ≤ ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
      ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
        ∏ S : Finset ι, F (S.piecewise b a) :=
  (pow_nonneg (abs_nonneg _) _).trans
    (abs_sum_cylinderIntersection_pow_le_cube μ F fun _ _ => true)

/-- **Real-valued protocol discrepancy bound**: splitting cylinder intersections down a protocol `p`
of depth `p.depth`, the correlation of any real-valued `F` with `p.run` is at most
`2 ^ p.depth` times the `2 ^ card ι`-th root of the product cube expectation. -/
theorem real_protocol_abs_sum_le_cylinder [Nonempty ι] (p : NOF.Protocol X Bool)
    (μ : ∀ i, PMF (X i)) (F : (∀ i, X i) → ℝ) (φ : ∀ i, NOF.View X i → Bool) :
    |∑ x with x ∈ NOF.cylinderIntersection φ,
        (Cslib.Probability.PMF.pi μ x).toReal * F x * signVal (p.run x)| ≤
      (2 : ℝ) ^ p.depth *
        (∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
          ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
            ∏ S : Finset ι, F (S.piecewise b a)) ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) := by
  set R := ∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
    ∑ b, (Cslib.Probability.PMF.pi μ b).toReal * ∏ S : Finset ι, F (S.piecewise b a)
  have hR0 : 0 ≤ R := product_cube_nonneg μ F
  have hD0 : 0 ≤ R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) := Real.rpow_nonneg hR0 _
  induction p generalizing φ with
  | output z =>
    simp only [NOF.Protocol.run_output, NOF.Protocol.depth_output, pow_zero, one_mul]
    rw [← Finset.sum_mul, abs_mul, abs_signVal, mul_one]
    have hpow := abs_sum_cylinderIntersection_pow_le_cube μ F φ
    have hpos : (0 : ℝ) < (2 ^ Fintype.card ι : ℕ) := by positivity
    have hr : (|∑ x with x ∈ NOF.cylinderIntersection φ,
        (Cslib.Probability.PMF.pi μ x).toReal * F x| ^ (2 ^ Fintype.card ι : ℕ)) ^
        ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) ≤ R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hpow (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_pow, Nat.cast_ofNat] at hr
    have hcancel : ((2 : ℝ) ^ Fintype.card ι) * (1 / (2 : ℝ) ^ Fintype.card ι) = 1 :=
      mul_one_div_cancel (by positivity)
    rwa [hcancel, Real.rpow_one] at hr
  | speak i send p₀ p₁ ih₀ ih₁ =>
    let ψ (b : Bool) : ∀ j, NOF.View X j → Bool :=
      Function.update φ i fun v => φ i v && (send v == b)
    have hψ (b : Bool) (x : ∀ j, X j) :
        x ∈ NOF.cylinderIntersection (ψ b) ↔
          x ∈ NOF.cylinderIntersection φ ∧ send (NOF.view i x) = b := by
      simp only [NOF.mem_cylinderIntersection, ψ,
        Function.forall_update_iff φ (p :=
          fun j (g : NOF.View X j → Bool) => g (NOF.view j x) = true),
        Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨⟨hi, hb⟩, hne⟩ => ⟨fun j => if hj : j = i then hj ▸ hi else hne j hj, hb⟩,
        fun ⟨h, hb⟩ => ⟨⟨h i, hb⟩, fun j _ => h j⟩⟩
    have hsplit :
        ∑ x with x ∈ NOF.cylinderIntersection φ,
            (Cslib.Probability.PMF.pi μ x).toReal * F x *
              signVal ((NOF.Protocol.speak i send p₀ p₁).run x) =
          ∑ x with x ∈ NOF.cylinderIntersection (ψ false),
              (Cslib.Probability.PMF.pi μ x).toReal * F x * signVal (p₀.run x) +
            ∑ x with x ∈ NOF.cylinderIntersection (ψ true),
              (Cslib.Probability.PMF.pi μ x).toReal * F x * signVal (p₁.run x) := by
      simp only [Finset.sum_filter, hψ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ NOF.cylinderIntersection φ <;>
        cases hs : send (NOF.view i x) <;> simp [hx, hs]
    rw [hsplit]
    have h₀ : (2 : ℝ) ^ p₀.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ one_le_two (le_max_left _ _)
    have h₁ : (2 : ℝ) ^ p₁.depth ≤ 2 ^ max p₀.depth p₁.depth :=
      pow_le_pow_right₀ one_le_two (le_max_right _ _)
    calc _ ≤ |∑ x with x ∈ NOF.cylinderIntersection (ψ false),
              (Cslib.Probability.PMF.pi μ x).toReal * F x * signVal (p₀.run x)| +
            |∑ x with x ∈ NOF.cylinderIntersection (ψ true),
              (Cslib.Probability.PMF.pi μ x).toReal * F x * signVal (p₁.run x)| := abs_add_le _ _
      _ ≤ (2 : ℝ) ^ p₀.depth * R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) +
            (2 : ℝ) ^ p₁.depth * R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) :=
          add_le_add (ih₀ (ψ false)) (ih₁ (ψ true))
      _ ≤ (2 : ℝ) ^ max p₀.depth p₁.depth * R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) +
            (2 : ℝ) ^ max p₀.depth p₁.depth * R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) := by
          gcongr
      _ = (2 : ℝ) ^ (NOF.Protocol.speak i send p₀ p₁).depth *
            R ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) := by
          rw [NOF.Protocol.depth_speak, pow_succ]; ring

/-- Full-domain correlation bound for a `NOF.Protocol X Bool` against any real-valued function
`F` under a finite product distribution `PMF.pi μ`. -/
theorem real_protocol_corr_le_cube [Nonempty ι] (p : NOF.Protocol X Bool)
    (μ : ∀ i, PMF (X i)) (F : (∀ i, X i) → ℝ) :
    |∑ x, (Cslib.Probability.PMF.pi μ x).toReal * F x * signVal (p.run x)| ≤
      (2 : ℝ) ^ p.depth *
        (∑ a, (Cslib.Probability.PMF.pi μ a).toReal *
          ∑ b, (Cslib.Probability.PMF.pi μ b).toReal *
            ∏ S : Finset ι, F (S.piecewise b a)) ^ ((1 : ℝ) / (2 ^ Fintype.card ι : ℝ)) := by
  have h := real_protocol_abs_sum_le_cylinder p μ F (fun _ _ => true)
  have huniv : Finset.univ.filter (fun x : ∀ i, X i =>
      x ∈ NOF.cylinderIntersection (fun _ _ => true)) = Finset.univ := by
    ext x; simp
  rwa [huniv] at h

end ProductCube

end CslibFrontier.Communication.NOF
