module

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.SmallBias
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Closeness of Small-Bias Distributions to Bounded Independence and Moment Bounds

This module establishes:

- **General bias-vector closeness to `k`-wise independence**
  (`exists_isKWiseIndependent_dist_le_exp_mul_sqrt_sum_bias_sq`): every distribution `D` on
  `BitString n` is within statistical distance `exp(k) * √(∑_{1 ≤ |S| ≤ k} bias(D, S)^2)` of some
  `k`-wise independent distribution `Q`, proved via finite-dimensional Hahn–Banach separation and
  `L²`–`L¹` hypercontractivity (`Cslib.BitString.lpNorm_two_le_exp_mul_lpNorm_one`).
- **Closeness of `k`-wise `ε`-biased distributions to `k`-wise independence**
  (`exists_isKWiseIndependent_dist_le_of_isKWiseSmallBias`): for `1 ≤ k ≤ n` and `ε ≥ 0`, every
  `k`-wise `ε`-biased distribution on `BitString n` is within statistical distance
  `(exp(3) * n / k)^(k / 2) * ε` of a `k`-wise independent distribution.
- **Even-moment and tail bounds for `(2k)`-wise independent bits**
  (`expect_signSum_pow_two_mul_le`, `prob_abs_signSum_ge_le`): for any `(2k)`-wise independent
  distribution `D` on `BitString n`, the `(2k)`-th moment of the `±1` coordinate sum is at most
  `√2 * (2 k n / e)^k`, yielding the tail bound
  `Pr[|∑_i (-1)^{D_i}| ≥ t] ≤ √2 * (2 k n / (e t^2))^k`.

## Main definitions

* `CslibFrontier.Probability.SmallBias.signSum`: signed `±1` sum of a bit string.

## Main results

* `CslibFrontier.Probability.SmallBias.exists_isKWiseIndependent_dist_le_exp_mul_sqrt_sum_bias_sq`:
  bias-vector distance bound to the `k`-wise independent polytope.
* `CslibFrontier.Probability.SmallBias.exists_isKWiseIndependent_dist_le_of_isKWiseSmallBias`:
  distance bound from `k`-wise `ε`-bias to `k`-wise independence.
* `CslibFrontier.Probability.SmallBias.expect_signSum_pow_two_mul_le`: `(2k)`-th moment bound for
  `(2k)`-wise independent bit strings.
* `CslibFrontier.Probability.SmallBias.prob_abs_signSum_ge_le`: tail bound for `(2k)`-wise
  independent bit strings.
-/

public section

namespace CslibFrontier.Probability.SmallBias

open Finset Cslib Cslib.BitString Cslib.Probability.PMF Filter
open scoped BigOperators Topology Cslib.Probability.PMF Pointwise

/-- The signed `±1` sum `∑ i, (-1)^(x i)` of a bit string `x : BitString n`. -/
@[expose] def signSum {n : ℕ} (x : BitString n) : ℝ :=
  ∑ i : Fin n, signVal (x i)

private theorem sum_choose_le_exp_div_pow {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ range (k + 1), (n.choose j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hk1.trans hkn)
  set x : ℝ := (k : ℝ) / n
  have hx_pos : 0 < x := div_pos hk_pos hn_pos
  have hx_le1 : x ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 hkn)
  have hstep1 : x ^ k * ∑ j ∈ range (k + 1), (n.choose j : ℝ) ≤
      ∑ j ∈ range (k + 1), (n.choose j : ℝ) * x ^ j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hpow : x ^ k ≤ x ^ j := pow_le_pow_of_le_one hx_pos.le hx_le1 hjk
    have : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hstep2 : ∑ j ∈ range (k + 1), (n.choose j : ℝ) * x ^ j ≤ (1 + x) ^ n := by
    rw [add_comm 1 x, add_pow]
    simp_rw [one_pow, mul_one, mul_comm (x ^ _)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hkn))
      (fun _ _ _ => by positivity)
  have hstep3 : (1 + x) ^ n ≤ Real.exp k := by
    calc (1 + x) ^ n ≤ (Real.exp x) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) n
      _ = Real.exp k := by rw [← Real.exp_nat_mul]; simp [x, mul_div_cancel₀ _ hn_pos.ne']
  have hcomb : x ^ k * ∑ j ∈ range (k + 1), (n.choose j : ℝ) ≤ Real.exp k :=
    hstep1.trans (hstep2.trans hstep3)
  have hrhs : Real.exp k / x ^ k = (Real.exp 1 * (n : ℝ) / k) ^ k := by
    rw [show Real.exp k = Real.exp 1 ^ k by rw [← Real.exp_nat_mul, mul_one], ← div_pow]
    congr 1; simp only [x]; field_simp [hk_pos.ne', hn_pos.ne']
  rw [← hrhs, le_div_iff₀ (pow_pos hx_pos k), mul_comm]
  exact hcomb

private theorem prod_odd_mul_two_pow_mul_factorial (k : ℕ) :
    (∏ j ∈ range k, (2 * j + 1)) * (2 ^ k * k.factorial) = (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ, Nat.factorial_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc (∏ j ∈ range k, (2 * j + 1)) * (2 * k + 1) * (2 ^ k * 2 * ((k + 1) * k.factorial))
        = (2 * k + 2) * (2 * k + 1) * ((∏ j ∈ range k, (2 * j + 1)) * (2 ^ k * k.factorial)) := by
          ring
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by rw [ih]; ring

private theorem card_even_fiber_tuples_le (n k : ℕ) :
    #{f : Fin (2 * k) → Fin n | ∀ i : Fin n, Even #{j : Fin (2 * k) | f j = i}} ≤
      (∏ j ∈ range k, (2 * j + 1)) * n ^ k := by
  classical
  induction k with
  | zero =>
    calc #{f : Fin (2 * 0) → Fin n | ∀ i : Fin n, Even #{j : Fin (2 * 0) | f j = i}}
        ≤ #(univ : Finset (Fin 0 → Fin n)) := card_le_card (subset_univ _)
      _ = 1 := by simp
  | succ k ih =>
    set S_succ := (univ : Finset (Fin (2 * (k + 1)) → Fin n)).filter
      fun f => ∀ i : Fin n, Even #{j | f j = i}
    set S_prev := (univ : Finset (Fin (2 * k) → Fin n)).filter
      fun g => ∀ i : Fin n, Even #{j | g j = i}
    have hex_match : ∀ f ∈ S_succ, ∃ p : Fin (2 * k + 1), f p.succ = f 0 := by
      intro f hf
      have heven := (mem_filter.1 hf).2 (f 0)
      have h0mem : (0 : Fin (2 * (k + 1))) ∈ univ.filter fun j => f j = f 0 := by simp
      have hcard_ge2 : 2 ≤ #{j : Fin (2 * (k + 1)) | f j = f 0} := by
        rcases heven with ⟨m, hm⟩
        have hpos : 0 < #{j : Fin (2 * (k + 1)) | f j = f 0} := card_pos.2 ⟨0, h0mem⟩
        omega
      have hne_erase : ((univ.filter fun j : Fin (2 * (k + 1)) => f j = f 0).erase 0).Nonempty := by
        rw [← card_pos, card_erase_of_mem h0mem]; omega
      obtain ⟨j, hj⟩ := hne_erase
      rw [mem_erase, mem_filter] at hj
      refine ⟨j.pred hj.1, ?_⟩
      simpa [Fin.succ_pred] using hj.2.2
    let pick (f : Fin (2 * (k + 1)) → Fin n) : Fin (2 * k + 1) :=
      if h : ∃ p : Fin (2 * k + 1), f p.succ = f 0 then h.choose else ⟨0, Nat.succ_pos _⟩
    have hpick_spec : ∀ f ∈ S_succ, f (pick f).succ = f 0 := fun f hf => by
      have h := hex_match f hf
      simp only [pick, h, ↓reduceDIte]; exact h.choose_spec
    let del (p : Fin (2 * k + 1)) (j : Fin (2 * k)) : Fin (2 * (k + 1)) := (p.succAbove j).succ
    let Φ (f : Fin (2 * (k + 1)) → Fin n) : Fin n × Fin (2 * k + 1) × (Fin (2 * k) → Fin n) :=
      (f 0, pick f, fun j => f (del (pick f) j))
    have hΦ_maps : ∀ f ∈ S_succ, Φ f ∈ (univ : Finset (Fin n)) ×ˢ
        ((univ : Finset (Fin (2 * k + 1))) ×ˢ S_prev) := by
      intro f hf
      refine mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
      intro i
      have hf_ev := (mem_filter.1 hf).2 i
      set p := pick f
      have hdel_inj : Function.Injective (del p) :=
        Fin.succ_injective _ |>.comp p.succAbove_right_injective
      have hcard_full : #{j : Fin (2 * (k + 1)) | f j = i} =
          #{j : Fin (2 * k) | f (del p j) = i} + (if f 0 = i then 2 else 0) := by
        have hpart : (univ : Finset (Fin (2 * (k + 1)))) =
            {0, p.succ} ∪ (univ : Finset (Fin (2 * k))).image (del p) := by
          ext x
          simp only [mem_univ, mem_union, mem_insert, mem_singleton, mem_image, true_and, true_iff]
          by_cases hx0 : x = 0
          · exact Or.inl (Or.inl hx0)
          · set y : Fin (2 * k + 1) := x.pred hx0
            have hxy : y.succ = x := Fin.succ_pred x hx0
            by_cases hyp : y = p
            · exact Or.inl (Or.inr (by rw [← hxy, hyp]))
            · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hyp
              exact Or.inr ⟨j, by simp [del, hj, hxy]⟩
        have hdisj : Disjoint ({0, p.succ} : Finset (Fin (2 * (k + 1))))
            ((univ : Finset (Fin (2 * k))).image (del p)) := by
          rw [disjoint_left]
          intro x hx1 hx2
          obtain ⟨j, _, rfl⟩ := mem_image.1 hx2
          simp only [mem_insert, mem_singleton] at hx1
          rcases hx1 with h1 | h2
          · exact Fin.succ_ne_zero _ h1
          · exact Fin.succAbove_ne p j (Fin.succ_injective _ (by simpa [del] using h2.symm))
        have hfilt_union : (univ.filter fun j : Fin (2 * (k + 1)) => f j = i) =
            (({0, p.succ} : Finset _).filter fun j => f j = i) ∪
              (((univ : Finset (Fin (2 * k))).image (del p)).filter fun j => f j = i) := by
          rw [← filter_union, ← hpart]
        rw [hfilt_union,
          card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
        have h1 : #(({0, p.succ} : Finset (Fin (2 * (k + 1)))).filter fun j => f j = i) =
            if f 0 = i then 2 else 0 := by
          have hp0 : (0 : Fin (2 * (k + 1))) ≠ p.succ := (Fin.succ_ne_zero p).symm
          have hfp : f p.succ = f 0 := hpick_spec f hf
          by_cases hfi : f 0 = i
          · simp only [hfi, ↓reduceIte]
            rw [filter_eq_self.2]
            · exact card_pair hp0
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [hfi, hfp]
          · simp only [hfi, ↓reduceIte]
            rw [filter_eq_empty_iff.2, card_empty]
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [hfi, hfp]
        have h2 : #(((univ : Finset (Fin (2 * k))).image (del p)).filter fun j => f j = i) =
            #{j : Fin (2 * k) | f (del p j) = i} := by
          rw [filter_image, card_image_of_injective _ hdel_inj]
        rw [h1, h2, add_comm]
      change Even #{j : Fin (2 * k) | f (del p j) = i}
      rcases hf_ev with ⟨m, hm⟩
      split_ifs at hcard_full
      · exact ⟨m - 1, by omega⟩
      · exact ⟨m, by omega⟩
    have hΦ_inj : Set.InjOn Φ (S_succ : Set _) := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have ha : f₁ 0 = f₂ 0 := congrArg Prod.fst hEq
      have hp : pick f₁ = pick f₂ := congrArg (fun t => t.2.1) hEq
      have hg : (fun j => f₁ (del (pick f₁) j)) = fun j => f₂ (del (pick f₂) j) :=
        congrArg (fun t => t.2.2) hEq
      funext x
      by_cases hx0 : x = 0
      · subst hx0; exact ha
      · set y : Fin (2 * k + 1) := x.pred hx0
        have hxy : y.succ = x := Fin.succ_pred x hx0
        by_cases hyp : y = pick f₁
        · rw [← hxy, hyp, hpick_spec f₁ hf₁, hp, hpick_spec f₂ hf₂, ha]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hyp
          have hxj : del (pick f₁) j = x := by simp [del, hj, hxy]
          have h := congrFun hg j
          rwa [← hp, hxj] at h
    have hcard_le := card_le_card_of_injOn Φ hΦ_maps hΦ_inj
    simp only [card_product, card_univ, Fintype.card_fin] at hcard_le
    calc S_succ.card ≤ n * ((2 * k + 1) * S_prev.card) := hcard_le
      _ ≤ n * ((2 * k + 1) * ((∏ j ∈ range k, (2 * j + 1)) * n ^ k)) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_left (2 * k + 1) ih)
      _ = (∏ j ∈ range (k + 1), (2 * j + 1)) * n ^ (k + 1) := by
          rw [prod_range_succ, pow_succ]; ring

private theorem prod_odd_le_sqrt_two_mul_pow (k : ℕ) :
    ((∏ j ∈ range k, (2 * j + 1) : ℕ) : ℝ) ≤ Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [range_zero, prod_empty, Nat.cast_one, pow_zero, mul_one]
    exact Real.one_le_sqrt.2 (by norm_num)
  · have hanti : Stirling.stirlingSeq (2 * k) ≤ Stirling.stirlingSeq k := by
      have h := Stirling.stirlingSeq'_antitone (show k - 1 ≤ 2 * k - 1 by omega)
      simpa [Nat.sub_add_cancel hk, show 2 * k - 1 + 1 = 2 * k by omega] using h
    simp only [Stirling.stirlingSeq] at hanti
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hden1 : 0 < Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k)
      := by
      positivity
    have hden2 : 0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
    rw [div_le_div_iff₀ hden1 hden2] at hanti
    have hprod : ((∏ j ∈ range k, (2 * j + 1) : ℕ) : ℝ) * (2 ^ k * (k.factorial : ℝ)) =
        ((2 * k).factorial : ℝ) := by exact_mod_cast prod_odd_mul_two_pow_mul_factorial k
    have hsqrt_ratio : Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt (2 * (k : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← Real.sqrt_mul zero_le_two]
    have hpow_ratio : (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) =
        2 ^ k * (2 * (k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm 2 k, pow_mul, sq]
      have h2k : (2 * (k : ℝ) / Real.exp 1) ^ k = 2 ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [mul_div_assoc, mul_pow]
      rw [h2k]; ring
    rw [← hprod, hsqrt_ratio, hpow_ratio] at hanti
    have hfactor : 0 < 2 ^ k * (k.factorial : ℝ) *
        (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := by positivity
    have hmul : ((∏ j ∈ range k, (2 * j + 1) : ℕ) : ℝ) *
        (2 ^ k * (k.factorial : ℝ) * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)) ≤
        (Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k) *
          (2 ^ k * (k.factorial : ℝ) * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)) := by
      linarith
    exact le_of_mul_le_mul_right hmul hfactor

private theorem prod_signVal_comp_eq_chi {n m : ℕ} (f : Fin m → Fin n) (x : BitString n) :
    (∏ j : Fin m, signVal (x (f j))) =
      chi ℝ (univ.filter fun i : Fin n => Odd #{j : Fin m | f j = i}) x := by
  classical
  rw [← prod_fiberwise_of_maps_to (g := f) (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)]
  have hfib (i : Fin n) :
      ∏ j ∈ univ.filter (fun j : Fin m => f j = i), signVal (x (f j)) =
        if Odd #{j : Fin m | f j = i} then signVal (x i) else 1 := by
    rw [prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], prod_const]
    rcases Nat.even_or_odd #{j : Fin m | f j = i} with hev | hodd
    · simp only [Nat.not_odd_iff_even.2 hev, ↓reduceIte]
      rcases hev with ⟨r, hr⟩
      rw [hr, ← two_mul, pow_mul, sq, signVal_mul_self, one_pow]
    · simp only [hodd, ↓reduceIte]
      rcases hodd with ⟨r, hr⟩
      rw [hr, pow_succ, pow_mul, sq, signVal_mul_self, one_pow, one_mul]
  simp_rw [hfib]
  rw [prod_ite, prod_const_one, mul_one, chi_eq_prod_signVal]

/-- Even-moment bound for `(2k)`-wise independent distributions on the Boolean cube:
`𝔼[(∑_i (-1)^(D_i))^(2k)] ≤ √2 * (2 k n / e)^k`. -/
theorem expect_signSum_pow_two_mul_le {n k : ℕ} {D : PMF (BitString n)}
    (hD : IsKWiseIndependent (2 * k) D) :
    ∑ x : BitString n, (D x).toReal * signSum x ^ (2 * k) ≤
      Real.sqrt 2 * (2 * (k : ℝ) * n / Real.exp 1) ^ k := by
  classical
  have hexpand (x : BitString n) :
      signSum x ^ (2 * k) =
        ∑ f : Fin (2 * k) → Fin n,
          chi ℝ (univ.filter fun i : Fin n => Odd #{j : Fin (2 * k) | f j = i}) x := by
    rw [signSum, Fintype.sum_pow]
    exact sum_congr rfl fun f _ => prod_signVal_comp_eq_chi f x
  simp_rw [hexpand, mul_sum]
  rw [sum_comm]
  have hbias_term (f : Fin (2 * k) → Fin n) :
      ∑ x : BitString n, (D x).toReal *
          chi ℝ (univ.filter fun i : Fin n => Odd #{j : Fin (2 * k) | f j = i}) x =
        if ∀ i : Fin n, Even #{j : Fin (2 * k) | f j = i} then 1 else 0 := by
    set S : Finset (Fin n) := univ.filter fun i => Odd #{j : Fin (2 * k) | f j = i}
    change bias D S = _
    by_cases hS : S = ∅
    · have hall : ∀ i : Fin n, Even #{j : Fin (2 * k) | f j = i} := fun i => by
        have hi : i ∉ S := hS ▸ notMem_empty i
        simp only [S, mem_filter, mem_univ, true_and, Nat.not_odd_iff_even] at hi
        exact hi
      simp [hall, hS, bias_empty]
    · have hnot : ¬∀ i : Fin n, Even #{j : Fin (2 * k) | f j = i} := fun hall => by
        apply hS; ext i
        simp only [S, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact Nat.not_odd_iff_even.2 (hall i)
      simp only [hnot, ↓reduceIte]
      have hcard : #S ≤ 2 * k := by
        have hsub : S ⊆ univ.image f := fun i hi => by
          have hodd : Odd #{j : Fin (2 * k) | f j = i} := (mem_filter.1 hi).2
          have hpos : 0 < #{j : Fin (2 * k) | f j = i} := by rcases hodd with ⟨m, hm⟩; omega
          obtain ⟨j, hj⟩ := card_pos.1 hpos
          exact mem_image.2 ⟨j, mem_univ j, (mem_filter.1 hj).2⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by simp))
      exact abs_nonpos_iff.1 (hD S (nonempty_iff_ne_empty.2 hS) hcard)
  simp_rw [hbias_term]
  rw [sum_boole]
  calc (#{f : Fin (2 * k) → Fin n | ∀ i : Fin n, Even #{j : Fin (2 * k) | f j = i}} : ℝ)
      ≤ ((∏ j ∈ range k, (2 * j + 1) : ℕ) : ℝ) * (n : ℝ) ^ k := by
        exact_mod_cast card_even_fiber_tuples_le n k
    _ ≤ (Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (prod_odd_le_sqrt_two_mul_pow k) (by positivity)
    _ = Real.sqrt 2 * (2 * (k : ℝ) * n / Real.exp 1) ^ k := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- Tail bound for the signed coordinate sum of a `(2k)`-wise independent distribution:
for any `t > 0`, `Pr[|signSum D| ≥ t] ≤ √2 * (2 k n / (e * t^2))^k`. -/
theorem prob_abs_signSum_ge_le {n k : ℕ} {D : PMF (BitString n)}
    (hD : IsKWiseIndependent (2 * k) D) {t : ℝ} (ht : 0 < t) :
    (D.toOuterMeasure {x : BitString n | t ≤ |signSum x|}).toReal ≤
      Real.sqrt 2 * (2 * (k : ℝ) * n / (Real.exp 1 * t ^ 2)) ^ k := by
  classical
  have hmarkov : t ^ (2 * k) * (D.toOuterMeasure {x : BitString n | t ≤ |signSum x|}).toReal ≤
      ∑ x : BitString n, (D x).toReal * signSum x ^ (2 * k) := by
    rw [toOuterMeasure_apply_toReal, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : t ≤ |signSum x|
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc t ^ (2 * k) ≤ |signSum x| ^ (2 * k) := pow_le_pow_left₀ ht.le hx _
        _ = signSum x ^ (2 * k) := (even_two_mul k).pow_abs _
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg ((even_two_mul k).pow_nonneg _)
  have hmom := hmarkov.trans (expect_signSum_pow_two_mul_le hD)
  rw [← le_div_iff₀' (pow_pos ht (2 * k))] at hmom
  refine hmom.trans_eq ?_
  rw [mul_div_assoc, pow_mul, ← div_pow]
  congr 2; ring

/-- **Bias-vector distance to `k`-wise independence**: every distribution `D` on `BitString n` is
within statistical distance `exp(k) * √(∑_{1 ≤ |S| ≤ k} bias(D, S)^2)` of some `k`-wise
independent distribution `Q`. -/
theorem exists_isKWiseIndependent_dist_le_exp_mul_sqrt_sum_bias_sq {n : ℕ} (k : ℕ)
    (D : PMF (BitString n)) :
    ∃ Q : PMF (BitString n), IsKWiseIndependent k Q ∧
      dist D Q ≤
        Real.exp k *
          Real.sqrt (∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, bias D S ^ 2) := by
  classical
  set δ : ℝ := Real.exp k *
      Real.sqrt (∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, bias D S ^ 2)
  have hδ_nn : 0 ≤ δ := by positivity
  let Δ : Set (BitString n → ℝ) := {q | (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1}
  let K : Set (BitString n → ℝ) :=
    {q ∈ Δ | ∀ S : Finset (Fin n), S.Nonempty → #S ≤ k → ∑ x, q x * chi ℝ S x = 0}
  let B₀ : Set (BitString n → ℝ) := {w | (∑ x, w x = 0) ∧ (∑ x, |w x|) / 2 ≤ δ}
  let d : BitString n → ℝ := fun x => (D x).toReal
  have hd_mem : d ∈ Δ := ⟨fun _ => ENNReal.toReal_nonneg, sum_toReal D⟩
  let u : BitString n → ℝ := fun x => ((uniformOfFintype (BitString n)) x).toReal
  have hu_K : u ∈ K := by
    refine ⟨⟨fun _ => ENNReal.toReal_nonneg, sum_toReal _⟩, fun S hS _ => ?_⟩
    have h := bias_uniformOfFintype (ι := Fin n) S
    simp only [hS.ne_empty, ↓reduceIte] at h; exact h
  have hΔ_compact : IsCompact Δ := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hc1 : IsClosed {q : BitString n → ℝ | ∀ x, 0 ≤ q x} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun x : BitString n =>
          isClosed_le continuous_const (continuous_apply x)
      have hc2 : IsClosed {q : BitString n → ℝ | ∑ x, q x = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      exact hc1.inter hc2
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun q hq => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hq.1 x)]
      calc q x ≤ ∑ y : BitString n, q y := single_le_sum (fun y _ => hq.1 y) (mem_univ x)
        _ = 1 := hq.2
  have hΔ_convex : Convex ℝ Δ := fun q₁ hq₁ q₂ hq₂ a b ha hb hab =>
    ⟨fun x => add_nonneg (mul_nonneg ha (hq₁.1 x)) (mul_nonneg hb (hq₂.1 x)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hq₁.2, hq₂.2]
      linarith⟩
  have hK_compact : IsCompact K := by
    refine hΔ_compact.of_isClosed_subset ?_ (fun _ h => h.1)
    have h2 : IsClosed {q : BitString n → ℝ |
        ∀ S : Finset (Fin n), S.Nonempty → #S ≤ k → ∑ x, q x * chi ℝ S x = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_eq (by fun_prop) continuous_const
    exact hΔ_compact.isClosed.inter h2
  have hK_convex : Convex ℝ K := by
    change Convex ℝ (Δ ∩ {q : BitString n → ℝ |
      ∀ S : Finset (Fin n), S.Nonempty → #S ≤ k → ∑ x, q x * chi ℝ S x = 0})
    refine hΔ_convex.inter ?_
    intro q₁ hq₁ q₂ hq₂ a b _ _ _ S hS hSk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      sum_add_distrib, mul_assoc, ← mul_sum, hq₁ S hS hSk, hq₂ S hS hSk, mul_zero, add_zero]
  have hB₀_compact : IsCompact B₀ := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hc1 : IsClosed {w : BitString n → ℝ | ∑ x, w x = 0} :=
        isClosed_eq (by fun_prop) continuous_const
      have hc2 : IsClosed {w : BitString n → ℝ | (∑ x, |w x|) / 2 ≤ δ} :=
        isClosed_le (by fun_prop) continuous_const
      exact hc1.inter hc2
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * δ, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro x; rw [Real.norm_eq_abs]
      have hle : |w x| ≤ ∑ y : BitString n, |w y| :=
        single_le_sum (f := fun y => |w y|) (fun y _ => abs_nonneg _) (mem_univ x)
      linarith [hw.2]
  have hB₀_convex : Convex ℝ B₀ := fun w₁ hw₁ w₂ hw₂ a b ha hb hab =>
    ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw₁.1,
      hw₂.1,
          mul_zero, add_zero],
     by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ x, |a * w₁ x + b * w₂ x| ≤ a * (∑ x, |w₁ x|) + b * (∑ x, |w₂ x|) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        calc |a * w₁ x + b * w₂ x| ≤ |a * w₁ x| + |b * w₂ x| := abs_add_le _ _
          _ = a * |w₁ x| + b * |w₂ x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hw₁.2, hw₂.2]⟩
  by_cases hmem : d ∈ K + B₀
  · rcases Set.mem_add.1 hmem with ⟨q, hqK, w, hwB, hqw⟩
    let Q : PMF (BitString n) := PMF.ofFintype (fun x => ENNReal.ofReal (q x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hqK.1.1 x), hqK.1.2, ENNReal.ofReal_one])
    have hQ_apply (x : BitString n) : (Q x).toReal = q x := by
      simp [Q, ENNReal.toReal_ofReal (hqK.1.1 x)]
    refine ⟨Q, fun S hS hSk => by rw [bias]; simp_rw [hQ_apply]; rw [hqK.2 S hS hSk, abs_zero], ?_⟩
    rw [dist_eq]
    have hsub (x : BitString n) : (D x).toReal - (Q x).toReal = w x := by
      rw [hQ_apply]; have hx := congrFun hqw x; simp only [Pi.add_apply, d] at hx; linarith
    simp_rw [hsub]; exact hwB.2
  exfalso
  obtain ⟨f, c, hfd, hfKB⟩ :=
    geometric_hahn_banach_point_closed (hK_convex.add hB₀_convex)
      (hK_compact.add hB₀_compact).isClosed hmem
  let a : BitString n → ℝ := fun x => -(f (Pi.single x 1))
  have hf_eq (v : BitString n → ℝ) : -f v = ∑ x : BitString n, v x * a x := by
    have hv : v = ∑ x : BitString n, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]; simp only [a]; ring
  have ha_sep : ∀ q ∈ K, ∀ w ∈ B₀,
      (∑ x, q x * a x) + (∑ x, w x * a x) < -c ∧ -c < ∑ x, d x * a x := fun q hq w hw => by
    have h1 := hfKB (q + w) (Set.add_mem_add hq hw)
    have h2 : ∑ x, (q x + w x) * a x = (∑ x, q x * a x) + (∑ x, w x * a x) := by
      simp_rw [add_mul, sum_add_distrib]
    have h3 := hf_eq (q + w); have h4 := hf_eq d; simp only [Pi.add_apply] at h3
    constructor <;> linarith
  obtain ⟨x_max, -, hmax⟩ := exists_max_image (univ : Finset (BitString n)) a univ_nonempty
  obtain ⟨x_min, -, hmin⟩ := exists_min_image (univ : Finset (BitString n)) a univ_nonempty
  set M := a x_max; set m := a x_min
  have hmM : m < M := by
    by_contra hle
    have hconst : ∀ x, a x = M := fun x =>
      le_antisymm (hmax x (mem_univ x)) ((not_lt.1 hle).trans (hmin x (mem_univ x)))
    obtain ⟨h1, h2⟩ := ha_sep u hu_K 0 ⟨by simp, by simp [hδ_nn]⟩
    have hu_sum : ∑ x, u x * a x = M := by simp_rw [hconst]; rw [← sum_mul, hu_K.1.2, one_mul]
    have hd_sum : ∑ x, d x * a x = M := by simp_rw [hconst]; rw [← sum_mul, hd_mem.2, one_mul]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h1; linarith
  let y : BitString n → ℝ := fun x => (a x - m) / (M - m)
  have hy_mem (x : BitString n) : 0 ≤ y x ∧ y x ≤ 1 := by
    have hpos : 0 < M - m := sub_pos.2 hmM
    exact ⟨div_nonneg (sub_nonneg.2 (hmin x (mem_univ x))) hpos.le,
      (div_le_one hpos).2 (sub_le_sub_right (hmax x (mem_univ x)) m)⟩
  set t : ℝ := (∑ x, d x * y x) - δ
  have ht_le1 : t ≤ 1 := by
    have hdy : ∑ x, d x * y x ≤ 1 :=
      (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hy_mem x).2 (hd_mem.1 x)).trans
        (by simp [hd_mem.2])
    linarith
  have hy_sep : ∀ q ∈ K, ∑ x, q x * y x < t := by
    intro q hq
    let w : BitString n → ℝ := fun x => (if x = x_max then δ else 0) - (if x = x_min then δ else 0)
    have hw_B : w ∈ B₀ := by
      refine ⟨by simp only [w, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_self], ?_⟩
      have hle : ∑ x, |w x| ≤ ∑ x, ((if x = x_max then δ else 0) + (if x = x_min then δ else 0)) :=
        sum_le_sum fun x _ => (abs_sub _ _).trans_eq (by split_ifs <;> simp [abs_of_nonneg hδ_nn])
      have hsum_rhs : ∑ x : BitString n,
          ((if x = x_max then δ else 0) + (if x = x_min then δ else 0)) = 2 * δ := by
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp only [mem_univ, ↓reduceIte]; ring
      linarith
    have hwa : ∑ x, w x * a x = δ * (M - m) := by
      simp only [w, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ite_true]; ring
    obtain ⟨h1, h2⟩ := ha_sep q hq w hw_B
    have hpos : 0 < M - m := sub_pos.2 hmM
    have hq_y : ∑ x, q x * y x = ((∑ x, q x * a x) - m) / (M - m) := by
      have h1 : (∑ x, q x * a x) - m = ∑ x, q x * (a x - m) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq.1.2, one_mul]
      rw [h1, sum_div]
      exact sum_congr rfl fun x _ => by simp only [y, mul_div_assoc]
    have hd_y : ∑ x, d x * y x = ((∑ x, d x * a x) - m) / (M - m) := by
      have h1 : (∑ x, d x * a x) - m = ∑ x, d x * (a x - m) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd_mem.2, one_mul]
      rw [h1, sum_div]
      exact sum_congr rfl fun x _ => by simp only [y, mul_div_assoc]
    rw [hq_y, show t = ((∑ x, d x * a x) - m - δ * (M - m)) / (M - m) by
      simp only [t, hd_y]; field_simp [hpos.ne']]
    exact div_lt_div_of_pos_right (by linarith) hpos
  let Idx := {S : Finset (Fin n) // S.Nonempty ∧ #S ≤ k}
  let Φ : (BitString n → ℝ) × ℝ → (Idx → ℝ) × ℝ := fun qs =>
    (fun S => ∑ x, qs.1 x * chi ℝ S.1 x, (∑ x, qs.1 x * y x) - qs.2)
  have hΦ_cont : Continuous Φ := by fun_prop
  let E : Set ((Idx → ℝ) × ℝ) := Φ '' (Δ ×ˢ Set.Icc (0 : ℝ) 2)
  have hE_closed : IsClosed E := ((hΔ_compact.prod isCompact_Icc).image hΦ_cont).isClosed
  have hE_convex : Convex ℝ E := by
    rintro _ ⟨⟨q₁, s₁⟩, ⟨hq₁, hs₁⟩, rfl⟩ _ ⟨⟨q₂, s₂⟩, ⟨hq₂, hs₂⟩, rfl⟩ α β hα hβ hαβ
    refine ⟨⟨α • q₁ + β • q₂, α * s₁ + β * s₂⟩,
      ⟨hΔ_convex hq₁ hq₂ hα hβ hαβ, convex_Icc 0 2 hs₁ hs₂ hα hβ hαβ⟩, Prod.ext ?_ ?_⟩
    · funext S; simp only [Φ, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    · simp only [Φ, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring
  have hz_not_mem : ((0 : Idx → ℝ), t) ∉ E := by
    rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, hEq⟩
    have hqK : q ∈ K := ⟨hq, fun S hS hSk => congrFun (congrArg Prod.fst hEq) ⟨S, hS, hSk⟩⟩
    have hqt : (∑ x, q x * y x) - s = t := congrArg Prod.snd hEq
    linarith [hy_sep q hqK, hs.1]
  obtain ⟨g, γ, hgz, hgE⟩ := geometric_hahn_banach_point_closed hE_convex hE_closed hz_not_mem
  let lam : Idx → ℝ := fun S => -(g (Pi.single S 1, 0))
  let μ : ℝ := -(g (0, 1))
  have hg_eq (v : (Idx → ℝ) × ℝ) : -g v = (∑ S : Idx, v.1 S * lam S) + v.2 * μ := by
    have hv : v = (∑ S : Idx, v.1 S • ((Pi.single S (1 : ℝ) : Idx → ℝ), (0 : ℝ))) +
        v.2 • ((0 : Idx → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · ext S; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hv]
    rw [map_add, map_sum, map_smul, neg_add, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun S _ => by rw [map_smul, smul_eq_mul]; simp only [lam]; ring
    · rw [smul_eq_mul]; simp only [μ]; ring
  have hg_sep : ∀ q ∈ Δ, ∀ s ∈ Set.Icc (0 : ℝ) 2,
      (∑ S : Idx, (∑ x, q x * chi ℝ S.1 x) * lam S) + ((∑ x, q x * y x) - s) * μ < -γ ∧
        -γ < t * μ := fun q hq s hs => by
    have h1 := hgE (Φ (q, s)) ⟨(q, s), ⟨hq, hs⟩, rfl⟩
    have h2 := hg_eq (Φ (q, s)); have h3 := hg_eq (0, t)
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h3
    constructor <;> linarith
  have hμ_pos : 0 < μ := by
    obtain ⟨h1, h2⟩ := hg_sep u hu_K.1 0 ⟨le_rfl, by norm_num⟩
    have hzero : ∑ S : Idx, (∑ x, u x * chi ℝ S.1 x) * lam S = 0 :=
      sum_eq_zero fun S _ => by rw [hu_K.2 S.1 S.2.1 S.2.2, zero_mul]
    rw [hzero, zero_add, sub_zero] at h1
    nlinarith [hy_sep u hu_K]
  let c₀ : ℝ := -γ / μ
  let coeff : Finset (Fin n) → ℝ := fun S => if h : S.Nonempty ∧ #S ≤ k then -lam ⟨S, h⟩ / μ else 0
  let p : BitString n → ℝ := fun x => c₀ + ∑ S : Finset (Fin n), coeff S * chi ℝ S x
  have hp_fc (S : Finset (Fin n)) : fourierCoeff p S = if S = ∅ then c₀ else coeff S := by
    have hp_eq : p = fun x => ∑ T : Finset (Fin n), (if T =
      ∅ then c₀ else coeff T) * chi ℝ T x := by
      funext x
      rw [← add_sum_erase univ (fun T => (if T = ∅ then c₀ else coeff T) * chi ℝ T x) (mem_univ ∅)]
      simp only [↓reduceIte, chi_empty, mul_one, p]
      congr 1
      have hcoeff0 : coeff ∅ = 0 := by simp [coeff]
      rw [← add_sum_erase univ (fun T => coeff T * chi ℝ T x) (mem_univ ∅), hcoeff0, zero_mul,
        zero_add]
      exact sum_congr rfl fun T hT => by simp only [(mem_erase.1 hT).1, ↓reduceIte]
    rw [hp_eq, fourierCoeff_sum_mul_chi]
  have hp_deg : p ∈ lowDegree ℝ (Fin n) k := by
    rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
    intro S hS
    have hne : S ≠ ∅ := by intro h; subst h; simp at hS
    simp only [hp_fc S, hne, ↓reduceIte]
    simp [coeff, not_le.2 hS]
  have hp_expect : 𝔼 x, p x = c₀ := by simp only [← fourierCoeff_empty, hp_fc ∅, ↓reduceIte]
  have hc₀_lt : c₀ < t := by
    have h := (hg_sep u hu_K.1 0 ⟨le_rfl, by norm_num⟩).2
    rwa [show c₀ = -γ / μ from rfl, div_lt_iff₀ hμ_pos]
  have hp_ge_y : ∀ x₀ : BitString n, y x₀ ≤ p x₀ := by
    intro x₀
    let q₀ : BitString n → ℝ := fun x => if x = x₀ then 1 else 0
    have h1 := (hg_sep q₀ ⟨fun x => by simp only [q₀]; split_ifs <;> norm_num, by simp [q₀]⟩ 0
      ⟨le_rfl, by norm_num⟩).1
    have hsum1 (S : Idx) : ∑ x, q₀ x * chi ℝ S.1 x = chi ℝ S.1 x₀ := by simp [q₀]
    have hsum2 : ∑ x, q₀ x * y x = y x₀ := by simp [q₀]
    simp_rw [hsum1] at h1; rw [hsum2, sub_zero] at h1
    have hsum_p : ∑ S : Finset (Fin n), coeff S * chi ℝ S x₀ =
        -(∑ S : Idx, chi ℝ S.1 x₀ * lam S) / μ := by
      have hfilt : ∑ S : Finset (Fin n), coeff S * chi ℝ S x₀ =
          ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧
            #S ≤ k), coeff S * chi ℝ S x₀ := by
        symm; refine sum_subset (subset_univ _) fun S _ hS => by
          have hnot : ¬(S.Nonempty ∧ #S ≤ k) := by simpa using hS
          simp [coeff, hnot]
      rw [hfilt, ← sum_attach, neg_div, sum_div, ← sum_neg_distrib]
      refine sum_bij (fun S _ => (⟨S.1, (mem_filter.1 S.2).2⟩ : Idx)) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : Idx → Finset (Fin n)) h))
        (fun S _ => ⟨⟨S.1, mem_filter.2 ⟨mem_univ _, S.2⟩⟩, mem_univ _, rfl⟩)
        (fun S _ => by
          have hS : S.1.Nonempty ∧ #S.1 ≤ k := (mem_filter.1 S.2).2
          simp only [coeff, hS, and_self, ↓reduceDIte]; ring)
    simp only [p, c₀, hsum_p]; rw [← add_div, le_div_iff₀ hμ_pos]; linarith
  have hp_l1 : lpNorm 1 p = c₀ := by
    rw [lpNorm_one, expect_congr rfl fun x _ => abs_of_nonneg ((hy_mem x).1.trans (hp_ge_y x)),
      hp_expect]
  have hgap : δ < ∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, fourierCoeff p S * bias D S := by
    have hEpD : ∑ x, (D x).toReal * p x - 𝔼 x, p x =
        ∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, fourierCoeff p S * bias D S := by
      rw [sum_mul_eq_sum_fourierCoeff_mul_bias, ← fourierCoeff_empty]
      have hsplit := (add_sum_erase (univ : Finset (Finset (Fin n)))
        (fun S => fourierCoeff p S * bias D S) (mem_univ ∅)).symm
      rw [hsplit, bias_empty, mul_one, add_sub_cancel_left]
      symm
      refine sum_subset (fun S hS => mem_erase.2 ⟨(mem_filter.1 hS).2.1.ne_empty, mem_univ _⟩)
        fun S hS hnot => ?_
      have hne : S ≠ ∅ := (mem_erase.1 hS).1
      have hgt : k < #S := by
        simp only [mem_filter, mem_univ, true_and, not_and_or, not_le] at hnot
        exact hnot.resolve_left (not_not.2 (nonempty_iff_ne_empty.2 hne))
      rw [fourierCoeff_eq_zero_of_mem_lowDegree hp_deg hgt, zero_mul]
    rw [← hEpD, hp_expect]
    have hge : ∑ x, (D x).toReal * y x ≤ ∑ x, (D x).toReal * p x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp_ge_y x) ENNReal.toReal_nonneg
    linarith [hc₀_lt]
  have hupper : ∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, fourierCoeff p S * bias D S ≤ δ := by
    set F := (univ : Finset (Finset (Fin n))).filter fun S => S.Nonempty ∧ #S ≤ k
    have h1 : ∑ S ∈ F, fourierCoeff p S * bias D S ≤
        Real.sqrt (∑ S ∈ F, fourierCoeff p S ^ 2) * Real.sqrt (∑ S ∈ F, bias D S ^ 2) := by
      calc ∑ S ∈ F, fourierCoeff p S * bias D S
          ≤ ∑ S ∈ F, |fourierCoeff p S| * |bias D S| :=
            sum_le_sum fun S _ => by rw [← abs_mul]; exact le_abs_self _
        _ ≤ Real.sqrt (∑ S ∈ F, |fourierCoeff p S| ^ 2) * Real.sqrt (∑ S ∈ F, |bias D S| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt F _ _
        _ = Real.sqrt (∑ S ∈ F, fourierCoeff p S ^ 2) * Real.sqrt (∑ S ∈ F, bias D S ^ 2) := by
            simp_rw [sq_abs]
    have h2 : Real.sqrt (∑ S ∈ F, fourierCoeff p S ^ 2) ≤ lpNorm 2 p := by
      rw [lpNorm_two, expect_sq_eq_sum_fourierCoeff_sq]
      exact Real.sqrt_le_sqrt (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    have h3 : lpNorm 2 p ≤ Real.exp k := by
      calc lpNorm 2 p ≤ Real.exp k * lpNorm 1 p := lpNorm_two_le_exp_mul_lpNorm_one hp_deg
        _ = Real.exp k * c₀ := by rw [hp_l1]
        _ ≤ Real.exp k * 1 := mul_le_mul_of_nonneg_left (hc₀_lt.le.trans ht_le1) (Real.exp_pos _).le
        _ = Real.exp k := mul_one _
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (Real.sqrt_nonneg _))
  linarith

/-- **Closeness of `k`-wise `ε`-biased distributions to `k`-wise independence**:
for `1 ≤ k ≤ n` and `ε ≥ 0`, every `k`-wise `ε`-biased distribution `D` on `BitString n` is within
statistical distance `(exp(3) * n / k)^(k / 2) * ε` of some `k`-wise independent
distribution `Q`. -/
theorem exists_isKWiseIndependent_dist_le_of_isKWiseSmallBias {n k : ℕ} {ε : ℝ}
    {D : PMF (BitString n)} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε)
    (hD : IsKWiseSmallBias k ε D) :
    ∃ Q : PMF (BitString n), IsKWiseIndependent k Q ∧
      dist D Q ≤ (Real.exp 3 * (n : ℝ) / k) ^ ((k : ℝ) / 2) * ε := by
  obtain ⟨Q, hQ, hdist⟩ := exists_isKWiseIndependent_dist_le_exp_mul_sqrt_sum_bias_sq k D
  refine ⟨Q, hQ, hdist.trans ?_⟩
  have hsum : ∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, bias D S ^ 2 ≤
      (∑ j ∈ range (k + 1), (n.choose j : ℝ)) * ε ^ 2 := by
    calc ∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, bias D S ^ 2
        ≤ ∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, ε ^ 2 := by
          refine sum_le_sum fun S hS => ?_
          have ⟨hSne, hSk⟩ := (mem_filter.1 hS).2
          exact sq_le_sq.2 (by rw [abs_of_nonneg hε]; exact hD S hSne hSk)
      _ ≤ ∑ S : Finset (Fin n) with #S ≤ k, ε ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun S hS => mem_filter.2 ⟨mem_univ _,
            (mem_filter.1 hS).2.2⟩)
            (fun _ _ _ => sq_nonneg _)
      _ = (∑ j ∈ range (k + 1), (n.choose j : ℝ)) * ε ^ 2 := by
          rw [sum_const, nsmul_eq_mul]; congr 1
          have hmem : ∀ S : Finset (Fin n), #S ∈ range (k + 1) ↔ #S ≤ k := fun _ =>
            mem_range.trans Nat.lt_succ_iff
          have hfib : #({S : Finset (Fin n) | #S ≤ k} : Finset (Finset (Fin n))) =
              ∑ j ∈ range (k + 1), n.choose j := by
            simp_rw [← hmem]
            rw [← sum_card_fiberwise_eq_card_filter (univ : Finset (Finset (Fin n)))
              (range (k + 1)) card]
            refine sum_congr rfl fun j _ => ?_
            have hEq : (univ : Finset (Finset (Fin n))).filter (fun S => #S = j) =
                (univ : Finset (Fin n)).powersetCard j := by ext S; simp
            rw [hEq, card_powersetCard, card_univ, Fintype.card_fin]
          exact_mod_cast hfib
  have hvol := sum_choose_le_exp_div_pow hk1 hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (hk1.trans hkn)
  calc Real.exp k * Real.sqrt (∑ S : Finset (Fin n) with S.Nonempty ∧ #S ≤ k, bias D S ^ 2)
      ≤ Real.exp k * Real.sqrt ((Real.exp 1 * (n : ℝ) / k) ^ k * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (hsum.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))) (Real.exp_pos _).le
    _ = (Real.exp 3 * (n : ℝ) / k) ^ ((k : ℝ) / 2) * ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε, ← mul_assoc]; congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (k : ℝ) * (1 / 2) = (k : ℝ) / 2 by ring,
          show Real.exp k = (Real.exp 2) ^ ((k : ℝ) / 2) by rw [← Real.exp_mul]; congr 1; ring,
          ← Real.mul_rpow (Real.exp_pos _).le (by positivity)]
        congr 1
        rw [mul_div_assoc', ← mul_assoc, ← Real.exp_add, show (2 : ℝ) + 1 = 3 by norm_num]

end CslibFrontier.Probability.SmallBias
