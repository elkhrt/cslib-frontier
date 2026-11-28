module
public import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.Analysis.VAMarkovInterlacing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial

/-!
# V. A. Markov Higher-Derivative Polynomial Inequalities

Sharp higher-derivative bounds for real polynomials bounded on a compact interval, extending
the first-derivative Markov inequality to arbitrary derivative order `m`, together with
divided-difference mean-value lemmas and polynomial degree lower bounds on integer grids.

## Main results

* `exists_iterate_derivative_eq_eval_of_roots_nat`: divided-difference mean value theorem for a
  polynomial vanishing at `0, 1, ..., K - 1`.
* `aaMarkov_theorem`: A. A. Markov first-derivative bound on `[0, N]`.
* `vaMarkov_unit`, `vaMarkov_theorem`: V. A. Markov higher-derivative inequality on `[-1, 1]` and
  `[0, N]`.
* `eval_K_le_pow_of_roots_nat`, `degree_lb_of_small_eval_on_nat`: polynomial degree lower bounds
  from bounded values on `{0, ..., N}` with roots at `{0, ..., K - 1}`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Polynomial Finset Real
open Set (Icc Ioo)

/-! ### Divided-Difference Mean Value Theorem -/

/-- Forward difference of order `k` of `f : ℝ → ℝ` at `a` with unit step. -/
private def forwardDiff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, a => f a
  | k + 1, f, a => forwardDiff k (fun x => f (x + 1) - f x) a

private theorem forwardDiff_eq_sum (k : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    forwardDiff k f a =
      ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (a + j) := by
  induction k generalizing f a with
  | zero => simp [forwardDiff]
  | succ k ih =>
    rw [forwardDiff, ih]
    have hsplit : (∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          (f (a + j + 1) - f (a + j))) =
        (∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (a + (j + 1 : ℕ))) -
        (∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (a + j)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [show a + (j : ℝ) + 1 = a + ((j + 1 : ℕ) : ℝ) by push_cast; ring]; ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.choose_zero_right, Nat.sub_zero, Nat.cast_zero, add_zero]
    rw [Finset.sum_range_succ (fun j => (-1 : ℝ) ^ (k + 1 - (j + 1)) *
      ((k + 1).choose (j + 1) : ℝ) * f (a + (j + 1 : ℕ))) k]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    have hmid : (∑ j ∈ range k, (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (a + (j + 1 : ℕ))) -
        (∑ j ∈ range k, (-1 : ℝ) ^ (k - (j + 1)) * (k.choose (j + 1) : ℝ) * f (a + (j + 1 : ℕ))) =
        ∑ j ∈ range k,
          (-1 : ℝ) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : ℝ) * f (a + (j + 1 : ℕ)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjk : j < k := mem_range.mp hj
      have hpow : (-1 : ℝ) ^ (k - j) = -((-1 : ℝ) ^ (k - (j + 1))) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one,
        show k + 1 - (j + 1) = k - j by omega, hpow]
      push_cast; ring
    have hpow0 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    rw [← hmid, hpow0]; ring

private theorem exists_iterate_derivative_eq_forwardDiff (k : ℕ) (hk : 1 ≤ k) (p : ℝ[X]) (a : ℝ) :
    ∃ x ∈ Ioo a (a + k), (derivative^[k] p).eval x = forwardDiff k (fun t => p.eval t) a := by
  induction k generalizing p a with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have hlt : a < a + 1 := by linarith
      obtain ⟨x, hx, hderiv⟩ := exists_deriv_eq_slope (fun t => p.eval t) hlt
        p.continuous.continuousOn (fun t _ => p.differentiableAt.differentiableWithinAt)
      refine ⟨x, by simpa using hx, ?_⟩
      simp only [forwardDiff, Polynomial.deriv] at hderiv ⊢
      have hsub : a + 1 - a = 1 := by ring
      rw [hsub, div_one] at hderiv
      exact hderiv
    · set q : ℝ[X] := p.comp (X + 1) - p
      have hqeval : ∀ t, q.eval t = p.eval (t + 1) - p.eval t := fun t => by simp [q]
      have hqderiv : ∀ n,
          derivative^[n] q = (derivative^[n] p).comp (X + 1) - derivative^[n] p := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn, derivative_sub,
            derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul]
      obtain ⟨y, hy, hyval⟩ := ih hk' q a
      have hlt : y < y + 1 := by linarith
      obtain ⟨x, hx, hderiv⟩ := exists_deriv_eq_slope (fun t => (derivative^[k] p).eval t) hlt
        (derivative^[k] p).continuous.continuousOn
        (fun t _ => (derivative^[k] p).differentiableAt.differentiableWithinAt)
      refine ⟨x, ⟨lt_trans hy.1 hx.1, ?_⟩, ?_⟩
      · have hy2 : y < a + (k : ℝ) := hy.2
        have hx2 : x < y + 1 := hx.2
        push_cast; linarith
      · rw [Function.iterate_succ_apply', ← Polynomial.deriv]
        have hsub : y + 1 - y = 1 := by ring
        rw [hsub, div_one] at hderiv
        rw [hderiv]
        have hqe : (derivative^[k] q).eval y =
            (derivative^[k] p).eval (y + 1) - (derivative^[k] p).eval y := by
          rw [hqderiv, eval_sub, eval_comp, eval_add, eval_X, eval_one]
        rw [← hqe, hyval, forwardDiff]
        congr 1; funext t; exact hqeval t

/-- If a real polynomial `p` vanishes at `0, 1, …, K - 1`
(with `K ≥ 1`), then its `K`-th derivative attains `p(K)` at some point in `(0, K)`. -/
theorem exists_iterate_derivative_eq_eval_of_roots_nat {p : ℝ[X]} {K : ℕ} (hK : 1 ≤ K)
    (h0 : ∀ i < K, p.eval (i : ℝ) = 0) :
    ∃ x ∈ Ioo (0 : ℝ) K, (derivative^[K] p).eval x = p.eval (K : ℝ) := by
  obtain ⟨x, hx, heq⟩ := exists_iterate_derivative_eq_forwardDiff K hK p 0
  refine ⟨x, by simpa using hx, ?_⟩
  rw [heq, forwardDiff_eq_sum, Finset.sum_range_succ]
  have hzero : ∑ j ∈ range K, (-1 : ℝ) ^ (K - j) * (K.choose j : ℝ) * p.eval ((0 : ℝ) + j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [zero_add, h0 j (mem_range.mp hj), mul_zero]
  rw [hzero, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
    zero_add]

/-- Inequality form of the divided-difference mean value theorem on `{0, …, K}`. -/
theorem exists_iterate_derivative_ge_of_roots_nat {p : ℝ[X]} {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (h0 : ∀ i < K, p.eval (i : ℝ) = 0) (hKval : δ ≤ p.eval (K : ℝ)) :
    ∃ x ∈ Ioo (0 : ℝ) K, δ ≤ (derivative^[K] p).eval x := by
  obtain ⟨x, hx, heq⟩ := exists_iterate_derivative_eq_eval_of_roots_nat hK h0
  exact ⟨x, hx, heq ▸ hKval⟩

/-! ### A. A. Markov First-Derivative Bound on `[0, N]` -/

/-- A. A. Markov first-derivative bound on `[0, N]`: if `p : ℝ[X]` has degree at most `d`
and `|p(x)| ≤ r₀` on `[0, N]` (with `N > 0`), then `|p'(x)| ≤ 2 d² r₀ / N` on `[0, N]`. -/
theorem aaMarkov_theorem {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {N r₀ : ℝ} (hN : 0 < N)
    (hr : ∀ x ∈ Icc (0 : ℝ) N, |p.eval x| ≤ r₀) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) N) :
    |(derivative p).eval x| ≤ 2 * (d : ℝ) ^ 2 * r₀ / N := by
  have h := Polynomial.sub_mul_abs_eval_derivative_le hp hN hr hx
  rw [sub_zero] at h
  exact (le_div_iff₀ hN).mpr (by linarith)

/-! ### Endpoint Bound at `x = 1` -/

private theorem strictMono_chebyshevNodes {d : ℕ} (hd : 1 ≤ d) :
    StrictMono (fun j : Fin (d + 1) => cos (((d - (j : ℕ) : ℕ) : ℝ) * π / d)) := by
  intro i j hij
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply cos_lt_cos_of_nonneg_of_le_pi (by positivity)
  · rw [div_le_iff₀ hdR]
    have : ((d - (i : ℕ) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d i
    nlinarith [pi_pos]
  · apply div_lt_div_of_pos_right _ hdR
    apply mul_lt_mul_of_pos_right _ pi_pos
    exact_mod_cast (by omega : d - (j : ℕ) < d - (i : ℕ))

private theorem sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private theorem iterate_derivative_sum {ι : Type*} (k : ℕ) (S : Finset ι) (g : ι → ℝ[X]) :
    derivative^[k] (∑ j ∈ S, g j) = ∑ j ∈ S, derivative^[k] (g j) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_sum]

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_two, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]

/-- `T_d^(m)(1) > 0` for `m ≤ d`. -/
private theorem iterate_derivative_T_eval_one_pos {d m : ℕ} (hm : m ≤ d) :
    0 < (derivative^[m] (Chebyshev.T ℝ d)).eval 1 := by
  rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
  apply div_pos
  · have hcast : ((∏ l ∈ range m, ((d : ℤ) ^ 2 - (l : ℤ) ^ 2) : ℤ) : ℝ) =
        ∏ l ∈ range m, (((d : ℤ) ^ 2 - (l : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast]
    refine Finset.prod_pos fun l hl => ?_
    have hldR : (l : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (mem_range.mp hl) hm
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  · exact_mod_cast Finset.prod_pos fun l _ => (by omega : 0 < 2 * l + 1)

/-- **Step 1 (Endpoint bound at `x = 1`)**: If `p` has degree at most `d` and `|p(cos(kπ/d))| ≤ 1`
for all `0 ≤ k ≤ d`, then `|p^(m)(1)| ≤ T_d^(m)(1)`. -/
private theorem vaMarkov_endpoint_one {d m : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hb : ∀ k ≤ d, |p.eval (cos (k * π / d))| ≤ 1) :
    |(derivative^[m] p).eval 1| ≤ (derivative^[m] (Chebyshev.T ℝ d)).eval 1 := by
  by_cases hm : d < m
  · have hp0 : derivative^[m] p = 0 := iterate_derivative_eq_zero (lt_of_le_of_lt hp hm)
    have hT0 : derivative^[m] (Chebyshev.T ℝ d) = 0 :=
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hm)
    simp [hp0, hT0]
  push Not at hm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simpa using hb 0 (Nat.zero_le d)
  suffices hpos_bound : ∀ q : ℝ[X], q.natDegree ≤ d →
      (∀ k ≤ d, |q.eval (cos (k * π / d))| ≤ 1) →
      (derivative^[m] q).eval 1 ≤ (derivative^[m] (Chebyshev.T ℝ d)).eval 1 by
    rw [abs_le]
    refine ⟨?_, hpos_bound p hp hb⟩
    have hneg := hpos_bound (-p) (by rwa [natDegree_neg]) (fun k hk => by simpa using hb k hk)
    have hdn : (derivative^[m] (-p)).eval 1 = -((derivative^[m] p).eval 1) := by
      rw [iterate_derivative_neg, eval_neg]
    linarith
  intro q hq hqb
  by_contra hlt
  push Not at hlt
  have hTpos : 0 < (derivative^[m] (Chebyshev.T ℝ d)).eval 1 :=
    iterate_derivative_T_eval_one_pos hm
  have hqpos : 0 < (derivative^[m] q).eval 1 := lt_trans hTpos hlt
  set lam : ℝ := (derivative^[m] (Chebyshev.T ℝ d)).eval 1 / (derivative^[m] q).eval 1
  have hlam0 : 0 < lam := div_pos hTpos hqpos
  have hlam1 : lam < 1 := (div_lt_one hqpos).mpr hlt
  set g : ℝ[X] := Chebyshev.T ℝ d - C lam * q
  have hgdeg : g.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le
    (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]) ((natDegree_C_mul_le _ _).trans hq))
  have hd_ne : d ≠ 0 := by omega
  have hsign : ∀ k ≤ d, 0 < (-1 : ℝ) ^ k * g.eval (cos (k * π / d)) := by
    intro k hk
    have hTval : (Chebyshev.T ℝ d).eval (cos (k * π / d)) = (-1 : ℝ) ^ k := by
      rw [Chebyshev.eval_T_real_cos_int_mul_pi_div hd_ne, Int.cast_negOnePow_natCast]
    have hqval : |q.eval (cos (k * π / d))| ≤ 1 := hqb k hk
    have hev : g.eval (cos (k * π / d)) = (-1 : ℝ) ^ k - lam * q.eval (cos (k * π / d)) := by
      simp [g, hTval]
    rw [hev, mul_sub, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
    have hbd : (-1 : ℝ) ^ k * (lam * q.eval (cos (k * π / d))) ≤ lam := by
      calc (-1 : ℝ) ^ k * (lam * q.eval (cos (k * π / d)))
          ≤ |(-1 : ℝ) ^ k * (lam * q.eval (cos (k * π / d)))| := le_abs_self _
        _ = lam * |q.eval (cos (k * π / d))| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hlam0]
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hqval hlam0.le
        _ = lam := mul_one _
    linarith
  have hg_ne : g ≠ 0 := fun h0 => by have := hsign 0 (Nat.zero_le d); simp [h0] at this
  let u : Fin (d + 1) → ℝ := fun j => cos (((d - (j : ℕ) : ℕ) : ℝ) * π / d)
  have hu_strict : StrictMono u := strictMono_chebyshevNodes hd
  have hex_root : ∀ j : Fin d, ∃ x ∈ Ioo (u j.castSucc) (u j.succ), g.eval x = 0 := by
    intro j
    have h1 := hsign (d - (j : ℕ)) (Nat.sub_le d j)
    have h2 := hsign (d - ((j : ℕ) + 1)) (Nat.sub_le d (j + 1))
    have hlt : u j.castSucc < u j.succ := hu_strict Fin.castSucc_lt_succ
    have hpow : (-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ (d - ((j : ℕ) + 1)) = -1 := by
      rw [show d - (j : ℕ) = (d - ((j : ℕ) + 1)) + 1 by omega, pow_succ]
      have : ((-1 : ℝ) ^ (d - ((j : ℕ) + 1))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      nlinarith
    have hopp : g.eval (u j.castSucc) * g.eval (u j.succ) < 0 := by
      have hm := mul_pos h1 h2
      change 0 < ((-1 : ℝ) ^ (d - (j : ℕ)) * g.eval (u j.castSucc)) *
          ((-1 : ℝ) ^ (d - ((j : ℕ) + 1)) * g.eval (u j.succ)) at hm
      nlinarith
    have ha : g.eval (u j.castSucc) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hopp; linarith
    have hb' : g.eval (u j.succ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hopp; linarith
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hlt.le g.continuous.continuousOn
        ⟨hneg.le, (by nlinarith : (0 : ℝ) ≤ g.eval (u j.succ))⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => ha (h ▸ hgx)),
        lt_of_le_of_ne hx.2 (fun h => hb' (h.symm ▸ hgx))⟩, hgx⟩
    · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hlt.le g.continuous.continuousOn
        ⟨(by nlinarith : g.eval (u j.succ) ≤ 0), hpos.le⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => ha (h ▸ hgx)),
        lt_of_le_of_ne hx.2 (fun h => hb' (h.symm ▸ hgx))⟩, hgx⟩
  choose r hr_mem hr_root using hex_root
  have hr_strict : StrictMono r := fun i j hij =>
    lt_trans (hr_mem i).2
      (lt_of_le_of_lt (hu_strict.monotone (by change (i : ℕ) + 1 ≤ j; exact hij)) (hr_mem j).1)
  have hr_Ioo : ∀ i, r i ∈ Ioo (-1 : ℝ) 1 := fun i =>
    ⟨lt_of_le_of_lt (neg_one_le_cos _) (hr_mem i).1,
     lt_of_lt_of_le (hr_mem i).2 (cos_le_one _)⟩
  have hg_deg_eq : g.natDegree = d :=
    le_antisymm hgdeg (le_natDegree_of_strictMono_roots hg_ne hr_strict hr_root)
  have hgm_ne : derivative^[m] g ≠ 0 :=
    iterate_derivative_ne_zero_of_le hg_ne (hg_deg_eq ▸ hm)
  have hgm_deg : (derivative^[m] g).natDegree = d - m := by
    rw [(natDegree_iterate_derivative_eq (hg_deg_eq ▸ hm)).1, hg_deg_eq]
  have hcast : (d - m) + m = d := Nat.sub_add_cancel hm
  let r_cast : Fin ((d - m) + m) → ℝ := fun i => r (i.cast hcast)
  obtain ⟨r', hr'_strict, hr'_Ioo, hr'_root⟩ := exists_strictMono_roots_iterate_derivative m
    (r := r_cast) (fun i j hij => hr_strict (by change (i : ℕ) < j; exact hij))
    (fun i => hr_Ioo _) (fun i => hr_root _)
  have hg1 : (derivative^[m] g).eval 1 = 0 := by
    rw [show g = Chebyshev.T ℝ d - C lam * q from rfl, iterate_derivative_sub,
      iterate_derivative_C_mul, eval_sub, eval_mul, eval_C]
    simp only [lam]
    field_simp [hqpos.ne']; ring
  let r'' : Fin ((d - m) + 1) → ℝ := Fin.snoc r' 1
  have hr''_strict : StrictMono r'' := by
    intro i j hij
    revert hij
    refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
    · revert h
      refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i
      simp only [r'', Fin.snoc_castSucc, Fin.snoc_last]; exact (hr'_Ioo i').2
    · revert h
      refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' h => ?_) i
      simp only [r'', Fin.snoc_castSucc]
      exact hr'_strict (by change (i' : ℕ) < j'; exact h)
  have hr''_root : ∀ i, (derivative^[m] g).eval (r'' i) = 0 := fun i => by
    refine Fin.lastCases (by simpa [r''] using hg1) (fun i' => by simpa [r''] using hr'_root i') i
  have hcontra := le_natDegree_of_strictMono_roots hgm_ne hr''_strict hr''_root
  omega

/-! ### DCT-I Expansion and Positivity of Chebyshev Coefficients of `Q_s''` -/

private noncomputable def dctWeight (d k : ℕ) : ℝ := if k = 0 ∨ k = d then 1 / 2 else 1

private noncomputable def halfWeight (j : ℕ) : ℝ := if j = 0 then 1 / 2 else 1

private theorem dctWeight_eq_one {d k : ℕ} (h0 : k ≠ 0) (hd : k ≠ d) : dctWeight d k = 1 := by
  simp [dctWeight, h0, hd]

private theorem sum_dctWeight_cos_mul_pi_div (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    ∑ r ∈ range (d + 1), dctWeight d r * cos ((r : ℝ) * (m : ℝ) * π / d) =
      if (2 * (d : ℤ)) ∣ m then (d : ℝ) else 0 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hcos : ∀ r ∈ range (d + 1),
        cos ((r : ℝ) * ((2 * (d : ℤ) * q : ℤ) : ℝ) * π / d) = 1 := fun r _ => by
      have heq : (r : ℝ) * ((2 * (d : ℤ) * q : ℤ) : ℝ) * π / d =
          ((r * q : ℤ) : ℝ) * (2 * π) := by push_cast; field_simp [hdR.ne']
      rw [heq, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl fun r hr => by rw [hcos r hr, mul_one]]
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hd]
    have hmid : ∑ r ∈ Finset.Ico 1 d, dctWeight d r = (d - 1 : ℕ) := by
      rw [Finset.sum_congr rfl fun r hr =>
        dctWeight_eq_one (by have := (Finset.mem_Ico.mp hr).1; omega)
          (by have := (Finset.mem_Ico.mp hr).2; omega)]
      simp [Nat.card_Ico]
    rw [hmid]
    simp only [dctWeight, true_or, or_true, ↓reduceIte, Nat.cast_sub hd, Nat.cast_one]
    ring
  · set α : ℝ := (m : ℝ) * π / (2 * d)
    have hsin_ne : sin α ≠ 0 := by
      intro h
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
      have hmk : (m : ℝ) = 2 * (d : ℝ) * (k : ℝ) := by
        have h1 := congrArg (· * (2 * (d : ℝ))) hk
        simp only [α, div_mul_cancel₀ _ (by positivity : (2 * (d : ℝ)) ≠ 0)] at h1
        nlinarith [pi_pos]
      exact hdiv ⟨k, by exact_mod_cast hmk⟩
    suffices hmul : 2 * sin α *
        ∑ r ∈ range (d + 1), dctWeight d r * cos ((r : ℝ) * (m : ℝ) * π / d) = 0 by
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hsin_ne)
    rw [Finset.mul_sum, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot hd]
    have hstep : ∀ r ∈ Finset.Ico 1 d,
        2 * sin α * (dctWeight d r * cos ((r : ℝ) * (m : ℝ) * π / d)) =
          sin ((2 * (r : ℝ) + 1) * α) - sin ((2 * (r : ℝ) - 1) * α) := by
      intro r hr
      have h := Finset.mem_Ico.mp hr
      rw [dctWeight_eq_one (by omega) (by omega), one_mul]
      have harg : (r : ℝ) * (m : ℝ) * π / d = (2 * (r : ℝ)) * α := by
        simp only [α]; field_simp [hdR.ne']
      rw [harg, show (2 * (r : ℝ) + 1) * α = 2 * (r : ℝ) * α + α by ring,
        show (2 * (r : ℝ) - 1) * α = 2 * (r : ℝ) * α - α by ring, Real.sin_add, Real.sin_sub]
      ring
    rw [Finset.sum_congr rfl hstep]
    have htele : ∑ r ∈ Finset.Ico 1 d, (sin ((2 * (r : ℝ) + 1) * α) - sin ((2 * (r : ℝ) - 1) * α)) =
        sin ((2 * (d : ℝ) - 1) * α) - sin α := by
      have h := sum_Ico_sub_succ hd (fun r : ℕ => sin ((2 * (r : ℝ) - 1) * α))
      have hcongr : ∀ r ∈ Finset.Ico 1 d,
          sin ((2 * (r : ℝ) + 1) * α) - sin ((2 * (r : ℝ) - 1) * α) =
          sin ((2 * ((r + 1 : ℕ) : ℝ) - 1) * α) - sin ((2 * (r : ℝ) - 1) * α) := fun r _ => by
        push_cast; ring_nf
      rw [Finset.sum_congr rfl hcongr, h]; norm_num
    rw [htele]
    simp only [dctWeight, true_or, or_true, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, cos_zero,
      mul_one]
    have hcos_d : cos ((d : ℝ) * (m : ℝ) * π / d) = cos ((m : ℝ) * π) := by
      congr 1; field_simp [hdR.ne']
    have hsin_d : sin ((2 * (d : ℝ) - 1) * α) = - (cos ((m : ℝ) * π) * sin α) := by
      have h1 : (2 * (d : ℝ) - 1) * α = (m : ℝ) * π - α := by
        simp only [α]; field_simp [hdR.ne']
      rw [h1, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub]
    rw [hcos_d, hsin_d]; ring

private def stepSign (s k : ℕ) : ℝ := if k < s then (-1 : ℝ) ^ k else -((-1 : ℝ) ^ k)

private theorem stepSign_mul_neg_one_pow (s k : ℕ) :
    stepSign s k * (-1 : ℝ) ^ k = if k < s then (1 : ℝ) else -1 := by
  unfold stepSign; have := neg_one_pow_mul_self k; split_ifs <;> linarith

private noncomputable def qsCoeff (d s r : ℕ) : ℝ :=
  (2 * dctWeight d r / d) *
    ∑ k ∈ range (d + 1), dctWeight d k * stepSign s k * cos ((r : ℝ) * (k : ℝ) * π / d)

private noncomputable def qsPoly (d s : ℕ) : ℝ[X] :=
  ∑ r ∈ range (d + 1), C (qsCoeff d s r) * Chebyshev.T ℝ r

private theorem qsPoly_natDegree_le (d s : ℕ) : (qsPoly d s).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact Nat.lt_succ_iff.mp (mem_range.mp hr)

private theorem qsPoly_eval_cos {d s k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) :
    (qsPoly d s).eval (cos ((k : ℝ) * π / d)) = stepSign s k := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [qsPoly, eval_finsetSum]
  simp only [eval_mul, eval_C, Chebyshev.T_real_cos, Int.cast_natCast, qsCoeff]
  have hre : ∀ r ∈ range (d + 1),
      (2 * dctWeight d r / d) *
        (∑ j ∈ range (d + 1), dctWeight d j * stepSign s j * cos ((r : ℝ) * (j : ℝ) * π / d)) *
        cos ((r : ℝ) * ((k : ℝ) * π / d)) =
      ∑ j ∈ range (d + 1), (dctWeight d j * stepSign s j / d) *
        (dctWeight d r * (cos ((r : ℝ) * ((j + k : ℤ) : ℝ) * π / d) +
          cos ((r : ℝ) * ((j - k : ℤ) : ℝ) * π / d))) := by
    intro r _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : 2 * cos ((r : ℝ) * (j : ℝ) * π / d) * cos ((r : ℝ) * ((k : ℝ) * π / d)) =
        cos ((r : ℝ) * ((j + k : ℤ) : ℝ) * π / d) +
        cos ((r : ℝ) * ((j - k : ℤ) : ℝ) * π / d) := by
      rw [show (r : ℝ) * ((j + k : ℤ) : ℝ) * π / d =
            (r : ℝ) * (j : ℝ) * π / d + (r : ℝ) * ((k : ℝ) * π / d) by push_cast; ring,
          show (r : ℝ) * ((j - k : ℤ) : ℝ) * π / d =
            (r : ℝ) * (j : ℝ) * π / d - (r : ℝ) * ((k : ℝ) * π / d) by push_cast; ring,
          Real.cos_add, Real.cos_sub]
      ring
    have hmul : (2 * dctWeight d r / d) *
        (dctWeight d j * stepSign s j * cos ((r : ℝ) * (j : ℝ) * π / d)) *
        cos ((r : ℝ) * ((k : ℝ) * π / d)) =
      (dctWeight d j * stepSign s j / d) * dctWeight d r *
        (2 * cos ((r : ℝ) * (j : ℝ) * π / d) * cos ((r : ℝ) * ((k : ℝ) * π / d))) := by ring
    rw [hmul, hprod, mul_assoc]
  rw [Finset.sum_congr rfl hre, Finset.sum_comm, Finset.sum_eq_single k]
  · rw [← Finset.mul_sum, Finset.sum_congr rfl fun r _ => mul_add _ _ _, Finset.sum_add_distrib,
      sum_dctWeight_cos_mul_pi_div d hd ((k : ℤ) + k),
      sum_dctWeight_cos_mul_pi_div d hd ((k : ℤ) - k)]
    simp only [sub_self, dvd_zero, ↓reduceIte]
    have hdiv_iff : (2 * (d : ℤ) ∣ ((k : ℤ) + k)) ↔ (k = 0 ∨ k = d) := by
      constructor
      · rintro ⟨q, hq⟩
        have hkd : (k : ℤ) = (d : ℤ) * q := by linarith
        have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
        have hkZ : (k : ℤ) ≤ d := by exact_mod_cast hk
        have hq0 : 0 ≤ q := by nlinarith
        have hq1 : q ≤ 1 := by nlinarith
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · rintro (rfl | rfl)
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
    by_cases hkd : k = 0 ∨ k = d
    · simp only [hdiv_iff.mpr hkd, dctWeight, hkd, ↓reduceIte]
      field_simp [hdR.ne']; ring
    · simp only [mt hdiv_iff.mp hkd, dctWeight, hkd, ↓reduceIte]
      field_simp [hdR.ne']; ring
  · intro j hj hjk
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun r _ => mul_add _ _ _, Finset.sum_add_distrib,
      sum_dctWeight_cos_mul_pi_div d hd ((j : ℤ) + k),
      sum_dctWeight_cos_mul_pi_div d hd ((j : ℤ) - k)]
    have hnd1 : ¬ (2 * (d : ℤ) ∣ ((j : ℤ) + k)) := by
      rintro ⟨q, hq⟩
      have : 0 < (j : ℤ) + k ∧ (j : ℤ) + k < 2 * (d : ℤ) := by omega
      have hq1 : 0 < q := by nlinarith
      have hq2 : q < 1 := by nlinarith
      omega
    have hnd2 : ¬ (2 * (d : ℤ) ∣ ((j : ℤ) - k)) := by
      rintro ⟨q, hq⟩
      have : -(2 * (d : ℤ)) < (j : ℤ) - k ∧ (j : ℤ) - k < 2 * (d : ℤ) := by omega
      have hq1 : -1 < q := by nlinarith
      have hq2 : q < 1 := by nlinarith
      have : q = 0 := by omega
      subst this; omega
    simp only [hnd1, hnd2, ↓reduceIte, add_zero, mul_zero]
  · intro hkmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem

private theorem chebyshev_U_eq_sum_T (n : ℕ) :
    Chebyshev.U ℝ n =
      ∑ j ∈ (range (n + 1)).filter (fun j => j % 2 = n % 2),
        C (2 * halfWeight j) * Chebyshev.T ℝ j := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hfilt : (range 1).filter (fun j => j % 2 = 0 % 2) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
    have h2 : (2 : ℝ) * halfWeight 0 = 1 := by simp [halfWeight]
    rw [h2]; simp
  | one =>
    have hfilt : (range 2).filter (fun j => j % 2 = 1 % 2) = {1} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp [halfWeight, Chebyshev.U_one, Chebyshev.T_one, map_ofNat]
  | more n ih _ =>
    have heq : Chebyshev.U ℝ (n + 2 : ℕ) = 2 * Chebyshev.T ℝ (n + 2 : ℕ) + Chebyshev.U ℝ n := by
      simpa [Nat.cast_add] using Chebyshev.U_eq_two_mul_T_add_U (R := ℝ) (n : ℤ)
    rw [heq, ih]
    have hfilt : (range (n + 2 + 1)).filter (fun j => j % 2 = (n + 2) % 2) =
        insert (n + 2) ((range (n + 1)).filter (fun j => j % 2 = n % 2)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    simp [halfWeight, map_ofNat]

private theorem chebyshev_T_second_deriv_eq_sum (r : ℕ) :
    derivative^[2] (Chebyshev.T ℝ r) =
      ∑ j ∈ (range (r - 1)).filter (fun j => j % 2 = r % 2),
        C (halfWeight j * (r : ℝ) * ((r : ℝ) ^ 2 - (j : ℝ) ^ 2)) * Chebyshev.T ℝ j := by
  rcases r with _ | _ | r
  · simp [Function.iterate_succ_apply']
  · simp [Function.iterate_succ_apply']
  have hd1 : derivative (Chebyshev.T ℝ (r + 2 : ℕ)) =
      C ((r + 2 : ℕ) : ℝ) * Chebyshev.U ℝ (r + 1 : ℕ) := by
    have h := Chebyshev.T_derivative_eq_U (R := ℝ) ((r + 2 : ℕ) : ℤ)
    rw [show ((r + 2 : ℕ) : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) by omega, Int.cast_natCast] at h
    rwa [map_natCast]
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1, chebyshev_U_eq_sum_T (r + 1),
    derivative_C_mul, derivative_sum]
  simp only [derivative_C_mul]
  have hd_each : ∀ i ∈ (range (r + 2)).filter (fun i => i % 2 = (r + 1) % 2),
      C (2 * halfWeight i) * derivative (Chebyshev.T ℝ i) =
      ∑ j ∈ (range i).filter (fun j => j % 2 = (r + 2) % 2),
        C (4 * halfWeight i * (i : ℝ) * halfWeight j) * Chebyshev.T ℝ j := by
    intro i hi
    rcases i with _ | i
    · simp
    · have hi_par : (i + 1) % 2 = (r + 1) % 2 := (Finset.mem_filter.mp hi).2
      have hdi : derivative (Chebyshev.T ℝ (i + 1 : ℕ)) =
          C ((i + 1 : ℕ) : ℝ) * Chebyshev.U ℝ i := by
        have h := Chebyshev.T_derivative_eq_U (R := ℝ) ((i + 1 : ℕ) : ℤ)
        rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega, Int.cast_natCast] at h
        rwa [map_natCast]
      rw [hdi, chebyshev_U_eq_sum_T i, Finset.mul_sum, Finset.mul_sum]
      have hpar : i % 2 = (r + 2) % 2 := by omega
      rw [show (range (i + 1)).filter (fun j => j % 2 = (r + 2) % 2) =
          (range (i + 1)).filter (fun j => j % 2 = i % 2) by ext j; simp [hpar]]
      refine Finset.sum_congr rfl fun j _ => by simp only [← mul_assoc, ← C_mul]; congr 2; ring
  rw [Finset.sum_congr rfl hd_each, Finset.mul_sum]
  have hswap : ∀ (F : ℕ → ℕ → ℝ[X]),
      ∑ i ∈ (range (r + 2)).filter (fun i => i % 2 = (r + 1) % 2),
        ∑ j ∈ (range i).filter (fun j => j % 2 = (r + 2) % 2), F i j =
      ∑ j ∈ (range (r + 1)).filter (fun j => j % 2 = (r + 2) % 2),
        ∑ i ∈ (Finset.Ico (j + 1) (r + 2)).filter (fun i => i % 2 = (r + 1) % 2), F i j := by
    intro F
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; cases h; rfl
    · intro ⟨j, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hp
      exact ⟨⟨i, j⟩, by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]; omega, rfl⟩
    · intro ⟨i, j⟩ _; rfl
  simp only [Finset.mul_sum]
  rw [hswap, show r + 2 - 1 = r + 1 by omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hj_par : j % 2 = (r + 2) % 2 := (Finset.mem_filter.mp hj).2
  have hinner : ∑ i ∈ (Finset.Ico (j + 1) (r + 2)).filter (fun i => i % 2 = (r + 1) % 2),
      4 * halfWeight i * (i : ℝ) = ((r + 2 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 := by
    obtain ⟨m, hm, hm1⟩ : ∃ m : ℕ, r + 2 = j + 2 * m ∧ 1 ≤ m :=
      ⟨(r + 2 - j) / 2, by omega, by omega⟩
    have hbij : (Finset.Ico (j + 1) (r + 2)).filter (fun i => i % 2 = (r + 1) % 2) =
        (range m).image (fun t => j + 2 * t + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨hi1, hi2⟩, hip⟩ => ⟨(i - j - 1) / 2, by omega, by omega⟩,
        fun ⟨t, ht, h⟩ => by subst h; omega⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    have hstep : ∀ t ∈ range m, 4 * halfWeight (j + 2 * t + 1) * ((j + 2 * t + 1 : ℕ) : ℝ) =
        ((j + 2 * (t + 1) : ℕ) : ℝ) ^ 2 - ((j + 2 * t : ℕ) : ℝ) ^ 2 := fun t _ => by
      simp only [halfWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one]
      push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun t => ((j + 2 * t : ℕ) : ℝ) ^ 2) m, hm]
    simp
  calc ∑ i ∈ (Finset.Ico (j + 1) (r + 2)).filter (fun i => i % 2 = (r + 1) % 2),
          C ((r + 2 : ℕ) : ℝ) * (C (4 * halfWeight i * (i : ℝ) * halfWeight j) * Chebyshev.T ℝ j)
      = C (halfWeight j * ((r + 2 : ℕ) : ℝ) *
          ∑ i ∈ (Finset.Ico (j + 1) (r + 2)).filter (fun i => i % 2 = (r + 1) % 2),
            4 * halfWeight i * (i : ℝ)) * Chebyshev.T ℝ j := by
        rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [← mul_assoc, ← C_mul]; congr 2; ring
    _ = C (halfWeight j * ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
          Chebyshev.T ℝ j := by rw [hinner]

private noncomputable def dirichletKernel (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ t ∈ range (n + 1), halfWeight t * cos ((t : ℝ) * φ)

private noncomputable def fejerKernel (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), dirichletKernel m φ

private theorem fejerKernel_nonneg (n : ℕ) (φ : ℝ) : 0 ≤ fejerKernel n φ := by
  by_cases hsin : sin (φ / 2) = 0
  · have hcos1 : ∀ t : ℕ, cos ((t : ℝ) * φ) = 1 := by
      intro t
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hφ : φ = (k : ℝ) * (2 * π) := by linarith
      rw [hφ, show (t : ℝ) * ((k : ℝ) * (2 * π)) = ((t * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Real.cos_int_mul_two_pi]
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun t _ => ?_
    rw [hcos1 t, mul_one]; unfold halfWeight; split_ifs <;> norm_num
  · have hpos : 0 < 4 * sin (φ / 2) ^ 2 := by positivity
    suffices hmul : 0 ≤ 4 * sin (φ / 2) ^ 2 * fejerKernel n φ by nlinarith
    have hD : ∀ m : ℕ, 2 * sin (φ / 2) * dirichletKernel m φ = sin (((m : ℝ) + 1 / 2) * φ) := by
      intro m
      rw [dirichletKernel, Finset.mul_sum, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
      have hstep : ∀ t ∈ Finset.Ico 1 (m + 1),
          2 * sin (φ / 2) * (halfWeight t * cos ((t : ℝ) * φ)) =
            sin (((t : ℝ) + 1 / 2) * φ) - sin (((t : ℝ) - 1 / 2) * φ) := by
        intro t ht
        have ht1 : t ≠ 0 := by have := (Finset.mem_Ico.mp ht).1; omega
        simp only [halfWeight, ht1, ↓reduceIte, one_mul]
        rw [show ((t : ℝ) + 1 / 2) * φ = (t : ℝ) * φ + φ / 2 by ring,
          show ((t : ℝ) - 1 / 2) * φ = (t : ℝ) * φ - φ / 2 by ring, Real.sin_add, Real.sin_sub]
        ring
      rw [Finset.sum_congr rfl hstep]
      have htele : ∑ t ∈ Finset.Ico 1 (m + 1),
            (sin (((t : ℝ) + 1 / 2) * φ) - sin (((t : ℝ) - 1 / 2) * φ)) =
          sin (((m : ℝ) + 1 / 2) * φ) - sin (φ / 2) := by
        have h := sum_Ico_sub_succ (Nat.succ_le_succ (Nat.zero_le m))
          (fun t : ℕ => sin (((t : ℝ) - 1 / 2) * φ))
        have hc : ∀ t ∈ Finset.Ico 1 (m + 1),
            sin (((t : ℝ) + 1 / 2) * φ) - sin (((t : ℝ) - 1 / 2) * φ) =
            sin ((((t + 1 : ℕ) : ℝ) - 1 / 2) * φ) - sin (((t : ℝ) - 1 / 2) * φ) := fun t _ => by
          push_cast; ring_nf
        rw [Finset.sum_congr rfl hc, h]; push_cast; ring_nf
      rw [htele]
      simp only [halfWeight, ↓reduceIte, Nat.cast_zero, zero_mul, cos_zero, mul_one]; ring
    have hK : 4 * sin (φ / 2) ^ 2 * fejerKernel n φ = 1 - cos (((n + 1 : ℕ) : ℝ) * φ) := by
      rw [fejerKernel, Finset.mul_sum]
      have hstep : ∀ m ∈ range (n + 1),
          4 * sin (φ / 2) ^ 2 * dirichletKernel m φ =
            cos ((m : ℝ) * φ) - cos (((m + 1 : ℕ) : ℝ) * φ) := fun m _ => by
        rw [show 4 * sin (φ / 2) ^ 2 * dirichletKernel m φ =
          2 * sin (φ / 2) * (2 * sin (φ / 2) * dirichletKernel m φ) by ring, hD m,
          show (m : ℝ) * φ = (((m : ℝ) + 1 / 2) * φ) - φ / 2 by ring,
          show ((m + 1 : ℕ) : ℝ) * φ = (((m : ℝ) + 1 / 2) * φ) + φ / 2 by push_cast; ring,
          Real.cos_sub, Real.cos_add]
        ring
      rw [Finset.sum_congr rfl hstep]
      simpa using Finset.sum_range_sub' (fun m : ℕ => cos ((m : ℝ) * φ)) (n + 1)
    rw [hK]; linarith [Real.cos_le_one (((n + 1 : ℕ) : ℝ) * φ)]

private theorem sum_halfWeight_cos_nonneg_of_convex {M : ℕ} {y : ℕ → ℝ} {φ : ℝ}
    (hzero : y (M + 1) = 0) (hlast : 0 ≤ y M)
    (hconv : ∀ t < M, 0 ≤ y t - 2 * y (t + 1) + y (t + 2)) :
    0 ≤ ∑ t ∈ range (M + 1), halfWeight t * y t * cos ((t : ℝ) * φ) := by
  have h1 : ∑ t ∈ range (M + 1), halfWeight t * y t * cos ((t : ℝ) * φ) =
      ∑ t ∈ range (M + 1), (y t - y (t + 1)) * dirichletKernel t φ := by
    have hDdiff : ∀ t : ℕ, halfWeight (t + 1) * cos (((t + 1 : ℕ) : ℝ) * φ) =
        dirichletKernel (t + 1) φ - dirichletKernel t φ := fun t => by
      simp [dirichletKernel, Finset.sum_range_succ]
    suffices hgen : ∀ n : ℕ,
        ∑ t ∈ range (n + 1), halfWeight t * y t * cos ((t : ℝ) * φ) =
          (∑ t ∈ range n, (y t - y (t + 1)) * dirichletKernel t φ) + y n * dirichletKernel n φ by
      rw [hgen M, Finset.sum_range_succ, hzero, sub_zero]
    intro n
    induction n with
    | zero => simp [dirichletKernel]; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_comm (halfWeight (n + 1)),
        mul_assoc, hDdiff n]; ring
  have h2 : ∑ t ∈ range (M + 1), (y t - y (t + 1)) * dirichletKernel t φ =
      (∑ t ∈ range M, (y t - 2 * y (t + 1) + y (t + 2)) * fejerKernel t φ) +
      (y M - y (M + 1)) * fejerKernel M φ := by
    set Δ : ℕ → ℝ := fun t => y t - y (t + 1)
    have hKdiff : ∀ t : ℕ, dirichletKernel (t + 1) φ =
        fejerKernel (t + 1) φ - fejerKernel t φ := fun t => by
      simp [fejerKernel, Finset.sum_range_succ]
    suffices hgen : ∀ n : ℕ,
        ∑ t ∈ range (n + 1), Δ t * dirichletKernel t φ =
          (∑ t ∈ range n, (Δ t - Δ (t + 1)) * fejerKernel t φ) + Δ n * fejerKernel n φ by
      convert hgen M using 2
      exact Finset.sum_congr rfl fun t _ => by simp only [Δ]; ring
    intro n
    induction n with
    | zero => simp [fejerKernel]
    | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hKdiff n]; ring
  rw [h1, h2, hzero, sub_zero]
  exact add_nonneg
    (Finset.sum_nonneg fun t ht => mul_nonneg (hconv t (mem_range.mp ht)) (fejerKernel_nonneg t φ))
    (mul_nonneg hlast (fejerKernel_nonneg M φ))

private theorem sum_sin_odd_nonneg (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ π / 2) :
    0 ≤ ∑ t ∈ range (n + 1), sin ((2 * (t : ℝ) + 1) * δ) := by
  have hsin : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0 (by linarith [pi_pos])
  suffices hmul : 0 ≤ 2 * sin δ * ∑ t ∈ range (n + 1), sin ((2 * (t : ℝ) + 1) * δ) by nlinarith
  rw [Finset.mul_sum]
  have hstep : ∀ t ∈ range (n + 1),
      2 * sin δ * sin ((2 * (t : ℝ) + 1) * δ) =
        cos ((2 * (t : ℝ)) * δ) - cos ((2 * ((t + 1 : ℕ) : ℝ)) * δ) := fun t _ => by
    rw [show 2 * (t : ℝ) * δ = (2 * (t : ℝ) + 1) * δ - δ by ring,
      show 2 * ((t + 1 : ℕ) : ℝ) * δ = (2 * (t : ℝ) + 1) * δ + δ by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [Finset.sum_congr rfl hstep]
  have htele := Finset.sum_range_sub' (fun t : ℕ => cos ((2 * (t : ℝ)) * δ)) (n + 1)
  rw [show (∑ x ∈ range (n + 1), (cos (2 * (x : ℝ) * δ) - cos (2 * ((x + 1 : ℕ) : ℝ) * δ))) =
      cos (2 * (0 : ℕ) * δ) - cos (2 * ((n + 1 : ℕ) : ℝ) * δ) from htele]
  simp only [Nat.cast_zero, mul_zero, zero_mul, cos_zero]
  linarith [Real.cos_le_one (2 * ((n + 1 : ℕ) : ℝ) * δ)]

private theorem sum_antitone_sin_odd_nonneg {M : ℕ} {A : ℕ → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ π / 2) (hlast : 0 ≤ A M) (hanti : ∀ t < M, A (t + 1) ≤ A t) :
    0 ≤ ∑ t ∈ range (M + 1), A t * sin ((2 * (t : ℝ) + 1) * δ) := by
  let S : ℕ → ℝ := fun n => ∑ t ∈ range (n + 1), sin ((2 * (t : ℝ) + 1) * δ)
  have hsum : ∀ n : ℕ, ∑ t ∈ range (n + 1), A t * sin ((2 * (t : ℝ) + 1) * δ) =
      (∑ t ∈ range n, (A t - A (t + 1)) * S t) + A n * S n := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hSdiff : sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * δ) = S (n + 1) - S n := by
        simp [S, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hSdiff]; ring
  rw [hsum M]
  exact add_nonneg
    (Finset.sum_nonneg fun t ht =>
      mul_nonneg (sub_nonneg.mpr (hanti t (mem_range.mp ht))) (sum_sin_odd_nonneg t hδ0 hδ1))
    (mul_nonneg hlast (sum_sin_odd_nonneg M hδ0 hδ1))

/-- **Step 4**: All Chebyshev coefficients of `(qsPoly d s)''` are nonnegative
when `2 * s ≥ d + 1`. -/
private theorem qsPoly_second_deriv_chebyshev_coeff_nonneg {d s j : ℕ}
    (hd : 2 ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d) (h2s : d + 1 ≤ 2 * s) (hj : j + 2 ≤ d) :
    0 ≤ halfWeight j *
      ∑ r ∈ (Finset.Ico (j + 2) (d + 1)).filter (fun r => r % 2 = j % 2),
        qsCoeff d s r * (r : ℝ) * ((r : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcj : 0 < halfWeight j := by unfold halfWeight; split_ifs <;> norm_num
  refine mul_nonneg hcj.le ?_
  by_cases hpar : j % 2 = d % 2
  · set M : ℕ := (d - j) / 2 - 1
    have hbij : (Finset.Ico (j + 2) (d + 1)).filter (fun r => r % 2 = j % 2) =
        (range (M + 1)).image (fun t => d - 2 * t) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨hr1, hr2⟩, hrp⟩ => ⟨(d - r) / 2, by omega, by omega⟩,
        fun ⟨t, ht, h⟩ => by subst h; omega⟩
    rw [hbij, Finset.sum_image (fun a ha b hb h => by
      have := mem_range.mp ha; have := mem_range.mp hb; omega)]
    let f : ℕ → ℝ := fun r => (r : ℝ) * ((r : ℝ) ^ 2 - (j : ℝ) ^ 2)
    let W : ℕ → ℝ := fun k => dctWeight d k *
      ∑ t ∈ range (M + 1), halfWeight t * f (d - 2 * t) * cos ((t : ℝ) * (2 * (k : ℝ) * π / d))
    have hre : ∑ t ∈ range (M + 1),
          qsCoeff d s (d - 2 * t) * ((d - 2 * t : ℕ) : ℝ) *
            (((d - 2 * t : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) =
        (2 / d) * ∑ k ∈ range (d + 1), (if k < s then (1 : ℝ) else -1) * W k := by
      have hterm : ∀ t ∈ range (M + 1),
          qsCoeff d s (d - 2 * t) * ((d - 2 * t : ℕ) : ℝ) *
            (((d - 2 * t : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) =
          ∑ k ∈ range (d + 1), (2 / d) * (if k < s then (1 : ℝ) else -1) * dctWeight d k *
            (halfWeight t * f (d - 2 * t) * cos ((t : ℝ) * (2 * (k : ℝ) * π / d))) := by
        intro t ht
        have ht' : t ≤ M := Nat.lt_succ_iff.mp (mem_range.mp ht)
        have hwt : dctWeight d (d - 2 * t) = halfWeight t := by
          by_cases ht0 : t = 0
          · subst ht0; simp [dctWeight, halfWeight]
          · rw [dctWeight_eq_one (by omega) (by omega)]; simp [halfWeight, ht0]
        simp only [qsCoeff, hwt, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcos : cos (((d - 2 * t : ℕ) : ℝ) * (k : ℝ) * π / d) =
            (-1 : ℝ) ^ k * cos ((t : ℝ) * (2 * (k : ℝ) * π / d)) := by
          have hsub : ((d - 2 * t : ℕ) : ℝ) * (k : ℝ) * π / d =
              (k : ℝ) * π - (t : ℝ) * (2 * (k : ℝ) * π / d) := by
            rw [Nat.cast_sub (by omega : 2 * t ≤ d), Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hdR.ne']
          rw [hsub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
        rw [hcos, ← stepSign_mul_neg_one_pow]; simp only [f]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [W, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hre]
    refine mul_nonneg (by positivity) ?_
    have hW_nonneg : ∀ k : ℕ, 0 ≤ W k := by
      intro k
      refine mul_nonneg (by unfold dctWeight; split_ifs <;> norm_num) ?_
      refine sum_halfWeight_cos_nonneg_of_convex (y := fun t => f (d - 2 * t)) ?_ ?_ ?_
      · rw [show d - 2 * (M + 1) = j by omega]; simp [f]
      · have hleR : (j : ℝ) ≤ ((d - 2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ d - 2 * M)
        simp only [f]
        exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      · intro t ht
        set r := d - 2 * t
        rw [show d - 2 * (t + 1) = r - 2 by omega, show d - 2 * (t + 2) = r - 4 by omega]
        simp only [f, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 4 ≤ r),
          Nat.cast_ofNat]
        have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4 ≤ r)
        nlinarith
    have hW_symm : ∀ k ≤ d, W (d - k) = W k := by
      intro k hk
      simp only [W]
      have hwt : dctWeight d (d - k) = dctWeight d k := by
        unfold dctWeight; simp [show (d - k = 0 ∨ d - k = d) ↔ (k = 0 ∨ k = d) by omega]
      rw [hwt]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_; congr 1
      have harg : (t : ℝ) * (2 * ((d - k : ℕ) : ℝ) * π / d) =
          (t : ℝ) * (2 * π) - (t : ℝ) * (2 * (k : ℝ) * π / d) := by
        rw [Nat.cast_sub hk]; field_simp [hdR.ne']
      have hsin0 : sin ((t : ℝ) * (2 * π)) = 0 := by
        rw [show (t : ℝ) * (2 * π) = ((2 * t : ℕ) : ℝ) * π by push_cast; ring,
          Real.sin_nat_mul_pi]
      rw [harg, Real.cos_sub, Real.cos_nat_mul_two_pi, hsin0]; ring
    have hsplit : ∑ k ∈ range (d + 1), (if k < s then (1 : ℝ) else -1) * W k =
        ∑ k ∈ Finset.Ico (d + 1 - s) s, W k := by
      have hpart : range (d + 1) =
          (range (d + 1 - s) ∪ Finset.Ico (d + 1 - s) s) ∪ Finset.Ico s (d + 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (range (d + 1 - s)) (Finset.Ico (d + 1 - s) s) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hdisj2 : Disjoint (range (d + 1 - s) ∪ Finset.Ico (d + 1 - s) s)
          (Finset.Ico s (d + 1)) := Finset.disjoint_left.mpr fun k h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have h1 : ∑ k ∈ range (d + 1 - s), (if k < s then (1 : ℝ) else -1) * W k =
          ∑ k ∈ range (d + 1 - s), W k :=
        Finset.sum_congr rfl fun k hk => by simp [show k < s by have := mem_range.mp hk; omega]
      have h2 : ∑ k ∈ Finset.Ico (d + 1 - s) s, (if k < s then (1 : ℝ) else -1) * W k =
          ∑ k ∈ Finset.Ico (d + 1 - s) s, W k :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Ico.mp hk).2]
      have h3 : ∑ k ∈ Finset.Ico s (d + 1), (if k < s then (1 : ℝ) else -1) * W k =
          - ∑ k ∈ range (d + 1 - s), W k := by
        rw [show ∑ k ∈ Finset.Ico s (d + 1), (if k < s then (1 : ℝ) else -1) * W k =
            - ∑ k ∈ Finset.Ico s (d + 1), W k by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k hk => by
            simp [show ¬ k < s by have := (Finset.mem_Ico.mp hk).1; omega]]
        congr 1
        exact Finset.sum_bij (fun k _ => d - k)
          (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun a ha b hb h => by rw [Finset.mem_Ico] at ha hb; omega)
          (fun k hk => by
            rw [Finset.mem_range] at hk
            exact ⟨d - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun k hk => (hW_symm k (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)).symm)
      rw [h1, h2, h3]; ring
    rw [hsplit]
    exact Finset.sum_nonneg fun k _ => hW_nonneg k
  · have hj3 : j + 3 ≤ d := by omega
    set M : ℕ := (d - 3 - j) / 2
    have hbij : (Finset.Ico (j + 2) (d + 1)).filter (fun r => r % 2 = j % 2) =
        (range (M + 1)).image (fun t => d - (2 * t + 1)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨hr1, hr2⟩, hrp⟩ => ⟨(d - r - 1) / 2, by omega, by omega⟩,
        fun ⟨t, ht, h⟩ => by subst h; omega⟩
    rw [hbij, Finset.sum_image (fun a ha b hb h => by
      have := mem_range.mp ha; have := mem_range.mp hb; omega)]
    set δ : ℝ := ((2 * d + 1 - 2 * s : ℕ) : ℝ) * π / (2 * d)
    have hδ0 : 0 < δ := by
      have : (0 : ℝ) < ((2 * d + 1 - 2 * s : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * d + 1 - 2 * s)
      positivity
    have hδ1 : δ ≤ π / 2 := by
      have hleR : ((2 * d + 1 - 2 * s : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by omega : 2 * d + 1 - 2 * s ≤ d)
      simp only [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
    have hqs_odd : ∀ u : ℕ, Odd u → 1 ≤ u → u < d →
        qsCoeff d s (d - u) = (2 / d) * sin ((u : ℝ) * δ) / sin ((u : ℝ) * π / (2 * d)) := by
      intro u hu_odd hu1 hud
      have hwt_u : dctWeight d (d - u) = 1 := dctWeight_eq_one (by omega) (by omega)
      have hsin_pos : 0 < sin ((u : ℝ) * π / (2 * d)) := by
        refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have huR : (u : ℝ) < (d : ℝ) := by exact_mod_cast hud
        rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
      have htot_zero :
          ∑ k ∈ range (d + 1), dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) = 0 := by
        have h := sum_dctWeight_cos_mul_pi_div d (by omega) (u : ℤ)
        have hnd : ¬ (2 * (d : ℤ) ∣ (u : ℤ)) := by
          rintro ⟨q, hq⟩
          have : 0 < (u : ℤ) ∧ (u : ℤ) < 2 * (d : ℤ) := by omega
          have : 0 < q := by nlinarith
          have : q < 1 := by nlinarith
          omega
        simpa only [hnd, ↓reduceIte, Int.cast_natCast] using h
      have hqs_half : qsCoeff d s (d - u) =
          (4 / d) * ∑ k ∈ range s, dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) := by
        simp only [qsCoeff, hwt_u, mul_one]
        have hterm : ∀ k ∈ range (d + 1),
            dctWeight d k * stepSign s k * cos (((d - u : ℕ) : ℝ) * (k : ℝ) * π / d) =
              (if k < s then (1 : ℝ) else -1) *
                (dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d)) := by
          intro k _
          have hcos : cos (((d - u : ℕ) : ℝ) * (k : ℝ) * π / d) =
              (-1 : ℝ) ^ k * cos ((k : ℝ) * (u : ℝ) * π / d) := by
            have hsub : ((d - u : ℕ) : ℝ) * (k : ℝ) * π / d =
                (k : ℝ) * π - (k : ℝ) * (u : ℝ) * π / d := by
              rw [Nat.cast_sub hud.le]; field_simp [hdR.ne']
            rw [hsub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
          rw [hcos, ← stepSign_mul_neg_one_pow]; ring
        rw [Finset.sum_congr rfl hterm]
        have hpart : range (d + 1) = range s ∪ Finset.Ico s (d + 1) := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range s) (Finset.Ico s (d + 1)) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
        rw [hpart, Finset.sum_union hdisj] at htot_zero ⊢
        have hA : ∑ k ∈ range s, (if k < s then (1 : ℝ) else -1) *
            (dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d)) =
            ∑ k ∈ range s, dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) :=
          Finset.sum_congr rfl fun k hk => by simp [mem_range.mp hk]
        have hB : ∑ k ∈ Finset.Ico s (d + 1), (if k < s then (1 : ℝ) else -1) *
            (dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d)) =
            - ∑ k ∈ Finset.Ico s (d + 1), dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k hk => by
            simp [show ¬ k < s by have := (Finset.mem_Ico.mp hk).1; omega]
        have hB_eq : ∑ k ∈ Finset.Ico s (d + 1),
            dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) =
            - ∑ k ∈ range s, dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) := by linarith
        rw [hA, hB, hB_eq]; ring
      set β : ℝ := (u : ℝ) * π / (2 * d)
      have htele_s : 2 * sin β * ∑ k ∈ range s, dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d) =
          sin ((u : ℝ) * δ) := by
        rw [Finset.mul_sum, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hs1]
        have hstep : ∀ k ∈ Finset.Ico 1 s,
            2 * sin β * (dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d)) =
              sin ((2 * (k : ℝ) + 1) * β) - sin ((2 * (k : ℝ) - 1) * β) := by
          intro k hk
          have hk1 := (Finset.mem_Ico.mp hk).1
          have hks := (Finset.mem_Ico.mp hk).2
          rw [dctWeight_eq_one (by omega) (by omega), one_mul]
          have harg : (k : ℝ) * (u : ℝ) * π / d = (2 * (k : ℝ)) * β := by
            simp only [β]; field_simp [hdR.ne']
          rw [harg, show (2 * (k : ℝ) + 1) * β = 2 * (k : ℝ) * β + β by ring,
            show (2 * (k : ℝ) - 1) * β = 2 * (k : ℝ) * β - β by ring, Real.sin_add, Real.sin_sub]
          ring
        rw [Finset.sum_congr rfl hstep]
        have htele : ∑ k ∈ Finset.Ico 1 s,
              (sin ((2 * (k : ℝ) + 1) * β) - sin ((2 * (k : ℝ) - 1) * β)) =
            sin ((2 * (s : ℝ) - 1) * β) - sin β := by
          have h := sum_Ico_sub_succ hs1 (fun k : ℕ => sin ((2 * (k : ℝ) - 1) * β))
          have hc : ∀ k ∈ Finset.Ico 1 s,
              sin ((2 * (k : ℝ) + 1) * β) - sin ((2 * (k : ℝ) - 1) * β) =
              sin ((2 * ((k + 1 : ℕ) : ℝ) - 1) * β) - sin ((2 * (k : ℝ) - 1) * β) := fun k _ => by
            push_cast; ring_nf
          rw [Finset.sum_congr rfl hc, h]; norm_num
        rw [htele]
        simp only [dctWeight, true_or, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, cos_zero,
          mul_one]
        have hsin_odd : sin ((2 * (s : ℝ) - 1) * β) = sin ((u : ℝ) * δ) := by
          have harg : (2 * (s : ℝ) - 1) * β = (u : ℝ) * π - (u : ℝ) * δ := by
            simp only [β, δ, Nat.cast_sub (by omega : 2 * s ≤ 2 * d + 1), Nat.cast_add,
              Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            field_simp [hdR.ne']; ring
          rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, Real.cos_nat_mul_pi]
          obtain ⟨k, rfl⟩ := hu_odd
          rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
        linarith
      rw [hqs_half, eq_div_iff hsin_pos.ne']
      calc (4 / (d : ℝ)) *
            (∑ k ∈ range s, dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d)) * sin β
          = (2 / (d : ℝ)) * (2 * sin β *
              ∑ k ∈ range s, dctWeight d k * cos ((k : ℝ) * (u : ℝ) * π / d)) := by ring
        _ = (2 / (d : ℝ)) * sin ((u : ℝ) * δ) := by rw [htele_s]
    let A : ℕ → ℝ := fun t =>
      (((d - (2 * t + 1) : ℕ) : ℝ) * ((((d - (2 * t + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2))) /
        sin (((2 * t + 1 : ℕ) : ℝ) * π / (2 * d))
    have hsum_eq : ∑ t ∈ range (M + 1),
          qsCoeff d s (d - (2 * t + 1)) * ((d - (2 * t + 1) : ℕ) : ℝ) *
            (((d - (2 * t + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) =
        (2 / d) * ∑ t ∈ range (M + 1), A t * sin ((2 * (t : ℝ) + 1) * δ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htM : t ≤ M := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [hqs_odd (2 * t + 1) ⟨t, rfl⟩ (by omega) (by omega)]
      simp only [A, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hsum_eq]
    refine mul_nonneg (by positivity) (sum_antitone_sin_odd_nonneg hδ0 hδ1 ?_ ?_)
    · simp only [A]
      refine div_nonneg ?_ (le_of_lt (sin_pos_of_pos_of_lt_pi (by positivity) ?_))
      · have hgeR : (j : ℝ) ≤ ((d - (2 * M + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j ≤ d - (2 * M + 1))
        exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      · have hlt : ((2 * M + 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 * M + 1 < d)
        rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
    · intro t ht
      simp only [A]
      have hlt1 : 2 * t + 1 < 2 * (t + 1) + 1 := by omega
      have hlt2 : 2 * (t + 1) + 1 < d := by omega
      have hsin1 : 0 < sin (((2 * t + 1 : ℕ) : ℝ) * π / (2 * d)) := by
        refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have : ((2 * t + 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 * t + 1 < d)
        rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
      have hsin_le : sin (((2 * t + 1 : ℕ) : ℝ) * π / (2 * d)) ≤
          sin (((2 * (t + 1) + 1 : ℕ) : ℝ) * π / (2 * d)) := by
        refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
        · linarith [pi_pos, show (0 : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) * π / (2 * d) by positivity]
        · have : ((2 * (t + 1) + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlt2.le
          rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt1.le) pi_pos.le) (by positivity)
      have h1R : (j : ℝ) ≤ ((d - (2 * (t + 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j ≤ d - (2 * (t + 1) + 1))
      have h2R : ((d - (2 * (t + 1) + 1) : ℕ) : ℝ) ≤ ((d - (2 * t + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d - (2 * (t + 1) + 1) ≤ d - (2 * t + 1))
      have hnum_le : ((d - (2 * (t + 1) + 1) : ℕ) : ℝ) *
            (((d - (2 * (t + 1) + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) ≤
          ((d - (2 * t + 1) : ℕ) : ℝ) * (((d - (2 * t + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) :=
        mul_le_mul h2R (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
          (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (Nat.cast_nonneg _)
      have hnum_nonneg : 0 ≤ ((d - (2 * (t + 1) + 1) : ℕ) : ℝ) *
          (((d - (2 * (t + 1) + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      exact (div_le_div_of_nonneg_left hnum_nonneg hsin1 hsin_le).trans
        (div_le_div_of_nonneg_right hnum_le hsin1.le)

/-- **Step 5**: For `d ≥ 1`, `m ≥ 2`, `s ≤ d + 1`, and `|x| ≤ 1`,
`|(derivative^[m] (qsPoly d s)).eval x| ≤ (derivative^[m] (Chebyshev.T ℝ d)).eval 1`. -/
private theorem abs_eval_iterate_derivative_qsPoly_le {d m s : ℕ}
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hs : s ≤ d + 1) {x : ℝ} (hx : |x| ≤ 1) :
    |(derivative^[m] (qsPoly d s)).eval x| ≤ (derivative^[m] (Chebyshev.T ℝ d)).eval 1 := by
  by_cases hd1 : d = 1
  · subst hd1
    have hq0 : derivative^[m] (qsPoly 1 s) = 0 :=
      iterate_derivative_eq_zero ((qsPoly_natDegree_le 1 s).trans_lt (by omega))
    have hT0 : derivative^[m] (Chebyshev.T ℝ 1) = 0 :=
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T]; omega)
    rw [hq0, Nat.cast_one, hT0]; simp
  have hd2 : 2 ≤ d := by omega
  have huniq : ∀ p q : ℝ[X], p.natDegree ≤ d → q.natDegree ≤ d →
      (∀ k ≤ d, p.eval (cos (k * π / d)) = q.eval (cos (k * π / d))) → p = q := by
    intro p q hp hq heq
    by_contra hne
    have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (p - q).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hp hq)
    let u : Fin (d + 1) → ℝ := fun j => cos (((d - (j : ℕ) : ℕ) : ℝ) * π / d)
    have hu_strict : StrictMono u := strictMono_chebyshevNodes hd
    have hroots : ∀ j : Fin (d + 1), (p - q).eval (u j) = 0 := fun j => by
      rw [eval_sub, heq (d - (j : ℕ)) (Nat.sub_le d j), sub_self]
    have hcontra := le_natDegree_of_strictMono_roots hsub_ne hu_strict hroots
    omega
  by_cases hs0 : s = 0
  · subst hs0
    have hqT : qsPoly d 0 = - Chebyshev.T ℝ d := by
      refine huniq _ _ (qsPoly_natDegree_le d 0)
        (by rw [natDegree_neg, Chebyshev.natDegree_T, Int.natAbs_natCast]) fun k hk => ?_
      rw [qsPoly_eval_cos hd hk, eval_neg,
        Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega : d ≠ 0), Int.cast_negOnePow_natCast]
      simp [stepSign]
    rw [hqT, iterate_derivative_neg, eval_neg, abs_neg]
    exact Chebyshev.abs_iterate_derivative_T_real_le d m hx
  by_cases hsd1 : s = d + 1
  · subst hsd1
    have hqT : qsPoly d (d + 1) = Chebyshev.T ℝ d := by
      refine huniq _ _ (qsPoly_natDegree_le d (d + 1))
        (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]) fun k hk => ?_
      rw [qsPoly_eval_cos hd hk,
        Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega : d ≠ 0), Int.cast_negOnePow_natCast]
      simp [stepSign, Nat.lt_succ_of_le hk]
    rw [hqT]
    exact Chebyshev.abs_iterate_derivative_T_real_le d m hx
  suffices hwlog : ∀ s' : ℕ, 1 ≤ s' → s' ≤ d → d + 1 ≤ 2 * s' →
      ∀ y : ℝ, |y| ≤ 1 →
        |(derivative^[m] (qsPoly d s')).eval y| ≤ (derivative^[m] (Chebyshev.T ℝ d)).eval 1 by
    rcases le_or_gt (d + 1) (2 * s) with hge | hlt
    · exact hwlog s (by omega) (by omega) hge x hx
    · have hsymm : qsPoly d s = C ((-1 : ℝ) ^ (d + 1)) * (qsPoly d (d + 1 - s)).comp (-X) := by
        refine huniq _ _ (qsPoly_natDegree_le d s) ?_ fun k hk => ?_
        · refine (natDegree_C_mul_le _ _).trans ?_
          rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
          exact qsPoly_natDegree_le d (d + 1 - s)
        · rw [qsPoly_eval_cos hd hk, eval_mul, eval_C, eval_comp, eval_neg, eval_X]
          have hcos_neg : - cos ((k : ℝ) * π / d) = cos (((d - k : ℕ) : ℝ) * π / d) := by
            have hdR : (0 : ℝ) < d := by exact_mod_cast hd
            rw [Nat.cast_sub hk, show ((d : ℝ) - k) * π / d = π - (k : ℝ) * π / d by
              field_simp [hdR.ne'], Real.cos_pi_sub]
          rw [hcos_neg, qsPoly_eval_cos hd (Nat.sub_le d k)]
          unfold stepSign
          have hpow : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d - k) = -((-1 : ℝ) ^ k) := by
            have h2 : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k = -1 := by
              rw [← pow_add, ← pow_add, show d + 1 + (d - k) + k = 2 * d + 1 by omega,
                pow_succ, pow_mul, neg_one_sq, one_pow]; ring
            calc (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d - k)
                = (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
                  rw [neg_one_pow_mul_self, mul_one]
              _ = ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
              _ = -((-1 : ℝ) ^ k) := by rw [h2]; ring
          have hiff : d - k < d + 1 - s ↔ ¬ k < s := by omega
          by_cases hks : k < s
          · simp only [hks, mt hiff.mp (not_not.mpr hks), ↓reduceIte]; linarith
          · simp only [hks, hiff.mpr hks, ↓reduceIte]; linarith
      have hderiv_comp : ∀ (k : ℕ) (p : ℝ[X]),
          derivative^[k] (p.comp (-X)) = C ((-1 : ℝ) ^ k) * (derivative^[k] p).comp (-X) := by
        intro k p
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp, derivative_neg,
            derivative_X, Function.iterate_succ_apply',
            show (-1 : ℝ[X]) = C (-1 : ℝ) by simp, ← mul_assoc, ← C_mul, ← pow_succ]
      rw [hsymm, iterate_derivative_C_mul, hderiv_comp, eval_mul, eval_C, eval_mul, eval_C,
        eval_comp, eval_neg, eval_X, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
        one_pow, one_pow, one_mul, one_mul]
      exact hwlog (d + 1 - s) (by omega) (by omega) (by omega) (-x) (by simpa using hx)
  intro s' hs1 hsd h2s y hy
  let b₂ : ℕ → ℝ := fun j => halfWeight j *
    ∑ r ∈ (Finset.Ico (j + 2) (d + 1)).filter (fun r => r % 2 = j % 2),
      qsCoeff d s' r * (r : ℝ) * ((r : ℝ) ^ 2 - (j : ℝ) ^ 2)
  have hQ2 : derivative^[2] (qsPoly d s') = ∑ j ∈ range (d - 1), C (b₂ j) * Chebyshev.T ℝ j := by
    rw [qsPoly, iterate_derivative_sum]
    have hterm : ∀ r ∈ range (d + 1),
        derivative^[2] (C (qsCoeff d s' r) * Chebyshev.T ℝ r) =
          ∑ j ∈ (range (r - 1)).filter (fun j => j % 2 = r % 2),
            C (qsCoeff d s' r * (halfWeight j * (r : ℝ) * ((r : ℝ) ^ 2 - (j : ℝ) ^ 2))) *
              Chebyshev.T ℝ j := fun r _ => by
      rw [iterate_derivative_C_mul, chebyshev_T_second_deriv_eq_sum r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [← mul_assoc, ← C_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma']
    have hswap : ∑ p ∈ (range (d + 1)).sigma
            (fun r => (range (r - 1)).filter (fun j => j % 2 = r % 2)),
          C (qsCoeff d s' p.1 * (halfWeight p.2 * (p.1 : ℝ) * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))) *
            Chebyshev.T ℝ p.2 =
        ∑ p ∈ (range (d - 1)).sigma
            (fun j => (Finset.Ico (j + 2) (d + 1)).filter (fun r => r % 2 = j % 2)),
          C (qsCoeff d s' p.2 * (halfWeight p.1 * (p.2 : ℝ) * ((p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 2))) *
            Chebyshev.T ℝ p.1 := by
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun ⟨r, j⟩ hp => by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hp ⊢
          omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
        (fun ⟨j, r⟩ hp => by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hp
          exact ⟨⟨r, j⟩, by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]; omega, rfl⟩)
        (fun _ _ => rfl)
    rw [hswap, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b₂, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by simp only [← mul_assoc, ← C_mul]; congr 2; ring
  have hQm : derivative^[m] (qsPoly d s') =
      ∑ j ∈ range (d - 1), C (b₂ j) * derivative^[m - 2] (Chebyshev.T ℝ j) := by
    rw [show m = (m - 2) + 2 from (Nat.sub_add_cancel hm).symm, Function.iterate_add_apply, hQ2,
      iterate_derivative_sum]
    exact Finset.sum_congr rfl fun j _ => iterate_derivative_C_mul _ _ _
  have hb₂_nonneg : ∀ j ∈ range (d - 1), 0 ≤ b₂ j := fun j hj =>
    qsPoly_second_deriv_chebyshev_coeff_nonneg hd2 hs1 hsd h2s (by have := mem_range.mp hj; omega)
  have hle_one :
      |(derivative^[m] (qsPoly d s')).eval y| ≤ (derivative^[m] (qsPoly d s')).eval 1 := by
    rw [hQm, eval_finsetSum, eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    simp only [eval_mul, eval_C, abs_mul, abs_of_nonneg (hb₂_nonneg j hj)]
    exact mul_le_mul_of_nonneg_left
      (Chebyshev.abs_iterate_derivative_T_real_le j (m - 2) hy) (hb₂_nonneg j hj)
  have hbound_one : |(derivative^[m] (qsPoly d s')).eval 1| ≤
      (derivative^[m] (Chebyshev.T ℝ d)).eval 1 :=
    vaMarkov_endpoint_one hd (qsPoly_natDegree_le d s') fun k hk => by
      rw [qsPoly_eval_cos hd hk]; unfold stepSign; split_ifs <;> simp
  exact hle_one.trans ((le_abs_self _).trans hbound_one)

/-! ### V. A. Markov Higher-Derivative Inequality -/

/-- **V. A. Markov / Duffin–Schaeffer inequality on `[-1, 1]`**:
If `p : ℝ[X]` has degree at most `d` and `|p(y)| ≤ M` on `[-1, 1]`, then for every `m : ℕ`
and `x ∈ [-1, 1]`, `|(derivative^[m] p).eval x| ≤ M * (derivative^[m] (Chebyshev.T ℝ d)).eval 1`. -/
theorem vaMarkov_unit {d m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(derivative^[m] p).eval x| ≤ M * (derivative^[m] (Chebyshev.T ℝ d)).eval 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simpa using hM x hx
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp0 : derivative^[m] p = 0 := iterate_derivative_eq_zero (hp.trans_lt hm1)
    have hT0 : derivative^[m] (Chebyshev.T ℝ 0) = 0 :=
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T]; omega)
    rw [hp0, Nat.cast_zero, hT0]; simp
  by_cases hmd : d < m
  · have hp0 : derivative^[m] p = 0 := iterate_derivative_eq_zero (hp.trans_lt hmd)
    have hT0 : derivative^[m] (Chebyshev.T ℝ d) = 0 :=
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hmd)
    rw [hp0, hT0]; simp
  push Not at hmd
  by_cases hm_one : m = 1
  · subst hm_one
    have h1 := Polynomial.abs_eval_derivative_le_sq_mul hp hM hx
    simpa [Chebyshev.derivative_T_eval_one, mul_comm] using h1
  have hm2 : 2 ≤ m := by omega
  let u : Fin (d + 1) → ℝ := fun k => cos (((d - (k : ℕ) : ℕ) : ℝ) * π / d)
  have hu_strict : StrictMono u := strictMono_chebyshevNodes hd
  let ω : Fin (d + 1) → ℝ[X] := fun k => ∏ j ∈ Finset.univ.erase k, (X - C (u j))
  let ℓ : Fin (d + 1) → ℝ[X] := fun k => C ((ω k).eval (u k))⁻¹ * ω k
  have hω_eval_ne : ∀ k : Fin (d + 1), (ω k).eval (u k) ≠ 0 := fun k => by
    rw [show ω k = ∏ j ∈ Finset.univ.erase k, (X - C (u j)) from rfl, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hu_strict.injective heq.symm)
  have hω_sign : ∀ k : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - (k : ℕ)) * (ω k).eval (u k) := by
    intro k
    rw [show ω k = ∏ j ∈ Finset.univ.erase k, (X - C (u j)) from rfl, eval_prod]
    have hcard : ((Finset.univ.erase k).filter fun j : Fin (d + 1) => (k : ℕ) < (j : ℕ)).card =
        d - (k : ℕ) := by
      have hbi : ((Finset.univ.erase k).filter fun j : Fin (d + 1) => (k : ℕ) < (j : ℕ)) =
          (Finset.Ico ((k : ℕ) + 1) (d + 1)).attach.image
            fun j => ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun ⟨_, hj⟩ => ⟨j.1, ⟨hj, j.2⟩, by ext; rfl⟩,
          fun ⟨a, ⟨ha1, _⟩, h⟩ =>
            ⟨fun heq => by rw [← h] at heq; have := congrArg Fin.val heq; dsimp at this; omega,
             h ▸ ha1⟩⟩
      rw [hbi, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
      · omega
      · intro a b hab; ext; exact congrArg Fin.val hab
    rw [← hcard, ← Finset.prod_const (-1 : ℝ)]
    have hsp := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase k)
      (fun j : Fin (d + 1) => (k : ℕ) < (j : ℕ)) (fun j => (X - C (u j)).eval (u k))).symm
    rw [hsp, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_pos (Finset.prod_pos fun j hj => ?_) (Finset.prod_pos fun j hj => ?_)
    · simp only [eval_sub, eval_X, eval_C]; linarith [hu_strict (Finset.mem_filter.mp hj).2]
    · simp only [eval_sub, eval_X, eval_C]
      have hm := Finset.mem_filter.mp hj
      have hne : j ≠ k := (Finset.mem_erase.mp hm.1).1
      have hlt : (j : ℕ) < (k : ℕ) := lt_of_le_of_ne (not_lt.mp hm.2) (fun h => hne (Fin.ext h))
      linarith [hu_strict hlt]
  have hlagrange : ∀ q : ℝ[X], q.natDegree ≤ d →
      q = ∑ k : Fin (d + 1), C (q.eval (u k)) * ℓ k := by
    intro q hq
    set R : ℝ[X] := ∑ k : Fin (d + 1), C (q.eval (u k)) * ℓ k
    have hRdeg : R.natDegree ≤ d := by
      refine natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
      refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
      calc ∑ j ∈ Finset.univ.erase k, (X - C (u j)).natDegree
          = ∑ _ ∈ Finset.univ.erase k, 1 := Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _
        _ = d := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
    by_contra hne
    have hroots : ∀ j : Fin (d + 1), (q - R).eval (u j) = 0 := fun j => by
      rw [eval_sub, show R = ∑ k : Fin (d + 1), C (q.eval (u k)) * ℓ k from rfl, eval_finsetSum,
        Finset.sum_eq_single j]
      · simp only [ℓ, eval_mul, eval_C]
        rw [inv_mul_cancel₀ (hω_eval_ne j), mul_one, sub_self]
      · intro k _ hkj
        simp only [ℓ, eval_mul, eval_C]
        have h0 : (ω k).eval (u j) = 0 := by
          rw [show ω k = ∏ i ∈ Finset.univ.erase k, (X - C (u i)) from rfl, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ _⟩) (by simp)
        rw [h0, mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsub_deg : (q - R).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hq hRdeg)
    have hcontra := le_natDegree_of_strictMono_roots (sub_ne_zero.mpr hne) hu_strict hroots
    omega
  have hp_deriv : (derivative^[m] p).eval x =
      ∑ k : Fin (d + 1), p.eval (u k) * (derivative^[m] (ℓ k)).eval x := by
    conv_lhs => rw [hlagrange p hp]
    rw [iterate_derivative_sum, eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by rw [iterate_derivative_C_mul, eval_mul, eval_C]
  have hle_sum : |(derivative^[m] p).eval x| ≤
      M * ∑ k : Fin (d + 1), |(derivative^[m] (ℓ k)).eval x| := by
    rw [hp_deriv, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM (u k) ⟨neg_one_le_cos _, cos_le_one _⟩) (abs_nonneg _)
  obtain ⟨s, σ, hs_le, hσ_pm, hsign⟩ := exists_one_sign_change_nodal_erase hm1 hmd hu_strict x
  set s' : ℕ := d + 1 - s
  have hsum_eq_qs : ∑ k : Fin (d + 1), |(derivative^[m] (ℓ k)).eval x| =
      |(derivative^[m] (qsPoly d s')).eval x| := by
    have hqs_deriv : (derivative^[m] (qsPoly d s')).eval x =
        ∑ k : Fin (d + 1), (qsPoly d s').eval (u k) * (derivative^[m] (ℓ k)).eval x := by
      conv_lhs => rw [hlagrange (qsPoly d s') (qsPoly_natDegree_le d s')]
      rw [iterate_derivative_sum, eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ => by rw [iterate_derivative_C_mul, eval_mul, eval_C]
    have hterm_eq : ∀ k : Fin (d + 1),
        |(derivative^[m] (ℓ k)).eval x| =
          (-σ) * ((qsPoly d s').eval (u k) * (derivative^[m] (ℓ k)).eval x) := by
      intro k
      have hqs_uk : (qsPoly d s').eval (u k) =
          if (k : ℕ) < s then -((-1 : ℝ) ^ (d - (k : ℕ))) else (-1 : ℝ) ^ (d - (k : ℕ)) := by
        rw [qsPoly_eval_cos hd (Nat.sub_le d k)]
        unfold stepSign
        have hiff : d - (k : ℕ) < s' ↔ ¬ (k : ℕ) < s := by simp only [s']; omega
        by_cases hks : (k : ℕ) < s
        · simp only [hks, mt hiff.mp (not_not.mpr hks), ↓reduceIte]
        · simp only [hks, hiff.mpr hks, ↓reduceIte]
      have hℓ_eval : (derivative^[m] (ℓ k)).eval x =
          ((ω k).eval (u k))⁻¹ * (derivative^[m] (ω k)).eval x := by
        simp [ℓ, iterate_derivative_C_mul]
      have hω_abs : |(ω k).eval (u k)| = (-1 : ℝ) ^ (d - (k : ℕ)) * (ω k).eval (u k) := by
        have h1 : |(-1 : ℝ) ^ (d - (k : ℕ)) * (ω k).eval (u k)| = |(ω k).eval (u k)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [← h1, abs_of_pos (hω_sign k)]
      have hinv_eq : (-1 : ℝ) ^ (d - (k : ℕ)) * ((ω k).eval (u k))⁻¹ = |(ω k).eval (u k)|⁻¹ := by
        rw [hω_abs]
        have hne1 : (-1 : ℝ) ^ (d - (k : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hsq : ((-1 : ℝ) ^ (d - (k : ℕ))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        field_simp [hne1, hω_eval_ne k]
        exact hsq
      have hσ_abs : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> simp
      have hsk := hsign k
      rw [hℓ_eval, hqs_uk, abs_mul, abs_inv]
      by_cases hks : (k : ℕ) < s
      · simp only [hks, ↓reduceIte] at hsk ⊢
        have habs_ω : |(derivative^[m] (ω k)).eval x| = σ * (derivative^[m] (ω k)).eval x := by
          rw [← one_mul |(derivative^[m] (ω k)).eval x|, ← hσ_abs, ← abs_mul, abs_of_nonneg hsk]
        rw [habs_ω, ← hinv_eq]; ring
      · simp only [hks, ↓reduceIte] at hsk ⊢
        have habs_ω : |(derivative^[m] (ω k)).eval x| = -(σ * (derivative^[m] (ω k)).eval x) := by
          rw [← one_mul |(derivative^[m] (ω k)).eval x|, ← hσ_abs, ← abs_mul, abs_of_nonpos hsk]
        rw [habs_ω, ← hinv_eq]; ring
    have hsum_raw : ∑ k : Fin (d + 1), |(derivative^[m] (ℓ k)).eval x| =
        (-σ) * (derivative^[m] (qsPoly d s')).eval x := by
      rw [hqs_deriv, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hterm_eq k
    have hnonneg : 0 ≤ (-σ) * (derivative^[m] (qsPoly d s')).eval x := by
      rw [← hsum_raw]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hsum_raw, ← abs_of_nonneg hnonneg, abs_mul, abs_neg]
    rcases hσ_pm with rfl | rfl <;> simp
  rw [hsum_eq_qs] at hle_sum
  exact hle_sum.trans (mul_le_mul_of_nonneg_left
    (abs_eval_iterate_derivative_qsPoly_le hd hm2 (by omega) (abs_le.mpr hx)) hM0)

/-- V. A. Markov higher-derivative inequality on `[0, N]`: if `p : ℝ[X]` has degree at most
`d` and `|p(x)| ≤ r₀` for all
`x ∈ [0, N]` (with `N > 0`, `r₀ ≥ 0`), then for every `m : ℕ` and `x ∈ [0, N]`:
`|(derivative^[m] p).eval x| ≤ r₀ * (2 / N) ^ m * (derivative^[m] (Chebyshev.T ℝ d)).eval 1`. -/
theorem vaMarkov_theorem {d m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {N r₀ : ℝ}
    (hN : 0 < N) (hr0 : 0 ≤ r₀) (hr : ∀ y ∈ Icc (0 : ℝ) N, |p.eval y| ≤ r₀)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) N) :
    |(derivative^[m] p).eval x| ≤
      r₀ * (2 / N) ^ m * (derivative^[m] (Chebyshev.T ℝ d)).eval 1 := by
  set L : ℝ[X] := C (N / 2) * X + C (N / 2)
  set q : ℝ[X] := p.comp L
  have hL_eval : ∀ t : ℝ, L.eval t = N / 2 * (t + 1) := fun t => by simp [L]; ring
  have hq_deg : q.natDegree ≤ d :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)).trans (by omega)
  have hq_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |q.eval t| ≤ r₀ := fun t ht => by
    rw [show q.eval t = p.eval (L.eval t) from eval_comp, hL_eval]
    exact hr _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  set t : ℝ := 2 * x / N - 1
  have ht : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨by have : 0 ≤ 2 * x / N := div_nonneg (by linarith [hx.1]) hN.le; linarith,
     by have : 2 * x / N ≤ 2 := (div_le_iff₀ hN).mpr (by linarith [hx.2]); linarith⟩
  have hLt : L.eval t = x := by rw [hL_eval]; simp only [t]; field_simp [hN.ne']; ring
  have hderiv_comp : ∀ k : ℕ,
      derivative^[k] (p.comp L) = C ((N / 2) ^ k) * (derivative^[k] p).comp L := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
        show derivative L = C (N / 2) by simp [L], Function.iterate_succ_apply', ← mul_assoc,
        ← C_mul, ← pow_succ]
  have hunit := vaMarkov_unit (m := m) hq_deg hr0 hq_bd ht
  rw [show q = p.comp L from rfl, hderiv_comp m, eval_mul, eval_C, eval_comp, hLt, abs_mul,
    abs_of_pos (by positivity : 0 < (N / 2) ^ m)] at hunit
  calc |(derivative^[m] p).eval x|
      = ((N / 2) ^ m)⁻¹ * ((N / 2) ^ m * |(derivative^[m] p).eval x|) := by field_simp [hN.ne']
    _ ≤ ((N / 2) ^ m)⁻¹ * (r₀ * (derivative^[m] (Chebyshev.T ℝ d)).eval 1) :=
        mul_le_mul_of_nonneg_left hunit (by positivity)
    _ = r₀ * (2 / N) ^ m * (derivative^[m] (Chebyshev.T ℝ d)).eval 1 := by
        rw [show ((N / 2) ^ m)⁻¹ = (2 / N) ^ m by rw [← inv_pow, inv_div]]; ring

/-- Elementary upper bound `(derivative^[m] (Chebyshev.T ℝ d)).eval 1 ≤ (d : ℝ) ^ (2 * m)`. -/
theorem iterate_derivative_T_eval_one_le_pow (d m : ℕ) :
    (derivative^[m] (Chebyshev.T ℝ d)).eval 1 ≤ (d : ℝ) ^ (2 * m) := by
  by_cases hmd : d < m
  · have h0 : derivative^[m] (Chebyshev.T ℝ d) = 0 :=
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hmd)
    rw [h0, eval_zero]; positivity
  push Not at hmd
  rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
  have hden : (1 : ℝ) ≤ (∏ l ∈ range m, (2 * l + 1) : ℕ) := by
    exact_mod_cast Finset.one_le_prod (fun l _ => (by omega : 1 ≤ 2 * l + 1))
  have hnum_nonneg : 0 ≤ ∏ l ∈ range m, (((d : ℤ) ^ 2 - (l : ℤ) ^ 2 : ℤ) : ℝ) := by
    refine Finset.prod_nonneg fun l hl => ?_
    have hldR : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (mem_range.mp hl) hmd).le
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hnum_le : ∀ k ≤ d,
      ∏ l ∈ range k, (((d : ℤ) ^ 2 - (l : ℤ) ^ 2 : ℤ) : ℝ) ≤ (d : ℝ) ^ (2 * k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have hkl : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : k ≤ d)
      exact mul_le_mul (ih (by omega)) (by push_cast; nlinarith [sq_nonneg (k : ℝ)])
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  rw [show ((∏ l ∈ range m, ((d : ℤ) ^ 2 - (l : ℤ) ^ 2) : ℤ) : ℝ) =
      ∏ l ∈ range m, (((d : ℤ) ^ 2 - (l : ℤ) ^ 2 : ℤ) : ℝ) by push_cast; rfl]
  exact (div_le_self hnum_nonneg hden).trans (hnum_le m hmd)

/-! ### Polynomial Degree Lower Bound on Integer Grids -/

/-- Power-form polynomial degree lower bound: let `p : ℝ[X]` have degree at most `d`,
satisfy `p(i) ∈ [0, 1]` for every integer `0 ≤ i ≤ N`, `p(i) = 0` for `0 ≤ i < K`, and
`p(K) ≥ δ ≥ 0` (with `1 ≤ K ≤ N`). Then `δ ≤ (4 * d ^ 2 / N) ^ K`. -/
theorem eval_K_le_pow_of_roots_nat {d K N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hK : 1 ≤ K) (hKN : K ≤ N) {δ : ℝ} (_hδ0 : 0 ≤ δ)
    (hbd : ∀ i : ℕ, i ≤ N → p.eval (i : ℝ) ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ i < K, p.eval (i : ℝ) = 0)
    (hKval : δ ≤ p.eval (K : ℝ)) :
    δ ≤ (4 * (d : ℝ) ^ 2 / (N : ℝ)) ^ K := by
  have hNpos : 0 < N := lt_of_lt_of_le (by omega) hKN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hδ1 : δ ≤ 1 := hKval.trans (hbd K hKN).2
  by_cases hbig : (N : ℝ) ≤ 2 * (d : ℝ) ^ 2
  · have hge1 : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 2 / (N : ℝ) := by rw [one_le_div hNR]; nlinarith
    exact hδ1.trans (one_le_pow₀ hge1)
  push Not at hbig
  have hEZ : ∀ x ∈ Icc (0 : ℝ) N, |p.eval x| ≤ 2 := fun x hx => by
    have h1 := Polynomial.sub_mul_abs_eval_le_of_forall_nat hp hNpos (B := 1)
      (fun k hk => abs_le.mpr ⟨by linarith [(hbd k hk).1], (hbd k hk).2⟩) hx
    nlinarith [abs_nonneg (p.eval x)]
  obtain ⟨x, hx, hxval⟩ := exists_iterate_derivative_ge_of_roots_nat hK h0 hKval
  have hxIcc : x ∈ Icc (0 : ℝ) N := ⟨hx.1.le, hx.2.le.trans (by exact_mod_cast hKN)⟩
  have hVM := vaMarkov_theorem (m := K) hp hNR (by norm_num) hEZ hxIcc
  have hT := iterate_derivative_T_eval_one_le_pow d K
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK
  calc δ ≤ (derivative^[K] p).eval x := hxval
    _ ≤ |(derivative^[K] p).eval x| := le_abs_self _
    _ ≤ 2 * (2 / (N : ℝ)) ^ K * (derivative^[K] (Chebyshev.T ℝ d)).eval 1 := hVM
    _ ≤ 2 * (2 / (N : ℝ)) ^ K * (d : ℝ) ^ (2 * K) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (2 : ℝ) ^ K * (2 / (N : ℝ)) ^ K * (d : ℝ) ^ (2 * K) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by positivity)
    _ = (4 * (d : ℝ) ^ 2 / (N : ℝ)) ^ K := by rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring

/-- Square-root form of the polynomial degree lower bound on integer grids:
Under the hypotheses of `eval_K_le_pow_of_roots_nat` with `δ > 0`,
`(1 / 2) * √(N * δ ^ (1 / (K : ℝ))) ≤ d`. -/
theorem degree_lb_of_small_eval_on_nat {d K N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hK : 1 ≤ K) (hKN : K ≤ N) {δ : ℝ} (hδ0 : 0 < δ)
    (hbd : ∀ i : ℕ, i ≤ N → p.eval (i : ℝ) ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ i < K, p.eval (i : ℝ) = 0) (hKval : δ ≤ p.eval (K : ℝ)) :
    (1 / 2 : ℝ) * √((N : ℝ) * δ ^ (1 / (K : ℝ))) ≤ (d : ℝ) := by
  have hpow := eval_K_le_pow_of_roots_nat hp hK hKN hδ0.le hbd h0 hKval
  have hKR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hrpow : δ ^ (1 / (K : ℝ)) ≤ 4 * (d : ℝ) ^ 2 / (N : ℝ) := by
    have h1 := Real.rpow_le_rpow hδ0.le hpow (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 / N),
      mul_one_div_cancel hKR.ne', Real.rpow_one] at h1
  have hmul : (N : ℝ) * δ ^ (1 / (K : ℝ)) ≤ (2 * (d : ℝ)) ^ 2 := by
    have := (le_div_iff₀ hNpos).mp hrpow; nlinarith
  have hsqrt : √((N : ℝ) * δ ^ (1 / (K : ℝ))) ≤ 2 * (d : ℝ) :=
    (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
  linarith

end CslibFrontier.Foundations.Analysis
