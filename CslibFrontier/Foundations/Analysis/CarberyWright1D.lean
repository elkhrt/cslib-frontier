module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-Dimensional Log-Concave Polynomial Anti-Concentration

Proves the one-dimensional Carbery–Wright anti-concentration inequality for bounded measurable
compactly supported log-concave probability densities and real univariate polynomials of degree at
most `d`, via Lagrange interpolation on `d + 1` quantile nodes and exponential tail integration on
superlevel blocks.

## Main results

* `CslibFrontier.Analysis.carberyWright_one_dim`: for any bounded measurable log-concave
  probability density `h` supported on `[-R, R]`, any polynomial `p : ℝ[X]` of degree at most
  `d ≥ 1`, and any `α > 0`,
  `(∫ t in {t | |p.eval t| ≤ α}, h t) * (∫ t, |p.eval t| * h t) ^ (1 / d)` is bounded by
  `500000 * d * α ^ (1 / d)`.
-/

public section

namespace CslibFrontier.Analysis

open Finset MeasureTheory Polynomial Set
open scoped BigOperators

section OneDimHelpers

/-! ### Elementary 1D Lagrange interpolation and exponential moment bounds -/

/-- For every `d : ℕ` and `T ≥ 0`, `∫ w in 0..T, w^d * exp(-w) ≤ d!`. -/
private theorem intervalIntegral_pow_mul_exp_neg_le_factorial (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ w in (0 : ℝ)..T, w ^ d * Real.exp (-w) ≤ (Nat.factorial d : ℝ) := by
  induction d with
  | zero =>
    have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x ↦ -Real.exp (-x)) (1 * Real.exp (-w)) w := by
      intro w _
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) w := (hasDerivAt_id w).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-w) * (-1)) w :=
        h1.exp
      convert h2.neg using 1
      ring
    have hint : IntervalIntegrable (fun w : ℝ ↦ 1 * Real.exp (-w)) volume 0 T :=
      (by fun_prop : Continuous fun w : ℝ ↦ 1 * Real.exp (-w)).intervalIntegrable 0 T
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [neg_zero, Real.exp_zero, sub_neg_eq_add]
    linarith [Real.exp_pos (-T)]
  | succ m ih =>
    have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ -(x ^ (m + 1) * Real.exp (-x)))
          (w ^ (m + 1) * Real.exp (-w) - ((m + 1 : ℕ) : ℝ) * (w ^ m * Real.exp (-w))) w := by
      intro w _
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * w ^ m) w :=
        hasDerivAt_pow (m + 1) w
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-w) * (-1)) w :=
        (hasDerivAt_id w).neg.exp
      convert (hp.mul he).neg using 1
      ring
    have hint : IntervalIntegrable
        (fun w : ℝ ↦ w ^ (m + 1) * Real.exp (-w) - ((m + 1 : ℕ) : ℝ) * (w ^ m * Real.exp (-w)))
        volume 0 T :=
      (by fun_prop : Continuous fun w : ℝ ↦
        w ^ (m + 1) * Real.exp (-w) - ((m +
          1 : ℕ) : ℝ) * (w ^ m * Real.exp (-w))).intervalIntegrable
        0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hcont1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (m + 1) * Real.exp (-w)) volume 0 T :=
      (by fun_prop : Continuous fun w : ℝ ↦ w ^ (m + 1) * Real.exp (-w)).intervalIntegrable 0 T
    have hcont2 : IntervalIntegrable
        (fun w : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (w ^ m * Real.exp (-w))) volume 0 T :=
      (by fun_prop : Continuous fun w : ℝ ↦
        ((m + 1 : ℕ) : ℝ) * (w ^ m * Real.exp (-w))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub hcont1 hcont2, intervalIntegral.integral_const_mul] at hftc
    have h0 : (0 : ℝ) ^ (m + 1) * Real.exp (-0) = 0 := by simp
    rw [h0, neg_zero, sub_zero] at hftc
    have hneg : -(T ^ (m + 1) * Real.exp (-T)) ≤ 0 := by
      have : 0 ≤ T ^ (m + 1) * Real.exp (-T) := mul_nonneg (pow_nonneg hT _) (Real.exp_pos _).le
      linarith
    have hstep : ∫ w in (0 : ℝ)..T, w ^ (m + 1) * Real.exp (-w) ≤
        ((m + 1 : ℕ) : ℝ) * ∫ w in (0 : ℝ)..T, w ^ m * Real.exp (-w) := by linarith
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

/-- Stirling-type elementary bound: `(d + 1)^d / d! ≤ (2 e)^d` for all `d ≥ 1`. -/
private theorem add_one_pow_div_factorial_le {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 1) ^ d / (Nat.factorial d : ℝ) ≤ (2 * Real.exp 1) ^ d := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos d)
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) d) (d + 1)
  have hterm : (d : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (d : ℝ) := by
    calc (d : ℝ) ^ d / (Nat.factorial d : ℝ)
        ≤ ∑ k ∈ Finset.range (d + 1), (d : ℝ) ^ k / (Nat.factorial k : ℝ) :=
          Finset.single_le_sum (f := fun k ↦ (d : ℝ) ^ k / (Nat.factorial k : ℝ))
            (fun k _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self d))
      _ ≤ Real.exp (d : ℝ) := hsum
  have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    linarith
  calc ((d : ℝ) + 1) ^ d / (Nat.factorial d : ℝ)
      ≤ (2 * (d : ℝ)) ^ d / (Nat.factorial d : ℝ) := by gcongr
    _ = 2 ^ d * ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) := by rw [mul_pow]; ring
    _ ≤ 2 ^ d * Real.exp (d : ℝ) := by gcongr
    _ = (2 * Real.exp 1) ^ d := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]

/-- Direct Lagrange interpolation identity for a real polynomial `p` of `natDegree ≤ d` at `d + 1`
distinct nodes `x : Fin (d + 1) → ℝ`. -/
private theorem eval_eq_lagrange_sum {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {x : Fin (d + 1) → ℝ} (hinj : Function.Injective x) (t : ℝ) :
    p.eval t = ∑ j : Fin (d + 1),
      p.eval (x j) * ∏ k ∈ Finset.univ.erase j, ((t - x k) / (x j - x k)) := by
  let L : ℝ[X] := ∑ j : Fin (d + 1),
    C (p.eval (x j)) * ∏ k ∈ Finset.univ.erase j, (C (x j - x k)⁻¹ * (X - C (x k)))
  have hL_eval : ∀ t : ℝ, L.eval t = ∑ j : Fin (d + 1),
      p.eval (x j) * ∏ k ∈ Finset.univ.erase j, ((t - x k) / (x j - x k)) := by
    intro t
    change evalRingHom t L = _
    simp only [L, map_sum, map_mul, map_prod, map_sub, coe_evalRingHom, eval_C, eval_X,
      div_eq_inv_mul]
  rw [← hL_eval t]
  suffices hEq : p = L by rw [hEq]
  have hL_deg : L.natDegree ≤ d := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun j _ ↦ ?_⟩
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have hcard : #(Finset.univ.erase j : Finset (Fin (d + 1))) = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    calc ∑ k ∈ Finset.univ.erase j, (C (x j - x k)⁻¹ * (X - C (x k))).natDegree
        ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact (natDegree_C_mul_le _ _).trans (by simp)
      _ = d := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have hdiff_deg : (p - L).natDegree ≤ d := (natDegree_sub_le p L).trans (max_le hp hL_deg)
  have hroots : ∀ i : Fin (d + 1), (p - L).IsRoot (x i) := by
    intro i
    rw [IsRoot.def, eval_sub, hL_eval, sub_eq_zero]
    rw [Finset.sum_eq_single i]
    · have hprod : ∏ k ∈ Finset.univ.erase i, ((x i - x k) / (x i - x k)) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hne : x i - x k ≠ 0 := sub_ne_zero.2 fun h ↦ (Finset.ne_of_mem_erase hk).symm (hinj h)
        exact div_self hne
      rw [hprod, mul_one]
    · intro j _ hji
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩
      have hzero : ∏ k ∈ Finset.univ.erase j, ((x i - x k) / (x j - x k)) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  by_contra hne
  have hsub_ne : p - L ≠ 0 := sub_ne_zero.2 hne
  have hcard_roots : #(Finset.univ.image x) ≤ (p - L).roots.toFinset.card := by
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, mem_roots hsub_ne]
    exact hroots i
  have himg_card : #(Finset.univ.image x) = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle_deg : (p - L).roots.toFinset.card ≤ (p - L).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' (p - L))
  omega

/-- Lagrange bound at separated nodes: if `p.natDegree ≤ d` (`d ≥ 1`), `x_j - x_i ≥ (j - i) * δ`
for `i < j` (`δ > 0`), `|p(x_j)| ≤ α`, and `|t - x_k| ≤ D` for all `k`, then
`|p(t)| ≤ α * (2 * D / δ)^d / d!`. -/
private theorem abs_eval_le_of_separated_nodes {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤
    d)
    {x : Fin (d + 1) → ℝ} {δ α D : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hD : 0 ≤ D)
    (hsep : ∀ i j : Fin (d + 1), i < j → ((j.val - i.val : ℕ) : ℝ) * δ ≤ x j - x i)
    (hval : ∀ i : Fin (d + 1), |p.eval (x i)| ≤ α)
    {t : ℝ} (hdist : ∀ k : Fin (d + 1), |t - x k| ≤ D) :
    |p.eval t| ≤ α * (2 * D / δ) ^ d / (Nat.factorial d : ℝ) := by
  have hinj : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := hsep i j hlt
      have hpos : (0 : ℝ) < ((j.val - i.val : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hlt)) hδ
      linarith
    · rfl
    · have h1 := hsep j i hgt
      have hpos : (0 : ℝ) < ((i.val - j.val : ℕ) : ℝ) * δ :=
        mul_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hgt)) hδ
      linarith
  rw [eval_eq_lagrange_sum hp hinj t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- Bound each denominator product `∏_{k ≠ j} |x j - x k| ≥ j! * (d - j)! * δ^d`.
  have hdenom : ∀ j : Fin (d + 1),
      (Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ) * δ ^ d ≤
        ∏ k ∈ Finset.univ.erase j, |x j - x k| := by
    intro j
    have hsplit : Finset.univ.erase j =
        (Finset.univ.filter fun k : Fin (d + 1) ↦ k < j) ∪
        (Finset.univ.filter fun k : Fin (d + 1) ↦ j < k) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin (d + 1) ↦ k < j)
        (Finset.univ.filter fun k : Fin (d + 1) ↦ j < k) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : (Nat.factorial j.val : ℝ) * δ ^ j.val ≤
        ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ k < j, |x j - x k| := by
      have hlb : ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ k < j,
            (((j.val - k.val : ℕ) : ℝ) * δ) ≤
          ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ k < j, |x j - x k| := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
        have hkj : k < j := (Finset.mem_filter.1 hk).2
        exact (hsep k j hkj).trans (le_abs_self _)
      refine le_trans ?_ hlb
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcardL : #(Finset.univ.filter fun k : Fin (d + 1) ↦ k < j) = j.val := by
        rw [← Finset.card_range j.val]
        refine Finset.card_bij (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_range.2 (Finset.mem_filter.1 hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
          fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.1 hm) j.isLt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩
      have hfacL : ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ k < j,
          ((j.val - k.val : ℕ) : ℝ) = (Nat.factorial j.val : ℝ) := by
        have hnat : ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ k < j, (j.val - k.val) =
            Nat.factorial j.val := by
          rw [← Finset.prod_range_add_one_eq_factorial]
          refine Finset.prod_bij (fun k _ ↦ j.val - k.val - 1)
            (fun k hk ↦ Finset.mem_range.2 (by have := (Finset.mem_filter.1 hk).2; omega))
            (fun a ha b hb h ↦ Fin.ext (by
              have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega))
            (fun m hm ↦ ⟨⟨j.val - 1 - m, by have := Finset.mem_range.1 hm; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, show j.val - 1 - m < j.val by
                have := Finset.mem_range.1 hm; omega⟩,
              by dsimp only; have := Finset.mem_range.1 hm; omega⟩)
            (fun k hk ↦ by have := (Finset.mem_filter.1 hk).2; omega)
        exact_mod_cast hnat
      rw [hcardL, hfacL]
    have hright : (Nat.factorial (d - j.val) : ℝ) * δ ^ (d - j.val) ≤
        ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ j < k, |x j - x k| := by
      have hlb : ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ j < k,
            (((k.val - j.val : ℕ) : ℝ) * δ) ≤
          ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ j < k, |x j - x k| := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
        rw [abs_sub_comm]
        exact (hsep j k (Finset.mem_filter.1 hk).2).trans (le_abs_self _)
      refine le_trans ?_ hlb
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcardR : #(Finset.univ.filter fun k : Fin (d + 1) ↦ j < k) = d - j.val := by
        rw [← Finset.card_range (d - j.val)]
        refine Finset.card_bij (fun k _ ↦ k.val - j.val - 1)
          (fun k hk ↦ Finset.mem_range.2 (by have := (Finset.mem_filter.1 hk).2; omega))
          (fun a ha b hb h ↦ Fin.ext (by
            have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega))
          fun m hm ↦ ⟨⟨j.val + 1 + m, by have := Finset.mem_range.1 hm; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, show j.val < j.val + 1 + m by omega⟩,
            by dsimp only; omega⟩
      have hfacR : ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ j < k,
          ((k.val - j.val : ℕ) : ℝ) = (Nat.factorial (d - j.val) : ℝ) := by
        have hnat : ∏ k ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ j < k, (k.val - j.val) =
            Nat.factorial (d - j.val) := by
          rw [← Finset.prod_range_add_one_eq_factorial]
          refine Finset.prod_bij (fun k _ ↦ k.val - j.val - 1)
            (fun k hk ↦ Finset.mem_range.2 (by have := (Finset.mem_filter.1 hk).2; omega))
            (fun a ha b hb h ↦ Fin.ext (by
              have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega))
            (fun m hm ↦ ⟨⟨j.val + 1 + m, by have := Finset.mem_range.1 hm; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, show j.val < j.val + 1 + m by omega⟩,
              by dsimp only; omega⟩)
            (fun k hk ↦ by have := (Finset.mem_filter.1 hk).2; omega)
        exact_mod_cast hnat
      rw [hcardR, hfacR]
    have hpow : δ ^ j.val * δ ^ (d - j.val) = δ ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.isLt)]
    have hmul := mul_le_mul hleft hright (by positivity) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    calc (Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ) * δ ^ d
        = ((Nat.factorial j.val : ℝ) * δ ^ j.val) *
            ((Nat.factorial (d - j.val) : ℝ) * δ ^ (d - j.val)) := by rw [← hpow]; ring
      _ ≤ _ := hmul
  have hterm : ∀ j : Fin (d + 1),
      |p.eval (x j) * ∏ k ∈ Finset.univ.erase j, ((t - x k) / (x j - x k))| ≤
        α * (D / δ) ^ d / (Nat.factorial d : ℝ) * (Nat.choose d j.val : ℝ) := by
    intro j
    rw [abs_mul, Finset.abs_prod]
    have hcard : #(Finset.univ.erase j : Finset (Fin (d + 1))) = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    have hprod_div : ∏ k ∈ Finset.univ.erase j, |(t - x k) / (x j - x k)| =
        (∏ k ∈ Finset.univ.erase j, |t - x k|) / (∏ k ∈ Finset.univ.erase j, |x j - x k|) := by
      simp_rw [abs_div]; rw [Finset.prod_div_distrib]
    rw [hprod_div]
    have hnum : ∏ k ∈ Finset.univ.erase j, |t - x k| ≤ D ^ d := by
      calc ∏ k ∈ Finset.univ.erase j, |t - x k|
          ≤ ∏ _k ∈ Finset.univ.erase j, D :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hdist k
        _ = D ^ d := by rw [Finset.prod_const, hcard]
    have hden_pos : 0 < (Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ) * δ ^ d := by
      positivity [Nat.factorial_pos j.val, Nat.factorial_pos (d - j.val)]
    have hdiv_le : (∏ k ∈ Finset.univ.erase j, |t - x k|) / (∏ k ∈ Finset.univ.erase j, |x j -
      x k|) ≤
        D ^ d / ((Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ) * δ ^ d) :=
      div_le_div₀ (by positivity) hnum hden_pos (hdenom j)
    have hchoose : (Nat.choose d j.val : ℝ) / (Nat.factorial d : ℝ) =
        1 / ((Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ)) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 j.isLt)
      have hcast : (Nat.choose d j.val : ℝ) * (Nat.factorial j.val : ℝ) *
          (Nat.factorial (d - j.val) : ℝ) = (Nat.factorial d : ℝ) := by exact_mod_cast h
      have h1 : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
      have h2 : (Nat.factorial j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h3 : (Nat.factorial (d - j.val) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      field_simp
      linarith
    have hrew : D ^ d / ((Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ) * δ ^ d) =
        (D / δ) ^ d / (Nat.factorial d : ℝ) * (Nat.choose d j.val : ℝ) := by
      rw [div_pow, show (D ^ d / δ ^ d) / (Nat.factorial d : ℝ) * (Nat.choose d j.val : ℝ) =
        (D ^ d / δ ^ d) * ((Nat.choose d j.val : ℝ) / (Nat.factorial d : ℝ)) by ring, hchoose]
      ring
    calc |p.eval (x j)| * ((∏ k ∈ Finset.univ.erase j, |t - x k|) /
            (∏ k ∈ Finset.univ.erase j, |x j - x k|))
        ≤ α * (D ^ d / ((Nat.factorial j.val : ℝ) * (Nat.factorial (d - j.val) : ℝ) * δ ^ d)) :=
          mul_le_mul (hval j) hdiv_le (div_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) hα
      _ = α * (D / δ) ^ d / (Nat.factorial d : ℝ) * (Nat.choose d j.val : ℝ) := by rw [hrew]; ring
  calc ∑ j : Fin (d + 1), |p.eval (x j) * ∏ k ∈ Finset.univ.erase j, ((t - x k) / (x j - x k))|
      ≤ ∑ j : Fin (d + 1), (α * (D / δ) ^ d / (Nat.factorial d : ℝ) * (Nat.choose d j.val : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = α * (D / δ) ^ d / (Nat.factorial d : ℝ) * ∑ j : Fin (d + 1), (Nat.choose d j.val : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = α * (D / δ) ^ d / (Nat.factorial d : ℝ) * (2 : ℝ) ^ d := by
        congr 1
        have hsum : ∑ j : Fin (d + 1), Nat.choose d j.val = 2 ^ d := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ Nat.choose d k) (d + 1), Nat.sum_range_choose]
        exact_mod_cast hsum
    _ = α * (2 * D / δ) ^ d / (Nat.factorial d : ℝ) := by
        rw [show 2 * D / δ = 2 * (D / δ) by ring, mul_pow]; ring

/-- Quantile extraction from a closed subset `E ⊆ [a, b]` of positive Lebesgue measure `L`:
there exist `d + 1` points `x : Fin (d + 1) → ℝ` in `E` with
`x j - x i ≥ (j - i) * (L / (d + 1))` for all `i < j`. -/
private theorem exists_separated_nodes_in_closed {a b : ℝ} (hab : a ≤ b) {E : Set ℝ}
    (hE_closed : IsClosed E) (hE_sub : E ⊆ Set.Icc a b)
    (hE_pos : 0 < (volume E).toReal) (d : ℕ) :
    ∃ x : Fin (d + 1) → ℝ,
      (∀ i, x i ∈ E) ∧
      (∀ i j : Fin (d + 1), i < j →
        ((j.val - i.val : ℕ) : ℝ) * ((volume E).toReal / ((d : ℝ) + 1)) ≤ x j - x i) := by
  let L : ℝ := (volume E).toReal
  have hE_fin : volume E ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top)
  let F : ℝ → ℝ := fun t ↦ (volume (E ∩ Set.Iic t)).toReal
  have hF_fin : ∀ t, volume (E ∩ Set.Iic t) ≠ ⊤ := fun t ↦
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hE_fin.lt_top)
  have hF_mono : Monotone F := fun s t hst ↦
    ENNReal.toReal_mono (hF_fin t)
      (measure_mono (Set.inter_subset_inter_right E (Set.Iic_subset_Iic.2 hst)))
  have hF_diff : ∀ s t, s ≤ t → F t - F s = (volume (E ∩ Set.Ioc s t)).toReal := by
    intro s t hst
    have hsplit : E ∩ Set.Iic t = (E ∩ Set.Iic s) ∪ (E ∩ Set.Ioc s t) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hyE, hyt⟩
        rcases le_or_gt y s with hys | hsy
        · exact Or.inl ⟨hyE, hys⟩
        · exact Or.inr ⟨hyE, hsy, hyt⟩
      · rintro (⟨hyE, hys⟩ | ⟨hyE, _, hyt⟩)
        · exact ⟨hyE, hys.trans hst⟩
        · exact ⟨hyE, hyt⟩
    have hdisj : Disjoint (E ∩ Set.Iic s) (E ∩ Set.Ioc s t) := by
      rw [Set.disjoint_left]
      intro y h1 h2
      exact not_lt_of_ge h1.2 h2.2.1
    have hmeas : MeasurableSet (E ∩ Set.Ioc s t) := hE_closed.measurableSet.inter measurableSet_Ioc
    have hadd := measure_union (μ := volume) hdisj hmeas
    rw [← hsplit] at hadd
    have hfin1 := hF_fin s
    have hfin2 : volume (E ∩ Set.Ioc s t) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hE_fin.lt_top)
    have htoReal : F t = F s + (volume (E ∩ Set.Ioc s t)).toReal := by
      dsimp [F]; rw [hadd, ENNReal.toReal_add hfin1 hfin2]
    linarith
  have hF_lip : ∀ s t, s ≤ t → F t - F s ≤ t - s := by
    intro s t hst
    rw [hF_diff s t hst]
    have hle : volume (E ∩ Set.Ioc s t) ≤ volume (Set.Ioc s t) :=
      measure_mono Set.inter_subset_right
    have hvol : (volume (Set.Ioc s t)).toReal = t - s := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    rw [← hvol]
    exact ENNReal.toReal_mono measure_Ioc_lt_top.ne hle
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs ⊢
    rcases le_or_gt s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.2 (hF_mono hst)), neg_sub]
      have h1 := hF_lip s t hst
      rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub] at hs
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 (hF_mono hts.le))]
      have h1 := hF_lip t s hts.le
      rw [abs_of_nonneg (sub_nonneg.2 hts.le)] at hs
      linarith
  have hFa : F a = 0 := by
    have hsub : E ∩ Set.Iic a ⊆ {a} := fun y hy ↦ le_antisymm hy.2 (hE_sub hy.1).1
    have h0 : volume (E ∩ Set.Iic a) = 0 := measure_mono_null hsub Real.volume_singleton
    simp [F, h0]
  have hFb : F b = L := by
    have heq : E ∩ Set.Iic b = E := Set.inter_eq_left.2 fun y hy ↦ (hE_sub hy).2
    simp [F, L, heq]
  -- Define the `d + 1` quantiles `q_i = (2 i + 1) / (2 (d + 1)) * L`.
  let q : Fin (d + 1) → ℝ := fun i ↦ (2 * (i.val : ℝ) + 1) / (2 * ((d : ℝ) + 1)) * L
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by dsimp [q]; positivity
  have hq_lt : ∀ i, q i < L := fun i ↦ by
    dsimp [q]
    have hi : (i.val : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hfrac : (2 * (i.val : ℝ) + 1) / (2 * ((d : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  let S : Fin (d + 1) → Set ℝ := fun i ↦ {t ∈ Set.Icc a b | q i ≤ F t}
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦
    ⟨b, ⟨⟨hab, le_rfl⟩, by rw [hFb]; exact (hq_lt i).le⟩⟩
  have hS_bdd : ∀ i, BddBelow (S i) := fun i ↦ ⟨a, fun t ht ↦ ht.1.1⟩
  let x : Fin (d + 1) → ℝ := fun i ↦ sInf (S i)
  have hx_Icc : ∀ i, x i ∈ Set.Icc a b := fun i ↦
    ⟨le_csInf (hS_ne i) fun t ht ↦ ht.1.1, csInf_le (hS_bdd i) ⟨⟨hab, le_rfl⟩,
      by rw [hFb]; exact (hq_lt i).le⟩⟩
  have hx_F : ∀ i, F (x i) = q i := by
    intro i
    -- `S i` is closed, so `x i ∈ S i`, giving `q i ≤ F (x i)`.
    have hS_closed : IsClosed (S i) :=
      isClosed_Icc.inter (isClosed_le continuous_const hF_cont)
    have hx_mem : x i ∈ S i := hS_closed.csInf_mem (hS_ne i) (hS_bdd i)
    have hge : q i ≤ F (x i) := hx_mem.2
    refine le_antisymm ?_ hge
    by_contra hgt
    push Not at hgt
    have hx_gt_a : a < x i := lt_of_le_of_ne (hx_Icc i).1 fun hEq ↦ by
      rw [← hEq, hFa] at hge; linarith [hq_pos i]
    -- By continuity of `F`, `F t > q i` on a neighborhood of `x i`.
    have hnhds : ∀ᶠ t in nhds (x i), q i < F t :=
      hF_cont.continuousAt.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hball⟩ := hnhds
    let t' : ℝ := max a (x i - r / 2)
    have ht'_lt : t' < x i := max_lt hx_gt_a (by linarith)
    have ht'_dist : dist t' (x i) < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht'_lt), neg_sub]
      have : x i - r / 2 ≤ t' := le_max_right _ _
      linarith
    have ht'_S : t' ∈ S i := ⟨⟨le_max_left _ _, ht'_lt.le.trans (hx_Icc i).2⟩, (hball ht'_dist).le⟩
    exact not_lt_of_ge (csInf_le (hS_bdd i) ht'_S) ht'_lt
  have hx_in_E : ∀ i, x i ∈ E := by
    intro i
    by_contra hnotE
    have hopen : IsOpen Eᶜ := hE_closed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (x i) hnotE
    have hx_gt_a : a < x i := lt_of_le_of_ne (hx_Icc i).1 fun hEq ↦ by
      have hxFi := hx_F i
      rw [← hEq, hFa] at hxFi
      linarith [hq_pos i]
    let t' : ℝ := max a (x i - r / 2)
    have ht'_lt : t' < x i := max_lt hx_gt_a (by linarith)
    have hempty : E ∩ Set.Ioc t' (x i) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyE hy1 hy2
      have hdist : dist y (x i) < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hy2), neg_sub]
        have : x i - r / 2 ≤ t' := le_max_right _ _
        linarith
      exact hball hdist hyE
    have hFeq : F (x i) - F t' = 0 := by
      rw [hF_diff t' (x i) ht'_lt.le, hempty, measure_empty]; simp
    have ht'_S : t' ∈ S i :=
      ⟨⟨le_max_left _ _, ht'_lt.le.trans (hx_Icc i).2⟩, by linarith [hx_F i]⟩
    exact not_lt_of_ge (csInf_le (hS_bdd i) ht'_S) ht'_lt
  refine ⟨x, hx_in_E, fun i j hij ↦ ?_⟩
  have hle : x i ≤ x j := by
    have hsub : S j ⊆ S i := fun t ht ↦ ⟨ht.1, by
      have : q i ≤ q j := by
        dsimp [q]
        have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
        gcongr
      exact this.trans ht.2⟩
    exact csInf_le_csInf (hS_bdd i) (hS_ne j) hsub
  have hFgap : F (x j) - F (x i) = ((j.val - i.val : ℕ) : ℝ) * (L / ((d : ℝ) + 1)) := by
    rw [hx_F j, hx_F i, Nat.cast_sub (Fin.le_def.1 hij.le)]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    dsimp [q]; field_simp; ring
  linarith [hF_lip (x i) (x j) hle]

/-! ### 1D Log-Concave Carbery–Wright Inequality -/

/-- Auxiliary elementary bound: `(k + 2 : ℝ) ≤ 3 * (Real.exp 1 / 2) ^ k` for all `k : ℕ`. -/
private theorem nat_add_two_le_exp_div_two_pow (k : ℕ) :
    ((k : ℝ) + 2) ≤ 3 * (Real.exp 1 / 2) ^ k := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hbase : (4 / 3 : ℝ) ≤ Real.exp 1 / 2 := by linarith
  suffices h : ((k : ℝ) + 2) ≤ 3 * (4 / 3 : ℝ) ^ k by
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase k) (by norm_num))
  induction k with
  | zero => norm_num
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ r =>
      push_cast [pow_succ] at ih ⊢
      nlinarith

/-- Right-side exponential tail decay of a log-concave function outside its `e⁻¹`-superlevel set. -/
private theorem exp_decay_right {h : ℝ → ℝ} (hh_nn : ∀ t, 0 ≤ h t)
    (hh_lc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    {m₀ v : ℝ} (hc₀_pos : 0 < h m₀) (hm0_le_v : m₀ ≤ v)
    (hv_ub : ∀ s, v < s → h s < Real.exp (-1) * h m₀)
    {t : ℝ} (hvt : v < t) :
    (v = m₀ → h t = 0) ∧ (m₀ < v → h t ≤ h m₀ * Real.exp (-((t - m₀) / (v - m₀)))) := by
  let c₀ : ℝ := h m₀
  have hbound : ∀ s : ℝ, v < s → s < t → h t ≤ c₀ * Real.exp (-((t - m₀) / (s - m₀))) := by
    intro s hvs hst
    have hs_notJ : h s < Real.exp (-1) * c₀ := hv_ub s hvs
    have hsm0 : 0 < s - m₀ := by linarith
    have htm0 : 0 < t - m₀ := by linarith
    let lam : ℝ := (s - m₀) / (t - m₀)
    have hlam0 : 0 < lam := div_pos hsm0 htm0
    have hlam1 : lam < 1 := (div_lt_one htm0).2 (by linarith)
    have hcomb : (1 - lam) * m₀ + lam * t = s := by dsimp [lam]; field_simp; ring
    have hlc := hh_lc m₀ t (1 - lam) lam (by linarith) hlam0.le (by ring)
    rw [hcomb] at hlc
    have hlt : c₀ ^ (1 - lam) * h t ^ lam < Real.exp (-1) * c₀ := lt_of_le_of_lt hlc hs_notJ
    have hht_le : h t ^ lam ≤ Real.exp (-1) * c₀ ^ lam := by
      have hpow : c₀ = c₀ ^ (1 - lam) * c₀ ^ lam := by
        rw [← Real.rpow_add hc₀_pos]; ring_nf; rw [Real.rpow_one]
      have hpos1 : 0 < c₀ ^ (1 - lam) := Real.rpow_pos_of_pos hc₀_pos _
      have hlt' : c₀ ^ (1 - lam) * h t ^ lam < c₀ ^ (1 - lam) * (Real.exp (-1) * c₀ ^ lam) := by
        calc c₀ ^ (1 - lam) * h t ^ lam < Real.exp (-1) * c₀ := hlt
          _ = Real.exp (-1) * (c₀ ^ (1 - lam) * c₀ ^ lam) := by rw [← hpow]
          _ = c₀ ^ (1 - lam) * (Real.exp (-1) * c₀ ^ lam) := by ring
      exact (mul_lt_mul_iff_right₀ hpos1).1 hlt' |>.le
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (hh_nn t) lam) hht_le (inv_pos.2 hlam0).le
    rw [← Real.rpow_mul (hh_nn t), mul_inv_cancel₀ hlam0.ne', Real.rpow_one,
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hc₀_pos.le _),
      ← Real.rpow_mul hc₀_pos.le, mul_inv_cancel₀ hlam0.ne', Real.rpow_one,
      ← Real.exp_mul] at hinv
    have hexp : (-1 : ℝ) * lam⁻¹ = -((t - m₀) / (s - m₀)) := by
      dsimp [lam]; rw [inv_div]; ring
    rw [hexp] at hinv
    linarith
  constructor
  · intro hvm0
    by_contra hne
    have hht_pos : 0 < h t := lt_of_le_of_ne (hh_nn t) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (c₀ / h t))
    let s : ℝ := m₀ + (t - m₀) / (max ((N : ℝ) + 1) 2)
    have hvs : v < s := by
      rw [hvm0]; dsimp [s]
      have hpos : 0 < (t - m₀) / max ((N : ℝ) + 1) 2 :=
        div_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      linarith
    have hst : s < t := by
      dsimp [s]
      have hge2 : (2 : ℝ) ≤ max ((N : ℝ) + 1) 2 := le_max_right _ _
      have hdiv : (t - m₀) / max ((N : ℝ) + 1) 2 < t - m₀ := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hb := hbound s hvs hst
    have hfrac : (t - m₀) / (s - m₀) = max ((N : ℝ) + 1) 2 := by
      dsimp [s]
      rw [add_sub_cancel_left, div_div_cancel₀ (by linarith)]
    rw [hfrac] at hb
    have hlt_exp : c₀ * Real.exp (-max ((N : ℝ) + 1) 2) < h t := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have h1 : c₀ / h t < Real.exp (max ((N : ℝ) + 1) 2) := by
        rw [← Real.log_lt_iff_lt_exp (div_pos hc₀_pos hht_pos)]
        have : (N : ℝ) < max ((N : ℝ) + 1) 2 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        linarith
      exact (div_lt_iff₀ hht_pos).1 h1 |>.trans_eq (mul_comm _ _)
    linarith
  · intro hvm0
    by_contra hgt
    push Not at hgt
    have hcont : ContinuousAt (fun s : ℝ ↦ c₀ * Real.exp (-((t - m₀) / (s - m₀)))) v := by
      have hne : v - m₀ ≠ 0 := by linarith
      fun_prop (disch := assumption)
    have hev : ∀ᶠ s in nhds v, c₀ * Real.exp (-((t - m₀) / (s - m₀))) < h t :=
      hcont.eventually (gt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hball⟩ := hev
    let s : ℝ := v + min (r / 2) ((t - v) / 2)
    have hvs : v < s := by
      dsimp [s]; have : 0 < min (r / 2) ((t - v) / 2) :=
        lt_min (by linarith) (by linarith); linarith
    have hst : s < t := by
      dsimp [s]; have : min (r / 2) ((t - v) / 2) ≤ (t - v) / 2 := min_le_right _ _; linarith
    have hdist : dist s v < r := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : min (r / 2) ((t - v) / 2) ≤ r / 2 := min_le_left _ _
      dsimp [s]; linarith
    linarith [hbound s hvs hst, hball hdist]

/-- Subadditivity of the Lebesgue set integral over a finite union of measurable sets. -/
private theorem setIntegral_biUnion_le_sum {α : Type*} {h : ℝ → ℝ}
    (hh_int : Integrable h) (hh_nn : ∀ t, 0 ≤ h t) (s : Finset α) (A : α → Set ℝ)
    (hmeas : ∀ k ∈ s, MeasurableSet (A k)) :
    ∫ t in ⋃ k ∈ s, A k, h t ≤ ∑ k ∈ s, ∫ t in A k, h t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hma : MeasurableSet (A a) := hmeas a (Finset.mem_insert_self a s)
    have hms : ∀ k ∈ s, MeasurableSet (A k) := fun k hk ↦ hmeas k (Finset.mem_insert_of_mem hk)
    have hmU : MeasurableSet (⋃ k ∈ s, A k) := Finset.measurableSet_biUnion s hms
    have hbi : (⋃ k ∈ insert a s, A k) = A a ∪ ⋃ k ∈ s, A k := by simp
    rw [hbi, Finset.sum_insert ha]
    have hstep : ∫ t in A a ∪ ⋃ k ∈ s, A k, h t ≤
        (∫ t in A a, h t) + ∫ t in ⋃ k ∈ s, A k, h t := by
      rw [← integral_indicator (hma.union hmU), ← integral_indicator hma, ← integral_indicator hmU,
        ← integral_add (hh_int.indicator hma) (hh_int.indicator hmU)]
      refine integral_mono (hh_int.indicator (hma.union hmU))
        ((hh_int.indicator hma).add (hh_int.indicator hmU)) fun t ↦ ?_
      by_cases h1 : t ∈ A a <;> by_cases h2 : t ∈ ⋃ k ∈ s, A k <;>
        simp [Set.indicator, h1, h2, hh_nn t]
    linarith [ih hms]

/-- Step 2 helper for `carberyWright_one_dim_right_half`: bounds `∫ |p| * h` in terms of the
supremum `S` of `|p|` over `[u, v]` using Lagrange interpolation and exponential tail decay. -/
private theorem carberyWright_one_dim_int_le {R : ℝ} {h : ℝ → ℝ}
    (hh_nn : ∀ t, 0 ≤ h t) (hh_supp : ∀ t, t ∉ Set.Icc (-R) R → h t = 0)
    (hh_int : ∫ t, h t = 1) (hh_integrable : Integrable h)
    {m₀ u v : ℝ} (hc₀_pos : 0 < h m₀)
    (hu_le_m0 : u ≤ m₀) (hm0_le_v : m₀ ≤ v) (hu_Icc : -R ≤ u) (hv_Icc : v ≤ R) (hu_lt_v : u < v)
    (hlen_ub : h m₀ * (v - u) ≤ Real.exp 1)
    (hdecay_right : ∀ t : ℝ, v < t →
      (v = m₀ → h t = 0) ∧ (m₀ < v → h t ≤ h m₀ * Real.exp (-((t - m₀) / (v - m₀)))))
    (hdecay_left : ∀ t : ℝ, t < u →
      (u = m₀ → h t = 0) ∧ (u < m₀ → h t ≤ h m₀ * Real.exp (-((m₀ - t) / (m₀ - u)))))
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hph_integrable : Integrable (fun t ↦ |p.eval t| * h t)) :
    ∫ t, |p.eval t| * h t ≤
      (1 + 2 * Real.exp 1) * (8 * Real.exp 1 * (d : ℝ)) ^ d *
        sSup ((fun t ↦ |p.eval t|) '' Set.Icc u v) := by
  let c₀ : ℝ := h m₀
  let S : ℝ := sSup ((fun t ↦ |p.eval t|) '' Set.Icc u v)
  have hS_bdd : BddAbove ((fun t ↦ |p.eval t|) '' Set.Icc u v) :=
    (isCompact_Icc.image p.continuous.abs).bddAbove
  have hS_ge : ∀ t ∈ Set.Icc u v, |p.eval t| ≤ S := fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hS_nn : 0 ≤ S := le_trans (abs_nonneg _) (hS_ge u ⟨le_rfl, hu_lt_v.le⟩)
  have hp_outside : ∀ t : ℝ,
      |p.eval t| ≤ S * (4 * Real.exp 1) ^ d * ((max (|t - u|) (|t - v|)) / (v - u)) ^ d := by
    intro t
    let nodes : Fin (d + 1) → ℝ := fun j ↦ u + (j.val : ℝ) / (d : ℝ) * (v - u)
    have hnodes_Icc : ∀ j : Fin (d + 1), nodes j ∈ Set.Icc u v := fun j ↦ by
      dsimp [nodes]
      have hj_le : (j.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
      have hdiv_le : (j.val : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hj_le (Nat.cast_nonneg d)
      have hdiv_nn : 0 ≤ (j.val : ℝ) / (d : ℝ) := by positivity
      constructor <;> nlinarith
    have hsep : ∀ i j : Fin (d + 1), i < j →
        ((j.val - i.val : ℕ) : ℝ) * ((v - u) / (d : ℝ)) ≤ nodes j - nodes i := by
      intro i j hij; dsimp [nodes]; rw [Nat.cast_sub hij.le]; ring_nf; exact le_rfl
    have hdist : ∀ k : Fin (d + 1), |t - nodes k| ≤ max (|t - u|) (|t - v|) := by
      intro k; have hk := hnodes_Icc k; rw [abs_le]
      exact ⟨by linarith [neg_abs_le (t - v), le_max_right (|t - u|) (|t - v|), hk.2],
        by linarith [le_abs_self (t - u), le_max_left (|t - u|) (|t - v|), hk.1]⟩
    have hlag := abs_eval_le_of_separated_nodes hd hp
      (δ := (v - u) / (d : ℝ)) (α := S) (D := max (|t - u|) (|t - v|))
      (div_pos (by linarith) (Nat.cast_pos.2 (by omega))) hS_nn
      (le_trans (abs_nonneg _) (le_max_left _ _)) hsep (fun i ↦ hS_ge _ (hnodes_Icc i)) hdist
    have hdd : ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) ≤ Real.exp (d : ℝ) :=
      (Finset.single_le_sum (f := fun k ↦ (d : ℝ) ^ k / (Nat.factorial k : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self d))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1))
    have hrew : S * (2 * max (|t - u|) (|t - v|) / ((v - u) / (d : ℝ))) ^ d /
        (Nat.factorial d : ℝ) =
        S * (2 ^ d * ((d : ℝ) ^ d / (Nat.factorial d : ℝ))) *
          (max (|t - u|) (|t - v|) / (v - u)) ^ d := by
      have h1 : 2 * max (|t - u|) (|t - v|) / ((v - u) / (d : ℝ)) =
          2 * (d : ℝ) * (max (|t - u|) (|t - v|) / (v - u)) := by
        have hvu : v - u ≠ 0 := by linarith
        have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
      rw [h1, mul_pow, mul_pow]; ring
    rw [hrew] at hlag
    refine hlag.trans ?_
    have h2e : 2 ^ d * ((d : ℝ) ^ d / (Nat.factorial d : ℝ)) ≤ (4 * Real.exp 1) ^ d := by
      calc 2 ^ d * ((d : ℝ) ^ d / (Nat.factorial d : ℝ))
          ≤ 2 ^ d * Real.exp (d : ℝ) := by gcongr
        _ = (2 * Real.exp 1) ^ d := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]
        _ ≤ (4 * Real.exp 1) ^ d := by gcongr; norm_num
    gcongr
  have hsplit_all : ∫ t, |p.eval t| * h t = ∫ t in Set.Icc (-R) R, |p.eval t| * h t := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hh_supp t ht]
  rw [hsplit_all, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ t in (-R)..R, |p.eval t| * h t =
      (∫ t in (-R)..u, |p.eval t| * h t) + (∫ t in u..v, |p.eval t| * h t) +
      (∫ t in v..R, |p.eval t| * h t) := by
    have hi1 := hph_integrable.intervalIntegrable (a := -R) (b := u)
    have hi2 := hph_integrable.intervalIntegrable (a := u) (b := v)
    have hi3 := hph_integrable.intervalIntegrable (a := v) (b := R)
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  rw [h1]
  have hmid : ∫ t in u..v, |p.eval t| * h t ≤ S := by
    rw [intervalIntegral.integral_of_le hu_lt_v.le]
    calc ∫ t in Set.Ioc u v, |p.eval t| * h t
        ≤ ∫ t in Set.Ioc u v, S * h t :=
          setIntegral_mono_on hph_integrable.integrableOn
            (hh_integrable.const_mul S).integrableOn measurableSet_Ioc fun t ht ↦
              mul_le_mul_of_nonneg_right (hS_ge t ⟨ht.1.le, ht.2⟩) (hh_nn t)
      _ = S * ∫ t in Set.Ioc u v, h t := integral_const_mul S _
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left
          (hh_int ▸ setIntegral_le_integral hh_integrable (ae_of_all _ hh_nn)) hS_nn
      _ = S := mul_one S
  have hright : ∫ t in v..R, |p.eval t| * h t ≤
      Real.exp 1 * (8 * Real.exp 1 * (d : ℝ)) ^ d * S := by
    rcases eq_or_lt_of_le hm0_le_v with hvm0 | hvm0
    · rw [intervalIntegral.integral_of_le hv_Icc]
      have hzero : ∫ t in Set.Ioc v R, |p.eval t| * h t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          rw [(hdecay_right t ht.1).1 hvm0.symm, mul_zero]
      rw [hzero]; positivity
    · have hpt : ∀ t ∈ Set.Ioc v R,
          |p.eval t| * h t ≤ S * (8 * Real.exp 1) ^ d * c₀ *
            (((t - m₀) / (v - m₀)) ^ d * Real.exp (-((t - m₀) / (v - m₀)))) := by
        intro t ht
        have hmax : max (|t - u|) (|t - v|) / (v - u) ≤ 2 * ((t - m₀) / (v - m₀)) := by
          rw [abs_of_pos (by linarith [ht.1]), abs_of_pos (by linarith [ht.1]),
            max_eq_left (by linarith)]
          have hle1 : (t - u) / (v - u) = 1 + (t - v) / (v - u) := by
            have : v - u ≠ 0 := by linarith
            field_simp; ring
          have hle2 : (t - v) / (v - u) ≤ (t - v) / (v - m₀) :=
            div_le_div_of_nonneg_left (by linarith [ht.1]) (by linarith) (by linarith)
          have hle3 : 1 + (t - v) / (v - m₀) = (t - m₀) / (v - m₀) := by
            have : v - m₀ ≠ 0 := by linarith
            field_simp; ring
          have hge1 : 1 ≤ (t - m₀) / (v - m₀) := by rw [one_le_div (by linarith)]; linarith [ht.1]
          linarith
        have hpow := pow_le_pow_left₀
          (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (sub_nonneg.2 hu_lt_v.le)) hmax d
        rw [mul_pow] at hpow
        have h8 : (4 * Real.exp 1) ^ d * 2 ^ d = (8 * Real.exp 1) ^ d := by
          rw [← mul_pow]; congr 1; ring
        have htm_div_nn : 0 ≤ (t - m₀) / (v - m₀) := div_nonneg (by linarith [ht.1]) (by linarith)
        have hp2 : |p.eval t| ≤ S * (8 * Real.exp 1) ^ d * ((t - m₀) / (v - m₀)) ^ d :=
          (hp_outside t).trans <| (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq <| by
            calc S * (4 * Real.exp 1) ^ d * (2 ^ d * ((t - m₀) / (v - m₀)) ^ d)
                = S * ((4 * Real.exp 1) ^ d * 2 ^ d) * ((t - m₀) / (v - m₀)) ^ d := by ring
              _ = S * (8 * Real.exp 1) ^ d * ((t - m₀) / (v - m₀)) ^ d := by rw [h8]
        have hh1 := (hdecay_right t ht.1).2 hvm0
        exact (mul_le_mul hp2 hh1 (hh_nn t) (by positivity)).trans_eq (by ring)
      have hcont_rhs : Continuous fun t : ℝ ↦
          S * (8 * Real.exp 1) ^ d * c₀ *
            (((t - m₀) / (v - m₀)) ^ d * Real.exp (-((t - m₀) / (v - m₀)))) := by fun_prop
      have hle_int := setIntegral_mono_on hph_integrable.integrableOn
        hcont_rhs.integrableOn_Ioc measurableSet_Ioc hpt
      rw [← intervalIntegral.integral_of_le hv_Icc, ← intervalIntegral.integral_of_le hv_Icc,
        intervalIntegral.integral_const_mul] at hle_int
      have hsubst : ∫ t in v..R, ((t - m₀) / (v - m₀)) ^ d * Real.exp (-((t - m₀) / (v - m₀))) =
          (v - m₀) * ∫ w in (1 : ℝ)..((R - m₀) / (v - m₀)), w ^ d * Real.exp (-w) := by
        have h1 := intervalIntegral.integral_comp_sub_right
          (f := fun y : ℝ ↦ (y / (v - m₀)) ^ d * Real.exp (-(y / (v - m₀)))) (a := v) (b := R) m₀
        have h2 := intervalIntegral.integral_comp_div
          (f := fun w : ℝ ↦ w ^ d * Real.exp (-w)) (a := v - m₀) (b := R - m₀) (c := v - m₀)
          (by linarith)
        rw [div_self (by linarith : v - m₀ ≠ 0)] at h2
        simp only [smul_eq_mul] at h2
        rw [h1, h2]
      rw [hsubst] at hle_int
      have hT : 0 ≤ (R - m₀) / (v - m₀) := div_nonneg (by linarith) (by linarith)
      have h1T : 1 ≤ (R - m₀) / (v - m₀) := by rw [one_le_div (by linarith)]; linarith
      have hint_le : ∫ w in (1 : ℝ)..((R - m₀) / (v - m₀)), w ^ d * Real.exp (-w) ≤
          (Nat.factorial d : ℝ) := by
        have hnonneg : 0 ≤ ∫ w in (0 : ℝ)..1, w ^ d * Real.exp (-w) :=
          intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
            mul_nonneg (pow_nonneg hw.1 _) (Real.exp_pos _).le
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (0 : ℝ)) (b := 1) (c := (R - m₀) / (v - m₀))
          ((by fun_prop : Continuous fun w : ℝ ↦ w ^ d * Real.exp (-w)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun w : ℝ ↦ w ^ d * Real.exp (-w)).intervalIntegrable _ _)
        linarith [intervalIntegral_pow_mul_exp_neg_le_factorial d hT]
      have hfac_le : (Nat.factorial d : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
      have hcvm : c₀ * (v - m₀) ≤ Real.exp 1 := by nlinarith
      refine hle_int.trans ?_
      have hnn_int : 0 ≤ ∫ w in (1 : ℝ)..((R - m₀) / (v - m₀)), w ^ d * Real.exp (-w) :=
        intervalIntegral.integral_nonneg h1T fun w hw ↦
          mul_nonneg (pow_nonneg (by linarith [hw.1]) _) (Real.exp_pos _).le
      have hle1 := hint_le.trans hfac_le
      calc S * (8 * Real.exp 1) ^ d * c₀ *
            ((v - m₀) * ∫ w in (1 : ℝ)..((R - m₀) / (v - m₀)), w ^ d * Real.exp (-w))
          = (c₀ * (v - m₀)) * (8 * Real.exp 1) ^ d *
              (∫ w in (1 : ℝ)..((R - m₀) / (v - m₀)), w ^ d * Real.exp (-w)) * S := by ring
        _ ≤ Real.exp 1 * (8 * Real.exp 1) ^ d * (d : ℝ) ^ d * S := by gcongr
        _ = Real.exp 1 * (8 * Real.exp 1 * (d : ℝ)) ^ d * S := by rw [mul_pow]; ring
  have hleft : ∫ t in (-R)..u, |p.eval t| * h t ≤
      Real.exp 1 * (8 * Real.exp 1 * (d : ℝ)) ^ d * S := by
    have hae : Set.Ioo (-R) u =ᵐ[volume] Set.Ioc (-R) u := Ioo_ae_eq_Ioc
    rcases eq_or_lt_of_le hu_le_m0 with hum0 | hum0
    · rw [intervalIntegral.integral_of_le hu_Icc, ← MeasureTheory.setIntegral_congr_set hae]
      have hzero : ∫ t in Set.Ioo (-R) u, |p.eval t| * h t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          rw [(hdecay_left t ht.2).1 hum0, mul_zero]
      rw [hzero]; positivity
    · have hpt : ∀ t ∈ Set.Ioo (-R) u,
          |p.eval t| * h t ≤ S * (8 * Real.exp 1) ^ d * c₀ *
            (((m₀ - t) / (m₀ - u)) ^ d * Real.exp (-((m₀ - t) / (m₀ - u)))) := by
        intro t ht
        have hmax : max (|t - u|) (|t - v|) / (v - u) ≤ 2 * ((m₀ - t) / (m₀ - u)) := by
          rw [abs_of_neg (by linarith [ht.2]), abs_of_neg (by linarith [ht.2]), neg_sub, neg_sub,
            max_eq_right (by linarith)]
          have hle1 : (v - t) / (v - u) = 1 + (u - t) / (v - u) := by
            have : v - u ≠ 0 := by linarith
            field_simp; ring
          have hle2 : (u - t) / (v - u) ≤ (u - t) / (m₀ - u) :=
            div_le_div_of_nonneg_left (by linarith [ht.2]) (by linarith) (by linarith)
          have hle3 : 1 + (u - t) / (m₀ - u) = (m₀ - t) / (m₀ - u) := by
            have : m₀ - u ≠ 0 := by linarith
            field_simp; ring
          have hge1 : 1 ≤ (m₀ - t) / (m₀ - u) := by rw [one_le_div (by linarith)]; linarith [ht.2]
          linarith
        have hpow := pow_le_pow_left₀
          (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (sub_nonneg.2 hu_lt_v.le)) hmax d
        rw [mul_pow] at hpow
        have h8 : (4 * Real.exp 1) ^ d * 2 ^ d = (8 * Real.exp 1) ^ d := by
          rw [← mul_pow]; congr 1; ring
        have hmt_div_nn : 0 ≤ (m₀ - t) / (m₀ - u) := div_nonneg (by linarith [ht.2]) (by linarith)
        have hp2 : |p.eval t| ≤ S * (8 * Real.exp 1) ^ d * ((m₀ - t) / (m₀ - u)) ^ d :=
          (hp_outside t).trans <| (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq <| by
            calc S * (4 * Real.exp 1) ^ d * (2 ^ d * ((m₀ - t) / (m₀ - u)) ^ d)
                = S * ((4 * Real.exp 1) ^ d * 2 ^ d) * ((m₀ - t) / (m₀ - u)) ^ d := by ring
              _ = S * (8 * Real.exp 1) ^ d * ((m₀ - t) / (m₀ - u)) ^ d := by rw [h8]
        have hh1 := (hdecay_left t ht.2).2 hum0
        exact (mul_le_mul hp2 hh1 (hh_nn t) (by positivity)).trans_eq (by ring)
      have hcont_rhs : Continuous fun t : ℝ ↦
          S * (8 * Real.exp 1) ^ d * c₀ *
            (((m₀ - t) / (m₀ - u)) ^ d * Real.exp (-((m₀ - t) / (m₀ - u)))) := by fun_prop
      have hle_int := setIntegral_mono_on hph_integrable.integrableOn
        (hcont_rhs.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo hpt
      rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_congr_set hae,
        ← intervalIntegral.integral_of_le hu_Icc, ← intervalIntegral.integral_of_le hu_Icc,
        intervalIntegral.integral_const_mul] at hle_int
      have hsubst : ∫ t in (-R)..u, ((m₀ - t) / (m₀ - u)) ^ d * Real.exp (-((m₀ - t) / (m₀ - u))) =
          (m₀ - u) * ∫ w in (1 : ℝ)..((m₀ + R) / (m₀ - u)), w ^ d * Real.exp (-w) := by
        have h1 := intervalIntegral.integral_comp_sub_left
          (f := fun y : ℝ ↦ (y / (m₀ - u)) ^ d * Real.exp (-(y / (m₀ - u)))) (a := -R) (b := u) m₀
        have h2 := intervalIntegral.integral_comp_div
          (f := fun w : ℝ ↦ w ^ d * Real.exp (-w)) (a := m₀ - u) (b := m₀ - (-R)) (c := m₀ - u)
          (by linarith)
        rw [div_self (by linarith : m₀ - u ≠ 0)] at h2
        simp only [smul_eq_mul, sub_neg_eq_add] at h1 h2
        rw [h1, h2]
      rw [hsubst] at hle_int
      have hT : 0 ≤ (m₀ + R) / (m₀ - u) := div_nonneg (by linarith) (by linarith)
      have h1T : 1 ≤ (m₀ + R) / (m₀ - u) := by rw [one_le_div (by linarith)]; linarith
      have hint_le : ∫ w in (1 : ℝ)..((m₀ + R) / (m₀ - u)), w ^ d * Real.exp (-w) ≤
          (Nat.factorial d : ℝ) := by
        have hnonneg : 0 ≤ ∫ w in (0 : ℝ)..1, w ^ d * Real.exp (-w) :=
          intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
            mul_nonneg (pow_nonneg hw.1 _) (Real.exp_pos _).le
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (0 : ℝ)) (b := 1) (c := (m₀ + R) / (m₀ - u))
          ((by fun_prop : Continuous fun w : ℝ ↦ w ^ d * Real.exp (-w)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun w : ℝ ↦ w ^ d * Real.exp (-w)).intervalIntegrable _ _)
        linarith [intervalIntegral_pow_mul_exp_neg_le_factorial d hT]
      have hfac_le : (Nat.factorial d : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
      have hcum : c₀ * (m₀ - u) ≤ Real.exp 1 := by nlinarith
      refine hle_int.trans ?_
      have hnn_int : 0 ≤ ∫ w in (1 : ℝ)..((m₀ + R) / (m₀ - u)), w ^ d * Real.exp (-w) :=
        intervalIntegral.integral_nonneg h1T fun w hw ↦
          mul_nonneg (pow_nonneg (by linarith [hw.1]) _) (Real.exp_pos _).le
      have hle1 := hint_le.trans hfac_le
      calc S * (8 * Real.exp 1) ^ d * c₀ *
            ((m₀ - u) * ∫ w in (1 : ℝ)..((m₀ + R) / (m₀ - u)), w ^ d * Real.exp (-w))
          = (c₀ * (m₀ - u)) * (8 * Real.exp 1) ^ d *
              (∫ w in (1 : ℝ)..((m₀ + R) / (m₀ - u)), w ^ d * Real.exp (-w)) * S := by ring
        _ ≤ Real.exp 1 * (8 * Real.exp 1) ^ d * (d : ℝ) ^ d * S := by gcongr
        _ = Real.exp 1 * (8 * Real.exp 1 * (d : ℝ)) ^ d * S := by rw [mul_pow]; ring
  have h8ge1 : 1 ≤ (8 * Real.exp 1 * (d : ℝ)) ^ d :=
    one_le_pow₀ (by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)])
  have hmid' : S ≤ (8 * Real.exp 1 * (d : ℝ)) ^ d * S := by nlinarith
  linarith

/-- Numeric constant bound for the 1D log-concave Carbery–Wright inequality. -/
private theorem carberyWright_const_le :
    (1 + 2 * Real.exp 1) * (8 * Real.exp 1) * (96 * Real.exp 3) ≤ 500000 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hsq : Real.exp 1 * Real.exp 1 < 7.4 := by nlinarith
  have hcu : Real.exp 1 * Real.exp 1 * Real.exp 1 < 20.2 := by nlinarith
  rw [he3]
  have h1 : (1 + 2 * Real.exp 1) * (8 * Real.exp 1) < 141 := by nlinarith
  nlinarith

/-- Right-half specialization of the 1D log-concave Carbery–Wright inequality: assumes at least
half of the small-value mass lies to the right of a near-maximum `m₀`. -/
private theorem carberyWright_one_dim_right_half {R : ℝ} {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ t, 0 ≤ h t)
    (hh_supp : ∀ t, t ∉ Set.Icc (-R) R → h t = 0)
    (hh_lc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    (hh_int : ∫ t, h t = 1)
    {m₀ : ℝ} (hc₀_pos : 0 < h m₀) (hh_le_2c₀ : ∀ t, h t ≤ 2 * h m₀)
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ d) {α : ℝ} (hα : 0 < α)
    (hright_half : (∫ t in {t : ℝ | |p.eval t| ≤ α}, h t) / 2 ≤
      ∫ t in {t : ℝ | |p.eval t| ≤ α} ∩ Set.Icc m₀ R, h t) :
    (∫ t in {t : ℝ | |p.eval t| ≤ α}, h t) *
        (∫ t, |p.eval t| * h t) ^ (1 / (d : ℝ)) ≤
      500000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
  let c₀ : ℝ := h m₀
  have hm₀_Icc : m₀ ∈ Set.Icc (-R) R := by
    by_contra hnot
    have := hh_supp m₀ hnot
    linarith
  let J : Set ℝ := {t : ℝ | Real.exp (-1) * c₀ ≤ h t}
  have hJ_sub : J ⊆ Set.Icc (-R) R := fun t ht ↦ by
    by_contra hnot
    have h0 := hh_supp t hnot
    have hpos : 0 < Real.exp (-1) * c₀ := by positivity
    linarith [show Real.exp (-1) * c₀ ≤ h t from ht]
  have hJ_convex : Convex ℝ J := by
    intro x hx y hy a b ha hb hab
    change Real.exp (-1) * c₀ ≤ h (a • x + b • y)
    simp only [smul_eq_mul]
    have h1 := hh_lc x y a b ha hb hab
    have h2 : (Real.exp (-1) * c₀) ^ a * (Real.exp (-1) * c₀) ^ b ≤ h x ^ a * h y ^ b :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hx ha)
        (Real.rpow_le_rpow (by positivity) hy hb) (by positivity)
        (Real.rpow_nonneg (hh_nn x) a)
    have h3 : (Real.exp (-1) * c₀) ^ a * (Real.exp (-1) * c₀) ^ b = Real.exp (-1) * c₀ := by
      rw [← Real.rpow_add (by positivity), hab, Real.rpow_one]
    linarith
  have hm₀_J : m₀ ∈ J := by
    change Real.exp (-1) * c₀ ≤ c₀
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    nlinarith
  have hJ_ne : J.Nonempty := ⟨m₀, hm₀_J⟩
  have hJ_bddB : BddBelow J := ⟨-R, fun t ht ↦ (hJ_sub ht).1⟩
  have hJ_bddA : BddAbove J := ⟨R, fun t ht ↦ (hJ_sub ht).2⟩
  let u : ℝ := sInf J
  let v : ℝ := sSup J
  have hu_le_m0 : u ≤ m₀ := csInf_le hJ_bddB hm₀_J
  have hm0_le_v : m₀ ≤ v := le_csSup hJ_bddA hm₀_J
  have hu_Icc : -R ≤ u := le_csInf hJ_ne fun t ht ↦ (hJ_sub ht).1
  have hv_Icc : v ≤ R := csSup_le hJ_ne fun t ht ↦ (hJ_sub ht).2
  -- Exponential tail decay outside `J`.
  have hdecay_right : ∀ t : ℝ, v < t →
      (v = m₀ → h t = 0) ∧ (m₀ < v → h t ≤ c₀ * Real.exp (-((t - m₀) / (v - m₀)))) :=
    fun t hvt ↦ exp_decay_right hh_nn hh_lc hc₀_pos hm0_le_v
      (fun s hvs ↦ by by_contra hge; exact not_lt_of_ge (le_csSup hJ_bddA (not_lt.1 hge)) hvs) hvt
  have hdecay_left : ∀ t : ℝ, t < u →
      (u = m₀ → h t = 0) ∧ (u < m₀ → h t ≤ c₀ * Real.exp (-((m₀ - t) / (m₀ - u)))) := by
    intro t htu
    have hres := exp_decay_right (h := fun s ↦ h (-s)) (fun s ↦ hh_nn (-s))
      (fun x y a b ha hb hab ↦ by
        have h1 := hh_lc (-x) (-y) a b ha hb hab
        rwa [show a * -x + b * -y = -(a * x + b * y) by ring] at h1)
      (m₀ := -m₀) (v := -u) (by simpa using hc₀_pos) (by linarith)
      (fun s hs ↦ by
        by_contra hge
        have hmem : -s ∈ J := by simpa [J] using not_lt.1 hge
        linarith [csInf_le hJ_bddB hmem])
      (t := -t) (by linarith)
    simp only [neg_neg, sub_neg_eq_add] at hres
    refine ⟨fun hum0 ↦ hres.1 (by linarith), fun hum0 ↦ ?_⟩
    have h1 := hres.2 (by linarith)
    have heq : (-t + m₀) / (-u + m₀) = (m₀ - t) / (m₀ - u) := by ring
    rwa [heq] at h1
  -- Integrability of `h` and `|p| * h` (supported on compact `[-R, R]`).
  have hh_integrable : Integrable h := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-R) R)]
    refine (IntegrableOn.of_bound measure_Icc_lt_top hh_meas.aestronglyMeasurable (2 * c₀)
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hh_nn t)]; exact hh_le_2c₀ t)).union ?_
    exact (integrableOn_zero (μ := volume) (s := (Set.Icc (-R) R)ᶜ)).congr_fun
      (fun t ht ↦ (hh_supp t ht).symm) isClosed_Icc.measurableSet.compl
  have hph_integrable : Integrable (fun t ↦ |p.eval t| * h t) := by
    have hcont_p : Continuous (fun t ↦ |p.eval t|) := p.continuous.abs
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hcont_p.continuousOn
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-R) R)]
    refine (IntegrableOn.of_bound measure_Icc_lt_top
      (hcont_p.measurable.mul hh_meas).aestronglyMeasurable (max Mp 0 * (2 * c₀)) ?_).union ?_
    · filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with t ht
      dsimp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hh_nn t))]
      have hp_le : |p.eval t| ≤ max Mp 0 := by
        have := hMp t ht; rw [Real.norm_of_nonneg (abs_nonneg _)] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul hp_le (hh_le_2c₀ t) (hh_nn t) (le_max_right _ _)
    · exact (integrableOn_zero (μ := volume) (s := (Set.Icc (-R) R)ᶜ)).congr_fun
        (fun t ht ↦ by simp [hh_supp t ht]) isClosed_Icc.measurableSet.compl
  -- `u < v` and `c₀ * (v - u) ≤ Real.exp 1`.
  have hIoo_sub_J : Set.Ioo u v ⊆ J := by
    intro t ⟨hut, htv⟩
    obtain ⟨x, hxJ, hxt⟩ := exists_lt_of_csInf_lt hJ_ne hut
    obtain ⟨y, hyJ, hty⟩ := exists_lt_of_lt_csSup hJ_ne htv
    have hxy : 0 < y - x := by linarith
    let a := (y - t) / (y - x)
    let b := (t - x) / (y - x)
    have ha : 0 ≤ a := div_nonneg (by linarith) hxy.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hxy.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hcomb : a • x + b • y = t := by simp only [smul_eq_mul, a, b]; field_simp; ring
    rw [← hcomb]
    exact hJ_convex hxJ hyJ ha hb hab
  have hu_lt_v : u < v := by
    rcases lt_or_eq_of_le (hu_le_m0.trans hm0_le_v) with hlt | heq
    · exact hlt
    · exfalso
      have hu_eq : u = m₀ := le_antisymm hu_le_m0 (heq ▸ hm0_le_v)
      have hv_eq : v = m₀ := le_antisymm (heq ▸ hu_le_m0) hm0_le_v
      have hae : h =ᵐ[volume] 0 := by
        have hsing : ({m₀} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact Real.volume_singleton
        filter_upwards [hsing] with t ht
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · exact (hdecay_left t (hu_eq.symm ▸ hlt)).1 hu_eq
        · exact (hdecay_right t (hv_eq.symm ▸ hgt)).1 hv_eq
      have h0 : ∫ t, h t = 0 := by simp [integral_congr_ae hae]
      linarith
  have hlen_ub : c₀ * (v - u) ≤ Real.exp 1 := by
    have hlow : Real.exp (-1) * c₀ * (v - u) ≤ ∫ t in Set.Ioo u v, h t := by
      calc Real.exp (-1) * c₀ * (v - u)
          = ∫ _t in Set.Ioo u v, (Real.exp (-1) * c₀) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hu_lt_v.le, mul_comm]
        _ ≤ ∫ t in Set.Ioo u v, h t := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hh_integrable.integrableOn
              measurableSet_Ioo fun t ht ↦ hIoo_sub_J ht
    have hup : ∫ t in Set.Ioo u v, h t ≤ 1 := by
      rw [← hh_int]
      exact setIntegral_le_integral hh_integrable (ae_of_all _ hh_nn)
    rw [Real.exp_neg] at hlow
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := mul_le_mul_of_nonneg_left (hlow.trans hup) hepos.le
    have h2 : Real.exp 1 * ((Real.exp 1)⁻¹ * c₀ * (v - u)) = c₀ * (v - u) := by
      field_simp
    linarith
  -- Step 2: Bound `∫ |p| * h` in terms of `S := sup_{t ∈ Icc u v} |p.eval t|`.
  let S : ℝ := sSup ((fun t ↦ |p.eval t|) '' Set.Icc u v)
  have hS_ne : ((fun t ↦ |p.eval t|) '' Set.Icc u v).Nonempty :=
    ⟨|p.eval u|, u, ⟨le_rfl, hu_lt_v.le⟩, rfl⟩
  have hS_bdd : BddAbove ((fun t ↦ |p.eval t|) '' Set.Icc u v) :=
    (isCompact_Icc.image p.continuous.abs).bddAbove
  have hS_ge : ∀ t ∈ Set.Icc u v, |p.eval t| ≤ S := fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hS_nn : 0 ≤ S := le_trans (abs_nonneg _) (hS_ge u ⟨le_rfl, hu_lt_v.le⟩)
  have hint_total : ∫ t, |p.eval t| * h t ≤
      (1 + 2 * Real.exp 1) * (8 * Real.exp 1 * (d : ℝ)) ^ d * S :=
    carberyWright_one_dim_int_le hh_nn hh_supp hh_int hh_integrable hc₀_pos
      hu_le_m0 hm0_le_v hu_Icc hv_Icc hu_lt_v hlen_ub hdecay_right hdecay_left hd hp hph_integrable
  -- Step 3: Bound `S` in terms of `δ := ∫_{E} h` using block decomposition on `[m₀, R]`.
  let E : Set ℝ := {t : ℝ | |p.eval t| ≤ α}
  let δ : ℝ := ∫ t in E, h t
  have hδ_nn : 0 ≤ δ :=
    setIntegral_nonneg (isClosed_le p.continuous.abs continuous_const).measurableSet
    fun t _ ↦ hh_nn t
  rcases hδ_nn.eq_or_lt with hδ0 | hδ_pos
  · change δ * _ ≤ _; rw [← hδ0, zero_mul]; positivity
  have hE_closed : IsClosed E := isClosed_le p.continuous.abs continuous_const
  have hS_ub : S ≤ α * (96 * Real.exp 3 / δ) ^ d := by
    have hfrom_block : ∀ {a b L D : ℝ} {F : Set ℝ}, a ≤ b → IsClosed F → F ⊆ Set.Icc a b →
        F ⊆ E → 0 < L → L ≤ (volume F).toReal → 0 ≤ D →
        (∀ t ∈ Set.Icc u v, ∀ y ∈ F, |t - y| ≤ D) →
        D / L ≤ 24 * Real.exp 2 / δ →
        S ≤ α * (96 * Real.exp 3 / δ) ^ d := by
      intro a b L D F hab hFcl hFsub hFE hLpos hLle hDnn hDbound hratio
      have hFpos : 0 < (volume F).toReal := lt_of_lt_of_le hLpos hLle
      obtain ⟨nodes, hnodesF, hsep⟩ := exists_separated_nodes_in_closed hab hFcl hFsub hFpos d
      refine csSup_le hS_ne fun y ⟨t, htIcc, hty⟩ ↦ ?_
      rw [← hty]
      have hlag := abs_eval_le_of_separated_nodes hd hp
        (δ := (volume F).toReal / ((d : ℝ) + 1)) (α := α) (D := D)
        (div_pos hFpos (by positivity)) hα.le hDnn hsep (fun i ↦ hFE (hnodesF i))
        (fun k ↦ hDbound t htIcc (nodes k) (hnodesF k))
      refine hlag.trans ?_
      have hfac := add_one_pow_div_factorial_le hd
      have hrew : α * (2 * D / ((volume F).toReal / ((d : ℝ) + 1))) ^ d / (Nat.factorial d : ℝ) =
          α * (((d : ℝ) + 1) ^ d / (Nat.factorial d : ℝ)) * (2 * (D / (volume F).toReal)) ^ d := by
        have h1 : 2 * D / ((volume F).toReal / ((d : ℝ) + 1)) =
            ((d : ℝ) + 1) * (2 * (D / (volume F).toReal)) := by
          have hvne : (volume F).toReal ≠ 0 := hFpos.ne'
          have hdne : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        rw [h1, mul_pow]; ring
      rw [hrew]
      have hDL : D / (volume F).toReal ≤ 24 * Real.exp 2 / δ :=
        (div_le_div_of_nonneg_left hDnn hLpos hLle).trans hratio
      have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc α * (((d : ℝ) + 1) ^ d / (Nat.factorial d : ℝ)) * (2 * (D / (volume F).toReal)) ^ d
          ≤ α * (2 * Real.exp 1) ^ d * (2 * (24 * Real.exp 2 / δ)) ^ d := by gcongr
        _ = α * (96 * Real.exp 3 / δ) ^ d := by
            rw [mul_assoc, ← mul_pow, hexp3]; congr 2; ring
    have hm0_lt_v : m₀ < v := by
      rcases eq_or_lt_of_le hm0_le_v with hvm0 | hlt
      · exfalso
        have h0 : ∫ t in E ∩ Set.Icc m₀ R, h t = 0 := by
          have hsub : E ∩ Set.Ioo m₀ R =ᵐ[volume] E ∩ Set.Icc m₀ R := by
            have h1 : Set.Ioo m₀ R =ᵐ[volume] Set.Icc m₀ R := Ioo_ae_eq_Icc
            exact h1.mono fun t ht ↦ by simp only [Set.mem_inter_iff] at *; tauto
          rw [← MeasureTheory.setIntegral_congr_set hsub]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
            (hdecay_right t (hvm0 ▸ ht.2.1)).1 hvm0.symm
        linarith
      · exact hlt
    let w : ℝ := v - m₀
    have hw_pos : 0 < w := by linarith
    let K : ℕ := Nat.ceil ((R - m₀) / w) + 1
    let Bk (k : ℕ) : Set ℝ := Set.Icc (m₀ + (k : ℝ) * w) (m₀ + ((k + 1 : ℕ) : ℝ) * w)
    have hcover : E ∩ Set.Icc m₀ R ⊆ ⋃ k ∈ Finset.range K, (E ∩ Bk k ∩ Set.Icc m₀ R) := by
      intro t ⟨htE, htm0, htR⟩
      let k : ℕ := Nat.floor ((t - m₀) / w)
      have hkK : k < K := by
        have h1 : (k : ℝ) ≤ (t - m₀) / w := Nat.floor_le (div_nonneg (by linarith) hw_pos.le)
        have h2 : (t - m₀) / w ≤ (R - m₀) / w := div_le_div_of_nonneg_right (by linarith) hw_pos.le
        have h3 : (R - m₀) / w ≤ (Nat.ceil ((R - m₀) / w) : ℝ) := Nat.le_ceil _
        have h4 : k ≤ Nat.ceil ((R - m₀) / w) := by exact_mod_cast (h1.trans (h2.trans h3))
        omega
      refine Set.mem_biUnion (Finset.mem_range.2 hkK) ⟨⟨htE, ?_, ?_⟩, htm0, htR⟩
      · have h1 : (k : ℝ) ≤ (t - m₀) / w := Nat.floor_le (div_nonneg (by linarith) hw_pos.le)
        have h2 := (le_div_iff₀ hw_pos).1 h1
        linarith
      · have h1 : (t - m₀) / w < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hw_pos).1 h1
        push_cast; linarith
    have hsum_ge : δ / 2 ≤ ∑ k ∈ Finset.range K, ∫ t in E ∩ Bk k ∩ Set.Icc m₀ R, h t := by
      have h1 : ∫ t in E ∩ Set.Icc m₀ R, h t ≤
          ∫ t in ⋃ k ∈ Finset.range K, (E ∩ Bk k ∩ Set.Icc m₀ R), h t :=
        setIntegral_mono_set hh_integrable.integrableOn (ae_of_all _ hh_nn)
          (Filter.Eventually.of_forall hcover)
      have h2 : ∫ t in ⋃ k ∈ Finset.range K, (E ∩ Bk k ∩ Set.Icc m₀ R), h t ≤
          ∑ k ∈ Finset.range K, ∫ t in E ∩ Bk k ∩ Set.Icc m₀ R, h t :=
        setIntegral_biUnion_le_sum hh_integrable hh_nn (Finset.range K)
          (fun k ↦ E ∩ Bk k ∩ Set.Icc m₀ R) fun _ _ ↦
            (hE_closed.measurableSet.inter isClosed_Icc.measurableSet).inter
              isClosed_Icc.measurableSet
      linarith
    have hex_k : ∃ k ∈ Finset.range K,
        (δ / 4) * (1 / 2 : ℝ) ^ k ≤ ∫ t in E ∩ Bk k ∩ Set.Icc m₀ R, h t := by
      by_contra hall
      push Not at hall
      have hlt : ∑ k ∈ Finset.range K, ∫ t in E ∩ Bk k ∩ Set.Icc m₀ R, h t <
          ∑ k ∈ Finset.range K, (δ / 4) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) hall
      have hgeom : ∑ k ∈ Finset.range K, (δ / 4) * (1 / 2 : ℝ) ^ k < δ / 2 := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hsub : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
        rw [hsub]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
        nlinarith
      linarith
    obtain ⟨k, _, hk_mass⟩ := hex_k
    let F : Set ℝ := E ∩ Bk k ∩ Set.Icc m₀ R
    have hFcl : IsClosed F := (hE_closed.inter isClosed_Icc).inter isClosed_Icc
    have hFsub : F ⊆ Set.Icc m₀ R := Set.inter_subset_right
    have hFE : F ⊆ E := fun _ ht ↦ ht.1.1
    have hh_Bk : ∀ t ∈ F, h t ≤ 2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ)) := by
      intro t ht
      rcases k with _ | _ | m
      · have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
        nlinarith [hh_le_2c₀ t]
      · have he1 : Real.exp 1 * Real.exp (-(1 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        calc h t ≤ 2 * c₀ := hh_le_2c₀ t
          _ = 2 * c₀ * (Real.exp 1 * Real.exp (-(1 : ℝ))) := by rw [he1, mul_one]
          _ = 2 * c₀ * Real.exp 1 * Real.exp (-((1 : ℕ) : ℝ)) := by push_cast; ring
      · have hgt : v < t := by
          have h1 : m₀ + ((m + 2 : ℕ) : ℝ) * w ≤ t := ht.1.2.1
          have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
          dsimp [w] at h1
          nlinarith
        have hdec := (hdecay_right t hgt).2 hm0_lt_v
        have hexp_le : Real.exp (-((t - m₀) / w)) ≤ Real.exp (-((m + 2 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          rw [le_div_iff₀ hw_pos]
          have h1 : m₀ + ((m + 2 : ℕ) : ℝ) * w ≤ t := ht.1.2.1
          linarith
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        calc h t ≤ c₀ * Real.exp (-((t - m₀) / w)) := hdec
          _ ≤ c₀ * Real.exp (-((m + 2 : ℕ) : ℝ)) := by gcongr
          _ ≤ 2 * c₀ * Real.exp 1 * Real.exp (-((m + 2 : ℕ) : ℝ)) := by
              have hnn : 0 ≤ c₀ * Real.exp (-((m + 2 : ℕ) : ℝ)) := by positivity
              nlinarith
    have hF_fin : volume F ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hFsub) measure_Icc_lt_top)
    have hmass_ub : ∫ t in F, h t ≤
      (2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ))) * (volume F).toReal := by
      calc ∫ t in F, h t
          ≤ ∫ _t in F, (2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ))) := by
            refine setIntegral_mono_on hh_integrable.integrableOn
              (integrableOn_const hF_fin) hFcl.measurableSet hh_Bk
        _ = (2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ))) * (volume F).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    let L : ℝ := (δ / (8 * c₀ * Real.exp 1)) * (Real.exp 1 / 2) ^ k
    have hL_pos : 0 < L := by positivity
    have hL_le : L ≤ (volume F).toReal := by
      have hden_pos : 0 < 2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ)) := by positivity
      have h1 : (δ / 4) * (1 / 2 : ℝ) ^ k / (2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ))) ≤
          (volume F).toReal := (div_le_iff₀' hden_pos).2 (hk_mass.trans hmass_ub)
      have hL_eq : (δ / 4) * (1 / 2 : ℝ) ^ k / (2 * c₀ * Real.exp 1 * Real.exp (-(k : ℝ))) = L := by
        dsimp [L]
        rw [Real.exp_neg, div_pow, div_pow, one_pow, show Real.exp (k : ℝ) = Real.exp 1 ^ k by
          rw [← Real.exp_nat_mul, mul_one]]
        have hc0ne : c₀ ≠ 0 := hc₀_pos.ne'
        have he1ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp; norm_num
      rw [← hL_eq]; exact h1
    let D : ℝ := ((k : ℝ) + 2) * (v - u)
    have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (by linarith)
    have hDbound : ∀ t ∈ Set.Icc u v, ∀ y ∈ F, |t - y| ≤ D := by
      intro t ht y hy
      have hy_lo : m₀ ≤ y := hy.2.1
      have hy_hi : y ≤ m₀ + ((k + 1 : ℕ) : ℝ) * w := hy.1.2.2
      rw [abs_le]
      have hw_le : w ≤ v - u := by dsimp [w]; linarith
      constructor
      · have h1 : y - t ≤ (m₀ - u) + ((k : ℝ) + 1) * w := by push_cast at hy_hi; linarith [ht.1]
        have h2 : (m₀ - u) + ((k : ℝ) + 1) * w = (v - u) + (k : ℝ) * w := by dsimp [w]; ring
        have h3 : (v - u) + (k : ℝ) * w ≤ (v - u) + (k : ℝ) * (v - u) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        dsimp [D]; linarith
      · have h1 : t - y ≤ v - m₀ := by linarith [ht.2]
        have h2 : v - m₀ ≤ v - u := by linarith
        dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hratio : D / L ≤ 24 * Real.exp 2 / δ := by
      have hstep : D / L =
          (8 * Real.exp 1 / δ) * (c₀ * (v - u)) * (((k : ℝ) + 2) / (Real.exp 1 / 2) ^ k) := by
        dsimp [D, L]
        have hδne : δ ≠ 0 := hδ_pos.ne'
        have hc0ne : c₀ ≠ 0 := hc₀_pos.ne'
        have he1ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hpowne : (Real.exp 1 / 2) ^ k ≠ 0 := by positivity
        field_simp
      rw [hstep]
      have hk_ratio : ((k : ℝ) + 2) / (Real.exp 1 / 2) ^ k ≤ 3 :=
        (div_le_iff₀ (by positivity)).2 (nat_add_two_le_exp_div_two_pow k)
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      calc (8 * Real.exp 1 / δ) * (c₀ * (v - u)) * (((k : ℝ) + 2) / (Real.exp 1 / 2) ^ k)
          ≤ (8 * Real.exp 1 / δ) * Real.exp 1 * 3 := by gcongr
        _ = 24 * Real.exp 2 / δ := by rw [hexp2]; ring
    exact hfrom_block hm₀_Icc.2 hFcl hFsub hFE hL_pos hL_le hD_nn hDbound hratio
  -- Step 4: Combine `hint_total` and `hS_ub`.
  have hS_rpow : S ^ (1 / (d : ℝ)) ≤ α ^ (1 / (d : ℝ)) * (96 * Real.exp 3 / δ) := by
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h1 := Real.rpow_le_rpow hS_nn hS_ub (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [Real.mul_rpow hα.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hdne, Real.rpow_one] at h1
    exact h1
  have hint_rpow : (∫ t, |p.eval t| * h t) ^ (1 / (d : ℝ)) ≤
      (1 + 2 * Real.exp 1) * (8 * Real.exp 1 * (d : ℝ)) * S ^ (1 / (d : ℝ)) := by
    have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hnn : 0 ≤ ∫ t, |p.eval t| * h t :=
      integral_nonneg fun t ↦ mul_nonneg (abs_nonneg _) (hh_nn t)
    have h1 := Real.rpow_le_rpow hnn hint_total (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [Real.mul_rpow (by positivity) hS_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hdne,
        Real.rpow_one] at h1
    have hpow_le : (1 + 2 * Real.exp 1) ^ (1 / (d : ℝ)) ≤ 1 + 2 * Real.exp 1 := by
      have hge1 : 1 ≤ 1 + 2 * Real.exp 1 := by linarith [Real.exp_pos 1]
      have hexp1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
      calc (1 + 2 * Real.exp 1) ^ (1 / (d : ℝ)) ≤ (1 + 2 * Real.exp 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hexp1
        _ = 1 + 2 * Real.exp 1 := Real.rpow_one _
    calc (∫ t, |p.eval t| * h t) ^ (1 / (d : ℝ))
        ≤ (1 + 2 * Real.exp 1) ^ (1 / (d : ℝ)) * (8 * Real.exp 1 * (d : ℝ)) * S ^ (1 / (d : ℝ)) :=
          h1
      _ ≤ (1 + 2 * Real.exp 1) * (8 * Real.exp 1 * (d : ℝ)) * S ^ (1 / (d : ℝ)) := by gcongr
  have hconst : (1 + 2 * Real.exp 1) * (8 * Real.exp 1) * (96 * Real.exp 3) ≤ 500000 :=
    carberyWright_const_le
  have hprod : δ * (∫ t, |p.eval t| * h t) ^ (1 / (d : ℝ)) ≤
      (1 + 2 * Real.exp 1) * (8 * Real.exp 1) * (96 * Real.exp 3) * (d : ℝ) * α ^ (1 / (d : ℝ))
        := by
    calc δ * (∫ t, |p.eval t| * h t) ^ (1 / (d : ℝ))
        ≤ δ * ((1 + 2 * Real.exp 1) * (8 * Real.exp 1 * (d : ℝ)) *
            (α ^ (1 / (d : ℝ)) * (96 * Real.exp 3 / δ))) := by
          gcongr
          exact hint_rpow.trans (mul_le_mul_of_nonneg_left hS_rpow (by positivity))
      _ = (1 + 2 * Real.exp 1) * (8 * Real.exp 1) * (96 * Real.exp 3) * (d : ℝ) *
            α ^ (1 / (d : ℝ)) := by
          have hδne : δ ≠ 0 := hδ_pos.ne'
          field_simp
  exact hprod.trans (by gcongr)

/-- One-dimensional log-concave Carbery–Wright polynomial anti-concentration inequality:
for any bounded measurable log-concave probability density `h : ℝ → ℝ` supported on `[-R, R]`,
any univariate polynomial `p : ℝ[X]` of degree `≤ d` (`d ≥ 1`), and any `α > 0`:
`(∫ t in {t | |p.eval t| ≤ α}, h t) * (∫ t, |p.eval t| * h t) ^ (1 / d) ≤ 500000 * d * α ^ (1 / d)`.
-/
theorem carberyWright_one_dim {R : ℝ} {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ t, 0 ≤ h t)
    (hh_bdd : ∃ B : ℝ, ∀ t, h t ≤ B)
    (hh_supp : ∀ t, t ∉ Set.Icc (-R) R → h t = 0)
    (hh_lc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    (hh_int : ∫ t, h t = 1)
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} (hp : p.natDegree ≤ d) {α : ℝ} (hα : 0 < α) :
    (∫ t in {t : ℝ | |p.eval t| ≤ α}, h t) *
        (∫ t, |p.eval t| * h t) ^ (1 / (d : ℝ)) ≤
      500000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
  obtain ⟨B, hB⟩ := hh_bdd
  have hrange_bdd : BddAbove (Set.range h) := ⟨B, fun _ ⟨t, ht⟩ ↦ ht ▸ hB t⟩
  let M : ℝ := sSup (Set.range h)
  have hM_ge : ∀ t, h t ≤ M := fun t ↦ le_csSup hrange_bdd ⟨t, rfl⟩
  have hM_pos : 0 < M := by
    by_contra hnp
    have hM0 : M ≤ 0 := not_lt.1 hnp
    have hh0 : ∀ t, h t = 0 := fun t ↦ le_antisymm ((hM_ge t).trans hM0) (hh_nn t)
    simp [hh0] at hh_int
  have hex_m0 : ∃ m₀ : ℝ, M / 2 < h m₀ := by
    by_contra hall
    push Not at hall
    have hle : M ≤ M / 2 := csSup_le (Set.range_nonempty h) fun _ ⟨t, ht⟩ ↦ ht ▸ hall t
    linarith
  obtain ⟨m₀, hm₀⟩ := hex_m0
  have hc₀_pos : 0 < h m₀ := lt_trans (by linarith) hm₀
  have hh_le_2c₀ : ∀ t, h t ≤ 2 * h m₀ := fun t ↦ by linarith [hM_ge t]
  have hm₀_Icc : m₀ ∈ Set.Icc (-R) R := by
    by_contra hnot
    have := hh_supp m₀ hnot
    linarith
  have hh_integrable : Integrable h := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-R) R)]
    refine (IntegrableOn.of_bound measure_Icc_lt_top hh_meas.aestronglyMeasurable (2 * h m₀)
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hh_nn t)]; exact hh_le_2c₀ t)).union ?_
    exact (integrableOn_zero (μ := volume) (s := (Set.Icc (-R) R)ᶜ)).congr_fun
      (fun t ht ↦ (hh_supp t ht).symm) isClosed_Icc.measurableSet.compl
  let E : Set ℝ := {t : ℝ | |p.eval t| ≤ α}
  have hE_closed : IsClosed E := isClosed_le p.continuous.abs continuous_const
  have hsplit : (∫ t in E, h t) =
      (∫ t in E ∩ Set.Icc (-R) m₀, h t) + (∫ t in E ∩ Set.Icc m₀ R, h t) := by
    have h1 : (∫ t in E, h t) = ∫ t in E ∩ Set.Icc (-R) R, h t := by
      rw [← integral_indicator hE_closed.measurableSet,
        ← integral_indicator (hE_closed.measurableSet.inter isClosed_Icc.measurableSet)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases htI : t ∈ Set.Icc (-R) R
      · by_cases htE : t ∈ E <;> simp [Set.indicator, htE, htI]
      · simp [Set.indicator, htI, hh_supp t htI]
    have hunion : E ∩ Set.Icc (-R) R = (E ∩ Set.Icc (-R) m₀) ∪ (E ∩ Set.Icc m₀ R) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨htE, h1, h2⟩
        rcases le_or_gt t m₀ with htm | hmt
        · exact Or.inl ⟨htE, h1, htm⟩
        · exact Or.inr ⟨htE, hmt.le, h2⟩
      · rintro (⟨htE, h1, h2⟩ | ⟨htE, h1, h2⟩)
        · exact ⟨htE, h1, h2.trans hm₀_Icc.2⟩
        · exact ⟨htE, hm₀_Icc.1.trans h1, h2⟩
    have hae_disj : AEDisjoint volume (E ∩ Set.Icc (-R) m₀) (E ∩ Set.Icc m₀ R) := by
      change volume ((E ∩ Set.Icc (-R) m₀) ∩ (E ∩ Set.Icc m₀ R)) = 0
      refine measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := m₀))
      exact le_antisymm ht.1.2.2 ht.2.2.1
    rw [h1, hunion, setIntegral_union₀ hae_disj
      (hE_closed.measurableSet.inter isClosed_Icc.measurableSet).nullMeasurableSet
      hh_integrable.integrableOn hh_integrable.integrableOn]
  by_cases hright : (∫ t in E, h t) / 2 ≤ ∫ t in E ∩ Set.Icc m₀ R, h t
  · exact carberyWright_one_dim_right_half hh_meas hh_nn hh_supp hh_lc hh_int
      hc₀_pos hh_le_2c₀ hd hp hα hright
  · -- Reflect `t ↦ -t` and apply `carberyWright_one_dim_right_half` to `(h ∘ neg, p.comp (-X))`.
    have hleft : (∫ t in E, h t) / 2 ≤ ∫ t in E ∩ Set.Icc (-R) m₀, h t := by linarith
    let h' : ℝ → ℝ := fun t ↦ h (-t)
    let p' : ℝ[X] := p.comp (-X)
    have hp'_eval : ∀ t : ℝ, p'.eval t = p.eval (-t) := fun t ↦ by
      simp [p', Polynomial.eval_comp]
    have hp'_deg : p'.natDegree ≤ d := by
      calc p'.natDegree ≤ p.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul hp (by simp)
        _ = d := mul_one d
    have hh'_meas : Measurable h' := hh_meas.comp measurable_neg
    have hh'_nn : ∀ t, 0 ≤ h' t := fun t ↦ hh_nn (-t)
    have hh'_supp : ∀ t, t ∉ Set.Icc (-R) R → h' t = 0 := fun t ht ↦
      hh_supp (-t) fun hmem ↦ ht ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hh'_lc : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        h' x ^ a * h' y ^ b ≤ h' (a * x + b * y) := fun x y a b ha hb hab ↦ by
      dsimp [h']
      have h1 := hh_lc (-x) (-y) a b ha hb hab
      have heq : a * -x + b * -y = -(a * x + b * y) := by ring
      rwa [heq] at h1
    have hh'_int : ∫ t, h' t = 1 := by
      dsimp [h']; rw [integral_neg_eq_self]; exact hh_int
    have hE'_int : ∫ t in {t : ℝ | |p'.eval t| ≤ α}, h' t = ∫ t in E, h t := by
      have hmeas' : MeasurableSet {t : ℝ | |p'.eval t| ≤ α} :=
        (isClosed_le p'.continuous.abs continuous_const).measurableSet
      rw [← integral_indicator hmeas', ← integral_indicator hE_closed.measurableSet]
      have heq : (fun t ↦ ({t : ℝ | |p'.eval t| ≤ α}).indicator h' t) =
          fun t ↦ E.indicator h (-t) := by
        funext t
        by_cases ht : |p.eval (-t)| ≤ α <;> simp [Set.indicator, E, h', hp'_eval, ht]
      rw [heq, integral_neg_eq_self]
    have hph'_int : ∫ t, |p'.eval t| * h' t = ∫ t, |p.eval t| * h t := by
      have heq : (fun t ↦ |p'.eval t| * h' t) = fun t ↦ |p.eval (-t)| * h (-t) := by
        funext t; rw [hp'_eval]
      rw [heq]
      exact integral_neg_eq_self (fun t ↦ |p.eval t| * h t) volume
    have hright' : (∫ t in {t : ℝ | |p'.eval t| ≤ α}, h' t) / 2 ≤
        ∫ t in {t : ℝ | |p'.eval t| ≤ α} ∩ Set.Icc (-m₀) R, h' t := by
      rw [hE'_int]
      have heq_set : (∫ t in {t : ℝ | |p'.eval t| ≤ α} ∩ Set.Icc (-m₀) R, h' t) =
          ∫ t in E ∩ Set.Icc (-R) m₀, h t := by
        have hmeas1 : MeasurableSet ({t : ℝ | |p'.eval t| ≤ α} ∩ Set.Icc (-m₀) R) :=
          (isClosed_le p'.continuous.abs continuous_const).measurableSet.inter
            isClosed_Icc.measurableSet
        have hmeas2 : MeasurableSet (E ∩ Set.Icc (-R) m₀) :=
          hE_closed.measurableSet.inter isClosed_Icc.measurableSet
        rw [← integral_indicator hmeas1, ← integral_indicator hmeas2]
        have hind : (fun t ↦ ({t : ℝ | |p'.eval t| ≤ α} ∩ Set.Icc (-m₀) R).indicator h' t) =
            fun t ↦ (E ∩ Set.Icc (-R) m₀).indicator h (-t) := by
          funext t
          have hiff : (|p'.eval t| ≤ α ∧ -m₀ ≤ t ∧ t ≤ R) ↔
            (|p.eval (-t)| ≤ α ∧ -R ≤ -t ∧ -t ≤ m₀) := by
            rw [hp'_eval]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith,
              by linarith⟩
          by_cases hmem : |p'.eval t| ≤ α ∧ -m₀ ≤ t ∧ t ≤ R
          · have hmem2 := hiff.1 hmem
            simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, E, h',
              ite_eq_left hmem, ite_eq_left hmem2]
          · have hmem2 : ¬ (|p.eval (-t)| ≤ α ∧ -R ≤ -t ∧ -t ≤ m₀) := mt hiff.2 hmem
            simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, E, h',
              ite_eq_right hmem, ite_eq_right hmem2]
        rw [hind, integral_neg_eq_self]
      rw [heq_set]
      exact hleft
    have hres := carberyWright_one_dim_right_half hh'_meas hh'_nn hh'_supp hh'_lc hh'_int
      (m₀ := -m₀) (by simp [h', hc₀_pos]) (fun t ↦ by simp [h', hh_le_2c₀ (-t)])
      hd hp'_deg hα hright'
    rwa [hE'_int, hph'_int] at hres

end OneDimHelpers

end CslibFrontier.Analysis
