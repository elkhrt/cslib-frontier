module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.MinEntropy.Flat
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier Uniformity Bounds for Sums of Independent Variables on `ZMod p`

Additive characters on `ZMod p` and quantitative Fourier-analytic convergence bounds for
sums of independent `ZMod p`-valued random variables:

* `CslibFrontier.Probability.zmodChar`: additive character `χ_a(x) = exp (2 π i * (a * x).val / p)`.
* `CslibFrontier.Probability.sum_zmodChar`: character orthogonality on `ZMod p`.
* `CslibFrontier.Probability.fourier_coeff_le_of_max_le_half`: for prime `p ≥ 3` and any
  distribution `ν : PMF (ZMod p)` with maximum point mass at most `1 / 2`, every nontrivial
  Fourier coefficient satisfies `‖E[χ_a(X)]‖ ≤ exp (-2 / p ^ 2)`, proved via convex
  decomposition into 2-flat uniform distributions.
* `CslibFrontier.Probability.fourier_sum_indep_bound`: if `X_1, ..., X_k` are independent on
  `ZMod p` (`p ≥ 3` prime) and a subset `G` of coordinates has max point mass at most `1 / 2`,
  then for every `z : ZMod p`, `|Pr[∑ X_j = z] - 1 / p| ≤ exp (-2 * G.card / p ^ 2)`.
-/

open scoped BigOperators ENNReal
open Cslib.Probability

namespace CslibFrontier.Probability

/-- Additive character `χ_a(x) = exp (2 π i * (a * x).val / p)` on `ZMod p`. -/
public noncomputable def zmodChar (p : ℕ) (a x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((a * x).val : ℕ) : ℂ) / (p : ℂ))

private theorem zmodChar_add {p : ℕ} [NeZero p] (a x y : ZMod p) :
    zmodChar p a (x + y) = zmodChar p a x * zmodChar p a y := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmod : ((a * (x + y)).val : ℤ) ≡ ((a * x).val : ℤ) + ((a * y).val : ℤ) [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [mul_add]
  obtain ⟨q, hq⟩ := (Int.ModEq.symm hmod).dvd
  have hdiff : (((a * (x + y)).val : ℕ) : ℂ) -
      ((((a * x).val : ℕ) : ℂ) + (((a * y).val : ℕ) : ℂ)) = (q : ℂ) * (p : ℂ) := by
    have hq' : ((a * (x + y)).val : ℤ) - (((a * x).val : ℤ) + ((a * y).val : ℤ)) =
        (p : ℤ) * q := by linarith
    have hqC : ((((a * (x + y)).val : ℤ) -
        (((a * x).val : ℤ) + ((a * y).val : ℤ)) : ℤ) : ℂ) = (((p : ℤ) * q : ℤ) : ℂ) := by
      exact_mod_cast hq'
    push_cast at hqC
    linear_combination hqC
  have hexp : 2 * ↑Real.pi * Complex.I * ↑(a * (x + y)).val / ↑p =
      (2 * ↑Real.pi * Complex.I * ↑(a * x).val / ↑p +
       2 * ↑Real.pi * Complex.I * ↑(a * y).val / ↑p) + (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hnum : 2 * ↑Real.pi * Complex.I * ↑(a * (x + y)).val =
        2 * ↑Real.pi * Complex.I * ↑(a * x).val +
        2 * ↑Real.pi * Complex.I * ↑(a * y).val +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑p := by
      linear_combination 2 * ↑Real.pi * Complex.I * hdiff
    calc 2 * ↑Real.pi * Complex.I * ↑(a * (x + y)).val / ↑p
        = (2 * ↑Real.pi * Complex.I * ↑(a * x).val +
           2 * ↑Real.pi * Complex.I * ↑(a * y).val +
           (q : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑p) / ↑p := by rw [hnum]
      _ = (2 * ↑Real.pi * Complex.I * ↑(a * x).val / ↑p +
           2 * ↑Real.pi * Complex.I * ↑(a * y).val / ↑p) +
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hp]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem zmodChar_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (a : ZMod p)
    (f : ι → ZMod p) :
    zmodChar p a (∑ i ∈ s, f i) = ∏ i ∈ s, zmodChar p a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodChar]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodChar_add, ih]

private theorem zmodChar_zero_left (p : ℕ) (x : ZMod p) : zmodChar p 0 x = 1 := by
  simp [zmodChar]

private theorem zmodChar_zero_right (p : ℕ) (a : ZMod p) : zmodChar p a 0 = 1 := by
  simp [zmodChar]

private theorem zmodChar_norm (p : ℕ) (a x : ZMod p) : ‖zmodChar p a x‖ = 1 := by
  unfold zmodChar
  have harg : (2 * ↑Real.pi * Complex.I * ↑(a * x).val / ↑p : ℂ) =
      ((2 * Real.pi * ((a * x).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem zmodChar_comm (p : ℕ) (a x : ZMod p) : zmodChar p a x = zmodChar p x a := by
  simp [zmodChar, mul_comm]

/-- Character orthogonality on `ZMod p`: `∑ a : ZMod p, χ_a(z) = if z = 0 then p else 0`. -/
public theorem sum_zmodChar {p : ℕ} [NeZero p] (z : ZMod p) :
    (∑ a : ZMod p, zmodChar p a z) = if z = 0 then (p : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, zmodChar_zero_right, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [hz, ↓reduceIte]
    have hshift : zmodChar p 1 z * (∑ a : ZMod p, zmodChar p a z) =
        ∑ a : ZMod p, zmodChar p a z := by
      rw [Finset.mul_sum]
      calc ∑ a : ZMod p, zmodChar p 1 z * zmodChar p a z
          = ∑ a : ZMod p, zmodChar p (1 + a) z := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [zmodChar_comm p (1 + a) z, zmodChar_add, zmodChar_comm p z 1,
                zmodChar_comm p z a]
        _ = ∑ a : ZMod p, zmodChar p a z :=
              Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ (fun _ => rfl)
    have hne1 : zmodChar p 1 z ≠ 1 := by
      intro heq
      unfold zmodChar at heq
      rw [one_mul, Complex.exp_eq_one_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      have h1 : (((z.val : ℕ) : ℂ) / (p : ℂ)) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * ↑Real.pi * Complex.I * (↑z.val / ↑p)
            = 2 * ↑Real.pi * Complex.I * ↑z.val / ↑p := by ring
          _ = ↑n * (2 * ↑Real.pi * Complex.I) := hn
          _ = 2 * ↑Real.pi * Complex.I * ↑n := by ring
      have h2 : (z.val : ℤ) = n * (p : ℤ) := by
        have h3 : (↑z.val : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp).mp h1
        exact_mod_cast h3
      have hz0 : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).mp h)
      have hzlt : z.val < p := ZMod.val_lt z
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast NeZero.pos p
      have hlt_np : (0 : ℤ) < n * (p : ℤ) := by omega
      have hnp_lt : n * (p : ℤ) < (p : ℤ) := by omega
      have hn1 : 1 ≤ n := by nlinarith
      nlinarith
    have h0 : (zmodChar p 1 z - 1) * (∑ a : ZMod p, zmodChar p a z) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

/-- Elementary trigonometric bound: for `p ≥ 3` and `1 ≤ r ≤ p - 1`,
`‖(1 + exp (2 π i r / p)) / 2‖ ≤ exp (-2 / p ^ 2)`. -/
private theorem norm_half_one_add_exp_le {p r : ℕ} (hp : 3 ≤ p) (hr1 : 1 ≤ r) (hrp : r < p) :
    ‖(1 + Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ) / (p : ℂ))) / 2‖ ≤
      Real.exp (-2 / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set θ : ℝ := Real.pi * (r : ℝ) / (p : ℝ)
  have hnorm_eq : ‖(1 + Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ) / (p : ℂ))) / 2‖ =
      |Real.cos θ| := by
    have hfac : (1 + Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ) / (p : ℂ))) / 2 =
        Complex.exp ((θ : ℂ) * Complex.I) * ((Real.cos θ : ℝ) : ℂ) := by
      have h2θ : (2 * ↑Real.pi * Complex.I * (r : ℂ) / (p : ℂ) : ℂ) =
          (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [h2θ, Complex.exp_add, Complex.ofReal_cos, Complex.cos]
      have hneg : Complex.exp (-((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hmul : Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) =
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) + 1 := by
        rw [neg_mul, mul_add, mul_comm (Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp (-((θ : ℂ) * Complex.I))), hneg]
      rw [← mul_div_assoc, hmul, add_comm]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have hcos_le : |Real.cos θ| ≤ Real.cos (Real.pi / (p : ℝ)) := by
    set r' : ℕ := min r (p - r)
    have hr'1 : 1 ≤ r' := le_min hr1 (by omega)
    have hθ' : |Real.cos θ| = Real.cos (Real.pi * (r' : ℝ) / (p : ℝ)) := by
      by_cases hle : r ≤ p - r
      · have hr'_eq : r' = r := min_eq_left hle
        rw [hr'_eq]
        have hpi2 : θ ≤ Real.pi / 2 := by
          dsimp only [θ]; rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
          have : 2 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ p)
          nlinarith [Real.pi_pos]
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by
          have : 0 ≤ θ := by positivity
          linarith [Real.pi_pos], hpi2⟩)
      · have hr'_eq : r' = p - r := min_eq_right (by omega)
        rw [hr'_eq]
        have hsub : Real.pi * ((p - r : ℕ) : ℝ) / (p : ℝ) = Real.pi - θ := by
          have : ((p - r : ℕ) : ℝ) = (p : ℝ) - (r : ℝ) := Nat.cast_sub hrp.le
          rw [this]; dsimp only [θ]; field_simp [hp_pos.ne']
        rw [hsub, Real.cos_pi_sub, ← abs_neg]
        have hpi2 : Real.pi - θ ≤ Real.pi / 2 := by
          rw [← hsub, div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
          have : 2 * ((p - r : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * (p - r) ≤ p)
          nlinarith [Real.pi_pos]
        have hnn : 0 ≤ -Real.cos θ := by
          rw [← Real.cos_pi_sub]
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, hpi2⟩
          have : 0 ≤ Real.pi - θ := by rw [← hsub]; positivity
          linarith [Real.pi_pos]
        exact abs_of_nonneg hnn
    rw [hθ']
    refine Real.antitoneOn_cos ?_ ?_ ?_
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hp_pos]
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hp_pos]
      have hr'p : (r' : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : r' ≤ p)
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hp_pos hp_pos]
      have hr'1R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      have : Real.pi * 1 ≤ Real.pi * (r' : ℝ) :=
        mul_le_mul_of_nonneg_left hr'1R Real.pi_pos.le
      nlinarith [hp_pos]
  have hsin : 1 / (p : ℝ) ≤ Real.sin (Real.pi / (2 * (p : ℝ))) := by
    have hle_pi2 : Real.pi / (2 * (p : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hbound := Real.mul_le_sin (x := Real.pi / (2 * (p : ℝ))) (by positivity) hle_pi2
    have hsimp : 2 / Real.pi * (Real.pi / (2 * (p : ℝ))) = 1 / (p : ℝ) := by
      field_simp [Real.pi_ne_zero, hp_pos.ne']
    linarith
  have hcos_eq : Real.cos (Real.pi / (p : ℝ)) =
      1 - 2 * Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2 := by
    have h2 : Real.pi / (p : ℝ) = 2 * (Real.pi / (2 * (p : ℝ))) := by ring
    rw [h2, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (2 * (p : ℝ)))
    linarith
  have hsq : (1 / (p : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have h1 : Real.cos (Real.pi / (p : ℝ)) ≤ -2 / (p : ℝ) ^ 2 + 1 := by
    rw [hcos_eq]
    have hsq' : 1 / (p : ℝ) ^ 2 ≤ Real.sin (Real.pi / (2 * (p : ℝ))) ^ 2 := by
      simpa only [one_div, inv_pow] using hsq
    have : -2 / (p : ℝ) ^ 2 = -(2 * (1 / (p : ℝ) ^ 2)) := by ring
    linarith
  exact hcos_le.trans (h1.trans (Real.add_one_le_exp (-2 / (p : ℝ) ^ 2)))

/-- Single-variable Fourier decay on `ZMod p` (`p ≥ 3` prime): if `ν : PMF (ZMod p)` has every
point mass `≤ 1 / 2`, then for every nonzero `a : ZMod p`,
`‖∑ x, (ν x).toReal * χ_a(x)‖ ≤ exp (-2 / p ^ 2)`. -/
public theorem fourier_coeff_le_of_max_le_half {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (ν : PMF (ZMod p)) (hν : ∀ x : ZMod p, (ν x).toReal ≤ 1 / 2)
    {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ((ν x).toReal : ℂ) * zmodChar p a x‖ ≤ Real.exp (-2 / (p : ℝ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hν' : ∀ x : ZMod p, (ν x).toReal ≤ ((2 : ℕ) : ℝ)⁻¹ := by
    intro x; simpa [one_div] using hν x
  obtain ⟨mix, hmix⟩ := PMF.exists_eq_bind_uniformOfFinset ν (K := 2) (by norm_num) hν'
  have hflat : ∀ S : {S : Finset (ZMod p) // S.card = 2},
      ‖∑ x : ZMod p,
        ((PMF.uniformOfFinset S.1 (Finset.card_ne_zero.mp (S.2.trans_ne (by norm_num)))
          x).toReal : ℂ) * zmodChar p a x‖ ≤ Real.exp (-2 / (p : ℝ) ^ 2) := by
    intro ⟨S, hS⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
    have hsum : (∑ x : ZMod p,
        ((PMF.uniformOfFinset {u, v} (by simp) x).toReal : ℂ) * zmodChar p a x) =
        zmodChar p a u * ((1 + zmodChar p a (v - u)) / 2) := by
      have hpair : ∑ x : ZMod p,
          ((PMF.uniformOfFinset {u, v} (by simp) x).toReal : ℂ) * zmodChar p a x =
          (1 / 2 : ℂ) * zmodChar p a u + (1 / 2 : ℂ) * zmodChar p a v := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (ZMod p)))]
        · rw [Finset.sum_pair huv]
          simp [PMF.uniformOfFinset_apply, Finset.card_pair huv]
        · intro x _ hx
          simp [PMF.uniformOfFinset_apply, hx]
      rw [hpair, mul_div_assoc', mul_add, mul_one, ← zmodChar_add, add_sub_cancel]
      ring
    rw [hsum, norm_mul, zmodChar_norm, one_mul]
    have hne : a * (v - u) ≠ 0 := by
      intro h0
      have hcast : ((a.val * (v - u).val : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h0]
      rcases hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast) with h1 | h2
      · exact ha ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)))
      · exact (sub_ne_zero.mpr huv.symm)
          ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)))
    have hr1 : 1 ≤ (a * (v - u)).val :=
      Nat.pos_of_ne_zero fun h => hne ((ZMod.val_eq_zero _).mp h)
    have hrp : (a * (v - u)).val < p := ZMod.val_lt _
    exact norm_half_one_add_exp_le hp3 hr1 hrp
  have hdecomp : (∑ x : ZMod p, ((ν x).toReal : ℂ) * zmodChar p a x) =
      ∑ S : {S : Finset (ZMod p) // S.card = 2}, ((mix S).toReal : ℂ) *
        ∑ x : ZMod p,
          ((PMF.uniformOfFinset S.1 (Finset.card_ne_zero.mp (S.2.trans_ne (by norm_num)))
            x).toReal : ℂ) * zmodChar p a x := by
    have hpt : ∀ x : ZMod p, (ν x).toReal =
        ∑ S : {S : Finset (ZMod p) // S.card = 2}, (mix S).toReal *
          (PMF.uniformOfFinset S.1 (Finset.card_ne_zero.mp (S.2.trans_ne (by norm_num)))
            x).toReal := by
      intro x
      rw [hmix, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun S _ => ENNReal.toReal_mul
    simp_rw [hpt, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hdecomp]
  calc ‖∑ S : {S : Finset (ZMod p) // S.card = 2}, ((mix S).toReal : ℂ) * _‖
      ≤ ∑ S : {S : Finset (ZMod p) // S.card = 2}, ‖((mix S).toReal : ℂ) * _‖ := norm_sum_le _ _
    _ ≤ ∑ S : {S : Finset (ZMod p) // S.card = 2},
          (mix S).toReal * Real.exp (-2 / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hflat S) ENNReal.toReal_nonneg
    _ = (∑ S : {S : Finset (ZMod p) // S.card = 2}, (mix S).toReal) *
          Real.exp (-2 / (p : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = Real.exp (-2 / (p : ℝ) ^ 2) := by
        have hsum1 : (∑ S : {S : Finset (ZMod p) // S.card = 2}, (mix S).toReal) = 1 := by
          rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
            show (∑ S, mix S) = 1 by simpa only [tsum_fintype] using mix.tsum_coe,
            ENNReal.toReal_one]
        rw [hsum1, one_mul]

/-- **Fourier uniformity bound for sums of independent variables on `ZMod p`:**
Let `p ≥ 3` be prime, let `ν : Fin k → PMF (ZMod p)` be independent distributions, and let
`G ⊆ Finset.univ` be a set of indices such that `∀ j ∈ G, ∀ x, (ν j x).toReal ≤ 1 / 2`.
Then for every `z : ZMod p`,
`|(PMF.pi ν).map (fun x => ∑ j, x j) z - 1 / p| ≤ exp (-2 * G.card / p ^ 2)`. -/
public theorem fourier_sum_indep_bound {k p : ℕ} [NeZero p] (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (ν : Fin k → PMF (ZMod p)) (G : Finset (Fin k))
    (hG : ∀ j ∈ G, ∀ x : ZMod p, (ν j x).toReal ≤ 1 / 2) (z : ZMod p) :
    |((((PMF.pi ν).map fun x => ∑ j : Fin k, x j) z).toReal) - (p : ℝ)⁻¹| ≤
      Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hinv : ((((PMF.pi ν).map fun x => ∑ j : Fin k, x j) z).toReal : ℂ) =
      ((p : ℂ)⁻¹) * ∑ a : ZMod p, zmodChar p a (-z) *
        ∏ j : Fin k, ∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x := by
    have hprod_expand : ∀ a : ZMod p,
        (∏ j : Fin k, ∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x) =
        ∑ x : Fin k → ZMod p, ((PMF.pi ν x).toReal : ℂ) * zmodChar p a (∑ j : Fin k, x j) := by
      intro a
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib, zmodChar_sum]
      congr 1
      rw [PMF.pi_apply, ENNReal.toReal_prod, Complex.ofReal_prod]
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ x : Fin k → ZMod p,
        (p : ℂ)⁻¹ * ∑ a : ZMod p, zmodChar p a (-z) *
          (((PMF.pi ν x).toReal : ℂ) * zmodChar p a (∑ j : Fin k, x j)) =
        if z = ∑ j : Fin k, x j then ((PMF.pi ν x).toReal : ℂ) else 0 := by
      intro x
      have hcomb : (∑ a : ZMod p, zmodChar p a (-z) *
          (((PMF.pi ν x).toReal : ℂ) * zmodChar p a (∑ j : Fin k, x j))) =
          ((PMF.pi ν x).toReal : ℂ) * ∑ a : ZMod p, zmodChar p a ((∑ j : Fin k, x j) - z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sub_eq_add_neg, zmodChar_add]; ring
      rw [hcomb, sum_zmodChar]
      by_cases heq : z = ∑ j : Fin k, x j
      · simp only [heq, sub_self, ↓reduceIte]
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hpC]
      · have h0 : (∑ j : Fin k, x j) - z ≠ 0 := fun h => heq (sub_eq_zero.mp h).symm
        simp only [heq, h0, ↓reduceIte, mul_zero]
    have hinner : (∑ x : Fin k → ZMod p, ∑ a : ZMod p,
        (p : ℂ)⁻¹ * (zmodChar p a (-z) *
          (((PMF.pi ν x).toReal : ℂ) * zmodChar p a (∑ j : Fin k, x j)))) =
        ∑ x : Fin k → ZMod p,
          if z = ∑ j : Fin k, x j then ((PMF.pi ν x).toReal : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      exact hpt x
    rw [hinner]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hterm0 : zmodChar p 0 (-z) *
      (∏ j : Fin k, ∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p 0 x) = 1 := by
    rw [zmodChar_zero_left, one_mul]
    refine Finset.prod_eq_one fun j _ => ?_
    simp_rw [zmodChar_zero_left, mul_one, ← Complex.ofReal_sum]
    have h1 : (∑ x : ZMod p, (ν j x).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
        show (∑ x, ν j x) = 1 by simpa only [tsum_fintype] using (ν j).tsum_coe, ENNReal.toReal_one]
    rw [h1, Complex.ofReal_one]
  have hsub : ((((PMF.pi ν).map fun x => ∑ j : Fin k, x j) z).toReal - (p : ℝ)⁻¹ : ℂ) =
      (p : ℂ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodChar p a (-z) *
        ∏ j : Fin k, ∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x := by
    rw [hinv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hterm0, mul_add, mul_one]
    push_cast; ring
  have hnorm_eq : |((((PMF.pi ν).map fun x => ∑ j : Fin k, x j) z).toReal) - (p : ℝ)⁻¹| =
      ‖((((PMF.pi ν).map fun x => ∑ j : Fin k, x j) z).toReal - (p : ℝ)⁻¹ : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hsub, norm_mul, norm_inv, Complex.norm_natCast]
  have hpt_bd : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ‖zmodChar p a (-z) * ∏ j : Fin k, ∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖ ≤
        Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    rw [norm_mul, zmodChar_norm, one_mul, norm_prod]
    have htriv : ∀ j : Fin k, ‖∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖ ≤ 1 := by
      intro j
      calc ‖∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖
          ≤ ∑ x : ZMod p, ‖((ν j x).toReal : ℂ) * zmodChar p a x‖ := norm_sum_le _ _
        _ = ∑ x : ZMod p, (ν j x).toReal := Finset.sum_congr rfl fun x _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
              zmodChar_norm, mul_one]
        _ = 1 := by
            rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
              show (∑ x, ν j x) = 1 by simpa only [tsum_fintype] using (ν j).tsum_coe,
              ENNReal.toReal_one]
    calc ∏ j : Fin k, ‖∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖
        = (∏ j ∈ G, ‖∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖) *
          (∏ j ∈ Finset.univ \ G, ‖∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ G)]
      _ ≤ (∏ _j ∈ G, Real.exp (-2 / (p : ℝ) ^ 2)) * (∏ _j ∈ Finset.univ \ G, (1 : ℝ)) :=
          mul_le_mul
            (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun j hj => fourier_coeff_le_of_max_le_half hp hp3 (ν j) (hG j hj) ha0))
            (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => htriv j))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
          congr 1; ring
  calc (p : ℝ)⁻¹ * ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), _‖
      ≤ (p : ℝ)⁻¹ * ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          ‖zmodChar p a (-z) *
            ∏ j : Fin k, ∑ x : ZMod p, ((ν j x).toReal : ℂ) * zmodChar p a x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ _a ∈ Finset.univ.erase (0 : ZMod p),
          Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_bd) (by positivity)
    _ = ((p - 1 : ℕ) : ℝ) / (p : ℝ) * Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul]; ring
    _ ≤ 1 * Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_one hp_pos]; exact_mod_cast Nat.sub_le p 1
    _ = Real.exp (-2 * (G.card : ℝ) / (p : ℝ) ^ 2) := one_mul _

end CslibFrontier.Probability
