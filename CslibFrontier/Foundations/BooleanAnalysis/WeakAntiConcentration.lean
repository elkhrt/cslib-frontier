module

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Data.Finset.Piecewise
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Weak Anti-Concentration and Random-Restriction Moments on the Boolean Cube

Establishes one-sided weak anti-concentration for nonzero mean-zero low-degree Boolean polynomials
and `L²` moment bounds for coordinate influences and variance under uniform random restrictions.

## Main results

* `CslibFrontier.BooleanAnalysis.lpNorm_two_add_le`,
  `CslibFrontier.BooleanAnalysis.lpNorm_two_sum_le`: triangle inequality for `lpNorm 2` on finite
  types.
* `CslibFrontier.BooleanAnalysis.dens_gt_mul_lpNorm_two_of_lowDegree`: every nonzero mean-zero
  real function `p` of degree at most `d` on the Boolean cube satisfies
  `(120 : ℝ)⁻¹ ^ d < dens {x | (120 : ℝ)⁻¹ ^ d * lpNorm 2 p < p x}`.
* `CslibFrontier.BooleanAnalysis.expect_influence_piecewise_eq`: for any coordinate `l ∈ J`, the
  expected influence of `l` under a uniform random restriction fixing `Jᶜ` equals `influence l p`.
* `CslibFrontier.BooleanAnalysis.lpNorm_two_sq_le_three_pow_mul_expect_sq`: for any degree-`d`
  Boolean polynomial `g`, `lpNorm 2 (fun x ↦ g x ^ 2) ≤ 3 ^ d * 𝔼 x, g x ^ 2`.
* `CslibFrontier.BooleanAnalysis.lpNorm_two_influence_piecewise_le`: `L²` bound on the influence
  of an unrestricted coordinate under a uniform random restriction.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

section WeakAntiConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Triangle inequality for `lpNorm 2` of two functions on a finite type. -/
theorem lpNorm_two_add_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    lpNorm 2 (fun x ↦ f x + g x) ≤ lpNorm 2 f + lpNorm 2 g := by
  have h1 : lpNorm 2 (fun x ↦ f x + g x) ^ 2 ≤ (lpNorm 2 f + lpNorm 2 g) ^ 2 := by
    rw [lpNorm_two_sq, add_sq, lpNorm_two_sq, lpNorm_two_sq]
    have hexp : 𝔼 x, (f x + g x) ^ 2 = (𝔼 x, f x ^ 2) + 2 * (𝔼 x, f x * g x) + 𝔼 x, g x ^ 2 := by
      calc 𝔼 x, (f x + g x) ^ 2
          = 𝔼 x, (f x ^ 2 + 2 * (f x * g x) + g x ^ 2) :=
            expect_congr rfl fun x _ ↦ by ring
        _ = (𝔼 x, (f x ^ 2 + 2 * (f x * g x))) + 𝔼 x, g x ^ 2 := expect_add_distrib _ _ _
        _ = (𝔼 x, f x ^ 2) + 2 * (𝔼 x, f x * g x) + 𝔼 x, g x ^ 2 := by
            rw [expect_add_distrib, ← mul_expect]
    have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ f g
    rw [← lpNorm_two, ← lpNorm_two] at hcs
    linarith
  have hnn : 0 ≤ lpNorm 2 f + lpNorm 2 g := add_nonneg (lpNorm_nonneg 2 f) (lpNorm_nonneg 2 g)
  nlinarith [lpNorm_nonneg 2 (fun x ↦ f x + g x)]

/-- Triangle inequality for `lpNorm 2` of a finite sum of functions on a finite type. -/
theorem lpNorm_two_sum_le {α β : Type*} [Fintype α] (s : Finset β)
    (f : β → α → ℝ) :
    lpNorm 2 (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lpNorm 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm_two]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (lpNorm_two_add_le (f a) (fun x ↦ ∑ i ∈ t, f i x)).trans (add_le_add le_rfl ih)

/-- One-sided weak anti-concentration on the Boolean cube: any nonzero mean-zero polynomial `p` of
degree at most `d` exceeds `(120 : ℝ)⁻¹ ^ d * ‖p‖_2` on a fraction strictly greater than
`(120 : ℝ)⁻¹ ^ d` of the cube. -/
theorem dens_gt_mul_lpNorm_two_of_lowDegree {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) (hp0 : p ≠ 0) (hmean : 𝔼 x, p x = 0) :
    (120 : ℝ)⁻¹ ^ d <
      (dens ({x : ι → Bool | (120 : ℝ)⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) := by
  classical
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    have hconst : ∀ x, p x = 0 := fun x ↦ by
      rw [← sum_fourierCoeff_mul_chi p x]
      rw [Finset.sum_eq_single ∅]
      · simp only [chi_empty, mul_one, fourierCoeff]
        simpa [chi_empty] using hmean
      · intro S _ hS
        have hpos : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)
        rw [fourierCoeff_eq_zero_of_mem_lowDegree hp hpos, zero_mul]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    exact hp0 (funext hconst)
  let Z : (ι → Bool) → ℝ := fun x ↦ max (p x) 0
  have hZ_nonneg : ∀ x, 0 ≤ Z x := fun x ↦ le_max_right _ _
  have hZ_eq : ∀ x, Z x = (|p x| + p x) / 2 := fun x ↦ by
    by_cases hx : 0 ≤ p x
    · simp only [Z, max_eq_left hx, abs_of_nonneg hx]; ring
    · simp only [Z, max_eq_right (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hx)]; ring
  have hEZ : 𝔼 x, Z x = lpNorm 1 p / 2 := by
    rw [expect_congr rfl fun x _ ↦ hZ_eq x, ← expect_div, expect_add_distrib, hmean, add_zero,
      lpNorm_one]
  have hL2_pos : 0 < lpNorm 2 p := by
    rw [lpNorm_two]
    exact Real.sqrt_pos.2 (Fintype.expect_sq_pos hp0)
  have hL1 : lpNorm 2 p ≤ Real.exp d * lpNorm 1 p := lpNorm_two_le_exp_mul_lpNorm_one hp
  have hEZ_lb : lpNorm 2 p ≤ 2 * Real.exp d * 𝔼 x, Z x := by rw [hEZ]; linarith
  have hEZ_pos : 0 < 𝔼 x, Z x := by
    have : 0 < 2 * Real.exp d * 𝔼 x, Z x := lt_of_lt_of_le hL2_pos hEZ_lb
    have hexp : 0 < 2 * Real.exp d := by positivity
    nlinarith
  have hZ_sq : 𝔼 x, Z x ^ 2 ≤ lpNorm 2 p ^ 2 := by
    rw [lpNorm_two_sq]
    refine expect_le_expect fun x _ ↦ ?_
    have hle : Z x ≤ |p x| := by rw [hZ_eq]; linarith [le_abs_self (p x)]
    nlinarith [hZ_nonneg x, sq_abs (p x)]
  let A : Finset (ι → Bool) := Finset.univ.filter fun x ↦ (𝔼 y, Z y) / 2 < Z x
  let E : (ι → Bool) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have hpt : ∀ x, Z x ≤ (𝔼 y, Z y) / 2 + E x * Z x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [E, hx, ↓reduceIte, one_mul]; linarith
    · have hle : Z x ≤ (𝔼 y, Z y) / 2 := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact hx
      simp only [E, hx, ↓reduceIte, zero_mul, add_zero]
      exact hle
  have hEZ_half : (𝔼 y, Z y) / 2 ≤ 𝔼 x, E x * Z x := by
    have h1 := expect_le_expect (s := Finset.univ) fun x _ ↦ hpt x
    rw [expect_add_distrib, Fintype.expect_const] at h1
    linarith
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ E Z
  have hE2 : 𝔼 x, E x ^ 2 = (dens A : ℝ) := Fintype.expect_boole_mem_sq A
  have hdensA_lb : ((𝔼 y, Z y) / 2) ^ 2 ≤ (dens A : ℝ) * lpNorm 2 p ^ 2 := by
    have hsq : ((𝔼 y, Z y) / 2) ^ 2 ≤ (𝔼 x, E x * Z x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEZ_half 2
    have hcs_sq : (𝔼 x, E x * Z x) ^ 2 ≤ (𝔼 x, E x ^ 2) * (𝔼 x, Z x ^ 2) := by
      have h0 : 0 ≤ 𝔼 x, E x * Z x := by linarith
      have h1 := pow_le_pow_left₀ h0 hcs 2
      rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact h1
    rw [hE2] at hcs_sq
    calc ((𝔼 y, Z y) / 2) ^ 2 ≤ (dens A : ℝ) * (𝔼 x, Z x ^ 2) := hsq.trans hcs_sq
      _ ≤ (dens A : ℝ) * lpNorm 2 p ^ 2 := by gcongr
  have hdensA_exp : 1 / (16 * Real.exp (2 * (d : ℝ))) ≤ (dens A : ℝ) := by
    have hsq_lb : lpNorm 2 p ^ 2 ≤ (2 * Real.exp d) ^ 2 * (𝔼 x, Z x) ^ 2 := by
      have h := pow_le_pow_left₀ hL2_pos.le hEZ_lb 2
      rwa [mul_pow] at h
    have hexp2 : Real.exp (d : ℝ) ^ 2 = Real.exp (2 * (d : ℝ)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h16 : lpNorm 2 p ^ 2 ≤ 16 * Real.exp (2 * (d : ℝ)) * (dens A : ℝ) * lpNorm 2 p ^ 2 := by
      have h4 : (𝔼 y, Z y) ^ 2 ≤ 4 * ((dens A : ℝ) * lpNorm 2 p ^ 2) := by linarith
      have hnn : 0 ≤ (2 * Real.exp d) ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_left h4 hnn
      have h6 : (2 * Real.exp d) ^ 2 * (4 * ((dens A : ℝ) * lpNorm 2 p ^ 2)) =
          16 * Real.exp (2 * (d : ℝ)) * (dens A : ℝ) * lpNorm 2 p ^ 2 := by
        rw [mul_pow, hexp2]; ring
      linarith
    have hdiv : 1 ≤ 16 * Real.exp (2 * (d : ℝ)) * (dens A : ℝ) := by
      nlinarith [sq_pos_of_pos hL2_pos]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h120_gt_exp2 : 16 * Real.exp 2 < (120 : ℝ) := by
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [he2]; nlinarith [Real.exp_pos 1]
  have hpow_16 : 16 * Real.exp (2 * (d : ℝ)) < (120 : ℝ) ^ d := by
    have hexp_d : Real.exp (2 * (d : ℝ)) = (Real.exp 2) ^ d := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp_d]
    have h16d : (16 : ℝ) ≤ 16 ^ d := by
      calc (16 : ℝ) = 16 ^ 1 := (pow_one 16).symm
        _ ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hd
    calc 16 * Real.exp 2 ^ d ≤ 16 ^ d * Real.exp 2 ^ d := by gcongr
      _ = (16 * Real.exp 2) ^ d := (mul_pow _ _ _).symm
      _ < (120 : ℝ) ^ d := pow_lt_pow_left₀ h120_gt_exp2 (by positivity) (by omega)
  have hpow_4 : 4 * Real.exp d < (120 : ℝ) ^ d := by
    have h1 : 4 * Real.exp d ≤ 16 * Real.exp (2 * (d : ℝ)) := by
      have hle : Real.exp (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) :=
        Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      linarith [Real.exp_pos (d : ℝ)]
    exact lt_of_le_of_lt h1 hpow_16
  have hsub : A ⊆ Finset.univ.filter fun x : ι → Bool ↦ (120 : ℝ)⁻¹ ^ d * lpNorm 2 p < p x := by
    intro x hx
    have hxA : (𝔼 y, Z y) / 2 < Z x := (Finset.mem_filter.1 hx).2
    have hpx_pos : 0 < p x := by
      by_contra hnp
      have hZ0 : Z x = 0 := max_eq_right (le_of_not_gt hnp)
      linarith
    have hpx_eq : p x = Z x := (max_eq_left hpx_pos.le).symm
    have hinv : (120 : ℝ)⁻¹ ^ d < (4 * Real.exp d)⁻¹ := by
      rw [inv_pow]
      exact inv_strictAnti₀ (by positivity) hpow_4
    have hmid : (4 * Real.exp d)⁻¹ * lpNorm 2 p ≤ (𝔼 y, Z y) / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    calc (120 : ℝ)⁻¹ ^ d * lpNorm 2 p < (4 * Real.exp d)⁻¹ * lpNorm 2 p := by gcongr
      _ ≤ (𝔼 y, Z y) / 2 := hmid
      _ < p x := by rwa [hpx_eq]
  have hstrict : (120 : ℝ)⁻¹ ^ d < 1 / (16 * Real.exp (2 * (d : ℝ))) := by
    rw [inv_pow, one_div]
    exact inv_strictAnti₀ (by positivity) hpow_16
  have hmono : (dens A : ℝ) ≤
      (dens ({x : ι → Bool | (120 : ℝ)⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  exact lt_of_lt_of_le (lt_of_lt_of_le hstrict hdensA_exp) hmono

/-- Expected coordinate influence under a uniform random restriction fixing `Jᶜ`: for every
unrestricted coordinate `l ∈ J`, `𝔼 z, influence l (fun x ↦ p (J.piecewise x z)) = influence l p`.
-/
theorem expect_influence_piecewise_eq (p : (ι → Bool) → ℝ) (J : Finset ι) {l : ι} (hl : l ∈ J) :
    𝔼 z : ι → Bool, influence l (fun x ↦ p (J.piecewise x z)) = influence l p := by
  simp_rw [influence_eq_sum_fourierCoeff_sq]
  rw [expect_sum_comm]
  have hfilter : ∑ S with l ∈ S, 𝔼 z : ι → Bool, fourierCoeff (fun x ↦ p (J.piecewise x z)) S ^ 2 =
      ∑ S with l ∈ S, ∑ U with U ∩ J = S, fourierCoeff p U ^ 2 :=
    Finset.sum_congr rfl fun S _ ↦ expect_fourierCoeff_piecewise_sq p J S
  rw [hfilter]
  have hfib := Finset.sum_fiberwise_of_maps_to (g := fun U : Finset ι ↦ U ∩ J)
    (t := Finset.univ.filter fun S : Finset ι ↦ l ∈ S)
    (s := Finset.univ.filter fun U : Finset ι ↦ l ∈ U)
    (f := fun U : Finset ι ↦ fourierCoeff p U ^ 2) fun U hU ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hU).2, hl⟩⟩
  rw [← hfib]
  refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlS : l ∈ S := (Finset.mem_filter.1 hS).2
  constructor
  · intro hEq
    exact ⟨(Finset.mem_inter.1 (hEq.symm ▸ hlS)).1, hEq⟩
  · rintro ⟨_, hEq⟩; exact hEq

/-- For any degree-`d` Boolean polynomial `g`, `‖g^2‖_2 ≤ 3^d * 𝔼[g^2]` via Bonami's 4th-moment
inequality. -/
theorem lpNorm_two_sq_le_three_pow_mul_expect_sq {d : ℕ} {g : (ι → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ ι d) :
    lpNorm 2 (fun x ↦ g x ^ 2) ≤ 3 ^ d * 𝔼 x, g x ^ 2 := by
  rw [lpNorm_two]
  have h4 := expect_pow_four_le hg
  have hpow : ∀ x, (g x ^ 2) ^ 2 = g x ^ 4 := fun x ↦ by ring
  simp_rw [hpow]
  have h9 : (9 : ℝ) ^ d * (𝔼 x, g x ^ 2) ^ 2 = (3 ^ d * 𝔼 x, g x ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  rw [h9] at h4
  have hnn : 0 ≤ 3 ^ d * 𝔼 x, g x ^ 2 :=
    mul_nonneg (by positivity) (expect_nonneg fun _ _ ↦ sq_nonneg _)
  calc √(𝔼 x, g x ^ 4) ≤ √((3 ^ d * 𝔼 x, g x ^ 2) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 3 ^ d * 𝔼 x, g x ^ 2 := Real.sqrt_sq hnn

/-- As a function of the fixed bits `z`, the `S`-th Fourier coefficient of the restriction
`x ↦ p (J.piecewise x z)` has degree at most `d` whenever `p` has degree at most `d`. -/
theorem fourierCoeff_piecewise_mem_lowDegree {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) (J S : Finset ι) :
    (fun z : ι → Bool ↦ fourierCoeff (fun x ↦ p (J.piecewise x z)) S) ∈ lowDegree ℝ ι d := by
  have heq : (fun z : ι → Bool ↦ fourierCoeff (fun x ↦ p (J.piecewise x z)) S) =
      ∑ U with U ∩ J = S, fourierCoeff p U • chi ℝ (U \ J) := by
    funext z
    rw [fourierCoeff_piecewise]
    simp [Finset.sum_apply]
  rw [heq]
  refine sum_mem_lowDegree _ fun U _ ↦ ?_
  by_cases hUd : #U ≤ d
  · have hdiff : #(U \ J) ≤ d := (Finset.card_le_card Finset.sdiff_subset).trans hUd
    exact Submodule.smul_mem _ _ (lowDegree_mono hdiff (chi_mem_lowDegree (U \ J)))
  · rw [fourierCoeff_eq_zero_of_mem_lowDegree hp (Nat.lt_of_not_le hUd), zero_smul]
    exact Submodule.zero_mem _

/-- `L²` moment bound on the coordinate influence of an unrestricted coordinate `l ∈ J` under a
uniform random restriction fixing `Jᶜ`: `‖Inf_l(p_z)‖_2 ≤ 3^d * Inf_l(p)`. -/
theorem lpNorm_two_influence_piecewise_le {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) (J : Finset ι) {l : ι} (hl : l ∈ J) :
    lpNorm 2 (fun z ↦ influence l (fun x ↦ p (J.piecewise x z))) ≤ 3 ^ d * influence l p := by
  have heq : (fun z ↦ influence l (fun x ↦ p (J.piecewise x z))) =
      fun z ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
        fourierCoeff (fun x ↦ p (J.piecewise x z)) S ^ 2 :=
    funext fun z ↦ influence_eq_sum_fourierCoeff_sq _ _
  rw [heq]
  calc lpNorm 2 (fun z ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
          fourierCoeff (fun x ↦ p (J.piecewise x z)) S ^ 2)
      ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
          lpNorm 2 (fun z ↦ fourierCoeff (fun x ↦ p (J.piecewise x z)) S ^ 2) :=
        lpNorm_two_sum_le _ _
    _ ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
          3 ^ d * 𝔼 z : ι → Bool, fourierCoeff (fun x ↦ p (J.piecewise x z)) S ^ 2 :=
        Finset.sum_le_sum fun S _ ↦
          lpNorm_two_sq_le_three_pow_mul_expect_sq (fourierCoeff_piecewise_mem_lowDegree hp J S)
    _ = 3 ^ d * ∑ S with l ∈ S, 𝔼 z : ι → Bool, fourierCoeff (fun x ↦ p (J.piecewise x z)) S ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 ^ d * 𝔼 z : ι → Bool, influence l (fun x ↦ p (J.piecewise x z)) := by
        rw [← expect_sum_comm]
        congr 1
        refine expect_congr rfl fun z _ ↦ (influence_eq_sum_fourierCoeff_sq _ _).symm
    _ = 3 ^ d * influence l p := by rw [expect_influence_piecewise_eq p J hl]

end WeakAntiConcentration

end CslibFrontier.BooleanAnalysis
