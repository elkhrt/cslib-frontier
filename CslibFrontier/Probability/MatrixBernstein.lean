module

public import CslibFrontier.Probability.MatrixCalculus
public import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master MGF Bound and Matrix Bernstein Inequalities

This module proves the master moment generating function bound and one-sided and two-sided
Matrix Bernstein tail inequalities for sums of independent Hermitian random matrices under
standard Lean axioms, building on Lieb's concavity theorem and operator monotonicity of
`matLog` in `CslibFrontier.Probability.MatrixCalculus`.
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability.PMF Finset Matrix MeasureTheory
open scoped BigOperators ComplexOrder

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem conj_mul_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

private theorem unitary_star_mul_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

private theorem unitary_mul_star_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self hA.eigenvectorUnitary

end

/-! ### Tropp's Master MGF Bound and Matrix Bernstein Inequality -/

private theorem tropp_master_mgf_shift.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) {α : Fin m → Type v} [∀ k, Fintype (α k)]
      (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
      (_ : ∀ k a, (X k a).IsHermitian) (H : Matrix ι ι ℂ) (_ : H.IsHermitian),
      ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (H + ∑ k, X k (ω k))).trace.re ≤
        (matExp (H + ∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re := by
  intro m
  induction m with
  | zero =>
    intro α _ p X _ H _
    simp [pi_apply]
  | succ m ih =>
    intro α _ p X hX H hH
    let e : (∀ k : Fin (m + 1), α k) ≃ α 0 × (∀ k : Fin m, α k.succ) :=
      { toFun := fun ω ↦ (ω 0, fun k ↦ ω k.succ)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun ω ↦ by ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
        right_inv := fun q ↦ Prod.ext rfl (by ext _; rfl) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit_pi : ∀ a (τ : ∀ k : Fin m, α k.succ),
        (pi p (e.symm (a, τ))).toReal =
          (p 0 a).toReal * (pi (fun k : Fin m ↦ p k.succ) τ).toReal := by
      intro a τ
      simp only [e, Equiv.coe_fn_symm_mk, pi_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, ENNReal.toReal_mul]
    have hsplit_sum : ∀ a (τ : ∀ k : Fin m, α k.succ),
        H + ∑ k : Fin (m + 1), X k (e.symm (a, τ) k) =
        (H + X 0 a) + ∑ k : Fin m, X k.succ (τ k) := by
      intro a τ
      simp only [e, Equiv.coe_fn_symm_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        add_assoc]
    have hstep1 : (∑ a : α 0, ∑ τ : ∀ k : Fin m, α k.succ,
          (pi p (e.symm (a, τ))).toReal * (matExp (H + ∑ k, X k (e.symm (a, τ) k))).trace.re) ≤
        ∑ a : α 0, (p 0 a).toReal *
          (matExp ((H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))) +
            matLog (matExp (X 0 a)))).trace.re := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp_rw [hsplit_pi, hsplit_sum, mul_assoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hih := ih (fun k : Fin m ↦ p k.succ) (fun k : Fin m ↦ X k.succ)
        (fun k b ↦ hX k.succ b) (H + X 0 a) (hH.add (hX 0 a))
      rw [matLog_matExp (hX 0 a)]
      have hcomm : (H + X 0 a) +
            ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b)) =
          (H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))) + X 0 a := by
        abel
      rwa [hcomm] at hih
    refine hstep1.trans ?_
    have hHtail :
        (H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))).IsHermitian := by
      refine hH.add (isHermitian_finset_sum Finset.univ _ fun k _ ↦ ?_)
      have hsum_h : (∑ b, (p k.succ b).toReal • matExp (X k.succ b)).IsHermitian :=
        (posSemidef_sum _ fun b _ ↦
          (posDef_matExp (hX k.succ b)).posSemidef.smul ENNReal.toReal_nonneg).isHermitian
      rw [matLog_eq_cfc]
      exact isHermitian_cfc hsum_h Real.log
    have hw_sum : ∑ a : α 0, (p 0 a).toReal = 1 := by
      have hts := (p 0).tsum_coe
      rw [tsum_fintype] at hts
      have := congrArg ENNReal.toReal hts
      rwa [ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top (p 0) a), ENNReal.toReal_one] at this
    have hlieb := lieb_concavity hHtail (fun a ↦ (p 0 a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      hw_sum (fun a ↦ matExp (X 0 a)) (fun a ↦ posDef_matExp (hX 0 a))
    have hrew : (H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))) +
          matLog (∑ a, (p 0 a).toReal • matExp (X 0 a)) =
        H + ∑ k : Fin (m + 1), matLog (∑ a, (p k a).toReal • matExp (X k a)) := by
      rw [Fin.sum_univ_succ]; abel
    rwa [hrew] at hlieb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tropp's master moment generating function bound for sums of independent finite-support
Hermitian random matrices:
`\E \Tr \exp(\sum_{k=1}^m X_k) ≤ \Tr \exp(\sum_{k=1}^m \log \E \exp X_k)`. -/
theorem tropp_master_mgf {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian) :
    ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (∑ k, X k (ω k))).trace.re ≤
      (matExp (∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re := by
  simpa using tropp_master_mgf_shift m p X hX 0 Matrix.isHermitian_zero

/-- Elementary Bernstein MGF scalar inequality: for `|x| ≤ L`, `0 < L`, `0 < θ`, and `θ L < 3`,
`\exp(\theta x) ≤ 1 + \theta x + \frac{\theta^2 / 2}{1 - \theta L / 3} x^2`. -/
private theorem exp_le_one_add_add_bernstein {x L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ)
    (hθL : θ * L < 3) (hx : |x| ≤ L) :
    Real.exp (θ * x) ≤ 1 + θ * x + ((θ ^ 2 / 2) / (1 - θ * L / 3)) * x ^ 2 := by
  have hden : 0 < 1 - θ * L / 3 := by linarith
  set u := θ * x
  have hu : |u| ≤ θ * L := by
    rw [abs_mul, abs_of_pos hθ]; exact mul_le_mul_of_nonneg_left hx hθ.le
  suffices h : Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - θ * L / 3) by
    convert h using 1; ring
  by_cases hu0 : u ≤ 0
  · have hexp_neg : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      have hanti : Antitone (fun t : ℝ ↦ 1 + t + t ^ 2 / 2 - Real.exp t) := by
        refine antitone_of_deriv_nonpos (by fun_prop) fun t ↦ ?_
        have hd : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2 - Real.exp s)
            (1 + t - Real.exp t) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (0 + 1 + (2 : ℕ) * t ^ 1 / 2) t :=
            ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
              ((hasDerivAt_pow 2 t).div_const 2)
          have h2 := h1.sub (Real.hasDerivAt_exp t)
          convert h2 using 1; norm_num
        rw [hd.deriv]
        linarith [Real.add_one_le_exp t]
      have h0 := hanti hu0
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Real.exp_zero, sub_self] at h0
      linarith
    have hge1 : 1 ≤ (1 - θ * L / 3)⁻¹ := (one_le_inv₀ hden).mpr (by linarith [mul_pos hθ hL])
    have hq : u ^ 2 / 2 ≤ (u ^ 2 / 2) / (1 - θ * L / 3) := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_right (by positivity) hge1
    linarith
  · push Not at hu0
    have hu3 : u < 3 := by
      have : u = |u| := (abs_of_pos hu0).symm
      linarith
    have hmain : Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - u / 3) := by
      have hquad : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
        intro t ht
        have hmono : MonotoneOn (fun s : ℝ ↦ Real.exp s - (1 + s + s ^ 2 / 2)) (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s _ ↦ ?_
          have hd : HasDerivAt (fun x : ℝ ↦ Real.exp x - (1 + x + x ^ 2 / 2))
              (Real.exp s - (1 + s)) s := by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2)
                (0 + 1 + (2 : ℕ) * s ^ 1 / 2) s :=
              ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
                ((hasDerivAt_pow 2 s).div_const 2)
            convert (Real.hasDerivAt_exp s).sub h1 using 1; norm_num
          rw [hd.deriv]
          linarith [Real.add_one_le_exp s]
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        simp at h0
        linarith
      have hpsi : MonotoneOn
          (fun s : ℝ ↦ (1 + 2 * s / 3 + s ^ 2 / 6) * Real.exp (-s) - (1 - s / 3))
          (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
        have hs0 : 0 ≤ s := Set.mem_Ici.mp (interior_subset hs)
        have hd : HasDerivAt
            (fun x : ℝ ↦ (1 + 2 * x / 3 + x ^ 2 / 6) * Real.exp (-x) - (1 - x / 3))
            ((1 - (1 + s + s ^ 2 / 2) * Real.exp (-s)) / 3) s := by
          have hp : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / 3 + x ^ 2 / 6) (2 / 3 + s / 3) s := by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / 3) (0 + 2 * 1 / 3) s :=
              (hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_id s).const_mul 2).div_const 3)
            have h2 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / 3 + x ^ 2 / 6)
                (0 + 2 * 1 / 3 + (2 : ℕ) * s ^ 1 / 6) s :=
              h1.add ((hasDerivAt_pow 2 s).div_const 6)
            convert h2 using 1; norm_num; ring
          have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
            simpa using (hasDerivAt_id s).neg.exp
          have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / 3) (-(1 / 3)) s := by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x / 3) (0 - 1 / 3) s :=
              (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const 3)
            convert h1 using 1; ring
          convert (hp.mul he).sub hlin using 1; ring
        rw [hd.deriv]
        have hq := hquad s hs0
        have hmul := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-s)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith
      have h0 := hpsi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0.le) hu0.le
      simp only [mul_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at h0
      have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos u).le
      rw [zero_mul, sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] at hmul
      have hdenu : 0 < 1 - u / 3 := by linarith
      have hle_prod : (1 - u / 3) * Real.exp u ≤ 1 + 2 * u / 3 + u ^ 2 / 6 := by linarith
      have hle_div : Real.exp u ≤ (1 + 2 * u / 3 + u ^ 2 / 6) / (1 - u / 3) :=
        (le_div_iff₀' hdenu).mpr hle_prod
      have heq_rhs : (1 + 2 * u / 3 + u ^ 2 / 6) / (1 - u / 3) =
          1 + u + (u ^ 2 / 2) / (1 - u / 3) := by
        field_simp [hdenu.ne']; ring
      linarith
    have hmono_den : (u ^ 2 / 2) / (1 - u / 3) ≤ (u ^ 2 / 2) / (1 - θ * L / 3) := by
      have hu_le : u ≤ θ * L := (abs_of_pos hu0) ▸ hu
      exact div_le_div_of_nonneg_left (by positivity) hden (by linarith)
    linarith

/-- Tropp's Matrix Bernstein Inequality (upper tail for largest eigenvalue):
for independent finite-support Hermitian matrices `X k` with zero mean, eigenvalues in `[-L, L]`,
and matrix variance `∑ k, E[(X k)^2] ⪯ v • I`, for every `t > 0`:
`\Pr(\lambda_{\max}(\sum_k X_k) ≥ t) ≤ d \exp\left(-\frac{t^2 / 2}{v + L t / 3}\right)`. -/
theorem matrix_bernstein_tail {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian)
    (hmean : ∀ k, ∑ a, (p k a).toReal • X k a = 0)
    {L v t : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (ht : 0 < t)
    (hbound : ∀ k a i, |(hX k a).eigenvalues i| ≤ L)
    (hvar : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i }).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  classical
  -- Degenerate zero-variance case: v = 0 forces every supported X k a = 0, so probability is 0.
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [zero_smul, zero_sub] at hvar
    have hpsd : (∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef := by
      refine posSemidef_sum _ fun k _ ↦ posSemidef_sum _ fun a _ ↦ ?_
      have hsq : X k a * X k a = (X k a)ᴴ * X k a := by rw [(hX k a).eq]
      rw [hsq]
      exact (Matrix.posSemidef_conjTranspose_mul_self (X k a)).smul ENNReal.toReal_nonneg
    have htr0 : (∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).trace.re = 0 := by
      have h1 : 0 ≤ (∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).trace.re := by
        simpa using trace_mul_re_nonneg_of_posSemidef hpsd Matrix.PosSemidef.one
      have h2 : 0 ≤ (-(∑ k, ∑ a, (p k a).toReal • (X k a * X k a))).trace.re := by
        simpa using trace_mul_re_nonneg_of_posSemidef hvar Matrix.PosSemidef.one
      simp only [Matrix.trace_neg, Complex.neg_re] at h2
      linarith
    have hsupp_zero : ∀ k a, (p k a).toReal ≠ 0 → X k a = 0 := by
      intro k a hpne
      have hterm_nn : ∀ k' a', 0 ≤ (p k' a').toReal * (X k' a' * X k' a').trace.re := by
        intro k' a'
        have hsq : X k' a' * X k' a' = (X k' a')ᴴ * X k' a' := by rw [(hX k' a').eq]
        have hnn := trace_mul_re_nonneg_of_posSemidef
          (hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (X k' a')) Matrix.PosSemidef.one
        simp only [Matrix.mul_one] at hnn
        exact mul_nonneg ENNReal.toReal_nonneg hnn
      have hsum_tr : ∑ k', ∑ a', (p k' a').toReal * (X k' a' * X k' a').trace.re = 0 := by
        rw [← htr0]
        simp only [Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      have hle1 : (p k a).toReal * (X k a * X k a).trace.re ≤
          ∑ k', ∑ a', (p k' a').toReal * (X k' a' * X k' a').trace.re :=
        le_trans
          (Finset.single_le_sum (f := fun a' ↦ (p k a').toReal * (X k a' * X k a').trace.re)
            (fun a' _ ↦ hterm_nn k a') (Finset.mem_univ a))
          (Finset.single_le_sum
            (f := fun k' ↦ ∑ a', (p k' a').toReal * (X k' a' * X k' a').trace.re)
            (fun k' _ ↦ Finset.sum_nonneg fun a' _ ↦ hterm_nn k' a') (Finset.mem_univ k))
      have htr_ka : (X k a * X k a).trace.re = 0 :=
        (mul_eq_zero.mp (le_antisymm (hle1.trans_eq hsum_tr) (hterm_nn k a))).resolve_left hpne
      have hfrob : (X k a * X k a).trace.re = ∑ u, ∑ w, Complex.normSq (X k a u w) := by
        conv_lhs => rw [show X k a * X k a = (X k a)ᴴ * X k a by rw [(hX k a).eq]]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
      rw [hfrob] at htr_ka
      ext r c
      have hle2 : Complex.normSq (X k a r c) ≤ ∑ u, ∑ w, Complex.normSq (X k a u w) :=
        le_trans
          (Finset.single_le_sum (f := fun w ↦ Complex.normSq (X k a r w))
            (fun w _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ c))
          (Finset.single_le_sum (f := fun u ↦ ∑ w, Complex.normSq (X k a u w))
            (fun u _ ↦ Finset.sum_nonneg fun w _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ r))
      exact Complex.normSq_eq_zero.mp (le_antisymm (hle2.trans_eq htr_ka) (Complex.normSq_nonneg _))
    let ev0 : Set (∀ k, α k) := { ω | ∃ i : ι,
      t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i }
    have hprob0 : ((pi p).toOuterMeasure ev0).toReal = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun ω _ ↦ by
          by_cases h : ω ∈ ev0
          · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top (pi p) ω
          · simp [Set.indicator, h])]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hm : ω ∈ ev0
      · by_cases hpi : pi p ω = 0
        · simp [Set.indicator, hm, hpi]
        · exfalso
          have hS0 : ∑ k, X k (ω k) = 0 := Finset.sum_eq_zero fun k _ ↦ hsupp_zero k (ω k) fun h0 ↦
            hpi (by
              rw [pi_apply]
              exact Finset.prod_eq_zero (Finset.mem_univ k)
                ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)))
          have hS := isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
          rcases hm with ⟨i, hi⟩
          have hvec := hS.mulVec_eigenvectorBasis i
          have hmul0 : (∑ k, X k (ω k)) *ᵥ (hS.eigenvectorBasis i).ofLp = 0 := by
            conv_lhs => arg 1; rw [hS0]
            exact Matrix.zero_mulVec _
          rw [hmul0] at hvec
          have hne_v : (hS.eigenvectorBasis i).ofLp ≠ 0 := by
            intro h0
            have h1 := hS.eigenvectorBasis.orthonormal.1 i
            have : ‖hS.eigenvectorBasis i‖ = 0 := by rw [PiLp.norm_eq_of_L2]; simp [h0]
            linarith
          rcases Function.ne_iff.mp hne_v with ⟨j, hj⟩
          have hcoord := congrFun hvec j
          simp only [Pi.zero_apply, Pi.smul_apply, Complex.real_smul] at hcoord
          have heig0 : hS.eigenvalues i = 0 :=
            Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hcoord.symm).resolve_right hj)
          rw [heig0] at hi
          linarith
      · simp [Set.indicator, hm]
    rw [hprob0]
    positivity
  -- Main case: v > 0
  set θ : ℝ := t / (v + L * t / 3)
  have hden_pos : 0 < v + L * t / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos ht hden_pos
  have hθL : θ * L < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  have h1m : 0 < 1 - θ * L / 3 := by linarith
  set g : ℝ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  have hg_nonneg : 0 ≤ g := by positivity
  -- Step 1: Markov on Tr exp(θ ∑ X_k)
  let ev : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
      (fun k _ ↦ hX k (ω k))).eigenvalues i }
  have hmarkov : Real.exp (θ * t) * ((pi p).toOuterMeasure ev).toReal ≤
      ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (θ • ∑ k, X k (ω k))).trace.re := by
    have hmeas : ((pi p).toOuterMeasure ev).toReal =
        ∑ ω : ∀ k, α k, if ω ∈ ev then (pi p ω).toReal else 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun ω _ ↦ by
          by_cases h : ω ∈ ev
          · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top (pi p) ω
          · simp [Set.indicator, h])]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ω ∈ ev <;> simp [Set.indicator, h]
    rw [hmeas, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hS : (∑ k, X k (ω k)).IsHermitian :=
      isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
    have hθS : (θ • ∑ k, X k (ω k)).IsHermitian := isHermitian_real_smul θ hS
    have htr_pos : 0 ≤ (matExp (θ • ∑ k, X k (ω k))).trace.re := by
      rw [matExp_eq_cfc, trace_cfc_re hθS Real.exp]
      exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    split_ifs with hev
    · rcases hev with ⟨i₀, hi₀⟩
      rw [mul_comm (Real.exp (θ * t))]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have htr_eq : (matExp (θ • ∑ k, X k (ω k))).trace.re =
          ∑ i, Real.exp (θ * hS.eigenvalues i) := by
        have hcfc : matExp (θ • ∑ k, X k (ω k)) =
            cfc (fun x ↦ Real.exp (θ * x)) (∑ k, X k (ω k)) := by
          rw [matExp_eq_cfc, ← cfc_comp_const_mul (p := IsSelfAdjoint) θ Real.exp (∑ k, X k (ω k))
            Real.continuous_exp.continuousOn hS]
        rw [hcfc, trace_cfc_re hS]
      rw [htr_eq]
      calc Real.exp (θ * t) ≤ Real.exp (θ * hS.eigenvalues i₀) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi₀ hθ_pos.le)
        _ ≤ ∑ i, Real.exp (θ * hS.eigenvalues i) :=
            Finset.single_le_sum (f := fun i ↦ Real.exp (θ * hS.eigenvalues i))
              (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg htr_pos
  -- Step 2: Tropp master MGF bound
  have hmgf := tropp_master_mgf p (fun k a ↦ θ • X k a) (fun k a ↦ isHermitian_real_smul θ (hX k a))
  have hsum_smul : ∀ ω : ∀ k, α k, ∑ k, θ • X k (ω k) = θ • ∑ k, X k (ω k) := fun _ ↦
    Finset.smul_sum.symm
  simp_rw [hsum_smul] at hmgf
  -- Step 3: Per-summand MGF bound: log E[exp(θ X_k)] ⪯ g E[X_k^2]
  have hlog_le : ∀ k : Fin m,
      (g • (∑ a, (p k a).toReal • (X k a * X k a)) -
        matLog (∑ a, (p k a).toReal • matExp (θ • X k a))).PosSemidef := by
    intro k
    have hw_sum : ∑ a : α k, (p k a).toReal = 1 := by
      have hts := (p k).tsum_coe; rw [tsum_fintype] at hts
      have := congrArg ENNReal.toReal hts
      rwa [ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top (p k) a), ENNReal.toReal_one] at this
    have hE_pd : (∑ a, (p k a).toReal • matExp (θ • X k a)).PosDef := by
      have hne : ∃ a₀, 0 < (p k a₀).toReal := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) ↦ hall a]
      rcases hne with ⟨a₀, ha₀⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have h1 : ((p k a₀).toReal • matExp (θ • X k a₀)).PosDef :=
        posDef_real_smul ha₀ (posDef_matExp (isHermitian_real_smul θ (hX k a₀)))
      exact h1.add_posSemidef (posSemidef_sum _ fun a _ ↦
        (posDef_matExp (isHermitian_real_smul θ (hX k a))).posSemidef.smul ENNReal.toReal_nonneg)
    have hVk_psd : (∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef := by
      refine posSemidef_sum _ fun a _ ↦ ?_
      have hsq : X k a * X k a = (X k a)ᴴ * X k a := by rw [(hX k a).eq]
      rw [hsq]
      exact (Matrix.posSemidef_conjTranspose_mul_self (X k a)).smul ENNReal.toReal_nonneg
    have hstepA : ((1 : Matrix ι ι ℂ) + g • (∑ a, (p k a).toReal • (X k a * X k a)) -
        ∑ a, (p k a).toReal • matExp (θ • X k a)).PosSemidef := by
      have h1_sum : (1 : Matrix ι ι ℂ) = ∑ a, (p k a).toReal • (1 : Matrix ι ι ℂ) := by
        rw [← Finset.sum_smul, hw_sum, one_smul]
      have hrew : (1 : Matrix ι ι ℂ) + g • (∑ a, (p k a).toReal • (X k a * X k a)) -
          ∑ a, (p k a).toReal • matExp (θ • X k a) =
          ∑ a, (p k a).toReal •
            ((1 : Matrix ι ι ℂ) + θ • X k a + g • (X k a * X k a) - matExp (θ • X k a)) := by
        have hzero : ∑ a, (p k a).toReal • (θ • X k a) = 0 := by
          have h1 : θ • ∑ a, (p k a).toReal • X k a = 0 := by rw [hmean k, smul_zero]
          rw [Finset.smul_sum] at h1
          rw [← h1]
          exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _
        have hsum_g : g • ∑ a, (p k a).toReal • (X k a * X k a) =
            ∑ a, (p k a).toReal • (g • (X k a * X k a)) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _
        simp_rw [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [← h1_sum, hzero, add_zero, hsum_g]
      rw [hrew]
      refine posSemidef_sum _ fun a _ ↦ Matrix.PosSemidef.smul ?_ ENNReal.toReal_nonneg
      have hpoly : (1 : Matrix ι ι ℂ) + θ • X k a + g • (X k a * X k a) =
          cfc (fun x : ℝ ↦ 1 + θ * x + g * x ^ 2) (X k a) := by
        rw [cfc_eq_conj_diagonal (hX k a) _]
        have hU := unitary_star_mul_self (hX k a)
        have hU' := unitary_mul_star_self (hX k a)
        have hXeq : X k a = ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i : ℝ) : ℂ)) *
            ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          have hs := (hX k a).spectral_theorem
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
            using hs
        have hXsq : X k a * X k a =
            ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
              Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i ^ 2 : ℝ) : ℂ)) *
              ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          calc X k a * X k a
              = (((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
                  Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i : ℝ) : ℂ)) *
                  ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) *
                (((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
                  Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i : ℝ) : ℂ)) *
                  ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) := by rw [← hXeq]
            _ = ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
                (Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i : ℝ) : ℂ)) *
                (((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
                  ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)) *
                Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i : ℝ) : ℂ))) *
                ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by simp [Matrix.mul_assoc]
            _ = _ := by
                rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [sq]
        have h1 : (1 : Matrix ι ι ℂ) =
            ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
              Matrix.diagonal (fun _ : ι ↦ (1 : ℂ)) *
              ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hU']
        have hθX : θ • X k a = ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
            (θ • Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i : ℝ) : ℂ))) *
            ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          conv_lhs => rw [hXeq]
          simp
        have hgX : g • (X k a * X k a) = ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ) *
            (g • Matrix.diagonal (fun i ↦ (((hX k a).eigenvalues i ^ 2 : ℝ) : ℂ))) *
            ((hX k a).eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          rw [hXsq]
          simp
        rw [h1, hθX, hgX, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
        split_ifs
        · simp [Complex.real_smul]
        · simp
      have hexp_eq : matExp (θ • X k a) = cfc (fun x ↦ Real.exp (θ * x)) (X k a) := by
        rw [matExp_eq_cfc, ← cfc_comp_const_mul (p := IsSelfAdjoint) θ Real.exp (X k a)
          Real.continuous_exp.continuousOn (hX k a)]
      rw [hpoly, hexp_eq]
      exact posSemidef_cfc_sub (hX k a) fun i ↦
        exp_le_one_add_add_bernstein hL hθ_pos hθL (hbound k a i)
    have hstepB : (matExp (g • (∑ a, (p k a).toReal • (X k a * X k a))) -
        ((1 : Matrix ι ι ℂ) + g • (∑ a, (p k a).toReal • (X k a * X k a)))).PosSemidef := by
      set V := g • ∑ a, (p k a).toReal • (X k a * X k a)
      have hVh : V.IsHermitian := (hVk_psd.smul hg_nonneg).isHermitian
      have h1V : (1 : Matrix ι ι ℂ) + V = cfc (fun x : ℝ ↦ (1 : ℝ) + x) V := by
        rw [cfc_eq_conj_diagonal hVh _]
        have hVeq : V = (hVh.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun i ↦ ((hVh.eigenvalues i : ℝ) : ℂ)) *
            (hVh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
            using hVh.spectral_theorem
        have h1 : (1 : Matrix ι ι ℂ) =
            (hVh.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun _ : ι ↦ (1 : ℂ)) *
              (hVh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_star_self hVh]
        conv_lhs => rw [h1]; arg 2; rw [hVeq]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> simp
      rw [matExp_eq_cfc, h1V]
      exact posSemidef_cfc_sub hVh fun i ↦ by linarith [Real.add_one_le_exp (hVh.eigenvalues i)]
    have hle_exp : (matExp (g • (∑ a, (p k a).toReal • (X k a * X k a))) -
        ∑ a, (p k a).toReal • matExp (θ • X k a)).PosSemidef := by
      have : matExp (g • (∑ a, (p k a).toReal • (X k a * X k a))) -
          ∑ a, (p k a).toReal • matExp (θ • X k a) =
          (matExp (g • (∑ a, (p k a).toReal • (X k a * X k a))) -
            ((1 : Matrix ι ι ℂ) + g • (∑ a, (p k a).toReal • (X k a * X k a)))) +
          ((1 : Matrix ι ι ℂ) + g • (∑ a, (p k a).toReal • (X k a * X k a)) -
            ∑ a, (p k a).toReal • matExp (θ • X k a)) := by abel
      rw [this]
      exact hstepB.add hstepA
    have hV_pd : (matExp (g • ∑ a, (p k a).toReal • (X k a * X k a))).PosDef :=
      posDef_matExp (hVk_psd.smul hg_nonneg).isHermitian
    have hmono := matLog_mono hE_pd hV_pd hle_exp
    rwa [matLog_matExp (hVk_psd.smul hg_nonneg).isHermitian] at hmono
  -- Step 4: Sum over k and apply trace_matExp_mono with variance bound v • 1
  have hsum_psd : ((g * v) • (1 : Matrix ι ι ℂ) -
      ∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a))).PosSemidef := by
    have h1 : (g * v) • (1 : Matrix ι ι ℂ) -
        ∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a)) =
        g • (v • (1 : Matrix ι ι ℂ) - ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)) +
        ∑ k, (g • (∑ a, (p k a).toReal • (X k a * X k a)) -
          matLog (∑ a, (p k a).toReal • matExp (θ • X k a))) := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, mul_smul]
      abel
    rw [h1]
    exact (hvar.smul hg_nonneg).add (posSemidef_sum _ fun k _ ↦ hlog_le k)
  have hL_herm : (∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a))).IsHermitian := by
    refine isHermitian_finset_sum Finset.univ _ fun k _ ↦ ?_
    have hEk : (∑ a, (p k a).toReal • matExp (θ • X k a)).IsHermitian :=
      (posSemidef_sum _ fun a _ ↦
        (posDef_matExp (isHermitian_real_smul θ (hX k a))).posSemidef.smul
          ENNReal.toReal_nonneg).isHermitian
    rw [matLog_eq_cfc]
    exact isHermitian_cfc hEk Real.log
  have hR_herm : ((g * v) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    isHermitian_real_smul (g * v) Matrix.isHermitian_one
  have htr_mono := trace_matExp_mono hL_herm hR_herm hsum_psd
  have htr_const : (matExp ((g * v) • (1 : Matrix ι ι ℂ))).trace.re =
      (Fintype.card ι : ℝ) * Real.exp (g * v) := by
    rw [matExp_real_smul_one, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  -- Step 5: Combine and simplify exponent -(θ * t - g * v) = -(t^2 / 2) / (v + L * t / 3)
  have hcomb : Real.exp (θ * t) * ((pi p).toOuterMeasure ev).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp (g * v) :=
    hmarkov.trans (hmgf.trans (htr_mono.trans htr_const.le))
  have hexp_eq : g * v - θ * t = -(t ^ 2 / 2) / (v + L * t / 3) := by
    dsimp only [g, θ]
    field_simp [hden_pos.ne', h1m.ne']
    ring
  calc ((pi p).toOuterMeasure ev).toReal
      ≤ ((Fintype.card ι : ℝ) * Real.exp (g * v)) / Real.exp (θ * t) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hcomb
    _ = (Fintype.card ι : ℝ) * Real.exp (g * v - θ * t) := by
        rw [mul_div_assoc, Real.exp_sub]
    _ = (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by rw [hexp_eq]

private theorem neg_mem_spectrum_neg {A : Matrix ι ι ℂ} {r : ℝ}
    (hr : r ∈ spectrum ℝ A) : -r ∈ spectrum ℝ (-A) := by
  rw [spectrum.mem_iff] at hr ⊢
  intro hu
  apply hr
  have heq : algebraMap ℝ (Matrix ι ι ℂ) r - A = -(algebraMap ℝ (Matrix ι ι ℂ) (-r) - (-A)) := by
    simp [map_neg, sub_eq_add_neg, add_comm]
  rw [heq]
  exact hu.neg

/-- Two-sided Tropp Matrix Bernstein inequality for operator norm (max absolute eigenvalue). -/
theorem matrix_bernstein_abs_tail {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian)
    (hmean : ∀ k, ∑ a, (p k a).toReal • X k a = 0)
    {L v t : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (ht : 0 < t)
    (hbound : ∀ k a i, |(hX k a).eigenvalues i| ≤ L)
    (hvar : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ |(isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i| }).toReal ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  classical
  have hpos := matrix_bernstein_tail p X hX hmean hL hv ht hbound hvar
  have hnegX : ∀ k a, (-X k a).IsHermitian := fun k a ↦ (hX k a).neg
  have hneg_mean : ∀ k, ∑ a, (p k a).toReal • (-X k a) = 0 := by
    intro k; simp_rw [smul_neg, Finset.sum_neg_distrib, hmean k, neg_zero]
  have hneg_bound : ∀ k a i, |(hnegX k a).eigenvalues i| ≤ L := by
    intro k a i
    have hmem : (hnegX k a).eigenvalues i ∈ spectrum ℝ (-X k a) :=
      (hnegX k a).eigenvalues_mem_spectrum_real i
    have hneg_mem : -((hnegX k a).eigenvalues i) ∈ spectrum ℝ (X k a) := by
      simpa using neg_mem_spectrum_neg hmem
    rw [(hX k a).spectrum_real_eq_range_eigenvalues] at hneg_mem
    rcases hneg_mem with ⟨j, hj⟩
    rw [← abs_neg, ← hj]
    exact hbound k a j
  have hneg_var : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • ((-X k a) * (-X k a))).PosSemidef := by
    simpa [neg_mul_neg] using hvar
  have hneg := matrix_bernstein_tail p (fun k a ↦ -X k a) hnegX hneg_mean hL hv ht
    hneg_bound hneg_var
  let evAll : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ |(isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
      (fun k _ ↦ hX k (ω k))).eigenvalues i| }
  let evA : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
      (fun k _ ↦ hX k (ω k))).eigenvalues i }
  let evB : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ -X k (ω k))
      (fun k _ ↦ hnegX k (ω k))).eigenvalues i }
  have hsub : evAll ⊆ evA ∪ evB := by
    intro ω ⟨i, hi⟩
    have hS := isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
    rcases le_or_gt 0 (hS.eigenvalues i) with hge | hlt
    · left; exact ⟨i, by rwa [abs_of_nonneg hge] at hi⟩
    · right
      have hSn := isHermitian_finset_sum Finset.univ (fun k ↦ -X k (ω k))
        (fun k _ ↦ hnegX k (ω k))
      have hmem : hS.eigenvalues i ∈ spectrum ℝ (∑ k, X k (ω k)) :=
        hS.eigenvalues_mem_spectrum_real i
      have hneg_mem : -(hS.eigenvalues i) ∈ spectrum ℝ (∑ k, -X k (ω k)) := by
        rw [Finset.sum_neg_distrib]
        exact neg_mem_spectrum_neg hmem
      rw [hSn.spectrum_real_eq_range_eigenvalues] at hneg_mem
      rcases hneg_mem with ⟨j, hj⟩
      exact ⟨j, by rw [hj]; rwa [abs_of_neg hlt] at hi⟩
  have htoReal : ∀ s : Set (∀ k, α k),
      ((pi p).toOuterMeasure s).toReal = ∑ ω : ∀ k, α k, if ω ∈ s then (pi p ω).toReal else 0 := by
    intro s
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ by
        by_cases h : ω ∈ s
        · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top (pi p) ω
        · simp [Set.indicator, h])]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : ω ∈ s <;> simp [Set.indicator, h]
  have hle : ((pi p).toOuterMeasure evAll).toReal ≤
      ((pi p).toOuterMeasure evA).toReal + ((pi p).toOuterMeasure evB).toReal := by
    rw [htoReal evAll, htoReal evA, htoReal evB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases h1 : ω ∈ evAll
    · rcases hsub h1 with hA | hB
      · by_cases hB' : ω ∈ evB
        · simp only [h1, hA, hB', ↓reduceIte]; linarith [ENNReal.toReal_nonneg (a := pi p ω)]
        · simp [h1, hA, hB']
      · by_cases hA' : ω ∈ evA
        · simp only [h1, hA', hB, ↓reduceIte]; linarith [ENNReal.toReal_nonneg (a := pi p ω)]
        · simp [h1, hA', hB]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> linarith [ENNReal.toReal_nonneg (a := pi p ω)]
  linarith

end CslibFrontier.Probability
