module

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Start Krylov Spectral Approximation via Chebyshev Polynomials

This module proves Chebyshev polynomial growth bounds and randomized Krylov subspace spectral
approximation guarantees for real symmetric matrices under standard Lean axioms:

- `lambdaMax`, `rayleighQuotient`, `rayleigh_le_lambdaMax`: top eigenvalue and Rayleigh quotient
  upper bound for real symmetric matrices.
- `chebyshev_eval_abs_le_one`, `arcosh_one_add_ge_sqrt_half`, `chebyshev_growth_ge`: Chebyshev
  polynomial bounds on `[-1, 1]` and `[1 + δ, ∞)`.
- `krylovPolyEval`, `krylov_chebyshev_approximation`: deterministic approximation guarantee in
  the degree-`q` Krylov subspace given nontrivial top-eigenvector overlap.
- `random_start_krylov`: random-start Krylov guarantee achieving
  `vᵀ H v ≥ λ_max(H) - γ` with high probability using `O(γ^{-1/2} log(N / γ))` matrix-vector
  products.
-/

public section

namespace CslibFrontier.Algorithms.LinearAlgebra

open Cslib.Probability.PMF Finset Matrix Polynomial
open scoped BigOperators

/-! ### Eigenbasis expansion and deterministic Rayleigh bound -/

/-- Top eigenvalue `\lambda_{\max}(H)` of a real symmetric `N × N` matrix with `N > 0`. -/
noncomputable def lambdaMax {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Every eigenvalue of `H` is bounded above by `lambdaMax hN hH`. -/
theorem eigenvalues_le_lambdaMax {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (j : Fin N) :
    hH.eigenvalues j ≤ lambdaMax hN hH :=
  Finset.le_sup' hH.eigenvalues (Finset.mem_univ j)

/-- Some index attains `lambdaMax hN hH`. -/
theorem exists_eigenvalue_eq_lambdaMax {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) :
    ∃ j : Fin N, hH.eigenvalues j = lambdaMax hN hH := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  exact ⟨j, hj.symm⟩

/-- Rayleigh quotient `v^{\mathsf T} H v / (v^{\mathsf T} v)`. -/
noncomputable def rayleighQuotient {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  dotProduct v (H *ᵥ v) / dotProduct v v

/-- Matrix-polynomial action `p(H) g`, lying in the Krylov subspace `\mathcal{K}_{\deg p}(H, g)`. -/
noncomputable def krylovPolyEval {N : ℕ} (p : ℝ[X]) (H : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → ℝ) : Fin N → ℝ :=
  (Polynomial.aeval H p) *ᵥ g

/-- Dot product of two orthonormal eigenbasis vectors is the Kronecker delta. -/
private theorem dotProduct_eigenvectorBasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (i j : Fin N) :
    dotProduct (⇑(hH.eigenvectorBasis i)) (⇑(hH.eigenvectorBasis j)) = if i = j then 1 else 0 := by
  have horth := hH.eigenvectorBasis.orthonormal
  have hinner : @inner ℝ _ _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) =
      if i = j then 1 else 0 := by
    rw [orthonormal_iff_ite] at horth
    exact horth i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
  simpa [dotProduct_comm] using hinner

/-- Expanding any vector `v : Fin N → ℝ` in the orthonormal eigenbasis of `H`. -/
private theorem eq_sum_eigenvectorBasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (v : Fin N → ℝ) :
    v = ∑ j : Fin N, dotProduct (⇑(hH.eigenvectorBasis j)) v • ⇑(hH.eigenvectorBasis j) := by
  have hrep := (hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 v)).symm
  ext k
  have hk := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp k) hrep
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hk ⊢
  rw [hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Action of a matrix polynomial `p(H)` on an eigenvector `v_j` of `H`. -/
private theorem aeval_mulVec_eigenvectorBasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (p : ℝ[X]) (j : Fin N) :
    (Polynomial.aeval H p) *ᵥ ⇑(hH.eigenvectorBasis j) =
      p.eval (hH.eigenvalues j) • ⇑(hH.eigenvectorBasis j) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : ∀ m : ℕ, (H ^ m) *ᵥ ⇑(hH.eigenvectorBasis j) =
        (hH.eigenvalues j) ^ m • ⇑(hH.eigenvectorBasis j) := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis,
          smul_smul, pow_succ', mul_comm]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      hpow (n + 1), smul_smul]

/-- Eigenbasis expansion of `‖v‖²`. -/
private theorem dotProduct_self_eq_sum_eigenvectorBasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (v : Fin N → ℝ) :
    dotProduct v v = ∑ j : Fin N, (dotProduct (⇑(hH.eigenvectorBasis j)) v) ^ 2 := by
  have hv := eq_sum_eigenvectorBasis hH v
  conv_lhs => rw [hv]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_eigenvectorBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sq]

/-- Eigenbasis expansion of `v^{\mathsf T} H v`. -/
private theorem quadForm_eq_sum_eigenvectorBasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (v : Fin N → ℝ) :
    dotProduct v (H *ᵥ v) =
      ∑ j : Fin N, hH.eigenvalues j * (dotProduct (⇑(hH.eigenvectorBasis j)) v) ^ 2 := by
  have hv := eq_sum_eigenvectorBasis hH v
  have hHv : H *ᵥ v = ∑ j : Fin N,
      (hH.eigenvalues j * dotProduct (⇑(hH.eigenvectorBasis j)) v) • ⇑(hH.eigenvectorBasis j) := by
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis, smul_smul, mul_comm]
  conv_lhs => rw [hHv]; arg 1; rw [hv]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_eigenvectorBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Deterministic upper bound `v^{\mathsf T} H v ≤ \lambda_{\max}(H) (v^{\mathsf T} v)`. -/
theorem quadForm_le_lambdaMax_mul_norm_sq {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (v : Fin N → ℝ) :
    dotProduct v (H *ᵥ v) ≤ lambdaMax hN hH * dotProduct v v := by
  rw [quadForm_eq_sum_eigenvectorBasis hH v, dotProduct_self_eq_sum_eigenvectorBasis hH v,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMax hN hH j) (sq_nonneg _)

/-- Deterministic Rayleigh-quotient upper bound `v^{\mathsf T} H v / ‖v‖² ≤ \lambda_{\max}(H)`
for every nonzero vector `v`. -/
theorem rayleigh_le_lambdaMax {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) {v : Fin N → ℝ} (hv : dotProduct v v ≠ 0) :
    rayleighQuotient H v ≤ lambdaMax hN hH := by
  unfold rayleighQuotient
  have hpos : 0 < dotProduct v v := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) (Ne.symm hv)
  rw [div_le_iff₀ hpos]
  exact quadForm_le_lambdaMax_mul_norm_sq hN hH v

/-- Eigenbasis coordinates of `p(H) g`. -/
private theorem dotProduct_eigenvectorBasis_krylovPolyEval {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) (p : ℝ[X]) (g : Fin N → ℝ) (j : Fin N) :
    dotProduct (⇑(hH.eigenvectorBasis j)) (krylovPolyEval p H g) =
      p.eval (hH.eigenvalues j) * dotProduct (⇑(hH.eigenvectorBasis j)) g := by
  unfold krylovPolyEval
  have hg := eq_sum_eigenvectorBasis hH g
  conv_lhs => rw [hg]
  rw [Matrix.mulVec_sum, dotProduct_sum]
  have hterm : ∀ i : Fin N, dotProduct (⇑(hH.eigenvectorBasis j))
        (Polynomial.aeval H p *ᵥ
          (dotProduct (⇑(hH.eigenvectorBasis i)) g • ⇑(hH.eigenvectorBasis i))) =
      if j = i then p.eval (hH.eigenvalues j) * dotProduct (⇑(hH.eigenvectorBasis j)) g
      else 0 := by
    intro i
    rw [Matrix.mulVec_smul, aeval_mulVec_eigenvectorBasis, smul_smul, dotProduct_smul,
      smul_eq_mul, dotProduct_eigenvectorBasis]
    split_ifs with hji
    · subst hji; ring
    · simp
  simp [hterm]

/-! ### Chebyshev polynomial bounds -/

/-- For every `q : ℕ` and `x ∈ [-1, 1]`, `|T_q(x)| ≤ 1`. -/
theorem chebyshev_eval_abs_le_one (q : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ (q : ℤ)).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Elementary bound `\cosh t ≤ 1 + 2 t^2` on `[0, 1]`. -/
private theorem cosh_le_one_add_two_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh t ≤ 1 + 2 * t ^ 2 := by
  have hcosh1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hem1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hcosh_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.cosh s ≤ 2 := by
    intro s hs
    have hmono : Real.cosh s ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hs.1, abs_of_nonneg zero_le_one]; exact hs.2)
    exact hmono.trans hcosh1
  let f' (s : ℝ) : ℝ := 4 * s - Real.sinh s
  have hf'_mono : MonotoneOn f' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
    · exact ((differentiable_const _).mul differentiable_id |>.sub
        Real.differentiable_sinh).differentiableOn
    · intro s hs
      have hderiv : HasDerivAt f' (4 - Real.cosh s) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 s := by
          simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
        exact h1.sub (Real.hasDerivAt_sinh s)
      rw [hderiv.deriv]
      have := hcosh_le s (interior_subset hs)
      linarith
  have hf'_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' s := by
    intro s hs
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]
    exact hf'_mono ⟨le_rfl, zero_le_one⟩ hs hs.1
  let f (s : ℝ) : ℝ := 1 + 2 * s ^ 2 - Real.cosh s
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sub
        Real.continuous_cosh).continuousOn
    · exact (((differentiable_const _).add ((differentiable_const _).mul
        (differentiable_pow 2))).sub Real.differentiable_cosh).differentiableOn
    · intro s hs
      have hderiv : HasDerivAt f (f' s) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x ^ 2) (4 * s) s := by
          have := ((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).const_add (1 : ℝ)
          convert this using 1; ring
        exact h1.sub (Real.hasDerivAt_cosh s)
      rw [hderiv.deriv]
      exact hf'_nonneg s (interior_subset hs)
  have h0 : f 0 = 0 := by simp [f]
  have hge := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  rw [h0] at hge
  dsimp only [f] at hge
  linarith

/-- Lower bound `\mathrm{arcosh}(1 + \delta) \ge \sqrt{\delta / 2}` for
`0 \le \delta \le 2`. -/
theorem arcosh_one_add_ge_sqrt_half {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    Real.sqrt (δ / 2) ≤ Real.arcosh (1 + δ) := by
  have ht0 : 0 ≤ Real.sqrt (δ / 2) := Real.sqrt_nonneg _
  have ht1 : Real.sqrt (δ / 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hcosh : Real.cosh (Real.sqrt (δ / 2)) ≤ 1 + δ := by
    calc Real.cosh (Real.sqrt (δ / 2))
        ≤ 1 + 2 * (Real.sqrt (δ / 2)) ^ 2 := cosh_le_one_add_two_sq ht0 ht1
      _ = 1 + δ := by rw [Real.sq_sqrt (by linarith)]; ring
  have hpos1 : 0 < Real.cosh (Real.sqrt (δ / 2)) := Real.cosh_pos _
  have hpos2 : 0 < 1 + δ := by linarith
  have harc := (Real.arcosh_le_arcosh hpos1 hpos2).mpr hcosh
  rwa [Real.arcosh_cosh ht0] at harc

/-- Exponential growth of `T_q(1 + \delta)` for `0 < \delta \le 2`. -/
theorem chebyshev_growth_ge (q : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    (1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt (δ / 2)) ≤
      (Polynomial.Chebyshev.T ℝ (q : ℤ)).eval (1 + δ) := by
  have h1 : 1 ≤ 1 + δ := by linarith
  have heq : (Polynomial.Chebyshev.T ℝ (q : ℤ)).eval (1 + δ) =
      Real.cosh ((q : ℝ) * Real.arcosh (1 + δ)) := by
    conv_lhs => rw [← Real.cosh_arcosh h1]
    rw [Polynomial.Chebyshev.T_real_cosh]
    norm_cast
  rw [heq, Real.cosh_eq]
  have h1' : (q : ℝ) * Real.sqrt (δ / 2) ≤ (q : ℝ) * Real.arcosh (1 + δ) :=
    mul_le_mul_of_nonneg_left (arcosh_one_add_ge_sqrt_half hδ0 hδ2) (Nat.cast_nonneg q)
  have hexp : Real.exp ((q : ℝ) * Real.sqrt (δ / 2)) ≤
      Real.exp ((q : ℝ) * Real.arcosh (1 + δ)) := Real.exp_le_exp.mpr h1'
  have hpos : 0 < Real.exp (-((q : ℝ) * Real.arcosh (1 + δ))) := Real.exp_pos _
  linarith

/-! ### Krylov approximation and random-start guarantee -/

/-- Deterministic Krylov guarantee: if `H` is symmetric with `‖H‖ ≤ 1`, `\gamma ∈ (0, 1)`, and
`g` has top-eigenvector overlap `|c_{\max}| > 0`, then for any Chebyshev degree `q` satisfying
`(1/2) \exp(q \sqrt{\gamma}/2) \ge \sqrt{4 ‖g‖^2 / (\gamma c_{\max}^2)}`, there is a polynomial
`p` of degree `≤ q` such that `w = p(H) g` is nonzero and satisfies
`rayleighQuotient H w \ge \lambda_{\max}(H) - \gamma`. -/
theorem krylov_chebyshev_approximation {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (hnorm : ∀ i : Fin N, |hH.eigenvalues i| ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {g : Fin N → ℝ} {jmax : Fin N} (hjmax : hH.eigenvalues jmax = lambdaMax hN hH)
    {cmin R : ℝ} (hcmin : 0 < cmin) (hc : cmin ≤ |dotProduct (⇑(hH.eigenvectorBasis jmax)) g|)
    (hg : dotProduct g g ≤ R)
    {q : ℕ} (hq : 4 * R / (γ * cmin ^ 2) ≤
      ((1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt γ / 2)) ^ 2) :
    ∃ p : ℝ[X], p.natDegree ≤ q ∧
      dotProduct (krylovPolyEval p H g) (krylovPolyEval p H g) ≠ 0 ∧
      lambdaMax hN hH - γ ≤ rayleighQuotient H (krylovPolyEval p H g) := by
  let Λ := lambdaMax hN hH
  have hΛ_le : Λ ≤ 1 := by
    dsimp only [Λ]; rw [← hjmax]; exact (abs_le.mp (hnorm jmax)).2
  have hΛ_ge : -1 ≤ Λ := by
    dsimp only [Λ]; rw [← hjmax]; exact (abs_le.mp (hnorm jmax)).1
  by_cases hsmall : Λ + 1 ≤ γ
  · refine ⟨1, by simp, ?_, ?_⟩
    · have hge : 0 < dotProduct g g := by
        rw [dotProduct_self_eq_sum_eigenvectorBasis hH g]
        have hsq : 0 < (dotProduct (⇑(hH.eigenvectorBasis jmax)) g) ^ 2 := by
          have : 0 < |dotProduct (⇑(hH.eigenvectorBasis jmax)) g| := lt_of_lt_of_le hcmin hc
          nlinarith [sq_abs (dotProduct (⇑(hH.eigenvectorBasis jmax)) g)]
        exact lt_of_lt_of_le hsq (Finset.single_le_sum
          (f := fun j ↦ (dotProduct (⇑(hH.eigenvectorBasis j)) g) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ jmax))
      have hw : krylovPolyEval 1 H g = g := by
        simp [krylovPolyEval]
      rw [hw]
      exact hge.ne'
    · have hw : krylovPolyEval 1 H g = g := by simp [krylovPolyEval]
      rw [hw]
      unfold rayleighQuotient
      have hge : 0 < dotProduct g g := by
        rw [dotProduct_self_eq_sum_eigenvectorBasis hH g]
        have hsq : 0 < (dotProduct (⇑(hH.eigenvectorBasis jmax)) g) ^ 2 := by
          have : 0 < |dotProduct (⇑(hH.eigenvectorBasis jmax)) g| := lt_of_lt_of_le hcmin hc
          nlinarith [sq_abs (dotProduct (⇑(hH.eigenvectorBasis jmax)) g)]
        exact lt_of_lt_of_le hsq (Finset.single_le_sum
          (f := fun j ↦ (dotProduct (⇑(hH.eigenvectorBasis j)) g) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ jmax))
      rw [le_div_iff₀ hge]
      rw [quadForm_eq_sum_eigenvectorBasis hH g, dotProduct_self_eq_sum_eigenvectorBasis hH g,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlam : Λ - γ ≤ hH.eigenvalues j := by
        have h1 := (abs_le.mp (hnorm j)).1
        linarith
      exact mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  · push Not at hsmall
    let μ : ℝ := (Λ + 1) - γ / 2
    have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
    have hμ_le : μ ≤ 2 := by dsimp only [μ]; linarith
    have hγ_div_μ_ge : γ / 2 ≤ γ / μ := by
      rw [div_le_div_iff₀ (by norm_num) hμ_pos]
      nlinarith
    have hγ_div_μ_le : γ / μ ≤ 2 := by
      rw [div_le_iff₀ hμ_pos]
      dsimp only [μ]; linarith
    let L : ℝ[X] := Polynomial.C (2 / μ) * Polynomial.X + Polynomial.C (2 / μ - 1)
    let p : ℝ[X] := (Polynomial.Chebyshev.T ℝ (q : ℤ)).comp L
    have hL_deg : L.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have h1 : (Polynomial.C (2 / μ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have h2 : (Polynomial.C (2 / μ - 1) : ℝ[X]).natDegree = 0 := Polynomial.natDegree_C _
      omega
    have hp_deg : p.natDegree ≤ q := by
      have hT_deg : ∀ m : ℕ, (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree ≤ m := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          match m with
          | 0 => simp [Polynomial.Chebyshev.T_zero]
          | 1 => simp [Polynomial.Chebyshev.T_one]
          | k + 2 =>
            have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
                2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
                  Polynomial.Chebyshev.T ℝ (k : ℤ) := by
              push_cast; exact Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
            rw [hrec]
            refine (Polynomial.natDegree_sub_le _ _).trans
              (max_le ?_ ((ih k (by omega)).trans (by omega)))
            have h1 : (2 * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
              have h2 : (2 : ℝ[X]) = Polynomial.C (2 : ℝ) := (Polynomial.C_ofNat 2).symm
              rw [h2]; exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
            exact (Polynomial.natDegree_mul_le).trans (by have := ih (k + 1) (by omega); omega)
      calc p.natDegree ≤ (Polynomial.Chebyshev.T ℝ (q : ℤ)).natDegree * L.natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ q * 1 := Nat.mul_le_mul (hT_deg q) hL_deg
        _ = q := mul_one q
    have hL_eval : ∀ x : ℝ, L.eval x = 2 * (x + 1) / μ - 1 := by
      intro x; simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; ring
    have hp_small : ∀ j : Fin N, hH.eigenvalues j ≤ Λ - γ / 2 →
        |p.eval (hH.eigenvalues j)| ≤ 1 := by
      intro j hj
      rw [Polynomial.eval_comp, hL_eval]
      have hlo : -1 ≤ hH.eigenvalues j := (abs_le.mp (hnorm j)).1
      refine chebyshev_eval_abs_le_one q ?_ ?_
      · have hnn : 0 ≤ hH.eigenvalues j + 1 := by linarith
        have : 0 ≤ 2 * (hH.eigenvalues j + 1) / μ := by positivity
        linarith
      · have : 2 * (hH.eigenvalues j + 1) / μ ≤ 2 := by
          rw [div_le_iff₀ hμ_pos]
          dsimp only [μ]; linarith
        linarith
    have hp_top : (1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt γ / 2) ≤ p.eval Λ := by
      rw [Polynomial.eval_comp, hL_eval]
      have htop_eq : 2 * (Λ + 1) / μ - 1 = 1 + γ / μ := by
        field_simp [hμ_pos.ne']
        dsimp only [μ]; ring
      rw [htop_eq]
      have hsq : Real.sqrt γ / 2 ≤ Real.sqrt ((γ / μ) / 2) := by
        have : γ / 4 ≤ (γ / μ) / 2 := by linarith
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc Real.sqrt γ / 2 = Real.sqrt (γ / 4) := by
              rw [Real.sqrt_div hγ0.le, h4]
          _ ≤ Real.sqrt ((γ / μ) / 2) := Real.sqrt_le_sqrt this
      have hexp_le : (1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt γ / 2) ≤
          (1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt ((γ / μ) / 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : (q : ℝ) * (Real.sqrt γ / 2) ≤ (q : ℝ) * Real.sqrt ((γ / μ) / 2) :=
          mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg q)
        linarith
      exact hexp_le.trans (chebyshev_growth_ge q (by positivity) hγ_div_μ_le)
    let w := krylovPolyEval p H g
    have hp_top_pos : 0 < p.eval Λ := lt_of_lt_of_le (by positivity) hp_top
    have hw_norm_ge : (p.eval Λ) ^ 2 * cmin ^ 2 ≤ dotProduct w w := by
      rw [dotProduct_self_eq_sum_eigenvectorBasis hH w]
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ (dotProduct (⇑(hH.eigenvectorBasis j)) w) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ jmax)
      rw [dotProduct_eigenvectorBasis_krylovPolyEval, hjmax, mul_pow] at hsingle
      have hc2 : cmin ^ 2 ≤ (dotProduct (⇑(hH.eigenvectorBasis jmax)) g) ^ 2 := by
        rw [← sq_abs (dotProduct (⇑(hH.eigenvectorBasis jmax)) g)]
        exact pow_le_pow_left₀ hcmin.le hc 2
      exact (mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)).trans hsingle
    have hw_pos : 0 < dotProduct w w := lt_of_lt_of_le (by positivity) hw_norm_ge
    refine ⟨p, hp_deg, hw_pos.ne', ?_⟩
    unfold rayleighQuotient
    rw [le_div_iff₀ hw_pos]
    have hgap : (Λ - γ / 2) * dotProduct w w - dotProduct w (H *ᵥ w) ≤ 2 * R := by
      rw [dotProduct_self_eq_sum_eigenvectorBasis hH w, quadForm_eq_sum_eigenvectorBasis hH w,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsum_le : (∑ j : Fin N,
            ((Λ - γ / 2) * (dotProduct (⇑(hH.eigenvectorBasis j)) w) ^ 2 -
              hH.eigenvalues j * (dotProduct (⇑(hH.eigenvectorBasis j)) w) ^ 2)) ≤
          2 * ∑ j : Fin N, (dotProduct (⇑(hH.eigenvectorBasis j)) g) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [dotProduct_eigenvectorBasis_krylovPolyEval]
        by_cases hbig : Λ - γ / 2 ≤ hH.eigenvalues j
        · have h1 : (Λ - γ / 2 - hH.eigenvalues j) *
              (p.eval (hH.eigenvalues j) * dotProduct (⇑(hH.eigenvectorBasis j)) g) ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
          have h2 : 0 ≤ 2 * (dotProduct (⇑(hH.eigenvectorBasis j)) g) ^ 2 := by positivity
          linarith
        · push Not at hbig
          have hple : (p.eval (hH.eigenvalues j)) ^ 2 ≤ 1 := by
            have := hp_small j hbig.le
            rw [← sq_abs (p.eval (hH.eigenvalues j))]
            nlinarith [abs_nonneg (p.eval (hH.eigenvalues j))]
          have hdiff : Λ - γ / 2 - hH.eigenvalues j ≤ 2 := by
            have hlo := (abs_le.mp (hnorm j)).1
            linarith
          have hfac : (Λ - γ / 2 - hH.eigenvalues j) * (p.eval (hH.eigenvalues j)) ^ 2 ≤ 2 := by
            have hnn : 0 ≤ Λ - γ / 2 - hH.eigenvalues j := by linarith
            nlinarith [sq_nonneg (p.eval (hH.eigenvalues j))]
          have hmul := mul_le_mul_of_nonneg_right hfac
            (sq_nonneg (dotProduct (⇑(hH.eigenvectorBasis j)) g))
          linarith [mul_pow (p.eval (hH.eigenvalues j)) (dotProduct (⇑(hH.eigenvectorBasis j)) g) 2]
      rw [← dotProduct_self_eq_sum_eigenvectorBasis hH g] at hsum_le
      linarith
    have h4R : 4 * R / γ ≤ dotProduct w w := by
      have h1 : 4 * R / (γ * cmin ^ 2) ≤ (p.eval Λ) ^ 2 :=
        hq.trans (pow_le_pow_left₀ (by positivity) hp_top 2)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg cmin)
      have hc2_ne : cmin ^ 2 ≠ 0 := by positivity
      have hcancel : 4 * R / (γ * cmin ^ 2) * cmin ^ 2 = 4 * R / γ := by
        field_simp [hγ0.ne', hc2_ne]
      rw [hcancel] at h2
      exact h2.trans hw_norm_ge
    have h2R : 2 * R ≤ (γ / 2) * dotProduct w w := by
      have := mul_le_mul_of_nonneg_left h4R hγ0.le
      rw [mul_div_cancel₀ _ hγ0.ne'] at this
      linarith
    linarith

/-- Anti-concentration of a discrete uniform grid vector `g ~ Unif({0, ..., L - 1}^N)` against
any unit vector `v`: `P(|⟨v, g⟩| < 1 / (2 √N)) ≤ 1 / L`. -/
private theorem uniform_grid_anticoncentration {N L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (v : Fin N → ℝ) (hv : dotProduct v v = 1) :
    ((@uniformOfFintype (Fin N → Fin L) _ ⟨fun _ ↦ ⟨0, hL⟩⟩).toOuterMeasure
      { g | |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N) }).toReal ≤
      (L : ℝ)⁻¹ := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (Fin N → Fin L) := ⟨fun _ ↦ ⟨0, hL⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  -- Some coordinate i₀ satisfies |v i₀| ≥ 1 / √N.
  have hex : ∃ i₀ : Fin N, 1 / Real.sqrt N ≤ |v i₀| := by
    by_contra hall
    push Not at hall
    have hlt : dotProduct v v < 1 := by
      have h1 : dotProduct v v < ∑ _ : Fin N, (1 / Real.sqrt N) ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        have hi := hall i
        have hsq : |v i| ^ 2 < (1 / Real.sqrt N) ^ 2 :=
          pow_lt_pow_left₀ hi (abs_nonneg _) (by norm_num)
        simpa [sq_abs, sq] using hsq
      have h2 : (∑ _ : Fin N, (1 / Real.sqrt N) ^ 2) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          inv_pow, Real.sq_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
      linarith
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  let bad : Finset (Fin N → Fin L) :=
    Finset.univ.filter fun g ↦ |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N)
  -- For each assignment to coordinates ≠ i₀, at most one value of g i₀ lands in `bad`.
  let proj : (Fin N → Fin L) → ({ j : Fin N // j ≠ i₀ } → Fin L) := fun g j ↦ g j.1
  have hinj : Set.InjOn proj (bad : Set (Fin N → Fin L)) := by
    intro g₁ hg₁ g₂ hg₂ hproj
    have hb1 : |dotProduct v (fun i ↦ (g₁ i : ℝ))| < 1 / (2 * Real.sqrt N) :=
      (Finset.mem_filter.mp hg₁).2
    have hb2 : |dotProduct v (fun i ↦ (g₂ i : ℝ))| < 1 / (2 * Real.sqrt N) :=
      (Finset.mem_filter.mp hg₂).2
    have hother : ∀ j : Fin N, j ≠ i₀ → g₁ j = g₂ j := fun j hj ↦
      congrFun hproj ⟨j, hj⟩
    have hdiff_eq : dotProduct v (fun i ↦ (g₁ i : ℝ)) - dotProduct v (fun i ↦ (g₂ i : ℝ)) =
        v i₀ * ((g₁ i₀ : ℝ) - (g₂ i₀ : ℝ)) := by
      unfold dotProduct
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · ring
      · intro j _ hj; dsimp only; rw [hother j hj]; ring
      · intro hm; exact (hm (Finset.mem_univ i₀)).elim
    have hdiff_lt : |v i₀| * |(g₁ i₀ : ℝ) - (g₂ i₀ : ℝ)| < 1 / Real.sqrt N := by
      rw [← abs_mul, ← hdiff_eq]
      have htri := abs_sub (dotProduct v (fun i ↦ (g₁ i : ℝ))) (dotProduct v (fun i ↦ (g₂ i : ℝ)))
      have : 1 / (2 * Real.sqrt N) + 1 / (2 * Real.sqrt N) = 1 / Real.sqrt N := by ring
      linarith
    have hval_eq : g₁ i₀ = g₂ i₀ := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |(g₁ i₀ : ℝ) - (g₂ i₀ : ℝ)| := by
        have hne' : (g₁ i₀).1 ≠ (g₂ i₀).1 := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : ((g₁ i₀).1 : ℝ) + 1 ≤ ((g₂ i₀).1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((g₂ i₀).1 : ℝ) + 1 ≤ ((g₁ i₀).1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hprod : 1 / Real.sqrt N ≤ |v i₀| * |(g₁ i₀ : ℝ) - (g₂ i₀ : ℝ)| := by
        calc 1 / Real.sqrt N = (1 / Real.sqrt N) * 1 := (mul_one _).symm
          _ ≤ |v i₀| * |(g₁ i₀ : ℝ) - (g₂ i₀ : ℝ)| :=
              mul_le_mul hi₀ hge1 zero_le_one (abs_nonneg _)
      linarith
    funext j
    by_cases hj : j = i₀
    · subst hj; exact hval_eq
    · exact hother j hj
  have hcard_le : bad.card ≤ L ^ (N - 1) := by
    have h1 : bad.card ≤ Fintype.card ({ j : Fin N // j ≠ i₀ } → Fin L) := by
      calc bad.card = (bad.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card ({ j : Fin N // j ≠ i₀ } → Fin L) := Finset.card_le_univ _
    have h2 : Fintype.card ({ j : Fin N // j ≠ i₀ } → Fin L) = L ^ (N - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq]
    exact h1.trans_eq h2
  have hmeas : ((uniformOfFintype (Fin N → Fin L)).toOuterMeasure
      { g | |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N) }).toReal =
      (bad.card : ℝ) / (L ^ N : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun g _ ↦ by
        by_cases h : |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N)
        · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top _ _
        · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top)]
    have hcard_tot : Fintype.card (Fin N → Fin L) = L ^ N := by simp
    have hsum : (∑ g : Fin N → Fin L,
          ({ g | |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N) }.indicator
            (fun g ↦ uniformOfFintype (Fin N → Fin L) g) g).toReal) =
        ∑ g ∈ bad, ((L ^ N : ℝ))⁻¹ := by
      have hite : ∀ g : Fin N → Fin L,
          ({ g | |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N) }.indicator
            (fun g ↦ uniformOfFintype (Fin N → Fin L) g) g).toReal =
          if g ∈ bad then ((L ^ N : ℝ))⁻¹ else 0 := by
        intro g
        by_cases h : g ∈ bad
        · have hmem : |dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N) :=
            (Finset.mem_filter.mp h).2
          simp only [h, ↓reduceIte]
          rw [Set.indicator_of_mem hmem, uniformOfFintype_apply, hcard_tot,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          norm_cast
        · have hnot : ¬(|dotProduct v (fun i ↦ (g i : ℝ))| < 1 / (2 * Real.sqrt N)) := by
            intro hc; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hc⟩)
          simp only [h, ↓reduceIte]
          rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hmeas]
  have hpow : (L : ℝ) ^ N = (L : ℝ) ^ (N - 1) * (L : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
  rw [hpow, div_le_iff₀ (by positivity)]
  have hcardR : (bad.card : ℝ) ≤ (L : ℝ) ^ (N - 1) := by exact_mod_cast hcard_le
  calc (bad.card : ℝ) ≤ (L : ℝ) ^ (N - 1) := hcardR
    _ = (L : ℝ)⁻¹ * ((L : ℝ) ^ (N - 1) * (L : ℝ)) := by field_simp [hLpos.ne']

/-- Random-start Krylov spectral approximation guarantee. For a real symmetric `N × N` matrix
`H` with `‖H‖ ≤ 1` (`N ≥ 1`) and `\gamma ∈ (0, 1)`, drawing a random starting vector
`g ~ Unif({0, ..., 2 N^2 - 1}^N)` and taking `q = ⌈2 γ^{-1/2} log(16 N^3 / √γ)⌉` Krylov steps
produces a unit vector `v` in `\mathcal{K}_q(H, g)` satisfying
`\lambda_{\max}(H) - \gamma \le v^{\mathsf T} H v \le \lambda_{\max}(H)` with probability at least
`1 - N^{-2}` (and every unit vector satisfies `v^{\mathsf T} H v \le \lambda_{\max}(H)`
deterministically). -/
theorem random_start_krylov {N : ℕ} (hN : 0 < N) {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) (hnorm : ∀ i : Fin N, |hH.eigenvalues i| ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let L : ℕ := 2 * N ^ 2
    let q : ℕ := Nat.ceil ((2 / Real.sqrt γ) * Real.log (16 * (N : ℝ) ^ 3 / Real.sqrt γ))
    (∀ v : Fin N → ℝ, dotProduct v v = 1 → dotProduct v (H *ᵥ v) ≤ lambdaMax hN hH) ∧
    ((@uniformOfFintype (Fin N → Fin L) _ ⟨fun _ ↦ ⟨0, by positivity⟩⟩).toOuterMeasure
      { g | ¬ ∃ (p : ℝ[X]) (v : Fin N → ℝ),
          p.natDegree ≤ q ∧
          dotProduct v v = 1 ∧
          (∃ c : ℝ, v = c • krylovPolyEval p H (fun i ↦ (g i : ℝ))) ∧
          lambdaMax hN hH - γ ≤ dotProduct v (H *ᵥ v) }).toReal ≤
      ((N : ℝ) ^ 2)⁻¹ := by
  classical
  dsimp only
  let L : ℕ := 2 * N ^ 2
  have hL : 0 < L := by dsimp only [L]; positivity
  let q : ℕ := Nat.ceil ((2 / Real.sqrt γ) * Real.log (16 * (N : ℝ) ^ 3 / Real.sqrt γ))
  have : Nonempty (Fin N → Fin L) := ⟨fun _ ↦ ⟨0, hL⟩⟩
  refine ⟨fun v hv ↦ by simpa [hv] using quadForm_le_lambdaMax_mul_norm_sq hN hH v, ?_⟩
  obtain ⟨jmax, hjmax⟩ := exists_eigenvalue_eq_lambdaMax hN hH
  have hv_unit : dotProduct (⇑(hH.eigenvectorBasis jmax)) (⇑(hH.eigenvectorBasis jmax)) = 1 := by
    simp [dotProduct_eigenvectorBasis]
  have hanti := uniform_grid_anticoncentration hN hL (⇑(hH.eigenvectorBasis jmax)) hv_unit
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  -- Show the failure set is contained in the anti-concentration bad set.
  have hsub : { g : Fin N → Fin L | ¬ ∃ (p : ℝ[X]) (v : Fin N → ℝ),
        p.natDegree ≤ q ∧
        dotProduct v v = 1 ∧
        (∃ c : ℝ, v = c • krylovPolyEval p H (fun i ↦ (g i : ℝ))) ∧
        lambdaMax hN hH - γ ≤ dotProduct v (H *ᵥ v) } ⊆
      { g : Fin N → Fin L |
        |dotProduct (⇑(hH.eigenvectorBasis jmax)) (fun i ↦ (g i : ℝ))| <
          1 / (2 * Real.sqrt N) } := by
    intro g hg
    by_contra hgood
    simp only [Set.mem_ofPred_eq, not_lt] at hgood
    apply hg
    have hg_norm : dotProduct (fun i : Fin N ↦ (g i : ℝ)) (fun i ↦ (g i : ℝ)) ≤
        4 * (N : ℝ) ^ 5 := by
      have hterm : ∀ i : Fin N, (g i : ℝ) * (g i : ℝ) ≤ (2 * (N : ℝ) ^ 2) ^ 2 := by
        intro i
        have hlt : (g i : ℝ) < 2 * (N : ℝ) ^ 2 := by
          have : (g i).1 < L := (g i).2
          exact_mod_cast this
        nlinarith [Nat.cast_nonneg (α := ℝ) (g i).1]
      calc dotProduct (fun i : Fin N ↦ (g i : ℝ)) (fun i ↦ (g i : ℝ))
          ≤ ∑ _ : Fin N, (2 * (N : ℝ) ^ 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (N : ℝ) * (2 * (N : ℝ) ^ 2) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 4 * (N : ℝ) ^ 5 := by ring
    have hq_ineq : 4 * (4 * (N : ℝ) ^ 5) / (γ * (1 / (2 * Real.sqrt N)) ^ 2) ≤
        ((1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt γ / 2)) ^ 2 := by
      have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
      have harg_pos : 0 < 16 * (N : ℝ) ^ 3 / Real.sqrt γ := by positivity
      have hq_ge : (2 / Real.sqrt γ) * Real.log (16 * (N : ℝ) ^ 3 / Real.sqrt γ) ≤ (q : ℝ) :=
        Nat.le_ceil _
      have hexp_ge : 16 * (N : ℝ) ^ 3 / Real.sqrt γ ≤
          Real.exp ((q : ℝ) * Real.sqrt γ / 2) := by
        rw [← Real.exp_log harg_pos]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_right hq_ge (by positivity : 0 ≤ Real.sqrt γ / 2)
        have hcancel : (2 / Real.sqrt γ) * Real.log (16 * (N : ℝ) ^ 3 / Real.sqrt γ) *
            (Real.sqrt γ / 2) = Real.log (16 * (N : ℝ) ^ 3 / Real.sqrt γ) := by
          field_simp [hsqrt_pos.ne']
        rw [hcancel] at hmul
        linarith
      have hhalf_ge : 8 * (N : ℝ) ^ 3 / Real.sqrt γ ≤
          (1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt γ / 2) := by
        have h2 : 8 * (N : ℝ) ^ 3 / Real.sqrt γ = (1 / 2 : ℝ) * (16 * (N : ℝ) ^ 3 / Real.sqrt γ) :=
          by ring
        rw [h2]; linarith
      have hsq_ge : (8 * (N : ℝ) ^ 3 / Real.sqrt γ) ^ 2 ≤
          ((1 / 2 : ℝ) * Real.exp ((q : ℝ) * Real.sqrt γ / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf_ge 2
      have hlhs : 4 * (4 * (N : ℝ) ^ 5) / (γ * (1 / (2 * Real.sqrt N)) ^ 2) =
          (8 * (N : ℝ) ^ 3 / Real.sqrt γ) ^ 2 := by
        rw [div_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt hγ0.le]
        field_simp [hγ0.ne', hNpos.ne']
        ring
      rwa [hlhs]
    obtain ⟨p, hp_deg, hw_ne, hray⟩ := krylov_chebyshev_approximation hN hH hnorm hγ0 hγ1 hjmax
      (cmin := 1 / (2 * Real.sqrt N)) (by positivity) hgood hg_norm hq_ineq
    let w := krylovPolyEval p H (fun i ↦ (g i : ℝ))
    have hw_pos : 0 < dotProduct w w := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)) (Ne.symm hw_ne)
    let c : ℝ := (Real.sqrt (dotProduct w w))⁻¹
    let v : Fin N → ℝ := c • w
    have hv_unit' : dotProduct v v = 1 := by
      simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsq : c * (c * dotProduct w w) = dotProduct w w / (Real.sqrt (dotProduct w w)) ^ 2 := by
        dsimp only [c]; field_simp [(Real.sqrt_pos.mpr hw_pos).ne']
      rw [hsq, Real.sq_sqrt hw_pos.le, div_self hw_pos.ne']
    have hv_quad : dotProduct v (H *ᵥ v) = rayleighQuotient H w := by
      simp only [v, rayleighQuotient, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      dsimp only [c]
      have hsq : (Real.sqrt (dotProduct w w))⁻¹ * ((Real.sqrt (dotProduct w w))⁻¹ *
          dotProduct w (H *ᵥ w)) = dotProduct w (H *ᵥ w) / (Real.sqrt (dotProduct w w)) ^ 2 := by
        field_simp [(Real.sqrt_pos.mpr hw_pos).ne']
      rw [hsq, Real.sq_sqrt hw_pos.le]
    exact ⟨p, v, hp_deg, hv_unit', ⟨c, rfl⟩, hv_quad ▸ hray⟩
  have hmono : ((uniformOfFintype (Fin N → Fin L)).toOuterMeasure
      { g | ¬ ∃ (p : ℝ[X]) (v : Fin N → ℝ),
          p.natDegree ≤ q ∧
          dotProduct v v = 1 ∧
          (∃ c : ℝ, v = c • krylovPolyEval p H (fun i ↦ (g i : ℝ))) ∧
          lambdaMax hN hH - γ ≤ dotProduct v (H *ᵥ v) }).toReal ≤
      ((uniformOfFintype (Fin N → Fin L)).toOuterMeasure
        { g | |dotProduct (⇑(hH.eigenvectorBasis jmax)) (fun i ↦ (g i : ℝ))| <
          1 / (2 * Real.sqrt N) }).toReal :=
    ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← (uniformOfFintype (Fin N → Fin L)).tsum_coe, PMF.toOuterMeasure_apply]
        exact tsum_le_tsum fun g ↦ Set.indicator_le_self _ _ g))
      ((uniformOfFintype (Fin N → Fin L)).toOuterMeasure.mono hsub)
  have hL_inv : (L : ℝ)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := by
    have hL_ge : (N : ℝ) ^ 2 ≤ (L : ℝ) := by
      dsimp only [L]; push_cast; nlinarith
    exact inv_anti₀ (by positivity) hL_ge
  exact (hmono.trans hanti).trans hL_inv

end CslibFrontier.Algorithms.LinearAlgebra
