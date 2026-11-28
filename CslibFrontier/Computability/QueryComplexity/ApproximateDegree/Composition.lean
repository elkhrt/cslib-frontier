module

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.Relations
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate-degree zero-tests, error reduction, and conjunction composition

Polynomial approximation primitives for Boolean query complexity:

* **Coordinate invariance**: `lowDegree_comp_reindex`, `approxDegree_comp_reindex`,
  `approxDegree_comp_equiv`, and `approxDegree_comp_not`.
* **Univariate Chebyshev zero-test**: `zeroTestPoly`, degree bound `zeroTestPoly_natDegree_le`,
  exact value `zeroTestPoly_eval_zero`, magnitude bound `abs_zeroTestPoly_eval_le` on `[1, L]`,
  and integer-count zero-test composition (`counting_zeroTest_approx`,
  `approxDegree_eq_zero_of_lowDegree_count`).
* **Conjunction and disjunction**: De Morgan duality `approxDegree_threshold_self_eq_one_right`
  and tight `Θ(√m)` approximate-degree bounds `approxDegree_and_lower` and
  `approxDegree_and_upper`.
* **Binomial majority error reduction**: `ampPoly`, symmetry `ampPoly_eval_one_sub`, exponential
  decay `ampPoly_eval_le_of_le_two_fifths`, and boosting (`error_reduction_explicit`,
  `error_reduction_pow_two`, `error_reduction`) from `1/3`-approximants to `[0, 1]`-valued
  `δ`-approximants.
* **Chebyshev derivative growth and conjunction composition**: `deriv_chebyshevT_bounds`,
  `one_sub_chebyshevT_div_le`, bounded-error conjunction composition `approxDegree_and_bounded`,
  and exact-inner conjunction composition `approxDegree_and_exact`.
* **Quartic certificate-complexity upper bound**:
  `certificateComplexity_le_thirtySix_mul_approxDegree_pow_four` (`C(g) ≤ 36 · adeg(g)⁴`).
-/

public section

open scoped NNReal

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Polynomial

/-! ### Universal quartic certificate-complexity bound -/

/-- Universal quartic upper bound `C(g) ≤ 36 · adeg(g)⁴`, combining `C(g) ≤ bs(g)²` and
`bs(g) ≤ 6 · adeg(g)²`. -/
theorem certificateComplexity_le_thirtySix_mul_approxDegree_pow_four {n : ℕ}
    (g : BooleanFunction n) :
    certificateComplexity g ≤ 36 * approxDegree (1 / 3) g ^ 4 := by
  have h1 : certificateComplexity g ≤ blockSensitivity g ^ 2 :=
    certificateComplexity_le_blockSensitivity_sq g
  have h2 : blockSensitivity g ≤ 6 * approxDegree (1 / 3) g ^ 2 :=
    blockSensitivity_le_six_mul_approxDegree_sq g
  calc certificateComplexity g
      ≤ blockSensitivity g ^ 2 := h1
    _ ≤ (6 * approxDegree (1 / 3) g ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 36 * approxDegree (1 / 3) g ^ 4 := by ring

/-! ### Coordinate reindexing and negation invariance -/

/-- Precomposing a low-degree function with a coordinate map `ι → κ` preserves `lowDegree`. -/
theorem lowDegree_comp_reindex {R : Type*} [CommRing R] {ι κ : Type*} {D : ℕ}
    (σ : ι → κ) {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι D) :
    (fun y : κ → Bool ↦ f (fun i ↦ y (σ i))) ∈ lowDegree R κ D :=
  comp_mem_lowDegree (fun i ↦ bitVal_mem_lowDegree (σ i)) hf

/-- Precomposing a Boolean function with a coordinate map `Fin n → Fin m` cannot increase its
`ε`-approximate degree. -/
theorem approxDegree_comp_reindex {n m : ℕ} {ε : ℝ≥0} (σ : Fin n → Fin m)
    (f : BooleanFunction n) :
    approxDegree ε (fun y : BitString m ↦ f (fun i ↦ y (σ i))) ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  exact approxDegree_le_of_mem_lowDegree (lowDegree_comp_reindex σ hp) fun y ↦ hpf (fun i ↦ y (σ i))

/-- Reindexing coordinates by an equivalence `Fin n ≃ Fin m` preserves `ε`-approximate degree. -/
theorem approxDegree_comp_equiv {n m : ℕ} {ε : ℝ≥0} (e : Fin n ≃ Fin m)
    (f : BooleanFunction n) :
    approxDegree ε (fun y : BitString m ↦ f (fun i ↦ y (e i))) = approxDegree ε f := by
  refine le_antisymm (approxDegree_comp_reindex e f) ?_
  have h := approxDegree_comp_reindex (ε := ε) e.symm (fun y : BitString m ↦ f (fun i ↦ y (e i)))
  have heq : (fun x : BitString n ↦ f (fun i ↦ x (e.symm (e i)))) = f := by
    funext x
    congr 1
    funext i
    simp
  simpa only [heq] using h

/-- Composing a Boolean function with coordinate negation preserves `ε`-approximate degree. -/
theorem approxDegree_comp_not {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegree ε (fun x ↦ f fun i ↦ !x i) = approxDegree ε f := by
  have hle (g : BooleanFunction n) :
      approxDegree ε (fun x ↦ g fun i ↦ !x i) ≤ approxDegree ε g := by
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    exact approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp) fun x ↦ hpg fun i ↦ !x i
  refine le_antisymm (hle f) ?_
  have h2 := hle (fun x ↦ f fun i ↦ !x i)
  have heq : (fun x : BitString n ↦ f fun i ↦ !!x i) = f := by
    funext x
    congr 1
    funext i
    simp
  simpa only [heq] using h2

/-! ### Univariate Chebyshev zero-test -/

/-- Explicit univariate zero-test polynomial `q_L` of degree `≤ ⌊√(2L)⌋ + 1`: `q_L(0) = 1` and
`|q_L(t)| ≤ 1/3` for all `t ∈ [1, L]`. -/
noncomputable def zeroTestPoly (L : ℕ) : ℝ[X] :=
  if L ≤ 1 then
    1 - X
  else
    let d : ℕ := Nat.sqrt (2 * L) + 1
    let N : ℝ := (L : ℝ) - 1
    let u : ℝ[X] := C ((L : ℝ) / N) - C (1 / N) * X
    let τ : ℝ := (Chebyshev.T ℝ d).eval (u.eval 0)
    C τ⁻¹ * (Chebyshev.T ℝ d).comp u

/-- Degree bound for the univariate zero-test: `deg(q_L) ≤ ⌊√(2L)⌋ + 1`. -/
theorem zeroTestPoly_natDegree_le (L : ℕ) :
    (zeroTestPoly L).natDegree ≤ Nat.sqrt (2 * L) + 1 := by
  unfold zeroTestPoly
  split_ifs with hL
  · have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      natDegree_sub_le_of_le (natDegree_one.le.trans zero_le_one) natDegree_X_le
    omega
  · dsimp only
    set d := Nat.sqrt (2 * L) + 1
    set N : ℝ := (L : ℝ) - 1
    set u : ℝ[X] := C ((L : ℝ) / N) - C (1 / N) * X
    have hu : u.natDegree ≤ 1 :=
      natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    have hTu : ((Chebyshev.T ℝ d).comp u).natDegree ≤ d := by
      refine natDegree_comp_le.trans ?_
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      nlinarith
    exact (natDegree_C_mul_le _ _).trans hTu

/-- The univariate zero-test evaluates to `1` at `0`. -/
theorem zeroTestPoly_eval_zero (L : ℕ) : (zeroTestPoly L).eval 0 = 1 := by
  unfold zeroTestPoly
  split_ifs with hL
  · simp
  · dsimp only
    set d := Nat.sqrt (2 * L) + 1
    set N : ℝ := (L : ℝ) - 1
    set u : ℝ[X] := C ((L : ℝ) / N) - C (1 / N) * X
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    have hN0 : 0 < N := by linarith
    have hu0 : u.eval 0 = 1 + 1 / N := by
      simp only [u, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero]
      field_simp
      ring
    have hτ : 3 ≤ (Chebyshev.T ℝ d).eval (u.eval 0) := by
      have h := Chebyshev.one_add_sq_mul_le_eval_T d (μ := 1 / N) (by positivity)
      have hd2 : 2 * L < d ^ 2 := by
        simpa [d, sq] using Nat.lt_succ_sqrt (2 * L)
      have hd2R : (2 * L : ℝ) ≤ d ^ 2 := by exact_mod_cast hd2.le
      have hmul : 2 ≤ (d : ℝ) ^ 2 * (1 / N) := by
        rw [mul_one_div, le_div_iff₀ hN0]
        linarith
      rw [hu0]
      linarith
    have hτpos : 0 < (Chebyshev.T ℝ d).eval (u.eval 0) := by linarith
    simp only [eval_mul, eval_C, eval_comp]
    exact inv_mul_cancel₀ hτpos.ne'

/-- The univariate zero-test is bounded in magnitude by `1/3` on `[1, L]`. -/
theorem abs_zeroTestPoly_eval_le {L : ℕ} {t : ℝ} (ht1 : 1 ≤ t) (htL : t ≤ L) :
    |(zeroTestPoly L).eval t| ≤ 1 / 3 := by
  unfold zeroTestPoly
  split_ifs with hL
  · have hLeq : L = 1 := by
      have : (1 : ℝ) ≤ L := ht1.trans htL
      have hL1 : 1 ≤ L := by exact_mod_cast this
      omega
    subst hLeq
    have ht : t = 1 := le_antisymm (by simpa using htL) ht1
    simp [ht]
  · dsimp only
    set d := Nat.sqrt (2 * L) + 1
    set N : ℝ := (L : ℝ) - 1
    set u : ℝ[X] := C ((L : ℝ) / N) - C (1 / N) * X
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    have hN0 : 0 < N := by linarith
    have hu (s : ℝ) : u.eval s = (L - s) / N := by
      simp only [u, eval_sub, eval_C, eval_mul, eval_X]
      ring
    have hu0 : u.eval 0 = 1 + 1 / N := by
      rw [hu]
      field_simp
      ring
    have hτ : 3 ≤ (Chebyshev.T ℝ d).eval (u.eval 0) := by
      have h := Chebyshev.one_add_sq_mul_le_eval_T d (μ := 1 / N) (by positivity)
      have hd2 : 2 * L < d ^ 2 := by
        simpa [d, sq] using Nat.lt_succ_sqrt (2 * L)
      have hd2R : (2 * L : ℝ) ≤ d ^ 2 := by exact_mod_cast hd2.le
      have hmul : 2 ≤ (d : ℝ) ^ 2 * (1 / N) := by
        rw [mul_one_div, le_div_iff₀ hN0]
        linarith
      rw [hu0]
      linarith
    have hτpos : 0 < (Chebyshev.T ℝ d).eval (u.eval 0) := by linarith
    have hut : |u.eval t| ≤ 1 := by
      rw [hu, abs_le, le_div_iff₀ hN0, div_le_iff₀ hN0]
      constructor <;> linarith
    have hT := Chebyshev.abs_eval_T_real_le_one d hut
    simp only [eval_mul, eval_C, eval_comp, abs_mul, abs_inv, abs_of_pos hτpos]
    refine (mul_le_of_le_one_right (inv_nonneg.2 hτpos.le) hT).trans ?_
    rw [inv_le_comm₀ hτpos (by norm_num)]
    norm_num [hτ]

/-- Existence of a degree-`(⌊√(2L)⌋ + 1)` univariate real zero-test polynomial on `{0, …, L}`. -/
theorem exists_zeroTestPoly (L : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ Nat.sqrt (2 * L) + 1 ∧ q.eval 0 = 1 ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ L → |q.eval (t : ℝ)| ≤ 1 / 3 :=
  ⟨zeroTestPoly L, zeroTestPoly_natDegree_le L, zeroTestPoly_eval_zero L,
    fun t ht1 htL ↦ abs_zeroTestPoly_eval_le (by exact_mod_cast ht1) (by exact_mod_cast htL)⟩

/-! ### Zero-testing a low-degree integer count -/

/-- If `W` has degree `≤ dW` on `{0, 1}ⁿ` and takes integer values in `{0, …, L}`, then `q_L ∘ W`
has degree `≤ (⌊√(2L)⌋ + 1) · dW`, maps into `[-1/3, 1]`, and `1/3`-approximates `[W = 0]`. -/
theorem counting_zeroTest_approx {n L dW : ℕ} {W : BitString n → ℝ}
    (hWdeg : W ∈ lowDegree ℝ (Fin n) dW)
    (hWrange : ∀ x, ∃ k : ℕ, k ≤ L ∧ W x = (k : ℝ)) :
    (fun x ↦ (zeroTestPoly L).eval (W x)) ∈ lowDegree ℝ (Fin n) ((Nat.sqrt (2 * L) + 1) * dW) ∧
    (∀ x, (zeroTestPoly L).eval (W x) ∈ Set.Icc (-(1 / 3 : ℝ)) 1) ∧
    (∀ x, |(zeroTestPoly L).eval (W x) - bitVal ℝ (decide (W x = 0))| ≤ 1 / 3) := by
  refine ⟨polynomial_eval_mem_lowDegree hWdeg (zeroTestPoly_natDegree_le L), fun x ↦ ?_,
    fun x ↦ ?_⟩
  · obtain ⟨k, hkL, hWk⟩ := hWrange x
    rw [hWk]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [Nat.cast_zero, zeroTestPoly_eval_zero]
      constructor <;> norm_num
    · have habs := abs_zeroTestPoly_eval_le (L := L) (t := (k : ℝ))
        (by exact_mod_cast hkpos) (by exact_mod_cast hkL)
      have hI := abs_le.1 habs
      exact ⟨hI.1, by linarith [hI.2]⟩
  · obtain ⟨k, hkL, hWk⟩ := hWrange x
    rw [hWk]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [zeroTestPoly_eval_zero]
    · rw [decide_eq_false (by simp [hkpos.ne']), bitVal_false, sub_zero]
      exact abs_zeroTestPoly_eval_le (by exact_mod_cast hkpos) (by exact_mod_cast hkL)

/-- Approximate-degree bound for testing whether a low-degree `{0, …, L}`-valued count is zero. -/
theorem approxDegree_eq_zero_of_lowDegree_count {n L dW : ℕ} {W : BitString n → ℝ}
    (hWdeg : W ∈ lowDegree ℝ (Fin n) dW)
    (hWrange : ∀ x, ∃ k : ℕ, k ≤ L ∧ W x = (k : ℝ)) :
    approxDegree (1 / 3) (fun x ↦ decide (W x = 0)) ≤ (Nat.sqrt (2 * L) + 1) * dW := by
  obtain ⟨hdeg, _, happ⟩ := counting_zeroTest_approx hWdeg hWrange
  refine approxDegree_le_of_mem_lowDegree hdeg fun x ↦ ?_
  simpa using happ x

/-! ### Approximate degree of `AND_m` via De Morgan duality -/

/-- `AND_m` and `OR_m` have identical `ε`-approximate degree. -/
theorem approxDegree_threshold_self_eq_one_right (ε : ℝ≥0) (m : ℕ) :
    approxDegree ε (threshold m m) = approxDegree ε (threshold m 1) := by
  have hdm : threshold m m = fun x ↦ !(threshold m 1 fun i ↦ !x i) := by
    funext x
    rw [threshold_self, threshold_one_right]
    cases h : decide (∀ i, x i = true) with
    | true =>
      have hall : ∀ i, x i = true := of_decide_eq_true h
      simp [hall]
    | false =>
      have hnot : ¬ ∀ i, x i = true := of_decide_eq_false h
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hif : x i = false := Bool.eq_false_iff.2 hi
      have hex : ∃ j, (!x j) = true := ⟨i, by simp [hif]⟩
      rw [decide_eq_true hex]
      rfl
  rw [hdm, approxDegree_not, approxDegree_comp_not]

/-- Lower bound `m ≤ 6 · adeg(AND_m)²`. -/
theorem approxDegree_and_lower (m : ℕ) :
    m ≤ 6 * approxDegree (1 / 3) (threshold m m) ^ 2 := by
  rw [approxDegree_threshold_self_eq_one_right]
  exact card_le_six_mul_approxDegree_threshold_one_right_sq

/-- Upper bound `adeg(AND_m) ≤ ⌊√(2m)⌋ + 1`. -/
theorem approxDegree_and_upper (m : ℕ) :
    approxDegree (1 / 3) (threshold m m) ≤ Nat.sqrt (2 * m) + 1 := by
  rw [approxDegree_threshold_self_eq_one_right]
  exact approxDegree_threshold_one_right_le_sqrt

/-! ### Binomial majority error reduction -/

/-- The binomial majority polynomial `B_t(u) = ∑_{j=t+1}^{2t+1} C(2t+1, j) u^j (1 - u)^{2t+1-j}`
of degree at most `2t + 1`. -/
noncomputable def ampPoly (t : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
    C (((2 * t + 1).choose j : ℕ) : ℝ) * X ^ j * (1 - X) ^ (2 * t + 1 - j)

/-- Degree bound `deg(B_t) ≤ 2t + 1`. -/
theorem ampPoly_natDegree_le (t : ℕ) : (ampPoly t).natDegree ≤ 2 * t + 1 := by
  unfold ampPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjle : j ≤ 2 * t + 1 := (Finset.mem_Icc.1 hj).2
  have h1 : (C (((2 * t + 1).choose j : ℕ) : ℝ) * X ^ j).natDegree ≤ j :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le j)
  have h2 : ((1 - X : ℝ[X]) ^ (2 * t + 1 - j)).natDegree ≤ 2 * t + 1 - j := by
    refine natDegree_pow_le.trans ?_
    have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      natDegree_sub_le_of_le (natDegree_one.le.trans zero_le_one) natDegree_X_le
    nlinarith
  exact natDegree_mul_le.trans (by omega)

/-- Pointwise evaluation formula for `ampPoly t`. -/
theorem ampPoly_eval (t : ℕ) (u : ℝ) :
    (ampPoly t).eval u =
      ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
        ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) := by
  unfold ampPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]

/-- Symmetry `B_t(1 - u) = 1 - B_t(u)`. -/
theorem ampPoly_eval_one_sub (t : ℕ) (u : ℝ) :
    (ampPoly t).eval (1 - u) = 1 - (ampPoly t).eval u := by
  have hbinom : ∑ j ∈ Finset.range (2 * t + 2),
      ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) = 1 := by
    have h := (add_pow u (1 - u) (2 * t + 1)).symm
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h
  have hsplit : Finset.range (2 * t + 2) =
      Finset.range (t + 1) ∪ Finset.Icc (t + 1) (2 * t + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Icc (t + 1) (2 * t + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range] at hj1
    simp only [Finset.mem_Icc] at hj2
    omega
  have hrev : (ampPoly t).eval (1 - u) =
      ∑ j ∈ Finset.range (t + 1),
        ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) := by
    rw [ampPoly_eval]
    refine Finset.sum_bij (fun j _ ↦ 2 * t + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨2 * t + 1 - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsub : 2 * t + 1 - (2 * t + 1 - j) = j := by omega
      have hch : (2 * t + 1).choose (2 * t + 1 - j) = (2 * t + 1).choose j :=
        Nat.choose_symm hj.2
      rw [hch, hsub, sub_sub_cancel]
      ring
  have hsum : (ampPoly t).eval (1 - u) + (ampPoly t).eval u = 1 := by
    rw [hrev, ampPoly_eval, ← Finset.sum_union hdisj, ← hsplit, hbinom]
  linarith

/-- On `[0, 1]`, `ampPoly t` maps into `[0, 1]`. -/
theorem ampPoly_eval_mem_Icc (t : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (ampPoly t).eval u ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (ampPoly t).eval v := by
    intro v hv
    rw [ampPoly_eval]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hv0 : 0 ≤ v := hv.1
    have h1v : 0 ≤ 1 - v := by linarith [hv.2]
    positivity
  refine ⟨hnonneg u hu, ?_⟩
  have h2 := hnonneg (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [ampPoly_eval_one_sub] at h2
  linarith

/-- Exponential decay `B_t(u) ≤ (24 / 25)^t` for `u ∈ [0, 2/5]`. -/
theorem ampPoly_eval_le_of_le_two_fifths (t : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2 / 5) :
    (ampPoly t).eval u ≤ (24 / 25 : ℝ) ^ t := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hscaled : (3 / 2 : ℝ) ^ (t + 1) * (ampPoly t).eval u ≤ (6 / 5 : ℝ) ^ (2 * t + 1) := by
    rw [ampPoly_eval, Finset.mul_sum]
    calc ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
          (3 / 2 : ℝ) ^ (t + 1) *
            (((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j))
        ≤ ∑ j ∈ Finset.Icc (t + 1) (2 * t + 1),
            ((2 * t + 1).choose j : ℝ) * ((3 / 2 : ℝ) * u) ^ j * (1 - u) ^ (2 * t + 1 - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : t + 1 ≤ j := (Finset.mem_Icc.1 hj).1
          have hpow : (3 / 2 : ℝ) ^ (t + 1) ≤ (3 / 2 : ℝ) ^ j :=
            pow_le_pow_right₀ (by norm_num) hj1
          have hfac : 0 ≤ ((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j) := by
            positivity
          calc (3 / 2 : ℝ) ^ (t + 1) *
                (((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j))
              ≤ (3 / 2 : ℝ) ^ j *
                (((2 * t + 1).choose j : ℝ) * u ^ j * (1 - u) ^ (2 * t + 1 - j)) :=
                mul_le_mul_of_nonneg_right hpow hfac
            _ = ((2 * t + 1).choose j : ℝ) * ((3 / 2 : ℝ) * u) ^ j *
                (1 - u) ^ (2 * t + 1 - j) := by rw [mul_pow]; ring
      _ ≤ ∑ j ∈ Finset.range (2 * t + 2),
            ((2 * t + 1).choose j : ℝ) * ((3 / 2 : ℝ) * u) ^ j * (1 - u) ^ (2 * t + 1 - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by positivity
          intro j hj
          simp only [Finset.mem_Icc] at hj
          simp only [Finset.mem_range]
          omega
      _ = ((3 / 2 : ℝ) * u + (1 - u)) ^ (2 * t + 1) := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (6 / 5 : ℝ) ^ (2 * t + 1) := by
          refine pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (t + 1) := by positivity
  have hid : (6 / 5 : ℝ) ^ (2 * t + 1) / (3 / 2 : ℝ) ^ (t + 1) =
      (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ t := by
    rw [div_eq_iff hpos.ne']
    have h1 : (24 / 25 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = (6 / 5 : ℝ) ^ (2 * t) := by
      rw [← mul_pow, pow_mul]
      norm_num
    calc (6 / 5 : ℝ) ^ (2 * t + 1)
        = (6 / 5 : ℝ) ^ (2 * t) * (6 / 5 : ℝ) := pow_succ _ _
      _ = (24 / 25 : ℝ) ^ t * (3 / 2 : ℝ) ^ t * (6 / 5 : ℝ) := by rw [h1]
      _ = (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ t * ((3 / 2 : ℝ) ^ t * (3 / 2 : ℝ)) := by ring
      _ = (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ t * (3 / 2 : ℝ) ^ (t + 1) := by rw [← pow_succ]
  calc (ampPoly t).eval u
      ≤ (6 / 5 : ℝ) ^ (2 * t + 1) / (3 / 2 : ℝ) ^ (t + 1) := (le_div_iff₀' hpos).2 hscaled
    _ = (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ t := hid
    _ ≤ (24 / 25 : ℝ) ^ t := by
        have : (0 : ℝ) ≤ (24 / 25 : ℝ) ^ t := by positivity
        linarith

/-- Boost a `[-1/3, 4/3]`-valued `1/3`-approximant of degree `D` to a `[0, 1]`-valued
`(24 / 25)^t`-approximant of degree `(2t + 1) D`. -/
theorem error_reduction_explicit {n D : ℕ} {g : BooleanFunction n} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D)
    (hpg : ∀ x, |p x - bitVal ℝ (g x)| ≤ 1 / 3)
    (hpI : ∀ x, p x ∈ Set.Icc (-(1 / 3 : ℝ)) (4 / 3)) (t : ℕ) :
    ∃ p' : BitString n → ℝ,
      p' ∈ lowDegree ℝ (Fin n) ((2 * t + 1) * D) ∧
      (∀ x, p' x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |p' x - bitVal ℝ (g x)| ≤ (24 / 25 : ℝ) ^ t) := by
  let L : ℝ[X] := C (3 / 5 : ℝ) * X + C (1 / 5 : ℝ)
  let Q : ℝ[X] := (ampPoly t).comp L
  have hLdeg : L.natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).le.trans zero_le_one)
  have hQdeg : Q.natDegree ≤ 2 * t + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 := ampPoly_natDegree_le t
    nlinarith
  refine ⟨fun x ↦ Q.eval (p x), polynomial_eval_mem_lowDegree hp hQdeg, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hLx : L.eval (p x) ∈ Set.Icc (0 : ℝ) 1 := by
      have hx := hpI x
      simp only [L, eval_add, eval_mul, eval_C, eval_X]
      constructor <;> linarith [hx.1, hx.2]
    simpa [Q, eval_comp] using ampPoly_eval_mem_Icc t hLx
  · have hLx : L.eval (p x) ∈ Set.Icc (0 : ℝ) 1 := by
      have hx := hpI x
      simp only [L, eval_add, eval_mul, eval_C, eval_X]
      constructor <;> linarith [hx.1, hx.2]
    have hQmem := ampPoly_eval_mem_Icc t hLx
    have habs := abs_le.1 (hpg x)
    cases hgx : g x
    · simp only [hgx, bitVal_false] at habs
      have hLle : L.eval (p x) ≤ 2 / 5 := by
        simp only [L, eval_add, eval_mul, eval_C, eval_X]
        linarith [habs.2]
      simp only [Q, eval_comp, bitVal_false, sub_zero, abs_of_nonneg hQmem.1]
      exact ampPoly_eval_le_of_le_two_fifths t hLx.1 hLle
    · simp only [hgx, bitVal_true] at habs
      have hLge : 3 / 5 ≤ L.eval (p x) := by
        simp only [L, eval_add, eval_mul, eval_C, eval_X]
        linarith [habs.1]
      have hsub : 1 - L.eval (p x) ≤ 2 / 5 := by linarith
      have hsub0 : 0 ≤ 1 - L.eval (p x) := by linarith [hLx.2]
      simp only [Q, eval_comp, bitVal_true]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hQmem.2]), ← ampPoly_eval_one_sub]
      exact ampPoly_eval_le_of_le_two_fifths t hsub0 hsub

/-- Power-of-two error reduction: achieves error `≤ 1 / 2^r` in degree `(34 * r + 1) * D`. -/
theorem error_reduction_pow_two {n D : ℕ} {g : BooleanFunction n} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D)
    (hpg : ∀ x, |p x - bitVal ℝ (g x)| ≤ 1 / 3)
    (hpI : ∀ x, p x ∈ Set.Icc (-(1 / 3 : ℝ)) (4 / 3)) (r : ℕ) :
    ∃ p' : BitString n → ℝ,
      p' ∈ lowDegree ℝ (Fin n) ((34 * r + 1) * D) ∧
      (∀ x, p' x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |p' x - bitVal ℝ (g x)| ≤ (1 / 2 : ℝ) ^ r) := by
  obtain ⟨p', hp'deg, hp'I, hp'err⟩ := error_reduction_explicit hp hpg hpI (17 * r)
  have hbase : (24 / 25 : ℝ) ^ 17 ≤ 1 / 2 := by norm_num
  have hpow : (24 / 25 : ℝ) ^ (17 * r) ≤ (1 / 2 : ℝ) ^ r := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase r
  refine ⟨p', ?_, hp'I, fun x ↦ (hp'err x).trans hpow⟩
  simpa [show 2 * (17 * r) + 1 = 34 * r + 1 by ring] using hp'deg

/-- General error reduction for any `δ > 0`: degree `≤ (2 ⌈25 log(1/δ)⌉ + 1) D = O(D log(1/δ))`. -/
theorem error_reduction {n D : ℕ} {g : BooleanFunction n} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D)
    (hpg : ∀ x, |p x - bitVal ℝ (g x)| ≤ 1 / 3)
    (hpI : ∀ x, p x ∈ Set.Icc (-(1 / 3 : ℝ)) (4 / 3))
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ p' : BitString n → ℝ,
      p' ∈ lowDegree ℝ (Fin n) ((2 * Nat.ceil (25 * Real.log (1 / δ)) + 1) * D) ∧
      (∀ x, p' x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |p' x - bitVal ℝ (g x)| ≤ δ) := by
  set t := Nat.ceil (25 * Real.log (1 / δ))
  obtain ⟨p', hp'deg, hp'I, hp'err⟩ := error_reduction_explicit hp hpg hpI t
  refine ⟨p', hp'deg, hp'I, fun x ↦ (hp'err x).trans ?_⟩
  have hle_exp : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 25 : ℝ))]
  have ht : 25 * Real.log (1 / δ) ≤ (t : ℝ) := Nat.le_ceil _
  calc (24 / 25 : ℝ) ^ t
      ≤ (Real.exp (-(1 / 25 : ℝ))) ^ t := pow_le_pow_left₀ (by norm_num) hle_exp t
    _ = Real.exp (-(t : ℝ) / 25) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.2 (by linarith)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-! ### Chebyshev derivative bounds on `[1, ∞)` and conjunction composition -/

private theorem chebyshevT_monotone_nat (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ (Chebyshev.T ℝ k).eval x ∧
    (Chebyshev.T ℝ k).eval x ≤ (Chebyshev.T ℝ (k + 1)).eval x := by
  induction k with
  | zero =>
    simp [Chebyshev.T_zero, Chebyshev.T_one, hx]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h1.trans h2, ?_⟩
    have hrec : (Chebyshev.T ℝ ((k : ℤ) + 2)).eval x =
        2 * x * (Chebyshev.T ℝ ((k : ℤ) + 1)).eval x - (Chebyshev.T ℝ (k : ℤ)).eval x := by
      rw [Chebyshev.T_add_two]
      simp [eval_sub, eval_mul, eval_ofNat, eval_X]
    have h2' : ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 := by ring
    push_cast
    rw [h2', hrec]
    nlinarith

private theorem mul_chebyshevT_le_succ (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x * (Chebyshev.T ℝ (k + 1)).eval x ≤ (Chebyshev.T ℝ (k + 2)).eval x := by
  obtain ⟨h1, h2⟩ := chebyshevT_monotone_nat k hx
  have hrec : (Chebyshev.T ℝ ((k : ℤ) + 2)).eval x =
      2 * x * (Chebyshev.T ℝ ((k : ℤ) + 1)).eval x - (Chebyshev.T ℝ (k : ℤ)).eval x := by
    rw [Chebyshev.T_add_two]
    simp [eval_sub, eval_mul, eval_ofNat, eval_X]
  rw [hrec]
  nlinarith

private theorem chebyshevU_bounds (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (Chebyshev.U ℝ k).eval x ∧
    (Chebyshev.U ℝ k).eval x ≤ ((k : ℝ) + 1) * (Chebyshev.T ℝ (k + 1)).eval x := by
  induction k with
  | zero =>
    simp [Chebyshev.U_zero, Chebyshev.T_one]
    linarith
  | succ k ih =>
    obtain ⟨hU0, hUle⟩ := ih
    have hrec : (Chebyshev.U ℝ ((k : ℤ) + 1)).eval x =
        x * (Chebyshev.U ℝ (k : ℤ)).eval x + (Chebyshev.T ℝ ((k : ℤ) + 1)).eval x := by
      rw [Chebyshev.U_eq_X_mul_U_add_T]
      simp [eval_add, eval_mul, eval_X]
    have hTpos : 1 ≤ (Chebyshev.T ℝ ((k : ℤ) + 1)).eval x := by
      simpa using (chebyshevT_monotone_nat (k + 1) hx).1
    have hTmono : (Chebyshev.T ℝ ((k : ℤ) + 1)).eval x ≤ (Chebyshev.T ℝ ((k : ℤ) + 2)).eval x := by
      have h := (chebyshevT_monotone_nat (k + 1) hx).2
      push_cast at h
      simpa [add_assoc, show (1 : ℤ) + 1 = 2 by rfl] using h
    have hTmul : x * (Chebyshev.T ℝ ((k : ℤ) + 1)).eval x ≤
        (Chebyshev.T ℝ ((k : ℤ) + 2)).eval x := by
      simpa using mul_chebyshevT_le_succ k hx
    have h2 : ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 := by ring
    push_cast
    rw [hrec, h2]
    refine ⟨by nlinarith, ?_⟩
    nlinarith

/-- Derivative growth of Chebyshev polynomials on `[1, ∞)`: `0 ≤ T'_d(x) ≤ d² · T_d(x)`. -/
theorem deriv_chebyshevT_bounds (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (derivative (Chebyshev.T ℝ d)).eval x ∧
    (derivative (Chebyshev.T ℝ d)).eval x ≤ (d : ℝ) ^ 2 * (Chebyshev.T ℝ d).eval x := by
  cases d with
  | zero => simp [Chebyshev.T_zero]
  | succ k =>
    have hderiv : derivative (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) =
        ((k + 1 : ℕ) : ℝ[X]) * Chebyshev.U ℝ (k : ℤ) := by
      have h := Chebyshev.T_derivative_eq_U (R := ℝ) ((k + 1 : ℕ) : ℤ)
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsub] at h
      simpa using h
    rw [hderiv, eval_mul, eval_natCast]
    obtain ⟨hU0, hUle⟩ := chebyshevU_bounds k hx
    refine ⟨by positivity, ?_⟩
    push_cast at hUle ⊢
    nlinarith

/-- Relative variation of `T_d` on `[1, ∞)`: `0 ≤ 1 - T_d(a) / T_d(b) ≤ (b - a) · d²`. -/
theorem one_sub_chebyshevT_div_le (d : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ 1 - (Chebyshev.T ℝ d).eval a / (Chebyshev.T ℝ d).eval b ∧
    1 - (Chebyshev.T ℝ d).eval a / (Chebyshev.T ℝ d).eval b ≤ (b - a) * (d : ℝ) ^ 2 := by
  have hTb : 1 ≤ (Chebyshev.T ℝ d).eval b := (chebyshevT_monotone_nat d (ha.trans hab)).1
  have hTbpos : 0 < (Chebyshev.T ℝ d).eval b := by linarith
  have hmono : MonotoneOn (fun t : ℝ ↦ (Chebyshev.T ℝ d).eval t) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (Chebyshev.T ℝ d).continuous.continuousOn
      (Chebyshev.T ℝ d).differentiable.differentiableOn fun t ht ↦ ?_
    rw [Polynomial.deriv]
    exact (deriv_chebyshevT_bounds d (interior_subset ht)).1
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hTbpos.ne']
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (Chebyshev.T ℝ d).eval t)
      (fun t ↦ (derivative (Chebyshev.T ℝ d)).eval t) hlt
      (Chebyshev.T ℝ d).continuous.continuousOn fun t _ ↦ (Chebyshev.T ℝ d).hasDerivAt t
    have hξ1 : 1 ≤ ξ := ha.trans hξ.1.le
    have hξb : ξ ≤ b := hξ.2.le
    have hTξle : (Chebyshev.T ℝ d).eval ξ ≤ (Chebyshev.T ℝ d).eval b :=
      hmono hξ1 (ha.trans hab) hξb
    obtain ⟨hD0, hDle⟩ := deriv_chebyshevT_bounds d hξ1
    have hdiff : (Chebyshev.T ℝ d).eval b - (Chebyshev.T ℝ d).eval a =
        (b - a) * (derivative (Chebyshev.T ℝ d)).eval ξ := by
      have hba : b - a ≠ 0 := by linarith
      rw [eq_div_iff hba] at hslope
      linarith
    have hdiff_nonneg : 0 ≤ (Chebyshev.T ℝ d).eval b - (Chebyshev.T ℝ d).eval a := by
      rw [hdiff]
      exact mul_nonneg (by linarith) hD0
    have hdiff_le : (Chebyshev.T ℝ d).eval b - (Chebyshev.T ℝ d).eval a ≤
        (b - a) * (d : ℝ) ^ 2 * (Chebyshev.T ℝ d).eval b := by
      rw [hdiff]
      have h1 : (derivative (Chebyshev.T ℝ d)).eval ξ ≤ (d : ℝ) ^ 2 * (Chebyshev.T ℝ d).eval b :=
        hDle.trans (mul_le_mul_of_nonneg_left hTξle (by positivity))
      nlinarith
    have hrewrite : 1 - (Chebyshev.T ℝ d).eval a / (Chebyshev.T ℝ d).eval b =
        ((Chebyshev.T ℝ d).eval b - (Chebyshev.T ℝ d).eval a) / (Chebyshev.T ℝ d).eval b := by
      field_simp
    rw [hrewrite]
    exact ⟨div_nonneg hdiff_nonneg hTbpos.le,
      (div_le_iff₀ hTbpos).2 (by linarith)⟩

/-- Bounded-error conjunction composition: if `m ≥ 1` and each `g_i` has `1/3`-approximate degree
`≤ d`, then `⋀_i g_i` has `1/3`-approximate degree `O(d · √m · log(m + 1))`. -/
theorem approxDegree_and_bounded {n m d : ℕ} (hm : 1 ≤ m) {g : Fin m → BooleanFunction n}
    (hg : ∀ i, approxDegree (1 / 3) (g i) ≤ d) :
    approxDegree (1 / 3) (fun x ↦ decide (∀ i, g i x = true)) ≤
      (Nat.sqrt (6 * m) + 1) * (34 * (Nat.log 2 (84 * m) + 1) + 1) * d := by
  set r := Nat.log 2 (84 * m) + 1
  have h2r : 84 * m < 2 ^ r := Nat.lt_pow_succ_log_self (by norm_num) (84 * m)
  have hδ : (1 / 2 : ℝ) ^ r ≤ 1 / (84 * (m : ℝ)) := by
    rw [one_div_pow]
    have hpos : (0 : ℝ) < 84 * (m : ℝ) := by positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast h2r.le)
  have hboost : ∀ i : Fin m, ∃ p' : BitString n → ℝ,
      p' ∈ lowDegree ℝ (Fin n) ((34 * r + 1) * d) ∧
      (∀ x, p' x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |p' x - bitVal ℝ (g i x)| ≤ (1 / 2 : ℝ) ^ r) := by
    intro i
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := g i)
    have hpg' : ∀ x, |p x - bitVal ℝ (g i x)| ≤ 1 / 3 := fun x ↦ by
      have hx := hpg x
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hx
      exact hx
    have hpI : ∀ x, p x ∈ Set.Icc (-(1 / 3 : ℝ)) (4 / 3) := fun x ↦ by
      have habs := abs_le.1 (hpg' x)
      cases hgi : g i x <;> rw [hgi] at habs <;>
        simp only [bitVal_false, bitVal_true] at habs <;>
        constructor <;> linarith [habs.1, habs.2]
    obtain ⟨p', hp'deg, hp'I, hp'err⟩ :=
      error_reduction_pow_two (lowDegree_mono (hg i) hp) hpg' hpI r
    exact ⟨p', hp'deg, hp'I, hp'err⟩
  choose p' hp'deg hp'I hp'err using hboost
  set S : BitString n → ℝ := fun x ↦ ∑ i : Fin m, (1 - p' i x)
  have hSdeg : S ∈ lowDegree ℝ (Fin n) ((34 * r + 1) * d) := by
    have hS : S = ∑ i : Fin m, (1 - p' i) := by
      funext x
      simp [S, Finset.sum_apply]
    rw [hS]
    exact sum_mem_lowDegree _ fun i _ ↦ one_sub_mem_lowDegree (hp'deg i)
  set D := Nat.sqrt (6 * m) + 1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set N : ℝ := (m : ℝ) - 1 / 2 with hNdef
  have hNpos : 0 < N := by linarith [hNdef]
  have hNge : (m : ℝ) / 2 ≤ N := by linarith [hNdef]
  set u : ℝ[X] := C ((m : ℝ) / N) - C (1 / N) * X
  have hu (t : ℝ) : u.eval t = (m - t) / N := by
    simp only [u, eval_sub, eval_C, eval_mul, eval_X]
    ring
  have hu0 : u.eval 0 = 1 + 1 / (2 * N) := by
    rw [hu]
    field_simp
    linarith [hNdef]
  have hD2_gt : 6 * m < D ^ 2 := by
    simpa [D, sq] using Nat.lt_succ_sqrt (6 * m)
  have hD2_le : (D : ℝ) ^ 2 ≤ 14 * (m : ℝ) := by
    have hsq : Nat.sqrt (6 * m) ^ 2 ≤ 6 * m := Nat.sqrt_le' (6 * m)
    have hsqR : (Nat.sqrt (6 * m) : ℝ) ^ 2 ≤ 6 * (m : ℝ) := by exact_mod_cast hsq
    have h2 : (D : ℝ) = (Nat.sqrt (6 * m) : ℝ) + 1 := by simp [D]
    rw [h2]
    have hcross : 2 * (Nat.sqrt (6 * m) : ℝ) ≤ 6 * (m : ℝ) + 1 := by
      nlinarith [sq_nonneg ((Nat.sqrt (6 * m) : ℝ) - 1)]
    nlinarith
  set τ := (Chebyshev.T ℝ D).eval (u.eval 0)
  have hτ : 3 ≤ τ := by
    have h := Chebyshev.one_add_sq_mul_le_eval_T D (μ := 1 / (2 * N)) (by positivity)
    have hD2R : (6 * m : ℝ) ≤ D ^ 2 := by exact_mod_cast hD2_gt.le
    have hmul : 2 ≤ (D : ℝ) ^ 2 * (1 / (2 * N)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith [hNdef]
    simp only [τ, hu0]
    linarith
  have hτpos : 0 < τ := by linarith
  set Q : ℝ[X] := C τ⁻¹ * (Chebyshev.T ℝ D).comp u
  have hQdeg : Q.natDegree ≤ D := by
    have hudeg : u.natDegree ≤ 1 :=
      natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)
        ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    have hTu : ((Chebyshev.T ℝ D).comp u).natDegree ≤ D := by
      refine natDegree_comp_le.trans ?_
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      nlinarith
    exact (natDegree_C_mul_le _ _).trans hTu
  refine approxDegree_le_of_mem_lowDegree (p := fun x ↦ Q.eval (S x)) ?_ fun x ↦ ?_
  · have hdeg := polynomial_eval_mem_lowDegree hSdeg hQdeg
    simpa [Nat.mul_assoc] using hdeg
  · have hQeval (t : ℝ) : Q.eval t = (Chebyshev.T ℝ D).eval (u.eval t) / τ := by
      simp only [Q, eval_mul, eval_C, eval_comp]
      ring
    by_cases hall : ∀ i, g i x = true
    · rw [decide_eq_true hall, bitVal_true, hQeval]
      have hS0 : 0 ≤ S x := Finset.sum_nonneg fun i _ ↦ by linarith [(hp'I i x).2]
      have hSle : S x ≤ 1 / 84 := by
        calc S x
            ≤ ∑ _i : Fin m, (1 / 2 : ℝ) ^ r := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := abs_le.1 (hp'err i x)
              rw [hall i, bitVal_true] at hi
              linarith [hi.1]
          _ = (m : ℝ) * (1 / 2 : ℝ) ^ r := by simp
          _ ≤ (m : ℝ) * (1 / (84 * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hδ (by positivity)
          _ = 1 / 84 := by field_simp
      have hu1 : 1 ≤ u.eval (S x) := by
        rw [hu, one_le_div hNpos]
        linarith [hNdef]
      have hule : u.eval (S x) ≤ u.eval 0 := by
        rw [hu, hu]
        exact div_le_div_of_nonneg_right (by linarith) hNpos.le
      obtain ⟨hdiff0, hdiff_le⟩ := one_sub_chebyshevT_div_le D hu1 hule
      have hgap : u.eval 0 - u.eval (S x) ≤ 1 / (42 * (m : ℝ)) := by
        rw [hu, hu, ← sub_div, show (m : ℝ) - 0 - ((m : ℝ) - S x) = S x by ring]
        calc S x / N
            ≤ (1 / 84) / ((m : ℝ) / 2) :=
              div_le_div₀ (by norm_num) hSle (by positivity) hNge
          _ = 1 / (42 * (m : ℝ)) := by field_simp; ring
      have hbound : (u.eval 0 - u.eval (S x)) * (D : ℝ) ^ 2 ≤ 1 / 3 := by
        calc (u.eval 0 - u.eval (S x)) * (D : ℝ) ^ 2
            ≤ (1 / (42 * (m : ℝ))) * (14 * (m : ℝ)) :=
              mul_le_mul hgap hD2_le (by positivity) (by positivity)
          _ = 1 / 3 := by field_simp; norm_num
      have habs : |(Chebyshev.T ℝ D).eval (u.eval (S x)) / τ - 1| =
          1 - (Chebyshev.T ℝ D).eval (u.eval (S x)) / τ := by
        rw [abs_sub_comm, abs_of_nonneg hdiff0]
      rw [habs]
      exact (hdiff_le.trans hbound).trans (by norm_num)
    · rw [decide_eq_false hall, bitVal_false, sub_zero, hQeval]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hi₀f : g i₀ x = false := Bool.eq_false_iff.2 hi₀
      have hSge : 1 / 2 ≤ S x := by
        have hterm : 1 / 2 ≤ 1 - p' i₀ x := by
          have hi := abs_le.1 (hp'err i₀ x)
          rw [hi₀f, bitVal_false, sub_zero] at hi
          have h12 : (1 / 2 : ℝ) ^ r ≤ 1 / 2 :=
            hδ.trans (by
              rw [one_div_le_one_div (by positivity) (by norm_num)]
              linarith)
          linarith [hi.2]
        have hle := Finset.single_le_sum (f := fun i ↦ 1 - p' i x)
          (fun i _ ↦ by linarith [(hp'I i x).2]) (Finset.mem_univ i₀)
        exact hterm.trans hle
      have hSle : S x ≤ m := by
        calc S x
            ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by linarith [(hp'I i x).1]
          _ = m := by simp
      have huabs : |u.eval (S x)| ≤ 1 := by
        rw [hu, abs_le, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
        constructor <;> linarith [hNdef]
      have hT := Chebyshev.abs_eval_T_real_le_one D huabs
      rw [abs_div, abs_of_pos hτpos]
      calc |(Chebyshev.T ℝ D).eval (u.eval (S x))| / τ
          ≤ 1 / τ := div_le_div_of_nonneg_right hT hτpos.le
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hτ
        _ = ((1 / 3 : ℝ≥0) : ℝ) := by norm_num

/-- Conjunction of `m` exact degree-`d` Boolean functions has `1/3`-approximate degree at most
`(⌊√(2m)⌋ + 1) · d`. -/
theorem approxDegree_and_exact {n m d : ℕ} {h : Fin m → BooleanFunction n}
    (hh : ∀ i, (fun x ↦ bitVal ℝ (h i x)) ∈ lowDegree ℝ (Fin n) d) :
    approxDegree (1 / 3) (fun x ↦ decide (∀ i, h i x = true)) ≤ (Nat.sqrt (2 * m) + 1) * d := by
  let W : BitString n → ℝ := fun x ↦ ∑ i : Fin m, (1 - bitVal ℝ (h i x))
  have hWdeg : W ∈ lowDegree ℝ (Fin n) d := by
    have hWeq : W = ∑ i : Fin m, (1 - fun x ↦ bitVal ℝ (h i x)) := by
      funext x
      simp [W, Finset.sum_apply]
    rw [hWeq]
    exact sum_mem_lowDegree _ fun i _ ↦ one_sub_mem_lowDegree (hh i)
  have hWrange : ∀ x, ∃ k : ℕ, k ≤ m ∧ W x = (k : ℝ) := by
    intro x
    refine ⟨#(Finset.univ.filter fun i : Fin m ↦ h i x = false),
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m), ?_⟩
    simp only [W, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h i x <;> simp
  have hpred : (fun x ↦ decide (∀ i, h i x = true)) = fun x ↦ decide (W x = 0) := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro hall
      simp only [W]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    · intro hW0 i
      have hterm : 1 - bitVal ℝ (h i x) = 0 := by
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ 1 - bitVal ℝ (h j x) := by
          intro j _
          cases h j x <;> simp
        exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hW0 i (Finset.mem_univ i)
      cases hv : h i x
      · simp [hv] at hterm
      · rfl
  rw [hpred]
  exact approxDegree_eq_zero_of_lowDegree_count hWdeg hWrange

end CslibFrontier.QueryComplexity
