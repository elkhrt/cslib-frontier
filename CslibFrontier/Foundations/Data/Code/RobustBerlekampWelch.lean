module

public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
public import CslibFrontier.Foundations.Data.Code.RemezInequalities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange

/-!
# Constructive Robust Berlekamp-Welch Decoding via Linear Programming

Constructive Phase-I Simplex feasibility solver for arbitrary linear systems `A *ᵥ x ≤ b` over
linearly ordered fields, together with a two-LP algorithmic Robust Berlekamp-Welch decoder for
noisy and adversarially corrupted evaluations of univariate polynomials on `δ`-separated grids.

## Main definitions

* `CslibFrontier.Code.solveLinearFeasibility`: constructive exact linear-program feasibility solver
  for `A *ᵥ x ≤ b` over any linearly ordered field via Phase-I reduction to the Simplex algorithm.
* `CslibFrontier.Code.rebwLP1Matrix`, `CslibFrontier.Code.rebwLP1Rhs`,
  `CslibFrontier.Code.rebwLP2Matrix`, `CslibFrontier.Code.rebwLP2Rhs`: constraint matrices and
  right-hand sides of the two linear programs.
* `CslibFrontier.Code.rebwAlgParam`, `CslibFrontier.Code.rebwAlg`: parameterized and standard
  constructive two-LP Robust Berlekamp-Welch decoders.

## Main results

* `CslibFrontier.Code.solveLinearFeasibility_spec`: soundness of `solveLinearFeasibility` whenever
  a feasible solution exists.
* `CslibFrontier.Code.rebwAlgParam_correct`: general parameterized two-LP recovery guarantee.
* `CslibFrontier.Code.robustBerlekampWelch`: recovery on `[-1, 1]` within `(10 / δ)^(2n) * ε` on
  at least `n - 2k` points.
* `CslibFrontier.Code.robustBerlekampWelch_factorial_rescaled`: sharpened pure-exponential
  recovery `4000^B * ε` for uniformly separated grids with `δ ≥ 1 / (2B)`.
* `CslibFrontier.Code.robustBerlekampWelch_remez_extrapolation`: noisy extrapolation to any
  target `L ≥ b` combining the two-LP decoder with the discrete Remez inequality.
-/

public section

namespace CslibFrontier.Code

open scoped BigOperators
open Polynomial Matrix

/-! ### Constructive Phase-I Simplex LP feasibility solver -/

section PhaseISimplex

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegative shift `M = max(0, max_i (-b i))` making `b i + M ≥ 0` for all `i`. -/
def lpShift {m : ℕ} (b : Fin m → K) : K :=
  Finset.univ.fold max (0 : K) fun i : Fin m ↦ -b i

omit [IsStrictOrderedRing K] in
theorem zero_le_lpShift {m : ℕ} (b : Fin m → K) : (0 : K) ≤ lpShift b := by
  unfold lpShift
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

theorem le_add_lpShift {m : ℕ} (b : Fin m → K) (i : Fin m) : (0 : K) ≤ b i + lpShift b := by
  have hfold : ∀ (s : Finset (Fin m)), i ∈ s → -b i ≤ s.fold max (0 : K) (fun j ↦ -b j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h (Finset.notMem_empty _)
    | @insert a s ha ih =>
      intro hi
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih his)
  have hle : -b i ≤ lpShift b := hfold Finset.univ (Finset.mem_univ i)
  linarith

/-- Phase-I constraint matrix for `A *ᵥ (x⁺ - x⁻) + u • 1 ≤ b + M • 1` and `u ≤ M` over
`2d + 1` nonnegative variables `(x⁺, x⁻, u)`. -/
def phaseIMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) :
    Matrix (Fin (m + 1)) (Fin (2 * d + 1)) K :=
  Matrix.of fun i j ↦
    if hi : i.1 < m then
      if hj1 : j.1 < d then A ⟨i.1, hi⟩ ⟨j.1, hj1⟩
      else if hj2 : j.1 < 2 * d then -A ⟨i.1, hi⟩ ⟨j.1 - d, by omega⟩
      else 1
    else
      if j.1 = 2 * d then 1 else 0

/-- Phase-I right-hand side `(b + M • 1, M) ≥ 0`. -/
def phaseIRhs {m : ℕ} (b : Fin m → K) : Fin (m + 1) → K :=
  fun i ↦ if hi : i.1 < m then b ⟨i.1, hi⟩ + lpShift b else lpShift b

/-- Phase-I objective maximizing `u` (the `(2d)`-th variable). -/
def phaseIObj (d : ℕ) : Fin (2 * d + 1) → K :=
  fun j ↦ if j.1 = 2 * d then 1 else 0

theorem zero_le_phaseIRhs {m : ℕ} (b : Fin m → K) : (0 : Fin (m + 1) → K) ≤ phaseIRhs b := by
  intro i
  simp only [Pi.zero_apply, phaseIRhs]
  split_ifs with hi
  · exact le_add_lpShift b ⟨i.1, hi⟩
  · exact zero_le_lpShift b

/-- Constructive exact linear-program feasibility solver for `A *ᵥ x ≤ b` over any
linearly ordered field `K`, via Phase-I reduction to `Cslib.Algorithms.Lean.Simplex`. -/
def solveLinearFeasibility {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    Fin d → K :=
  match (Cslib.Algorithms.Lean.Simplex.slackDictionary
    (phaseIMatrix A) (phaseIRhs b) (phaseIObj d)).simplex with
  | .optimal D =>
      fun j ↦
        D.basicSolution (Fin.castAdd (m + 1) ⟨j.1, by omega⟩) -
        D.basicSolution (Fin.castAdd (m + 1) ⟨d + j.1, by omega⟩)
  | .unbounded _ _ => 0
  | .outOfFuel _ => 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem phaseI_mulVec_eval {m d : ℕ} (A : Matrix (Fin m) (Fin d) K)
    (z : Fin (2 * d + 1) → K) :
    (∀ i : Fin m,
      (phaseIMatrix A *ᵥ z) ⟨i.1, by omega⟩ =
        (A *ᵥ fun j : Fin d ↦ z ⟨j.1, by omega⟩ - z ⟨d + j.1, by omega⟩) i +
          z ⟨2 * d, by omega⟩) ∧
    (phaseIMatrix A *ᵥ z) ⟨m, by omega⟩ = z ⟨2 * d, by omega⟩ := by
  constructor
  · intro i
    simp only [mulVec, dotProduct, phaseIMatrix, Matrix.of_apply, i.2, ↓reduceDIte]
    rw [Fin.sum_univ_castSucc]
    have hlast : (if h1 : (Fin.last (2 * d)).1 < d then A i ⟨(Fin.last (2 * d)).1, h1⟩
        else if h2 : (Fin.last (2 * d)).1 < 2 * d then
          -A i ⟨(Fin.last (2 * d)).1 - d, by omega⟩
        else (1 : K)) * z (Fin.last (2 * d)) = z ⟨2 * d, by omega⟩ := by
      simp only [Fin.val_last]
      have h1 : ¬ (2 * d < d) := by omega
      simp [h1]; rfl
    rw [hlast]
    congr 1
    have h2d : ∑ j : Fin (2 * d),
        (if h1 : j.1 < d then A i ⟨j.1, h1⟩
          else if h2 : j.1 < 2 * d then -A i ⟨j.1 - d, by omega⟩
          else (1 : K)) * z (Fin.castSucc j) =
        ∑ j : Fin d, A i j * (z ⟨j.1, by omega⟩ - z ⟨d + j.1, by omega⟩) := by
      let e : Fin (d + d) ≃ Fin (2 * d) := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      have hL : ∑ j : Fin d,
          (if h1 : (e (Fin.castAdd d j)).1 < d then A i ⟨(e (Fin.castAdd d j)).1, h1⟩
            else if h2 : (e (Fin.castAdd d j)).1 < 2 * d then
              -A i ⟨(e (Fin.castAdd d j)).1 - d, by omega⟩
            else (1 : K)) * z (Fin.castSucc (e (Fin.castAdd d j))) =
          ∑ j : Fin d, A i j * z ⟨j.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : (e (Fin.castAdd d j)).1 = j.1 := by simp [e]
        simp only [hv, j.2, ↓reduceDIte]
        congr 1
      have hR : ∑ j : Fin d,
          (if h1 : (e (Fin.natAdd d j)).1 < d then A i ⟨(e (Fin.natAdd d j)).1, h1⟩
            else if h2 : (e (Fin.natAdd d j)).1 < 2 * d then
              -A i ⟨(e (Fin.natAdd d j)).1 - d, by omega⟩
            else (1 : K)) * z (Fin.castSucc (e (Fin.natAdd d j))) =
          ∑ j : Fin d, -(A i j * z ⟨d + j.1, by omega⟩) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : (e (Fin.natAdd d j)).1 = d + j.1 := by simp [e]; omega
        have hn1 : ¬ (d + j.1 < d) := by omega
        have hn2 : d + j.1 < 2 * d := by omega
        simp only [hv, hn1, hn2, ↓reduceDIte, neg_mul]
        congr 1
        have h1 : (⟨d + j.1 - d, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
        have h2 : Fin.castSucc (e (Fin.natAdd d j)) = ⟨d + j.1, by omega⟩ := Fin.ext hv
        rw [h1, h2]
      rw [hL, hR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact h2d
  · simp only [mulVec, dotProduct, phaseIMatrix, Matrix.of_apply, lt_irrefl, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨2 * d, by omega⟩ : Fin (2 * d + 1))]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ 2 * d := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem phaseIObj_dot {d : ℕ} (z : Fin (2 * d + 1) → K) :
    phaseIObj d ⬝ᵥ z = z ⟨2 * d, by omega⟩ := by
  simp only [dotProduct, phaseIObj]
  rw [Finset.sum_eq_single (⟨2 * d, by omega⟩ : Fin (2 * d + 1))]
  · simp
  · intro j _ hj
    have hne : j.1 ≠ 2 * d := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Soundness of `solveLinearFeasibility`: whenever `A *ᵥ x ≤ b` has a feasible solution,
`solveLinearFeasibility A b` returns an exact feasible solution. -/
theorem solveLinearFeasibility_spec {m d : ℕ} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    (hfeas : ∃ x : Fin d → K, A *ᵥ x ≤ b) :
    A *ᵥ solveLinearFeasibility A b ≤ b := by
  have hb0 := zero_le_phaseIRhs b
  have hbdd : BddAbove ((phaseIObj d ⬝ᵥ ·) ''
      {z : Fin (2 * d + 1) → K | 0 ≤ z ∧ phaseIMatrix A *ᵥ z ≤ phaseIRhs b}) := by
    refine ⟨lpShift b, ?_⟩
    rintro _ ⟨z, ⟨_, hz_le⟩, rfl⟩
    dsimp only
    rw [phaseIObj_dot]
    have hlast := hz_le ⟨m, by omega⟩
    rw [(phaseI_mulVec_eval A z).2] at hlast
    simpa [phaseIRhs] using hlast
  rcases Cslib.Algorithms.Lean.Simplex.simplex_slackDictionary_spec
      (phaseIMatrix A) (phaseIRhs b) (phaseIObj d) hb0 with
    ⟨D, hrun, hgreat, _, hAz, hval⟩ | ⟨_, hunb⟩
  · obtain ⟨x₀, hx₀⟩ := hfeas
    let z₀ : Fin (2 * d + 1) → K := fun j ↦
      if h1 : j.1 < d then max (x₀ ⟨j.1, h1⟩) 0
      else if h2 : j.1 < 2 * d then max (-x₀ ⟨j.1 - d, by omega⟩) 0
      else lpShift b
    have hz₀_nonneg : (0 : Fin (2 * d + 1) → K) ≤ z₀ := by
      intro j
      simp only [Pi.zero_apply, z₀]
      split_ifs
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact zero_le_lpShift b
    have hz₀_diff : (fun j : Fin d ↦ z₀ ⟨j.1, by omega⟩ - z₀ ⟨d + j.1, by omega⟩) = x₀ := by
      ext j
      simp only [z₀, j.2, ↓reduceDIte]
      have hn1 : ¬ (d + j.1 < d) := by omega
      have hn2 : d + j.1 < 2 * d := by omega
      simp only [hn1, hn2, ↓reduceDIte]
      have hsub : (⟨d + j.1 - d, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
      rcases le_total (x₀ j) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hz₀_last : z₀ ⟨2 * d, by omega⟩ = lpShift b := by
      have hn1 : ¬ (2 * d < d) := by omega
      simp [z₀, hn1]
    have hz₀_feas : phaseIMatrix A *ᵥ z₀ ≤ phaseIRhs b := by
      intro i
      by_cases hi : i.1 < m
      · have h1 := (phaseI_mulVec_eval A z₀).1 ⟨i.1, hi⟩
        have hxi := hx₀ ⟨i.1, hi⟩
        simp only [phaseIRhs, hi, ↓reduceDIte]
        rw [h1, hz₀_diff, hz₀_last]
        linarith
      · have him : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
        rw [him, (phaseI_mulVec_eval A z₀).2, hz₀_last]
        simp [phaseIRhs]
    have hM_le : lpShift b ≤ D.objConst := by
      refine hgreat.2 ⟨z₀, ⟨hz₀_nonneg, hz₀_feas⟩, ?_⟩
      dsimp only
      rw [phaseIObj_dot, hz₀_last]
    set zStar : Fin (2 * d + 1) → K := fun j ↦ D.basicSolution (Fin.castAdd (m + 1) j)
    have hzStar_last : lpShift b ≤ zStar ⟨2 * d, by omega⟩ := by
      rw [← phaseIObj_dot zStar, hval]
      exact hM_le
    unfold solveLinearFeasibility
    rw [hrun]
    intro i
    have hi_le := hAz ⟨i.1, by omega⟩
    have h1 := (phaseI_mulVec_eval A zStar).1 i
    simp only [phaseIRhs, i.2, ↓reduceDIte] at hi_le
    rw [h1] at hi_le
    change (A *ᵥ fun j : Fin d ↦ zStar ⟨j.1, by omega⟩ - zStar ⟨d + j.1, by omega⟩) i ≤ b i
    linarith
  · exact absurd hbdd hunb

end PhaseISimplex

/-! ### Constructive Two-LP Robust Berlekamp-Welch Decoder -/

section RobustBerlekampWelch

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Polynomial reconstruction from coefficient vector `c : Fin m → K`. -/
noncomputable def polyOfCoeffs {m : ℕ} (c : Fin m → K) : Polynomial K :=
  ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ j.1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem natDegree_polyOfCoeffs_le {m : ℕ} (c : Fin m → K) :
    (polyOfCoeffs c).natDegree ≤ m - 1 := by
  unfold polyOfCoeffs
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_X_pow_le (c j) j.1).trans ?_
  omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_polyOfCoeffs {m : ℕ} (c : Fin m → K) (x : K) :
    (polyOfCoeffs c).eval x = ∑ j : Fin m, c j * x ^ j.1 := by
  rw [polyOfCoeffs, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Monic degree-`k` polynomial `X^k + ∑_{j < k} s_j X^j` from coefficient vector `s`. -/
noncomputable def monicPolyOfCoeffs {k : ℕ} (s : Fin k → K) : Polynomial K :=
  Polynomial.X ^ k + polyOfCoeffs s

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem monic_monicPolyOfCoeffs {k : ℕ} (s : Fin k → K) : (monicPolyOfCoeffs s).Monic := by
  unfold monicPolyOfCoeffs
  by_cases hk : k = 0
  · subst hk
    simp [polyOfCoeffs]
  · refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow k) ?_
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [Polynomial.degree_X_pow]
    have hlt : (polyOfCoeffs s).natDegree < k :=
      lt_of_le_of_lt (natDegree_polyOfCoeffs_le s) (by omega)
    exact_mod_cast hlt

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem natDegree_monicPolyOfCoeffs {k : ℕ} (s : Fin k → K) :
    (monicPolyOfCoeffs s).natDegree = k := by
  unfold monicPolyOfCoeffs
  by_cases hk : k = 0
  · subst hk; simp [polyOfCoeffs]
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow k
    · rw [Polynomial.natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_polyOfCoeffs_le s) (by omega)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_monicPolyOfCoeffs {k : ℕ} (s : Fin k → K) (x : K) :
    (monicPolyOfCoeffs s).eval x = x ^ k + ∑ j : Fin k, s j * x ^ j.1 := by
  simp [monicPolyOfCoeffs, eval_polyOfCoeffs]

/-- First LP constraint matrix (`(2k + 2n) × n`) encoding `|s_j| ≤ C(k, j) R^(k - j)` and
`|r(x_i) - y_i s(x_i)| ≤ B₁`. -/
def rebwLP1Matrix {n : ℕ} (k : ℕ) (_hk : k ≤ n) (x y : Fin n → K) :
    Matrix (Fin (2 * k + 2 * n)) (Fin n) K :=
  Matrix.of fun row col ↦
    if h1 : row.1 < k then
      if col.1 = (n - k) + row.1 then 1 else 0
    else if h2 : row.1 < 2 * k then
      if col.1 = (n - k) + (row.1 - k) then -1 else 0
    else if h3 : row.1 < 2 * k + n then
      let i : Fin n := ⟨row.1 - 2 * k, by omega⟩
      if hcol : col.1 < n - k then x i ^ col.1
      else -(y i * x i ^ (col.1 - (n - k)))
    else
      let i : Fin n := ⟨row.1 - (2 * k + n), by omega⟩
      if hcol : col.1 < n - k then -(x i ^ col.1)
      else y i * x i ^ (col.1 - (n - k))

/-- First LP right-hand side (`2k + 2n` constraints) with radius `R` and residual bound `B₁`. -/
def rebwLP1Rhs {n : ℕ} (k : ℕ) (x y : Fin n → K) (R B₁ : K) : Fin (2 * k + 2 * n) → K :=
  fun row ↦
    if h1 : row.1 < k then (k.choose row.1 : K) * R ^ (k - row.1)
    else if h2 : row.1 < 2 * k then (k.choose (row.1 - k) : K) * R ^ (k - (row.1 - k))
    else if h3 : row.1 < 2 * k + n then
      let i : Fin n := ⟨row.1 - 2 * k, by omega⟩
      B₁ + y i * x i ^ k
    else
      let i : Fin n := ⟨row.1 - (2 * k + n), by omega⟩
      B₁ - y i * x i ^ k

/-- Second LP constraint matrix (`2n × (n - 2k)`) encoding `|s(x_i) (q(x_i) - y_i)| ≤ B₂`. -/
def rebwLP2Matrix {n : ℕ} (k : ℕ) (x : Fin n → K) (s : Polynomial K) :
    Matrix (Fin (2 * n)) (Fin (n - 2 * k)) K :=
  Matrix.of fun row col ↦
    if h1 : row.1 < n then
      let i : Fin n := ⟨row.1, h1⟩;
      s.eval (x i) * x i ^ col.1
    else
      let i : Fin n := ⟨row.1 - n, by omega⟩;
      -(s.eval (x i) * x i ^ col.1)

/-- Second LP right-hand side (`2n` constraints) with weighted residual bound `B₂`. -/
def rebwLP2Rhs {n : ℕ} (x y : Fin n → K) (s : Polynomial K) (B₂ : K) : Fin (2 * n) → K :=
  fun row ↦
    if h1 : row.1 < n then
      let i : Fin n := ⟨row.1, h1⟩;
      B₂ + y i * s.eval (x i)
    else
      let i : Fin n := ⟨row.1 - n, by omega⟩;
      B₂ - y i * s.eval (x i)

/-- Characterization of feasibility for the first linear program. -/
theorem rebwLP1_feasible_iff {n k : ℕ} (hk : k ≤ n) (x y : Fin n → K) (R B₁ : K)
    (v : Fin n → K) :
    rebwLP1Matrix k hk x y *ᵥ v ≤ rebwLP1Rhs k x y R B₁ ↔
      let r := polyOfCoeffs (fun j : Fin (n - k) ↦ v ⟨j.1, by omega⟩)
      let s := monicPolyOfCoeffs (fun j : Fin k ↦ v ⟨(n - k) + j.1, by omega⟩)
      (∀ j : Fin k, |v ⟨(n - k) + j.1, by omega⟩| ≤ (k.choose j.1 : K) * R ^ (k - j.1)) ∧
      (∀ i : Fin n, |r.eval (x i) - y i * s.eval (x i)| ≤ B₁) := by
  dsimp only
  set r := polyOfCoeffs (fun j : Fin (n - k) ↦ v ⟨j.1, by omega⟩)
  set s := monicPolyOfCoeffs (fun j : Fin k ↦ v ⟨(n - k) + j.1, by omega⟩)
  have hmul_eval : ∀ (i : Fin n),
      (∑ col : Fin n,
        (if hcol : col.1 < n - k then x i ^ col.1
          else -(y i * x i ^ (col.1 - (n - k)))) * v col) =
      r.eval (x i) - y i * (s.eval (x i) - x i ^ k) := by
    intro i
    let e : Fin ((n - k) + k) ≃ Fin n := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hL : ∑ j : Fin (n - k),
        (if hcol : (e (Fin.castAdd k j)).1 < n - k then x i ^ (e (Fin.castAdd k j)).1
          else -(y i * x i ^ ((e (Fin.castAdd k j)).1 - (n - k)))) *
          v (e (Fin.castAdd k j)) = r.eval (x i) := by
      rw [eval_polyOfCoeffs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : (e (Fin.castAdd k j)).1 = j.1 := by simp [e]
      simp only [hv, j.2, ↓reduceDIte]
      rw [mul_comm]
      have hveq : e (Fin.castAdd k j) = ⟨j.1, by omega⟩ := Fin.ext hv
      rw [hveq]
    have hR : ∑ j : Fin k,
        (if hcol : (e (Fin.natAdd (n - k) j)).1 < n - k then
          x i ^ (e (Fin.natAdd (n - k) j)).1
        else -(y i * x i ^ ((e (Fin.natAdd (n - k) j)).1 - (n - k)))) *
          v (e (Fin.natAdd (n - k) j)) = -(y i * (s.eval (x i) - x i ^ k)) := by
      rw [eval_monicPolyOfCoeffs, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : (e (Fin.natAdd (n - k) j)).1 = (n - k) + j.1 := by simp [e]
      have hn : ¬ ((n - k) + j.1 < n - k) := by omega
      simp only [hv, hn, ↓reduceDIte]
      have hsub : (n - k) + j.1 - (n - k) = j.1 := by omega
      rw [hsub]
      have hveq : e (Fin.natAdd (n - k) j) = ⟨(n - k) + j.1, by omega⟩ := Fin.ext hv
      rw [hveq]; ring
    rw [hL, hR]; ring
  constructor
  · intro hle
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hpos := hle ⟨j.1, by omega⟩
      have hneg := hle ⟨k + j.1, by omega⟩
      simp only [mulVec, dotProduct, rebwLP1Matrix, rebwLP1Rhs, Matrix.of_apply, j.2, ↓reduceDIte]
        at hpos hneg
      have hpos' : v ⟨(n - k) + j.1, by omega⟩ ≤ (k.choose j.1 : K) * R ^ (k - j.1) := by
        rw [Finset.sum_eq_single (⟨(n - k) + j.1, by omega⟩ : Fin n)] at hpos
        · simpa using hpos
        · intro col _ hcol
          have hne : col.1 ≠ (n - k) + j.1 := fun h ↦ hcol (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hneg' : -v ⟨(n - k) + j.1, by omega⟩ ≤ (k.choose j.1 : K) * R ^ (k - j.1) := by
        have hn1 : ¬ (k + j.1 < k) := by omega
        have hn2 : k + j.1 < 2 * k := by omega
        simp only [hn1, hn2, ↓reduceDIte, show k + j.1 - k = j.1 by omega] at hneg
        rw [Finset.sum_eq_single (⟨(n - k) + j.1, by omega⟩ : Fin n)] at hneg
        · simpa using hneg
        · intro col _ hcol
          have hne : col.1 ≠ (n - k) + j.1 := fun h ↦ hcol (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact abs_le.mpr ⟨by linarith, hpos'⟩
    · have hpos := hle ⟨2 * k + i.1, by omega⟩
      have hneg := hle ⟨2 * k + n + i.1, by omega⟩
      simp only [mulVec, dotProduct, rebwLP1Matrix, rebwLP1Rhs, Matrix.of_apply] at hpos hneg
      have ha1 : ¬ (2 * k + i.1 < k) := by omega
      have ha2 : ¬ (2 * k + i.1 < 2 * k) := by omega
      have ha3 : 2 * k + i.1 < 2 * k + n := by omega
      simp only [ha1, ha2, ha3, ↓reduceDIte,
        show (⟨2 * k + i.1 - 2 * k, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hpos
      rw [hmul_eval i] at hpos
      have hb1 : ¬ (2 * k + n + i.1 < k) := by omega
      have hb2 : ¬ (2 * k + n + i.1 < 2 * k) := by omega
      have hb3 : ¬ (2 * k + n + i.1 < 2 * k + n) := by omega
      simp only [hb1, hb2, hb3, ↓reduceDIte,
        show (⟨2 * k + n + i.1 - (2 * k + n), by omega⟩ : Fin n) = i from
          Fin.ext (by dsimp; omega)] at hneg
      have hneg_sum : ∑ col : Fin n,
          (if hcol : col.1 < n - k then -(x i ^ col.1)
            else y i * x i ^ (col.1 - (n - k))) * v col =
          -(∑ col : Fin n, (if hcol : col.1 < n - k then x i ^ col.1
            else -(y i * x i ^ (col.1 - (n - k)))) * v col) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        split_ifs <;> ring
      rw [hneg_sum, hmul_eval i] at hneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hs_bound, hr_bound⟩ row
    simp only [mulVec, dotProduct, rebwLP1Matrix, rebwLP1Rhs, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · rw [Finset.sum_eq_single (⟨(n - k) + row.1, by omega⟩ : Fin n)]
      · simp only [↓reduceIte, one_mul]
        exact (abs_le.mp (hs_bound ⟨row.1, h1⟩)).2
      · intro col _ hcol
        have hne : col.1 ≠ (n - k) + row.1 := fun h ↦ hcol (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (⟨(n - k) + (row.1 - k), by omega⟩ : Fin n)]
      · simp only [↓reduceIte, neg_mul, one_mul]
        linarith [(abs_le.mp (hs_bound ⟨row.1 - k, by omega⟩)).1]
      · intro col _ hcol
        have hne : col.1 ≠ (n - k) + (row.1 - k) := fun h ↦ hcol (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · set i : Fin n := ⟨row.1 - 2 * k, by omega⟩
      rw [hmul_eval i]
      linarith [(abs_le.mp (hr_bound i)).2]
    · set i : Fin n := ⟨row.1 - (2 * k + n), by omega⟩
      have hneg_sum : ∑ col : Fin n,
          (if hcol : col.1 < n - k then -(x i ^ col.1)
            else y i * x i ^ (col.1 - (n - k))) * v col =
          -(∑ col : Fin n, (if hcol : col.1 < n - k then x i ^ col.1
            else -(y i * x i ^ (col.1 - (n - k)))) * v col) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        split_ifs <;> ring
      rw [hneg_sum, hmul_eval i]
      linarith [(abs_le.mp (hr_bound i)).1]

/-- Characterization of feasibility for the second linear program. -/
theorem rebwLP2_feasible_iff {n k : ℕ} (x y : Fin n → K) (s : Polynomial K) (B₂ : K)
    (w : Fin (n - 2 * k) → K) :
    rebwLP2Matrix k x s *ᵥ w ≤ rebwLP2Rhs x y s B₂ ↔
      ∀ i : Fin n, |((polyOfCoeffs w).eval (x i) - y i) * s.eval (x i)| ≤ B₂ := by
  have hmul : ∀ i : Fin n,
      (∑ col : Fin (n - 2 * k), s.eval (x i) * x i ^ col.1 * w col) =
      (polyOfCoeffs w).eval (x i) * s.eval (x i) := by
    intro i
    rw [eval_polyOfCoeffs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun col _ ↦ by ring
  constructor
  · intro hle i
    have hpos := hle ⟨i.1, by omega⟩
    have hneg := hle ⟨n + i.1, by omega⟩
    simp only [mulVec, dotProduct, rebwLP2Matrix, rebwLP2Rhs, Matrix.of_apply, i.2, ↓reduceDIte]
      at hpos hneg
    rw [hmul i] at hpos
    have hn1 : ¬ (n + i.1 < n) := by omega
    simp only [hn1, ↓reduceDIte,
      show (⟨n + i.1 - n, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hneg
    have hneg' : ∑ col : Fin (n - 2 * k), -(s.eval (x i) * x i ^ col.1) * w col =
        -((polyOfCoeffs w).eval (x i) * s.eval (x i)) := by
      rw [← hmul i, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun col _ ↦ by ring
    rw [hneg'] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hbound row
    simp only [mulVec, dotProduct, rebwLP2Matrix, rebwLP2Rhs, Matrix.of_apply]
    split_ifs with h1
    · set i : Fin n := ⟨row.1, h1⟩
      rw [hmul i]
      linarith [(abs_le.mp (hbound i)).2]
    · set i : Fin n := ⟨row.1 - n, by omega⟩
      have hneg' : ∑ col : Fin (n - 2 * k), -(s.eval (x i) * x i ^ col.1) * w col =
          -((polyOfCoeffs w).eval (x i) * s.eval (x i)) := by
        rw [← hmul i, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun col _ ↦ by ring
      rw [hneg']
      linarith [(abs_le.mp (hbound i)).1]

/-- Bound on coefficients of `∏_{j ∈ B} (X - C (x j))` when `|x j| ≤ R` for all `j ∈ B`. -/
private theorem abs_coeff_prod_X_sub_C_le {ι : Type*} (B : Finset ι) (x : ι → K) {R : K}
    (hR : 0 ≤ R) (hx : ∀ j ∈ B, |x j| ≤ R) (m : ℕ) :
    |(∏ j ∈ B, (Polynomial.X - Polynomial.C (x j))).coeff m| ≤
      (B.card.choose m : K) * R ^ (B.card - m) := by
  classical
  induction B using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_sub, pow_zero, mul_one,
      Polynomial.coeff_one]
    split_ifs with hm
    · subst hm; simp
    · cases m with
      | zero => exact absurd rfl hm
      | succ m' => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hxs : ∀ j ∈ s, |x j| ≤ R := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    have hxa : |x a| ≤ R := hx a (Finset.mem_insert_self a s)
    set P := ∏ j ∈ s, (Polynomial.X - Polynomial.C (x j))
    have hsplit : (Polynomial.X - Polynomial.C (x a)) * P =
        Polynomial.X * P - Polynomial.C (x a) * P := sub_mul _ _ _
    rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub, abs_neg, abs_mul, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, pow_succ']
      have h0 := ih hxs 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0
      exact mul_le_mul hxa h0 (abs_nonneg _) hR
    | succ m' =>
      rw [Polynomial.coeff_X_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have h1 := ih hxs m'
      have h2 := ih hxs (m' + 1)
      have hchoose : ((s.card + 1).choose (m' + 1) : K) =
          (s.card.choose m' : K) + (s.card.choose (m' + 1) : K) := by
        exact_mod_cast Nat.choose_succ_succ s.card m'
      by_cases hm_le : m' + 1 ≤ s.card
      · have hexp1 : s.card + 1 - (m' + 1) = s.card - m' := by omega
        have hexp2 : s.card - m' = (s.card - (m' + 1)) + 1 := by omega
        rw [hchoose, add_mul, hexp1]
        have hterm2 : |x a| * |P.coeff (m' + 1)| ≤
            (s.card.choose (m' + 1) : K) * R ^ (s.card - m') := by
          rw [hexp2, pow_succ']
          calc |x a| * |P.coeff (m' + 1)|
              ≤ R * ((s.card.choose (m' + 1) : K) * R ^ (s.card - (m' + 1))) :=
                mul_le_mul hxa h2 (abs_nonneg _) hR
            _ = (s.card.choose (m' + 1) : K) * (R * R ^ (s.card - (m' + 1))) := by ring
        linarith
      · have hzero : s.card.choose (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hPzero : P.coeff (m' + 1) = 0 := by
          have h2' := h2
          rw [hzero, Nat.cast_zero, zero_mul] at h2'
          exact abs_eq_zero.mp (le_antisymm h2' (abs_nonneg _))
        rw [hPzero, abs_zero, mul_zero, add_zero, hchoose, hzero, Nat.cast_zero, add_zero]
        have hexp : s.card + 1 - (m' + 1) = s.card - m' := by omega
        rw [hexp]
        exact h1

/-- General constructive two-LP Robust Berlekamp-Welch decoder parameterized by `(R, B₁, B₂)`. -/
noncomputable def rebwAlgParam {n : ℕ} (k : ℕ) (hk : k ≤ n) (x y : Fin n → K) (R B₁ B₂ : K) :
    Polynomial K :=
  let v := solveLinearFeasibility (rebwLP1Matrix k hk x y) (rebwLP1Rhs k x y R B₁)
  let s := monicPolyOfCoeffs (fun j : Fin k ↦ v ⟨(n - k) + j.1, by omega⟩)
  let w := solveLinearFeasibility (rebwLP2Matrix k x s) (rebwLP2Rhs x y s B₂)
  polyOfCoeffs w

/-- Constructive two-LP Robust Berlekamp-Welch decoder on `[-1, 1]` with LP1 bound `2^k ε` and
LP2 bound `(10 / δ)^n ε`. -/
noncomputable def rebwAlg {n : ℕ} (k : ℕ) (hk : k ≤ n) (x y : Fin n → K) (δ ε : K) :
    Polynomial K :=
  rebwAlgParam k hk x y 1 ((2 : K) ^ k * ε) ((10 / δ) ^ n * ε)

/-- General two-LP recovery theorem for `rebwAlgParam`. -/
theorem rebwAlgParam_correct {n k : ℕ} (hk0 : 0 < k) (h2k : 2 * k < n)
    {δ ε R B₁ B₂ sMin : K} (hδ : 0 < δ) (hε : 0 ≤ ε) (hR : 0 < R) (hsMin : 0 < sMin)
    {x y : Fin n → K} (hx : ∀ i, x i ∈ Set.Icc (-R) R) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial K} (hp_deg : p.natDegree ≤ n - 2 * k - 1)
    (hgood : n - k ≤ (Finset.univ.filter fun i : Fin n ↦ |p.eval (x i) - y i| ≤ ε).card)
    (hB₁ : (2 * R) ^ k * ε ≤ B₁)
    (hB₂ : (4 * R) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) *
        (B₁ + (2 * R) ^ k * ε) + B₁ ≤ B₂)
    (hsMin_le : ∀ (J : Finset (Fin n)), J.card = k + 1 →
      ∀ (s : Polynomial K), s.Monic → s.natDegree = k → ∃ i ∈ J, sMin ≤ |s.eval (x i)|) :
    let q := rebwAlgParam k (by omega) x y R B₁ B₂
    q.natDegree ≤ n - 2 * k - 1 ∧
      n - 2 * k ≤ (Finset.univ.filter fun i : Fin n ↦
        |q.eval (x i) - p.eval (x i)| ≤ (B₂ + (2 * R) ^ k * ε) / sMin).card := by
  classical
  intro q
  have hk : k ≤ n := by omega
  set G0 := Finset.univ.filter fun i : Fin n ↦ |p.eval (x i) - y i| ≤ ε
  have hbad_card : G0ᶜ.card ≤ k := by
    have hsum := Finset.card_add_card_compl G0
    rw [Fintype.card_fin] at hsum
    omega
  obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood
  set B : Finset (Fin n) := Gᶜ
  have hBcard : B.card = k := by
    have hsum := Finset.card_add_card_compl G
    rw [Fintype.card_fin, hGcard] at hsum
    change Gᶜ.card = k
    omega
  have hG_good : ∀ i ∈ G, |p.eval (x i) - y i| ≤ ε := fun i hi ↦
    (Finset.mem_filter.mp (hGsub hi)).2
  have hLP1_feas : ∃ v : Fin n → K, rebwLP1Matrix k hk x y *ᵥ v ≤ rebwLP1Rhs k x y R B₁ := by
    let sTilde : Polynomial K := ∏ j ∈ B, (Polynomial.X - Polynomial.C (x j))
    let rTilde : Polynomial K := sTilde * p
    have hs_monic : sTilde.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (x j)
    have hs_deg : sTilde.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (x j)]
      simp [hBcard]
    have hr_deg : rTilde.natDegree ≤ n - k - 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [hs_deg]; omega
    let v : Fin n → K := fun col ↦
      if col.1 < n - k then rTilde.coeff col.1
      else sTilde.coeff (col.1 - (n - k))
    refine ⟨v, (rebwLP1_feasible_iff hk x y R B₁ v).mpr ⟨?_, ?_⟩⟩
    · intro j
      have hn : ¬ ((n - k) + j.1 < n - k) := by omega
      simp only [v, hn, ↓reduceIte, show (n - k) + j.1 - (n - k) = j.1 by omega]
      have h := abs_coeff_prod_X_sub_C_le B x hR.le (fun i _ ↦ abs_le.mpr (hx i)) j.1
      rwa [hBcard] at h
    · have hr_eq : polyOfCoeffs (fun j : Fin (n - k) ↦ v ⟨j.1, by omega⟩) = rTilde := by
        ext m
        rw [polyOfCoeffs, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < n - k
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (n - k))]
          · simp [v, hm]
          · intro j _ hj; simp [show m ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show m ≠ j.1 by omega]]
          symm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hs_eq : monicPolyOfCoeffs (fun j : Fin k ↦ v ⟨(n - k) + j.1, by omega⟩) = sTilde := by
        ext m
        rw [monicPolyOfCoeffs, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          polyOfCoeffs, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m < k
        · have hne : m ≠ k := by omega
          simp only [hne, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin k)]
          · have hn : ¬ ((n - k) + m < n - k) := by omega
            simp [v, hn]
          · intro j _ hj; simp [show m ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show m ≠ j.1 by omega], add_zero]
          by_cases hmk : m = k
          · subst hmk
            simp only [↓reduceIte]
            rw [← hs_deg, ← Polynomial.leadingCoeff, hs_monic.leadingCoeff]
          · simp only [hmk, ↓reduceIte]
            symm
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      intro i
      rw [hr_eq, hs_eq]
      by_cases hi : i ∈ B
      · have hs0 : sTilde.eval (x i) = 0 := by
          simp only [sTilde, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          exact Finset.prod_eq_zero hi (sub_self _)
        have hr0 : rTilde.eval (x i) = 0 := by simp [rTilde, hs0]
        rw [hr0, hs0, mul_zero, sub_self, abs_zero]
        exact le_trans (by positivity) hB₁
      · have hiG : i ∈ G := by simpa [B] using hi
        have hs_le : |sTilde.eval (x i)| ≤ (2 * R) ^ k := by
          simp only [sTilde, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Finset.abs_prod]
          calc ∏ j ∈ B, |x i - x j|
              ≤ ∏ _j ∈ B, (2 * R) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
                rw [abs_le]
                exact ⟨by linarith [(hx i).1, (hx j).2], by linarith [(hx i).2, (hx j).1]⟩
            _ = (2 * R) ^ k := by rw [Finset.prod_const, hBcard]
        have hr_eval : rTilde.eval (x i) - y i * sTilde.eval (x i) =
            sTilde.eval (x i) * (p.eval (x i) - y i) := by
          simp only [rTilde, Polynomial.eval_mul]; ring
        rw [hr_eval, abs_mul]
        exact (mul_le_mul hs_le (hG_good i hiG) (abs_nonneg _) (by positivity)).trans hB₁
  set vStar := solveLinearFeasibility (rebwLP1Matrix k hk x y) (rebwLP1Rhs k x y R B₁)
  have hvStar := (rebwLP1_feasible_iff hk x y R B₁ vStar).mp (solveLinearFeasibility_spec hLP1_feas)
  set rStar := polyOfCoeffs (fun j : Fin (n - k) ↦ vStar ⟨j.1, by omega⟩)
  set sStar := monicPolyOfCoeffs (fun j : Fin k ↦ vStar ⟨(n - k) + j.1, by omega⟩)
  have hsStar_bound : ∀ z ∈ Set.Icc (-R) R, |sStar.eval z| ≤ (2 * R) ^ k := by
    intro z hz
    have hz_abs : |z| ≤ R := abs_le.mpr hz
    rw [eval_monicPolyOfCoeffs]
    refine (abs_add_le _ _).trans ?_
    calc |z ^ k| + |∑ j : Fin k, vStar ⟨(n - k) + j.1, by omega⟩ * z ^ j.1|
        ≤ R ^ k + ∑ j : Fin k, |vStar ⟨(n - k) + j.1, by omega⟩| * |z| ^ j.1 := by
          gcongr
          · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg z) hz_abs k
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [abs_mul, abs_pow]
      _ ≤ R ^ k + ∑ j : Fin k, ((k.choose j.1 : K) * R ^ (k - j.1)) * R ^ j.1 := by
          gcongr with j
          exact hvStar.1 j
      _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : K) * R ^ k := by
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, add_comm]
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((k.choose j : K) * R ^ (k - j)) * R ^ j)]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjle]
      _ = (2 * R) ^ k := by
          rw [← Finset.sum_mul, mul_pow]
          congr 1
          exact_mod_cast Nat.sum_range_choose k
  have hdiff_on_G : ∀ i ∈ G, |rStar.eval (x i) - p.eval (x i) * sStar.eval (x i)| ≤
      B₁ + (2 * R) ^ k * ε := by
    intro i hi
    have htri : rStar.eval (x i) - p.eval (x i) * sStar.eval (x i) =
        (rStar.eval (x i) - y i * sStar.eval (x i)) +
        (y i - p.eval (x i)) * sStar.eval (x i) := by ring
    rw [htri]
    refine (abs_add_le _ _).trans ?_
    have h1 := hvStar.2 i
    have h2 : |(y i - p.eval (x i)) * sStar.eval (x i)| ≤ (2 * R) ^ k * ε := by
      rw [abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul (hsStar_bound (x i) (hx i)) (hG_good i hi) (abs_nonneg _) (by positivity)
    linarith
  have hdiff_all : ∀ z ∈ Set.Icc (-R) R,
      |(rStar - p * sStar).eval z| ≤
        (4 * R) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) *
          (B₁ + (2 * R) ^ k * ε) := by
    intro z hz
    have hGcard' : G.card = (n - k - 1) + 1 := by omega
    let eG : Fin ((n - k - 1) + 1) ≃ G := (Fintype.equivFinOfCardEq (by simpa using hGcard')).symm
    let xG : Fin ((n - k - 1) + 1) → K := fun j ↦ x (eG j).1
    have hxG_mem : ∀ j, xG j ∈ Set.Icc (-R) R := fun j ↦ hx (eG j).1
    have hxG_sep : IsDeltaSeparated δ xG := fun a b hab ↦
      hsep (eG a).1 (eG b).1 (Subtype.coe_ne_coe.mpr (eG.injective.ne hab))
    have hdeg_diff : (rStar - p * sStar).natDegree ≤ n - k - 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_polyOfCoeffs_le _
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [natDegree_monicPolyOfCoeffs]; omega
    have hM_nonneg : 0 ≤ B₁ + (2 * R) ^ k * ε := by
      have : 0 ≤ (2 * R) ^ k * ε := by positivity
      linarith
    have h := modifiedRemez_Icc hδ hM_nonneg hxG_mem hxG_sep hdeg_diff
      (fun j ↦ by
        simpa [xG, Polynomial.eval_sub, Polynomial.eval_mul] using hdiff_on_G (eG j).1 (eG j).2)
      hz
    have h4 : (2 : K) * (R - -R) = 4 * R := by ring
    rwa [h4] at h
  have hLP2_feas : ∃ w : Fin (n - 2 * k) → K,
      rebwLP2Matrix k x sStar *ᵥ w ≤ rebwLP2Rhs x y sStar B₂ := by
    let w₀ : Fin (n - 2 * k) → K := fun j ↦ p.coeff j.1
    have hp_eq : polyOfCoeffs w₀ = p := by
      ext m
      rw [polyOfCoeffs, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < n - 2 * k
      · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (n - 2 * k))]
        · simp [w₀]
        · intro j _ hj; simp [show m ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show m ≠ j.1 by omega]]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨w₀, (rebwLP2_feasible_iff x y sStar B₂ w₀).mpr fun i ↦ ?_⟩
    rw [hp_eq]
    have htri : (p.eval (x i) - y i) * sStar.eval (x i) =
        (rStar.eval (x i) - y i * sStar.eval (x i)) - (rStar - p * sStar).eval (x i) := by
      simp [Polynomial.eval_sub, Polynomial.eval_mul]; ring
    rw [htri]
    refine (abs_sub _ _).trans ?_
    have h1 := hvStar.2 i
    have h2 := hdiff_all (x i) (hx i)
    linarith
  set wStar := solveLinearFeasibility (rebwLP2Matrix k x sStar) (rebwLP2Rhs x y sStar B₂)
  have hwStar :=
    (rebwLP2_feasible_iff x y sStar B₂ wStar).mp (solveLinearFeasibility_spec hLP2_feas)
  have hq_eq : q = polyOfCoeffs wStar := rfl
  refine ⟨by rw [hq_eq]; exact natDegree_polyOfCoeffs_le wStar, ?_⟩
  set Ssmall := G.filter fun i : Fin n ↦ |sStar.eval (x i)| < sMin
  have hSsmall_le : Ssmall.card ≤ k := by
    by_contra hgt
    push Not at hgt
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    obtain ⟨i, hiJ, his⟩ := hsMin_le J hJcard sStar
      (monic_monicPolyOfCoeffs _) (natDegree_monicPolyOfCoeffs _)
    have hi_lt : |sStar.eval (x i)| < sMin := (Finset.mem_filter.mp (hJsub hiJ)).2
    linarith
  set Gbig := G.filter fun i : Fin n ↦ sMin ≤ |sStar.eval (x i)|
  have hGbig_card : n - 2 * k ≤ Gbig.card := by
    have hpart : Ssmall.card + Gbig.card = G.card := by
      have := Finset.card_filter_add_card_filter_not (s := G)
        (p := fun i : Fin n ↦ |sStar.eval (x i)| < sMin)
      simpa [Ssmall, Gbig, not_lt] using this
    omega
  refine hGbig_card.trans (Finset.card_le_card fun i hi ↦ ?_)
  obtain ⟨hiG, his⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ i, ?_⟩
  have hprod_le : |q.eval (x i) - p.eval (x i)| * |sStar.eval (x i)| ≤
      B₂ + (2 * R) ^ k * ε := by
    rw [← abs_mul]
    have htri : (q.eval (x i) - p.eval (x i)) * sStar.eval (x i) =
        (q.eval (x i) - y i) * sStar.eval (x i) +
        (y i - p.eval (x i)) * sStar.eval (x i) := by ring
    rw [htri]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(q.eval (x i) - y i) * sStar.eval (x i)| ≤ B₂ := by
      rw [hq_eq]; exact hwStar i
    have h2 : |(y i - p.eval (x i)) * sStar.eval (x i)| ≤ (2 * R) ^ k * ε := by
      rw [abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul (hsStar_bound (x i) (hx i)) (hG_good i hiG) (abs_nonneg _) (by positivity)
    linarith
  rw [le_div_iff₀ hsMin]
  calc |q.eval (x i) - p.eval (x i)| * sMin
      ≤ |q.eval (x i) - p.eval (x i)| * |sStar.eval (x i)| :=
        mul_le_mul_of_nonneg_left his (abs_nonneg _)
    _ ≤ B₂ + (2 * R) ^ k * ε := hprod_le

/-- Constructive two-LP Robust Berlekamp-Welch recovery on `[-1, 1]`:
on `n` `δ`-separated nodes with `0 < k` and `2k < n`, if a degree `≤ n - 2k - 1` polynomial `p`
agrees with `y` within `ε` on at least `n - k` nodes, then `rebwAlg` outputs `q` of degree
`≤ n - 2k - 1` satisfying `|q(x_i) - p(x_i)| ≤ (10 / δ)^(2n) * ε` on at least `n - 2k` nodes. -/
theorem robustBerlekampWelch {n k : ℕ} (hk0 : 0 < k) (h2k : 2 * k < n) {δ ε : K}
    (hδ : 0 < δ) (hε : 0 ≤ ε)
    {x y : Fin n → K} (hx : ∀ i, x i ∈ Set.Icc (-1 : K) 1) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial K} (hp_deg : p.natDegree ≤ n - 2 * k - 1)
    (hgood : n - k ≤ (Finset.univ.filter fun i : Fin n ↦ |p.eval (x i) - y i| ≤ ε).card) :
    let q := rebwAlg k (by omega) x y δ ε
    q.natDegree ≤ n - 2 * k - 1 ∧
      n - 2 * k ≤ (Finset.univ.filter fun i : Fin n ↦
        |q.eval (x i) - p.eval (x i)| ≤ (10 / δ) ^ (2 * n) * ε).card := by
  intro q
  have hδ_le_2 : δ ≤ 2 := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hsep01 := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    have hle : |x ⟨0, by omega⟩ - x ⟨1, by omega⟩| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [(hx ⟨0, by omega⟩).1, (hx ⟨1, by omega⟩).2],
             by linarith [(hx ⟨0, by omega⟩).2, (hx ⟨1, by omega⟩).1]⟩
    exact le_trans hsep01 hle
  have h2_div_δ : (1 : K) ≤ 2 / δ := (one_le_div hδ).mpr hδ_le_2
  have h4_div_δ : (1 : K) ≤ 4 / δ := le_trans h2_div_δ (by gcongr; norm_num)
  have hB₂ : (4 * (1 : K)) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) *
      ((2 : K) ^ k * ε + (2 * 1) ^ k * ε) + (2 : K) ^ k * ε ≤ (10 / δ) ^ n * ε := by
    have hfac1 : (1 : K) ≤ ((n - k - 1).factorial : K) := by
      exact_mod_cast Nat.factorial_pos (n - k - 1)
    have hterm1 : (4 * (1 : K)) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) *
        ((2 : K) ^ k * ε + (2 * 1) ^ k * ε) ≤ (4 / δ) ^ n * ε := by
      have hdiv : (4 : K) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) ≤
          (4 / δ) ^ (n - k - 1) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _)
          (le_mul_of_one_le_right (pow_nonneg hδ.le _) hfac1)
      have h2k_eq : (2 : K) ^ k * ε + (2 * 1) ^ k * ε = (2 : K) ^ (k + 1) * ε := by
        rw [mul_one, pow_succ]; ring
      rw [mul_one, h2k_eq]
      calc (4 : K) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) *
              ((2 : K) ^ (k + 1) * ε)
          ≤ (4 / δ) ^ (n - k - 1) * ((2 : K) ^ (k + 1) * ε) := by gcongr
        _ ≤ (4 / δ) ^ (n - k - 1) * ((4 / δ) ^ (k + 1) * ε) := by
            have h24d : (2 : K) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
            gcongr
        _ = (4 / δ) ^ n * ε := by
            rw [← mul_assoc, ← pow_add, show n - k - 1 + (k + 1) = n by omega]
    have hterm2 : (2 : K) ^ k * ε ≤ (4 / δ) ^ n * ε := by
      gcongr
      calc (2 : K) ^ k ≤ (4 / δ) ^ k :=
            pow_le_pow_left₀ (by norm_num) (by rw [le_div_iff₀ hδ]; linarith) k
        _ ≤ (4 / δ) ^ n := pow_le_pow_right₀ h4_div_δ (by omega)
    have h24 : (2 : K) * (4 / δ) ^ n ≤ (10 / δ) ^ n := by
      rw [div_pow, div_pow, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hδ.le n)
      have hn2 : 2 ≤ n := by omega
      have hpow : (2 : K) * 4 ^ n ≤ 10 ^ n := by
        calc (2 : K) * 4 ^ n ≤ 2 ^ n * 4 ^ n := by
              gcongr
              calc (2 : K) = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 8 ^ n := by rw [← mul_pow]; norm_num
          _ ≤ 10 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      exact hpow
    calc (4 * (1 : K)) ^ (n - k - 1) / (δ ^ (n - k - 1) * ((n - k - 1).factorial : K)) *
            ((2 : K) ^ k * ε + (2 * 1) ^ k * ε) + (2 : K) ^ k * ε
        ≤ (4 / δ) ^ n * ε + (4 / δ) ^ n * ε := add_le_add hterm1 hterm2
      _ = (2 * (4 / δ) ^ n) * ε := by ring
      _ ≤ (10 / δ) ^ n * ε := mul_le_mul_of_nonneg_right h24 hε
  have hsMin_pos : (0 : K) < δ ^ k / ((k + 1 : ℕ) : K) := by positivity
  have hmain := rebwAlgParam_correct hk0 h2k hδ hε one_pos hsMin_pos hx hsep hp_deg hgood
    (by simp) hB₂ (fun J hJcard s hs_monic hs_deg ↦ by
      let eJ : Fin (k + 1) ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJcard)).symm
      obtain ⟨j, hj⟩ := exists_eval_ge_leadingCoeff hδ
        (fun a b hab ↦ hsep (eJ a).1 (eJ b).1 (Subtype.coe_ne_coe.mpr (eJ.injective.ne hab)))
        hs_monic hs_deg
      exact ⟨(eJ j).1, (eJ j).2, hj⟩)
  refine ⟨hmain.1, hmain.2.trans (Finset.card_le_card fun i hi ↦ ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  refine hi.trans ?_
  have h2k_le : (2 : K) ^ k ≤ (10 / δ) ^ n := by
    calc (2 : K) ^ k ≤ (4 / δ) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by rw [le_div_iff₀ hδ]; linarith) k
      _ ≤ (10 / δ) ^ k := pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) k
      _ ≤ (10 / δ) ^ n := pow_le_pow_right₀
          (le_trans h4_div_δ (by gcongr; norm_num)) (by omega)
  have hfactor : (2 * ((k + 1 : ℕ) : K)) / δ ^ k ≤ (10 / δ) ^ n := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hδ k) (pow_pos hδ n)]
    have hk1_le_n : ((k + 1 : ℕ) : K) ≤ (n : K) := by exact_mod_cast (show k + 1 ≤ n by omega)
    have hpow_sub : δ ^ n = δ ^ k * δ ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow_sub, ← mul_assoc]
    have hδ_nk : δ ^ (n - k) ≤ 2 ^ (n - k) := pow_le_pow_left₀ hδ.le hδ_le_2 _
    have hn_le_5 : (n : K) ≤ 5 ^ n := by
      have hall : ∀ m : ℕ, m ≤ 5 ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by norm_num)
          calc m + 1 ≤ 5 ^ m + 1 := Nat.add_le_add_right ih 1
            _ ≤ 5 ^ m * 5 := by omega
            _ = 5 ^ (m + 1) := (pow_succ 5 m).symm
      exact_mod_cast hall n
    have h2_le : (2 : K) * (n : K) * 2 ^ (n - k) ≤ 10 ^ n := by
      have hpow2 : (2 : K) * 2 ^ (n - k) ≤ 2 ^ n := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : K) * (n : K) * 2 ^ (n - k)
          = (n : K) * (2 * 2 ^ (n - k)) := by ring
        _ ≤ 5 ^ n * 2 ^ n := mul_le_mul hn_le_5 hpow2 (by positivity) (by positivity)
        _ = 10 ^ n := by rw [← mul_pow]; norm_num
    calc 2 * ((k + 1 : ℕ) : K) * δ ^ k * δ ^ (n - k)
        = (2 * ((k + 1 : ℕ) : K) * δ ^ (n - k)) * δ ^ k := by ring
      _ ≤ (2 * (n : K) * 2 ^ (n - k)) * δ ^ k := by gcongr
      _ ≤ 10 ^ n * δ ^ k := mul_le_mul_of_nonneg_right h2_le (pow_nonneg hδ.le k)
  calc ((10 / δ) ^ n * ε + (2 * 1) ^ k * ε) / (δ ^ k / ((k + 1 : ℕ) : K))
      ≤ ((10 / δ) ^ n * ε + (10 / δ) ^ n * ε) / (δ ^ k / ((k + 1 : ℕ) : K)) := by
        rw [mul_one]; gcongr
    _ = ((2 * ((k + 1 : ℕ) : K)) / δ ^ k) * (10 / δ) ^ n * ε := by
        have hδk : δ ^ k ≠ 0 := pow_ne_zero k hδ.ne'
        have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := by positivity
        field_simp [hδk, hk1]
        ring
    _ ≤ (10 / δ) ^ n * (10 / δ) ^ n * ε := by gcongr
    _ = (10 / δ) ^ (2 * n) * ε := by rw [← pow_add, two_mul]

/-- Sharpened factorial-rescaled Robust Berlekamp-Welch recovery on `[-1, 1]`:
when `δ ≥ 1 / (2B)` with `n ≤ B`, `B ≤ 5k`, and `B ≤ 2(n - k - 1)`, the two-LP decoder achieves
pure-exponential noise amplification `4000^B * ε` without logarithmic overhead. -/
theorem robustBerlekampWelch_factorial_rescaled {B n k : ℕ} (hk0 : 0 < k) (h2k : 2 * k < n)
    (hnB : n ≤ B) (hB_k : B ≤ 5 * k) (hB_nk : B ≤ 2 * (n - k - 1))
    {δ ε : ℝ} (hδ : 1 / (2 * (B : ℝ)) ≤ δ) (hε : 0 ≤ ε)
    {x y : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ n - 2 * k - 1)
    (hgood : n - k ≤ (Finset.univ.filter fun i : Fin n ↦ |p.eval (x i) - y i| ≤ ε).card) :
    let q := rebwAlgParam k (by omega) x y 1 ((2 : ℝ) ^ k * ε) ((100 : ℝ) ^ B * ε)
    q.natDegree ≤ n - 2 * k - 1 ∧
      n - 2 * k ≤ (Finset.univ.filter fun i : Fin n ↦
        |q.eval (x i) - p.eval (x i)| ≤ (4000 : ℝ) ^ B * ε).card := by
  intro q
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  set d := n - k - 1
  have hd_pos : 1 ≤ d := by omega
  have hremez_le : (4 : ℝ) ^ d / (δ ^ d * (d.factorial : ℝ)) ≤ (48 : ℝ) ^ d := by
    have hfac := div_exp_pow_le_factorial d
    have hden_le : (4 : ℝ) / (δ * ((d : ℝ) / Real.exp 1)) ≤ 48 := by
      have hdR : (B : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hB_nk
      have hδd : 1 / 4 ≤ δ * (d : ℝ) := by
        calc (1 / 4 : ℝ) = (1 / (2 * (B : ℝ))) * ((B : ℝ) / 2) := by field_simp [hB_pos.ne']; ring
          _ ≤ δ * (d : ℝ) := mul_le_mul hδ (by linarith) (by positivity) hδ_pos.le
      have hden_pos : 0 < δ * ((d : ℝ) / Real.exp 1) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hstep : 4 * Real.exp 1 ≤ 48 * (δ * (d : ℝ)) := by nlinarith
      calc (4 : ℝ) = 4 * Real.exp 1 / Real.exp 1 := by field_simp [(Real.exp_pos 1).ne']
        _ ≤ 48 * (δ * (d : ℝ)) / Real.exp 1 := by gcongr
        _ = 48 * (δ * ((d : ℝ) / Real.exp 1)) := by ring
    calc (4 : ℝ) ^ d / (δ ^ d * (d.factorial : ℝ))
        ≤ (4 : ℝ) ^ d / (δ ^ d * ((d : ℝ) / Real.exp 1) ^ d) := by gcongr
      _ = ((4 : ℝ) / (δ * ((d : ℝ) / Real.exp 1))) ^ d := by rw [← mul_pow, ← div_pow]
      _ ≤ (48 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hden_le d
  have hB₂ : (4 * (1 : ℝ)) ^ d / (δ ^ d * (d.factorial : ℝ)) *
      ((2 : ℝ) ^ k * ε + (2 * 1) ^ k * ε) + (2 : ℝ) ^ k * ε ≤ (100 : ℝ) ^ B * ε := by
    rw [mul_one, mul_one]
    have hsum1 : (2 : ℝ) ^ k * ε + (2 : ℝ) ^ k * ε = 2 * (2 : ℝ) ^ k * ε := by ring
    rw [hsum1]
    have h1 : (4 : ℝ) ^ d / (δ ^ d * (d.factorial : ℝ)) * (2 * (2 : ℝ) ^ k) + (2 : ℝ) ^ k ≤
        (100 : ℝ) ^ B := by
      have hdk : d + k ≤ B := by omega
      calc (4 : ℝ) ^ d / (δ ^ d * (d.factorial : ℝ)) * (2 * (2 : ℝ) ^ k) + (2 : ℝ) ^ k
          ≤ (48 : ℝ) ^ d * (2 * (2 : ℝ) ^ k) + (2 : ℝ) ^ k := by gcongr
        _ ≤ 2 * (48 : ℝ) ^ d * (2 : ℝ) ^ k + (48 : ℝ) ^ d * (2 : ℝ) ^ k := by
            have : (1 : ℝ) ≤ (48 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
        _ = 3 * (48 : ℝ) ^ d * (2 : ℝ) ^ k := by ring
        _ ≤ 3 * (48 : ℝ) ^ d * (48 : ℝ) ^ k := by gcongr; norm_num
        _ = 3 * (48 : ℝ) ^ (d + k) := by rw [mul_assoc, ← pow_add]
        _ ≤ 3 * (48 : ℝ) ^ B := by
            have h48 : (1 : ℝ) ≤ 48 := by norm_num
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h48 hdk) (by norm_num)
        _ ≤ (100 : ℝ) ^ B := by
            have hB1 : 1 ≤ B := by omega
            calc (3 : ℝ) * 48 ^ B ≤ 2 ^ B * 48 ^ B := by
                  gcongr
                  calc (3 : ℝ) ≤ 4 := by norm_num
                    _ = 2 ^ 2 := by norm_num
                    _ ≤ 2 ^ B := by
                        have hB2 : 2 ≤ B := by omega
                        exact pow_le_pow_right₀ (by norm_num) hB2
              _ = 96 ^ B := by rw [← mul_pow]; norm_num
              _ ≤ 100 ^ B := pow_le_pow_left₀ (by norm_num) (by norm_num) B
    calc (4 : ℝ) ^ d / (δ ^ d * (d.factorial : ℝ)) * (2 * (2 : ℝ) ^ k * ε) + (2 : ℝ) ^ k * ε
        = ((4 : ℝ) ^ d / (δ ^ d * (d.factorial : ℝ)) * (2 * (2 : ℝ) ^ k) + (2 : ℝ) ^ k) * ε := by
          ring
      _ ≤ (100 : ℝ) ^ B * ε := mul_le_mul_of_nonneg_right h1 hε
  set sMin : ℝ := δ ^ k * (k.factorial : ℝ) / (2 : ℝ) ^ k
  have hsMin_pos : 0 < sMin := by positivity
  have hsMin_ge : (1 / 60 : ℝ) ^ k ≤ sMin := by
    have hfac := div_exp_pow_le_factorial k
    have hkR : (B : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hB_k
    have hδk : 1 / 10 ≤ δ * (k : ℝ) := by
      calc (1 / 10 : ℝ) = (1 / (2 * (B : ℝ))) * ((B : ℝ) / 5) := by field_simp [hB_pos.ne']; ring
        _ ≤ δ * (k : ℝ) := mul_le_mul hδ (by linarith) (by positivity) hδ_pos.le
    calc (1 / 60 : ℝ) ^ k
        ≤ (δ * ((k : ℝ) / Real.exp 1) / 2) ^ k := by
          refine pow_le_pow_left₀ (by norm_num) ?_ k
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have : δ * ((k : ℝ) / Real.exp 1) = (δ * (k : ℝ)) / Real.exp 1 := by ring
          rw [this, le_div_iff₀ (Real.exp_pos 1)]
          nlinarith
      _ = δ ^ k * ((k : ℝ) / Real.exp 1) ^ k / (2 : ℝ) ^ k := by rw [div_pow, mul_pow]
      _ ≤ sMin := by unfold sMin; gcongr
  have hmain := rebwAlgParam_correct hk0 h2k hδ_pos hε one_pos hsMin_pos hx hsep hp_deg hgood
    (by simp) hB₂ (fun J hJcard s hs_monic hs_deg ↦ by
      let eJ : Fin (k + 1) ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJcard)).symm
      obtain ⟨j, hj⟩ := exists_eval_ge_leadingCoeff_factorial hδ_pos
        (fun a b hab ↦ hsep (eJ a).1 (eJ b).1 (Subtype.coe_ne_coe.mpr (eJ.injective.ne hab)))
        hs_monic hs_deg
      exact ⟨(eJ j).1, (eJ j).2, hj⟩)
  refine ⟨hmain.1, hmain.2.trans (Finset.card_le_card fun i hi ↦ ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  refine hi.trans ?_
  have h2k_le : (2 * 1 : ℝ) ^ k ≤ (100 : ℝ) ^ B := by
    rw [mul_one]
    calc (2 : ℝ) ^ k ≤ 100 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ 100 ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv_sMin : sMin⁻¹ ≤ (60 : ℝ) ^ k := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 60 : ℝ) ^ k) hsMin_ge
    simpa [one_div, inv_pow] using h1
  have h60_le : 2 * (60 : ℝ) ^ k ≤ 40 ^ B := by
    have hk_le_half : 2 * k ≤ B := by omega
    have h2 : (2 : ℝ) ≤ 2 ^ B := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
    have h60k : (60 : ℝ) ^ k ≤ 20 ^ B := by
      calc (60 : ℝ) ^ k ≤ (400 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ = (20 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
        _ ≤ (20 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hk_le_half
    calc 2 * (60 : ℝ) ^ k ≤ 2 ^ B * 20 ^ B := mul_le_mul h2 h60k (by positivity) (by positivity)
      _ = 40 ^ B := by rw [← mul_pow]; norm_num
  calc ((100 : ℝ) ^ B * ε + (2 * 1) ^ k * ε) / sMin
      ≤ ((100 : ℝ) ^ B * ε + (100 : ℝ) ^ B * ε) / sMin := by gcongr
    _ = (2 * sMin⁻¹) * (100 : ℝ) ^ B * ε := by rw [div_eq_mul_inv]; ring
    _ ≤ (2 * (60 : ℝ) ^ k) * (100 : ℝ) ^ B * ε := by gcongr
    _ ≤ 40 ^ B * 100 ^ B * ε := by gcongr
    _ = 4000 ^ B * ε := by rw [← mul_pow]; norm_num

/-- Noisy polynomial extrapolation combining `robustBerlekampWelch` with `discreteRemez`:
given `n` `δ`-separated noisy evaluations in `[0, b] ⊆ [0, 1]` of a degree `≤ d ≤ n - 2k - 1`
polynomial `p` with at most `k` corruptions, `rebwAlg` recovers `p(L)` at any `L ≥ b` within
`(e² (δ (n - 2k - 1))⁻¹ L)^(n - 2k - 1) * (10 / δ)^(2n) * ε`. -/
theorem robustBerlekampWelch_remez_extrapolation {n k d : ℕ} (hk0 : 0 < k) (h2k : 2 * k < n)
    (hd1 : 1 ≤ d) (hd : d ≤ n - 2 * k - 1) {b δ L ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hb1 : b ≤ 1) (hLb : b ≤ L) {x y : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) b)
    (hsep : IsDeltaSeparated δ x) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ d)
    (hgood : n - k ≤ (Finset.univ.filter fun i : Fin n ↦ |p.eval (x i) - y i| ≤ ε).card) :
    let q := rebwAlg k (by omega) x y δ ε
    q.natDegree ≤ n - 2 * k - 1 ∧
      |q.eval L - p.eval L| ≤
        (Real.exp 1 ^ 2 * (δ * ((n - 2 * k - 1 : ℕ) : ℝ))⁻¹ * L) ^ (n - 2 * k - 1) *
          ((10 / δ) ^ (2 * n) * ε) := by
  classical
  intro q
  have hx11 : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hx i).1], le_trans (hx i).2 hb1⟩
  have hrebw := robustBerlekampWelch hk0 h2k hδ hε hx11 hsep (hp_deg.trans hd) hgood
  refine ⟨hrebw.1, ?_⟩
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrebw.2
  set D := n - 2 * k - 1
  have hD1 : 1 ≤ D := by omega
  have hTcard' : T.card = D + 1 := by omega
  let eT : Fin (D + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard')).symm
  let xT : Fin (D + 1) → ℝ := fun j ↦ x (eT j).1
  have hxT_mem : ∀ j, xT j ∈ Set.Icc (0 : ℝ) b := fun j ↦ hx (eT j).1
  have hxT_sep : IsDeltaSeparated δ xT := fun a c hac ↦
    hsep (eT a).1 (eT c).1 (Subtype.coe_ne_coe.mpr (eT.injective.ne hac))
  have hdiff_deg : (q - p).natDegree ≤ D :=
    (Polynomial.natDegree_sub_le q p).trans (max_le hrebw.1 (hp_deg.trans hd))
  have hdiff_bound : ∀ j, |(q - p).eval (xT j)| ≤ (10 / δ) ^ (2 * n) * ε := fun j ↦ by
    simpa [xT, Polynomial.eval_sub] using (Finset.mem_filter.mp (hTsub (eT j).2)).2
  have hrem := discreteRemez hD1 hδ (by positivity) hLb hxT_mem hxT_sep hdiff_deg hdiff_bound
  simpa [Polynomial.eval_sub] using hrem

end RobustBerlekampWelch

end CslibFrontier.Code
