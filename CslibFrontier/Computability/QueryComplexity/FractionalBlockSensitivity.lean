module

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Fractional Block Sensitivity, Fractional Certificates, and Polynomial Sparsity Bounds

This module defines fractional block sensitivity and fractional certificate complexity for Boolean
functions as dual linear programs, proves LP strong duality between them via Farkas' lemma,
establishes the fundamental chain `bs(f) ≤ fbs(f) = FC(f) ≤ C(f)`, and derives upper bounds on
Fourier sparsity and real multilinear polynomial sparsity in terms of exact real polynomial degree.

## Main definitions

* `IsFractionalBlockWeight`, `fractionalBlockSensitivityAt`, `fractionalBlockSensitivity`,
  `fractionalBlockSensitivityFor`: primal LP relaxation of block sensitivity.
* `IsFractionalCertificate`, `fractionalCertificateAt`, `fractionalCertificate`:
  dual LP relaxation of certificate complexity.
* `monomialCoeff`, `monomialSupport`, `monomialSparsity`: real multilinear polynomial coefficients
  and nonzero nonconstant monomial count.
* `fourierSupport`, `fourierSparsity`: Fourier support and sparsity of a Boolean function in
  `{-1, 1}` representation.

## Main results

* `fractionalBlockSensitivityAt_eq_fractionalCertificateAt`:
  LP strong duality `fbs(f, x) = FC(f, x)` at every input.
* `fractionalBlockSensitivity_eq_fractionalCertificate`:
  global LP strong duality `fbs(f) = FC(f)`.
* `blockSensitivity_le_fractionalBlockSensitivity`,
  `fractionalBlockSensitivity_le_certificateComplexity`:
  the fundamental inequalities `bs(f) ≤ fbs(f) ≤ C(f)`.
* `fourierSparsity_le_four_pow_degree`:
  Fourier sparsity is at most `4 ^ deg(f)`.
* `monomialSparsity_le_eight_pow_degree`:
  real multilinear polynomial sparsity is at most `8 ^ deg(f)`.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Finset Matrix Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Fractional block sensitivity -/

/-- A feasible weight assignment `b : Block n → ℝ` for the fractional block sensitivity linear
program of `f` at `x`: nonnegative weights supported on sensitive blocks with total weight at most
`1` on every coordinate. -/
@[expose] def IsFractionalBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (b : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ b B) ∧
  (∀ B, b B ≤ 1) ∧
  (∀ B, ¬IsSensitiveBlock f x B → b B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1)

/-- The identically zero weight assignment is always feasible. -/
theorem isFractionalBlockWeight_zero {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsFractionalBlockWeight f x 0 := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Feasibility follows from nonnegativity, sensitive-block support, and coordinate sum caps. -/
theorem isFractionalBlockWeight_of_coord_le {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {b : Block n → ℝ} (h0 : ∀ B, 0 ≤ b B) (hsupp : ∀ B, ¬IsSensitiveBlock f x B → b B = 0)
    (hcap : ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1) :
    IsFractionalBlockWeight f x b := by
  refine ⟨h0, fun B ↦ ?_, hsupp, hcap⟩
  by_cases hB : IsSensitiveBlock f x B
  · obtain ⟨i, hi⟩ := hB.nonempty
    have hmem : B ∈ Finset.univ.filter (fun C : Block n ↦ i ∈ C) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact (Finset.single_le_sum (fun C _ ↦ h0 C) hmem).trans (hcap i)
  · rw [hsupp B hB]
    exact zero_le_one

/-- The feasible polytope of fractional block weights at `x` is compact. -/
theorem isCompact_isFractionalBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsCompact {b : Block n → ℝ | IsFractionalBlockWeight f x b} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun b hb ↦ ⟨hb.1, hb.2.1⟩
  have h1 : IsClosed {b : Block n → ℝ | ∀ B, 0 ≤ b B} := by
    have : {b : Block n → ℝ | ∀ B, 0 ≤ b B} = ⋂ B, {b : Block n → ℝ | 0 ≤ b B} := by
      ext b; simp
    rw [this]
    exact isClosed_iInter fun B ↦ isClosed_le continuous_const (continuous_apply B)
  have h2 : IsClosed {b : Block n → ℝ | ∀ B, b B ≤ 1} := by
    have : {b : Block n → ℝ | ∀ B, b B ≤ 1} = ⋂ B, {b : Block n → ℝ | b B ≤ 1} := by
      ext b; simp
    rw [this]
    exact isClosed_iInter fun B ↦ isClosed_le (continuous_apply B) continuous_const
  have h3 : IsClosed {b : Block n → ℝ | ∀ B, ¬IsSensitiveBlock f x B → b B = 0} := by
    have : {b : Block n → ℝ | ∀ B, ¬IsSensitiveBlock f x B → b B = 0} =
        ⋂ B, ⋂ (_ : ¬IsSensitiveBlock f x B), {b : Block n → ℝ | b B = 0} := by
      ext b; simp
    rw [this]
    exact isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply B) continuous_const
  have h4 : IsClosed {b : Block n → ℝ |
      ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1} := by
    have : {b : Block n → ℝ |
        ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1} =
        ⋂ i : Fin n, {b : Block n → ℝ |
          ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1} := by
      ext b; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Fractional block sensitivity `fbs(f, x)` of `f` at input `x`. -/
noncomputable def fractionalBlockSensitivityAt {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  sSup ((fun b : Block n → ℝ ↦ ∑ B, b B) '' {b | IsFractionalBlockWeight f x b})

/-- The fractional block sensitivity LP attains its supremum at some feasible weight vector. -/
theorem exists_optimal_fractionalBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ b : Block n → ℝ, IsFractionalBlockWeight f x b ∧
      ∑ B, b B = fractionalBlockSensitivityAt f x := by
  have hne : ({b : Block n → ℝ | IsFractionalBlockWeight f x b}).Nonempty :=
    ⟨0, isFractionalBlockWeight_zero f x⟩
  have hcont : ContinuousOn (fun b : Block n → ℝ ↦ ∑ B, b B)
      {b | IsFractionalBlockWeight f x b} :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨b, hb, hmax⟩ := (isCompact_isFractionalBlockWeight f x).exists_isMaxOn hne hcont
  refine ⟨b, hb, le_antisymm ?_ ?_⟩
  · apply le_csSup
    · exact ((isCompact_isFractionalBlockWeight f x).image_of_continuousOn hcont).bddAbove
    · exact ⟨b, hb, rfl⟩
  · apply csSup_le (hne.image _)
    rintro _ ⟨b', hb', rfl⟩
    exact hmax hb'

/-- Any feasible fractional block weight gives a lower bound on `fbs(f, x)`. -/
theorem sum_le_fractionalBlockSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {b : Block n → ℝ} (hb : IsFractionalBlockWeight f x b) :
    ∑ B, b B ≤ fractionalBlockSensitivityAt f x := by
  have hcont : ContinuousOn (fun w : Block n → ℝ ↦ ∑ B, w B)
      {w | IsFractionalBlockWeight f x w} :=
    Continuous.continuousOn (by fun_prop)
  exact le_csSup (((isCompact_isFractionalBlockWeight f x).image_of_continuousOn hcont).bddAbove)
    ⟨b, hb, rfl⟩

/-- Upper-bound rule for `fbs(f, x)`: bound every feasible weight assignment. -/
theorem fractionalBlockSensitivityAt_le {n : ℕ} {f : BooleanFunction n} {x : BitString n} {M : ℝ}
    (hM : ∀ b, IsFractionalBlockWeight f x b → ∑ B, b B ≤ M) :
    fractionalBlockSensitivityAt f x ≤ M := by
  obtain ⟨b, hb, hopt⟩ := exists_optimal_fractionalBlockWeight f x
  exact hopt ▸ hM b hb

/-- Pointwise fractional block sensitivity is nonnegative. -/
theorem fractionalBlockSensitivityAt_nonneg {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  have h := sum_le_fractionalBlockSensitivityAt (isFractionalBlockWeight_zero f x)
  simpa using h

/-- Fractional block sensitivity `fbs(f) := max_x fbs(f, x)`. -/
noncomputable def fractionalBlockSensitivity {n : ℕ} (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalBlockSensitivityAt f)

/-- One-sided fractional block sensitivity `fbs^z(f) := max_{x ∈ f⁻¹(z)} fbs(f, x)`. -/
noncomputable def fractionalBlockSensitivityFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℝ :=
  if h : (Finset.univ.filter fun x : BitString n ↦ f x = z).Nonempty then
    (Finset.univ.filter fun x : BitString n ↦ f x = z).sup' h (fractionalBlockSensitivityAt f)
  else 0

/-- `fbs(f, x) ≤ fbs(f)`. -/
theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f :=
  Finset.le_sup' (fractionalBlockSensitivityAt f) (Finset.mem_univ x)

/-- Upper-bound characterization of `fbs(f)`. -/
theorem fractionalBlockSensitivity_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℝ} :
    fractionalBlockSensitivity f ≤ M ↔ ∀ x, fractionalBlockSensitivityAt f x ≤ M := by
  simp [fractionalBlockSensitivity]

/-- `fbs(f)` is attained at some input `x`. -/
theorem exists_fractionalBlockSensitivityAt_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ x : BitString n, fractionalBlockSensitivityAt f x = fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fractionalBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- Global fractional block sensitivity is nonnegative. -/
theorem fractionalBlockSensitivity_nonneg {n : ℕ} (f : BooleanFunction n) :
    0 ≤ fractionalBlockSensitivity f :=
  (fractionalBlockSensitivityAt_nonneg f (fun _ ↦ false)).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f _)

/-- `fbs(f, x) ≤ fbs^z(f)` whenever `f x = z`. -/
theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivityFor {n : ℕ}
    {f : BooleanFunction n} {x : BitString n} {z : Bool} (hx : f x = z) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivityFor f z := by
  have hne : (Finset.univ.filter fun y : BitString n ↦ f y = z).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  simp only [fractionalBlockSensitivityFor, hne, ↓reduceDIte]
  exact Finset.le_sup' (fractionalBlockSensitivityAt f)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- `fbs^z(f) ≤ fbs(f)`. -/
theorem fractionalBlockSensitivityFor_le_fractionalBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    fractionalBlockSensitivityFor f z ≤ fractionalBlockSensitivity f := by
  unfold fractionalBlockSensitivityFor
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun x _ ↦
      fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x
  · exact fractionalBlockSensitivity_nonneg f

/-- One-sided fractional block sensitivity is nonnegative. -/
theorem fractionalBlockSensitivityFor_nonneg {n : ℕ} (f : BooleanFunction n) (z : Bool) :
    0 ≤ fractionalBlockSensitivityFor f z := by
  unfold fractionalBlockSensitivityFor
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact (fractionalBlockSensitivityAt_nonneg f x).trans (Finset.le_sup' _ hx)
  · exact le_rfl

/-! ### Fractional certificate complexity and LP duality -/

/-- A feasible fractional certificate `c : Fin n → ℝ` for `f` at `x`: coordinate weights in
`[0, 1]` whose sum over every sensitive block at `x` is at least `1`. -/
@[expose] def IsFractionalCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (c : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧ (∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i)

/-- The all-ones weight vector is always a feasible fractional certificate. -/
theorem isFractionalCertificate_one {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsFractionalCertificate f x (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun B hB ↦ ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.mpr hB.nonempty

/-- The feasible polytope of fractional certificates at `x` is compact. -/
theorem isCompact_isFractionalCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsCompact {c : Fin n → ℝ | IsFractionalCertificate f x c} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun c hc ↦ ⟨hc.1, hc.2.1⟩
  have h1 : IsClosed {c : Fin n → ℝ | ∀ i, 0 ≤ c i} := by
    have : {c : Fin n → ℝ | ∀ i, 0 ≤ c i} = ⋂ i, {c : Fin n → ℝ | 0 ≤ c i} := by ext c; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {c : Fin n → ℝ | ∀ i, c i ≤ 1} := by
    have : {c : Fin n → ℝ | ∀ i, c i ≤ 1} = ⋂ i, {c : Fin n → ℝ | c i ≤ 1} := by ext c; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have h3 : IsClosed {c : Fin n → ℝ | ∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i} := by
    have : {c : Fin n → ℝ | ∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i} =
        ⋂ B, ⋂ (_ : IsSensitiveBlock f x B), {c : Fin n → ℝ | 1 ≤ ∑ i ∈ B, c i} := by
      ext c; simp
    rw [this]
    exact isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- Pointwise fractional certificate complexity `FC(f, x)` at input `x`. -/
noncomputable def fractionalCertificateAt {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  sInf ((fun c : Fin n → ℝ ↦ ∑ i, c i) '' {c | IsFractionalCertificate f x c})

/-- Global fractional certificate complexity `FC(f) := max_x FC(f, x)`. -/
noncomputable def fractionalCertificate {n : ℕ} (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalCertificateAt f)

/-- The fractional certificate LP attains its infimum at some feasible fractional certificate. -/
theorem exists_optimal_fractionalCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ c : Fin n → ℝ, IsFractionalCertificate f x c ∧
      ∑ i, c i = fractionalCertificateAt f x := by
  have hne : ({c : Fin n → ℝ | IsFractionalCertificate f x c}).Nonempty :=
    ⟨fun _ ↦ 1, isFractionalCertificate_one f x⟩
  have hcont : ContinuousOn (fun c : Fin n → ℝ ↦ ∑ i, c i)
      {c | IsFractionalCertificate f x c} :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨c, hc, hmin⟩ := (isCompact_isFractionalCertificate f x).exists_isMinOn hne hcont
  refine ⟨c, hc, le_antisymm ?_ ?_⟩
  · apply le_csInf (hne.image _)
    rintro _ ⟨c', hc', rfl⟩
    exact hmin hc'
  · apply csInf_le
    · exact ((isCompact_isFractionalCertificate f x).image_of_continuousOn hcont).bddBelow
    · exact ⟨c, hc, rfl⟩

/-- Any feasible fractional certificate gives an upper bound on `FC(f, x)`. -/
theorem fractionalCertificateAt_le_sum {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {c : Fin n → ℝ} (hc : IsFractionalCertificate f x c) :
    fractionalCertificateAt f x ≤ ∑ i, c i := by
  have hcont : ContinuousOn (fun w : Fin n → ℝ ↦ ∑ i, w i)
      {w | IsFractionalCertificate f x w} :=
    Continuous.continuousOn (by fun_prop)
  exact csInf_le (((isCompact_isFractionalCertificate f x).image_of_continuousOn hcont).bddBelow)
    ⟨c, hc, rfl⟩

/-- Weak LP duality: `fbs(f, x) ≤ FC(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_fractionalCertificateAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ fractionalCertificateAt f x := by
  obtain ⟨b, hb, hopt_b⟩ := exists_optimal_fractionalBlockWeight f x
  obtain ⟨c, hc, hopt_c⟩ := exists_optimal_fractionalCertificate f x
  rw [← hopt_b, ← hopt_c]
  calc ∑ B, b B
      ≤ ∑ B, b B * ∑ i ∈ B, c i := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        by_cases hB : IsSensitiveBlock f x B
        · exact le_mul_of_one_le_right (hb.1 B) (hc.2.2 B hB)
        · rw [hb.2.2.1 B hB, zero_mul]
    _ = ∑ B : Block n, ∑ i : Fin n, if i ∈ B then b B * c i else 0 := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    _ = ∑ i : Fin n, ∑ B : Block n, if i ∈ B then b B * c i else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, c i * ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ ↦ mul_comm _ _
    _ ≤ ∑ i : Fin n, c i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb.2.2.2 i) (hc.1 i)
    _ = ∑ i : Fin n, c i := by simp

/-- Strong LP duality via Farkas' lemma: `fbs(f, x) = FC(f, x)` at every input `x`. -/
theorem fractionalBlockSensitivityAt_eq_fractionalCertificateAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x = fractionalCertificateAt f x := by
  classical
  refine le_antisymm (fractionalBlockSensitivityAt_le_fractionalCertificateAt f x) ?_
  set t := fractionalBlockSensitivityAt f x
  suffices hraw : ∃ c : Fin n → ℝ,
      (∀ i, 0 ≤ c i) ∧ (∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i) ∧ ∑ i, c i ≤ t by
    obtain ⟨c, hc0, hcov, hsum⟩ := hraw
    let c' : Fin n → ℝ := fun i ↦ min (c i) 1
    have hc' : IsFractionalCertificate f x c' := by
      refine ⟨fun i ↦ le_min (hc0 i) zero_le_one, fun i ↦ min_le_right _ _, fun B hB ↦ ?_⟩
      by_cases hex : ∃ i ∈ B, 1 ≤ c i
      · obtain ⟨i, hiB, hci⟩ := hex
        calc (1 : ℝ) = c' i := (min_eq_right hci).symm
          _ ≤ ∑ j ∈ B, c' j := Finset.single_le_sum (fun j _ ↦ le_min (hc0 j) zero_le_one) hiB
      · push Not at hex
        have heq : ∑ i ∈ B, c' i = ∑ i ∈ B, c i :=
          Finset.sum_congr rfl fun i hi ↦ min_eq_left (hex i hi).le
        rw [heq]
        exact hcov B hB
    exact (fractionalCertificateAt_le_sum hc').trans
      ((Finset.sum_le_sum fun i _ ↦ min_le_left (c i) 1).trans hsum)
  let S := {B : Block n // IsSensitiveBlock f x B}
  let A : Matrix (Unit ⊕ S ⊕ Fin n) (Fin n) ℝ := fun r i ↦
    match r with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl B) => if i ∈ B.1 then -1 else 0
    | Sum.inr (Sum.inr j) => if i = j then -1 else 0
  let rhs : Unit ⊕ S ⊕ Fin n → ℝ := fun r ↦
    match r with
    | Sum.inl () => t
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr _) => 0
  have hex_farkas : ∃ c : Fin n → ℝ, A *ᵥ c ≤ rhs := by
    rw [Matrix.exists_mulVec_le_iff]
    intro y hy0 hyA
    let lam : ℝ := y (Sum.inl ())
    let w : S → ℝ := fun B ↦ y (Sum.inr (Sum.inl B))
    let u : Fin n → ℝ := fun i ↦ y (Sum.inr (Sum.inr i))
    have hlam0 : 0 ≤ lam := hy0 (Sum.inl ())
    have hw0 : ∀ B, 0 ≤ w B := fun B ↦ hy0 (Sum.inr (Sum.inl B))
    have hu0 : ∀ i, 0 ≤ u i := fun i ↦ hy0 (Sum.inr (Sum.inr i))
    have hcoord : ∀ i : Fin n,
        ∑ B ∈ Finset.univ.filter (fun B : S ↦ i ∈ B.1), w B ≤ lam := by
      intro i
      have hi := congrFun hyA i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fintype.sum_sum_type,
        Fintype.sum_unique] at hi
      have hu_term : ∑ j : Fin n, u j * (if i = j then (-1 : ℝ) else 0) = -u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      have hw_term : ∑ B : S, w B * (if i ∈ B.1 then (-1 : ℝ) else 0) =
          -(∑ B ∈ Finset.univ.filter (fun B : S ↦ i ∈ B.1), w B) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        split_ifs <;> ring
      change lam * 1 + (∑ B : S, w B * (if i ∈ B.1 then (-1 : ℝ) else 0) +
          ∑ j : Fin n, u j * (if i = j then (-1 : ℝ) else 0)) = 0 at hi
      rw [hw_term, hu_term] at hi
      linarith [hu0 i]
    have hdot : y ⬝ᵥ rhs = lam * t - ∑ B : S, w B := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
      change lam * t + ((∑ B : S, w B * (-1)) + ∑ j : Fin n, u j * 0) = lam * t - ∑ B : S, w B
      simp [sub_eq_add_neg]
    rw [hdot]
    by_cases hlam : lam = 0
    · have hwzero : ∀ B : S, w B = 0 := fun B ↦ by
        obtain ⟨i, hi⟩ := B.2.nonempty
        have hle := hcoord i
        rw [hlam] at hle
        have hsing : w B ≤ ∑ C ∈ Finset.univ.filter (fun C : S ↦ i ∈ C.1), w C :=
          Finset.single_le_sum (fun C _ ↦ hw0 C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        linarith [hw0 B]
      simp [hlam, hwzero]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam)
      let b : Block n → ℝ := fun B ↦
        if hB : IsSensitiveBlock f x B then w ⟨B, hB⟩ / lam else 0
      have hb : IsFractionalBlockWeight f x b := by
        refine isFractionalBlockWeight_of_coord_le (fun B ↦ ?_) (fun B hB ↦ ?_) (fun i ↦ ?_)
        · dsimp [b]; split_ifs with hB; exacts [div_nonneg (hw0 _) hlam_pos.le, le_rfl]
        · simp only [b, hB, ↓reduceDIte]
        · have hsub : ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B =
              (∑ B ∈ Finset.univ.filter (fun B : S ↦ i ∈ B.1), w B) / lam := by
            rw [Finset.sum_div]
            rw [← Finset.sum_filter_of_ne (p := fun B : Block n ↦ IsSensitiveBlock f x B)]
            · refine Finset.sum_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).2⟩)
                ?_ ?_ ?_ ?_
              · intro B hB
                rw [Finset.mem_filter] at hB ⊢
                exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB.1).2⟩
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro B hB
                rw [Finset.mem_filter] at hB
                exact ⟨B.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2⟩, B.2⟩, rfl⟩
              · intro B hB
                simp only [b, (Finset.mem_filter.mp hB).2, ↓reduceDIte]
            · intro B _ hnz
              by_contra hnot
              exact hnz (by simp only [b, hnot, ↓reduceDIte])
          rw [hsub, div_le_one hlam_pos]
          exact hcoord i
      have hsum_b : ∑ B : Block n, b B = (∑ B : S, w B) / lam := by
        rw [Finset.sum_div]
        rw [← Finset.sum_filter_of_ne (p := fun B : Block n ↦ IsSensitiveBlock f x B)]
        · refine Finset.sum_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun B _ ↦ ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩)
            (fun B hB ↦ by simp only [b, (Finset.mem_filter.mp hB).2, ↓reduceDIte])
        · intro B _ hnz
          by_contra hnot
          exact hnz (by simp only [b, hnot, ↓reduceDIte])
      have hle_t : (∑ B : S, w B) / lam ≤ t := hsum_b ▸ sum_le_fractionalBlockSensitivityAt hb
      have hmul := (div_le_iff₀ hlam_pos).mp hle_t
      linarith
  obtain ⟨c, hc⟩ := hex_farkas
  refine ⟨c, fun j ↦ ?_, fun B hB ↦ ?_, ?_⟩
  · have hj := hc (Sum.inr (Sum.inr j))
    simp only [Matrix.mulVec, dotProduct, A, rhs] at hj
    have hsum : ∑ i : Fin n, (if i = j then (-1 : ℝ) else 0) * c i = -c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    linarith
  · have hB' := hc (Sum.inr (Sum.inl ⟨B, hB⟩))
    simp only [Matrix.mulVec, dotProduct, A, rhs] at hB'
    have hsum : ∑ i : Fin n, (if i ∈ B then (-1 : ℝ) else 0) * c i = -(∑ i ∈ B, c i) := by
      have hfilt : -(∑ i ∈ B, c i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ B), -c i := by
        rw [← Finset.sum_neg_distrib]
        congr 1; ext i; simp
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith
  · have h0 := hc (Sum.inl ())
    simpa [Matrix.mulVec, dotProduct, A, rhs] using h0

/-- Global strong LP duality: `fbs(f) = FC(f)`. -/
theorem fractionalBlockSensitivity_eq_fractionalCertificate {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity f = fractionalCertificate f :=
  Finset.sup'_congr Finset.univ_nonempty rfl fun x _ ↦
    fractionalBlockSensitivityAt_eq_fractionalCertificateAt f x

/-! ### Fundamental inequalities and negation symmetry -/

/-- Pointwise chain: `bs(f, x) ≤ fbs(f, x)`. -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  classical
  have hne : (sensitiveFamilies f x).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup (sensitiveFamilies f x) hne Finset.card
  have hF : IsSensitiveFamily f x F := mem_sensitiveFamilies.mp hFmem
  let b : Block n → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hb : IsFractionalBlockWeight f x b := by
    refine ⟨fun B ↦ by dsimp [b]; split_ifs <;> norm_num,
      fun B ↦ by dsimp [b]; split_ifs <;> norm_num,
      fun B hB ↦ by
        have hnot : B ∉ F := fun hmem ↦ hB (hF.1 B hmem)
        simp [b, hnot],
      fun i ↦ ?_⟩
    simp only [b, Finset.sum_boole]
    have hle : (Finset.univ.filter (fun B : Block n ↦ i ∈ B) |>.filter
        (fun B ↦ B ∈ F)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      by_contra hneAB
      exact Finset.disjoint_left.mp (hF.2 hA.2 hB.2 hneAB) hA.1 hB.1
    exact_mod_cast hle
  have hsum : ∑ B, b B = (F.card : ℝ) := by simp [b]
  have hopt : blockSensitivityAt f x = F.card := hFcard
  rw [hopt, ← hsum]
  exact sum_le_fractionalBlockSensitivityAt hb

/-- Pointwise chain: `FC(f, x) ≤ C(f, x)`. -/
theorem fractionalCertificateAt_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalCertificateAt f x ≤ (certificateComplexityAt f x : ℝ) := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
  let c : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hc : IsFractionalCertificate f x c := by
    refine ⟨fun i ↦ by dsimp [c]; split_ifs <;> norm_num,
      fun i ↦ by dsimp [c]; split_ifs <;> norm_num,
      fun B hB ↦ ?_⟩
    obtain ⟨i, hi⟩ := sensitiveBlock_inter_nonempty hB hS
    rw [Finset.mem_inter] at hi
    calc (1 : ℝ) = c i := by simp [c, hi.2]
      _ ≤ ∑ j ∈ B, c j :=
          Finset.single_le_sum (fun j _ ↦ by dsimp [c]; split_ifs <;> norm_num) hi.1
  have hsum : ∑ i, c i = (S.card : ℝ) := by simp [c]
  rw [← hScard, ← hsum]
  exact fractionalCertificateAt_le_sum hc

/-- Pointwise chain: `fbs(f, x) ≤ C(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ (certificateComplexityAt f x : ℝ) :=
  (fractionalBlockSensitivityAt_le_fractionalCertificateAt f x).trans
    (fractionalCertificateAt_le_certificateComplexityAt f x)

/-- Global chain: `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity {n : ℕ} (f : BooleanFunction n) :
    (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (blockSensitivityAt f)
  have hbs : blockSensitivity f = blockSensitivityAt f x := hx
  rw [hbs]
  exact (blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- Global chain: `fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ (certificateComplexity f : ℝ) :=
  fractionalBlockSensitivity_le_iff.mpr fun x ↦
    (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
      (by exact_mod_cast certificateComplexityAt_le_certificateComplexity f x)

/-- Trivial coordinate bound `fbs(f, x) ≤ n`. -/
theorem fractionalBlockSensitivityAt_le_card {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ n :=
  (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
    (by exact_mod_cast certificateComplexityAt_le_card f x)

/-- Trivial coordinate bound `fbs(f) ≤ n`. -/
theorem fractionalBlockSensitivity_le_card {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ n :=
  fractionalBlockSensitivity_le_iff.mpr fun x ↦ fractionalBlockSensitivityAt_le_card f x

/-- Output negation preserves pointwise fractional block sensitivity. -/
theorem fractionalBlockSensitivityAt_not {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt (fun y ↦ !f y) x = fractionalBlockSensitivityAt f x := by
  have heq : {b : Block n → ℝ | IsFractionalBlockWeight (fun y ↦ !f y) x b} =
      {b : Block n → ℝ | IsFractionalBlockWeight f x b} := by
    ext b
    simp [IsFractionalBlockWeight, isSensitiveBlock_not]
  simp only [fractionalBlockSensitivityAt, heq]

/-- Output negation preserves global fractional block sensitivity. -/
theorem fractionalBlockSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity (fun y ↦ !f y) = fractionalBlockSensitivity f := by
  simp [fractionalBlockSensitivity, fractionalBlockSensitivityAt_not]

/-- Output negation swaps one-sided fractional block sensitivity. -/
theorem fractionalBlockSensitivityFor_not {n : ℕ} (f : BooleanFunction n) (z : Bool) :
    fractionalBlockSensitivityFor (fun y ↦ !f y) z = fractionalBlockSensitivityFor f (!z) := by
  have hfilt : (Finset.univ.filter fun x : BitString n ↦ (!f x) = z) =
      Finset.univ.filter fun x : BitString n ↦ f x = !z := by
    ext x
    cases f x <;> cases z <;> simp
  unfold fractionalBlockSensitivityFor
  simp only [hfilt, fractionalBlockSensitivityAt_not]

/-! ### Polynomial sparsity, Fourier sparsity, and degree bounds -/

/-- Coefficient of the multilinear monomial `∏_{i ∈ S} x_i` in the real polynomial representing
`f : {0, 1}^n → {0, 1}`. -/
noncomputable def monomialCoeff {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℝ :=
  subsetMobius (fun T ↦ bitVal ℝ (f fun i ↦ decide (i ∈ T))) S

/-- Multilinear polynomial expansion `f(x) = ∑_S monomialCoeff f S * ∏_{i ∈ S} x_i`. -/
theorem bitVal_eq_sum_monomialCoeff {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    bitVal ℝ (f x) = ∑ S : Finset (Fin n), monomialCoeff f S * monomial ℝ S x := by
  have h := congr_fun (eq_sum_subsetMobius_smul_monomial (R := ℝ) (fun y : BitString n ↦
    bitVal ℝ (f y))) x
  simpa [monomialCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Uniqueness of multilinear polynomial coefficients on `{0, 1}^n`. -/
theorem monomialCoeff_eq_of_eq_sum {n : ℕ} (f : BooleanFunction n) (c : Finset (Fin n) → ℝ)
    (hc : ∀ x : BitString n, bitVal ℝ (f x) = ∑ S : Finset (Fin n), c S * monomial ℝ S x)
    (S : Finset (Fin n)) : monomialCoeff f S = c S := by
  have hfun : (fun T : Finset (Fin n) ↦ bitVal ℝ (f fun i ↦ decide (i ∈ T))) =
      fun T ↦ ∑ U : Finset (Fin n), c U * monomial ℝ U (fun i ↦ decide (i ∈ T)) :=
    funext fun T ↦ hc _
  rw [monomialCoeff, hfun, subsetMobius_sum]
  calc ∑ U : Finset (Fin n),
        subsetMobius (fun T ↦ c U * monomial ℝ U (fun i ↦ decide (i ∈ T))) S
      = ∑ U : Finset (Fin n),
          c U * subsetMobius (fun T ↦ monomial ℝ U (fun i ↦ decide (i ∈ T))) S :=
        Finset.sum_congr rfl fun U _ ↦ subsetMobius_const_mul _ _ _
    _ = ∑ U : Finset (Fin n), c U * (if U = S then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun U _ ↦ by rw [subsetMobius_monomial]
    _ = c S := by simp

/-- The nonempty monomials with nonzero real multilinear coefficient in `f`. -/
noncomputable def monomialSupport {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin n) ↦ S.Nonempty ∧ monomialCoeff f S ≠ 0

/-- Membership characterization for `monomialSupport`. -/
theorem mem_monomialSupport {n : ℕ} {f : BooleanFunction n} {S : Finset (Fin n)} :
    S ∈ monomialSupport f ↔ S.Nonempty ∧ monomialCoeff f S ≠ 0 := by
  classical
  simp [monomialSupport]

/-- Number of nonzero nonconstant monomials in the real multilinear representation of `f`. -/
noncomputable def monomialSparsity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (monomialSupport f).card

/-- The subsets with nonzero Fourier coefficient in the `{-1, 1}` representation of `f`. -/
noncomputable def fourierSupport {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin n) ↦ fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0

/-- Membership characterization for `fourierSupport`. -/
theorem mem_fourierSupport {n : ℕ} {f : BooleanFunction n} {S : Finset (Fin n)} :
    S ∈ fourierSupport f ↔ fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0 := by
  classical
  simp [fourierSupport]

/-- Fourier sparsity `|{S ⊆ [n] : f̂(S) ≠ 0}|` of `f` in `{-1, 1}` representation. -/
noncomputable def fourierSparsity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (fourierSupport f).card

/-- Fourier sparsity of a Boolean function is at most `4 ^ deg(f)`. -/
theorem fourierSparsity_le_four_pow_degree {n : ℕ} (f : BooleanFunction n) :
    fourierSparsity f ≤ 4 ^ (QueryComplexity.degree f) := by
  classical
  set k := QueryComplexity.degree f
  have hf_mem : (fun x ↦ signVal (f x)) ∈ lowDegree ℝ (Fin n) k := by
    rw [signVal_comp_mem_lowDegree_iff, ← degree_le_iff_mem_lowDegree]
  have hgran : ∀ S ∈ fourierSupport f,
      (1 : ℝ) / (4 : ℝ) ^ (k - 1) ≤ fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 := by
    intro S hS
    have hnz : fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0 := mem_fourierSupport.mp hS
    obtain ⟨z, hz⟩ :=
      exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f hf_mem S
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero, zero_div] at hz
      exact hnz hz
    have hz_sq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
      have hz1 : (1 : ℤ) ≤ z ^ 2 := by
        rcases lt_or_gt_of_ne hz_ne with hlt | hgt <;> nlinarith
      exact_mod_cast hz1
    rw [hz, div_pow, show ((2 : ℝ) ^ (k - 1)) ^ 2 = (4 : ℝ) ^ (k - 1) by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact div_le_div_of_nonneg_right hz_sq (by positivity)
  have hsum_le : (fourierSparsity f : ℝ) / (4 : ℝ) ^ (k - 1) ≤ 1 := by
    calc (fourierSparsity f : ℝ) / (4 : ℝ) ^ (k - 1)
        = ∑ _S ∈ fourierSupport f, (1 : ℝ) / (4 : ℝ) ^ (k - 1) := by
          rw [fourierSparsity, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ S ∈ fourierSupport f, fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 :=
          Finset.sum_le_sum hgran
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = 1 := sum_fourierCoeff_sq_signVal f
  have hle_pred : fourierSparsity f ≤ 4 ^ (k - 1) := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
    have hreal : (fourierSparsity f : ℝ) ≤ (4 : ℝ) ^ (k - 1) := by
      simpa using (div_le_iff₀ h4pos).mp hsum_le
    exact_mod_cast hreal
  exact hle_pred.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))

private theorem chi_eq_sum_powerset_monomial {n : ℕ} (T : Finset (Fin n)) (x : BitString n) :
    chi ℝ T x = ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x := by
  classical
  rw [chi_eq_prod_signVal]
  have hsign : ∀ i : Fin n, signVal (x i) = 1 - 2 * bitVal ℝ (x i) := fun i ↦ by
    cases x i <;> norm_num [signVal, bitVal]
  simp_rw [hsign]
  induction T using Finset.induction_on with
  | empty => simp [monomial_empty]
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hmul : (1 - 2 * bitVal ℝ (x j)) *
            ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x =
            (∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * monomial ℝ S x) +
            ∑ S ∈ T.powerset,
              (-2 : ℝ) ^ (S.card + 1) * (bitVal ℝ (x j) * monomial ℝ S x) := by
          rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ by rw [pow_succ]; ring
        rw [hmul]
        congr 1
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hjS : j ∉ S := fun h ↦ hj (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_notMem hjS]
        congr 1
        rw [monomial, monomial, Finset.prod_insert hjS]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hj1 : j ∉ S₁ := fun h ↦ hj (Finset.mem_powerset.mp hS₁ h)
        have hj2 : j ∉ S₂ := fun h ↦ hj (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun U ↦ U.erase j) heq
        rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hj (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self j S))

/-- Every nonzero Fourier coefficient of a Boolean function has cardinality at most `deg(f)`. -/
private theorem card_le_degree_of_fourierCoeff_ne_zero {n : ℕ} {f : BooleanFunction n}
    {S : Finset (Fin n)} (hS : fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0) :
    S.card ≤ QueryComplexity.degree f := by
  by_contra hlt
  have hmem : (fun x ↦ signVal (f x)) ∈ lowDegree ℝ (Fin n) (QueryComplexity.degree f) := by
    rw [signVal_comp_mem_lowDegree_iff, ← degree_le_iff_mem_lowDegree]
  exact hS ((mem_lowDegree_iff_fourierCoeff_eq_zero.mp hmem) S (Nat.lt_of_not_le hlt))

/-- Real multilinear polynomial sparsity is at most `2 ^ deg(g) * fourierSparsity g`. -/
theorem monomialSparsity_le_two_pow_degree_mul_fourierSparsity {n : ℕ} (g : BooleanFunction n) :
    monomialSparsity g ≤ 2 ^ (QueryComplexity.degree g) * fourierSparsity g := by
  classical
  let c : Finset (Fin n) → ℝ := fun S ↦
    (if S = ∅ then (1 / 2 : ℝ) else 0) -
      (1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
          fourierCoeff (fun y ↦ signVal (g y)) T
  have hcoeff : ∀ S, monomialCoeff g S = c S := by
    apply monomialCoeff_eq_of_eq_sum g c
    intro x
    have hbit : bitVal ℝ (g x) = (1 - signVal (g x)) / 2 := by
      cases g x <;> norm_num [bitVal, signVal]
    have hfour : signVal (g x) =
        ∑ T : Finset (Fin n), fourierCoeff (fun y ↦ signVal (g y)) T * chi ℝ T x :=
      (sum_fourierCoeff_mul_chi (fun y ↦ signVal (g y)) x).symm
    have hdouble : ∑ T : Finset (Fin n), fourierCoeff (fun y ↦ signVal (g y)) T * chi ℝ T x =
        ∑ S : Finset (Fin n),
          ((-2 : ℝ) ^ S.card *
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
              fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
      calc ∑ T : Finset (Fin n), fourierCoeff (fun y ↦ signVal (g y)) T * chi ℝ T x
          = ∑ T : Finset (Fin n),
              ∑ S ∈ T.powerset,
                fourierCoeff (fun y ↦ signVal (g y)) T *
                  ((-2 : ℝ) ^ S.card * monomial ℝ S x) := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [chi_eq_sum_powerset_monomial T x, Finset.mul_sum]
        _ = ∑ T : Finset (Fin n),
              ∑ S : Finset (Fin n),
                if S ⊆ T then
                  fourierCoeff (fun y ↦ signVal (g y)) T *
                    ((-2 : ℝ) ^ S.card * monomial ℝ S x)
                else 0 := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [← Finset.sum_filter]
            congr 1; ext S; simp
        _ = ∑ S : Finset (Fin n),
              ∑ T : Finset (Fin n),
                if S ⊆ T then
                  fourierCoeff (fun y ↦ signVal (g y)) T *
                    ((-2 : ℝ) ^ S.card * monomial ℝ S x)
                else 0 := Finset.sum_comm
        _ = ∑ S : Finset (Fin n),
              ((-2 : ℝ) ^ S.card *
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                  fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hbit, hfour, hdouble]
    have hconst : (1 / 2 : ℝ) =
        ∑ S : Finset (Fin n), (if S = ∅ then (1 / 2 : ℝ) else 0) * monomial ℝ S x := by
      rw [Finset.sum_eq_single ∅]
      · simp [monomial_empty]
      · intro S _ hS; simp [hS]
      · simp
    calc (1 - ∑ S : Finset (Fin n),
            ((-2 : ℝ) ^ S.card *
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x) / 2
        = (1 / 2 : ℝ) -
            ∑ S : Finset (Fin n),
              ((1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                  fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
          rw [sub_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ by ring
      _ = (∑ S : Finset (Fin n), (if S = ∅ then (1 / 2 : ℝ) else 0) * monomial ℝ S x) -
            ∑ S : Finset (Fin n),
              ((1 / 2 : ℝ) * (-2 : ℝ) ^ S.card *
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
                  fourierCoeff (fun y ↦ signVal (g y)) T) * monomial ℝ S x := by
          rw [← hconst]
      _ = ∑ S : Finset (Fin n), c S * monomial ℝ S x := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          dsimp only [c]; ring
  have hsub : monomialSupport g ⊆ (fourierSupport g).biUnion Finset.powerset := by
    intro S hS
    obtain ⟨hSne, hSnz⟩ := mem_monomialSupport.mp hS
    rw [hcoeff S] at hSnz
    have hsum_nz : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊆ T),
        fourierCoeff (fun y ↦ signVal (g y)) T ≠ 0 := by
      intro h0
      apply hSnz
      simp [c, hSne.ne_empty, h0]
    obtain ⟨T, hTmem, hTnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
    exact Finset.mem_biUnion.mpr ⟨T, mem_fourierSupport.mpr hTnz,
      Finset.mem_powerset.mpr (Finset.mem_filter.mp hTmem).2⟩
  rw [monomialSparsity, fourierSparsity]
  calc (monomialSupport g).card
      ≤ ((fourierSupport g).biUnion Finset.powerset).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ fourierSupport g, T.powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ fourierSupport g, 2 ^ (QueryComplexity.degree g) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by norm_num)
          (card_le_degree_of_fourierCoeff_ne_zero (mem_fourierSupport.mp hT))
    _ = 2 ^ (QueryComplexity.degree g) * (fourierSupport g).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Real multilinear polynomial sparsity of a Boolean function is at most `8 ^ deg(g)`. -/
theorem monomialSparsity_le_eight_pow_degree {n : ℕ} (g : BooleanFunction n) :
    monomialSparsity g ≤ 8 ^ (QueryComplexity.degree g) := by
  calc monomialSparsity g
      ≤ 2 ^ (QueryComplexity.degree g) * fourierSparsity g :=
        monomialSparsity_le_two_pow_degree_mul_fourierSparsity g
    _ ≤ 2 ^ (QueryComplexity.degree g) * 4 ^ (QueryComplexity.degree g) :=
        Nat.mul_le_mul_left _ (fourierSparsity_le_four_pow_degree g)
    _ = 8 ^ (QueryComplexity.degree g) := by rw [← mul_pow]; norm_num

end CslibFrontier.Computability.QueryComplexity
