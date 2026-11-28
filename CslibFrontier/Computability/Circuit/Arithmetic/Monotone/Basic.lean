module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

/-!
# Monotone Arithmetic Circuits, Set-Multilinear Polynomials, and Best-Partition Discrepancy

This module defines core objects for monotone arithmetic circuit complexity over `ℝ≥0` and
set-multilinear communication discrepancy:

- Monotone arithmetic circuits over `ℝ≥0` (`MonotoneCircuit`, `monotoneCircuitPoly`) built on
  `Cslib.Circuits.Circuit` and `Cslib.Circuits.arithSignature`.
- Monotone polynomials, coefficientwise order, `{0, 1}`-coefficient polynomials, and the `L∞`
  coefficient norm (`IsMonotonePoly`, `PolyLe`, `IsZeroOnePoly`, `polyInfNorm`).
- Set-multilinear monomials, the complete set-multilinear polynomial `F_{n,m}`
  (`fullSetMultilinear`), nearly-balanced partitions (`IsNearlyBalanced`), the induced
  two-party communication function (`commFunc`), and best-partition discrepancy
  (`bestPartitionDiscrepancy`).

## Main definitions

- `CslibFrontier.Circuit.Arithmetic.Monotone.MonotoneCircuit`
- `CslibFrontier.Circuit.Arithmetic.Monotone.monotoneCircuitPoly`
- `CslibFrontier.Circuit.Arithmetic.Monotone.IsMonotonePoly`
- `CslibFrontier.Circuit.Arithmetic.Monotone.PolyLe`
- `CslibFrontier.Circuit.Arithmetic.Monotone.IsZeroOnePoly`
- `CslibFrontier.Circuit.Arithmetic.Monotone.polyInfNorm`
- `CslibFrontier.Circuit.Arithmetic.Monotone.setMultilinearExp`
- `CslibFrontier.Circuit.Arithmetic.Monotone.fullSetMultilinear`
- `CslibFrontier.Circuit.Arithmetic.Monotone.IsNearlyBalanced`
- `CslibFrontier.Circuit.Arithmetic.Monotone.combineMaps`
- `CslibFrontier.Circuit.Arithmetic.Monotone.splitFunEquiv`
- `CslibFrontier.Circuit.Arithmetic.Monotone.splitPMF`
- `CslibFrontier.Circuit.Arithmetic.Monotone.commFunc`
- `CslibFrontier.Circuit.Arithmetic.Monotone.bestPartitionDiscrepancy`
-/

public section

namespace CslibFrontier.Circuit.Arithmetic.Monotone

open Finset MvPolynomial Cslib.Circuits Cslib.Communication
open scoped NNReal

/-! ### 1. Monotone Arithmetic Circuits and Polynomial Order -/

/-- A monotone arithmetic circuit over `ℝ≥0` with `n * m` input variables (indexed by
`Fin n × Fin m`) and a single output wire. -/
abbrev MonotoneCircuit (n m : ℕ) : Type :=
  Circuit (arithSignature ℝ≥0) (n * m) 1

/-- The formal real polynomial in `MvPolynomial (Fin n × Fin m) ℝ` computed by a monotone
arithmetic circuit over `ℝ≥0`. -/
noncomputable def monotoneCircuitPoly {n m : ℕ} (c : MonotoneCircuit n m) :
    MvPolynomial (Fin n × Fin m) ℝ :=
  c.eval (arithInterpretationWith ℝ≥0 (fun r : ℝ≥0 ↦ MvPolynomial.C (r : ℝ)))
    (fun k ↦ MvPolynomial.X (finProdFinEquiv.symm k)) 0

/-- A real multivariate polynomial is *monotone* when every monomial coefficient is nonnegative. -/
def IsMonotonePoly {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ m, 0 ≤ p.coeff m

/-- Coefficientwise inequality `p ≤ q` between real multivariate polynomials: every monomial
coefficient of `p` is bounded above by the corresponding coefficient of `q`. -/
def PolyLe {σ : Type*} (p q : MvPolynomial σ ℝ) : Prop :=
  ∀ m, p.coeff m ≤ q.coeff m

/-- A real multivariate polynomial has `{0, 1}`-coefficients when every coefficient is `0` or
`1`. -/
def IsZeroOnePoly {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ m, p.coeff m = 0 ∨ p.coeff m = 1

/-- The `L∞` coefficient norm of a real multivariate polynomial: the maximum absolute value of
its coefficients (and `0` for the zero polynomial). -/
noncomputable def polyInfNorm {σ : Type*} (p : MvPolynomial σ ℝ) : ℝ :=
  if h : p.support.Nonempty then p.support.sup' h (fun m ↦ |p.coeff m|) else 0

section PolyBasic

variable {σ : Type*}

/-- Every coefficient of a monotone polynomial is nonnegative. -/
theorem IsMonotonePoly.coeff_nonneg {p : MvPolynomial σ ℝ} (hp : IsMonotonePoly p) (m : σ →₀ ℕ) :
    0 ≤ p.coeff m :=
  hp m

/-- Construct `IsMonotonePoly` from pointwise nonnegativity of coefficients. -/
theorem isMonotonePoly_of_forall {p : MvPolynomial σ ℝ} (h : ∀ m, 0 ≤ p.coeff m) :
    IsMonotonePoly p :=
  h

/-- Every coefficient of a `{0, 1}`-coefficient polynomial is `0` or `1`. -/
theorem IsZeroOnePoly.coeff_eq_zero_or_one {p : MvPolynomial σ ℝ} (hp : IsZeroOnePoly p)
    (m : σ →₀ ℕ) : p.coeff m = 0 ∨ p.coeff m = 1 :=
  hp m

/-- Construct `IsZeroOnePoly` from pointwise `{0, 1}` membership of coefficients. -/
theorem isZeroOnePoly_of_forall {p : MvPolynomial σ ℝ}
    (h : ∀ m, p.coeff m = 0 ∨ p.coeff m = 1) : IsZeroOnePoly p :=
  h

/-- Extract a pointwise coefficient inequality from `PolyLe`. -/
theorem PolyLe.coeff_le {p q : MvPolynomial σ ℝ} (h : PolyLe p q) (m : σ →₀ ℕ) :
    p.coeff m ≤ q.coeff m :=
  h m

/-- Construct `PolyLe` from pointwise coefficient inequalities. -/
theorem polyLe_of_forall {p q : MvPolynomial σ ℝ} (h : ∀ m, p.coeff m ≤ q.coeff m) :
    PolyLe p q :=
  h

/-- Every monotone polynomial satisfies `0 ≤ p` coefficientwise. -/
theorem polyLe_zero_of_isMonotonePoly {p : MvPolynomial σ ℝ} (hp : IsMonotonePoly p) :
    PolyLe 0 p :=
  fun m ↦ by simpa using hp m

/-- Coefficient of a difference of real multivariate polynomials. -/
theorem coeff_sub_eq (p q : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  have h := congrArg (fun r : MvPolynomial σ ℝ ↦ r.coeff m) (sub_add_cancel p q)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
  linarith

/-- The zero polynomial is monotone. -/
theorem isMonotonePoly_zero : IsMonotonePoly (0 : MvPolynomial σ ℝ) :=
  fun _ ↦ by simp

/-- A nonnegative constant polynomial is monotone. -/
theorem isMonotonePoly_C {r : ℝ} (hr : 0 ≤ r) :
    IsMonotonePoly (MvPolynomial.C r : MvPolynomial σ ℝ) := by
  intro m
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs <;> linarith

/-- Every indeterminate `X i` is a monotone polynomial. -/
theorem isMonotonePoly_X (i : σ) : IsMonotonePoly (MvPolynomial.X i : MvPolynomial σ ℝ) := by
  intro m
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs <;> norm_num

/-- Sums of monotone polynomials are monotone. -/
theorem IsMonotonePoly.add {p q : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    (hq : IsMonotonePoly q) : IsMonotonePoly (p + q) :=
  fun m ↦ by
    have : (p + q).coeff m = p.coeff m + q.coeff m := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [this]
    exact add_nonneg (hp m) (hq m)

/-- Nonnegative scalar multiples of monotone polynomials are monotone. -/
theorem IsMonotonePoly.smul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} (hp : IsMonotonePoly p) :
    IsMonotonePoly (c • p) :=
  fun m ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; exact mul_nonneg hc (hp m)

/-- Products of monotone polynomials are monotone. -/
theorem IsMonotonePoly.mul {p q : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    (hq : IsMonotonePoly q) : IsMonotonePoly (p * q) := by
  intro m
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

/-- Finite sums of monotone polynomials are monotone. -/
theorem IsMonotonePoly.sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsMonotonePoly (f i)) : IsMonotonePoly (∑ i ∈ s, f i) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi m

/-- Finite products of monotone polynomials are monotone. -/
theorem IsMonotonePoly.prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsMonotonePoly (f i)) : IsMonotonePoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonotonePoly_C (σ := σ) zero_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Natural powers of a monotone polynomial are monotone. -/
theorem IsMonotonePoly.pow {p : MvPolynomial σ ℝ} (hp : IsMonotonePoly p) (k : ℕ) :
    IsMonotonePoly (p ^ k) := by
  induction k with
  | zero => simpa using isMonotonePoly_C (σ := σ) zero_le_one
  | succ k ih => rw [pow_succ]; exact ih.mul hp

/-- Every `{0, 1}`-coefficient polynomial is monotone. -/
theorem IsZeroOnePoly.isMonotonePoly {p : MvPolynomial σ ℝ} (hp : IsZeroOnePoly p) :
    IsMonotonePoly p := fun m ↦ by
  rcases hp m with h | h <;> linarith

/-- Coefficientwise order is reflexive. -/
theorem PolyLe.refl (p : MvPolynomial σ ℝ) : PolyLe p p := fun _ ↦ le_rfl

/-- Coefficientwise order is transitive. -/
theorem PolyLe.trans {p q r : MvPolynomial σ ℝ} (h1 : PolyLe p q) (h2 : PolyLe q r) :
    PolyLe p r := fun m ↦ (h1 m).trans (h2 m)

/-- Coefficientwise order is antisymmetric. -/
theorem PolyLe.antisymm {p q : MvPolynomial σ ℝ} (h1 : PolyLe p q) (h2 : PolyLe q p) :
    p = q := MvPolynomial.ext p q fun m ↦ le_antisymm (h1 m) (h2 m)

/-- Addition preserves coefficientwise order. -/
theorem PolyLe.add {p₁ p₂ q₁ q₂ : MvPolynomial σ ℝ} (h1 : PolyLe p₁ q₁) (h2 : PolyLe p₂ q₂) :
    PolyLe (p₁ + p₂) (q₁ + q₂) := fun m ↦ by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_le_add (h1 m) (h2 m)

/-- Multiplication of monotone polynomials preserves coefficientwise order. -/
theorem PolyLe.mul {p₁ p₂ q₁ q₂ : MvPolynomial σ ℝ} (hp₁ : IsMonotonePoly p₁)
    (hp₂ : IsMonotonePoly p₂) (h1 : PolyLe p₁ q₁) (h2 : PolyLe p₂ q₂) :
    PolyLe (p₁ * p₂) (q₁ * q₂) := by
  intro m
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul (h1 x.1) (h2 x.2) (hp₂ x.2) ((hp₁ x.1).trans (h1 x.1))

/-- If `p` is monotone and `p ≤ q`, then `p.support ⊆ q.support`. -/
theorem support_subset_of_polyLe {p q : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    (hle : PolyLe p q) : p.support ⊆ q.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  have hpos : 0 < p.coeff m := lt_of_le_of_ne (hp m) (Ne.symm hm)
  exact (lt_of_lt_of_le hpos (hle m)).ne'

/-- If `p` and `q` are monotone, then `p ≤ p + q`. -/
theorem polyLe_add_right {p q : MvPolynomial σ ℝ} (hq : IsMonotonePoly q) :
    PolyLe p (p + q) := fun m ↦ by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  linarith [hq m]

/-- If `p` and `q` are monotone, then `q ≤ p + q`. -/
theorem polyLe_add_left {p q : MvPolynomial σ ℝ} (hp : IsMonotonePoly p) :
    PolyLe q (p + q) := fun m ↦ by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  linarith [hp m]

/-- If `p` and `q` are monotone and `m ∈ p.support`, `m' ∈ q.support`, then
`m + m' ∈ (p * q).support`. -/
theorem add_mem_support_mul_of_monotone {p q : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    (hq : IsMonotonePoly q) {m₁ m₂ : σ →₀ ℕ} (h₁ : m₁ ∈ p.support) (h₂ : m₂ ∈ q.support) :
    m₁ + m₂ ∈ (p * q).support := by
  classical
  rw [MvPolynomial.mem_support_iff] at h₁ h₂ ⊢
  rw [MvPolynomial.coeff_mul]
  have hpos : 0 < p.coeff m₁ * q.coeff m₂ :=
    mul_pos (lt_of_le_of_ne (hp m₁) (Ne.symm h₁)) (lt_of_le_of_ne (hq m₂) (Ne.symm h₂))
  have hmem : (m₁, m₂) ∈ Finset.antidiagonal (m₁ + m₂) := Finset.mem_antidiagonal.mpr rfl
  have hge : p.coeff m₁ * q.coeff m₂ ≤ ∑ x ∈ Finset.antidiagonal (m₁ + m₂),
      p.coeff x.1 * q.coeff x.2 :=
    Finset.single_le_sum (f := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.coeff x.1 * q.coeff x.2)
      (fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)) hmem
  exact (lt_of_lt_of_le hpos hge).ne'

/-- The `L∞` norm of a polynomial is nonnegative. -/
theorem polyInfNorm_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ polyInfNorm p := by
  unfold polyInfNorm
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun m ↦ |p.coeff m|) hm)
  · exact le_rfl

/-- The `L∞` norm of `0` is `0`. -/
@[simp]
theorem polyInfNorm_zero : polyInfNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [polyInfNorm]

/-- Every coefficient satisfies `|p.coeff m| ≤ polyInfNorm p`. -/
theorem abs_coeff_le_polyInfNorm (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |p.coeff m| ≤ polyInfNorm p := by
  unfold polyInfNorm
  split_ifs with h
  · by_cases hm : m ∈ p.support
    · exact Finset.le_sup' (fun m ↦ |p.coeff m|) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
      obtain ⟨m₀, hm₀⟩ := h
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun m ↦ |p.coeff m|) hm₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have hm : m ∉ p.support := by simp [h]
    rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]

/-- If every coefficient of `p` has absolute value at most `C` (`0 ≤ C`), then
`polyInfNorm p ≤ C`. -/
theorem polyInfNorm_le_of_forall {p : MvPolynomial σ ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, |p.coeff m| ≤ C) : polyInfNorm p ≤ C := by
  unfold polyInfNorm
  split_ifs with hs
  · exact Finset.sup'_le hs _ fun m _ ↦ h m
  · exact hC

/-- For a monotone polynomial, `p.coeff m ≤ polyInfNorm p`. -/
theorem IsMonotonePoly.coeff_le_polyInfNorm {p : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    (m : σ →₀ ℕ) : p.coeff m ≤ polyInfNorm p := by
  simpa [abs_of_nonneg (hp m)] using abs_coeff_le_polyInfNorm p m

/-- If `p` is monotone and `p ≤ q`, then `polyInfNorm p ≤ polyInfNorm q`. -/
theorem polyInfNorm_le_of_polyLe {p q : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    (hle : PolyLe p q) : polyInfNorm p ≤ polyInfNorm q := by
  refine polyInfNorm_le_of_forall (polyInfNorm_nonneg q) fun m ↦ ?_
  rw [abs_of_nonneg (hp m)]
  exact (hle m).trans ((le_abs_self _).trans (abs_coeff_le_polyInfNorm q m))

/-- When `p` has nonempty support, `polyInfNorm p` is the supremum of `|p.coeff m|` over
`p.support`. -/
theorem polyInfNorm_eq_sup'_of_nonempty {p : MvPolynomial σ ℝ} (h : p.support.Nonempty) :
    polyInfNorm p = p.support.sup' h (fun m ↦ |p.coeff m|) := by
  unfold polyInfNorm
  exact dite_eq_left h

/-- `monotoneCircuitPoly c` is the trace of `c.program` on output wire `c.outputs 0`. -/
theorem monotoneCircuitPoly_eq_trace {n m : ℕ} (c : MonotoneCircuit n m) :
    monotoneCircuitPoly c =
      c.program.trace (arithInterpretationWith ℝ≥0 (fun r : ℝ≥0 ↦ MvPolynomial.C (r : ℝ)))
        (fun k ↦ MvPolynomial.X (finProdFinEquiv.symm k)) (c.outputs 0) := by
  rfl

/-- Every polynomial computed by a monotone arithmetic circuit is monotone. -/
theorem isMonotonePoly_monotoneCircuitPoly {n m : ℕ} (c : MonotoneCircuit n m) :
    IsMonotonePoly (monotoneCircuitPoly c) := by
  unfold monotoneCircuitPoly
  have htrace : ∀ {g : ℕ} (p : Program (arithSignature ℝ≥0) (n * m) g)
      (w : Wire (n * m) g),
      IsMonotonePoly (p.trace
        (arithInterpretationWith ℝ≥0 (fun r : ℝ≥0 ↦ MvPolynomial.C (r : ℝ)))
        (fun k ↦ MvPolynomial.X (finProdFinEquiv.symm k)) w) := by
    intro g p
    induction p with
    | empty =>
      intro w
      cases w with
      | input k => exact isMonotonePoly_X _
      | gate j => exact Fin.elim0 j
    | gate q line ih =>
      intro w
      induction w using Wire.lastCases with
      | last =>
        change IsMonotonePoly ((q.gate line).eval _ _ (Fin.last _))
        rw [Program.eval_gate_last, Line.eval]
        rcases line with ⟨op, wires⟩
        cases op with
        | add => simpa [Program.trace] using (ih (wires 0)).add (ih (wires 1))
        | mul => simpa [Program.trace] using (ih (wires 0)).mul (ih (wires 1))
        | const r => simpa [Program.trace] using isMonotonePoly_C (σ := Fin n × Fin m) r.coe_nonneg
      | castSucc w =>
        rw [Program.trace_gate_castSucc]
        exact ih w
  exact htrace c.program (c.outputs 0)

end PolyBasic

/-! ### 2. Set-Multilinear Monomials, Complete Polynomial, and Discrepancy -/

/-- The exponent vector of the set-multilinear monomial `∏_{i : Fin n} x_{i, ν i}`. -/
noncomputable def setMultilinearExp {n m : ℕ} (ν : Fin n → Fin m) : (Fin n × Fin m) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (i, ν i) 1

/-- The set-multilinear monomial `κ_ν = ∏_{i : Fin n} x_{i, ν i}` as an element of
`MvPolynomial (Fin n × Fin m) ℝ`. -/
noncomputable def setMultilinearMonomial {n m : ℕ} (ν : Fin n → Fin m) :
    MvPolynomial (Fin n × Fin m) ℝ :=
  MvPolynomial.monomial (setMultilinearExp ν) 1

/-- The exponent vector `setMultilinearExp ν` evaluated at `(i, j)` is `1` iff `ν i = j`. -/
theorem setMultilinearExp_apply {n m : ℕ} (ν : Fin n → Fin m) (i : Fin n) (j : Fin m) :
    setMultilinearExp ν (i, j) = if ν i = j then 1 else 0 := by
  unfold setMultilinearExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · simp

/-- Distinct maps `Fin n → Fin m` yield distinct exponent vectors. -/
theorem setMultilinearExp_injective {n m : ℕ} :
    Function.Injective (setMultilinearExp (n := n) (m := m)) := by
  intro ν₁ ν₂ h
  funext i
  have hi := DFunLike.congr_fun h (i, ν₁ i)
  rw [setMultilinearExp_apply, setMultilinearExp_apply, ite_eq_left rfl] at hi
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at hi
  exact Nat.one_ne_zero hi

/-- `setMultilinearMonomial ν` equals `∏ i : Fin n, X (i, ν i)`. -/
theorem setMultilinearMonomial_eq_prod {n m : ℕ} (ν : Fin n → Fin m) :
    setMultilinearMonomial ν = ∏ i : Fin n, MvPolynomial.X (i, ν i) := by
  unfold setMultilinearMonomial setMultilinearExp
  simp_rw [MvPolynomial.X]
  rw [MvPolynomial.monomial_sum_one]

/-- Every set-multilinear monomial is set-multilinear on `Finset.univ` with respect to
`Prod.fst`. -/
theorem isSetMultilinear_setMultilinearMonomial {n m : ℕ} (ν : Fin n → Fin m) :
    MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ
      (setMultilinearMonomial ν) := by
  rw [setMultilinearMonomial_eq_prod]
  have h := MvPolynomial.IsSetMultilinear.prod (K := ℝ) (blk := (Prod.fst : Fin n × Fin m → Fin n))
    Finset.univ (f := fun i : Fin n ↦ MvPolynomial.X (i, ν i)) (T := fun i ↦ {i})
    (fun i _ j _ hij ↦ Finset.disjoint_singleton.mpr hij)
    (fun i _ ↦ MvPolynomial.isSetMultilinear_X Prod.fst (i, ν i))
  simpa using h

/-- The complete set-multilinear polynomial `F_{n,m} = ∏_{i=1}^n ∑_{j=1}^m x_{i,j}`. -/
noncomputable def fullSetMultilinear (n m : ℕ) : MvPolynomial (Fin n × Fin m) ℝ :=
  ∏ i : Fin n, ∑ j : Fin m, MvPolynomial.X (i, j)

/-- Product-of-sums factorization of `fullSetMultilinear n m`. -/
theorem fullSetMultilinear_eq_prod (n m : ℕ) :
    fullSetMultilinear n m = ∏ i : Fin n, ∑ j : Fin m, MvPolynomial.X (i, j) := by
  rfl

/-- Expansion of `F_{n,m}` as the sum of all `m^n` set-multilinear monomials. -/
theorem fullSetMultilinear_eq_sum {n m : ℕ} :
    fullSetMultilinear n m = ∑ ν : Fin n → Fin m, setMultilinearMonomial ν := by
  unfold fullSetMultilinear
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  exact (setMultilinearMonomial_eq_prod ν).symm

/-- `F_{n,m}` has coefficient `1` on every set-multilinear monomial `setMultilinearExp ν`. -/
theorem coeff_fullSetMultilinear_setMultilinearExp {n m : ℕ} (ν : Fin n → Fin m) :
    (fullSetMultilinear n m).coeff (setMultilinearExp ν) = 1 := by
  classical
  rw [fullSetMultilinear_eq_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single ν]
  · simp [setMultilinearMonomial]
  · intro μ _ hμ
    simp [setMultilinearMonomial, MvPolynomial.coeff_monomial,
      setMultilinearExp_injective.ne hμ]
  · simp

/-- `F_{n,m}` is set-multilinear on `Finset.univ`. -/
theorem isSetMultilinear_fullSetMultilinear (n m : ℕ) :
    MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ
      (fullSetMultilinear n m) := by
  rw [fullSetMultilinear_eq_sum]
  exact MvPolynomial.IsSetMultilinear.sum Finset.univ
    fun ν _ ↦ isSetMultilinear_setMultilinearMonomial ν

/-- `F_{n,m}` is a `{0, 1}`-coefficient polynomial. -/
theorem isZeroOnePoly_fullSetMultilinear (n m : ℕ) :
    IsZeroOnePoly (fullSetMultilinear n m) := by
  intro e
  classical
  by_cases h : ∃ ν : Fin n → Fin m, setMultilinearExp ν = e
  · obtain ⟨ν, rfl⟩ := h
    exact Or.inr (coeff_fullSetMultilinear_setMultilinearExp ν)
  · left
    rw [fullSetMultilinear_eq_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    simp only [setMultilinearMonomial, MvPolynomial.coeff_monomial]
    exact ite_eq_right fun heq ↦ h ⟨ν, heq⟩

/-- Every set-multilinear polynomial `f` on `Finset.univ` is determined by its coefficients at
`setMultilinearExp ν`, and equals `∑ ν, f.coeff (setMultilinearExp ν) • κ_ν`. -/
theorem eq_sum_setMultilinearMonomial {n m : ℕ} {f : MvPolynomial (Fin n × Fin m) ℝ}
    (hf : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ f) :
    f = ∑ ν : Fin n → Fin m, MvPolynomial.C (f.coeff (setMultilinearExp ν)) *
      setMultilinearMonomial ν := by
  classical
  refine MvPolynomial.ext f _ fun e ↦ ?_
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul, setMultilinearMonomial, MvPolynomial.coeff_monomial, mul_ite,
    mul_one, mul_zero]
  by_cases he : ∃ ν : Fin n → Fin m, setMultilinearExp ν = e
  · obtain ⟨ν, rfl⟩ := he
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      exact ite_eq_right (setMultilinearExp_injective.ne hμ)
    · simp
  · symm
    have hsum : (∑ x : Fin n → Fin m, if setMultilinearExp x = e then f.coeff (setMultilinearExp x)
        else 0) = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ ite_eq_right fun h ↦ he ⟨ν, h⟩
    rw [hsum]
    by_contra hne
    have hmem : e ∈ f.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
    obtain ⟨bc, hbc⟩ := hf e hmem
    let ν : Fin n → Fin m := fun i ↦ (bc ⟨i, Finset.mem_univ i⟩).1.2
    refine he ⟨ν, ?_⟩
    rw [← hbc]
    ext ⟨i, j⟩
    rw [setMultilinearExp_apply, MvPolynomial.blockMonomial_apply_of_eq bc
      (i := ⟨i, Finset.mem_univ i⟩) (v := (i, j)) rfl]
    have hfst : (bc ⟨i, Finset.mem_univ i⟩).1.1 = i := (bc ⟨i, Finset.mem_univ i⟩).2
    have hpair : (bc ⟨i, Finset.mem_univ i⟩).1 = (i, j) ↔ ν i = j := by
      constructor
      · intro hp
        exact congrArg Prod.snd hp
      · intro hj
        exact Prod.ext hfst hj
    simp [hpair]

/-- A subset `A ⊆ Fin n` defines a *nearly-balanced* partition `(A, Aᶜ)` when
`n / 3 ≤ |A| ≤ 2n / 3` (equivalently `n ≤ 3 * |A|` and `3 * |A| ≤ 2 * n`). -/
def IsNearlyBalanced (n : ℕ) (A : Finset (Fin n)) : Prop :=
  n ≤ 3 * A.card ∧ 3 * A.card ≤ 2 * n

/-- Characterization of `IsNearlyBalanced`. -/
theorem isNearlyBalanced_iff {n : ℕ} {A : Finset (Fin n)} :
    IsNearlyBalanced n A ↔ n ≤ 3 * A.card ∧ 3 * A.card ≤ 2 * n :=
  Iff.rfl

/-- Near-balance is symmetric under taking complements. -/
theorem IsNearlyBalanced.compl {n : ℕ} {A : Finset (Fin n)} (hA : IsNearlyBalanced n A) :
    IsNearlyBalanced n Aᶜ := by
  have hsum : A.card + Aᶜ.card = n := by
    have h := Finset.card_add_card_compl A
    simp only [Fintype.card_fin] at h
    exact h
  rcases hA with ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-- For `n ≥ 2`, there exists a nearly-balanced subset of `Fin n`. -/
theorem exists_isNearlyBalanced {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Finset (Fin n), IsNearlyBalanced n A := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < n / 2
  let emb : Fin (n / 2) → Fin n := fun k ↦ ⟨k.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hcard : A.card = n / 2 := by
    have hbij : A = Finset.image emb Finset.univ := by
      ext i
      simp only [A, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.isLt
    rw [hbij, Finset.card_image_of_injective Finset.univ hemb_inj,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨A, by rw [hcard]; omega, by rw [hcard]; omega⟩

/-- Combine a map `τ : {i // i ∈ A} → α` and a map `θ : {i // i ∉ A} → α` into a total map
`Fin n → α`. -/
def combineMaps {n : ℕ} {α : Type*} (A : Finset (Fin n))
    (τ : {i : Fin n // i ∈ A} → α) (θ : {i : Fin n // i ∉ A} → α) (i : Fin n) : α :=
  if h : i ∈ A then τ ⟨i, h⟩ else θ ⟨i, h⟩

/-- On an index `i ∈ A`, `combineMaps A τ θ i = τ ⟨i, hi⟩`. -/
@[simp]
theorem combineMaps_of_mem {n : ℕ} {α : Type*} {A : Finset (Fin n)}
    (τ : {i : Fin n // i ∈ A} → α) (θ : {i : Fin n // i ∉ A} → α) {i : Fin n} (hi : i ∈ A) :
    combineMaps A τ θ i = τ ⟨i, hi⟩ :=
  dite_eq_left hi

/-- On an index `i ∉ A`, `combineMaps A τ θ i = θ ⟨i, hi⟩`. -/
@[simp]
theorem combineMaps_of_notMem {n : ℕ} {α : Type*} {A : Finset (Fin n)}
    (τ : {i : Fin n // i ∈ A} → α) (θ : {i : Fin n // i ∉ A} → α) {i : Fin n} (hi : i ∉ A) :
    combineMaps A τ θ i = θ ⟨i, hi⟩ :=
  dite_eq_right hi

/-- The canonical equivalence splitting `Fin n → α` along a partition `(A, Aᶜ)`. -/
def splitFunEquiv {n : ℕ} {α : Type*} (A : Finset (Fin n)) :
    (Fin n → α) ≃ ({i : Fin n // i ∈ A} → α) × ({i : Fin n // i ∉ A} → α) where
  toFun ν := (fun i ↦ ν i.1, fun i ↦ ν i.1)
  invFun p := combineMaps A p.1 p.2
  left_inv ν := by
    funext i
    by_cases h : i ∈ A <;> simp [combineMaps, h]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [combineMaps, hi]
    · simp [combineMaps, hi]

/-- Forward action of `splitFunEquiv A`. -/
@[simp]
theorem splitFunEquiv_apply {n : ℕ} {α : Type*} (A : Finset (Fin n)) (ν : Fin n → α) :
    splitFunEquiv A ν = (fun i ↦ ν i.1, fun i ↦ ν i.1) := by
  rfl

/-- Inverse action of `splitFunEquiv A`. -/
@[simp]
theorem splitFunEquiv_symm_apply {n : ℕ} {α : Type*} (A : Finset (Fin n))
    (p : ({i : Fin n // i ∈ A} → α) × ({i : Fin n // i ∉ A} → α)) :
    (splitFunEquiv A).symm p = combineMaps A p.1 p.2 := by
  rfl

/-- Transport a distribution `Δ` over `Fin n → Fin m` to a joint distribution on pairs
`(τ, θ)` along the partition `(A, Aᶜ)`. -/
noncomputable def splitPMF {n m : ℕ} (A : Finset (Fin n)) (Δ : PMF (Fin n → Fin m)) :
    PMF (({i : Fin n // i ∈ A} → Fin m) × ({i : Fin n // i ∉ A} → Fin m)) :=
  Δ.map (splitFunEquiv A)

/-- Unfolding characterization of `splitPMF` as a `PMF.map`. -/
theorem splitPMF_eq_map {n m : ℕ} (A : Finset (Fin n)) (Δ : PMF (Fin n → Fin m)) :
    splitPMF A Δ = Δ.map (splitFunEquiv A) := by
  rfl

/-- Pointwise mass of `splitPMF A Δ` at `(τ, θ)` equals `Δ (combineMaps A τ θ)`. -/
@[simp]
theorem splitPMF_apply {n m : ℕ} (A : Finset (Fin n)) (Δ : PMF (Fin n → Fin m))
    (τ : {i : Fin n // i ∈ A} → Fin m) (θ : {i : Fin n // i ∉ A} → Fin m) :
    splitPMF A Δ (τ, θ) = Δ (combineMaps A τ θ) := by
  unfold splitPMF
  rw [PMF.map_apply]
  rw [tsum_eq_single (combineMaps A τ θ)]
  · have h : splitFunEquiv A (combineMaps A τ θ) = (τ, θ) := (splitFunEquiv A).right_inv (τ, θ)
    simp [h]
  · intro ν hν
    refine ite_eq_right fun h ↦ hν ?_
    have h1 := congrArg (splitFunEquiv A).symm h
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm

/-- The Boolean communication function `C_P^f` associated to a `{0, 1}`-coefficient
set-multilinear polynomial `f` and partition `P = (A, Aᶜ)`: returns `true` iff the monomial
`κ_τ · κ_θ` has coefficient `1` in `f`. -/
noncomputable def commFunc {n m : ℕ} (f : MvPolynomial (Fin n × Fin m) ℝ)
    (A : Finset (Fin n)) (τ : {i : Fin n // i ∈ A} → Fin m)
    (θ : {i : Fin n // i ∉ A} → Fin m) : Bool := by
  classical
  exact decide (f.coeff (setMultilinearExp (combineMaps A τ θ)) = 1)

/-- `commFunc f A τ θ = true` iff `f.coeff (setMultilinearExp (combineMaps A τ θ)) = 1`. -/
theorem commFunc_eq_true_iff {n m : ℕ} (f : MvPolynomial (Fin n × Fin m) ℝ)
    (A : Finset (Fin n)) (τ : {i : Fin n // i ∈ A} → Fin m)
    (θ : {i : Fin n // i ∉ A} → Fin m) :
    commFunc f A τ θ = true ↔ f.coeff (setMultilinearExp (combineMaps A τ θ)) = 1 := by
  classical
  simp [commFunc]

/-- The best-partition discrepancy `Disc_Δ(C^f)` over all nearly-balanced partitions
`P = (A, Aᶜ)` of `Fin n`. -/
noncomputable def bestPartitionDiscrepancy {n m : ℕ} (Δ : PMF (Fin n → Fin m))
    (f : MvPolynomial (Fin n × Fin m) ℝ) : ℝ :=
  ⨆ P : {A : Finset (Fin n) // IsNearlyBalanced n A},
    discrepancy (splitPMF P.1 Δ) (commFunc f P.1)

/-- For every nearly-balanced partition `A`, the partition discrepancy is bounded above by
`bestPartitionDiscrepancy`. -/
theorem discrepancy_le_bestPartitionDiscrepancy {n m : ℕ} (Δ : PMF (Fin n → Fin m))
    (f : MvPolynomial (Fin n × Fin m) ℝ) {A : Finset (Fin n)} (hA : IsNearlyBalanced n A) :
    discrepancy (splitPMF A Δ) (commFunc f A) ≤ bestPartitionDiscrepancy Δ f :=
  le_ciSup (f := fun P : {A : Finset (Fin n) // IsNearlyBalanced n A} ↦
    discrepancy (splitPMF P.1 Δ) (commFunc f P.1)) (Set.finite_range _).bddAbove ⟨A, hA⟩

/-- To bound `bestPartitionDiscrepancy Δ f` above by `C` (for `n ≥ 2`), it suffices to bound
`discrepancy (splitPMF A Δ) (commFunc f A) ≤ C` for every nearly-balanced `A`. -/
theorem bestPartitionDiscrepancy_le_of_forall {n m : ℕ} (hn : 2 ≤ n)
    (Δ : PMF (Fin n → Fin m)) (f : MvPolynomial (Fin n × Fin m) ℝ) {C : ℝ}
    (h : ∀ A : Finset (Fin n), IsNearlyBalanced n A →
      discrepancy (splitPMF A Δ) (commFunc f A) ≤ C) :
    bestPartitionDiscrepancy Δ f ≤ C := by
  obtain ⟨A₀, hA₀⟩ := exists_isNearlyBalanced hn
  have : Nonempty {A : Finset (Fin n) // IsNearlyBalanced n A} := ⟨⟨A₀, hA₀⟩⟩
  exact ciSup_le fun ⟨A, hA⟩ ↦ h A hA

/-- `bestPartitionDiscrepancy` is nonnegative whenever `n ≥ 2`. -/
theorem bestPartitionDiscrepancy_nonneg {n m : ℕ} (hn : 2 ≤ n) (Δ : PMF (Fin n → Fin m))
    (f : MvPolynomial (Fin n × Fin m) ℝ) : 0 ≤ bestPartitionDiscrepancy Δ f := by
  obtain ⟨A, hA⟩ := exists_isNearlyBalanced hn
  exact discrepancy_nonneg.trans (discrepancy_le_bestPartitionDiscrepancy Δ f hA)

/-- Whenever `n ≥ 2` and `m ≥ 1`, `bestPartitionDiscrepancy Δ f` is strictly positive. -/
theorem bestPartitionDiscrepancy_pos {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (Δ : PMF (Fin n → Fin m)) (f : MvPolynomial (Fin n × Fin m) ℝ) :
    0 < bestPartitionDiscrepancy Δ f := by
  obtain ⟨A, hA⟩ := exists_isNearlyBalanced hn
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum : ∑ ν : Fin n → Fin m, (Δ ν).toReal = 1 := by
    have hts := Δ.tsum_coe
    rw [tsum_fintype] at hts
    have hne : ∀ ν, Δ ν ≠ ⊤ := fun ν ↦ Δ.apply_ne_top ν
    have := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun ν _ ↦ hne ν), ENNReal.toReal_one] at this
  have hex : ∃ ν : Fin n → Fin m, 0 < (Δ ν).toReal := by
    by_contra! hle
    have h0 : ∑ ν : Fin n → Fin m, (Δ ν).toReal ≤ 0 :=
      Finset.sum_nonpos fun ν _ ↦ hle ν
    linarith
  obtain ⟨ν, hν⟩ := hex
  let τ : {i : Fin n // i ∈ A} → Fin m := (splitFunEquiv A ν).1
  let θ : {i : Fin n // i ∉ A} → Fin m := (splitFunEquiv A ν).2
  have hcomb : combineMaps A τ θ = ν := (splitFunEquiv A).left_inv ν
  have hrect := abs_sum_le_discrepancy (splitPMF A Δ) (commFunc f A) {τ} {θ}
  simp only [Finset.sum_singleton, splitPMF_apply, hcomb, abs_mul] at hrect
  have hsign : |Cslib.BitString.signVal (commFunc f A τ θ)| = 1 :=
    Cslib.BitString.abs_signVal _
  rw [hsign, mul_one, abs_of_pos hν] at hrect
  exact lt_of_lt_of_le hν (hrect.trans (discrepancy_le_bestPartitionDiscrepancy Δ f hA))

end CslibFrontier.Circuit.Arithmetic.Monotone
