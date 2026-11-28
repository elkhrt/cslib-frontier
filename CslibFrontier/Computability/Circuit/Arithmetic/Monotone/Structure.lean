module

public import CslibFrontier.Computability.Circuit.Arithmetic.Monotone.Basic
public import CslibFrontier.Computability.Communication.Discrepancy

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone Arithmetic Circuit Structure Theorem

This module proves the balanced-product decomposition theorem for monotone arithmetic circuits
computing set-multilinear polynomials over `ℝ≥0`, together with the square-root form of the
uniform inner-product discrepancy bound:

- Every monotone arithmetic circuit of size `s` computing a set-multilinear monotone polynomial
  `p` on `n > 2` variable blocks decomposes `p` as `∑ t : Fin s, a t * b t`, where each pair
  `(a t, b t)` consists of monotone set-multilinear polynomials on complementary nearly-balanced
  block sets `S t` and `(S t)ᶜ` with `a t * b t ≤ p` coefficientwise
  (`monotone_circuit_structure`).
- Under the uniform distribution on `{0, 1}^m × {0, 1}^m`, the discrepancy of the inner product
  modulo 2 is at most `2 ^ (-(m : ℝ) / 2)` (`ip_discrepancy_le`).

## Main results

- `CslibFrontier.Circuit.Arithmetic.Monotone.monotone_circuit_structure`
- `CslibFrontier.Circuit.Arithmetic.Monotone.ip_discrepancy_le`
-/

public section

namespace CslibFrontier.Circuit.Arithmetic.Monotone

open Finset MvPolynomial Cslib.Circuits Cslib.Communication
open scoped NNReal

/-! ### 1. Block-Degree Characterization of Set-Multilinear Polynomials -/

section BlockDegree

/-- Total degree of an exponent vector `e` inside variable block `i : Fin n`. -/
private def blockDeg {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin m, e (i, j)

private theorem blockDeg_zero {n m : ℕ} (i : Fin n) :
    blockDeg (0 : (Fin n × Fin m) →₀ ℕ) i = 0 := by
  simp [blockDeg]

private theorem blockDeg_add {n m : ℕ} (e₁ e₂ : (Fin n × Fin m) →₀ ℕ) (i : Fin n) :
    blockDeg (e₁ + e₂) i = blockDeg e₁ i + blockDeg e₂ i := by
  simp [blockDeg, Finset.sum_add_distrib]

private theorem blockDeg_nsmul {n m : ℕ} (k : ℕ) (e : (Fin n × Fin m) →₀ ℕ) (i : Fin n) :
    blockDeg (k • e) i = k * blockDeg e i := by
  simp [blockDeg, Finset.mul_sum]

private theorem blockDeg_single {n m : ℕ} (p : Fin n × Fin m) (i : Fin n) :
    blockDeg (Finsupp.single p 1) i = if p.1 = i then 1 else 0 := by
  classical
  rcases p with ⟨a, b⟩
  unfold blockDeg
  by_cases h : a = i
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Prod.mk.injEq, Ne.symm hj]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Prod.mk.injEq, h]

private theorem isSetMultilinear_iff_blockDeg {n m : ℕ} {S : Finset (Fin n)}
    {f : MvPolynomial (Fin n × Fin m) ℝ} :
    MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) S f ↔
      ∀ e ∈ f.support, ∀ i : Fin n, blockDeg e i = if i ∈ S then 1 else 0 := by
  classical
  constructor
  · intro hf e he i
    obtain ⟨bc, rfl⟩ := hf e he
    unfold blockDeg
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      let j₀ : Fin m := (bc ⟨i, hi⟩).1.2
      have hfst : (bc ⟨i, hi⟩).1.1 = i := (bc ⟨i, hi⟩).2
      rw [Finset.sum_eq_single j₀]
      · rw [MvPolynomial.blockMonomial_apply_of_eq bc (i := ⟨i, hi⟩) (v := (i, j₀)) rfl]
        have : (bc ⟨i, hi⟩).1 = (i, j₀) := Prod.ext hfst rfl
        simp [this]
      · intro j _ hj
        rw [MvPolynomial.blockMonomial_apply_of_eq bc (i := ⟨i, hi⟩) (v := (i, j)) rfl]
        have : (bc ⟨i, hi⟩).1 ≠ (i, j) := fun heq ↦ hj (congrArg Prod.snd heq).symm
        simp [this]
      · simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ ↦
        MvPolynomial.blockMonomial_apply_of_notMem Prod.fst bc (v := (i, j)) hi
  · intro hf e he
    have hex : ∀ i : S, ∃ j : Fin m, e (i.1, j) = 1 ∧ ∀ j' : Fin m, j' ≠ j → e (i.1, j') = 0 := by
      intro i
      have hsum : ∑ j : Fin m, e (i.1, j) = 1 := by
        simpa [blockDeg, i.2] using hf e he i.1
      have hne : ∃ j : Fin m, e (i.1, j) ≠ 0 := by
        by_contra! h0
        have : ∑ j : Fin m, e (i.1, j) = 0 := Finset.sum_eq_zero fun j _ ↦ h0 j
        omega
      obtain ⟨j, hj⟩ := hne
      have hle : e (i.1, j) ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun k ↦ e (i.1, k)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      have hj1 : e (i.1, j) = 1 := by omega
      refine ⟨j, hj1, fun j' hj' ↦ ?_⟩
      have h2 : e (i.1, j) + e (i.1, j') ≤ ∑ k : Fin m, e (i.1, k) := by
        have hsub : ({j, j'} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun k ↦ e (i.1, k)) hsub
        rwa [Finset.sum_pair hj'.symm] at hs
      omega
    choose jfun hj1 hj0 using hex
    refine ⟨fun i ↦ ⟨(i.1, jfun i), rfl⟩, Finsupp.ext fun ⟨i, j⟩ ↦ ?_⟩
    by_cases hi : i ∈ S
    · rw [MvPolynomial.blockMonomial_apply_of_eq _ (i := ⟨i, hi⟩) (v := (i, j)) rfl]
      by_cases hj : j = jfun ⟨i, hi⟩
      · subst hj
        simpa using (hj1 ⟨i, hi⟩).symm
      · have hne : ((i, jfun ⟨i, hi⟩) : Fin n × Fin m) ≠ (i, j) :=
          fun h ↦ hj (congrArg Prod.snd h).symm
        rw [ite_eq_right hne]
        exact (hj0 ⟨i, hi⟩ j hj).symm
    · rw [MvPolynomial.blockMonomial_apply_of_notMem Prod.fst _ (v := (i, j)) hi]
      have hsum : ∑ k : Fin m, e (i, k) = 0 := by
        simpa [blockDeg, hi] using hf e he i
      exact ((Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)).symm

private theorem isSetMultilinear_of_polyLe {n m : ℕ} {S : Finset (Fin n)}
    {p q : MvPolynomial (Fin n × Fin m) ℝ} (hp : IsMonotonePoly p) (hle : PolyLe p q)
    (hq : MvPolynomial.IsSetMultilinear Prod.fst S q) :
    MvPolynomial.IsSetMultilinear Prod.fst S p :=
  fun e he ↦ hq e (support_subset_of_polyLe hp hle he)

private theorem exists_pow_support_mem {σ : Type*} {p : MvPolynomial σ ℝ} (hp : IsMonotonePoly p)
    {e : σ →₀ ℕ} (he : e ∈ p.support) (k : ℕ) : k • e ∈ (p ^ k).support := by
  classical
  induction k with
  | zero =>
    simp only [zero_smul, pow_zero]
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one]
    simp
  | succ k ih =>
    rw [succ_nsmul, pow_succ]
    exact add_mem_support_mul_of_monotone (hp.pow k) hp ih he

end BlockDegree

/-! ### 2. Circuit Evaluation with Single-Gate Override -/

section GateReplace

private abbrev PolyR (n m : ℕ) : Type := MvPolynomial (Fin n × Fin m) ℝ

private noncomputable def polyInterp (n m : ℕ) :
    Interpretation (arithSignature ℝ≥0) (PolyR n m) :=
  arithInterpretationWith ℝ≥0 (fun r : ℝ≥0 ↦ MvPolynomial.C (r : ℝ))

private noncomputable def polyInputs (n m : ℕ) : Fin (n * m) → PolyR n m :=
  fun k ↦ MvPolynomial.X (finProdFinEquiv.symm k)

private noncomputable def univarInterp (n m : ℕ) :
    Interpretation (arithSignature ℝ≥0) (Polynomial (PolyR n m)) :=
  arithInterpretationWith ℝ≥0 (fun r : ℝ≥0 ↦ Polynomial.C (MvPolynomial.C (r : ℝ)))

private noncomputable def univarInputs (n m : ℕ) : Fin (n * m) → Polynomial (PolyR n m) :=
  fun k ↦ Polynomial.C (polyInputs n m k)

/-- Evaluate every gate of a program while overriding gate `target` to output `val`. -/
private def programEvalReplace {U : Type*} {k g : ℕ}
    (p : Program (arithSignature ℝ≥0) k g) (I : Interpretation (arithSignature ℝ≥0) U)
    (xs : Fin k → U) (target : Fin g) (val : U) : Fin g → U :=
  match p with
  | .empty => Fin.elim0
  | .gate q line =>
    Fin.lastCases
      (Fin.lastCases val (q.eval I xs))
      (fun target' ↦
        let prior := programEvalReplace q I xs target' val
        Fin.lastCases (line.eval I xs prior) prior)
      target

/-- Trace of a program (inputs + gates) with gate `target` overridden to output `val`. -/
private def programTraceReplace {U : Type*} {k g : ℕ}
    (p : Program (arithSignature ℝ≥0) k g) (I : Interpretation (arithSignature ℝ≥0) U)
    (xs : Fin k → U) (target : Fin g) (val : U) : Wire k g → U :=
  Wire.elim xs (programEvalReplace p I xs target val)

/-- Replace gate `target` in a program by the constant-zero gate `.const 0`. -/
private def programZeroGate {k g : ℕ} :
    Program (arithSignature ℝ≥0) k g → Fin g → Program (arithSignature ℝ≥0) k g
  | .empty, target => Fin.elim0 target
  | .gate q line, target =>
    Fin.lastCases
      (q.gate ⟨.const 0, Fin.elim0⟩)
      (fun target' ↦ (programZeroGate q target').gate line)
      target

/-- Number of multiplication gates in a program. -/
private def programMulCount {k g : ℕ} : Program (arithSignature ℝ≥0) k g → ℕ
  | .empty => 0
  | .gate q line => programMulCount q + line.op.mulCost

private theorem programMulCount_le_size {k g : ℕ} (p : Program (arithSignature ℝ≥0) k g) :
    programMulCount p ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    unfold programMulCount
    have hcost : line.op.mulCost ≤ 1 := by cases line.op <;> simp [ArithOp.mulCost]
    omega

private theorem programMulCount_programZeroGate_lt {k g : ℕ}
    (p : Program (arithSignature ℝ≥0) k g) (target : Fin g)
    (hmul : (p.lines target).op = .mul) :
    programMulCount (programZeroGate p target) < programMulCount p := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases (fun hmul ↦ ?_) (fun target' hmul ↦ ?_) target hmul
    · simp only [Program.lines_gate_last, Line.mapWires_op] at hmul
      simp [programZeroGate, programMulCount, hmul, ArithOp.mulCost]
    · simp only [Program.lines_gate_castSucc, Line.mapWires_op] at hmul
      simp only [programZeroGate, Fin.lastCases_castSucc, programMulCount]
      have hlt := ih target' hmul
      omega

private theorem programEvalReplace_self {U : Type*} {k g : ℕ}
    (p : Program (arithSignature ℝ≥0) k g) (I : Interpretation (arithSignature ℝ≥0) U)
    (xs : Fin k → U) (target : Fin g) :
    programEvalReplace p I xs target (p.eval I xs target) = p.eval I xs := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [programEvalReplace]
    · simp only [programEvalReplace, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
      rw [ih target']
      funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

private theorem programEvalReplace_zero_eq_programZeroGate {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) :
    programEvalReplace p (polyInterp n m) (polyInputs n m) target 0 =
      (programZeroGate p target).eval (polyInterp n m) (polyInputs n m) := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        simp [programEvalReplace, programZeroGate, Line.eval, polyInterp]
    · simp only [programEvalReplace, programZeroGate, Fin.lastCases_castSucc]
      rw [ih target']
      funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

private theorem map_programEvalReplace {U₁ U₂ : Type*} {k g : ℕ}
    {I₁ : Interpretation (arithSignature ℝ≥0) U₁} {I₂ : Interpretation (arithSignature ℝ≥0) U₂}
    (p : Program (arithSignature ℝ≥0) k g) (h : Homomorphism I₁ I₂)
    (xs : Fin k → U₁) (target : Fin g) (val : U₁) :
    h.map ∘ programEvalReplace p I₁ xs target val =
      programEvalReplace p I₂ (h.map ∘ xs) target (h.map val) := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [programEvalReplace]
      · simp only [Function.comp_apply, programEvalReplace, Fin.lastCases_last,
          Fin.lastCases_castSucc]
        exact congrFun (q.map_eval h xs) j'
    · simp only [programEvalReplace, Fin.lastCases_castSucc]
      funext j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Function.comp_apply, Fin.lastCases_last]
        rw [Line.map_eval, ih target']
      · simp only [Function.comp_apply, Fin.lastCases_castSucc]
        exact congrFun (ih target') j'

private theorem map_programTraceReplace {U₁ U₂ : Type*} {k g : ℕ}
    {I₁ : Interpretation (arithSignature ℝ≥0) U₁} {I₂ : Interpretation (arithSignature ℝ≥0) U₂}
    (p : Program (arithSignature ℝ≥0) k g) (h : Homomorphism I₁ I₂)
    (xs : Fin k → U₁) (target : Fin g) (val : U₁) (w : Wire k g) :
    h.map (programTraceReplace p I₁ xs target val w) =
      programTraceReplace p I₂ (h.map ∘ xs) target (h.map val) w := by
  cases w with
  | input i => rfl
  | gate j => exact congrFun (map_programEvalReplace p h xs target val) j

private noncomputable def eval_univar_hom {n m : ℕ} (v : PolyR n m) :
    Homomorphism (univarInterp n m) (polyInterp n m) where
  map := Polynomial.eval v
  homomorphic op args := by
    cases op with
    | add => simp [univarInterp, polyInterp]
    | mul => simp [univarInterp, polyInterp]
    | const r => simp [univarInterp, polyInterp]

private theorem isMonotonePoly_programEval {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (j : Fin g) :
    IsMonotonePoly (p.eval (polyInterp n m) (polyInputs n m) j) := by
  induction p with
  | empty => exact Fin.elim0 j
  | gate q line ih =>
    have htr : ∀ w, IsMonotonePoly (q.trace (polyInterp n m) (polyInputs n m) w) := fun w ↦ by
      cases w with
      | input k => exact isMonotonePoly_X _
      | gate j' => exact ih j'
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [Program.eval_gate_last, Line.eval]
      rcases line with ⟨op, wires⟩
      cases op with
      | add => simpa [polyInterp, Program.trace] using (htr (wires 0)).add (htr (wires 1))
      | mul => simpa [polyInterp, Program.trace] using (htr (wires 0)).mul (htr (wires 1))
      | const r => simpa [polyInterp] using isMonotonePoly_C (σ := Fin n × Fin m) r.coe_nonneg
    · rw [Program.eval_gate_castSucc]
      exact ih j'

private theorem isMonotonePoly_programTrace {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (w : Wire (n * m) g) :
    IsMonotonePoly (p.trace (polyInterp n m) (polyInputs n m) w) := by
  cases w with
  | input k => exact isMonotonePoly_X _
  | gate j => exact isMonotonePoly_programEval p j

private theorem isMonotonePoly_programEvalReplace {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) {val : PolyR n m}
    (hval : IsMonotonePoly val) (j : Fin g) :
    IsMonotonePoly (programEvalReplace p (polyInterp n m) (polyInputs n m) target val j) := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · simp only [programEvalReplace, Fin.lastCases_last]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hval
      · simpa using isMonotonePoly_programEval q j'
    · simp only [programEvalReplace, Fin.lastCases_castSucc]
      have htr : ∀ w, IsMonotonePoly
          (programTraceReplace q (polyInterp n m) (polyInputs n m) target' val w) := fun w ↦ by
        cases w with
        | input k => exact isMonotonePoly_X _
        | gate j' => exact ih target' j'
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.lastCases_last, Line.eval]
        rcases line with ⟨op, wires⟩
        cases op with
        | add => simpa [polyInterp, programTraceReplace] using (htr (wires 0)).add (htr (wires 1))
        | mul => simpa [polyInterp, programTraceReplace] using (htr (wires 0)).mul (htr (wires 1))
        | const r => simpa [polyInterp] using isMonotonePoly_C (σ := Fin n × Fin m) r.coe_nonneg
      · simpa using ih target' j'

private theorem isMonotonePoly_coeff_univar_eval {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) (j : Fin g) (k : ℕ) :
    IsMonotonePoly
      ((programEvalReplace p (univarInterp n m) (univarInputs n m) target Polynomial.X j).coeff
        k) := by
  have hC : ∀ (q : PolyR n m), IsMonotonePoly q →
      ∀ t, IsMonotonePoly ((Polynomial.C q).coeff t) := fun q hq t ↦ by
    rw [Polynomial.coeff_C]
    split_ifs
    · exact hq
    · exact isMonotonePoly_zero
  have hX : ∀ t, IsMonotonePoly ((Polynomial.X : Polynomial (PolyR n m)).coeff t) := fun t ↦ by
    rw [Polynomial.coeff_X]
    split_ifs
    · simpa using isMonotonePoly_C (σ := Fin n × Fin m) zero_le_one
    · exact isMonotonePoly_zero
  have hadd : ∀ P Q : Polynomial (PolyR n m), (∀ t, IsMonotonePoly (P.coeff t)) →
      (∀ t, IsMonotonePoly (Q.coeff t)) → ∀ t, IsMonotonePoly ((P + Q).coeff t) :=
    fun P Q hP hQ t ↦ by rw [Polynomial.coeff_add]; exact (hP t).add (hQ t)
  have hmul : ∀ P Q : Polynomial (PolyR n m), (∀ t, IsMonotonePoly (P.coeff t)) →
      (∀ t, IsMonotonePoly (Q.coeff t)) → ∀ t, IsMonotonePoly ((P * Q).coeff t) :=
    fun P Q hP hQ t ↦ by
      rw [Polynomial.coeff_mul]
      exact IsMonotonePoly.sum _ fun x _ ↦ (hP x.1).mul (hQ x.2)
  have hqeval : ∀ {g' : ℕ} (q : Program (arithSignature ℝ≥0) (n * m) g') (j' : Fin g') (t : ℕ),
      IsMonotonePoly ((q.eval (univarInterp n m) (univarInputs n m) j').coeff t) := by
    intro g' q
    induction q with
    | empty => intro j'; exact Fin.elim0 j'
    | gate q' line' ih' =>
      intro j' t
      have htr : ∀ w t', IsMonotonePoly
          ((q'.trace (univarInterp n m) (univarInputs n m) w).coeff t') := fun w t' ↦ by
        cases w with
        | input i => exact hC _ (isMonotonePoly_X _) t'
        | gate a => exact ih' a t'
      refine Fin.lastCases ?_ (fun a ↦ ?_) j'
      · rw [Program.eval_gate_last, Line.eval]
        rcases line' with ⟨op', wires'⟩
        cases op' with
        | add =>
          simpa [univarInterp, Program.trace] using hadd _ _ (htr (wires' 0)) (htr (wires' 1)) t
        | mul =>
          simpa [univarInterp, Program.trace] using hmul _ _ (htr (wires' 0)) (htr (wires' 1)) t
        | const r => simpa [univarInterp] using hC _ (isMonotonePoly_C r.coe_nonneg) t
      · rw [Program.eval_gate_castSucc]; exact ih' a t
  induction p generalizing k with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · simp only [programEvalReplace, Fin.lastCases_last]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hX k
      · simpa using hqeval q j' k
    · simp only [programEvalReplace, Fin.lastCases_castSucc]
      have htr : ∀ w t, IsMonotonePoly
          ((programTraceReplace q (univarInterp n m) (univarInputs n m) target'
            Polynomial.X w).coeff t) := fun w t ↦ by
        cases w with
        | input i => exact hC _ (isMonotonePoly_X _) t
        | gate a => exact ih target' a t
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.lastCases_last, Line.eval]
        rcases line with ⟨op, wires⟩
        cases op with
        | add =>
          simpa [univarInterp, programTraceReplace] using
            hadd _ _ (htr (wires 0)) (htr (wires 1)) k
        | mul =>
          simpa [univarInterp, programTraceReplace] using
            hmul _ _ (htr (wires 0)) (htr (wires 1)) k
        | const r => simpa [univarInterp] using hC _ (isMonotonePoly_C r.coe_nonneg) k
      · simpa using ih target' j' k

private theorem isMonotonePoly_coeff_univar_trace {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) (w : Wire (n * m) g) (k : ℕ) :
    IsMonotonePoly
      ((programTraceReplace p (univarInterp n m) (univarInputs n m) target Polynomial.X w).coeff
        k) := by
  cases w with
  | input i =>
    rw [programTraceReplace, Wire.elim_input, univarInputs, Polynomial.coeff_C]
    split_ifs
    · exact isMonotonePoly_X _
    · exact isMonotonePoly_zero
  | gate j => exact isMonotonePoly_coeff_univar_eval p target j k

private theorem polyLe_line_eval {n m g : ℕ} (line : Line (arithSignature ℝ≥0) (n * m) g)
    {g₁ g₂ : Fin g → PolyR n m} (hg₁ : ∀ j, IsMonotonePoly (g₁ j))
    (hle : ∀ j, PolyLe (g₁ j) (g₂ j)) :
    PolyLe (line.eval (polyInterp n m) (polyInputs n m) g₁)
      (line.eval (polyInterp n m) (polyInputs n m) g₂) := by
  have htr_m : ∀ w, IsMonotonePoly (Wire.elim (polyInputs n m) g₁ w) := fun w ↦ by
    cases w with
    | input i => exact isMonotonePoly_X _
    | gate j => exact hg₁ j
  have htr_le : ∀ w, PolyLe (Wire.elim (polyInputs n m) g₁ w)
      (Wire.elim (polyInputs n m) g₂ w) := fun w ↦ by
    cases w with
    | input i => exact PolyLe.refl _
    | gate j => exact hle j
  rw [Line.eval, Line.eval]
  rcases line with ⟨op, wires⟩
  cases op with
  | add => simpa [polyInterp] using (htr_le (wires 0)).add (htr_le (wires 1))
  | mul => simpa [polyInterp] using
      (htr_le (wires 0)).mul (htr_m (wires 0)) (htr_m (wires 1)) (htr_le (wires 1))
  | const r => simpa [polyInterp] using PolyLe.refl _

private theorem polyLe_programEvalReplace_mono {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) {v₁ v₂ : PolyR n m}
    (hv₁ : IsMonotonePoly v₁) (hle : PolyLe v₁ v₂) (j : Fin g) :
    PolyLe (programEvalReplace p (polyInterp n m) (polyInputs n m) target v₁ j)
      (programEvalReplace p (polyInterp n m) (polyInputs n m) target v₂ j) := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · simp only [programEvalReplace, Fin.lastCases_last]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hle
      · simpa using PolyLe.refl _
    · simp only [programEvalReplace, Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa only [Fin.lastCases_last] using
          polyLe_line_eval line (isMonotonePoly_programEvalReplace q target' hv₁) (ih target')
      · simpa using ih target' j'

private theorem polyLe_programEvalReplace_lt {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) {u v : Fin g} (huv : u.val < v.val)
    {val_u val_v : PolyR n m} (hvu : IsMonotonePoly val_u)
    (hu_le : PolyLe val_u (p.eval (polyInterp n m) (polyInputs n m) u))
    (hv_le : PolyLe (programEvalReplace p (polyInterp n m) (polyInputs n m) u val_u v) val_v)
    (j : Fin g) :
    PolyLe (programEvalReplace p (polyInterp n m) (polyInputs n m) u val_u j)
      (programEvalReplace p (polyInterp n m) (polyInputs n m) v val_v j) := by
  induction p with
  | empty => exact Fin.elim0 u
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun v' ↦ ?_) v huv hv_le
    · intro huv hv_le
      obtain ⟨u', rfl⟩ : ∃ u' : Fin _, u = u'.castSucc :=
        ⟨⟨u.val, by simpa using huv⟩, Fin.ext rfl⟩
      simp only [programEvalReplace, Fin.lastCases_castSucc, Fin.lastCases_last] at hv_le ⊢
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hv_le
      · simp only [Fin.lastCases_castSucc]
        have hu' : PolyLe val_u (q.eval (polyInterp n m) (polyInputs n m) u') := by
          simpa using hu_le
        simpa [programEvalReplace_self] using
          polyLe_programEvalReplace_mono q u' hvu hu' j'
    · intro huv hv_le
      obtain ⟨u', rfl⟩ : ∃ u' : Fin _, u = u'.castSucc :=
        ⟨⟨u.val, lt_trans huv v'.isLt⟩, Fin.ext rfl⟩
      have huv' : u'.val < v'.val := huv
      have hu' : PolyLe val_u (q.eval (polyInterp n m) (polyInputs n m) u') := by
        simpa using hu_le
      have hv' : PolyLe (programEvalReplace q (polyInterp n m) (polyInputs n m) u' val_u v')
          val_v := by
        simpa [programEvalReplace] using hv_le
      simp only [programEvalReplace, Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa only [Fin.lastCases_last] using
          polyLe_line_eval line (isMonotonePoly_programEvalReplace q u' hvu) (ih huv' hu' hv')
      · simpa using ih huv' hu' hv' j'

private theorem polyLe_programTraceReplace_lt {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) {u v : Fin g} (huv : u.val < v.val)
    {val_u val_v : PolyR n m} (hvu : IsMonotonePoly val_u)
    (hu_le : PolyLe val_u (p.eval (polyInterp n m) (polyInputs n m) u))
    (hv_le : PolyLe (programEvalReplace p (polyInterp n m) (polyInputs n m) u val_u v) val_v)
    (w : Wire (n * m) g) :
    PolyLe (programTraceReplace p (polyInterp n m) (polyInputs n m) u val_u w)
      (programTraceReplace p (polyInterp n m) (polyInputs n m) v val_v w) := by
  cases w with
  | input i => exact PolyLe.refl _
  | gate j => exact polyLe_programEvalReplace_lt p huv hvu hu_le hv_le j

private theorem eval_univar_self {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) (w : Wire (n * m) g) :
    (programTraceReplace p (univarInterp n m) (univarInputs n m) target Polynomial.X w).eval
      (p.eval (polyInterp n m) (polyInputs n m) target) =
      p.trace (polyInterp n m) (polyInputs n m) w := by
  have h := map_programTraceReplace p (eval_univar_hom (p.eval (polyInterp n m) (polyInputs n m)
    target)) (univarInputs n m) target Polynomial.X w
  have hinp : (eval_univar_hom (p.eval (polyInterp n m) (polyInputs n m) target)).map ∘
      univarInputs n m = polyInputs n m := by
    funext i; simp [eval_univar_hom, univarInputs]
  have hX : (eval_univar_hom (p.eval (polyInterp n m) (polyInputs n m) target)).map Polynomial.X =
      p.eval (polyInterp n m) (polyInputs n m) target := by
    simp [eval_univar_hom]
  rw [hinp, hX] at h
  refine h.trans ?_
  cases w with
  | input i => rfl
  | gate j => exact congrFun (programEvalReplace_self p (polyInterp n m) (polyInputs n m) target) j

private theorem eval_univar_zero {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) (w : Wire (n * m) g) :
    (programTraceReplace p (univarInterp n m) (univarInputs n m) target Polynomial.X w).eval 0 =
      programTraceReplace p (polyInterp n m) (polyInputs n m) target 0 w := by
  have h := map_programTraceReplace p (eval_univar_hom (0 : PolyR n m))
    (univarInputs n m) target Polynomial.X w
  have hinp : (eval_univar_hom (0 : PolyR n m)).map ∘ univarInputs n m = polyInputs n m := by
    funext i; simp [eval_univar_hom, univarInputs]
  have hX : (eval_univar_hom (0 : PolyR n m)).map Polynomial.X = 0 := by
    simp [eval_univar_hom]
  rw [hinp, hX] at h
  exact h

private theorem eval_univar_any {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) (w : Wire (n * m) g)
    (v : PolyR n m) :
    (programTraceReplace p (univarInterp n m) (univarInputs n m) target Polynomial.X w).eval v =
      programTraceReplace p (polyInterp n m) (polyInputs n m) target v w := by
  have h := map_programTraceReplace p (eval_univar_hom v)
    (univarInputs n m) target Polynomial.X w
  have hinp : (eval_univar_hom v).map ∘ univarInputs n m = polyInputs n m := by
    funext i; simp [eval_univar_hom, univarInputs]
  have hX : (eval_univar_hom v).map Polynomial.X = v := by
    simp [eval_univar_hom]
  rw [hinp, hX] at h
  exact h

private theorem programTraceReplace_self_gate {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (target : Fin g) (v : PolyR n m) :
    programEvalReplace p (polyInterp n m) (polyInputs n m) target v target = v := by
  induction p with
  | empty => exact Fin.elim0 target
  | gate q line ih =>
    refine Fin.lastCases ?_ (fun target' ↦ ?_) target
    · simp [programEvalReplace]
    · simp [programEvalReplace, ih target']

private theorem programEvalReplace_lines_eq {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) {u v : Fin g} (huv : u ≠ v) (val : PolyR n m) :
    (p.lines v).eval (polyInterp n m) (polyInputs n m)
        (programEvalReplace p (polyInterp n m) (polyInputs n m) u val) =
      programEvalReplace p (polyInterp n m) (polyInputs n m) u val v := by
  induction p with
  | empty => exact Fin.elim0 u
  | gate q line ih =>
    have evalWidened : ∀ {k' : ℕ} (oldLine : Line (arithSignature ℝ≥0) (n * m) k')
        (newVal : PolyR n m) (prior : Fin k' → PolyR n m),
        (oldLine.mapWires Wire.Renaming.castSucc).eval (polyInterp n m) (polyInputs n m)
            (Fin.lastCases newVal prior) =
          oldLine.eval (polyInterp n m) (polyInputs n m) prior := by
      intro k' oldLine newVal prior
      apply Line.eval_mapWires
      intro w
      cases w <;> simp [Wire.Renaming.castSucc]
    refine Fin.lastCases ?_ (fun u' ↦ ?_) u huv
    · intro huv
      obtain ⟨v', rfl⟩ : ∃ v' : Fin _, v = v'.castSucc := by
        refine Fin.lastCases (fun h ↦ absurd rfl h) (fun v' _ ↦ ⟨v', rfl⟩) v huv.symm
      simp only [Program.lines_gate_castSucc, programEvalReplace, Fin.lastCases_last,
        Fin.lastCases_castSucc]
      rw [evalWidened]
      exact q.lines_eval (polyInterp n m) (polyInputs n m) v'
    · intro huv
      refine Fin.lastCases ?_ (fun v' ↦ ?_) v huv
      · intro _
        simp only [Program.lines_gate_last, programEvalReplace, Fin.lastCases_castSucc,
          Fin.lastCases_last]
        exact evalWidened line _ _
      · intro huv'
        have hne : u' ≠ v' := fun h ↦ huv' (congrArg Fin.castSucc h)
        simp only [Program.lines_gate_castSucc, programEvalReplace, Fin.lastCases_castSucc]
        rw [evalWidened]
        exact ih hne

private theorem wire_lt_of_mem_lines {n m g : ℕ} (p : Program (arithSignature ℝ≥0) (n * m) g)
    (v : Fin g) (a : Fin ((arithSignature ℝ≥0).Arity (p.lines v).op)) (u : Fin g)
    (hu : (p.lines v).wires a = Wire.gate u) : u.val < v.val := by
  induction p with
  | empty => exact Fin.elim0 v
  | gate q line ih =>
    have hmem : ∀ {k : ℕ} {l₁ l₂ : Line (arithSignature ℝ≥0) (n * m) k} (hl : l₁ = l₂)
        (a : Fin ((arithSignature ℝ≥0).Arity l₁.op)),
        ∃ b : Fin ((arithSignature ℝ≥0).Arity l₂.op), l₂.wires b = l₁.wires a := by
      rintro k l₁ _ rfl a
      exact ⟨a, rfl⟩
    refine Fin.lastCases (fun a hu ↦ ?_) (fun v' a hu ↦ ?_) v a hu
    · obtain ⟨b, hb⟩ := hmem (Program.lines_gate_last q line) a
      rw [hu] at hb
      change Wire.Renaming.castSucc (line.wires b) = Wire.gate u at hb
      cases h : line.wires b with
      | input i => simp [h, Wire.Renaming.castSucc] at hb
      | gate u' =>
        simp only [h, Wire.Renaming.castSucc_apply, Wire.castSucc_gate, Wire.gate.injEq] at hb
        subst hb
        exact u'.isLt
    · obtain ⟨b, hb⟩ := hmem (Program.lines_gate_castSucc q line v') a
      rw [hu] at hb
      change Wire.Renaming.castSucc ((q.lines v').wires b) = Wire.gate u at hb
      cases h : (q.lines v').wires b with
      | input i => simp [h, Wire.Renaming.castSucc] at hb
      | gate u' =>
        simp only [h, Wire.Renaming.castSucc_apply, Wire.castSucc_gate, Wire.gate.injEq] at hb
        subst hb
        exact ih v' b u' h

/-! ### 3. Zero-Mul-Gate Bound and Multiplication-Gate Peeling Step -/

private theorem totalDegree_le_one_of_mulCount_zero {n m g : ℕ}
    (p : Program (arithSignature ℝ≥0) (n * m) g) (h0 : programMulCount p = 0)
    (w : Wire (n * m) g) :
    (p.trace (polyInterp n m) (polyInputs n m) w).totalDegree ≤ 1 := by
  induction p with
  | empty =>
    cases w with
    | input i => simp [polyInputs]
    | gate j => exact Fin.elim0 j
  | gate q line ih =>
    simp only [programMulCount, Nat.add_eq_zero_iff] at h0
    induction w using Wire.lastCases with
    | last =>
      change ((q.gate line).eval (polyInterp n m) (polyInputs n m) (Fin.last _)).totalDegree ≤ 1
      rw [Program.eval_gate_last, Line.eval]
      rcases line with ⟨op, wires⟩
      cases op with
      | add =>
        simp only [polyInterp, arithInterpretationWith_add, Function.comp_apply]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le (ih h0.1 _) (ih h0.1 _))
      | mul => simp [ArithOp.mulCost] at h0
      | const r => simp [polyInterp]
    | castSucc w =>
      rw [Program.trace_gate_castSucc]
      exact ih h0.1 w

private theorem poly_eq_zero_of_mulCount_zero {n m : ℕ} (hn : 2 < n) (c : MonotoneCircuit n m)
    (h0 : programMulCount c.program = 0)
    (hsm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ
      (monotoneCircuitPoly c)) : monotoneCircuitPoly c = 0 := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hne)
  have hdeg_le : e.sum (fun _ k ↦ k) ≤ 1 := by
    have h1 : (monotoneCircuitPoly c).totalDegree ≤ 1 := by
      rw [monotoneCircuitPoly_eq_trace]
      exact totalDegree_le_one_of_mulCount_zero c.program h0 (c.outputs 0)
    exact (Finset.le_sup (f := fun s : (Fin n × Fin m) →₀ ℕ ↦ s.sum fun _ k ↦ k) he).trans h1
  have hbd : ∀ i : Fin n, blockDeg e i = 1 := fun i ↦ by
    simpa using isSetMultilinear_iff_blockDeg.mp hsm e he i
  have hsum_e : e.sum (fun _ k ↦ k) = n := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have : ∀ i : Fin n, ∑ j : Fin m, e (i, j) = 1 := hbd
    simp [this]
  omega

/-- Key peeling lemma: a nonempty monotone set-multilinear polynomial computed by a monotone
circuit `c` on `n > 2` blocks splits as `p = p₀ + a * b` where `p₀` is computed with strictly
fewer multiplication gates and `a, b` are monotone set-multilinear on complementary
nearly-balanced block sets. -/
private theorem peel_monotone_circuit {n m : ℕ} (hn : 2 < n) (c : MonotoneCircuit n m)
    (hsm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ
      (monotoneCircuitPoly c))
    (hne : monotoneCircuitPoly c ≠ 0) :
    ∃ (c₀ : MonotoneCircuit n m) (S : Finset (Fin n)) (a b : PolyR n m),
      c₀.size = c.size ∧
      programMulCount c₀.program < programMulCount c.program ∧
      IsMonotonePoly a ∧ IsMonotonePoly b ∧
      IsNearlyBalanced n S ∧
      MvPolynomial.IsSetMultilinear Prod.fst S a ∧
      MvPolynomial.IsSetMultilinear Prod.fst Sᶜ b ∧
      monotoneCircuitPoly c = monotoneCircuitPoly c₀ + a * b := by
  classical
  set p := c.program
  set wout := c.outputs 0
  set f := monotoneCircuitPoly c
  have hf_eq : f = p.trace (polyInterp n m) (polyInputs n m) wout :=
    monotoneCircuitPoly_eq_trace c
  -- Active predicate on gates: nonzero and setting the gate to 0 changes the output.
  let Active (v : Fin c.size) : Prop :=
    p.eval (polyInterp n m) (polyInputs n m) v ≠ 0 ∧
      programTraceReplace p (polyInterp n m) (polyInputs n m) v 0 wout ≠ f
  -- For any active gate `v`, the univariate polynomial `P_v` has some positive-degree term.
  have hP_pos : ∀ v, Active v →
      ∃ k ≥ 1,
        (programTraceReplace p (univarInterp n m) (univarInputs n m) v Polynomial.X wout).coeff
          k ≠ 0 := by
    intro v ⟨_, hchg⟩
    set P := programTraceReplace p (univarInterp n m) (univarInputs n m) v Polynomial.X wout
    by_contra! hzero
    have hP_eq : P = Polynomial.C (P.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp [hzero (k + 1) (Nat.succ_pos k)]
    have hev0 : P.eval 0 = P.coeff 0 := by
      conv_lhs => rw [hP_eq]
      exact Polynomial.eval_C
    have hevf : P.eval (p.eval (polyInterp n m) (polyInputs n m) v) = P.coeff 0 := by
      conv_lhs => rw [hP_eq]
      exact Polynomial.eval_C
    rw [eval_univar_zero] at hev0
    rw [eval_univar_self] at hevf
    exact hchg (hev0.trans (hevf.symm.trans hf_eq.symm))
  -- For any active gate `v`, `f_v` is set-multilinear on a unique block set `S(v)`.
  have hactive_sm : ∀ v, Active v →
      ∃ S : Finset (Fin n),
        MvPolynomial.IsSetMultilinear Prod.fst S
          (p.eval (polyInterp n m) (polyInputs n m) v) := by
    intro v hv
    obtain ⟨k, hk1, hck⟩ := hP_pos v hv
    set P := programTraceReplace p (univarInterp n m) (univarInputs n m) v Polynomial.X wout
    set fv := p.eval (polyInterp n m) (polyInputs n m) v
    have hck_supp : (P.coeff k).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hck)
    obtain ⟨ec, hec⟩ := hck_supp
    have hfv_supp : fv.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hv.1)
    obtain ⟨e₀, he₀⟩ := hfv_supp
    have hterm_le : PolyLe (P.coeff k * fv ^ k) f := by
      have hev : f = ∑ t ∈ P.support, P.coeff t * fv ^ t := by
        have := eval_univar_self p v wout
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at this
        exact hf_eq.trans this.symm
      rw [hev]
      refine polyLe_of_forall fun e ↦ ?_
      rw [MvPolynomial.coeff_sum]
      exact Finset.single_le_sum (f := fun t ↦ (P.coeff t * fv ^ t).coeff e)
        (fun t _ ↦ ((isMonotonePoly_coeff_univar_trace p v wout t).mul
          ((isMonotonePoly_programEval p v).pow t)).coeff_nonneg e)
        (Polynomial.mem_support_iff.mpr hck)
    have hmem_f : ∀ e ∈ fv.support, ec + k • e ∈ f.support := by
      intro e he
      have h1 : ec + k • e ∈ (P.coeff k * fv ^ k).support :=
        add_mem_support_mul_of_monotone (isMonotonePoly_coeff_univar_trace p v wout k)
          ((isMonotonePoly_programEval p v).pow k) hec
          (exists_pow_support_mem (isMonotonePoly_programEval p v) he k)
      exact support_subset_of_polyLe
        ((isMonotonePoly_coeff_univar_trace p v wout k).mul
          ((isMonotonePoly_programEval p v).pow k)) hterm_le h1
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ blockDeg e₀ i = 1
    refine ⟨S, isSetMultilinear_iff_blockDeg.mpr fun e he i ↦ ?_⟩
    have h1 := isSetMultilinear_iff_blockDeg.mp hsm (ec + k • e) (hmem_f e he) i
    have h0 := isSetMultilinear_iff_blockDeg.mp hsm (ec + k • e₀) (hmem_f e₀ he₀) i
    simp only [Finset.mem_univ, ↓reduceIte, blockDeg_add, blockDeg_nsmul] at h1 h0
    have heq : blockDeg e i = blockDeg e₀ i := by
      have : k * blockDeg e i = k * blockDeg e₀ i := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hle1 : blockDeg e₀ i ≤ 1 := by nlinarith
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have : blockDeg e₀ i = 1 := (Finset.mem_filter.mp hi).2
      omega
    · rw [ite_eq_right hi]
      have : blockDeg e₀ i ≠ 1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      omega
  -- Helper: unique block set of a nonzero set-multilinear polynomial.
  have hS_unique : ∀ {S₁ S₂ : Finset (Fin n)} {q : PolyR n m}, q ≠ 0 →
      MvPolynomial.IsSetMultilinear Prod.fst S₁ q →
      MvPolynomial.IsSetMultilinear Prod.fst S₂ q → S₁ = S₂ := by
    intro S₁ S₂ q hq h1 h2
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hq)
    ext i
    have b1 := isSetMultilinear_iff_blockDeg.mp h1 e he i
    have b2 := isSetMultilinear_iff_blockDeg.mp h2 e he i
    by_cases hi1 : i ∈ S₁ <;> by_cases hi2 : i ∈ S₂ <;> simp [hi1, hi2] at b1 b2 ⊢ <;> omega
  -- The output wire cannot be an input wire (degree 1 < n).
  have hwout_gate : ∃ vout : Fin c.size, wout = Wire.gate vout := by
    cases hw : wout with
    | gate vout => exact ⟨vout, rfl⟩
    | input k =>
      exfalso
      have hf_X : f = MvPolynomial.X (finProdFinEquiv.symm k) := by
        simp [hf_eq, hw, polyInputs]
      have hdeg1 : f.totalDegree ≤ 1 := by
        rw [hf_X]; exact (MvPolynomial.totalDegree_X _).le
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hne)
      have hle := (Finset.le_sup (f := fun s : (Fin n × Fin m) →₀ ℕ ↦ s.sum fun _ r ↦ r) he).trans
        hdeg1
      have hsum_e : e.sum (fun _ r ↦ r) = n := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
        have : ∀ i : Fin n, ∑ j : Fin m, e (i, j) = 1 := fun i ↦ by
          simpa [blockDeg] using isSetMultilinear_iff_blockDeg.mp hsm e he i
        simp [this]
      omega
  obtain ⟨vout, hvout⟩ := hwout_gate
  -- The output gate is active and has block set `Finset.univ` of size `n` with `3 * n > n`.
  have hvout_active : Active vout := by
    refine ⟨by simpa [hf_eq, hvout] using hne, ?_⟩
    rw [hvout, programTraceReplace, Wire.elim_gate, programTraceReplace_self_gate]
    exact hne.symm
  -- Find the set of active gates whose block set has cardinality > n / 3 (i.e. `3 * |S| > n`).
  let Heavy (v : Fin c.size) : Prop :=
    Active v ∧ ∃ S : Finset (Fin n),
      MvPolynomial.IsSetMultilinear Prod.fst S (p.eval (polyInterp n m) (polyInputs n m) v) ∧
      n < 3 * S.card
  have hvout_heavy : Heavy vout := by
    refine ⟨hvout_active, Finset.univ, ?_, by simp; omega⟩
    simpa [hf_eq, hvout] using hsm
  -- Pick the minimal heavy gate `v` in topological order!
  have hex_nat : ∃ idx : ℕ, ∃ h : idx < c.size, Heavy ⟨idx, h⟩ :=
    ⟨vout.val, vout.isLt, hvout_heavy⟩
  let vmin_nat := Nat.find hex_nat
  have hvmin_spec := Nat.find_spec hex_nat
  obtain ⟨hvmin_lt, hvmin_heavy⟩ := hvmin_spec
  let v : Fin c.size := ⟨vmin_nat, hvmin_lt⟩
  have hv_min : ∀ u : Fin c.size, u.val < v.val → ¬ Heavy u := fun u hu hHu ↦
    Nat.find_min hex_nat hu ⟨u.isLt, hHu⟩
  obtain ⟨hv_active, Sv, hSv_sm, hSv_gt⟩ := hvmin_heavy
  -- Show `v` must be a `.mul` gate and bound `3 * Sv.card ≤ 2 * n`.
  -- Helper: if `w` is an input then `S.card = 1`; if `w = .gate u` with `u < v` and `Active u`,
  -- then `3 * S.card ≤ n`.
  have hwire_deg : ∀ (w : Wire (n * m) c.size) (Sw : Finset (Fin n)),
      p.trace (polyInterp n m) (polyInputs n m) w ≠ 0 →
      MvPolynomial.IsSetMultilinear Prod.fst Sw (p.trace (polyInterp n m) (polyInputs n m) w) →
      (∀ u : Fin c.size, w = Wire.gate u → u.val < v.val ∧ Active u) →
      3 * Sw.card ≤ n := by
    intro w Sw hw0 hSw hgate
    cases w with
    | input k =>
      have h1 : MvPolynomial.IsSetMultilinear Prod.fst {(finProdFinEquiv.symm k).1}
          (p.trace (polyInterp n m) (polyInputs n m) (Wire.input k)) :=
        MvPolynomial.isSetMultilinear_X Prod.fst (finProdFinEquiv.symm k)
      have heq := hS_unique hw0 hSw h1
      rw [heq, Finset.card_singleton]
      omega
    | gate u =>
      obtain ⟨hult, hu_act⟩ := hgate u rfl
      by_contra! hgt
      exact hv_min u hult ⟨hu_act, Sw, hSw, hgt⟩
  -- Strictly lowering `v` strictly lowers the circuit output.
  have hstrict_v : ∀ {q : PolyR n m}, IsMonotonePoly q →
      PolyLe q (p.eval (polyInterp n m) (polyInputs n m) v) →
      q ≠ p.eval (polyInterp n m) (polyInputs n m) v →
      programTraceReplace p (polyInterp n m) (polyInputs n m) v q wout ≠ f := by
    intro q hq hq_le hq_ne heq
    obtain ⟨k, hk1, hck⟩ := hP_pos v hv_active
    set P := programTraceReplace p (univarInterp n m) (univarInputs n m) v Polynomial.X wout
    set fv := p.eval (polyInterp n m) (polyInputs n m) v
    have hdiff_ne : ∃ e, q.coeff e < fv.coeff e := by
      by_contra! hge
      exact hq_ne (PolyLe.antisymm hq_le (polyLe_of_forall hge))
    obtain ⟨e₀, he₀⟩ := hdiff_ne
    have hsub_mono : IsMonotonePoly (fv - q) := isMonotonePoly_of_forall fun e ↦ by
      rw [coeff_sub_eq]; linarith [hq_le.coeff_le e]
    have hsub_supp : e₀ ∈ (fv - q).support := by
      rw [MvPolynomial.mem_support_iff, coeff_sub_eq]; linarith
    have hpow_le : ∀ t : ℕ, PolyLe (q ^ t) (fv ^ t) := fun t ↦ by
      induction t with
      | zero => simpa using PolyLe.refl _
      | succ t iht => rw [pow_succ, pow_succ]; exact iht.mul (hq.pow t) hq hq_le
    -- Look at `fv = q + (fv - q)` so `fv^k ≥ q^k + (fv - q)^k`.
    have hbin_gen : ∀ (d : PolyR n m), IsMonotonePoly d →
        ∀ t : ℕ, 1 ≤ t → PolyLe (q ^ t + d ^ t) ((q + d) ^ t) := by
      intro d hd t ht
      induction t with
      | zero => omega
      | succ t iht =>
        cases t with
        | zero => simp [PolyLe.refl]
        | succ t =>
          have ih' := iht (Nat.succ_pos t)
          have h1 : PolyLe ((q ^ (t + 1) + d ^ (t + 1)) * (q + d))
              ((q + d) ^ (t + 1) * (q + d)) :=
            ih'.mul ((hq.pow _).add (hd.pow _)) (hq.add hd) (PolyLe.refl _)
          have h2 : PolyLe (q ^ (t + 2) + d ^ (t + 2))
              ((q ^ (t + 1) + d ^ (t + 1)) * (q + d)) := by
            have hexp : (q ^ (t + 1) + d ^ (t + 1)) * (q + d) =
                (q ^ (t + 2) + d ^ (t + 2)) +
                (q ^ (t + 1) * d + d ^ (t + 1) * q) := by ring
            rw [hexp]
            exact polyLe_add_right
              (((hq.pow _).mul hd).add ((hd.pow _).mul hq))
          rw [pow_succ]
          exact h2.trans h1
    have hbin : ∀ t : ℕ, 1 ≤ t → PolyLe (q ^ t + (fv - q) ^ t) (fv ^ t) := fun t ht ↦ by
      simpa [add_sub_cancel] using hbin_gen (fv - q) hsub_mono t ht
    have hck_supp : (P.coeff k).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hck)
    obtain ⟨ec, hec⟩ := hck_supp
    have hpos_diff : 0 < (P.coeff k * (fv - q) ^ k).coeff (ec + k • e₀) := by
      have hm := add_mem_support_mul_of_monotone (isMonotonePoly_coeff_univar_trace p v wout k)
        (hsub_mono.pow k) hec (exists_pow_support_mem hsub_mono hsub_supp k)
      have hnn := ((isMonotonePoly_coeff_univar_trace p v wout k).mul
        (hsub_mono.pow k)).coeff_nonneg (ec + k • e₀)
      exact lt_of_le_of_ne hnn (Ne.symm (MvPolynomial.mem_support_iff.mp hm))
    have hle_sum : PolyLe (P.eval q + P.coeff k * (fv - q) ^ k) (P.eval fv) := by
      rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
      refine polyLe_of_forall fun e ↦ ?_
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
      have hk_mem : k ∈ P.support := Polynomial.mem_support_iff.mpr hck
      have hrest : ∀ t ∈ P.support, t ≠ k →
          (P.coeff t * q ^ t).coeff e ≤ (P.coeff t * fv ^ t).coeff e := fun t _ _ ↦
        ((PolyLe.refl (P.coeff t)).mul (isMonotonePoly_coeff_univar_trace p v wout t)
          (hq.pow t) (hpow_le t)).coeff_le e
      have htermk : (P.coeff k * q ^ k).coeff e + (P.coeff k * (fv - q) ^ k).coeff e ≤
          (P.coeff k * fv ^ k).coeff e := by
        have hadd' : (P.coeff k * q ^ k + P.coeff k * (fv - q) ^ k).coeff e =
            (P.coeff k * q ^ k).coeff e + (P.coeff k * (fv - q) ^ k).coeff e := by
          simp [AddMonoidAlgebra.coeff_add]
        rw [← hadd', ← mul_add]
        exact ((PolyLe.refl (P.coeff k)).mul (isMonotonePoly_coeff_univar_trace p v wout k)
          ((hq.pow k).add (hsub_mono.pow k)) (hbin k hk1)).coeff_le e
      rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem]
      have hsum_le := Finset.sum_le_sum fun t ht ↦ hrest t (Finset.mem_of_mem_erase ht)
        (Finset.ne_of_mem_erase ht)
      linarith
    have hev_f : P.eval fv = f := (eval_univar_self p v wout).trans hf_eq.symm
    have hev_q : P.eval q = f := (eval_univar_any p v wout q).trans heq
    have hcont := hle_sum.coeff_le (ec + k • e₀)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hev_q, hev_f] at hcont
    linarith
  -- Now inspect the operation of gate `v`!
  have hv_line_eval : (p.lines v).eval (polyInterp n m) (polyInputs n m)
      (p.eval (polyInterp n m) (polyInputs n m)) = p.eval (polyInterp n m) (polyInputs n m) v :=
    p.lines_eval (polyInterp n m) (polyInputs n m) v
  have hv_mul : (p.lines v).op = .mul ∧ 3 * Sv.card ≤ 2 * n := by
    rcases hline : p.lines v with ⟨op, wires⟩
    cases op with
    | add =>
      -- Case `.add`: impossible because an active summand contradicts minimality of `v`.
      exfalso
      let w0 := wires 0
      let w1 := wires 1
      have hadd_eq : p.eval (polyInterp n m) (polyInputs n m) v =
          p.trace (polyInterp n m) (polyInputs n m) w0 +
          p.trace (polyInterp n m) (polyInputs n m) w1 := by
        rw [← hv_line_eval, hline, Line.eval]
        rfl
      have hnz : p.trace (polyInterp n m) (polyInputs n m) w0 ≠ 0 ∨
          p.trace (polyInterp n m) (polyInputs n m) w1 ≠ 0 := by
        by_contra! h
        apply hv_active.1
        rw [hadd_eq, h.1, h.2, add_zero]
      have hlt_wire : ∀ (a : Fin 2) (u : Fin c.size), wires a = Wire.gate u → u.val < v.val := by
        intro a u hau
        have hpair : ∀ (l : Line (arithSignature ℝ≥0) (n * m) c.size),
            p.lines v = l → ∀ (b : Fin ((arithSignature ℝ≥0).Arity l.op)),
              l.wires b = Wire.gate u → u.val < v.val := by
          rintro l rfl b hb
          exact wire_lt_of_mem_lines p v b u hb
        exact hpair ⟨.add, wires⟩ hline a hau
      have hcontr : ∀ (a : Fin 2) (wa wb : Wire (n * m) c.size),
          wa = wires a →
          p.eval (polyInterp n m) (polyInputs n m) v =
            p.trace (polyInterp n m) (polyInputs n m) wa +
            p.trace (polyInterp n m) (polyInputs n m) wb →
          p.trace (polyInterp n m) (polyInputs n m) wa ≠ 0 → False := by
        intro a wa wb hwa heq hwa_ne
        have hwa_sm : MvPolynomial.IsSetMultilinear Prod.fst Sv
            (p.trace (polyInterp n m) (polyInputs n m) wa) :=
          isSetMultilinear_of_polyLe (isMonotonePoly_programTrace p wa)
            (by rw [heq]; exact polyLe_add_right (isMonotonePoly_programTrace p wb)) hSv_sm
        have hle_n : 3 * Sv.card ≤ n := by
          refine hwire_deg wa Sv hwa_ne hwa_sm fun u hu ↦ ?_
          have hult : u.val < v.val := hlt_wire a u (hwa.symm.trans hu)
          refine ⟨hult, by simpa [hu] using hwa_ne, ?_⟩
          have hv_le_wb : PolyLe
              (programEvalReplace p (polyInterp n m) (polyInputs n m) u 0 v)
              (p.trace (polyInterp n m) (polyInputs n m) wb) := by
            rw [← programEvalReplace_lines_eq p (Fin.ne_of_lt hult) 0, hline, Line.eval]
            have h0_le : PolyLe (0 : PolyR n m) (p.eval (polyInterp n m) (polyInputs n m) u) :=
              polyLe_zero_of_isMonotonePoly (isMonotonePoly_programEval p u)
            have hmono_tr : ∀ w, PolyLe
                (programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 w)
                (p.trace (polyInterp n m) (polyInputs n m) w) := fun w ↦ by
              cases w with
              | input i => exact PolyLe.refl _
              | gate j =>
                simpa [programTraceReplace, programEvalReplace_self] using
                  polyLe_programEvalReplace_mono p u isMonotonePoly_zero h0_le j
            have hua0 : programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 wa = 0 := by
              rw [hu, programTraceReplace, Wire.elim_gate, programTraceReplace_self_gate]
            change PolyLe
              (programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 (wires 0) +
               programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 (wires 1))
              (p.trace (polyInterp n m) (polyInputs n m) wb)
            rcases a with ⟨_ | _ | _, ha⟩
            · have hwa0 : wa = wires 0 := hwa
              have hwb_eq : p.trace (polyInterp n m) (polyInputs n m) wb =
                  p.trace (polyInterp n m) (polyInputs n m) (wires 1) := by
                have h1 := hadd_eq.symm.trans heq
                dsimp only [w0, w1] at h1
                rw [← hwa0] at h1
                exact (add_left_cancel h1).symm
              rw [← hwa0, hua0, zero_add, hwb_eq]
              exact hmono_tr _
            · have hwa1 : wa = wires 1 := hwa
              have hwb_eq : p.trace (polyInterp n m) (polyInputs n m) wb =
                  p.trace (polyInterp n m) (polyInputs n m) (wires 0) := by
                have h1 := hadd_eq.symm.trans heq
                dsimp only [w0, w1] at h1
                rw [← hwa1, add_comm (p.trace _ _ wa)] at h1
                exact (add_right_cancel h1).symm
              rw [← hwa1, hua0, add_zero, hwb_eq]
              exact hmono_tr _
            · omega
          have htr_le := polyLe_programTraceReplace_lt p hult isMonotonePoly_zero
            (polyLe_zero_of_isMonotonePoly (isMonotonePoly_programEval p u)) hv_le_wb wout
          intro heq_out
          have hwb_le_v : PolyLe (p.trace (polyInterp n m) (polyInputs n m) wb)
              (p.eval (polyInterp n m) (polyInputs n m) v) := by
            rw [heq]; exact polyLe_add_left (isMonotonePoly_programTrace p wa)
          have hwb_ne_v : p.trace (polyInterp n m) (polyInputs n m) wb ≠
              p.eval (polyInterp n m) (polyInputs n m) v := by
            intro h
            apply hwa_ne
            rw [h] at heq
            have h0 : p.trace (polyInterp n m) (polyInputs n m) wa +
                p.eval (polyInterp n m) (polyInputs n m) v =
                0 + p.eval (polyInterp n m) (polyInputs n m) v := by
              rw [zero_add]; exact heq.symm
            exact add_right_cancel h0
          have hout_le : PolyLe (programTraceReplace p (polyInterp n m) (polyInputs n m) v
              (p.trace (polyInterp n m) (polyInputs n m) wb) wout) f := by
            cases hw : wout with
            | input i =>
              rw [hf_eq, hw]
              exact PolyLe.refl _
            | gate j =>
              simpa [hf_eq, hw, programTraceReplace, programEvalReplace_self] using
                polyLe_programEvalReplace_mono p v (isMonotonePoly_programTrace p wb)
                  hwb_le_v j
          have h1 : PolyLe f (programTraceReplace p (polyInterp n m) (polyInputs n m) v
              (p.trace (polyInterp n m) (polyInputs n m) wb) wout) := heq_out ▸ htr_le
          exact hstrict_v (isMonotonePoly_programTrace p wb) hwb_le_v hwb_ne_v
            (PolyLe.antisymm hout_le h1)
        omega
      rcases hnz with h0 | h1
      · exact hcontr 0 w0 w1 rfl hadd_eq h0
      · exact hcontr 1 w1 w0 rfl (hadd_eq.trans (add_comm _ _)) h1
    | mul =>
      -- Case `.mul`: both inputs are nonzero, active if gates, and have degree ≤ n/3.
      refine ⟨rfl, ?_⟩
      let w0 := wires 0
      let w1 := wires 1
      have hmul_eq : p.eval (polyInterp n m) (polyInputs n m) v =
          p.trace (polyInterp n m) (polyInputs n m) w0 *
          p.trace (polyInterp n m) (polyInputs n m) w1 := by
        rw [← hv_line_eval, hline, Line.eval]
        rfl
      have hw0_ne : p.trace (polyInterp n m) (polyInputs n m) w0 ≠ 0 := by
        intro h; apply hv_active.1; rw [hmul_eq, h, zero_mul]
      have hw1_ne : p.trace (polyInterp n m) (polyInputs n m) w1 ≠ 0 := by
        intro h; apply hv_active.1; rw [hmul_eq, h, mul_zero]
      obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr
        (MvPolynomial.support_eq_empty.not.mpr hw0_ne)
      obtain ⟨e1, he1⟩ := Finset.nonempty_iff_ne_empty.mpr
        (MvPolynomial.support_eq_empty.not.mpr hw1_ne)
      let S0 : Finset (Fin n) := Finset.univ.filter fun i ↦ blockDeg e0 i = 1
      let S1 : Finset (Fin n) := Finset.univ.filter fun i ↦ blockDeg e1 i = 1
      have hmul_mem : ∀ {x y}, x ∈ (p.trace (polyInterp n m) (polyInputs n m) w0).support →
          y ∈ (p.trace (polyInterp n m) (polyInputs n m) w1).support →
          x + y ∈ (p.eval (polyInterp n m) (polyInputs n m) v).support := by
        intro x y hx hy
        rw [hmul_eq]
        exact add_mem_support_mul_of_monotone (isMonotonePoly_programTrace p w0)
          (isMonotonePoly_programTrace p w1) hx hy
      have hS0_sm : MvPolynomial.IsSetMultilinear Prod.fst S0
          (p.trace (polyInterp n m) (polyInputs n m) w0) := by
        refine isSetMultilinear_iff_blockDeg.mpr fun e he i ↦ ?_
        have hA := isSetMultilinear_iff_blockDeg.mp hSv_sm (e + e1) (hmul_mem he he1) i
        have hB := isSetMultilinear_iff_blockDeg.mp hSv_sm (e0 + e1) (hmul_mem he0 he1) i
        rw [blockDeg_add] at hA hB
        have heq : blockDeg e i = blockDeg e0 i := by omega
        have hle : blockDeg e0 i ≤ 1 := by split_ifs at hB <;> omega
        by_cases hi : i ∈ S0
        · rw [ite_eq_left hi]; have : blockDeg e0 i = 1 := (Finset.mem_filter.mp hi).2; omega
        · rw [ite_eq_right hi]
          have : blockDeg e0 i ≠ 1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          omega
      have hS1_sm : MvPolynomial.IsSetMultilinear Prod.fst S1
          (p.trace (polyInterp n m) (polyInputs n m) w1) := by
        refine isSetMultilinear_iff_blockDeg.mpr fun e he i ↦ ?_
        have hA := isSetMultilinear_iff_blockDeg.mp hSv_sm (e0 + e) (hmul_mem he0 he) i
        have hB := isSetMultilinear_iff_blockDeg.mp hSv_sm (e0 + e1) (hmul_mem he0 he1) i
        rw [blockDeg_add] at hA hB
        have heq : blockDeg e i = blockDeg e1 i := by omega
        have hle : blockDeg e1 i ≤ 1 := by split_ifs at hB <;> omega
        by_cases hi : i ∈ S1
        · rw [ite_eq_left hi]; have : blockDeg e1 i = 1 := (Finset.mem_filter.mp hi).2; omega
        · rw [ite_eq_right hi]
          have : blockDeg e1 i ≠ 1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          omega
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro i hi0 hi1
        have h0 : blockDeg e0 i = 1 := (Finset.mem_filter.mp hi0).2
        have h1 : blockDeg e1 i = 1 := (Finset.mem_filter.mp hi1).2
        have hB := isSetMultilinear_iff_blockDeg.mp hSv_sm (e0 + e1) (hmul_mem he0 he1) i
        rw [blockDeg_add, h0, h1] at hB
        by_cases hi : i ∈ Sv
        · rw [ite_eq_left hi] at hB; omega
        · rw [ite_eq_right hi] at hB; omega
      have hunion : Sv = S0 ∪ S1 := by
        have hprod_sm : MvPolynomial.IsSetMultilinear Prod.fst (S0 ∪ S1)
            (p.eval (polyInterp n m) (polyInputs n m) v) := by
          rw [hmul_eq]; exact hS0_sm.mul hS1_sm hdisj
        exact hS_unique hv_active.1 hSv_sm hprod_sm
      have hlt_wire : ∀ (a : Fin 2) (u : Fin c.size), wires a = Wire.gate u → u.val < v.val := by
        intro a u hau
        have hpair : ∀ (l : Line (arithSignature ℝ≥0) (n * m) c.size),
            p.lines v = l → ∀ (b : Fin ((arithSignature ℝ≥0).Arity l.op)),
              l.wires b = Wire.gate u → u.val < v.val := by
          rintro l rfl b hb
          exact wire_lt_of_mem_lines p v b u hb
        exact hpair ⟨.mul, wires⟩ hline a hau
      have hact_child : ∀ (a : Fin 2) (wa : Wire (n * m) c.size),
          wa = wires a →
          p.trace (polyInterp n m) (polyInputs n m) wa ≠ 0 →
          ∀ u : Fin c.size, wa = Wire.gate u → u.val < v.val ∧ Active u := by
        intro a wa hwa hwa_ne u hu
        have hult : u.val < v.val := hlt_wire a u (hwa.symm.trans hu)
        refine ⟨hult, by simpa [hu] using hwa_ne, ?_⟩
        have hv0 : programEvalReplace p (polyInterp n m) (polyInputs n m) u 0 v = 0 := by
          rw [← programEvalReplace_lines_eq p (Fin.ne_of_lt hult) 0, hline, Line.eval]
          have hua0 : programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 wa = 0 := by
            rw [hu, programTraceReplace, Wire.elim_gate, programTraceReplace_self_gate]
          change programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 (wires 0) *
            programTraceReplace p (polyInterp n m) (polyInputs n m) u 0 (wires 1) = 0
          rcases a with ⟨_ | _ | _, ha⟩
          · have hwa0 : wa = wires 0 := hwa
            rw [← hwa0, hua0, zero_mul]
          · have hwa1 : wa = wires 1 := hwa
            rw [← hwa1, hua0, mul_zero]
          · omega
        have hv0_le : PolyLe (programEvalReplace p (polyInterp n m) (polyInputs n m) u 0 v) 0 := by
          rw [hv0]; exact PolyLe.refl 0
        have htr_le := polyLe_programTraceReplace_lt p hult isMonotonePoly_zero
          (polyLe_zero_of_isMonotonePoly (isMonotonePoly_programEval p u)) hv0_le wout
        intro heq_out
        have h0_le :
            PolyLe (programTraceReplace p (polyInterp n m) (polyInputs n m) v 0 wout) f := by
          cases hw : wout with
          | input i =>
            rw [hf_eq, hw]
            exact PolyLe.refl _
          | gate j =>
            simpa [hf_eq, hw, programTraceReplace, programEvalReplace_self] using
              polyLe_programEvalReplace_mono p v isMonotonePoly_zero
                (polyLe_zero_of_isMonotonePoly (isMonotonePoly_programEval p v)) j
        have htr_le' :
            PolyLe f (programTraceReplace p (polyInterp n m) (polyInputs n m) v 0 wout) :=
          heq_out ▸ htr_le
        have hv_eq_f : programTraceReplace p (polyInterp n m) (polyInputs n m) v 0 wout = f :=
          PolyLe.antisymm h0_le htr_le'
        exact hv_active.2 hv_eq_f
      have hS0_le : 3 * S0.card ≤ n := hwire_deg w0 S0 hw0_ne hS0_sm (hact_child 0 w0 rfl hw0_ne)
      have hS1_le : 3 * S1.card ≤ n := hwire_deg w1 S1 hw1_ne hS1_sm (hact_child 1 w1 rfl hw1_ne)
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      omega
    | const r =>
      -- Case `.const r`: impossible since `Sv.card = 0`, contradicting `n < 3 * 0`.
      exfalso
      have hconst_sm : MvPolynomial.IsSetMultilinear Prod.fst ∅
          (p.eval (polyInterp n m) (polyInputs n m) v) := by
        rw [← hv_line_eval, hline, Line.eval]
        exact MvPolynomial.isSetMultilinear_C Prod.fst (r : ℝ)
      have heq := hS_unique hv_active.1 hSv_sm hconst_sm
      rw [heq, Finset.card_empty] at hSv_gt
      omega
  -- Now peel off gate `v` using the univariate polynomial `P_v`!
  set P := programTraceReplace p (univarInterp n m) (univarInputs n m) v Polynomial.X wout
  set a := p.eval (polyInterp n m) (polyInputs n m) v
  set b := P.coeff 1
  -- Show `P.coeff k = 0` for all `k ≥ 2` because `Sv` is nonempty!
  have hP_deg_le_one : ∀ k ≥ 2, P.coeff k = 0 := by
    intro k hk
    by_contra hck
    obtain ⟨ec, hec⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hck)
    obtain ⟨ea, hea⟩ := Finset.nonempty_iff_ne_empty.mpr
      (MvPolynomial.support_eq_empty.not.mpr hv_active.1)
    have hSv_ne : Sv.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hSv_ne
    have hterm_le : PolyLe (P.coeff k * a ^ k) f := by
      have hev : f = ∑ t ∈ P.support, P.coeff t * a ^ t := by
        have := eval_univar_self p v wout
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at this
        exact hf_eq.trans this.symm
      rw [hev]
      refine polyLe_of_forall fun e ↦ ?_
      rw [MvPolynomial.coeff_sum]
      exact Finset.single_le_sum (f := fun t ↦ (P.coeff t * a ^ t).coeff e)
        (fun t _ ↦ ((isMonotonePoly_coeff_univar_trace p v wout t).mul
          ((isMonotonePoly_programEval p v).pow t)).coeff_nonneg e)
        (Polynomial.mem_support_iff.mpr hck)
    have hmem : ec + k • ea ∈ f.support :=
      support_subset_of_polyLe
        ((isMonotonePoly_coeff_univar_trace p v wout k).mul
          ((isMonotonePoly_programEval p v).pow k)) hterm_le
        (add_mem_support_mul_of_monotone (isMonotonePoly_coeff_univar_trace p v wout k)
          ((isMonotonePoly_programEval p v).pow k) hec
          (exists_pow_support_mem (isMonotonePoly_programEval p v) hea k))
    have hbd_f := isSetMultilinear_iff_blockDeg.mp hsm (ec + k • ea) hmem i₀
    have hbd_a := isSetMultilinear_iff_blockDeg.mp hSv_sm ea hea i₀
    simp only [Finset.mem_univ, ↓reduceIte, hi₀, blockDeg_add, blockDeg_nsmul] at hbd_f hbd_a
    nlinarith
  have hP_split : f = P.coeff 0 + a * b := by
    have hev : f = ∑ t ∈ P.support, P.coeff t * a ^ t := by
      have := eval_univar_self p v wout
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at this
      exact hf_eq.trans this.symm
    have hsub : P.support ⊆ {0, 1} := by
      intro k hk
      by_contra hnot
      have hge2 : k ≥ 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      exact (Polynomial.mem_support_iff.mp hk) (hP_deg_le_one k hge2)
    rw [hev, Finset.sum_subset hsub (fun k _ hk ↦ by
      simp [Polynomial.notMem_support_iff.mp hk])]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [b, mul_comm]
  -- Define `c₀` by zeroing gate `v`.
  let c₀ : MonotoneCircuit n m := ⟨programZeroGate p v, c.outputs⟩
  have hc₀_poly : monotoneCircuitPoly c₀ = P.coeff 0 := by
    have hz : P.eval 0 = P.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero P).symm
    rw [← hz, eval_univar_zero, monotoneCircuitPoly_eq_trace]
    change (programZeroGate p v).trace (polyInterp n m) (polyInputs n m) wout =
      programTraceReplace p (polyInterp n m) (polyInputs n m) v 0 wout
    cases wout with
    | input i => rfl
    | gate j =>
      exact (congrFun (programEvalReplace_zero_eq_programZeroGate p v) j).symm
  -- Show `b` is set-multilinear on `Svᶜ`.
  have hb_mono : IsMonotonePoly b := isMonotonePoly_coeff_univar_trace p v wout 1
  have ha_mono : IsMonotonePoly a := isMonotonePoly_programEval p v
  have hab_le : PolyLe (a * b) f := by
    rw [hP_split]
    exact polyLe_add_left (isMonotonePoly_coeff_univar_trace p v wout 0)
  have hb_sm : MvPolynomial.IsSetMultilinear Prod.fst Svᶜ b := by
    refine isSetMultilinear_iff_blockDeg.mpr fun eb heb i ↦ ?_
    obtain ⟨ea, hea⟩ := Finset.nonempty_iff_ne_empty.mpr
      (MvPolynomial.support_eq_empty.not.mpr hv_active.1)
    have hmem : ea + eb ∈ f.support :=
      support_subset_of_polyLe (ha_mono.mul hb_mono) hab_le
        (add_mem_support_mul_of_monotone ha_mono hb_mono hea heb)
    have hf_i := isSetMultilinear_iff_blockDeg.mp hsm (ea + eb) hmem i
    have ha_i := isSetMultilinear_iff_blockDeg.mp hSv_sm ea hea i
    simp only [Finset.mem_univ, ↓reduceIte, blockDeg_add, Finset.mem_compl] at hf_i ha_i ⊢
    by_cases hi : i ∈ Sv <;> simp [hi] at ha_i ⊢ <;> omega
  exact ⟨c₀, Sv, a, b, rfl, programMulCount_programZeroGate_lt p v hv_mul.1,
    ha_mono, hb_mono, isNearlyBalanced_iff.mpr ⟨hSv_gt.le, hv_mul.2⟩, hSv_sm, hb_sm,
    by rw [hc₀_poly]; exact hP_split⟩

/-- Inductive decomposition producing at most `programMulCount c.program` product terms. -/
private theorem monotone_circuit_structure_aux {n m : ℕ} (hn : 2 < n) :
    ∀ (k : ℕ) (c : MonotoneCircuit n m),
      programMulCount c.program ≤ k →
      MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ
        (monotoneCircuitPoly c) →
      ∃ (r : ℕ) (S : Fin r → Finset (Fin n)) (a b : Fin r → PolyR n m),
        r ≤ k ∧
        (∀ t, IsMonotonePoly (a t)) ∧
        (∀ t, IsMonotonePoly (b t)) ∧
        (∀ t, IsNearlyBalanced n (S t)) ∧
        (∀ t, MvPolynomial.IsSetMultilinear Prod.fst (S t) (a t)) ∧
        (∀ t, MvPolynomial.IsSetMultilinear Prod.fst (S t)ᶜ (b t)) ∧
        (∀ t, PolyLe (a t * b t) (monotoneCircuitPoly c)) ∧
        monotoneCircuitPoly c = ∑ t : Fin r, a t * b t := by
  intro k
  induction k with
  | zero =>
    intro c hk hsm
    have h0 : programMulCount c.program = 0 := Nat.eq_zero_of_le_zero hk
    have hzero := poly_eq_zero_of_mulCount_zero hn c h0 hsm
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, ?_⟩
    simp [hzero]
  | succ k ih =>
    intro c hk hsm
    by_cases hzero : monotoneCircuitPoly c = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Nat.zero_le _,
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, ?_⟩
      simp [hzero]
    · obtain ⟨c₀, S₀, a₀, b₀, -, hmul_lt, ha₀, hb₀, hbal₀, ha₀_sm, hb₀_sm, hsplit⟩ :=
        peel_monotone_circuit hn c hsm hzero
      have hc₀_mono : IsMonotonePoly (monotoneCircuitPoly c₀) :=
        isMonotonePoly_monotoneCircuitPoly c₀
      have hc₀_le : PolyLe (monotoneCircuitPoly c₀) (monotoneCircuitPoly c) := by
        rw [hsplit]; exact polyLe_add_right (ha₀.mul hb₀)
      have hc₀_sm : MvPolynomial.IsSetMultilinear Prod.fst Finset.univ (monotoneCircuitPoly c₀) :=
        isSetMultilinear_of_polyLe hc₀_mono hc₀_le hsm
      obtain ⟨r, S, a, b, hrk, ha, hb, hbal, ha_sm, hb_sm, hle, hsum⟩ :=
        ih c₀ (by omega) hc₀_sm
      refine ⟨r + 1, Fin.snoc S S₀, Fin.snoc a a₀, Fin.snoc b b₀, Nat.succ_le_succ hrk,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t; refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [ha₀, ha]
      · intro t; refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [hb₀, hb]
      · intro t; refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [hbal₀, hbal]
      · intro t; refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [ha₀_sm, ha_sm]
      · intro t; refine Fin.lastCases ?_ (fun t' ↦ ?_) t <;> simp [hb₀_sm, hb_sm]
      · intro t
        refine Fin.lastCases ?_ (fun t' ↦ ?_) t
        · simp only [Fin.snoc_last]
          rw [hsplit]
          exact polyLe_add_left hc₀_mono
        · simp only [Fin.snoc_castSucc]
          exact (hle t').trans hc₀_le
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hsum, hsplit]

end GateReplace

/-! ### 4. Structure Theorem and Inner-Product Discrepancy -/

/-- Monotone arithmetic circuit structure theorem for set-multilinear polynomials:
Let `n > 2` and let `p ∈ ℝ[X]` be a set-multilinear monotone polynomial on `n` variable blocks
computed by a monotone arithmetic circuit `c` of size `s = c.size`. Then `p` can be written as
`p = ∑ t : Fin c.size, a t * b t`, where each `a t` and `b t` are monotone set-multilinear
polynomials on complementary nearly-balanced block sets `S t` and `(S t)ᶜ`, and `a t * b t ≤ p`
coefficientwise. -/
theorem monotone_circuit_structure {n m : ℕ} (hn : 2 < n) (c : MonotoneCircuit n m)
    {p : MvPolynomial (Fin n × Fin m) ℝ} (hp : monotoneCircuitPoly c = p)
    (hsm : MvPolynomial.IsSetMultilinear (Prod.fst : Fin n × Fin m → Fin n) Finset.univ p) :
    ∃ (S : Fin c.size → Finset (Fin n)) (a b : Fin c.size → MvPolynomial (Fin n × Fin m) ℝ),
      (∀ t, IsMonotonePoly (a t)) ∧
      (∀ t, IsMonotonePoly (b t)) ∧
      (∀ t, IsNearlyBalanced n (S t)) ∧
      (∀ t, MvPolynomial.IsSetMultilinear Prod.fst (S t) (a t)) ∧
      (∀ t, MvPolynomial.IsSetMultilinear Prod.fst (S t)ᶜ (b t)) ∧
      (∀ t, PolyLe (a t * b t) p) ∧
      p = ∑ t : Fin c.size, a t * b t := by
  subst hp
  obtain ⟨r, S, a, b, hrs, ha, hb, hbal, ha_sm, hb_sm, hle, hsum⟩ :=
    monotone_circuit_structure_aux hn c.size c (programMulCount_le_size c.program) hsm
  obtain ⟨Sdef, hSdef⟩ := exists_isNearlyBalanced (by omega : 2 ≤ n)
  let S' : Fin c.size → Finset (Fin n) := fun t ↦ if h : t.val < r then S ⟨t.val, h⟩ else Sdef
  let a' : Fin c.size → MvPolynomial (Fin n × Fin m) ℝ :=
    fun t ↦ if h : t.val < r then a ⟨t.val, h⟩ else 0
  let b' : Fin c.size → MvPolynomial (Fin n × Fin m) ℝ :=
    fun t ↦ if h : t.val < r then b ⟨t.val, h⟩ else 0
  refine ⟨S', a', b', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp [a']
    split_ifs with h
    · exact ha _
    · exact isMonotonePoly_zero
  · intro t
    dsimp [b']
    split_ifs with h
    · exact hb _
    · exact isMonotonePoly_zero
  · intro t
    dsimp [S']
    split_ifs with h
    · exact hbal _
    · exact hSdef
  · intro t
    dsimp [S', a']
    split_ifs with h
    · exact ha_sm _
    · exact MvPolynomial.IsSetMultilinear.zero
  · intro t
    dsimp [S', b']
    split_ifs with h
    · exact hb_sm _
    · exact MvPolynomial.IsSetMultilinear.zero
  · intro t
    dsimp [a', b']
    split_ifs with h
    · exact hle _
    · simpa using polyLe_zero_of_isMonotonePoly (isMonotonePoly_monotoneCircuitPoly c)
  · rw [hsum]
    have hsplit : ∑ t : Fin c.size, a' t * b' t =
        ∑ t ∈ Finset.univ.filter (fun t : Fin c.size ↦ t.val < r), a' t * b' t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [a', b']
      split_ifs <;> simp
    rw [hsplit]
    refine (Finset.sum_bij (fun (t : Fin r) _ ↦ (⟨t.val, lt_of_lt_of_le t.isLt hrs⟩ : Fin c.size))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun t ht ↦ ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun t _ ↦ by simp [a', b', t.isLt]))

/-- Uniform inner-product discrepancy bound:
Under the uniform distribution `U_m` over `{0, 1}^m × {0, 1}^m`, the discrepancy of the inner
product modulo 2 is at most `2 ^ (-(m : ℝ) / 2)`. -/
theorem ip_discrepancy_le (m : ℕ) :
    discrepancy (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m × Cslib.BitString m))
        (fun x y ↦ x ⬝ᵥ y) ≤
      (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  have hsq := discrepancy_dotProduct_sq_mul_two_pow_le m
  have hnn : 0 ≤ discrepancy
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m × Cslib.BitString m))
      (fun x y ↦ x ⬝ᵥ y) := discrepancy_nonneg
  have hrhs_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / 2) := by positivity
  have hrhs_sq : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 * (2 : ℝ) ^ m = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    have : -(m : ℝ) / 2 * (2 : ℕ) + (m : ℝ) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  have hsq_le : discrepancy
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m × Cslib.BitString m))
      (fun x y ↦ x ⬝ᵥ y) ^ 2 ≤ ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  nlinarith

end CslibFrontier.Circuit.Arithmetic.Monotone
