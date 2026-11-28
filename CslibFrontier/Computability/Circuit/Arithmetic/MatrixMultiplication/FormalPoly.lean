module

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Inputization
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Polynomial Arithmetic Circuits for Matrix Multiplication

This module develops the formal polynomial arithmetic-circuit model for $n \times n$ matrix
multiplication over arbitrary commutative semirings and fields (including finite fields):

* equivalence with functional evaluation over infinite integral domains;
* nonscalar multiplication synthesis from any bilinear algorithm of rank $r$;
* homogeneous degree-2 bilinear rank extraction (`Rank (2 * nonscalarMulCount C) (mm n n n)`)
  over any commutative ring without an infinite-field assumption;
* block recursion for formal polynomial circuits over any commutative semiring.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.matMulPoly`:
  formal polynomials for the entries of the $n \times n$ matrix product.
* `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.ComputesMatMulPoly`:
  formal polynomial computation of $n \times n$ matrix multiplication.
* `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.IsConstPoly`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.nonscalarMulCount`:
  nonscalar multiplication count of an arithmetic circuit.
* `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.arithComplexity`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.multComplexity`:
  formal arithmetic complexity and multiplicative complexity of matrix multiplication.
* `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.IsBigOPow`,
  `CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.matMulExponent`:
  asymptotic power bound $O(n^\tau)$ and matrix multiplication exponent $\omega$.

## Main results

* `exists_poly_circuit_nonscalar_of_rank`: bilinear rank-$r$ algorithms yield circuits using at
  most $r$ nonscalar multiplications.
* `rank_mm_le_two_mul_nonscalarMulCount`: bilinear rank extraction from nonscalar multiplication
  count over any commutative ring.
* `isBigOPow_arithComplexity_of_rank`: block recursion for formal polynomial circuits over any
  commutative semiring.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication

open Cslib.Circuits Cslib.Tensor Cslib.Circuits.Arithmetic.MatrixMultiplication

/-! ### Formal polynomial arithmetic circuits, $\mathcal{A}(n)$, $\mathcal{M}(n)$, and $\omega$ -/

section FormalCircuits

/-- The formal polynomial for entry `t` of the $n \times n$ matrix product $AB$ in
$\mathbb{F}[A_{ij}, B_{kl}]$. -/
noncomputable def matMulPoly (F : Type*) [CommSemiring F] (n : ℕ) (t : Fin (n * n)) :
    MvPolynomial (Fin (n * n + n * n)) F :=
  ∑ j : Fin n,
    MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm t).1, j))) *
      MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv (j, (finProdFinEquiv.symm t).2)))

/-- An arithmetic circuit `C` formally computes $n \times n$ matrix multiplication over `F`
when its polynomial outputs in `F[A, B]` equal `matMulPoly F n`. -/
def ComputesMatMulPoly (F : Type*) [CommSemiring F] {n : ℕ}
    (C : Circuit (arithSignature F) (n * n + n * n) (n * n)) : Prop :=
  C.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X = matMulPoly F n

/-- A circuit formally computing $n \times n$ matrix multiplication over `F` computes matrix
multiplication over every `F`-algebra homomorphism `φ : F →+* R`. -/
theorem ComputesMatMulPoly.eval_hom {F R : Type*} [CommSemiring F] [CommSemiring R] {n : ℕ}
    {C : Circuit (arithSignature F) (n * n + n * n) (n * n)} (hC : ComputesMatMulPoly F C)
    (φ : F →+* R) (A B : Matrix (Fin n) (Fin n) R) :
    C.eval (arithInterpretationWith F φ) (matrixInputs R A B) = entry R (A * B) := by
  funext t
  let ev : MvPolynomial (Fin (n * n + n * n)) F →+* R :=
    MvPolynomial.eval₂Hom φ (matrixInputs R A B)
  let h : Homomorphism (arithInterpretationWith F MvPolynomial.C)
      (arithInterpretationWith F φ) :=
    ⟨ev, fun op args ↦ by cases op <;> simp [arithInterpretationWith, ev]⟩
  have hmap := congrFun (C.map_eval h MvPolynomial.X) t
  have hx : (h.map ∘ MvPolynomial.X) = matrixInputs R A B := by
    funext i; simp [h, ev]
  rw [hx] at hmap
  rw [← hmap, Function.comp_apply, show h.map = ev from rfl, hC]
  simp only [matMulPoly, ev, map_sum, map_mul, MvPolynomial.eval₂Hom_X', matrixInputs,
    Fin.append_left, Fin.append_right, entry, Equiv.symm_apply_apply, Matrix.mul_apply]

/-- Formal polynomial computation implies functional computation (`ComputesMatMul`). -/
theorem ComputesMatMulPoly.computesMatMul {F : Type*} [CommSemiring F] {n : ℕ}
    {C : Circuit (arithSignature F) (n * n + n * n) (n * n)} (hC : ComputesMatMulPoly F C) :
    ComputesMatMul F C :=
  fun A B ↦ hC.eval_hom (RingHom.id F) A B

/-- Over an infinite integral domain (in particular any infinite field), formal polynomial
computation and functional computation coincide. -/
theorem computesMatMulPoly_iff_computesMatMul {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {n : ℕ} (C : Circuit (arithSignature F) (n * n + n * n) (n * n)) :
    ComputesMatMulPoly F C ↔ ComputesMatMul F C := by
  constructor
  · exact ComputesMatMulPoly.computesMatMul
  · intro hC
    funext t
    refine MvPolynomial.funext fun x ↦ ?_
    have hev := C.eval_arithInterpretationWith_mvPolynomial (R := F) id x t
    have hcomp :
        (MvPolynomial.C ∘ (id : F → F) : F → MvPolynomial (Fin (n * n + n * n)) F) =
          MvPolynomial.C := rfl
    rw [hcomp] at hev
    rw [hev]
    let A : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun i j ↦ x (Fin.castAdd (n * n) (finProdFinEquiv (i, j)))
    let B : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun i j ↦ x (Fin.natAdd (n * n) (finProdFinEquiv (i, j)))
    have hx : x = matrixInputs F A B := by
      funext idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [matrixInputs, Fin.append_left, entry, A, Matrix.of_apply, Prod.mk.eta,
          Equiv.apply_symm_apply]
      · simp only [matrixInputs, Fin.append_right, entry, B, Matrix.of_apply, Prod.mk.eta,
          Equiv.apply_symm_apply]
    rw [hx]
    have hCt := congrFun (hC A B) t
    change C.eval (arithInterpretation F) (matrixInputs F A B) t = _
    rw [hCt]
    simp only [matMulPoly, map_sum, map_mul, MvPolynomial.eval_X, matrixInputs,
      Fin.append_left, Fin.append_right, entry, Equiv.symm_apply_apply, Matrix.mul_apply]

/-- A multivariate polynomial is constant if it lies in the image of `MvPolynomial.C`. -/
def IsConstPoly {σ F : Type*} [CommSemiring F] (p : MvPolynomial σ F) : Prop :=
  ∃ c : F, p = MvPolynomial.C c

/-- The number of nonscalar multiplication gates in a straight-line arithmetic program,
counting each `.mul` gate whose two inputs are both non-constant formal polynomials. -/
noncomputable def nonscalarMulCountProg {F : Type*} [CommSemiring F] {m : ℕ} :
    ∀ {g : ℕ}, Program (arithSignature F) m g → ℕ
  | _, .empty => 0
  | _, .gate q line =>
    let _ := Classical.dec
    nonscalarMulCountProg q +
      if h : line.op = .mul then
        let s0 := Fin.cast (congrArg (ArithOp.arity F) h.symm) 0
        let s1 := Fin.cast (congrArg (ArithOp.arity F) h.symm) 1
        let p0 := q.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (line.wires s0)
        let p1 := q.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (line.wires s1)
        if ¬ IsConstPoly p0 ∧ ¬ IsConstPoly p1 then 1 else 0
      else 0

theorem nonscalarMulCountProg_le_size {F : Type*} [CommSemiring F] {m g : ℕ}
    (p : Program (arithSignature F) m g) :
    nonscalarMulCountProg p ≤ g := by
  induction p with
  | empty => exact le_refl 0
  | gate q line ih =>
    simp only [nonscalarMulCountProg]
    split_ifs <;> omega

/-- The number of nonscalar multiplications used by an arithmetic circuit `C`. -/
noncomputable def nonscalarMulCount {F : Type*} [CommSemiring F] {m p : ℕ}
    (C : Circuit (arithSignature F) m p) : ℕ :=
  nonscalarMulCountProg C.program

theorem nonscalarMulCount_le_size {F : Type*} [CommSemiring F] {m p : ℕ}
    (C : Circuit (arithSignature F) m p) :
    nonscalarMulCount C ≤ C.size :=
  nonscalarMulCountProg_le_size C.program

/-- The formal *arithmetic complexity* $\mathcal{A}(n)$ of $n \times n$ matrix multiplication
over `F`. -/
noncomputable def arithComplexity (F : Type*) [CommSemiring F] (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
    ComputesMatMulPoly F C ∧ C.size ≤ s}

/-- The formal *multiplicative complexity* $\mathcal{M}(n)$ of $n \times n$ matrix
multiplication over `F`. -/
noncomputable def multComplexity (F : Type*) [CommSemiring F] (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
    ComputesMatMulPoly F C ∧ nonscalarMulCount C ≤ r}

/-- Asymptotic power bound $f(n) = O(n^\tau)$ for $n \ge 1$. -/
@[expose] def IsBigOPow (f : ℕ → ℕ) (τ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ c * (n : ℝ) ^ τ

/-- The *exponent of matrix multiplication* $\omega = \inf\{\tau \in \mathbb{R} :
\mathcal{A}(n) = O(n^\tau)\}$. -/
noncomputable def matMulExponent (F : Type*) [CommSemiring F] : ℝ :=
  sInf {τ : ℝ | IsBigOPow (arithComplexity F) τ}

theorem arithComplexity_le_of_circuit {F : Type*} [CommSemiring F] {n : ℕ}
    {C : Circuit (arithSignature F) (n * n + n * n) (n * n)} (hC : ComputesMatMulPoly F C) :
    arithComplexity F n ≤ C.size :=
  Nat.sInf_le ⟨C, hC, le_refl _⟩

theorem multComplexity_le_of_circuit {F : Type*} [CommSemiring F] {n : ℕ}
    {C : Circuit (arithSignature F) (n * n + n * n) (n * n)} (hC : ComputesMatMulPoly F C) :
    multComplexity F n ≤ nonscalarMulCount C :=
  Nat.sInf_le ⟨C, hC, le_refl _⟩

theorem le_matMulExponent {F : Type*} [CommSemiring F] {x : ℝ}
    (hne : ∃ τ : ℝ, IsBigOPow (arithComplexity F) τ)
    (hle : ∀ τ : ℝ, IsBigOPow (arithComplexity F) τ → x ≤ τ) :
    x ≤ matMulExponent F :=
  le_csInf hne hle

theorem matMulExponent_le {F : Type*} [CommSemiring F] {τ : ℝ}
    (hbdd : ∃ c : ℝ, ∀ y : ℝ, IsBigOPow (arithComplexity F) y → c ≤ y)
    (hτ : IsBigOPow (arithComplexity F) τ) :
    matMulExponent F ≤ τ :=
  csInf_le hbdd hτ

theorem IsBigOPow.mono {f : ℕ → ℕ} {τ τ' : ℝ} (h : IsBigOPow f τ) (hτ : τ ≤ τ') :
    IsBigOPow f τ' := by
  obtain ⟨c, hc, hf⟩ := h
  refine ⟨c, hc, fun n hn ↦ (hf n hn).trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hτ

end FormalCircuits

/-! ### Nonscalar synthesis: circuits with at most $r$ nonscalar multiplications -/

section NonscalarSynthesis

private noncomputable def availablePoly {F : Type*} [CommSemiring F] {m g : ℕ}
    (p : Program (arithSignature F) m g) : Set (MvPolynomial (Fin m) F) :=
  Set.range (p.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X)

private def NonscalarSynth (F : Type*) [CommSemiring F] (m : ℕ)
    (sources targets : Set (MvPolynomial (Fin m) F)) (cost : ℕ) : Prop :=
  ∀ (g₁ : ℕ) (p₁ : Program (arithSignature F) m g₁), sources ⊆ availablePoly p₁ →
    ∃ (g₂ : ℕ) (p₂ : Program (arithSignature F) m g₂),
      nonscalarMulCountProg p₂ ≤ nonscalarMulCountProg p₁ + cost ∧
      availablePoly p₁ ⊆ availablePoly p₂ ∧ targets ⊆ availablePoly p₂

private lemma NonscalarSynth.of_subset {F : Type*} [CommSemiring F] {m : ℕ}
    {s t : Set (MvPolynomial (Fin m) F)} (h : t ⊆ s) : NonscalarSynth F m s t 0 :=
  fun g p hp ↦ ⟨g, p, by omega, Set.Subset.rfl, h.trans hp⟩

private lemma NonscalarSynth.mono {F : Type*} [CommSemiring F] {m : ℕ}
    {s s' t t' : Set (MvPolynomial (Fin m) F)} {a b : ℕ}
    (h : NonscalarSynth F m s t a) (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b) :
    NonscalarSynth F m s' t' b := by
  intro g₁ p₁ hp₁
  obtain ⟨g₂, p₂, hc, hkeep, hout⟩ := h g₁ p₁ (hs.trans hp₁)
  exact ⟨g₂, p₂, by omega, hkeep, ht.trans hout⟩

private lemma NonscalarSynth.comp {F : Type*} [CommSemiring F] {m : ℕ}
    {s t t₁ : Set (MvPolynomial (Fin m) F)} {a b : ℕ}
    (h : NonscalarSynth F m s t a) (h' : NonscalarSynth F m (s ∪ t) t₁ b) :
    NonscalarSynth F m s (t ∪ t₁) (a + b) := by
  intro g₁ p₁ hp₁
  obtain ⟨g₂, p₂, hc₂, h12, ht⟩ := h g₁ p₁ hp₁
  obtain ⟨g₃, p₃, hc₃, h23, ht₁⟩ := h' g₂ p₂ (Set.union_subset (hp₁.trans h12) ht)
  exact ⟨g₃, p₃, by omega, h12.trans h23, Set.union_subset (ht.trans h23) ht₁⟩

private lemma NonscalarSynth.trans {F : Type*} [CommSemiring F] {m : ℕ}
    {s t t₁ : Set (MvPolynomial (Fin m) F)} {a b : ℕ}
    (h : NonscalarSynth F m s t a) (h' : NonscalarSynth F m (s ∪ t) t₁ b) :
    NonscalarSynth F m s t₁ (a + b) :=
  (h.comp h').mono Set.Subset.rfl Set.subset_union_right le_rfl

private lemma NonscalarSynth.union {F : Type*} [CommSemiring F] {m : ℕ}
    {s t t₁ : Set (MvPolynomial (Fin m) F)} {a b : ℕ}
    (h : NonscalarSynth F m s t a) (h' : NonscalarSynth F m s t₁ b) :
    NonscalarSynth F m s (t ∪ t₁) (a + b) :=
  h.comp (h'.mono Set.subset_union_left Set.Subset.rfl le_rfl)

private lemma NonscalarSynth.biUnion {F : Type*} [CommSemiring F] {m : ℕ} {ι : Type*}
    {s : Set (MvPolynomial (Fin m) F)} (indices : Finset ι)
    (targets : ι → Set (MvPolynomial (Fin m) F)) (cost : ι → ℕ)
    (h : ∀ i ∈ indices, NonscalarSynth F m s (targets i) (cost i)) :
    NonscalarSynth F m s (⋃ i ∈ indices, targets i) (∑ i ∈ indices, cost i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact of_subset (by simp)
  | @insert i indices hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (by simp)).union (ih fun j hj ↦ h j (by simp [hj]))

private lemma NonscalarSynth.family {F : Type*} [CommSemiring F] {m : ℕ} {ι : Type*} [Fintype ι]
    {s : Set (MvPolynomial (Fin m) F)} (f : ι → MvPolynomial (Fin m) F) (cost : ι → ℕ)
    (h : ∀ i, NonscalarSynth F m s {f i} (cost i)) :
    NonscalarSynth F m s (Set.range f) (∑ i, cost i) := by
  have h1 := biUnion Finset.univ (fun i ↦ {f i}) cost (fun i _ ↦ h i)
  refine h1.mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Set.mem_biUnion (Finset.mem_univ i) rfl

private lemma NonscalarSynth.const {F : Type*} [CommSemiring F] {m : ℕ}
    {s : Set (MvPolynomial (Fin m) F)} (c : F) :
    NonscalarSynth F m s {MvPolynomial.C c} 0 := by
  intro g₁ p₁ _
  let line : Line (arithSignature F) m g₁ := ⟨.const c, fun i ↦ Fin.elim0 i⟩
  refine ⟨g₁ + 1, p₁.gate line, ?_, ?_, ?_⟩
  · simp [nonscalarMulCountProg, line]
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.castSucc, Program.trace_gate_castSucc p₁ line _ _ w⟩
  · rw [Set.singleton_subset_iff]
    refine ⟨.gate (Fin.last g₁), ?_⟩
    exact Program.eval_gate_last p₁ line _ _

private lemma NonscalarSynth.add {F : Type*} [CommSemiring F] {m : ℕ}
    {s : Set (MvPolynomial (Fin m) F)} {f g : MvPolynomial (Fin m) F}
    (hf : f ∈ s) (hg : g ∈ s) :
    NonscalarSynth F m s {f + g} 0 := by
  intro g₁ p₁ hp₁
  obtain ⟨wf, hwf⟩ := hp₁ hf
  obtain ⟨wg, hwg⟩ := hp₁ hg
  let line : Line (arithSignature F) m g₁ := ⟨.add, ![wf, wg]⟩
  refine ⟨g₁ + 1, p₁.gate line, ?_, ?_, ?_⟩
  · simp [nonscalarMulCountProg, line]
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.castSucc, Program.trace_gate_castSucc p₁ line _ _ w⟩
  · rw [Set.singleton_subset_iff]
    refine ⟨.gate (Fin.last g₁), ?_⟩
    change (p₁.gate line).eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
      (Fin.last g₁) = f + g
    rw [Program.eval_gate_last]
    change p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wf +
      p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wg = f + g
    rw [hwf, hwg]

private lemma NonscalarSynth.const_mul {F : Type*} [CommSemiring F] {m : ℕ}
    {s : Set (MvPolynomial (Fin m) F)} (c : F) {f : MvPolynomial (Fin m) F} (hf : f ∈ s) :
    NonscalarSynth F m s {MvPolynomial.C c * f} 0 := by
  refine ((NonscalarSynth.const (F := F) (s := s) c).trans (b := 0) ?_).mono
    Set.Subset.rfl Set.Subset.rfl (by omega)
  intro g₁ p₁ hp₁
  obtain ⟨wc, hwc⟩ := hp₁ (Set.mem_union_right _ rfl)
  obtain ⟨wf, hwf⟩ := hp₁ (Set.mem_union_left _ hf)
  let line : Line (arithSignature F) m g₁ := ⟨.mul, ![wc, wf]⟩
  refine ⟨g₁ + 1, p₁.gate line, ?_, ?_, ?_⟩
  · simp only [nonscalarMulCountProg, line, ↓reduceDIte]
    have hconst : IsConstPoly
        (p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wc) := ⟨c, hwc⟩
    have h0 : ¬ (¬ IsConstPoly
        (p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wc) ∧
        ¬ IsConstPoly
        (p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wf)) :=
      fun h ↦ h.1 hconst
    simp [h0]
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.castSucc, Program.trace_gate_castSucc p₁ line _ _ w⟩
  · rw [Set.singleton_subset_iff]
    refine ⟨.gate (Fin.last g₁), ?_⟩
    change (p₁.gate line).eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
      (Fin.last g₁) = MvPolynomial.C c * f
    rw [Program.eval_gate_last]
    change p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wc *
      p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wf = MvPolynomial.C c * f
    rw [hwc, hwf]

private lemma NonscalarSynth.mul {F : Type*} [CommSemiring F] {m : ℕ}
    {s : Set (MvPolynomial (Fin m) F)} {f g : MvPolynomial (Fin m) F}
    (hf : f ∈ s) (hg : g ∈ s) :
    NonscalarSynth F m s {f * g} 1 := by
  intro g₁ p₁ hp₁
  obtain ⟨wf, hwf⟩ := hp₁ hf
  obtain ⟨wg, hwg⟩ := hp₁ hg
  let line : Line (arithSignature F) m g₁ := ⟨.mul, ![wf, wg]⟩
  refine ⟨g₁ + 1, p₁.gate line, ?_, ?_, ?_⟩
  · simp only [nonscalarMulCountProg, line, ↓reduceDIte]
    split_ifs <;> omega
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.castSucc, Program.trace_gate_castSucc p₁ line _ _ w⟩
  · rw [Set.singleton_subset_iff]
    refine ⟨.gate (Fin.last g₁), ?_⟩
    change (p₁.gate line).eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
      (Fin.last g₁) = f * g
    rw [Program.eval_gate_last]
    change p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wf *
      p₁.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X wg = f * g
    rw [hwf, hwg]

private lemma NonscalarSynth.lincomb {F : Type*} [CommSemiring F] {m : ℕ} {ι : Type*}
    {s : Set (MvPolynomial (Fin m) F)} (t : Finset ι) (c : ι → F)
    (f : ι → MvPolynomial (Fin m) F) (hf : ∀ i ∈ t, f i ∈ s) :
    NonscalarSynth F m s {∑ i ∈ t, MvPolynomial.C (c i) * f i} 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using NonscalarSynth.const (F := F) (s := s) (0 : F)
  | @insert a t ha ih =>
    have h1 : NonscalarSynth F m s {MvPolynomial.C (c a) * f a} 0 :=
      NonscalarSynth.const_mul (c a) (hf a (Finset.mem_insert_self a t))
    have h2 : NonscalarSynth F m s {∑ i ∈ t, MvPolynomial.C (c i) * f i} 0 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h3 := (h1.union h2).trans
      (NonscalarSynth.add (Set.mem_union_right _ (Set.mem_union_left _ rfl))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
    simpa [Finset.sum_insert ha] using h3

/-- Given `Cslib.Tensor.Rank r (Cslib.Tensor.mm n n n)`, there exists an arithmetic circuit
formally computing $n \times n$ matrix multiplication with at most $r$ nonscalar multiplications. -/
theorem exists_poly_circuit_nonscalar_of_rank {F : Type*} [CommSemiring F] {n r : ℕ}
    (hr : Cslib.Tensor.Rank r (Cslib.Tensor.mm n n n : Cslib.Tensor F _ _ _)) :
    ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
      ComputesMatMulPoly F C ∧ nonscalarMulCount C ≤ r := by
  obtain ⟨α, β, γ, h⟩ := hr
  let m := n * n + n * n
  let s₀ : Set (MvPolynomial (Fin m) F) := Set.range MvPolynomial.X
  let L : Fin r → MvPolynomial (Fin m) F := fun t ↦
    ∑ a : Fin n × Fin n,
      MvPolynomial.C (α t a) * MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv a))
  let R : Fin r → MvPolynomial (Fin m) F := fun t ↦
    ∑ b : Fin n × Fin n,
      MvPolynomial.C (β t b) * MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv b))
  let P : Fin r → MvPolynomial (Fin m) F := fun t ↦ L t * R t
  have hL : NonscalarSynth F m s₀ (Set.range L) 0 := by
    simpa using NonscalarSynth.family (s := s₀) L (fun _ ↦ 0) fun t ↦
      NonscalarSynth.lincomb (s := s₀) Finset.univ (α t)
        (fun a ↦ MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv a)))
        (fun a _ ↦ ⟨Fin.castAdd (n * n) (finProdFinEquiv a), rfl⟩)
  have hR : NonscalarSynth F m s₀ (Set.range R) 0 := by
    simpa using NonscalarSynth.family (s := s₀) R (fun _ ↦ 0) fun t ↦
      NonscalarSynth.lincomb (s := s₀) Finset.univ (β t)
        (fun b ↦ MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv b)))
        (fun b _ ↦ ⟨Fin.natAdd (n * n) (finProdFinEquiv b), rfl⟩)
  let s₁ := s₀ ∪ (Set.range L ∪ Set.range R)
  have hP : NonscalarSynth F m s₁ (Set.range P) r := by
    simpa using NonscalarSynth.family (s := s₁) P (fun _ ↦ 1) fun t ↦
      NonscalarSynth.mul (s := s₁)
        (Set.mem_union_right _ (Set.mem_union_left _ ⟨t, rfl⟩))
        (Set.mem_union_right _ (Set.mem_union_right _ ⟨t, rfl⟩))
  let out : Fin (n * n) → MvPolynomial (Fin m) F := fun t ↦
    ∑ ν : Fin r, MvPolynomial.C (γ (finProdFinEquiv.symm t) ν) * P ν
  let s₂ := s₀ ∪ ((Set.range L ∪ Set.range R) ∪ Set.range P)
  have hout : NonscalarSynth F m s₂ (Set.range out) 0 := by
    simpa using NonscalarSynth.family (s := s₂) out (fun _ ↦ 0) fun t ↦
      NonscalarSynth.lincomb (s := s₂) Finset.univ (γ (finProdFinEquiv.symm t)) P
        (fun ν _ ↦ Set.mem_union_right _ (Set.mem_union_right _ ⟨ν, rfl⟩))
  have hall : NonscalarSynth F m s₀ (Set.range out) r := by
    simpa using ((hL.union hR).comp hP).trans hout
  have hs₀ : s₀ ⊆ availablePoly (Program.empty : Program (arithSignature F) m 0) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨.input i, rfl⟩
  obtain ⟨g, prog, hcost, _, hrange⟩ := hall 0 Program.empty hs₀
  choose outs houts using fun t : Fin (n * n) ↦ hrange ⟨t, rfl⟩
  refine ⟨⟨prog, outs⟩, ?_, ?_⟩
  · funext t
    change prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (outs t) =
      matMulPoly F n t
    rw [houts t]
    let c := finProdFinEquiv.symm t
    change ∑ ν : Fin r, MvPolynomial.C (γ c ν) * (L ν * R ν) = matMulPoly F n t
    have h1 :
        ∑ ν : Fin r, MvPolynomial.C (γ c ν) * (L ν * R ν) =
        ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
          MvPolynomial.C (Cslib.Tensor.mm n n n a b c) *
            (MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv a)) *
              MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv b))) := by
      have hexp (ν : Fin r) :
          MvPolynomial.C (γ c ν) * (L ν * R ν) =
            ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
              MvPolynomial.C (α ν a * β ν b * γ c ν) *
                (MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv a)) *
                  MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv b))) := by
        dsimp only [L, R]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [map_mul]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]
      congr 2
      have hcc := congrFun (congrFun (congrFun h a) b) c
      rw [Cslib.Tensor.restrict_unit] at hcc
      exact hcc
    rw [h1]
    simp only [Cslib.Tensor.mm_apply, matMulPoly]
    change ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
        MvPolynomial.C (if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then (1 : F) else 0) *
          (MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv a)) *
            MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv b))) =
      ∑ j : Fin n,
        MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv (c.1, j))) *
          MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv (j, c.2)))
    simp only [Fintype.sum_prod_type, apply_ite MvPolynomial.C, map_one, map_zero, ite_mul,
      one_mul, zero_mul, ite_and]
    simp [Finset.sum_ite_eq']
  · simpa [nonscalarMulCount, nonscalarMulCountProg] using hcost

end NonscalarSynthesis

/-! ### Strassen rank extraction over any commutative ring -/

section AnyFieldRankExtraction

private lemma coeff_mul_single_add_single {σ F : Type*} [CommSemiring F]
    (P Q : MvPolynomial σ F) {u v : σ} (huv : u ≠ v) :
    (P * Q).coeff (Finsupp.single u 1 + Finsupp.single v 1) =
      P.coeff 0 * Q.coeff (Finsupp.single u 1 + Finsupp.single v 1) +
      P.coeff (Finsupp.single u 1 + Finsupp.single v 1) * Q.coeff 0 +
      P.coeff (Finsupp.single u 1) * Q.coeff (Finsupp.single v 1) +
      P.coeff (Finsupp.single v 1) * Q.coeff (Finsupp.single u 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let m := Finsupp.single u 1 + Finsupp.single v 1
  let p1 : (σ →₀ ℕ) × (σ →₀ ℕ) := (0, m)
  let p2 : (σ →₀ ℕ) × (σ →₀ ℕ) := (m, 0)
  let p3 : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single u 1, Finsupp.single v 1)
  let p4 : (σ →₀ ℕ) × (σ →₀ ℕ) := (Finsupp.single v 1, Finsupp.single u 1)
  have hsub : Finset.antidiagonal m = {p1, p2, p3, p4} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      p1, p2, p3, p4, m]
    constructor
    · intro hab
      have h0 : ∀ w, w ≠ u → w ≠ v → a w = 0 ∧ b w = 0 := fun w hwu hwv ↦ by
        have h := congrFun (congrArg DFunLike.coe hab) w
        simp [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv] at h
        omega
      have hu : a u + b u = 1 := by
        have h := congrFun (congrArg DFunLike.coe hab) u
        simpa [Finsupp.single_eq_of_ne huv] using h
      have hv : a v + b v = 1 := by
        have h := congrFun (congrArg DFunLike.coe hab) v
        simpa [Finsupp.single_eq_of_ne huv.symm] using h
      rcases (by omega : (a u = 0 ∧ b u = 1) ∨ (a u = 1 ∧ b u = 0)) with ⟨hau, hbu⟩ | ⟨hau, hbu⟩ <;>
        rcases (by omega : (a v = 0 ∧ b v = 1) ∨ (a v = 1 ∧ b v = 0)) with ⟨hav, hbv⟩ | ⟨hav, hbv⟩
      · left
        refine ⟨Finsupp.ext fun w ↦ ?_, Finsupp.ext fun w ↦ ?_⟩
        · by_cases hwu : w = u
          · subst hwu; simpa using hau
          · by_cases hwv : w = v
            · subst hwv; simpa using hav
            · simp [(h0 w hwu hwv).1]
        · by_cases hwu : w = u
          · subst hwu; simp [hbu, Finsupp.single_eq_of_ne huv]
          · by_cases hwv : w = v
            · subst hwv; simp [hbv, Finsupp.single_eq_of_ne huv.symm]
            · simp [(h0 w hwu hwv).2, Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv]
      · right; right; right
        refine ⟨Finsupp.ext fun w ↦ ?_, Finsupp.ext fun w ↦ ?_⟩
        · by_cases hwu : w = u
          · subst hwu; simp [hau, Finsupp.single_eq_of_ne huv]
          · by_cases hwv : w = v
            · subst hwv; simp [hav]
            · simp [(h0 w hwu hwv).1, Finsupp.single_eq_of_ne hwv]
        · by_cases hwu : w = u
          · subst hwu; simp [hbu]
          · by_cases hwv : w = v
            · subst hwv; simp [hbv, Finsupp.single_eq_of_ne huv.symm]
            · simp [(h0 w hwu hwv).2, Finsupp.single_eq_of_ne hwu]
      · right; right; left
        refine ⟨Finsupp.ext fun w ↦ ?_, Finsupp.ext fun w ↦ ?_⟩
        · by_cases hwu : w = u
          · subst hwu; simp [hau]
          · by_cases hwv : w = v
            · subst hwv; simp [hav, Finsupp.single_eq_of_ne huv.symm]
            · simp [(h0 w hwu hwv).1, Finsupp.single_eq_of_ne hwu]
        · by_cases hwu : w = u
          · subst hwu; simp [hbu, Finsupp.single_eq_of_ne huv]
          · by_cases hwv : w = v
            · subst hwv; simp [hbv]
            · simp [(h0 w hwu hwv).2, Finsupp.single_eq_of_ne hwv]
      · right; left
        refine ⟨Finsupp.ext fun w ↦ ?_, Finsupp.ext fun w ↦ ?_⟩
        · by_cases hwu : w = u
          · subst hwu; simp [hau, Finsupp.single_eq_of_ne huv]
          · by_cases hwv : w = v
            · subst hwv; simp [hav, Finsupp.single_eq_of_ne huv.symm]
            · simp [(h0 w hwu hwv).1, Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv]
        · by_cases hwu : w = u
          · subst hwu; simpa using hbu
          · by_cases hwv : w = v
            · subst hwv; simpa using hbv
            · simp [(h0 w hwu hwv).2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp
      · simp
      · rfl
      · exact add_comm _ _
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.1 u) h
    simp [p1, p2, m, Finsupp.single_eq_of_ne huv] at this
  have h13 : p1 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.1 u) h
    simp [p1, p3] at this
  have h14 : p1 ≠ p4 := fun h ↦ by
    have := congrArg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.1 v) h
    simp [p1, p4] at this
  have h23 : p2 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.1 v) h
    simp [p2, p3, m, Finsupp.single_eq_of_ne huv.symm] at this
  have h24 : p2 ≠ p4 := fun h ↦ by
    have := congrArg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.1 u) h
    simp [p2, p4, m, Finsupp.single_eq_of_ne huv] at this
  have h34 : p3 ≠ p4 := fun h ↦ by
    have := congrArg (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.1 u) h
    simp [p3, p4, Finsupp.single_eq_of_ne huv] at this
  rw [hsub]
  have hn1 : p1 ∉ ({p2, p3, p4} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13, h14⟩
  have hn2 : p2 ∉ ({p3, p4} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h23, h24⟩
  have hn3 : p3 ∉ ({p4} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact h34
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton]
  simp only [p1, p2, p3, p4, m]
  ring

private lemma prog_bil_decomp {F : Type*} [CommRing F] {n g : ℕ}
    (p : Program (arithSignature F) (n * n + n * n) g) :
    ∃ (α β : Fin (2 * nonscalarMulCountProg p) → Fin n × Fin n → F),
      ∀ w : Wire (n * n + n * n) g,
        ∃ γ : Fin (2 * nonscalarMulCountProg p) → F,
          ∀ a b : Fin n × Fin n,
            (p.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X w).coeff
              (Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1 +
                Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1) =
            ∑ ν : Fin (2 * nonscalarMulCountProg p), γ ν * α ν a * β ν b := by
  classical
  set I := arithInterpretationWith F (MvPolynomial.C : F → MvPolynomial (Fin (n * n + n * n)) F)
  induction p with
  | empty =>
    refine ⟨Fin.elim0, Fin.elim0, fun w ↦ ⟨Fin.elim0, fun a b ↦ ?_⟩⟩
    cases w with
    | input i =>
      rw [Program.trace_input, MvPolynomial.coeff_X]
      have hne : Finsupp.single i 1 ≠
          Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1 +
            Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1 := by
        intro heq
        have hsum := congrArg (fun d : Fin (n * n + n * n) →₀ ℕ ↦ d.sum fun _ k ↦ k) heq
        simp [Finsupp.sum_add_index'] at hsum
      have hlhs : (if Finsupp.single i 1 =
          Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1 +
            Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1
          then (1 : F) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hlhs]
      change 0 = ∑ ν : Fin (2 * 0), _
      simp
    | gate k => exact Fin.elim0 k
  | @gate g q line ih =>
    obtain ⟨α₀, β₀, hγ₀⟩ := ih
    let m₀ := nonscalarMulCountProg q
    let traceQ := q.trace I MvPolynomial.X
    let traceP := (q.gate line).trace I MvPolynomial.X
    have hdisj (a b : Fin n × Fin n) :
        Fin.castAdd (n * n) (finProdFinEquiv a) ≠ Fin.natAdd (n * n) (finProdFinEquiv b) := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    rcases hop : line.op with _ | _ | c
    · -- `.add`: no increase in `nonscalarMulCountProg`.
      have hcnt : nonscalarMulCountProg (q.gate line) = m₀ := by
        simp [nonscalarMulCountProg, hop, m₀]
      have h2eq : 2 * nonscalarMulCountProg (q.gate line) = 2 * m₀ := by omega
      refine ⟨fun ν ↦ α₀ (Fin.cast h2eq ν), fun ν ↦ β₀ (Fin.cast h2eq ν), fun w ↦ ?_⟩
      cases w with
      | input i =>
        obtain ⟨γ, hγ⟩ := hγ₀ (.input i)
        refine ⟨fun ν ↦ γ (Fin.cast h2eq ν), fun a b ↦ ?_⟩
        rw [show (q.gate line).trace I MvPolynomial.X (.input i) = traceQ (.input i) from rfl,
          hγ a b]
        exact (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ γ ν * α₀ ν a * β₀ ν b)).symm
      | gate k =>
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · let s0 : Fin (ArithOp.arity F line.op) := Fin.cast (congrArg (ArithOp.arity F) hop.symm) 0
          let s1 : Fin (ArithOp.arity F line.op) := Fin.cast (congrArg (ArithOp.arity F) hop.symm) 1
          obtain ⟨γ0, hγ0⟩ := hγ₀ (line.wires s0)
          obtain ⟨γ1, hγ1⟩ := hγ₀ (line.wires s1)
          refine ⟨fun ν ↦ (γ0 + γ1) (Fin.cast h2eq ν), fun a b ↦ ?_⟩
          have hlast : traceP (.gate (Fin.last g)) =
              traceQ (line.wires s0) + traceQ (line.wires s1) := by
            rw [show traceP (.gate (Fin.last g)) =
                line.eval I MvPolynomial.X (q.eval I MvPolynomial.X)
              from Program.eval_gate_last q line I MvPolynomial.X]
            unfold Line.eval
            rcases line with ⟨op, wires⟩
            dsimp only at hop s0 s1 ⊢
            subst hop
            rfl
          rw [show (q.gate line).trace I MvPolynomial.X (.gate (Fin.last g)) =
              traceP (.gate (Fin.last g)) from rfl, hlast,
            show (traceQ (line.wires s0) + traceQ (line.wires s1)).coeff _ =
              (traceQ (line.wires s0)).coeff _ + (traceQ (line.wires s1)).coeff _ from rfl,
            hγ0, hγ1, ← Finset.sum_add_distrib]
          exact (Finset.sum_congr rfl fun ν _ ↦ by simp [Pi.add_apply]; ring).trans
            (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ (γ0 + γ1) ν * α₀ ν a * β₀ ν b)).symm
        · obtain ⟨γ, hγ⟩ := hγ₀ (.gate k')
          refine ⟨fun ν ↦ γ (Fin.cast h2eq ν), fun a b ↦ ?_⟩
          have heq : (q.gate line).trace I MvPolynomial.X (.gate k'.castSucc) =
              traceQ (.gate k') := Program.eval_gate_castSucc q line I MvPolynomial.X k'
          rw [heq, hγ a b]
          exact (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ γ ν * α₀ ν a * β₀ ν b)).symm
    · -- `.mul`: split on whether both inputs are non-constant.
      let s0 : Fin (ArithOp.arity F line.op) := Fin.cast (congrArg (ArithOp.arity F) hop.symm) 0
      let s1 : Fin (ArithOp.arity F line.op) := Fin.cast (congrArg (ArithOp.arity F) hop.symm) 1
      let P0 := traceQ (line.wires s0)
      let P1 := traceQ (line.wires s1)
      have hlast : traceP (.gate (Fin.last g)) = P0 * P1 := by
        rw [show traceP (.gate (Fin.last g)) = line.eval I MvPolynomial.X (q.eval I MvPolynomial.X)
          from Program.eval_gate_last q line I MvPolynomial.X]
        unfold Line.eval
        rcases line with ⟨op, wires⟩
        dsimp only at hop s0 s1 P0 P1 ⊢
        subst hop
        rfl
      obtain ⟨γ0, hγ0⟩ := hγ₀ (line.wires s0)
      obtain ⟨γ1, hγ1⟩ := hγ₀ (line.wires s1)
      by_cases hns : ¬ IsConstPoly P0 ∧ ¬ IsConstPoly P1
      · have hcnt : nonscalarMulCountProg (q.gate line) = m₀ + 1 := by
          simp [nonscalarMulCountProg, hop, m₀, P0, P1, traceQ, I, s0, s1, hns]
        have h2 : 2 * nonscalarMulCountProg (q.gate line) = 2 * m₀ + 2 := by omega
        let fA0 : Fin n × Fin n → F := fun a ↦
          P0.coeff (Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1)
        let fB0 : Fin n × Fin n → F := fun b ↦
          P0.coeff (Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1)
        let fA1 : Fin n × Fin n → F := fun a ↦
          P1.coeff (Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1)
        let fB1 : Fin n × Fin n → F := fun b ↦
          P1.coeff (Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1)
        let α : Fin (2 * nonscalarMulCountProg (q.gate line)) → Fin n × Fin n → F := fun ν ↦
          if hlt : ν.val < 2 * m₀ then α₀ ⟨ν.val, hlt⟩
          else if ν.val = 2 * m₀ then fA0 else fA1
        let β : Fin (2 * nonscalarMulCountProg (q.gate line)) → Fin n × Fin n → F := fun ν ↦
          if hlt : ν.val < 2 * m₀ then β₀ ⟨ν.val, hlt⟩
          else if ν.val = 2 * m₀ then fB1 else fB0
        let liftγ (γ : Fin (2 * m₀) → F) :
            Fin (2 * nonscalarMulCountProg (q.gate line)) → F := fun ν ↦
          if hlt : ν.val < 2 * m₀ then γ ⟨ν.val, hlt⟩ else 0
        have hsum_lift (γ : Fin (2 * m₀) → F) (a b : Fin n × Fin n) :
            ∑ ν : Fin (2 * nonscalarMulCountProg (q.gate line)),
              liftγ γ ν * α ν a * β ν b = ∑ ν : Fin (2 * m₀), γ ν * α₀ ν a * β₀ ν b := by
          have h1 : ∑ ν : Fin (2 * nonscalarMulCountProg (q.gate line)),
              liftγ γ ν * α ν a * β ν b =
              ∑ ν : Fin (2 * m₀ + 2),
                liftγ γ (Fin.cast h2.symm ν) * α (Fin.cast h2.symm ν) a *
                  β (Fin.cast h2.symm ν) b :=
            (Equiv.sum_comp (finCongr h2.symm) _).symm
          rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hlast1 : liftγ γ (Fin.cast h2.symm (Fin.last (2 * m₀ + 1))) = 0 := by
            simp [liftγ]
          have hlast0 : liftγ γ (Fin.cast h2.symm (Fin.last (2 * m₀)).castSucc) = 0 := by
            simp [liftγ]
          rw [hlast1, hlast0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          simp [liftγ, α, β, ν.isLt]
        refine ⟨α, β, fun w ↦ ?_⟩
        cases w with
        | input i =>
          obtain ⟨γ, hγ⟩ := hγ₀ (.input i)
          refine ⟨liftγ γ, fun a b ↦ ?_⟩
          rw [show (q.gate line).trace I MvPolynomial.X (.input i) = traceQ (.input i) from rfl,
            hγ a b, hsum_lift]
        | gate k =>
          refine Fin.lastCases ?_ (fun k' ↦ ?_) k
          · let slot0 : Fin (2 * nonscalarMulCountProg (q.gate line)) := ⟨2 * m₀, by omega⟩
            let slot1 : Fin (2 * nonscalarMulCountProg (q.gate line)) := ⟨2 * m₀ + 1, by omega⟩
            refine ⟨fun ν ↦ P0.coeff 0 * liftγ γ1 ν + P1.coeff 0 * liftγ γ0 ν +
                (if ν = slot0 then 1 else 0) + (if ν = slot1 then 1 else 0), fun a b ↦ ?_⟩
            rw [show (q.gate line).trace I MvPolynomial.X (.gate (Fin.last g)) =
                traceP (.gate (Fin.last g)) from rfl, hlast,
              coeff_mul_single_add_single P0 P1 (hdisj a b), hγ0 a b, hγ1 a b]
            simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have h0s : α slot0 a * β slot0 b = fA0 a * fB1 b := by
              simp [α, β, slot0]
            have h1s : α slot1 a * β slot1 b = fA1 a * fB0 b := by
              simp [α, β, slot1]
            have hl0 : ∑ ν, liftγ γ0 ν * (α ν a * β ν b) =
                ∑ ν, γ0 ν * (α₀ ν a * β₀ ν b) := by
              simpa [mul_assoc] using hsum_lift γ0 a b
            have hl1 : ∑ ν, liftγ γ1 ν * (α ν a * β ν b) =
                ∑ ν, γ1 ν * (α₀ ν a * β₀ ν b) := by
              simpa [mul_assoc] using hsum_lift γ1 a b
            rw [hl0, hl1, h0s, h1s]
            dsimp only [fA0, fB0, fA1, fB1]
            ring
          · obtain ⟨γ, hγ⟩ := hγ₀ (.gate k')
            refine ⟨liftγ γ, fun a b ↦ ?_⟩
            have heq : (q.gate line).trace I MvPolynomial.X (.gate k'.castSucc) =
                traceQ (.gate k') := Program.eval_gate_castSucc q line I MvPolynomial.X k'
            rw [heq, hγ a b, hsum_lift]
      · have hcnt : nonscalarMulCountProg (q.gate line) = m₀ := by
          simp [nonscalarMulCountProg, hop, m₀, P0, P1, traceQ, I, s0, s1, hns]
        have h2eq : 2 * nonscalarMulCountProg (q.gate line) = 2 * m₀ := by omega
        have hor : IsConstPoly P0 ∨ IsConstPoly P1 := by tauto
        refine ⟨fun ν ↦ α₀ (Fin.cast h2eq ν), fun ν ↦ β₀ (Fin.cast h2eq ν), fun w ↦ ?_⟩
        cases w with
        | input i =>
          obtain ⟨γ, hγ⟩ := hγ₀ (.input i)
          refine ⟨fun ν ↦ γ (Fin.cast h2eq ν), fun a b ↦ ?_⟩
          rw [show (q.gate line).trace I MvPolynomial.X (.input i) = traceQ (.input i) from rfl,
            hγ a b]
          exact (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ γ ν * α₀ ν a * β₀ ν b)).symm
        | gate k =>
          refine Fin.lastCases ?_ (fun k' ↦ ?_) k
          · rcases hor with ⟨c₀, hc₀⟩ | ⟨c₁, hc₁⟩
            · refine ⟨fun ν ↦ c₀ * γ1 (Fin.cast h2eq ν), fun a b ↦ ?_⟩
              rw [show (q.gate line).trace I MvPolynomial.X (.gate (Fin.last g)) =
                  traceP (.gate (Fin.last g)) from rfl, hlast, hc₀, MvPolynomial.C_mul',
                MvPolynomial.coeff_smul, smul_eq_mul, hγ1 a b, Finset.mul_sum]
              exact (Finset.sum_congr rfl fun ν _ ↦ by ring).trans
                (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ c₀ * γ1 ν * α₀ ν a * β₀ ν b)).symm
            · refine ⟨fun ν ↦ c₁ * γ0 (Fin.cast h2eq ν), fun a b ↦ ?_⟩
              rw [show (q.gate line).trace I MvPolynomial.X (.gate (Fin.last g)) =
                  traceP (.gate (Fin.last g)) from rfl, hlast, hc₁,
                mul_comm P0 (MvPolynomial.C c₁), MvPolynomial.C_mul',
                MvPolynomial.coeff_smul, smul_eq_mul, hγ0 a b, Finset.mul_sum]
              exact (Finset.sum_congr rfl fun ν _ ↦ by ring).trans
                (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ c₁ * γ0 ν * α₀ ν a * β₀ ν b)).symm
          · obtain ⟨γ, hγ⟩ := hγ₀ (.gate k')
            refine ⟨fun ν ↦ γ (Fin.cast h2eq ν), fun a b ↦ ?_⟩
            have heq : (q.gate line).trace I MvPolynomial.X (.gate k'.castSucc) =
                traceQ (.gate k') := Program.eval_gate_castSucc q line I MvPolynomial.X k'
            rw [heq, hγ a b]
            exact (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ γ ν * α₀ ν a * β₀ ν b)).symm
    · -- `.const c`: no increase in `nonscalarMulCountProg`.
      have hcnt : nonscalarMulCountProg (q.gate line) = m₀ := by
        simp [nonscalarMulCountProg, hop, m₀]
      have h2eq : 2 * nonscalarMulCountProg (q.gate line) = 2 * m₀ := by omega
      refine ⟨fun ν ↦ α₀ (Fin.cast h2eq ν), fun ν ↦ β₀ (Fin.cast h2eq ν), fun w ↦ ?_⟩
      cases w with
      | input i =>
        obtain ⟨γ, hγ⟩ := hγ₀ (.input i)
        refine ⟨fun ν ↦ γ (Fin.cast h2eq ν), fun a b ↦ ?_⟩
        rw [show (q.gate line).trace I MvPolynomial.X (.input i) = traceQ (.input i) from rfl,
          hγ a b]
        exact (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ γ ν * α₀ ν a * β₀ ν b)).symm
      | gate k =>
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · refine ⟨0, fun a b ↦ ?_⟩
          have hlast : traceP (.gate (Fin.last g)) = MvPolynomial.C c := by
            rw [show traceP (.gate (Fin.last g)) =
                line.eval I MvPolynomial.X (q.eval I MvPolynomial.X)
              from Program.eval_gate_last q line I MvPolynomial.X]
            unfold Line.eval
            rcases line with ⟨op, wires⟩
            dsimp only at hop ⊢
            subst hop
            rfl
          rw [show (q.gate line).trace I MvPolynomial.X (.gate (Fin.last g)) =
              traceP (.gate (Fin.last g)) from rfl, hlast, MvPolynomial.coeff_C]
          have hne : (0 : Fin (n * n + n * n) →₀ ℕ) ≠
              Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1 +
                Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1 := by
            intro heq
            have h0 := congrFun (congrArg DFunLike.coe heq)
              (Fin.castAdd (n * n) (finProdFinEquiv a))
            simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply,
              Finsupp.single_eq_same] at h0
            omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          simp
        · obtain ⟨γ, hγ⟩ := hγ₀ (.gate k')
          refine ⟨fun ν ↦ γ (Fin.cast h2eq ν), fun a b ↦ ?_⟩
          have heq : (q.gate line).trace I MvPolynomial.X (.gate k'.castSucc) =
              traceQ (.gate k') := Program.eval_gate_castSucc q line I MvPolynomial.X k'
          rw [heq, hγ a b]
          exact (Equiv.sum_comp (finCongr h2eq) (fun ν ↦ γ ν * α₀ ν a * β₀ ν b)).symm

/-- **Strassen bilinear rank extraction over any commutative ring (finite or infinite)**:
an arithmetic circuit formally computing $n \times n$ matrix multiplication with $r$ nonscalar
multiplications yields a bilinear rank-$2r$ algorithm for `Cslib.Tensor.mm n n n`. -/
theorem rank_mm_le_two_mul_nonscalarMulCount {F : Type*} [CommRing F] {n : ℕ}
    {C : Circuit (arithSignature F) (n * n + n * n) (n * n)} (hC : ComputesMatMulPoly F C) :
    Cslib.Tensor.Rank (2 * nonscalarMulCount C) (Cslib.Tensor.mm n n n : Cslib.Tensor F _ _ _) := by
  classical
  change Cslib.Tensor.Rank (2 * nonscalarMulCountProg C.program) _
  obtain ⟨α, β, hγ⟩ := prog_bil_decomp C.program
  choose γ hγ_out using fun c : Fin n × Fin n ↦ hγ (C.outputs (finProdFinEquiv c))
  refine ⟨Matrix.of α, Matrix.of β, Matrix.of γ, ?_⟩
  ext a b c
  rw [Cslib.Tensor.restrict_unit]
  simp only [Matrix.of_apply]
  have h1 : ∑ ν : Fin (2 * nonscalarMulCountProg C.program), α ν a * β ν b * γ c ν =
      ∑ ν : Fin (2 * nonscalarMulCountProg C.program), γ c ν * α ν a * β ν b :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, ← hγ_out c a b]
  change (C.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
    (finProdFinEquiv c)).coeff _ = _
  rw [hC]
  simp only [matMulPoly, Equiv.symm_apply_apply, MvPolynomial.coeff_sum]
  have hterm (j : Fin n) :
      (MvPolynomial.X (Fin.castAdd (n * n) (finProdFinEquiv (c.1, j))) *
        MvPolynomial.X (Fin.natAdd (n * n) (finProdFinEquiv (j, c.2))) :
          MvPolynomial (Fin (n * n + n * n)) F).coeff
        (Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1 +
          Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1) =
      if a.1 = c.1 ∧ a.2 = j ∧ j = b.1 ∧ b.2 = c.2 then 1 else 0 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv (c.1, j))) 1 +
          Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv (j, c.2))) 1 =
        Finsupp.single (Fin.castAdd (n * n) (finProdFinEquiv a)) 1 +
          Finsupp.single (Fin.natAdd (n * n) (finProdFinEquiv b)) 1) ↔
        (a.1 = c.1 ∧ a.2 = j ∧ j = b.1 ∧ b.2 = c.2) := by
      constructor
      · intro heq
        have hdisj1 : Fin.castAdd (n * n) (finProdFinEquiv (c.1, j)) ≠
            Fin.natAdd (n * n) (finProdFinEquiv b) := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        have hdisj2 : Fin.natAdd (n * n) (finProdFinEquiv (j, c.2)) ≠
            Fin.castAdd (n * n) (finProdFinEquiv (c.1, j)) := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        have hdisj3 : Fin.natAdd (n * n) (finProdFinEquiv (j, c.2)) ≠
            Fin.castAdd (n * n) (finProdFinEquiv a) := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        have hdisj4 : Fin.castAdd (n * n) (finProdFinEquiv (c.1, j)) ≠
            Fin.natAdd (n * n) (finProdFinEquiv (j, c.2)) := hdisj2.symm
        have ha : (c.1, j) = a := by
          have hv := congrFun (congrArg DFunLike.coe heq)
            (Fin.castAdd (n * n) (finProdFinEquiv (c.1, j)))
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hdisj4, Finsupp.single_eq_of_ne hdisj1, add_zero] at hv
          by_contra hne
          have hne' : Fin.castAdd (n * n) (finProdFinEquiv (c.1, j)) ≠
              Fin.castAdd (n * n) (finProdFinEquiv a) := fun h ↦
            hne (finProdFinEquiv.injective (Fin.castAdd_injective _ _ h))
          rw [Finsupp.single_eq_of_ne hne'] at hv
          omega
        have hb : (j, c.2) = b := by
          have hv := congrFun (congrArg DFunLike.coe heq)
            (Fin.natAdd (n * n) (finProdFinEquiv (j, c.2)))
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hdisj2, Finsupp.single_eq_of_ne hdisj3, zero_add] at hv
          by_contra hne
          have hne' : Fin.natAdd (n * n) (finProdFinEquiv (j, c.2)) ≠
              Fin.natAdd (n * n) (finProdFinEquiv b) := fun h ↦
            hne (finProdFinEquiv.injective (Fin.natAdd_injective _ _ h))
          rw [Finsupp.single_eq_of_ne hne'] at hv
          omega
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at ha hb
        exact ⟨ha.1.symm, ha.2.symm, hb.1, hb.2.symm⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have ha : a = (c.1, j) := Prod.ext h1 h2
        have hb : b = (j, c.2) := Prod.ext h3.symm h4
        rw [ha, hb]
    exact if_congr hiff rfl rfl
  simp_rw [hterm, Cslib.Tensor.mm_apply]
  by_cases hc : a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, Finset.sum_eq_single a.2]
    · simp [hc.1, hc.2.1, hc.2.2]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.mpr fun ⟨h1, h2, h3, h4⟩ ↦ (hc ⟨h1, h2.trans h3, h4⟩).elim

end AnyFieldRankExtraction

/-! ### Block recursion for formal polynomial circuits over any commutative semiring -/

section PolyBlockRecursion

private def HasPolyCircuit (F : Type*) [CommSemiring F] (n s : ℕ) : Prop :=
  ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
    ComputesMatMulPoly F C ∧ C.size ≤ s

private lemma HasPolyCircuit.congr {F : Type*} [CommSemiring F] {n n' s : ℕ} (h : n = n')
    (hC : HasPolyCircuit F n s) :
    HasPolyCircuit F n' s :=
  h ▸ hC

private def leftMat {R : Type*} {n : ℕ} (x : Fin (n * n + n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ x (Fin.castAdd (n * n) (finProdFinEquiv (i, j)))

private def rightMat {R : Type*} {n : ℕ} (x : Fin (n * n + n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ x (Fin.natAdd (n * n) (finProdFinEquiv (i, j)))

private def matMulFunR {R : Type*} [CommSemiring R] (n : ℕ) (t : Fin (n * n))
    (x : Fin (n * n + n * n) → R) : R :=
  entry R (leftMat x * rightMat x) t

private lemma exists_poly_circuit_of_synthesis {F : Type*} [CommSemiring F] {n cost : ℕ}
    (h : Synthesis (arithInterpretationWith F
      (MvPolynomial.C : F → MvPolynomial (Fin (n * n + n * n)) F))
      (inputs (n * n + n * n))
      (Set.range (matMulFunR (R := MvPolynomial (Fin (n * n + n * n)) F) n)) cost) :
    HasPolyCircuit F n cost := by
  obtain ⟨C, hC, hsize⟩ := h.exists_circuit_outputs
  refine ⟨C, ?_, hsize⟩
  funext t
  have ht := congrFun (hC MvPolynomial.X) t
  rw [ht]
  simp only [matMulFunR, entry, Matrix.mul_apply, leftMat, rightMat, Matrix.of_apply, matMulPoly]

private lemma synthesis_poly_const_mul {F R : Type*} [CommSemiring F] [CommSemiring R] {m : ℕ}
    (φ : F →+* R) {s : Set ((Fin m → R) → R)} (a : F) {f : (Fin m → R) → R} (hf : f ∈ s) :
    Synthesis (arithInterpretationWith F φ) s {fun x ↦ φ a * f x} 2 :=
  Synthesis.combine (Synthesis.arith_const (constant := φ) a) (Synthesis.of_mem hf)
    (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))

private lemma hasPolyCircuit_trivial (F : Type*) [CommSemiring F] (n : ℕ) :
    HasPolyCircuit F n (2 * n ^ 3 + 1) := by
  let R := MvPolynomial (Fin (n * n + n * n)) F
  let φ : F →+* R := MvPolynomial.C
  refine exists_poly_circuit_of_synthesis ?_
  have hzero : Synthesis (arithInterpretationWith F φ)
      (inputs (n * n + n * n)) {fun _ ↦ (0 : R)} 1 := by
    simpa [φ] using Synthesis.arith_const (K := F) (constant := φ) (s := inputs (n * n + n * n)) 0
  have h0 : (fun _ ↦ (0 : R)) ∈ inputs (n * n + n * n) ∪ {fun _ ↦ (0 : R)} :=
    Set.mem_union_right _ rfl
  have hentry (t : Fin (n * n)) :
      Synthesis (arithInterpretationWith F φ) (inputs (n * n + n * n) ∪ {fun _ ↦ (0 : R)})
        {matMulFunR n t} (n * 2) := by
    have := Synthesis.arith_sum (constant := φ) (Finset.univ : Finset (Fin n))
      (fun j x ↦ leftMat x (finProdFinEquiv.symm t).1 j *
        rightMat x j (finProdFinEquiv.symm t).2) (fun _ ↦ 1) h0 fun j _ ↦
      Synthesis.arith_mul
        (Set.mem_union_left _ ⟨Fin.castAdd (n * n) (finProdFinEquiv _), rfl⟩)
        (Set.mem_union_left _ ⟨Fin.natAdd (n * n) (finProdFinEquiv _), rfl⟩)
    refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by simp)
    funext x
    simp only [matMulFunR, entry, Matrix.mul_apply]
  have := hzero.trans (Synthesis.family _ _ hentry)
  refine this.mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith [Nat.zero_le n]

/-- Trivial $O(n^3)$ upper bound on formal arithmetic complexity. -/
theorem arithComplexity_le_trivial (F : Type*) [CommSemiring F] (n : ℕ) :
    arithComplexity F n ≤ 2 * n ^ 3 + 1 := by
  obtain ⟨C, hC, hs⟩ := hasPolyCircuit_trivial F n
  exact Nat.sInf_le ⟨C, hC, hs⟩

/-- Existence of a formal circuit witnessing `arithComplexity F n`. -/
theorem exists_arithComplexity_circuit (F : Type*) [CommSemiring F] (n : ℕ) :
    ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
      ComputesMatMulPoly F C ∧ C.size ≤ arithComplexity F n := by
  have hne : {s : ℕ | ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
      ComputesMatMulPoly F C ∧ C.size ≤ s}.Nonempty := by
    obtain ⟨C, hC, hs⟩ := hasPolyCircuit_trivial F n
    exact ⟨2 * n ^ 3 + 1, C, hC, hs⟩
  exact Nat.sInf_mem hne

private def encodeBlock {F R : Type*} [CommSemiring F] [CommSemiring R] {v r m : ℕ}
    (φ : F →+* R) (α : Matrix (Fin r) (Fin v × Fin v) F) (ν : Fin r)
    (A : Matrix (Fin (v * m)) (Fin (v * m)) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a l ↦ ∑ p : Fin v × Fin v,
    φ (α ν p) * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))

private lemma hasPolyCircuit_mul {F : Type*} [CommSemiring F] {v r m s : ℕ}
    (hr : Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v : Cslib.Tensor F _ _ _))
    (hm : HasPolyCircuit F m s) :
    HasPolyCircuit F (v * m) (r * s + 9 * r * (v * m) ^ 2 + 1) := by
  classical
  obtain ⟨α, β, γ, h⟩ := hr
  obtain ⟨C, hC, hs⟩ := hm
  let N := v * m
  let R := MvPolynomial (Fin (N * N + N * N)) F
  let φ : F →+* R := MvPolynomial.C
  have hid (A B : Fin v × Fin v → R) (c : Fin v × Fin v) :
      ∑ j : Fin v, A (c.1, j) * B (j, c.2) =
        ∑ ν : Fin r, φ (γ c ν) * ((∑ x, φ (α ν x) * A x) * (∑ y, φ (β ν y) * B y)) := by
    have hbil (x y : Fin v × Fin v) :
        ∑ ν : Fin r, φ (α ν x) * φ (β ν y) * φ (γ c ν) =
          if x.1 = c.1 ∧ x.2 = y.1 ∧ y.2 = c.2 then (1 : R) else 0 := by
      have heq := congrFun (congrFun (congrFun h x) y) c
      rw [Cslib.Tensor.restrict_unit, Cslib.Tensor.mm_apply] at heq
      have hmap := congrArg φ heq
      simpa only [map_sum, map_mul, apply_ite φ, map_one, map_zero] using hmap
    calc ∑ j : Fin v, A (c.1, j) * B (j, c.2)
        = ∑ x : Fin v × Fin v, ∑ y : Fin v × Fin v,
            (if x.1 = c.1 ∧ x.2 = y.1 ∧ y.2 = c.2 then (1 : R) else 0) * (A x * B y) := by
          simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and]
          simp [Finset.sum_ite_eq']
      _ = ∑ x : Fin v × Fin v, ∑ y : Fin v × Fin v,
            (∑ ν : Fin r, φ (α ν x) * φ (β ν y) * φ (γ c ν)) * (A x * B y) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hbil x y]
      _ = ∑ ν : Fin r, φ (γ c ν) * ((∑ x, φ (α ν x) * A x) * (∑ y, φ (β ν y) * B y)) := by
          have hexp (ν : Fin r) :
              φ (γ c ν) * ((∑ x, φ (α ν x) * A x) * (∑ y, φ (β ν y) * B y)) =
                ∑ x : Fin v × Fin v, ∑ y : Fin v × Fin v,
                  (φ (α ν x) * φ (β ν y) * φ (γ c ν)) * (A x * B y) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
          simp_rw [hexp, Finset.sum_mul]
          conv_lhs => enter [2, x]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
  refine exists_poly_circuit_of_synthesis (n := N) ?_
  let s₀ := inputs (N * N + N * N) (U := R)
  let s₁ : Set ((Fin (N * N + N * N) → R) → R) := {fun _ ↦ 0}
  let encInp (ν : Fin r) (i : Fin (m * m + m * m)) (x : Fin (N * N + N * N) → R) : R :=
    matrixInputs R (encodeBlock φ α ν (leftMat x)) (encodeBlock φ β ν (rightMat x)) i
  let s₂ := Set.range fun p : Fin r × Fin (m * m + m * m) ↦ encInp p.1 p.2
  let bp (ν : Fin r) (t : Fin (m * m)) (x : Fin (N * N + N * N) → R) : R :=
    entry R (encodeBlock φ α ν (leftMat x) * encodeBlock φ β ν (rightMat x)) t
  let s₃ := ⋃ ν : Fin r, Set.range (bp ν)
  have S₀ : Synthesis (arithInterpretationWith F φ) s₀ s₁ 1 := by
    simpa [s₁, φ] using Synthesis.arith_const (K := F) (constant := φ) (s := s₀) 0
  have h01 : (fun _ ↦ (0 : R)) ∈ s₀ ∪ s₁ := Set.mem_union_right _ rfl
  have S₁ : Synthesis (arithInterpretationWith F φ) (s₀ ∪ s₁) s₂
      (∑ _p : Fin r × Fin (m * m + m * m), ∑ _q : Fin v × Fin v, (2 + 1)) := by
    refine Synthesis.family _ _ fun ⟨ν, i⟩ ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · have := Synthesis.arith_sum (constant := φ) (Finset.univ : Finset (Fin v × Fin v))
        (fun p x ↦ φ (α ν p) * leftMat x (finProdFinEquiv (p.1, (finProdFinEquiv.symm i).1))
          (finProdFinEquiv (p.2, (finProdFinEquiv.symm i).2))) (fun _ ↦ 2) h01 fun p _ ↦
        synthesis_poly_const_mul φ (α ν p)
          (Set.mem_union_left _ ⟨Fin.castAdd (N * N) (finProdFinEquiv _), rfl⟩)
      refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext x
      simp only [encInp, matrixInputs, Fin.append_left, entry, encodeBlock, Matrix.of_apply]
    · have := Synthesis.arith_sum (constant := φ) (Finset.univ : Finset (Fin v × Fin v))
        (fun p x ↦ φ (β ν p) * rightMat x (finProdFinEquiv (p.1, (finProdFinEquiv.symm i).1))
          (finProdFinEquiv (p.2, (finProdFinEquiv.symm i).2))) (fun _ ↦ 2) h01 fun p _ ↦
        synthesis_poly_const_mul φ (β ν p)
          (Set.mem_union_left _ ⟨Fin.natAdd (N * N) (finProdFinEquiv _), rfl⟩)
      refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext x
      simp only [encInp, matrixInputs, Fin.append_right, entry, encodeBlock, Matrix.of_apply]
  have S₂ : Synthesis (arithInterpretationWith F φ) (s₀ ∪ (s₁ ∪ s₂)) s₃
      (∑ _ν : Fin r, C.size) := by
    refine Synthesis.iUnion _ _ fun ν ↦ ?_
    have henc : ∀ i, encInp ν i ∈ s₀ ∪ (s₁ ∪ s₂) := fun i ↦
      Or.inr (Or.inr ⟨(ν, i), rfl⟩)
    have hcirc := Synthesis.circuit (I := arithInterpretationWith F φ) C (encInp ν) henc
    refine hcirc.mono Set.Subset.rfl (le_of_eq ?_) le_rfl
    congr 1 with t x : 2
    simp only [bp]
    rw [← congrFun (hC.eval_hom φ (encodeBlock φ α ν (leftMat x))
      (encodeBlock φ β ν (rightMat x))) t]
  have h03 : (fun _ ↦ (0 : R)) ∈ s₀ ∪ (s₁ ∪ s₂ ∪ s₃) := by simp [s₁]
  have hbp : ∀ ν t, bp ν t ∈ s₀ ∪ (s₁ ∪ s₂ ∪ s₃) := fun ν t ↦
    Or.inr (Or.inr (Set.mem_iUnion.2 ⟨ν, t, rfl⟩))
  have S₃ : Synthesis (arithInterpretationWith F φ) (s₀ ∪ (s₁ ∪ s₂ ∪ s₃))
      (Set.range (matMulFunR (R := R) N)) (∑ _t : Fin (N * N), ∑ _ν : Fin r, (2 + 1)) := by
    refine Synthesis.family _ _ fun t ↦ ?_
    let i := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
    let a := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2
    let k := (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1
    let b := (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2
    have := Synthesis.arith_sum (constant := φ) (Finset.univ : Finset (Fin r))
      (fun ν x ↦ φ (γ (i, k) ν) * bp ν (finProdFinEquiv (a, b)) x) (fun _ ↦ 2) h03 fun ν _ ↦
        synthesis_poly_const_mul φ (γ (i, k) ν) (hbp ν _)
    refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
    funext x
    simp only [matMulFunR, bp, entry, Equiv.symm_apply_apply]
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).1,
      ← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).2]
    change (leftMat x * rightMat x) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
      ∑ ν : Fin r, φ (γ (i, k) ν) * (encodeBlock φ α ν (leftMat x) *
        encodeBlock φ β ν (rightMat x)) a b
    have h1 : (leftMat x * rightMat x) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
        ∑ l : Fin m, ∑ j : Fin v,
          leftMat x (finProdFinEquiv (i, a)) (finProdFinEquiv (j, l)) *
            rightMat x (finProdFinEquiv (j, l)) (finProdFinEquiv (k, b)) := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rw [h1]
    simp only [Matrix.mul_apply, encodeBlock, Matrix.of_apply]
    conv_rhs => enter [2, ν]; rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ hid
      (fun p ↦ leftMat x (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l)))
      (fun q ↦ rightMat x (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))) (i, k)
  have hcomp := ((S₀.comp S₁).comp S₂).comp S₃
  refine hcomp.mono Set.Subset.rfl Set.subset_union_right ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul,
    N]
  have := Nat.mul_le_mul_left r hs
  nlinarith

private def padMat {R : Type*} [Zero R] {n : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if h : i.val < n ∧ j.val < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

private lemma padMat_mul {R : Type*} [CommSemiring R] {n N : ℕ} (hnN : n ≤ N)
    (A B : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    (padMat N A * padMat N B) (Fin.castLE hnN i) (Fin.castLE hnN k) = (A * B) i k := by
  simp only [Matrix.mul_apply]
  symm
  calc ∑ j : Fin n, A i j * B j k
      = ∑ j : Fin n, padMat N A (Fin.castLE hnN i) (Fin.castLE hnN j) *
          padMat N B (Fin.castLE hnN j) (Fin.castLE hnN k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [padMat, i.isLt, j.isLt, k.isLt]
    _ = ∑ j ∈ (Finset.univ : Finset (Fin n)).map (Fin.castLEEmb hnN),
          padMat N A (Fin.castLE hnN i) j * padMat N B j (Fin.castLE hnN k) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ j : Fin N, padMat N A (Fin.castLE hnN i) j * padMat N B j (Fin.castLE hnN k) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hjn : ¬ j.val < n := fun h ↦ hj (Finset.mem_map.2
          ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padMat, hjn]

private lemma hasPolyCircuit_of_le {F : Type*} [CommSemiring F] {n N s : ℕ} (hnN : n ≤ N)
    (hN : HasPolyCircuit F N s) :
    HasPolyCircuit F n (s + 1) := by
  classical
  obtain ⟨C, hC, hs⟩ := hN
  let R := MvPolynomial (Fin (n * n + n * n)) F
  let φ : F →+* R := MvPolynomial.C
  refine exists_poly_circuit_of_synthesis (n := n) ?_
  let g : Fin (N * N + N * N) → (Fin (n * n + n * n) → R) → R := fun i x ↦
    matrixInputs R (padMat N (leftMat x)) (padMat N (rightMat x)) i
  have hg : ∀ i, g i ∈ inputs (n * n + n * n) ∪ {fun _ ↦ (0 : R)} := by
    intro i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · by_cases h : (finProdFinEquiv.symm i).1.val < n ∧ (finProdFinEquiv.symm i).2.val < n
      · refine Set.mem_union_left _
          ⟨Fin.castAdd (n * n) (finProdFinEquiv (⟨_, h.1⟩, ⟨_, h.2⟩)), ?_⟩
        funext x
        simp only [g, matrixInputs, Fin.append_left, entry, padMat, Matrix.of_apply,
          dite_eq_left h, leftMat]
      · refine Or.inr (funext fun x ↦ ?_)
        simp only [g, matrixInputs, Fin.append_left, entry, padMat, Matrix.of_apply,
          dite_eq_right h]
    · by_cases h : (finProdFinEquiv.symm i).1.val < n ∧ (finProdFinEquiv.symm i).2.val < n
      · refine Set.mem_union_left _
          ⟨Fin.natAdd (n * n) (finProdFinEquiv (⟨_, h.1⟩, ⟨_, h.2⟩)), ?_⟩
        funext x
        simp only [g, matrixInputs, Fin.append_right, entry, padMat, Matrix.of_apply,
          dite_eq_left h, rightMat]
      · refine Or.inr (funext fun x ↦ ?_)
        simp only [g, matrixInputs, Fin.append_right, entry, padMat, Matrix.of_apply,
          dite_eq_right h]
  have hzero : Synthesis (arithInterpretationWith F φ)
      (inputs (n * n + n * n)) {fun _ ↦ (0 : R)} 1 := by
    simpa [φ] using Synthesis.arith_const (K := F) (constant := φ) (s := inputs (n * n + n * n)) 0
  have := hzero.comp (Synthesis.circuit (I := arithInterpretationWith F φ) C g hg)
  refine this.mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨t, rfl⟩
  refine Set.mem_union_right _ ⟨finProdFinEquiv (Fin.castLE hnN (finProdFinEquiv.symm t).1,
    Fin.castLE hnN (finProdFinEquiv.symm t).2), ?_⟩
  funext x
  have h1 : (fun i ↦ g i x) = matrixInputs R (padMat N (leftMat x)) (padMat N (rightMat x)) := rfl
  change C.eval (arithInterpretationWith F φ) (fun i ↦ g i x) _ = _
  rw [h1, hC.eval_hom φ]
  simp only [matMulFunR, entry, Equiv.symm_apply_apply, padMat_mul]

/-- **Block recursion for formal polynomial circuits over any commutative semiring**:
if `Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v)` with `2 ≤ v`, `(r : ℝ) ≤ v ^ τ`, and `2 < τ`,
then `IsBigOPow (arithComplexity F) (τ + ε)` for every `ε > 0`. -/
theorem isBigOPow_arithComplexity_of_rank {F : Type*} [CommSemiring F] {v r : ℕ} (hv : 2 ≤ v)
    (hr : Cslib.Tensor.Rank r (Cslib.Tensor.mm v v v : Cslib.Tensor F _ _ _))
    {τ : ℝ} (hτ : (r : ℝ) ≤ (v : ℝ) ^ τ) (h2 : 2 < τ) {ε : ℝ} (hε : 0 < ε) :
    IsBigOPow (arithComplexity F) (τ + ε) := by
  have hv1 : (1 : ℝ) < v := by exact_mod_cast hv
  set R : ℝ := (v : ℝ) ^ (τ + ε) with hR
  have hrR : (r : ℝ) < R :=
    hτ.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hv1 (by linarith))
  have hv2R : (v : ℝ) ^ 2 ≤ R := by
    rw [hR, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hv1.le (by push_cast; linarith)
  have hR1 : 1 ≤ R := le_trans (by nlinarith) hv2R
  have hR0 : 0 < R := by linarith
  have hRr : 0 < R - r := by linarith
  set Cc : ℝ := (9 * r + 1) * R / (R - r) + 3 with hCc
  have hCc3 : 3 ≤ Cc := le_add_of_nonneg_left (div_nonneg (by positivity) hRr.le)
  have hCc0 : 0 < Cc := by linarith
  have hCcR : (9 * r + 1) * R ≤ Cc * (R - r) := by
    rw [hCc, add_mul _ (3 : ℝ), div_mul_cancel₀ _ hRr.ne']
    linarith
  have step : ∀ j : ℕ, ∃ s : ℕ, HasPolyCircuit F (v ^ j) s ∧ (s : ℝ) ≤ Cc * R ^ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨3, HasPolyCircuit.congr (pow_zero v).symm (hasPolyCircuit_trivial F 1), ?_⟩
      simpa using hCc3
    | succ j ih =>
      obtain ⟨s, hs, hsR⟩ := ih
      refine ⟨_, HasPolyCircuit.congr (pow_succ' v j).symm (hasPolyCircuit_mul hr hs), ?_⟩
      have h1 : ((v : ℝ) * (v : ℝ) ^ j) ^ 2 ≤ R ^ (j + 1) := by
        rw [show ((v : ℝ) * (v : ℝ) ^ j) ^ 2 = ((v : ℝ) ^ 2) ^ (j + 1) by ring]
        exact pow_le_pow_left₀ (by positivity) hv2R _
      have h2' : (1 : ℝ) ≤ R ^ (j + 1) := one_le_pow₀ hR1
      have h3 : (r : ℝ) * s ≤ r * (Cc * R ^ j) := by gcongr
      have h4 : 9 * (r : ℝ) * ((v : ℝ) * (v : ℝ) ^ j) ^ 2 ≤ 9 * r * R ^ (j + 1) := by gcongr
      have h5 : (r : ℝ) * (Cc * R ^ j) + (9 * r + 1) * R ^ (j + 1) ≤ Cc * R ^ (j + 1) := by
        have := mul_le_mul_of_nonneg_left hCcR (pow_nonneg hR0.le j)
        rw [pow_succ]
        nlinarith
      push_cast
      nlinarith
  refine ⟨Cc * (v : ℝ) ^ (τ + ε) + 1, by positivity, fun n hn ↦ ?_⟩
  set j := Nat.log v n + 1 with hj
  have hnj : n < v ^ j := Nat.lt_pow_succ_log_self (by omega) n
  have hjn : v ^ j ≤ v * n := by
    rw [hj, pow_succ']
    exact Nat.mul_le_mul_left v (Nat.pow_log_le_self v (by omega))
  obtain ⟨s, hs, hsR⟩ := step j
  obtain ⟨C, hC, hCs⟩ := hasPolyCircuit_of_le hnj.le hs
  have harith : arithComplexity F n ≤ s + 1 := Nat.sInf_le ⟨C, hC, hCs⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (τ + ε) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hRj : R ^ j = ((v ^ j : ℕ) : ℝ) ^ (τ + ε) := by
    rw [hR, ← Real.rpow_mul_natCast (by positivity), mul_comm,
      Real.rpow_natCast_mul (by positivity)]
    push_cast
    rfl
  have hle : ((v ^ j : ℕ) : ℝ) ^ (τ + ε) ≤ ((v * n : ℕ) : ℝ) ^ (τ + ε) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hjn) (by linarith)
  calc (arithComplexity F n : ℝ) ≤ s + 1 := by exact_mod_cast harith
    _ ≤ Cc * R ^ j + 1 := by linarith
    _ ≤ Cc * ((v * n : ℕ) : ℝ) ^ (τ + ε) + 1 := by
      rw [hRj]
      exact add_le_add (mul_le_mul_of_nonneg_left hle hCc0.le) le_rfl
    _ = Cc * (v : ℝ) ^ (τ + ε) * (n : ℝ) ^ (τ + ε) + 1 := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ (Cc * (v : ℝ) ^ (τ + ε) + 1) * (n : ℝ) ^ (τ + ε) := by
      have : 0 ≤ Cc * (v : ℝ) ^ (τ + ε) := by positivity
      nlinarith

/-- Existence of a formal polynomial circuit attaining `multComplexity F n`. -/
theorem exists_multComplexity_circuit (F : Type*) [Field F] (n : ℕ) :
    ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
      ComputesMatMulPoly F C ∧ nonscalarMulCount C ≤ multComplexity F n := by
  have hne : {r : ℕ | ∃ C : Circuit (arithSignature F) (n * n + n * n) (n * n),
      ComputesMatMulPoly F C ∧ nonscalarMulCount C ≤ r}.Nonempty := by
    obtain ⟨C, hC, hcost⟩ := exists_poly_circuit_nonscalar_of_rank
      (Cslib.Tensor.rank_mm (R := F) n n n)
    exact ⟨n * n * n, C, hC, hcost⟩
  exact Nat.sInf_mem hne

end PolyBlockRecursion

end CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication
