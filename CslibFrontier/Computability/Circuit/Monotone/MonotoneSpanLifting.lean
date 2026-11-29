/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.DagProtocol
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Computability.Circuit.Unfolding
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinExpander
public import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Monotone Karchmer–Wigderson games, Nullstellensatz degree, and monotone span-program lifting

This module develops a self-contained lifting framework connecting algebraic proof complexity
(Nullstellensatz and Polynomial Calculus refutation degree over arbitrary fields) to monotone
complexity (monotone span programs, monotone formulas, monotone Karchmer–Wigderson search games,
and monotone circuits).

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.size`: total row count of a monotone span program.
* `Cslib.Circuits.MonotoneSpanProgram.Separates`, `Cslib.Circuits.MonotoneSpanProgram.Computes`:
  separation of promise sets and exact computation of Boolean functions via bit-string supports.
* `Cslib.Circuits.MonotoneSpanProgram.empty`, `Cslib.Circuits.MonotoneSpanProgram.var`,
  `Cslib.Circuits.MonotoneSpanProgram.or`, `Cslib.Circuits.MonotoneSpanProgram.and`: size-preserving
  monotone span-program combinators.
* `Cslib.Circuits.Monotone.IsNSDual`: degree-`d` Nullstellensatz dual functional on the Boolean cube
  over an arbitrary field.
* `Cslib.Circuits.Monotone.eqMatrix`, `Cslib.Circuits.Monotone.eqEigenvalue`: equality-gadget
  lifted communication matrices and their tensor eigenvalues.
* `Cslib.Circuits.Monotone.BoolCSP`, `Cslib.Circuits.Monotone.LiftedCoord`,
  `Cslib.Circuits.Monotone.liftedFn`: unsatisfiable bounded-arity Boolean constraint satisfaction
  problems and their gadget-lifted monotone Boolean functions.

## Main results

* `Cslib.Circuits.Monotone.exists_monotoneSpanProgram_of_formula`,
  `Cslib.Circuits.Monotone.exists_monotoneSpanProgram_of_circuit_depth`: simulating monotone
  formulas (by leaf size) and monotone circuits (exponentially in depth) by monotone span programs
  over any field.
* `Cslib.Circuits.Monotone.exists_dagProtocol_of_monotoneCircuit`: translating any monotone circuit
  into a monotone Karchmer–Wigderson dag-like protocol of the same inner-node count and constant
  per-node communication.
* `Cslib.Circuits.Monotone.rank_le_sup_mul_spanProgram_size`: the rank-measure lower bound for
  monotone span programs via Karchmer–Wigderson matrix partitions.
* `Cslib.Circuits.Monotone.ns_refutableInDegree_iff_not_exists_nsDual`: exact linear-algebraic
  duality characterizing Nullstellensatz refutation degree over any field.
* `Cslib.Circuits.Monotone.rank_eqMatrix`: exact closed-form rank of equality-gadget lifted
  matrices over any field in which the gadget size is invertible.
* `Cslib.Circuits.Monotone.lifting_monotoneSpanProgram_binomial`,
  `Cslib.Circuits.Monotone.lifting_monotoneSpanProgram_nat`,
  `Cslib.Circuits.Monotone.lifting_cnf_monotone_models`: lifting Nullstellensatz (and Polynomial
  Calculus) degree lower bounds for any bounded-arity unsatisfiable CSP or CNF to monotone
  span-program size, monotone formula size and depth, monotone Karchmer–Wigderson communication
  complexity, and monotone circuit depth lower bounds.
* `Cslib.Circuits.Monotone.exists_strongly_exponential_monotone_family`: strongly exponential
  monotone span-program and monotone formula size lower bounds, and linear monotone formula depth,
  monotone Karchmer–Wigderson communication complexity, and monotone circuit depth lower bounds,
  uniformly over all fields of characteristic other than two, from expander Tseitin formulas.
-/

public section

open scoped Matrix
open Finset MvPolynomial Cslib.BitString Cslib.Communication Cslib.Logic.PL
open Cslib.Logic.PL.Algebraic

namespace Cslib.Circuits

/-! ### Monotone span program size, separation, and combinators -/

namespace MonotoneSpanProgram

section Combinators

variable {K Party : Type*}

/-- The total number of rows (size) of a monotone span program over a finite party type. -/
@[expose] def size [Fintype Party] (P : MonotoneSpanProgram K Party) : ℕ :=
  ∑ i : Party, P.rowDim i

/-- The support of a Boolean input: the finite set of coordinates equal to `true`. -/
@[expose] def bitSupport {ι : Type*} [Fintype ι] (x : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => x i = true

@[simp] theorem mem_bitSupport {ι : Type*} [Fintype ι] {x : ι → Bool} {i : ι} :
    i ∈ bitSupport x ↔ x i = true := by
  simp [bitSupport]

@[simp] theorem bitSupport_false {ι : Type*} [Fintype ι] :
    bitSupport (fun _ : ι => false) = ∅ := by
  ext i
  simp

/-- The empty monotone span program, with zero rows, accepting no coalition. -/
@[expose] def empty : MonotoneSpanProgram K Party where
  tailDim := 0
  rowDim _ := 0
  matrix _ := Fin.elim0

@[simp] theorem size_empty [Fintype Party] : (empty (K := K) (Party := Party)).size = 0 := by
  simp [size, empty]

/-- The single-variable monotone span program accepting precisely coalitions containing `i`. -/
@[expose] def var [One K] [DecidableEq Party] (i : Party) : MonotoneSpanProgram K Party where
  tailDim := 0
  rowDim j := if j = i then 1 else 0
  matrix _ _ _ := 1

@[simp] theorem size_var [One K] [Fintype Party] [DecidableEq Party] (i : Party) :
    (var (K := K) i).size = 1 := by
  simp [size, var]

/-- Disjunction of two monotone span programs: shares the target column and places the auxiliary
columns in disjoint blocks, keeping size additive. -/
@[expose] def or [Zero K] (P Q : MonotoneSpanProgram K Party) : MonotoneSpanProgram K Party where
  tailDim := P.tailDim + Q.tailDim
  rowDim i := P.rowDim i + Q.rowDim i
  matrix i :=
    Fin.addCases
      (fun r₁ => Fin.cases (P.matrix i r₁ 0)
        (Fin.addCases (fun c₁ => P.matrix i r₁ c₁.succ) (fun _ => 0)))
      (fun r₂ => Fin.cases (Q.matrix i r₂ 0)
        (Fin.addCases (fun _ => 0) (fun c₂ => Q.matrix i r₂ c₂.succ)))

@[simp] theorem size_or [Zero K] [Fintype Party] (P Q : MonotoneSpanProgram K Party) :
    (P.or Q).size = P.size + Q.size := by
  simp [size, or, Finset.sum_add_distrib]

/-- Conjunction of two monotone span programs: introduces one fresh splitting coordinate so that
combining to `e₀` forces both `P` and `Q` to combine to their respective targets, keeping size
additive. -/
@[expose] def and [Zero K] [Neg K] (P Q : MonotoneSpanProgram K Party) :
    MonotoneSpanProgram K Party where
  tailDim := (P.tailDim + Q.tailDim) + 1
  rowDim i := P.rowDim i + Q.rowDim i
  matrix i :=
    Fin.addCases
      (fun r₁ => Fin.cases 0
        (Fin.cases (P.matrix i r₁ 0)
          (Fin.addCases (fun c₁ => P.matrix i r₁ c₁.succ) (fun _ => 0))))
      (fun r₂ => Fin.cases (Q.matrix i r₂ 0)
        (Fin.cases (-Q.matrix i r₂ 0)
          (Fin.addCases (fun _ => 0) (fun c₂ => Q.matrix i r₂ c₂.succ))))

@[simp] theorem size_and [Zero K] [Neg K] [Fintype Party] (P Q : MonotoneSpanProgram K Party) :
    (P.and Q).size = P.size + Q.size := by
  simp [size, and, Finset.sum_add_distrib]

variable [Field K]

/-- A monotone span program separates `U` from `V` when it accepts the support of every input in
`U` and rejects the support of every input in `V`. -/
@[expose] def Separates [Fintype Party] (P : MonotoneSpanProgram K Party)
    (U V : Set (Party → Bool)) : Prop :=
  (∀ x ∈ U, P.Accepts (bitSupport x)) ∧ ∀ y ∈ V, ¬ P.Accepts (bitSupport y)

/-- A monotone span program computes a Boolean function `f` when it accepts `bitSupport x` iff
`f x = true`. -/
@[expose] def Computes [Fintype Party] (P : MonotoneSpanProgram K Party)
    (f : (Party → Bool) → Bool) : Prop :=
  ∀ x, P.Accepts (bitSupport x) ↔ f x = true

theorem Computes.separates [Fintype Party] {P : MonotoneSpanProgram K Party}
    {f : (Party → Bool) → Bool} (h : P.Computes f) :
    P.Separates {x | f x = true} {y | f y = false} :=
  ⟨fun x hx => (h x).2 hx, fun y hy hacc => by
    have := (h y).1 hacc
    rw [hy] at this
    exact Bool.false_ne_true this⟩

theorem Separates.mono [Fintype Party] {P : MonotoneSpanProgram K Party}
    {U V U' V' : Set (Party → Bool)} (h : P.Separates U V) (hU : U' ⊆ U) (hV : V' ⊆ V) :
    P.Separates U' V' :=
  ⟨fun x hx => h.1 x (hU hx), fun y hy => h.2 y (hV hy)⟩

theorem not_accepts_empty_program (s : Finset Party) : ¬ (empty (K := K)).Accepts s := by
  rw [accepts_iff_exists_vecMul]
  rintro ⟨w, hw⟩
  have hzero : ∑ i : s, w i ᵥ* (empty (K := K)).matrix i.1 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    exact Finset.sum_eq_zero fun r _ => Fin.elim0 r
  exact (empty (K := K)).target_ne_zero (hw.symm.trans hzero)

theorem accepts_var_iff [DecidableEq Party] (i : Party) (s : Finset Party) :
    (var (K := K) i).Accepts s ↔ i ∈ s := by
  rw [accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    by_contra hi
    have hzero : ∑ j : s, w j ᵥ* (var (K := K) i).matrix j.1 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
      ext c
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : r.val < (var (K := K) i).rowDim j.1 := r.isLt
      simp [var, hne] at this
    exact (var (K := K) i).target_ne_zero (hw.symm.trans hzero)
  · intro hi
    let w : (j : s) → Fin ((var (K := K) i).rowDim j.1) → K :=
      fun j _ => if j.1 = i then 1 else 0
    refine ⟨w, ?_⟩
    ext c
    fin_cases c
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : s)]
    · change ∑ _ : Fin (if i = i then 1 else 0), (if i = i then (1 : K) else 0) * 1 =
        (var (K := K) i).target 0
      simp
    · intro j _ hji
      have hne : j.1 ≠ i := fun h => hji (Subtype.ext h)
      simp [w, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

theorem accepts_or_iff (P Q : MonotoneSpanProgram K Party) (s : Finset Party) :
    (P.or Q).Accepts s ↔ P.Accepts s ∨ Q.Accepts s := by
  constructor
  · intro hor
    by_contra h
    push Not at h
    obtain ⟨vP, hvP0, hvP⟩ := P.exists_nullVector_of_not_accepts h.1
    obtain ⟨vQ, hvQ0, hvQ⟩ := Q.exists_nullVector_of_not_accepts h.2
    let v : Fin ((P.or Q).tailDim + 1) → K :=
      Fin.cases (1 : K) (Fin.addCases (fun c₁ => vP c₁.succ) (fun c₂ => vQ c₂.succ))
    have hv0 : v 0 = 1 := Fin.cases_zero
    refine (P.or Q).not_accepts_of_exists_nullVector v hv0 (fun i hi => ?_) hor
    ext r
    refine Fin.addCases (m := P.rowDim i) (n := Q.rowDim i) (fun r₁ => ?_) (fun r₂ => ?_) r
    · have hrow := congrFun (hvP i hi) r₁
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply] at hrow ⊢
      change (P.or Q).matrix i (Fin.castAdd (Q.rowDim i) r₁) 0 * v 0 +
          ∑ c : Fin (P.tailDim + Q.tailDim),
            (P.or Q).matrix i (Fin.castAdd (Q.rowDim i) r₁) c.succ * v c.succ = 0
      rw [Fin.sum_univ_add]
      simp only [or, v, Fin.addCases_left, Fin.addCases_right, Fin.cases_succ,
        zero_mul, Finset.sum_const_zero, add_zero]
      rwa [hvP0] at hrow
    · have hrow := congrFun (hvQ i hi) r₂
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply] at hrow ⊢
      change (P.or Q).matrix i (Fin.natAdd (P.rowDim i) r₂) 0 * v 0 +
          ∑ c : Fin (P.tailDim + Q.tailDim),
            (P.or Q).matrix i (Fin.natAdd (P.rowDim i) r₂) c.succ * v c.succ = 0
      rw [Fin.sum_univ_add]
      simp only [or, v, Fin.addCases_left, Fin.addCases_right, Fin.cases_succ,
        zero_mul, Finset.sum_const_zero, zero_add]
      rwa [hvQ0] at hrow
  · rintro (hP | hQ)
    · rw [accepts_iff_exists_vecMul] at hP ⊢
      obtain ⟨w, hw⟩ := hP
      refine ⟨fun i => Fin.addCases (w i) (fun _ => 0), ?_⟩
      ext c
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      have hcol :
          ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
            Fin.addCases (w i) (fun _ => 0) r * (P.or Q).matrix i.1 r c =
          ∑ i : s, ∑ r₁ : Fin (P.rowDim i.1),
            w i r₁ * (P.or Q).matrix i.1 (Fin.castAdd (Q.rowDim i.1) r₁) c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
          add_zero]
      change ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
        Fin.addCases (w i) (fun _ => 0) r * (P.or Q).matrix i.1 r c = (P.or Q).target c
      rw [hcol]
      dsimp only [or, target]
      refine Fin.cases (n := P.tailDim + Q.tailDim) ?_ (fun c' => ?_) c
      · have h0 := congrFun hw 0
        simp only [Fin.addCases_left, Fin.cases_zero, Pi.single_eq_same]
        simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using h0
      · refine Fin.addCases (m := P.tailDim) (n := Q.tailDim) (fun c₁ => ?_) (fun c₂ => ?_) c'
        · have hc₁ := congrFun hw c₁.succ
          simp only [Fin.addCases_left, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using hc₁
        · simp
    · rw [accepts_iff_exists_vecMul] at hQ ⊢
      obtain ⟨w, hw⟩ := hQ
      refine ⟨fun i => Fin.addCases (fun _ => 0) (w i), ?_⟩
      ext c
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
      have hcol :
          ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
            Fin.addCases (fun _ => 0) (w i) r * (P.or Q).matrix i.1 r c =
          ∑ i : s, ∑ r₂ : Fin (Q.rowDim i.1),
            w i r₂ * (P.or Q).matrix i.1 (Fin.natAdd (P.rowDim i.1) r₂) c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
          zero_add]
      change ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
        Fin.addCases (fun _ => 0) (w i) r * (P.or Q).matrix i.1 r c = (P.or Q).target c
      rw [hcol]
      dsimp only [or, target]
      refine Fin.cases (n := P.tailDim + Q.tailDim) ?_ (fun c' => ?_) c
      · have h0 := congrFun hw 0
        simp only [Fin.addCases_right, Fin.cases_zero, Pi.single_eq_same]
        simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using h0
      · refine Fin.addCases (m := P.tailDim) (n := Q.tailDim) (fun c₁ => ?_) (fun c₂ => ?_) c'
        · simp
        · have hc₂ := congrFun hw c₂.succ
          simp only [Fin.addCases_right, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _)] using hc₂

theorem accepts_and_iff (P Q : MonotoneSpanProgram K Party) (s : Finset Party) :
    (P.and Q).Accepts s ↔ P.Accepts s ∧ Q.Accepts s := by
  rw [accepts_iff_exists_vecMul, accepts_iff_exists_vecMul, accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    let wP : (i : s) → Fin (P.rowDim i.1) → K := fun i r₁ => w i (Fin.castAdd (Q.rowDim i.1) r₁)
    let wQ : (i : s) → Fin (Q.rowDim i.1) → K := fun i r₂ => w i (Fin.natAdd (P.rowDim i.1) r₂)
    have hsplit (c : Fin ((P.and Q).tailDim + 1)) :
        ∑ i : s, ∑ r : Fin ((P.and Q).rowDim i.1), w i r * (P.and Q).matrix i.1 r c =
        (∑ i : s, ∑ r₁ : Fin (P.rowDim i.1),
          wP i r₁ * (P.and Q).matrix i.1 (Fin.castAdd (Q.rowDim i.1) r₁) c) +
        (∑ i : s, ∑ r₂ : Fin (Q.rowDim i.1),
          wQ i r₂ * (P.and Q).matrix i.1 (Fin.natAdd (P.rowDim i.1) r₂) c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1), w i r * (P.and Q).matrix i.1 r c = _
      rw [Fin.sum_univ_add]
    let c0 : Fin ((P.and Q).tailDim + 1) := (0 : Fin ((P.tailDim + Q.tailDim) + 1 + 1))
    let cStar : Fin ((P.and Q).tailDim + 1) :=
      Fin.succ (0 : Fin ((P.tailDim + Q.tailDim) + 1))
    have hcStar_ne : cStar ≠ 0 := Fin.succ_ne_zero _
    have h0 := congrFun hw c0
    have h1 := congrFun hw cStar
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct] at h0 h1
    rw [show c0 = 0 from rfl, target_zero] at h0
    rw [target, Pi.single_eq_of_ne hcStar_ne] at h1
    rw [hsplit] at h0 h1
    have hQ0 : ∑ i : s, ∑ r₂ : Fin (Q.rowDim i.1), wQ i r₂ * Q.matrix i.1 r₂ 0 = 1 := by
      have h0' :
          (∑ i : s, ∑ r₁ : Fin (P.rowDim i.1), wP i r₁ * 0) +
          (∑ i : s, ∑ r₂ : Fin (Q.rowDim i.1), wQ i r₂ * Q.matrix i.1 r₂ 0) = 1 := by
        rw [← h0]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r₁ _ => ?_
          congr 1
          dsimp only [and]
          rw [Fin.addCases_left]
          rfl
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r₂ _ => ?_
          congr 1
          dsimp only [and]
          rw [Fin.addCases_right]
          rfl
      simpa using h0'
    have hP0 : ∑ i : s, ∑ r₁ : Fin (P.rowDim i.1), wP i r₁ * P.matrix i.1 r₁ 0 = 1 := by
      dsimp only [cStar, and] at h1
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_succ, Fin.cases_zero,
        mul_neg, Finset.sum_neg_distrib, hQ0] at h1
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
    refine ⟨⟨wP, ?_⟩, ⟨wQ, ?_⟩⟩
    · ext c
      refine Fin.cases ?_ (fun c₁ => ?_) c
      · simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using hP0
      · let cCol : Fin ((P.and Q).tailDim + 1) :=
          Fin.succ (Fin.succ (Fin.castAdd Q.tailDim c₁))
        have hcCol_ne : cCol ≠ 0 := Fin.succ_ne_zero _
        have hc := congrFun hw cCol
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct] at hc ⊢
        rw [target, Pi.single_eq_of_ne hcCol_ne] at hc
        rw [target, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
        rw [hsplit] at hc
        dsimp only [cCol, and] at hc
        simpa only [Fin.addCases_left, Fin.addCases_right, Fin.cases_succ, mul_zero,
          Finset.sum_const_zero, add_zero] using hc
    · ext c
      refine Fin.cases ?_ (fun c₂ => ?_) c
      · simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using hQ0
      · let cCol : Fin ((P.and Q).tailDim + 1) :=
          Fin.succ (Fin.succ (Fin.natAdd P.tailDim c₂))
        have hcCol_ne : cCol ≠ 0 := Fin.succ_ne_zero _
        have hc := congrFun hw cCol
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct] at hc ⊢
        rw [target, Pi.single_eq_of_ne hcCol_ne] at hc
        rw [target, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
        rw [hsplit] at hc
        dsimp only [cCol, and] at hc
        simpa only [Fin.addCases_left, Fin.addCases_right, Fin.cases_succ, mul_zero,
          Finset.sum_const_zero, zero_add] using hc
  · rintro ⟨⟨wP, hwP⟩, ⟨wQ, hwQ⟩⟩
    refine ⟨fun i => Fin.addCases (wP i) (wQ i), ?_⟩
    ext c
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
    have hsplit :
        ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
          Fin.addCases (wP i) (wQ i) r * (P.and Q).matrix i.1 r c =
        (∑ i : s, ∑ r₁ : Fin (P.rowDim i.1),
          wP i r₁ * (P.and Q).matrix i.1 (Fin.castAdd (Q.rowDim i.1) r₁) c) +
        (∑ i : s, ∑ r₂ : Fin (Q.rowDim i.1),
          wQ i r₂ * (P.and Q).matrix i.1 (Fin.natAdd (P.rowDim i.1) r₂) c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
    change ∑ i : s, ∑ r : Fin (P.rowDim i.1 + Q.rowDim i.1),
      Fin.addCases (wP i) (wQ i) r * (P.and Q).matrix i.1 r c = (P.and Q).target c
    rw [hsplit]
    dsimp only [and, target]
    refine Fin.cases (n := (P.tailDim + Q.tailDim) + 1) ?_ (fun c' => ?_) c
    · have hQ0 := congrFun hwQ 0
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] at hQ0
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, mul_zero,
        Finset.sum_const_zero, zero_add, Pi.single_eq_same]
      exact hQ0
    · refine Fin.cases (n := P.tailDim + Q.tailDim) ?_ (fun c'' => ?_) c'
      · have hP0 := congrFun hwP 0
        have hQ0 := congrFun hwQ 0
        simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
          Pi.single_eq_same] at hP0 hQ0
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_succ, Fin.cases_zero,
          mul_neg, Finset.sum_neg_distrib, hP0, hQ0, add_neg_cancel,
          Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      · refine Fin.addCases (m := P.tailDim) (n := Q.tailDim) (fun c₁ => ?_) (fun c₂ => ?_) c''
        · have hPc₁ := congrFun hwP c₁.succ
          simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at hPc₁
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_succ, mul_zero,
            Finset.sum_const_zero, add_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          exact hPc₁
        · have hQc₂ := congrFun hwQ c₂.succ
          simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, target,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _)] at hQc₂
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_succ, mul_zero,
            Finset.sum_const_zero, zero_add, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
          exact hQc₂

end Combinators

end MonotoneSpanProgram

/-! ### Simulating monotone formulas and bounded-depth circuits by span programs -/

namespace Monotone

section FormulaAndCircuitSimulation

variable {K : Type*} [Field K] {N : ℕ}

private theorem exists_option_monotoneSpanProgram_of_formula (F : Formula Monotone.signature N) :
    ∃ o : Option (MonotoneSpanProgram K (Fin N)),
      match o with
      | none => ∀ x, F.eval Monotone.interpretation x = true
      | some P => (∀ x, P.Accepts (MonotoneSpanProgram.bitSupport x) ↔
          F.eval Monotone.interpretation x = true) ∧ P.size ≤ F.leafSize := by
  induction F with
  | input i =>
    refine ⟨some (MonotoneSpanProgram.var i), fun x => ?_, by simp⟩
    simp [MonotoneSpanProgram.accepts_var_iff]
  | gate op args ih =>
    cases op with
    | const b =>
      cases b with
      | false =>
        refine ⟨some MonotoneSpanProgram.empty, fun x => ?_, by simp⟩
        simp [MonotoneSpanProgram.not_accepts_empty_program]
      | true =>
        exact ⟨none, fun _ => rfl⟩
    | or =>
      obtain ⟨o₀, ho₀⟩ := ih 0
      obtain ⟨o₁, ho₁⟩ := ih 1
      have hleaf :
          (Formula.gate (σ := Monotone.signature) Op.or args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize, Fin.sum_univ_two]
      rcases o₀ with _ | P₀
      · refine ⟨none, fun x => ?_⟩
        simp [ho₀ x]
      · rcases o₁ with _ | P₁
        · refine ⟨none, fun x => ?_⟩
          simp [ho₁ x]
        · refine ⟨some (P₀.or P₁), fun x => ?_, ?_⟩
          · rw [MonotoneSpanProgram.accepts_or_iff, ho₀.1 x, ho₁.1 x]
            simp
          · rw [MonotoneSpanProgram.size_or, hleaf]
            exact Nat.add_le_add ho₀.2 ho₁.2
    | and =>
      obtain ⟨o₀, ho₀⟩ := ih 0
      obtain ⟨o₁, ho₁⟩ := ih 1
      have hleaf :
          (Formula.gate (σ := Monotone.signature) Op.and args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize, Fin.sum_univ_two]
      rcases o₀ with _ | P₀
      · rcases o₁ with _ | P₁
        · refine ⟨none, fun x => ?_⟩
          simp [ho₀ x, ho₁ x]
        · refine ⟨some P₁, fun x => ?_, ?_⟩
          · rw [ho₁.1 x]
            simp [ho₀ x]
          · rw [hleaf]
            omega
      · rcases o₁ with _ | P₁
        · refine ⟨some P₀, fun x => ?_, ?_⟩
          · rw [ho₀.1 x]
            simp [ho₁ x]
          · rw [hleaf]
            omega
        · refine ⟨some (P₀.and P₁), fun x => ?_, ?_⟩
          · rw [MonotoneSpanProgram.accepts_and_iff, ho₀.1 x, ho₁.1 x]
            simp
          · rw [MonotoneSpanProgram.size_and, hleaf]
            exact Nat.add_le_add ho₀.2 ho₁.2

/-- Every monotone formula that evaluates to `false` on at least one input is computed by a monotone
span program over `K` whose size is at most the formula's leaf size. -/
theorem exists_monotoneSpanProgram_of_formula {F : Formula Monotone.signature N}
    {y₀ : BitString N} (hy₀ : F.eval Monotone.interpretation y₀ = false) :
    ∃ P : MonotoneSpanProgram K (Fin N),
      P.Computes (F.eval Monotone.interpretation) ∧ P.size ≤ F.leafSize := by
  obtain ⟨o, ho⟩ := exists_option_monotoneSpanProgram_of_formula (K := K) F
  rcases o with _ | P
  · exact absurd (ho y₀) (by simp [hy₀])
  · exact ⟨P, ho.1, ho.2⟩

/-- Every monotone formula has leaf size at most `2 ^ depthWith binaryCost`. -/
theorem leafSize_le_two_pow_depthWith_binaryCost (F : Formula Monotone.signature N) :
    F.leafSize ≤ 2 ^ F.depthWith Monotone.binaryCost := by
  induction F with
  | input => simp
  | gate op args ih =>
    cases op with
    | const => simp
    | and | or =>
      have hleaf :
          (Formula.gate (σ := Monotone.signature) _ args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize, Fin.sum_univ_two]
      have hdepth :
          (Formula.gate (σ := Monotone.signature) _ args).depthWith Monotone.binaryCost =
          max ((args 0).depthWith Monotone.binaryCost)
            ((args 1).depthWith Monotone.binaryCost) + 1 := by
        simp [Formula.depthWith, Fin.univ_succ, Monotone.binaryCost]
      rw [hleaf, hdepth, pow_succ, mul_two]
      exact Nat.add_le_add
        ((ih 0).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)))
        ((ih 1).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _)))

/-- Every operation in the monotone basis has arity at most `2`. -/
theorem fanInAtMost_two_monotoneCircuit {m : ℕ} (C : Circuit Monotone.signature N m) :
    C.FanInAtMost 2 := by
  have hp : ∀ {g : ℕ} (p : Program Monotone.signature N g), p.FanInAtMost 2 := by
    intro g p
    induction p with
    | empty => trivial
    | gate p line ih =>
      refine ⟨ih, ?_⟩
      cases line.op <;> simp
  exact hp C.program

/-- Every single-output monotone circuit that evaluates to `false` on at least one input yields a
monotone span program over `K` computing the same function with size at most `2 ^ C.depth`. -/
theorem exists_monotoneSpanProgram_of_circuit_depth {C : Circuit Monotone.signature N 1}
    {y₀ : BitString N} (hy₀ : C.eval Monotone.interpretation y₀ 0 = false) :
    ∃ P : MonotoneSpanProgram K (Fin N),
      P.Computes (fun x => C.eval Monotone.interpretation x 0) ∧ P.size ≤ 2 ^ C.depth := by
  have hF : (C.toFormula 0).eval Monotone.interpretation y₀ = false := by
    simpa [Circuit.eval_toFormula] using hy₀
  obtain ⟨P, hP, hPsize⟩ := exists_monotoneSpanProgram_of_formula (K := K) hF
  refine ⟨P, fun x => by simpa [Circuit.eval_toFormula] using hP x, ?_⟩
  have hleaf : (C.toFormula 0).leafSize ≤ 2 ^ (C.toFormula 0).depth :=
    Formula.leafSize_le_pow_depth (C.fanInAtMost_toFormula 0 (fanInAtMost_two_monotoneCircuit C))
  exact hPsize.trans (hleaf.trans (Nat.pow_le_pow_right two_pos (C.depth_toFormula_le 0)))

private def lineBefore {σ : Signature} {n : ℕ} :
    {g : ℕ} → Program σ n g → (j : Fin g) → Line σ n j
  | _, .empty, j => j.elim0
  | _, .gate p line, j =>
    Fin.lastCases line (fun k => lineBefore p k) j

private def evalWire {σ : Signature} {U : Type*} {n g : ℕ}
    (I : Interpretation σ U) (p : Program σ n g) (j : Fin g) (w : Wire n j) (x : Fin n → U) : U :=
  match w with
  | .input i => x i
  | .gate k => p.eval I x (Fin.castLE j.isLt.le k)

private theorem eval_lineBefore {σ : Signature} {U : Type*} {n : ℕ}
    (I : Interpretation σ U) :
    ∀ {g : ℕ} (p : Program σ n g) (x : Fin n → U) (j : Fin g),
      p.eval I x j =
        I (lineBefore p j).op (fun a => evalWire I p j ((lineBefore p j).wires a) x) := by
  intro g p x
  induction p with
  | empty => intro j; exact j.elim0
  | @gate g p line ih =>
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Program.eval_gate_last]
      have hlb : lineBefore (p.gate line) (Fin.last g) = line := Fin.lastCases_last
      rw [hlb]
      simp only [Line.eval]
      congr 1
      funext a
      simp only [Function.comp_apply, evalWire]
      cases hw : line.wires a with
      | input i => rfl
      | gate k =>
        dsimp only [Wire.elim]
        have hcast : Fin.castLE (Fin.last g).isLt.le k = k.castSucc := Fin.ext rfl
        rw [hcast, Program.eval_gate_castSucc]
    · rw [Program.eval_gate_castSucc, ih k]
      have hlb : lineBefore (p.gate line) k.castSucc = lineBefore p k := Fin.lastCases_castSucc k
      rw [hlb]
      congr 1
      funext a
      simp only [evalWire]
      cases (lineBefore p k).wires a with
      | input i => rfl
      | gate m =>
        dsimp only
        have hcast : Fin.castLE k.castSucc.isLt.le m = (Fin.castLE k.isLt.le m).castSucc :=
          Fin.ext rfl
        rw [hcast, Program.eval_gate_castSucc]

private def wireToNode {g : ℕ} : Wire N g → Fin g ⊕ Fin N
  | .input i => .inr i
  | .gate k => .inl k

private def monotoneLineProto {g : ℕ} (evalWire : Wire N g → BitString N → Bool)
    (line : Line Monotone.signature N g) :
    Protocol (BitString N) (BitString N) (Option (Fin g ⊕ Fin N)) :=
  match line with
  | ⟨.const _, _⟩ => .output none
  | ⟨.and, wires⟩ =>
    .bob (fun y => evalWire (wires 0) y)
      (.output (some (wireToNode (wires 0))))
      (.output (some (wireToNode (wires 1))))
  | ⟨.or, wires⟩ =>
    .alice (fun x => evalWire (wires 0) x)
      (.output (some (wireToNode (wires 1))))
      (.output (some (wireToNode (wires 0))))

private theorem depth_monotoneLineProto_le {g : ℕ} (evalWire : Wire N g → BitString N → Bool)
    (line : Line Monotone.signature N g) :
    (monotoneLineProto evalWire line).depth ≤ 1 := by
  rcases line with ⟨op, wires⟩
  cases op <;> simp [monotoneLineProto, Protocol.depth]

/-- Translating a monotone circuit separating `U` from `V` into a monotone Karchmer–Wigderson
dag-like protocol with `C.size` inner nodes and communication complexity at most `3`. Together with
`Cslib.Communication.DagProtocol.Solves.exists_monotone_circuit`, this links monotone circuits
and monotone Karchmer–Wigderson dag-like protocols. -/
theorem exists_dagProtocol_of_monotoneCircuit {U V : Set (BitString N)}
    (C : Circuit Monotone.signature N 1)
    (hU : ∀ x ∈ U, C.eval Monotone.interpretation x 0 = true)
    (hV : ∀ y ∈ V, C.eval Monotone.interpretation y 0 = false) :
    ∃ P : DagProtocol (BitString N) (BitString N) (Fin N) C.size,
      P.Solves ExceedsAt U V ∧ P.depth ≤ 3 := by
  let wireVal (j : Fin C.size) (w : Wire N j) (z : BitString N) : Bool :=
    evalWire Monotone.interpretation C.program j w z
  let stepProto (j : Fin C.size) :
      Protocol (BitString N) (BitString N) (Option (Fin j ⊕ Fin N)) :=
    let gateVal (z : BitString N) : Bool := C.program.eval Monotone.interpretation z j
    .alice gateVal (.output none)
      (.bob gateVal (monotoneLineProto (wireVal j) (lineBefore C.program j)) (.output none))
  let P : DagProtocol (BitString N) (BitString N) (Fin N) C.size :=
    { step := stepProto, root := wireToNode (C.outputs 0) }
  have hstep_consistent (j : Fin C.size) (x y : BitString N) :
      (stepProto j).run x y ≠ none ↔
        C.program.eval Monotone.interpretation x j = true ∧
        C.program.eval Monotone.interpretation y j = false := by
    dsimp only [stepProto]
    cases hx : C.program.eval Monotone.interpretation x j
    · simp [Protocol.run, hx]
    · cases hy : C.program.eval Monotone.interpretation y j
      · simp only [Protocol.run, hx, hy, Bool.cond_true, Bool.cond_false, and_self, iff_true]
        have hevalx := eval_lineBefore Monotone.interpretation C.program x j
        have hevaly := eval_lineBefore Monotone.interpretation C.program y j
        rcases hline : lineBefore C.program j with ⟨op, wires⟩
        rw [hline] at hevalx hevaly
        cases op with
        | const b =>
          simp only [Monotone.interpretation_const] at hevalx hevaly
          exact absurd (hx.symm.trans (hevalx.trans (hevaly.symm.trans hy))) (by decide)
        | and =>
          dsimp only [monotoneLineProto, Protocol.run]
          cases wireVal j (wires 0) y <;> simp
        | or =>
          dsimp only [monotoneLineProto, Protocol.run]
          cases wireVal j (wires 0) x <;> simp
      · simp [Protocol.run, hy]
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy
    have hx0 := hU x hx
    have hy0 := hV y hy
    simp only [Circuit.eval, Function.comp_apply] at hx0 hy0
    change P.Consistent ExceedsAt (wireToNode (C.outputs 0)) x y
    cases hout : C.outputs 0 with
    | input i =>
      rw [hout] at hx0 hy0
      exact ⟨hx0, hy0⟩
    | gate k =>
      rw [hout] at hx0 hy0
      exact (hstep_consistent k x y).2 ⟨hx0, hy0⟩
  · intro j x _ y _ t ht
    have hcons : C.program.eval Monotone.interpretation x j = true ∧
        C.program.eval Monotone.interpretation y j = false :=
      (hstep_consistent j x y).1 (by rw [ht]; exact Option.some_ne_none t)
    have hargNode (w : Wire N j) (hwx : wireVal j w x = true) (hwy : wireVal j w y = false) :
        P.Consistent ExceedsAt (DagProtocol.node j (wireToNode w)) x y := by
      cases w with
      | input i => exact ⟨hwx, hwy⟩
      | gate k =>
        simp only [wireToNode, DagProtocol.node_inl, DagProtocol.consistent_inl, P]
        exact (hstep_consistent _ x y).2 ⟨hwx, hwy⟩
    have hxline := eval_lineBefore Monotone.interpretation C.program x j
    have hyline := eval_lineBefore Monotone.interpretation C.program y j
    dsimp only [P, stepProto] at ht
    simp only [Protocol.run, hcons.1, hcons.2, Bool.cond_true, Bool.cond_false] at ht
    rcases hline : lineBefore C.program j with ⟨op, wires⟩
    rw [hline] at ht hxline hyline
    cases op with
    | const b =>
      simp [monotoneLineProto] at ht
    | and =>
      dsimp only at hxline hyline
      rw [Monotone.interpretation_and] at hxline hyline
      have hx_and : (wireVal j (wires 0) x && wireVal j (wires 1) x) = true :=
        hxline.symm.trans hcons.1
      have hy_and : (wireVal j (wires 0) y && wireVal j (wires 1) y) = false :=
        hyline.symm.trans hcons.2
      have hx' : wireVal j (wires 0) x = true ∧ wireVal j (wires 1) x = true :=
        Bool.and_eq_true_iff.1 hx_and
      have hy' : wireVal j (wires 0) y = false ∨ wireVal j (wires 1) y = false :=
        Bool.and_eq_false_iff.1 hy_and
      cases hy0 : wireVal j (wires 0) y with
      | false =>
        simp only [monotoneLineProto, Protocol.run, hy0, Bool.cond_false, Option.some.injEq] at ht
        subst ht
        exact hargNode _ hx'.1 hy0
      | true =>
        simp only [monotoneLineProto, Protocol.run, hy0, Bool.cond_true, Option.some.injEq] at ht
        subst ht
        exact hargNode _ hx'.2 (hy'.resolve_left (by simp [hy0]))
    | or =>
      dsimp only at hxline hyline
      rw [Monotone.interpretation_or] at hxline hyline
      have hx_or : (wireVal j (wires 0) x || wireVal j (wires 1) x) = true :=
        hxline.symm.trans hcons.1
      have hy_or : (wireVal j (wires 0) y || wireVal j (wires 1) y) = false :=
        hyline.symm.trans hcons.2
      have hx' : wireVal j (wires 0) x = true ∨ wireVal j (wires 1) x = true :=
        Bool.or_eq_true_iff.1 hx_or
      have hy' : wireVal j (wires 0) y = false ∧ wireVal j (wires 1) y = false :=
        Bool.or_eq_false_iff.1 hy_or
      cases hx0 : wireVal j (wires 0) x with
      | false =>
        simp only [monotoneLineProto, Protocol.run, hx0, Bool.cond_false, Option.some.injEq] at ht
        subst ht
        exact hargNode _ (hx'.resolve_left (by simp [hx0])) hy'.2
      | true =>
        simp only [monotoneLineProto, Protocol.run, hx0, Bool.cond_true, Option.some.injEq] at ht
        subst ht
        exact hargNode _ hx0 hy'.1
  · refine Finset.sup_le fun j _ => ?_
    dsimp only [P, stepProto]
    have h1 := depth_monotoneLineProto_le (wireVal j) (lineBefore C.program j)
    simp only [Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output]
    omega

end FormulaAndCircuitSimulation

/-! ### Karchmer–Wigderson matrix partitions and the rank-measure lower bound -/

section RankMeasure

variable {K : Type*} [Field K] {α β : Type*} [Fintype β] {N : ℕ}

/-- A finite sum of matrices over a field has rank at most the sum of their ranks. -/
theorem rank_finsetSum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix α β K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Multiplying a matrix on both sides by diagonal matrices does not increase its rank. -/
theorem rank_diagonal_mul_diagonal_le [Fintype α] [DecidableEq α] [DecidableEq β]
    (u : α → K) (M : Matrix α β K) (v : β → K) :
    (Matrix.diagonal u * M * Matrix.diagonal v).rank ≤ M.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Monotone span program to Karchmer–Wigderson matrix partition.** Any monotone span program `P`
separating `a '' univ` from `b '' univ` induces matrices `A i` (`i : Fin N`) supported on
`ExceedsAt (a x) (b y) i`, summing to the all-ones matrix, with `∑ i, (A i).rank ≤ P.size`. -/
theorem exists_kwMatrixPartition_of_spanProgram (P : MonotoneSpanProgram K (Fin N))
    (a : α → BitString N) (b : β → BitString N)
    (ha : ∀ x, P.Accepts (MonotoneSpanProgram.bitSupport (a x)))
    (hb : ∀ y, ¬ P.Accepts (MonotoneSpanProgram.bitSupport (b y))) :
    ∃ A : Fin N → Matrix α β K,
      (∀ i x y, A i x y ≠ 0 → ExceedsAt (a x) (b y) i) ∧
      (∀ x y, ∑ i : Fin N, A i x y = 1) ∧
      (∀ i, (A i).rank ≤ P.rowDim i) ∧
      ∑ i : Fin N, (A i).rank ≤ P.size := by
  classical
  choose w hw using fun x => (P.accepts_iff_exists_vecMul _).1 (ha x)
  choose v hv0 hv using fun y => P.exists_nullVector_of_not_accepts (hb y)
  let u : (i : Fin N) → Fin (P.rowDim i) → α → K := fun i r x =>
    if hx : i ∈ MonotoneSpanProgram.bitSupport (a x) then w x ⟨i, hx⟩ r else 0
  let t : (i : Fin N) → Fin (P.rowDim i) → β → K := fun i r y =>
    (P.matrix i *ᵥ v y) r
  let A : Fin N → Matrix α β K := fun i =>
    Matrix.of fun x y => ∑ r : Fin (P.rowDim i), u i r x * t i r y
  have hu_zero : ∀ i x r, a x i ≠ true → u i r x = 0 := by
    intro i x r hax
    simp [u, hax]
  have hsupp : ∀ i x y, A i x y ≠ 0 → ExceedsAt (a x) (b y) i := by
    intro i x y hne
    by_contra hnot
    apply hne
    change ∑ r : Fin (P.rowDim i), u i r x * t i r y = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hax : a x i = true
    · have hby : b y i = true := by
        cases h : b y i
        · exact (hnot ⟨hax, h⟩).elim
        · rfl
      have hnull := congrFun (hv y i (MonotoneSpanProgram.mem_bitSupport.2 hby)) r
      simp [t, hnull]
    · rw [hu_zero i x r hax, zero_mul]
  have hsum : ∀ x y, ∑ i : Fin N, A i x y = 1 := by
    intro x y
    have hdot : dotProduct P.target (v y) = 1 := by
      rw [MonotoneSpanProgram.target, single_one_dotProduct, hv0 y]
    rw [← hdot, ← hw x, sum_dotProduct]
    change ∑ i : Fin N, ∑ r : Fin (P.rowDim i), u i r x * t i r y = _
    rw [← Finset.sum_subset (Finset.subset_univ (MonotoneSpanProgram.bitSupport (a x)))]
    · rw [← Finset.sum_coe_sort (MonotoneSpanProgram.bitSupport (a x))
        (fun i => ∑ r : Fin (P.rowDim i), u i r x * t i r y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.dotProduct_mulVec]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hax : a x i.1 = true := MonotoneSpanProgram.mem_bitSupport.1 i.2
      simp [u, t, hax]
    · intro i _ hi
      refine Finset.sum_eq_zero fun r _ => ?_
      have hax : a x i ≠ true := by simpa [MonotoneSpanProgram.mem_bitSupport] using hi
      rw [hu_zero i x r hax, zero_mul]
  have hrank : ∀ i, (A i).rank ≤ P.rowDim i := by
    intro i
    let L : Matrix α (Fin (P.rowDim i)) K := Matrix.of fun x r => u i r x
    let R : Matrix (Fin (P.rowDim i)) β K := Matrix.of fun r y => t i r y
    have hLR : A i = L * R := by
      ext x y
      simp [A, L, R, Matrix.mul_apply]
    rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans
      ((Matrix.rank_le_card_width L).trans_eq (Fintype.card_fin _))
  exact ⟨A, hsupp, hsum, hrank, Finset.sum_le_sum fun i _ => hrank i⟩

/-- **Rank-measure lower bound for monotone span programs.** For any matrix `M : Matrix α β K`,
let `mask i` agree with `M` on pairs satisfying `ExceedsAt (a x) (b y) i` and vanish elsewhere.
Then any monotone span program `P` separating `a` from `b` satisfies
`M.rank ≤ (sup_i (mask i).rank) * P.size`. -/
theorem rank_le_sup_mul_spanProgram_size [Finite α]
    (P : MonotoneSpanProgram K (Fin N))
    (a : α → BitString N) (b : β → BitString N)
    (ha : ∀ x, P.Accepts (MonotoneSpanProgram.bitSupport (a x)))
    (hb : ∀ y, ¬ P.Accepts (MonotoneSpanProgram.bitSupport (b y)))
    (M : Matrix α β K) :
    M.rank ≤
      (Finset.univ.sup fun i : Fin N =>
        (Matrix.of fun x y => if a x i = true ∧ b y i = false then M x y else 0).rank) *
        P.size := by
  classical
  have := Fintype.ofFinite α
  choose w hw using fun x => (P.accepts_iff_exists_vecMul _).1 (ha x)
  choose v hv0 hv using fun y => P.exists_nullVector_of_not_accepts (hb y)
  let u : (i : Fin N) → Fin (P.rowDim i) → α → K := fun i r x =>
    if hx : i ∈ MonotoneSpanProgram.bitSupport (a x) then w x ⟨i, hx⟩ r else 0
  let t : (i : Fin N) → Fin (P.rowDim i) → β → K := fun i r y =>
    (P.matrix i *ᵥ v y) r
  have hu_zero : ∀ i x r, a x i ≠ true → u i r x = 0 := by
    intro i x r hax
    simp [u, hax]
  let mask : Fin N → Matrix α β K := fun i =>
    Matrix.of fun x y => if a x i = true ∧ b y i = false then M x y else 0
  let term : (i : Fin N) → Fin (P.rowDim i) → Matrix α β K := fun i r =>
    Matrix.diagonal (u i r) * mask i * Matrix.diagonal (t i r)
  have hM : M = ∑ i : Fin N, ∑ r : Fin (P.rowDim i), term i r := by
    ext x y
    have hsum1 : ∑ i : Fin N, ∑ r : Fin (P.rowDim i), u i r x * t i r y = 1 := by
      have hdot : dotProduct P.target (v y) = 1 := by
        rw [MonotoneSpanProgram.target, single_one_dotProduct, hv0 y]
      rw [← hdot, ← hw x, sum_dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (MonotoneSpanProgram.bitSupport (a x)))]
      · rw [← Finset.sum_coe_sort (MonotoneSpanProgram.bitSupport (a x))
          (fun i => ∑ r : Fin (P.rowDim i), u i r x * t i r y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Matrix.dotProduct_mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hax : a x i.1 = true := MonotoneSpanProgram.mem_bitSupport.1 i.2
        simp [u, t, hax]
      · intro i _ hi
        refine Finset.sum_eq_zero fun r _ => ?_
        have hax : a x i ≠ true := by simpa [MonotoneSpanProgram.mem_bitSupport] using hi
        rw [hu_zero i x r hax, zero_mul]
    calc M x y = 1 * M x y := (one_mul _).symm
      _ = (∑ i : Fin N, ∑ r : Fin (P.rowDim i), u i r x * t i r y) * M x y := by rw [hsum1]
      _ = ∑ i : Fin N, ∑ r : Fin (P.rowDim i), (u i r x * t i r y) * M x y := by
          simp only [Finset.sum_mul]
      _ = (∑ i : Fin N, ∑ r : Fin (P.rowDim i), term i r) x y := by
          simp only [Matrix.sum_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
          simp only [term, Matrix.mul_diagonal, Matrix.diagonal_mul, mask, Matrix.of_apply]
          by_cases hex : a x i = true ∧ b y i = false
          · simp only [hex.1, hex.2, and_self, ↓reduceIte]
            ring
          · simp only [hex, ↓reduceIte, mul_zero, zero_mul]
            by_cases hax : a x i = true
            · have hby : b y i = true := by
                cases h : b y i
                · exact (hex ⟨hax, h⟩).elim
                · rfl
              have hnull := congrFun (hv y i (MonotoneSpanProgram.mem_bitSupport.2 hby)) r
              simp [t, hnull]
            · rw [hu_zero i x r hax, zero_mul, zero_mul]
  calc M.rank
      = (∑ i : Fin N, ∑ r : Fin (P.rowDim i), term i r).rank := by rw [hM]
    _ ≤ ∑ i : Fin N, (∑ r : Fin (P.rowDim i), term i r).rank := rank_finsetSum_le _ _
    _ ≤ ∑ i : Fin N, ∑ r : Fin (P.rowDim i), (term i r).rank :=
        Finset.sum_le_sum fun i _ => rank_finsetSum_le _ _
    _ ≤ ∑ i : Fin N, ∑ _r : Fin (P.rowDim i), (mask i).rank :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
          rank_diagonal_mul_diagonal_le (u i r) (mask i) (t i r)
    _ = ∑ i : Fin N, P.rowDim i * (mask i).rank := by
        refine Finset.sum_congr rfl fun i _ => by simp
    _ ≤ ∑ i : Fin N, P.rowDim i * (Finset.univ.sup fun j : Fin N => (mask j).rank) :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
          (Finset.le_sup (f := fun j => (mask j).rank) (Finset.mem_univ i))
    _ = (Finset.univ.sup fun j : Fin N => (mask j).rank) * P.size := by
        rw [← Finset.sum_mul, mul_comm, MonotoneSpanProgram.size]

end RankMeasure

/-! ### Nullstellensatz degree duality and Boolean-cube Möbius expansion -/

section NSDuality

variable {n : ℕ} {K : Type*} [Field K]

/-- A degree-`d` **Nullstellensatz dual** for a polynomial list `F` over the Boolean cube: a weight
function `ψ : (Fin n → Bool) → K` summing to `1` that annihilates `f * g` on the Boolean cube
whenever `f ∈ F` and `f.totalDegree + g.totalDegree ≤ d`. -/
def IsNSDual (F : List (MvPolynomial (Fin n) K)) (d : ℕ) (ψ : (Fin n → Bool) → K) : Prop :=
  (∑ z : Fin n → Bool, ψ z = 1) ∧
    ∀ f ∈ F, ∀ g : MvPolynomial (Fin n) K,
      f.totalDegree + g.totalDegree ≤ d →
        ∑ z : Fin n → Bool, ψ z * eval (bitPoint z) f * eval (bitPoint z) g = 0

/-- Soundness of a Nullstellensatz dual: the existence of a degree-`d` dual rules out any degree-`d`
Nullstellensatz refutation modulo the Boolean axioms. -/
theorem not_ns_refutableInDegree_of_isNSDual {F : List (MvPolynomial (Fin n) K)} {d : ℕ}
    {ψ : (Fin n → Bool) → K} (hψ : IsNSDual F d ψ) :
    ¬ NS.RefutableInDegree (F ++ boolAxioms (Fin n) K) d := by
  rintro ⟨P, hP, hdeg⟩
  rw [NS.degree_le_iff] at hdeg
  have h1 : (1 : K) = ∑ z : Fin n → Bool, ψ z * eval (bitPoint z) (1 : MvPolynomial (Fin n) K) := by
    simp [hψ.1]
  have h0 : ∑ z : Fin n → Bool, ψ z * eval (bitPoint z) (1 : MvPolynomial (Fin n) K) = 0 := by
    rw [← hP]
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · simp [hPi]
    · have hmem := List.get_mem (F ++ boolAxioms (Fin n) K) i
      rcases List.mem_append.1 hmem with hf | hb
      · have hd := hdeg i hPi
        simpa [mul_assoc] using hψ.2 _ hf (P i) hd
      · obtain ⟨v, hv⟩ := Algebraic.mem_boolAxioms.1 hb
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [← hv, Algebraic.eval_boolAxiom]
        simp
  exact one_ne_zero (h1.trans h0)

private theorem prod_bool_eq_boolAxiom_aux [DecidableEq K] (i : Fin n) :
    ∏ r ∈ ({0, 1} : Finset K), (X i - C r : MvPolynomial (Fin n) K) = Algebraic.boolAxiom i := by
  rw [Finset.prod_pair zero_ne_one, Algebraic.boolAxiom, C_0, C_1, sub_zero]
  ring

private theorem exists_bitPoint_eq_aux [DecidableEq K] {z : Fin n → K}
    (hz : ∀ i, z i ∈ ({0, 1} : Finset K)) : ∃ x : Fin n → Bool, bitPoint x = z := by
  refine ⟨fun i => decide (z i = 1), funext fun i => ?_⟩
  rcases (by simpa using hz i : z i = 0 ∨ z i = 1) with h | h <;> simp [bitVal, h]

private theorem eval_monomial_bitPoint (m : Fin n →₀ ℕ) (z : Fin n → Bool) :
    eval (bitPoint z) (monomial m (1 : K)) =
      eval (bitPoint z) (∏ i ∈ m.support, (X i : MvPolynomial (Fin n) K)) := by
  rw [eval_monomial, one_mul, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [eval_X]
  exact bitVal_pow (z i) (Finsupp.mem_support_iff.1 hi)

private theorem totalDegree_X_le_one (v : Fin n) :
    (X v : MvPolynomial (Fin n) K).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

/-- **Nullstellensatz degree duality over arbitrary fields.** If `F` together with the Boolean
axioms has no Nullstellensatz refutation of degree at most `d`, then there exists a degree-`d`
Nullstellensatz dual `ψ : (Fin n → Bool) → K`. -/
theorem exists_isNSDual_of_not_ns_refutableInDegree {F : List (MvPolynomial (Fin n) K)} {d : ℕ}
    (hnot : ¬ NS.RefutableInDegree (F ++ boolAxioms (Fin n) K) d) :
    ∃ ψ : (Fin n → Bool) → K, IsNSDual F d ψ := by
  classical
  let GenIdx := (i : Fin F.length) × {S : Finset (Fin n) // (F.get i).totalDegree + S.card ≤ d}
  let gen : GenIdx → (Fin n → Bool) → K := fun p z =>
    eval (bitPoint z) (F.get p.1) * ∏ v ∈ p.2.1, bitVal K (z v)
  let V : Submodule K ((Fin n → Bool) → K) := Submodule.span K (Set.range gen)
  have h1notmem : (fun _ : Fin n → Bool => (1 : K)) ∉ V := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let P : Fin F.length → MvPolynomial (Fin n) K := fun i =>
      ∑ S : {S : Finset (Fin n) // (F.get i).totalDegree + S.card ≤ d},
        C (c ⟨i, S⟩) * ∏ v ∈ S.1, (X v : MvPolynomial (Fin n) K)
    have hPdeg : ∀ i : Fin F.length, (F.get i).totalDegree + (P i).totalDegree ≤ d ∨ P i = 0 := by
      intro i
      by_cases hPi : P i = 0
      · exact Or.inr hPi
      · left
        let T : Finset {S : Finset (Fin n) // (F.get i).totalDegree + S.card ≤ d} := Finset.univ
        have hsup : (P i).totalDegree ≤
            T.sup (fun S =>
              (C (c ⟨i, S⟩) * ∏ v ∈ S.1, (X v : MvPolynomial (Fin n) K)).totalDegree) :=
          totalDegree_finsetSum T _
        have hPbound : (P i).totalDegree ≤ d - (F.get i).totalDegree := by
          refine hsup.trans (Finset.sup_le fun S _ => ?_)
          have hSdeg : (C (c ⟨i, S⟩) * ∏ v ∈ S.1, (X v : MvPolynomial (Fin n) K)).totalDegree ≤
              S.1.card := by
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            exact (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => totalDegree_X_le_one v).trans (by simp))
          have h2 := S.2
          omega
        have hTne : T.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hPi
          refine Finset.sum_eq_zero fun S hS => ?_
          exact (Finset.notMem_empty S (hempty ▸ hS)).elim
        obtain ⟨S₀, _⟩ := hTne
        have hle_d : (F.get i).totalDegree ≤ d := by have := S₀.2; omega
        omega
    let H : MvPolynomial (Fin n) K := 1 - ∑ i : Fin F.length, F.get i * P i
    have hHdeg : H.totalDegree ≤ d := by
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_)
      refine (totalDegree_finsetSum (Finset.univ : Finset (Fin F.length))
        (fun i => F.get i * P i)).trans (Finset.sup_le fun i _ => ?_)
      rcases hPdeg i with hd | h0
      · exact (totalDegree_mul _ _).trans hd
      · simp [h0]
    have hHeval : ∀ z : Fin n → K, (∀ v, z v ∈ ({0, 1} : Finset K)) → eval z H = 0 := by
      intro z hz
      obtain ⟨x, rfl⟩ := exists_bitPoint_eq_aux hz
      have hcx := congrFun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen] at hcx
      rw [Fintype.sum_sigma] at hcx
      simp only [H, map_sub, map_one, map_sum, map_mul, P, eval_C, map_prod, eval_X,
        Finset.mul_sum]
      have heq : ∑ i : Fin F.length,
          ∑ S : {S : Finset (Fin n) // (F.get i).totalDegree + S.card ≤ d},
            eval (bitPoint x) (F.get i) * (c ⟨i, S⟩ * ∏ v ∈ S.1, bitVal K (x v)) = 1 := by
        rw [← hcx]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => by ring
      rw [heq, sub_self]
    obtain ⟨b, hb, hbeq⟩ := combinatorial_nullstellensatz_exists_linearCombination
      (fun _ => ({0, 1} : Finset K)) (fun _ => Finset.insert_nonempty _ _) H hHeval
    simp only [prod_bool_eq_boolAxiom_aux] at hb hbeq
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hbeq
    have hsum : ∑ t : Fin F.length ⊕ Fin n,
        Sum.elim (fun i => F.get i) Algebraic.boolAxiom t * Sum.elim P b t = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hbeq ⊢
      rw [show ∑ i, Algebraic.boolAxiom i * b i = ∑ i, b i * Algebraic.boolAxiom i from
        Finset.sum_congr rfl fun i _ => mul_comm _ _, ← hbeq]
      simp [H]
    have hmem' : ∀ t ∈ (Finset.univ : Finset (Fin F.length ⊕ Fin n)),
        Sum.elim (fun i => F.get i) Algebraic.boolAxiom t ∈ F ++ boolAxioms (Fin n) K := by
      rintro (i | v) _
      · exact List.mem_append_left _ (List.get_mem F i)
      · exact List.mem_append_right _ (Algebraic.boolAxiom_mem_boolAxioms v)
    have hdeg' : ∀ t ∈ (Finset.univ : Finset (Fin F.length ⊕ Fin n)),
        Sum.elim P b t ≠ 0 →
        (Sum.elim (fun i => F.get i) Algebraic.boolAxiom t).totalDegree +
          (Sum.elim P b t).totalDegree ≤ d := by
      rintro (i | v) _ hne
      · simp only [Sum.elim_inl] at hne ⊢
        exact (hPdeg i).resolve_right hne
      · simp only [Sum.elim_inr] at hne ⊢
        rw [← totalDegree_mul_of_isDomain (Algebraic.boolAxiom_ne_zero v) hne]
        exact (hb v).trans hHdeg
    obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum Finset.univ _ _ hmem' hdeg'
    exact hnot ⟨Q, hsum ▸ hQ, hQd⟩
  obtain ⟨φ, hφ1, hφV⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem h1notmem (inferInstance : Module.Projective K _)
  let ψ : (Fin n → Bool) → K := fun z => φ (Pi.single z 1) / φ (fun _ => 1)
  have hφ_eq (u : (Fin n → Bool) → K) : ∑ z, ψ z * u z = φ u / φ (fun _ => 1) := by
    have hu : u = ∑ z, u z • Pi.single z (1 : K) := by
      ext z
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_div, ψ]
    refine Finset.sum_congr rfl fun z _ => by ring
  refine ⟨ψ, ?_, ?_⟩
  · have h := hφ_eq (fun _ => 1)
    simp only [mul_one, div_self hφ1] at h
    exact h
  · intro f hf g hfg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hmem_fg :
        (fun z : Fin n → Bool => eval (bitPoint z) (F.get i) * eval (bitPoint z) g) ∈ V := by
      have hg : ∀ z, eval (bitPoint z) g =
          ∑ m ∈ g.support, g.coeff m * ∏ v ∈ m.support, bitVal K (z v) := by
        intro z
        conv_lhs => rw [g.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm := eval_monomial_bitPoint (K := K) m z
        rw [← mul_one (g.coeff m), ← C_mul_monomial, map_mul, eval_C, hm, map_prod]
        simp only [eval_X, mul_one]
      have hfun : (fun z : Fin n → Bool => eval (bitPoint z) (F.get i) * eval (bitPoint z) g) =
          ∑ m ∈ g.support, g.coeff m •
            (fun z : Fin n → Bool =>
              eval (bitPoint z) (F.get i) * ∏ v ∈ m.support, bitVal K (z v)) := by
        ext z
        rw [hg z, Finset.mul_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfun]
      refine Submodule.sum_mem V fun m hm => Submodule.smul_mem V _ ?_
      have hcard : m.support.card ≤ m.degree := by
        change m.support.card ≤ ∑ v ∈ m.support, m v
        simpa using Finset.card_nsmul_le_sum m.support (fun v => m v) 1
          (fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))
      have hmdeg : m.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree hm
      have hbd : (F.get i).totalDegree + m.support.card ≤ d := by omega
      exact Submodule.subset_span ⟨⟨i, ⟨m.support, hbd⟩⟩, rfl⟩
    have hzero : φ (fun z => eval (bitPoint z) (F.get i) * eval (bitPoint z) g) = 0 := by
      rw [← Submodule.mem_bot K, ← hφV]
      exact Submodule.mem_map_of_mem hmem_fg
    have h := hφ_eq (fun z => eval (bitPoint z) (F.get i) * eval (bitPoint z) g)
    rw [hzero, zero_div] at h
    simpa [mul_assoc] using h

/-- **Exact characterization of Nullstellensatz refutation degree over any field.** -/
theorem ns_refutableInDegree_iff_not_exists_nsDual (F : List (MvPolynomial (Fin n) K)) (d : ℕ) :
    NS.RefutableInDegree (F ++ boolAxioms (Fin n) K) d ↔ ¬ ∃ ψ, IsNSDual F d ψ :=
  ⟨fun h ⟨_, hψ⟩ => not_ns_refutableInDegree_of_isNSDual hψ h,
    fun h => by_contra fun hnot => h (exists_isNSDual_of_not_ns_refutableInDegree hnot)⟩

end NSDuality

/-! ### Boolean-cube Möbius expansion over arbitrary commutative rings -/

section Mobius

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Evaluation of the multilinear monomial `∏ i ∈ S, X i` at `z : Fin n → Bool`. -/
@[expose] def monoEval (S : Finset (Fin n)) (z : Fin n → Bool) : R :=
  ∏ i ∈ S, bitVal R (z i)

/-- Dual Möbius kernel `e_T(z)` satisfying `∑ z, mobiusDual T z * monoEval S z = δ_{T, S}` over
any commutative ring. -/
@[expose] def mobiusDual (T : Finset (Fin n)) (z : Fin n → Bool) : R :=
  ∏ i : Fin n, if i ∈ T then (if z i then 1 else -1) else (if z i then 0 else 1)

/-- The `T`-th multilinear monomial coefficient of a Boolean-cube function `h`. -/
@[expose] def mobiusCoeff (h : (Fin n → Bool) → R) (T : Finset (Fin n)) : R :=
  ∑ z : Fin n → Bool, h z * mobiusDual T z

/-- Parity sign twist `ψ(z) * ∏ i, (-1)^{1 - z_i}`, inverting low-degree annihilation into
high-degree vanishing over any commutative ring. -/
@[expose] def parityTwist (ψ : (Fin n → Bool) → R) (z : Fin n → Bool) : R :=
  ψ z * ∏ i : Fin n, if z i then (1 : R) else -1

/-- Every function on the Boolean cube expands in the multilinear monomial basis with coefficients
`mobiusCoeff`. -/
theorem eq_sum_mobiusCoeff (h : (Fin n → Bool) → R) (x : Fin n → Bool) :
    h x = ∑ S : Finset (Fin n), mobiusCoeff h S * monoEval S x := by
  classical
  simp only [mobiusCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hkernel (z : Fin n → Bool) :
      ∑ S : Finset (Fin n), mobiusDual S z * monoEval S x = if z = x then (1 : R) else 0 := by
    have hterm (S : Finset (Fin n)) :
        mobiusDual S z * monoEval S x =
          (∏ i ∈ S, (if z i then (1 : R) else -1) * bitVal R (x i)) *
          (∏ i ∈ Sᶜ, if z i then (0 : R) else 1) := by
      simp only [mobiusDual, monoEval]
      rw [← Finset.prod_mul_prod_compl S (fun i =>
        if i ∈ S then (if z i then (1 : R) else -1) else (if z i then 0 else 1))]
      have h1 :
          ∏ i ∈ S, (if i ∈ S then (if z i then (1 : R) else -1) else (if z i then 0 else 1)) =
          ∏ i ∈ S, (if z i then (1 : R) else -1) :=
        Finset.prod_congr rfl fun i hi => by simp [hi]
      have h2 :
          ∏ i ∈ Sᶜ, (if i ∈ S then (if z i then (1 : R) else -1) else (if z i then 0 else 1)) =
          ∏ i ∈ Sᶜ, (if z i then (0 : R) else 1) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
      rw [h1, h2, mul_right_comm, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    have hpow :
        ∑ S : Finset (Fin n),
          (∏ i ∈ S, (if z i then (1 : R) else -1) * bitVal R (x i)) *
          (∏ i ∈ Sᶜ, if z i then (0 : R) else 1) =
        ∏ i : Fin n, ((if z i then (1 : R) else -1) * bitVal R (x i) +
          (if z i then (0 : R) else 1)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
    rw [hpow]
    have hcoord (i : Fin n) :
        (if z i then (1 : R) else -1) * bitVal R (x i) + (if z i then (0 : R) else 1) =
          if z i = x i then 1 else 0 := by
      cases z i <;> cases x i <;> simp [bitVal]
    simp_rw [hcoord]
    by_cases hzx : z = x
    · subst hzx
      simp
    · rw [ite_eq_right hzx]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hzx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  trans ∑ z : Fin n → Bool, h z * (if z = x then (1 : R) else 0)
  · simp
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hkernel z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring

/-- The top-degree Möbius coefficient of `parityTwist ψ` equals `∑ z, ψ z`. -/
theorem mobiusCoeff_parityTwist_univ (ψ : (Fin n → Bool) → R) :
    mobiusCoeff (parityTwist ψ) Finset.univ = ∑ z : Fin n → Bool, ψ z := by
  simp only [mobiusCoeff, parityTwist, mobiusDual, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hone : ∀ i : Fin n,
      (if z i then (1 : R) else -1) * (if z i then (1 : R) else -1) = 1 := fun i => by
    cases z i <;> simp
  simp [hone]

/-- The `T`-th Möbius coefficient of `(parityTwist ψ) * eval f` equals the inner product of
`ψ * eval f` with the degree-`(n - T.card)` polynomial `∏ i ∈ Tᶜ, (X i - 1)`. -/
theorem mobiusCoeff_parityTwist_mul_eval (ψ : (Fin n → Bool) → R)
    (f : MvPolynomial (Fin n) R) (T : Finset (Fin n)) :
    mobiusCoeff (fun z => parityTwist ψ z * eval (bitPoint z) f) T =
      ∑ z : Fin n → Bool, ψ z * eval (bitPoint z) f *
        eval (bitPoint z) (∏ i ∈ Tᶜ, (X i - 1 : MvPolynomial (Fin n) R)) := by
  simp only [mobiusCoeff, parityTwist, mobiusDual, map_prod, map_sub, eval_X, map_one]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_right_comm (ψ z), mul_assoc (ψ z * eval (bitPoint z) f)]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl T]
  have hT : ∏ i ∈ T, ((if z i then (1 : R) else -1) *
      (if i ∈ T then (if z i then (1 : R) else -1) else (if z i then 0 else 1))) = 1 :=
    Finset.prod_eq_one fun i hi => by cases z i <;> simp [hi]
  have hTc : ∏ i ∈ Tᶜ, ((if z i then (1 : R) else -1) *
      (if i ∈ T then (if z i then (1 : R) else -1) else (if z i then 0 else 1))) =
      ∏ i ∈ Tᶜ, (bitVal R (z i) - 1) :=
    Finset.prod_congr rfl fun i hi => by
      have hni : i ∉ T := Finset.mem_compl.1 hi
      cases z i <;> simp [hni, bitVal]
  rw [hT, one_mul, hTc]

/-- If `ψ` is a degree-`d` Nullstellensatz dual for `F` and `f ∈ F`, then `parityTwist ψ * eval f`
has vanishing `T`-th Möbius coefficient whenever `f.totalDegree + (n - T.card) ≤ d`. -/
theorem mobiusCoeff_parityTwist_mul_eval_eq_zero {K : Type*} [Field K]
    {F : List (MvPolynomial (Fin n) K)} {d : ℕ} {ψ : (Fin n → Bool) → K}
    (hψ : IsNSDual F d ψ) {f : MvPolynomial (Fin n) K} (hf : f ∈ F) {T : Finset (Fin n)}
    (hT : f.totalDegree + (n - T.card) ≤ d) :
    mobiusCoeff (fun z => parityTwist ψ z * eval (bitPoint z) f) T = 0 := by
  rw [mobiusCoeff_parityTwist_mul_eval]
  refine hψ.2 f hf (∏ i ∈ Tᶜ, (X i - 1 : MvPolynomial (Fin n) K)) ?_
  have hdeg : (∏ i ∈ Tᶜ, (X i - 1 : MvPolynomial (Fin n) K)).totalDegree ≤ n - T.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
    · exact (totalDegree_sub _ _).trans
        (max_le (totalDegree_X_le_one i) (by rw [totalDegree_one]; omega))
    · simp [Finset.card_compl]
  omega

end Mobius

/-! ### Equality-gadget lifted matrices and exact tensor-eigenvalue rank -/

section EqualityGadgetRank

variable {n r : ℕ} {K : Type*} [Field K]

/-- The `r`-ary equality gadget `EQ_r(a, b) = decide (a = b)`. -/
@[expose] def eqGadget (r : ℕ) (a b : Fin r) : Bool :=
  decide (a = b)

/-- The communication matrix of a Boolean-cube function `h` composed with `n` independent copies of
the `r`-ary equality gadget `EQ_r`. -/
@[expose] def eqMatrix (r : ℕ) (h : (Fin n → Bool) → K) :
    Matrix (Fin n → Fin r) (Fin n → Fin r) K :=
  Matrix.of fun x y => h (fun i => eqGadget r (x i) (y i))

/-- The `T`-th tensor eigenvalue of `eqMatrix r h` in the all-ones / zero-sum decomposition. -/
@[expose] def eqEigenvalue (r : ℕ) (h : (Fin n → Bool) → K) (T : Finset (Fin n)) : K :=
  ∑ S : Finset (Fin n), if T ⊆ S then mobiusCoeff h S * (r : K) ^ (n - S.card) else 0

/-- The top tensor eigenvalue of `eqMatrix r h` equals the top Möbius coefficient of `h`. -/
@[simp] theorem eqEigenvalue_univ (r : ℕ) (h : (Fin n → Bool) → K) :
    eqEigenvalue r h Finset.univ = mobiusCoeff h Finset.univ := by
  unfold eqEigenvalue
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hS
    have hnot : ¬ Finset.univ ⊆ S :=
      fun hsub => hS (Finset.eq_univ_of_forall fun i => hsub (Finset.mem_univ i))
    simp [hnot]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- If every Möbius coefficient of `h` of degree at least `k` vanishes, then `eqEigenvalue r h T`
vanishes whenever `k ≤ T.card`. -/
theorem eqEigenvalue_eq_zero_of_mobiusCoeff {h : (Fin n → Bool) → K} {k : ℕ}
    (hh : ∀ S : Finset (Fin n), k ≤ S.card → mobiusCoeff h S = 0)
    {T : Finset (Fin n)} (hT : k ≤ T.card) :
    eqEigenvalue r h T = 0 := by
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hTS : T ⊆ S
  · have hS : k ≤ S.card := hT.trans (Finset.card_le_card hTS)
    simp [hTS, hh S hS]
  · simp [hTS]

private def supportSet (k : Fin n → Fin r) : Finset (Fin n) :=
  Finset.univ.filter fun i => (k i).val ≠ 0

private def eqBasis (r : ℕ) [NeZero r] : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a j =>
    if j = 0 then 1 else (if a = j then 1 else 0) - (if a = 0 then 1 else 0)

private def eqBasisInv (r : ℕ) [NeZero r] : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun j a =>
    if j = 0 then (r : K)⁻¹ else (if j = a then 1 else 0) - (r : K)⁻¹

private theorem eqBasisInv_mul_eqBasis [NeZero r] (hr : (r : K) ≠ 0) :
    (eqBasisInv (K := K) r) * (eqBasis (K := K) r) = 1 := by
  ext j k
  simp only [Matrix.mul_apply, eqBasisInv, eqBasis, Matrix.of_apply, Matrix.one_apply]
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst hj; subst hk
    simp [hr]
  · subst hj
    simp only [↓reduceIte, hk]
    have hsum : ∑ a : Fin r, (r : K)⁻¹ * ((if a = k then (1 : K) else 0) -
        if a = 0 then 1 else 0) =
        (r : K)⁻¹ * ((∑ a : Fin r, if a = k then (1 : K) else 0) -
          ∑ a : Fin r, if a = 0 then (1 : K) else 0) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum]
    simp [Ne.symm hk]
  · subst hk
    simp only [hj, ↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hr, sub_self]
  · simp only [hj, hk, ↓reduceIte]
    have h1 : ∑ a : Fin r, ((if j = a then (1 : K) else 0) - (r : K)⁻¹) *
        ((if a = k then (1 : K) else 0) - if a = 0 then 1 else 0) =
        (∑ a : Fin r, (if j = a then (1 : K) else 0) * (if a = k then 1 else 0)) -
        (∑ a : Fin r, (if j = a then (1 : K) else 0) * (if a = 0 then 1 else 0)) -
        (r : K)⁻¹ * ((∑ a : Fin r, if a = k then (1 : K) else 0) -
          ∑ a : Fin r, if a = 0 then (1 : K) else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    have ha : ∑ a : Fin r, (if j = a then (1 : K) else 0) * (if a = k then 1 else 0) =
        if j = k then 1 else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [haj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hb : ∑ a : Fin r, (if j = a then (1 : K) else 0) * (if a = 0 then 1 else 0) = 0 := by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro a _ haj; simp [haj.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [ha, hb]
    simp

private theorem eqBasis_mul_eqBasisInv [NeZero r] (hr : (r : K) ≠ 0) :
    (eqBasis (K := K) r) * (eqBasisInv (K := K) r) = 1 := by
  ext a b
  simp only [Matrix.mul_apply, eqBasis, eqBasisInv, Matrix.of_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r))]
  simp only [↓reduceIte, one_mul]
  by_cases ha : a = 0
  · subst ha
    have herase :
        ∑ j ∈ Finset.univ.erase (0 : Fin r),
          (if j = 0 then (1 : K) else (if (0 : Fin r) = j then 1 else 0) -
            if (0 : Fin r) = 0 then 1 else 0) *
          (if j = 0 then (r : K)⁻¹ else (if j = b then 1 else 0) - (r : K)⁻¹) =
        ∑ j ∈ Finset.univ.erase (0 : Fin r), ((r : K)⁻¹ - (if j = b then (1 : K) else 0)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
      simp only [hj0, Ne.symm hj0, ↓reduceIte]
      ring
    rw [herase, Finset.sum_sub_distrib]
    have hcard : (Finset.univ.erase (0 : Fin r)).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hrpos : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
    have hconst : (r : K)⁻¹ + ∑ _j ∈ Finset.univ.erase (0 : Fin r), (r : K)⁻¹ = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hrpos, Nat.cast_one]
      field_simp [hr]
      ring
    by_cases hb : b = 0
    · subst hb
      have h0 : ∑ j ∈ Finset.univ.erase (0 : Fin r), (if j = (0 : Fin r) then (1 : K) else 0) =
          0 := Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_erase.1 hj).1]
      rw [h0, sub_zero, hconst]
      simp
    · have h1 : ∑ j ∈ Finset.univ.erase (0 : Fin r), (if j = b then (1 : K) else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        simp [hb]
      rw [h1, ← add_sub_assoc, hconst, sub_self]
      simp [Ne.symm hb]
  · have herase :
        ∑ j ∈ Finset.univ.erase (0 : Fin r),
          (if j = 0 then (1 : K) else (if a = j then 1 else 0) - if a = 0 then 1 else 0) *
          (if j = 0 then (r : K)⁻¹ else (if j = b then 1 else 0) - (r : K)⁻¹) =
        (if a = b then (1 : K) else 0) - (r : K)⁻¹ := by
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro j hj hja
        have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
        simp [hj0, ha, Ne.symm hja]
      · intro hnot
        exact (hnot (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩)).elim
    rw [herase]
    ring

private def eqBasisPow (n r : ℕ) [NeZero r] :
    Matrix (Fin n → Fin r) (Fin n → Fin r) K :=
  Matrix.of fun x k => ∏ i : Fin n, eqBasis r (x i) (k i)

private def eqBasisInvPow (n r : ℕ) [NeZero r] :
    Matrix (Fin n → Fin r) (Fin n → Fin r) K :=
  Matrix.of fun k x => ∏ i : Fin n, eqBasisInv r (k i) (x i)

private theorem eqBasisInvPow_mul_eqBasisPow [NeZero r] (hr : (r : K) ≠ 0) :
    (eqBasisInvPow (K := K) n r) * (eqBasisPow (K := K) n r) = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, eqBasisInvPow, eqBasisPow, Matrix.of_apply, Matrix.one_apply]
  have hprod :
      ∑ x : Fin n → Fin r,
        (∏ i : Fin n, eqBasisInv (K := K) r (k i) (x i)) *
        (∏ i : Fin n, eqBasis (K := K) r (x i) (k' i)) =
      ∏ i : Fin n, ∑ a : Fin r, eqBasisInv (K := K) r (k i) a * eqBasis (K := K) r a (k' i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
  rw [hprod]
  have hcoord (i : Fin n) :
      ∑ a : Fin r, eqBasisInv (K := K) r (k i) a * eqBasis (K := K) r a (k' i) =
        if k i = k' i then 1 else 0 := by
    have h := congrFun (congrFun (eqBasisInv_mul_eqBasis (K := K) hr) (k i)) (k' i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hcoord]
  by_cases hkk' : k = k'
  · subst hkk'
    simp
  · rw [ite_eq_right hkk']
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hkk'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem eqBasisPow_mul_eqBasisInvPow [NeZero r] (hr : (r : K) ≠ 0) :
    (eqBasisPow (K := K) n r) * (eqBasisInvPow (K := K) n r) = 1 := by
  ext x y
  simp only [Matrix.mul_apply, eqBasisPow, eqBasisInvPow, Matrix.of_apply, Matrix.one_apply]
  have hprod :
      ∑ k : Fin n → Fin r,
        (∏ i : Fin n, eqBasis (K := K) r (x i) (k i)) *
        (∏ i : Fin n, eqBasisInv (K := K) r (k i) (y i)) =
      ∏ i : Fin n, ∑ j : Fin r, eqBasis (K := K) r (x i) j * eqBasisInv (K := K) r j (y i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ => (Finset.prod_mul_distrib).symm
  rw [hprod]
  have hcoord (i : Fin n) :
      ∑ j : Fin r, eqBasis (K := K) r (x i) j * eqBasisInv (K := K) r j (y i) =
        if x i = y i then 1 else 0 := by
    have h := congrFun (congrFun (eqBasis_mul_eqBasisInv (K := K) hr) (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hcoord]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem rank_diagonal_eq_card {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq K]
    (d : α → K) :
    (Matrix.diagonal d).rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
  let Supp := {i : α // d i ≠ 0}
  have hcard : Fintype.card Supp = (Finset.univ.filter fun i => d i ≠ 0).card :=
    Fintype.card_subtype _
  rw [← hcard]
  refine le_antisymm ?_ ?_
  · let L : Matrix α Supp K := Matrix.of fun i j => if i = j.1 then d i else 0
    let R : Matrix Supp α K := Matrix.of fun j k => if j.1 = k then 1 else 0
    have hLR : Matrix.diagonal d = L * R := by
      ext i k
      simp only [Matrix.diagonal_apply, Matrix.mul_apply, L, R, Matrix.of_apply]
      by_cases hik : i = k
      · subst hik
        by_cases hdi : d i = 0
        · simp only [↓reduceIte, hdi]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hij : i = j.1
          · exact absurd (hij ▸ hdi) j.2
          · simp [hij]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single (⟨i, hdi⟩ : Supp)]
          · simp
          · intro j _ hji
            have hne : i ≠ j.1 := fun h => hji (Subtype.ext h.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hik, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j.1
        · subst hij
          simp [hik]
        · simp [hij]
    rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · let L : Matrix Supp α K := Matrix.of fun j a => if j.1 = a then (d j.1)⁻¹ else 0
    let R : Matrix α Supp K := Matrix.of fun a j => if a = j.1 then 1 else 0
    have hone : L * Matrix.diagonal d * R = 1 := by
      ext j₁ j₂
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single j₁.1]
      · by_cases h12 : j₁ = j₂
        · subst h12
          simp [inv_mul_cancel₀ j₁.2]
        · have hne : j₁.1 ≠ j₂.1 := fun h => h12 (Subtype.ext h)
          simp [h12, hne]
      · intro a _ ha
        simp [ha.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc Fintype.card Supp
        = (1 : Matrix Supp Supp K).rank := by rw [Matrix.rank_one]
      _ = (L * Matrix.diagonal d * R).rank := by rw [hone]
      _ ≤ (L * Matrix.diagonal d).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.diagonal d).rank := Matrix.rank_mul_le_right _ _

private theorem rank_conj_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P Q M : Matrix α α K} (hQP : Q * P = 1) :
    (P * M * Q).rank = M.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have hM : M = Q * (P * M * Q) * P := by
    calc M = 1 * M * 1 := by simp
      _ = (Q * P) * M * (Q * P) := by rw [hQP]
      _ = Q * (P * M * Q) * P := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hM]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem eqBasisInvPow_mul_eqMatrix_mul_eqBasisPow [NeZero r] (hr : (r : K) ≠ 0)
    (h : (Fin n → Bool) → K) :
    (eqBasisInvPow (K := K) n r) * eqMatrix r h * (eqBasisPow (K := K) n r) =
      Matrix.diagonal (fun k => eqEigenvalue r h (supportSet k)) := by
  have hsum_eq : eqMatrix r h =
      ∑ S : Finset (Fin n), mobiusCoeff h S •
        (Matrix.of fun x y : Fin n → Fin r =>
          ∏ i : Fin n, if i ∈ S then (if x i = y i then (1 : K) else 0) else 1) := by
    ext x y
    simp only [eqMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [eq_sum_mobiusCoeff h]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [monoEval, eqGadget]
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hi, ↓reduceIte]
    by_cases hxy : x i = y i <;> simp [hxy, bitVal]
  have hbasis_act (S : Finset (Fin n)) :
      (Matrix.of fun x y : Fin n → Fin r =>
        ∏ i : Fin n, if i ∈ S then (if x i = y i then (1 : K) else 0) else 1) *
          (eqBasisPow (K := K) n r) =
      (eqBasisPow (K := K) n r) *
        Matrix.diagonal (fun k : Fin n → Fin r =>
          if supportSet k ⊆ S then (r : K) ^ (n - S.card) else 0) := by
    ext x k
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, eqBasisPow, Matrix.of_apply]
    have hprod :
        ∑ y : Fin n → Fin r,
          (∏ i : Fin n, if i ∈ S then (if x i = y i then (1 : K) else 0) else 1) *
          (∏ i : Fin n, eqBasis (K := K) r (y i) (k i)) =
        ∏ i : Fin n, ∑ b : Fin r,
          (if i ∈ S then (if x i = b then (1 : K) else 0) else 1) *
            eqBasis (K := K) r b (k i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    rw [hprod]
    have hcoord (i : Fin n) :
        ∑ b : Fin r, (if i ∈ S then (if x i = b then (1 : K) else 0) else 1) *
          eqBasis (K := K) r b (k i) =
        (if i ∈ S then 1 else if (k i).val = 0 then (r : K) else 0) *
          eqBasis (K := K) r (x i) (k i) := by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, one_mul]
        rw [Finset.sum_eq_single (x i)]
        · simp
        · intro b _ hbx; simp [hbx.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp only [hi, ↓reduceIte, one_mul]
        by_cases hk0 : k i = 0
        · simp [hk0, eqBasis]
        · have hkval : (k i).val ≠ 0 := fun h => hk0 (Fin.ext h)
          simp only [hkval, ↓reduceIte, zero_mul, eqBasis, Matrix.of_apply, hk0,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, sub_self]
    simp_rw [hcoord]
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    by_cases hsub : supportSet k ⊆ S
    · simp only [hsub, ↓reduceIte]
      have hfactor (i : Fin n) :
          (if i ∈ S then (1 : K) else if (k i).val = 0 then (r : K) else 0) =
            if i ∈ S then 1 else (r : K) := by
        by_cases hi : i ∈ S
        · simp [hi]
        · have hni : i ∉ supportSet k := fun h => hi (hsub h)
          have hk0 : (k i).val = 0 := by
            by_contra hne
            exact hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          simp [hi, hk0]
      simp_rw [hfactor]
      rw [← Finset.prod_mul_prod_compl S]
      have hS1 : ∏ i ∈ S, (if i ∈ S then (1 : K) else (r : K)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [hi]
      have hSc : ∏ i ∈ Sᶜ, (if i ∈ S then (1 : K) else (r : K)) = (r : K) ^ (n - S.card) := by
        calc ∏ i ∈ Sᶜ, (if i ∈ S then (1 : K) else (r : K))
            = ∏ _i ∈ Sᶜ, (r : K) :=
              Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
          _ = (r : K) ^ (n - S.card) := by simp [Finset.card_compl]
      rw [hS1, one_mul, hSc]
    · simp only [hsub, ↓reduceIte]
      rw [Finset.subset_iff] at hsub
      push Not at hsub
      obtain ⟨i, hi_supp, hi_notS⟩ := hsub
      have hk_ne : (k i).val ≠ 0 := (Finset.mem_filter.1 hi_supp).2
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi_notS, hk_ne])
  rw [hsum_eq, Finset.mul_sum, Finset.sum_mul]
  have hterm (S : Finset (Fin n)) :
      (eqBasisInvPow (K := K) n r) *
        (mobiusCoeff h S • (Matrix.of fun x y : Fin n → Fin r =>
          ∏ i : Fin n, if i ∈ S then (if x i = y i then (1 : K) else 0) else 1)) *
        (eqBasisPow (K := K) n r) =
      mobiusCoeff h S • Matrix.diagonal (fun k : Fin n → Fin r =>
        if supportSet k ⊆ S then (r : K) ^ (n - S.card) else 0) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hbasis_act S,
      ← Matrix.mul_assoc, eqBasisInvPow_mul_eqBasisPow hr, Matrix.one_mul]
  simp_rw [hterm]
  ext k k'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, eqEigenvalue]
  by_cases hkk' : k = k'
  · subst hkk'
    simp only [↓reduceIte, mul_ite, mul_zero]
  · simp [hkk']

private theorem card_filter_supportSet_eq [NeZero r] (T : Finset (Fin n)) :
    (Finset.univ.filter fun k : Fin n → Fin r => supportSet k = T).card = (r - 1) ^ T.card := by
  classical
  let e : {k : Fin n → Fin r // supportSet k = T} ≃ ((i : T) → {a : Fin r // a.val ≠ 0}) :=
    { toFun := fun k i =>
        ⟨k.1 i.1, by
          have hm : i.1 ∈ supportSet k.1 := by rw [k.2]; exact i.2
          exact (Finset.mem_filter.1 hm).2⟩
      invFun := fun f =>
        ⟨fun i => if hi : i ∈ T then (f ⟨i, hi⟩).1 else 0, by
          ext i
          simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi
          · exact ⟨fun _ => hi, fun _ => (f ⟨i, hi⟩).2⟩
          · simp [hi]⟩
      left_inv := fun k => by
        ext i
        by_cases hi : i ∈ T
        · simp [hi]
        · have hni : i ∉ supportSet k.1 := by simpa [k.2] using hi
          have hk0 : (k.1 i).val = 0 := by
            by_contra hne
            exact hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          simp only [hi, ↓reduceDIte]
          exact hk0.symm
      right_inv := fun f => by
        ext i
        simp [i.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  have hsub : Fintype.card {a : Fin r // a.val ≠ 0} = r - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun a : Fin r => a.val ≠ 0) =
        Finset.univ.erase (0 : Fin r) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h h0 => h (by simp [h0]), fun h hv => h (Fin.ext (by simpa using hv))⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

open scoped Classical in
/-- **Exact tensor-eigenvalue rank theorem for equality-gadget lifted matrices.** Over any field
`K` in which `(r : K) ≠ 0`, the rank of `eqMatrix r h` equals the sum of `(r - 1) ^ T.card` over
all subsets `T ⊆ Fin n` whose tensor eigenvalue `eqEigenvalue r h T` is nonzero. -/
theorem rank_eqMatrix (hr : (r : K) ≠ 0) (h : (Fin n → Bool) → K) :
    (eqMatrix r h).rank =
      ∑ T : Finset (Fin n), if eqEigenvalue r h T ≠ 0 then (r - 1) ^ T.card else 0 := by
  have : NeZero r := ⟨fun h0 => hr (by simp [h0])⟩
  rw [← rank_conj_eq (P := eqBasisInvPow (K := K) n r) (Q := eqBasisPow (K := K) n r)
      (eqBasisPow_mul_eqBasisInvPow (n := n) hr),
    eqBasisInvPow_mul_eqMatrix_mul_eqBasisPow hr, rank_diagonal_eq_card]
  have hpart :
      (Finset.univ.filter fun k : Fin n → Fin r => eqEigenvalue r h (supportSet k) ≠ 0) =
      (Finset.univ.filter fun T : Finset (Fin n) => eqEigenvalue r h T ≠ 0).biUnion
        (fun T => Finset.univ.filter fun k : Fin n → Fin r => supportSet k = T) := by
    ext k
    simp
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_filter_supportSet_eq]
    rw [Finset.sum_filter]
  · intro T₁ _ T₂ _ hne
    refine Finset.disjoint_left.2 fun k hk₁ hk₂ => hne ?_
    exact (Finset.mem_filter.1 hk₁).2.symm.trans (Finset.mem_filter.1 hk₂).2

/-- If `h` has nonzero top-degree Möbius coefficient, then `eqMatrix r h` has rank at least
`(r - 1) ^ n`. -/
theorem pow_le_rank_eqMatrix (hr : (r : K) ≠ 0) {h : (Fin n → Bool) → K}
    (htop : mobiusCoeff h Finset.univ ≠ 0) :
    (r - 1) ^ n ≤ (eqMatrix r h).rank := by
  classical
  rw [rank_eqMatrix hr h]
  have hmem : Finset.univ ∈ (Finset.univ : Finset (Finset (Fin n))) := Finset.mem_univ _
  have hle := Finset.single_le_sum (f := fun T : Finset (Fin n) =>
    if eqEigenvalue r h T ≠ 0 then (r - 1) ^ T.card else 0) (fun _ _ => Nat.zero_le _) hmem
  simpa [eqEigenvalue_univ, htop] using hle

/-- If every Möbius coefficient of `h` of degree at least `k` vanishes, then `eqMatrix r h` has
rank at most `∑ t < k, n.choose t * (r - 1) ^ t`. -/
theorem rank_eqMatrix_le_of_mobiusCoeff_eq_zero (hr : (r : K) ≠ 0) {h : (Fin n → Bool) → K}
    {k : ℕ} (hh : ∀ S : Finset (Fin n), k ≤ S.card → mobiusCoeff h S = 0) :
    (eqMatrix r h).rank ≤ ∑ t ∈ Finset.range k, n.choose t * (r - 1) ^ t := by
  classical
  rw [rank_eqMatrix hr h]
  calc ∑ T : Finset (Fin n), (if eqEigenvalue r h T ≠ 0 then (r - 1) ^ T.card else 0)
      ≤ ∑ T : Finset (Fin n), if T.card < k then (r - 1) ^ T.card else 0 := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hTk : T.card < k
        · simp only [hTk, ↓reduceIte]
          split_ifs <;> omega
        · have hge : k ≤ T.card := Nat.le_of_not_lt hTk
          simp [hTk, eqEigenvalue_eq_zero_of_mobiusCoeff hh hge]
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card < k), (r - 1) ^ T.card := by
        rw [Finset.sum_filter]
    _ = ∑ t ∈ Finset.range k,
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t), (r - 1) ^ T.card := by
        have hbi : (Finset.univ.filter fun T : Finset (Fin n) => T.card < k) =
            (Finset.range k).biUnion
              (fun t => Finset.univ.filter fun T : Finset (Fin n) => T.card = t) := by
          ext T
          simp
        rw [hbi, Finset.sum_biUnion]
        intro t₁ _ t₂ _ hne
        refine Finset.disjoint_left.2 fun T hT₁ hT₂ => hne ?_
        exact (Finset.mem_filter.1 hT₁).2.symm.trans (Finset.mem_filter.1 hT₂).2
    _ = ∑ t ∈ Finset.range k, n.choose t * (r - 1) ^ t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hconst :
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = t), (r - 1) ^ T.card =
            (Finset.univ.filter fun T : Finset (Fin n) => T.card = t).card * (r - 1) ^ t := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.1 hT).2]
        rw [hconst]
        have hpow : (Finset.univ.filter fun T : Finset (Fin n) => T.card = t) =
            Finset.powersetCard t (Finset.univ : Finset (Fin n)) := by
          ext T
          simp [Finset.mem_powersetCard]
        rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end EqualityGadgetRank

/-! ### Exponential-tilting binomial ratio bounds -/

section BinomialTilting

/-- Exponential-tilting upper bound on a truncated binomial sum: for any `k ≤ n`, `q ≥ 0`, and
`λ ≥ 1`, `λ ^ (n - k) * ∑_{t ≤ k} C(n, t) q^t ≤ (q + λ)^n`. -/
theorem pow_mul_sum_choose_le_add_pow {n k : ℕ} (hk : k ≤ n) {q tLam : ℝ}
    (hq : 0 ≤ q) (hlam : 1 ≤ tLam) :
    tLam ^ (n - k) * ∑ t ∈ Finset.range (k + 1), (n.choose t : ℝ) * q ^ t ≤ (q + tLam) ^ n := by
  have hlam_pos : 0 < tLam := lt_of_lt_of_le zero_lt_one hlam
  have h1 :
      ∑ t ∈ Finset.range (k + 1), (n.choose t : ℝ) * q ^ t ≤
        tLam ^ k * ∑ t ∈ Finset.range (k + 1), (n.choose t : ℝ) * (q / tLam) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htk : t ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have hpow_le : (1 : ℝ) ≤ tLam ^ (k - t) := one_le_pow₀ hlam
    have hsplit : tLam ^ k * (q / tLam) ^ t = q ^ t * tLam ^ (k - t) := by
      rw [div_pow, mul_comm (tLam ^ k), div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv,
        ← pow_sub₀ _ (ne_of_gt hlam_pos) htk]
    calc (n.choose t : ℝ) * q ^ t
        = (n.choose t : ℝ) * q ^ t * 1 := (mul_one _).symm
      _ ≤ (n.choose t : ℝ) * q ^ t * tLam ^ (k - t) := by
          gcongr
      _ = tLam ^ k * ((n.choose t : ℝ) * (q / tLam) ^ t) := by
          rw [mul_assoc, ← hsplit]
          ring
  have h2 :
      ∑ t ∈ Finset.range (k + 1), (n.choose t : ℝ) * (q / tLam) ^ t ≤
        (q / tLam + 1) ^ n := by
    rw [add_pow]
    have hrw :
        ∑ m ∈ Finset.range (n + 1), (q / tLam) ^ m * 1 ^ (n - m) * (n.choose m : ℝ) =
        ∑ t ∈ Finset.range (n + 1), (n.choose t : ℝ) * (q / tLam) ^ t := by
      refine Finset.sum_congr rfl fun t _ => by simp [mul_comm]
    rw [hrw]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hk)) ?_
    intro t _ _
    positivity
  have h3 : tLam ^ (n - k) * (tLam ^ k * (q / tLam + 1) ^ n) = (q + tLam) ^ n := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, ← mul_pow]
    congr 1
    field_simp [ne_of_gt hlam_pos]
  calc tLam ^ (n - k) * ∑ t ∈ Finset.range (k + 1), (n.choose t : ℝ) * q ^ t
      ≤ tLam ^ (n - k) * (tLam ^ k * (q / tLam + 1) ^ n) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (q + tLam) ^ n := h3

/-- Master real binomial-ratio bound: for `0 < n`, `0 < δ`, and `q > 0` with `n ≤ q * δ`,
`(q * δ / (e * n)) ^ δ * ∑_{t < n + 1 - δ} C(n, t) q^t ≤ q^n`. -/
theorem real_tilted_binomial_bound {n δ : ℕ} (hn : 0 < n) (hδ : 0 < δ) {q : ℝ}
    (hq : 0 < q) (hqδ : (n : ℝ) ≤ q * δ) :
    (q * δ / (Real.exp 1 * n)) ^ δ *
        ∑ t ∈ Finset.range (n + 1 - δ), (n.choose t : ℝ) * q ^ t ≤ q ^ n := by
  by_cases hδn : n < δ
  · have hzero : n + 1 - δ = 0 := by omega
    rw [hzero, Finset.range_zero, Finset.sum_empty, mul_zero]
    positivity
  · have hδ_le : δ ≤ n := Nat.le_of_not_lt hδn
    let k := n - δ
    have hk_le : k ≤ n := Nat.sub_le n δ
    have hrange : n + 1 - δ = k + 1 := by omega
    have hnk : n - k = δ := by omega
    let tLam : ℝ := q * δ / n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlam : 1 ≤ tLam := by
      rw [le_div_iff₀ hn_pos]
      simpa using hqδ
    have htilt := pow_mul_sum_choose_le_add_pow hk_le (le_of_lt hq) hlam
    rw [hnk] at htilt
    have hexp : (q + tLam) ^ n ≤ q ^ n * Real.exp (δ : ℝ) := by
      have hfactor : q + tLam = q * (1 + (δ : ℝ) / n) := by
        dsimp only [tLam]
        field_simp [ne_of_gt hn_pos]
      rw [hfactor, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := Real.add_one_le_exp ((δ : ℝ) / n)
      calc (1 + (δ : ℝ) / n) ^ n
          ≤ (Real.exp ((δ : ℝ) / n)) ^ n := by
            gcongr
            linarith
        _ = Real.exp (n * ((δ : ℝ) / n)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (δ : ℝ) := by
            congr 1
            field_simp [ne_of_gt hn_pos]
    have hprod : tLam ^ δ * ∑ t ∈ Finset.range (k + 1), (n.choose t : ℝ) * q ^ t ≤
        q ^ n * Real.exp (δ : ℝ) := htilt.trans hexp
    have hexp_pos : 0 < Real.exp (δ : ℝ) := Real.exp_pos _
    have hdiv :
        (q * δ / (Real.exp 1 * n)) ^ δ = tLam ^ δ / Real.exp (δ : ℝ) := by
      rw [show (δ : ℝ) = (δ : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul, ← div_pow]
      congr 1
      dsimp only [tLam]
      field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 1)]
    rw [hrange, hdiv, div_mul_eq_mul_div, div_le_iff₀ hexp_pos]
    exact hprod

/-- Pure natural-number exponential-tilting bound: if `3 * n * B ≤ q * δ` with `0 < n` and
`0 < δ`, then `B ^ δ * ∑_{t < n + 1 - δ} C(n, t) q^t ≤ q^n`. -/
theorem nat_tilted_binomial_bound {n δ q B : ℕ} (hn : 0 < n) (hδ : 0 < δ)
    (hB : 3 * n * B ≤ q * δ) :
    B ^ δ * ∑ t ∈ Finset.range (n + 1 - δ), n.choose t * q ^ t ≤ q ^ n := by
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · simp [Nat.zero_pow hδ]
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, zero_mul] at hB
    have : 0 < 3 * n * B := by positivity
    omega
  have hq_real : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn
  have hB_pos_real : (0 : ℝ) < B := by exact_mod_cast hBpos
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hB_real : (3 : ℝ) * n * B ≤ q * δ := by exact_mod_cast hB
  have hqδ : (n : ℝ) ≤ q * δ := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
    nlinarith
  have hbase : (B : ℝ) ≤ q * δ / (Real.exp 1 * n) := by
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hn_real)]
    have hBn_pos : (0 : ℝ) < B * n := mul_pos hB_pos_real hn_real
    have hmul : (B : ℝ) * (Real.exp 1 * n) < (3 : ℝ) * n * B := by nlinarith
    linarith
  have hreal := real_tilted_binomial_bound hn hδ hq_real hqδ
  have hstep :
      (B : ℝ) ^ δ * ∑ t ∈ Finset.range (n + 1 - δ), (n.choose t : ℝ) * (q : ℝ) ^ t ≤
        (q : ℝ) ^ n := by
    calc (B : ℝ) ^ δ * ∑ t ∈ Finset.range (n + 1 - δ), (n.choose t : ℝ) * (q : ℝ) ^ t
        ≤ (q * δ / (Real.exp 1 * n)) ^ δ *
            ∑ t ∈ Finset.range (n + 1 - δ), (n.choose t : ℝ) * (q : ℝ) ^ t := by
          gcongr
      _ ≤ (q : ℝ) ^ n := hreal
  exact_mod_cast hstep

end BinomialTilting

/-! ### Bounded-arity CSP search problems and gadget-lifted monotone functions -/

section CSPLifting

/-- An unsatisfiable Boolean constraint satisfaction problem on `n` Boolean variables with `m`
constraints, each depending on a declared subset of variables. Every Boolean assignment falsifies
at least one constraint, defining a total search problem. -/
structure BoolCSP (n m : ℕ) where
  /-- The set of variables inspected by constraint `j`. -/
  vars : Fin m → Finset (Fin n)
  /-- Truth predicate of constraint `j` on Boolean assignments. -/
  sat : Fin m → (Fin n → Bool) → Bool
  /-- Constraint `j` depends only on the variables in `vars j`. -/
  dependsOn : ∀ (j : Fin m) (x y : Fin n → Bool),
    (∀ v ∈ vars j, x v = y v) → sat j x = sat j y
  /-- Every Boolean assignment falsifies at least one constraint. -/
  unsat : ∀ z : Fin n → Bool, ∃ j : Fin m, sat j z = false

namespace BoolCSP

/-- The canonical falsification polynomial of constraint `j`: evaluates to `0` on satisfying
assignments and `1` on falsifying assignments, with total degree at most `#(vars j)`. -/
noncomputable def falsifyPoly {n m : ℕ} (Φ : BoolCSP n m) (R : Type*) [CommRing R] (j : Fin m) :
    MvPolynomial (Fin n) R :=
  ∑ α : (Φ.vars j → Bool),
    if Φ.sat j (fun i => if hi : i ∈ Φ.vars j then α ⟨i, hi⟩ else false) then 0
    else ∏ v : Φ.vars j, if α v then X v.1 else 1 - X v.1

/-- The list of canonical falsification polynomials for all constraints of `Φ`. -/
noncomputable def falsifyPolys {n m : ℕ} (Φ : BoolCSP n m) (R : Type*) [CommRing R] :
    List (MvPolynomial (Fin n) R) :=
  (List.finRange m).map (Φ.falsifyPoly R)

theorem eval_falsifyPoly {n m : ℕ} (Φ : BoolCSP n m) (R : Type*) [CommRing R]
    (j : Fin m) (z : Fin n → Bool) :
    eval (bitPoint z) (Φ.falsifyPoly R j) = if Φ.sat j z then 0 else 1 := by
  classical
  let αz : Φ.vars j → Bool := fun v => z v.1
  have hterm (α : Φ.vars j → Bool) :
      eval (bitPoint z)
        (∏ v : Φ.vars j, if α v then (X v.1 : MvPolynomial (Fin n) R) else 1 - X v.1) =
        if α = αz then 1 else 0 := by
    rw [map_prod]
    by_cases hα : α = αz
    · subst hα
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun v _ => ?_
      cases hzv : z v.1 <;> simp [αz, hzv, bitVal]
    · simp only [hα, ↓reduceIte]
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hα
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      cases hαv : α v <;> cases hzv : z v.1 <;> simp [αz, hαv, hzv, bitVal] at hv ⊢
  simp only [falsifyPoly, map_sum]
  have hsingle (α : Φ.vars j → Bool) :
      eval (bitPoint z) (if Φ.sat j (fun i => if hi : i ∈ Φ.vars j then α ⟨i, hi⟩ else false) then
        (0 : MvPolynomial (Fin n) R) else ∏ v : Φ.vars j, if α v then X v.1 else 1 - X v.1) =
      if α = αz then
        (if Φ.sat j (fun i => if hi : i ∈ Φ.vars j then α ⟨i, hi⟩ else false) then 0 else 1)
      else 0 := by
    by_cases hsat : Φ.sat j (fun i => if hi : i ∈ Φ.vars j then α ⟨i, hi⟩ else false) = true
    · simp [hsat]
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, hterm α]
  simp_rw [hsingle]
  rw [Finset.sum_ite_eq' Finset.univ αz]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hdep : Φ.sat j (fun i => if hi : i ∈ Φ.vars j then αz ⟨i, hi⟩ else false) = Φ.sat j z :=
    Φ.dependsOn j _ z fun v hv => by simp [αz, hv]
  rw [hdep]

theorem totalDegree_falsifyPoly_le {n m : ℕ} (Φ : BoolCSP n m) (R : Type*) [CommRing R]
    (j : Fin m) :
    (Φ.falsifyPoly R j).totalDegree ≤ (Φ.vars j).card := by
  classical
  refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun α _ => ?_)
  split_ifs
  · simp
  · refine (totalDegree_finsetProd Finset.univ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans ?_
    · have hX : (X v.1 : MvPolynomial (Fin n) R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans (by simp)
      split_ifs
      · exact hX
      · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) hX)
    · simp

end BoolCSP

/-- View any unsatisfiable CNF formula as a `BoolCSP` whose constraints are its clauses. -/
def cnfToBoolCSP {n : ℕ} (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable) :
    BoolCSP n φ.length where
  vars j := ((φ.get j).map Prod.fst).toFinset
  sat j z := (φ.get j).eval z
  dependsOn j x y hxy := by
    have hiff : (φ.get j).eval x = true ↔ (φ.get j).eval y = true := by
      simp only [Clause.eval_eq_true_iff]
      refine exists_congr fun l => and_congr_right fun hl => ?_
      have hmem : l.1 ∈ ((φ.get j).map Prod.fst).toFinset :=
        List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
      rw [hxy l.1 hmem]
    exact Bool.eq_iff_iff.2 hiff
  unsat z := by
    have hnot : ¬ φ.eval z = true := fun h => hunsat ⟨z, h⟩
    rw [CNF.eval_eq_true_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc, hce⟩ := hnot
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hc
    exact ⟨j, Bool.eq_false_iff.2 hce⟩

theorem card_vars_cnfToBoolCSP_le {n : ℕ} (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable)
    (j : Fin φ.length) :
    ((cnfToBoolCSP φ hunsat).vars j).card ≤ (φ.get j).length :=
  (List.toFinset_card_le _).trans_eq (List.length_map _)

/-- The lifted coordinate space `(j : Fin m) × (Φ.vars j → X)` indexing variables of the monotone
Boolean function obtained by composing `Search(Φ)` with a gadget over Alice's alphabet `X`. -/
abbrev LiftedCoord {n m : ℕ} (Φ : BoolCSP n m) (X : Type*) : Type _ :=
  (j : Fin m) × (Φ.vars j → X)

/-- The number of Boolean input coordinates of the lifted monotone function. -/
@[expose] def liftedDim {n m : ℕ} (Φ : BoolCSP n m) (X : Type*) [Fintype X] : ℕ :=
  Fintype.card (LiftedCoord Φ X)

theorem liftedDim_eq_sum {n m : ℕ} (Φ : BoolCSP n m) (X : Type*) [Fintype X] :
    liftedDim Φ X = ∑ j : Fin m, Fintype.card X ^ (Φ.vars j).card := by
  simp [liftedDim, Fintype.card_sigma, Fintype.card_pi]

theorem le_liftedDim {n m : ℕ} (Φ : BoolCSP n m) (X : Type*) [Fintype X]
    (hX : 1 ≤ Fintype.card X) :
    m ≤ liftedDim Φ X := by
  rw [liftedDim_eq_sum]
  calc m = ∑ _j : Fin m, 1 := by simp
    _ ≤ ∑ j : Fin m, Fintype.card X ^ (Φ.vars j).card :=
      Finset.sum_le_sum fun j _ => Nat.one_le_pow _ _ hX

theorem liftedDim_le_of_arity {n m w : ℕ} (Φ : BoolCSP n m) (X : Type*) [Fintype X]
    (hX : 1 ≤ Fintype.card X) (hw : ∀ j, (Φ.vars j).card ≤ w) :
    liftedDim Φ X ≤ m * Fintype.card X ^ w := by
  rw [liftedDim_eq_sum]
  calc ∑ j : Fin m, Fintype.card X ^ (Φ.vars j).card
      ≤ ∑ _j : Fin m, Fintype.card X ^ w :=
        Finset.sum_le_sum fun j _ => Nat.pow_le_pow_right hX (hw j)
    _ = m * Fintype.card X ^ w := by simp

/-- Canonical numbering of the lifted coordinates by `Fin (liftedDim Φ X)`. -/
noncomputable def liftedEquiv {n m : ℕ} (Φ : BoolCSP n m) (X : Type*) [Fintype X] :
    LiftedCoord Φ X ≃ Fin (liftedDim Φ X) :=
  Fintype.equivFin (LiftedCoord Φ X)

/-- Alice's raw monotone encoding of `x : Fin n → X` on `LiftedCoord Φ X`: coordinate `⟨j, α⟩`
is `true` iff `x` agrees with `α` on `Φ.vars j`. -/
@[expose] def encAliceRaw {n m : ℕ} (Φ : BoolCSP n m) {X : Type*} [DecidableEq X]
    (x : Fin n → X) : LiftedCoord Φ X → Bool :=
  fun c => decide (∀ v : Φ.vars c.1, x v.1 = c.2 v)

/-- Bob's raw monotone encoding of `y : Fin n → Y` on `LiftedCoord Φ X`: coordinate `⟨j, α⟩`
is `true` iff constraint `j` is satisfied by the local gadget outputs `v ↦ g (α v) (y v)`. -/
@[expose] def encBobRaw {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} (g : X → Y → Bool)
    (y : Fin n → Y) : LiftedCoord Φ X → Bool :=
  fun c => Φ.sat c.1 (fun i => if hi : i ∈ Φ.vars c.1 then g (c.2 ⟨i, hi⟩) (y i) else false)

/-- Alice's numbered monotone input in `BitString (liftedDim Φ X)`. -/
noncomputable def encAlice {n m : ℕ} (Φ : BoolCSP n m) {X : Type*} [Fintype X] [DecidableEq X]
    (x : Fin n → X) : BitString (liftedDim Φ X) :=
  encAliceRaw Φ x ∘ (liftedEquiv Φ X).symm

/-- Bob's numbered monotone input in `BitString (liftedDim Φ X)`. -/
noncomputable def encBob {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} [Fintype X]
    (g : X → Y → Bool) (y : Fin n → Y) : BitString (liftedDim Φ X) :=
  encBobRaw Φ g y ∘ (liftedEquiv Φ X).symm

/-- **Monotone Karchmer–Wigderson correspondence for lifted CSPs.** Coordinate `⟨j, α⟩` exceeds at
`(encAliceRaw x, encBobRaw y)` iff `x` matches `α` on `Φ.vars j` and constraint `j` is falsified by
the gadget-composed assignment `i ↦ g (x i) (y i)`. -/
theorem exceedsAt_encAliceRaw_encBobRaw_iff {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*}
    [DecidableEq X] (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) (c : LiftedCoord Φ X) :
    ExceedsAt (encAliceRaw Φ x) (encBobRaw Φ g y) c ↔
      (∀ v : Φ.vars c.1, x v.1 = c.2 v) ∧ Φ.sat c.1 (fun i => g (x i) (y i)) = false := by
  simp only [ExceedsAt, encAliceRaw, encBobRaw, decide_eq_true_eq]
  constructor
  · rintro ⟨hα, hsat⟩
    refine ⟨hα, ?_⟩
    rw [← hsat]
    exact Φ.dependsOn c.1 _ _ fun v hv => by simp [hv, hα ⟨v, hv⟩]
  · rintro ⟨hα, hsat⟩
    refine ⟨hα, ?_⟩
    rw [← hsat]
    exact Φ.dependsOn c.1 _ _ fun v hv => by simp [hv, hα ⟨v, hv⟩]

theorem exists_exceedsAt_encAlice_encBob {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*}
    [Fintype X] [DecidableEq X] (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    ∃ c : Fin (liftedDim Φ X), ExceedsAt (encAlice Φ x) (encBob Φ g y) c := by
  obtain ⟨j, hj⟩ := Φ.unsat (fun i => g (x i) (y i))
  let raw : LiftedCoord Φ X := ⟨j, fun v => x v.1⟩
  refine ⟨liftedEquiv Φ X raw, ?_⟩
  have hraw : ExceedsAt (encAliceRaw Φ x) (encBobRaw Φ g y) raw :=
    (exceedsAt_encAliceRaw_encBobRaw_iff Φ g x y raw).2 ⟨fun _ => rfl, hj⟩
  simpa [ExceedsAt, encAlice, encBob, raw] using hraw

open scoped Classical in
/-- The canonical lifted monotone Boolean function `f_{Φ, g}` on `liftedDim Φ X` bits: accepts an
input `u` iff `u` dominates `encAlice Φ x` for some `x : Fin n → X`. -/
noncomputable def liftedFn {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} [Fintype X] [DecidableEq X]
    (_g : X → Y → Bool) : BooleanFunction (liftedDim Φ X) :=
  fun u => decide (∃ x : Fin n → X, ∀ c, encAlice Φ x c = true → u c = true)

theorem monotone_liftedFn {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} [Fintype X] [DecidableEq X]
    (g : X → Y → Bool) :
    Monotone (liftedFn Φ g) := by
  intro u v huv
  by_cases hu : liftedFn Φ g u = true
  · have hv : liftedFn Φ g v = true := by
      simp only [liftedFn, decide_eq_true_eq] at hu ⊢
      obtain ⟨x, hx⟩ := hu
      exact ⟨x, fun c hc => Bool.eq_true_of_true_le (hx c hc ▸ huv c)⟩
    rw [hu, hv]
  · have huf : liftedFn Φ g u = false := Bool.eq_false_iff.2 hu
    rw [huf]
    exact Bool.false_le _

theorem liftedFn_encAlice {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} [Fintype X] [DecidableEq X]
    (g : X → Y → Bool) (x : Fin n → X) :
    liftedFn Φ g (encAlice Φ x) = true := by
  simp only [liftedFn, decide_eq_true_eq]
  exact ⟨x, fun _ h => h⟩

theorem liftedFn_encBob {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} [Fintype X] [DecidableEq X]
    (g : X → Y → Bool) (y : Fin n → Y) :
    liftedFn Φ g (encBob Φ g y) = false := by
  simp only [liftedFn, decide_eq_false_iff_not, not_exists]
  intro x hle
  obtain ⟨c, hc⟩ := exists_exceedsAt_encAlice_encBob Φ g x y
  have h1 := hle c hc.1
  rw [hc.2] at h1
  exact Bool.false_ne_true h1

theorem liftedFn_false {n m : ℕ} (Φ : BoolCSP n m) {X Y : Type*} [Fintype X] [DecidableEq X]
    (g : X → Y → Bool) :
    liftedFn Φ g (fun _ => false) = false := by
  simp only [liftedFn, decide_eq_false_iff_not, not_exists]
  intro x hle
  obtain ⟨j, _⟩ := Φ.unsat (fun _ => false)
  let raw : LiftedCoord Φ X := ⟨j, fun v => x v.1⟩
  have h1 : encAlice Φ x (liftedEquiv Φ X raw) = true := by
    change encAliceRaw Φ x ((liftedEquiv Φ X).symm (liftedEquiv Φ X raw)) = true
    rw [Equiv.symm_apply_apply]
    simp [encAliceRaw, raw]
  exact Bool.false_ne_true (hle _ h1)

/-- **Master Nullstellensatz-degree to monotone span-program lifting theorem (exact binomial
form).** If `Φ : BoolCSP n m` is represented by polynomials `poly : Fin m → MvPolynomial (Fin n) K`
of degree at most `w` with no Nullstellensatz refutation of degree `d` (`w ≤ d`) over `K`, and
`(r : K) ≠ 0`, then any monotone span program over `K` separating `encAlice` from `encBob` for the
`r`-ary equality gadget satisfies
`(r - 1) ^ n ≤ (∑ t < n - (d - w), C(n, t) (r - 1) ^ t) * P.size`. -/
theorem lifting_monotoneSpanProgram_binomial {n m w d r : ℕ} {K : Type*} [Field K]
    (Φ : BoolCSP n m) (poly : Fin m → MvPolynomial (Fin n) K)
    (hdeg : ∀ j, (poly j).totalDegree ≤ w)
    (heval : ∀ j z, eval (bitPoint z) (poly j) = if Φ.sat j z then 0 else 1)
    (hns : ¬ NS.RefutableInDegree ((List.finRange m).map poly ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0)
    (P : MonotoneSpanProgram K (Fin (liftedDim Φ (Fin r))))
    (hP : P.Separates (Set.range (encAlice Φ (X := Fin r)))
      (Set.range (encBob Φ (eqGadget r)))) :
    (r - 1) ^ n ≤ (∑ t ∈ Finset.range (n - (d - w)), n.choose t * (r - 1) ^ t) * P.size := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_isNSDual_of_not_ns_refutableInDegree hns
  let h : (Fin n → Bool) → K := parityTwist ψ
  let M : Matrix (Fin n → Fin r) (Fin n → Fin r) K := eqMatrix r h
  have htop : mobiusCoeff h Finset.univ ≠ 0 := by
    rw [mobiusCoeff_parityTwist_univ, hψ.1]
    exact one_ne_zero
  have hM_lb : (r - 1) ^ n ≤ M.rank := pow_le_rank_eqMatrix hr htop
  have hrank_bound := rank_le_sup_mul_spanProgram_size P
    (encAlice Φ (X := Fin r)) (encBob Φ (eqGadget r))
    (fun x => hP.1 _ ⟨x, rfl⟩) (fun y => hP.2 _ ⟨y, rfl⟩) M
  have hsup_le :
      (Finset.univ.sup fun i : Fin (liftedDim Φ (Fin r)) =>
        (Matrix.of fun x y =>
          if encAlice Φ (X := Fin r) x i = true ∧ encBob Φ (eqGadget r) y i = false
          then M x y else 0).rank) ≤
      ∑ t ∈ Finset.range (n - (d - w)), n.choose t * (r - 1) ^ t := by
    refine Finset.sup_le fun i _ => ?_
    let c : LiftedCoord Φ (Fin r) := (liftedEquiv Φ (Fin r)).symm i
    let rowInd : (Fin n → Fin r) → K := fun x =>
      if ∀ v : Φ.vars c.1, x v.1 = c.2 v then 1 else 0
    let hc : (Fin n → Bool) → K := fun z => h z * eval (bitPoint z) (poly c.1)
    have hmask_eq :
        (Matrix.of fun x y =>
          if encAlice Φ (X := Fin r) x i = true ∧ encBob Φ (eqGadget r) y i = false
          then M x y else 0) =
        Matrix.diagonal rowInd * eqMatrix r hc := by
      ext x y
      rw [Matrix.diagonal_mul]
      simp only [Matrix.of_apply, eqMatrix, M, hc, rowInd]
      have hex :
          (encAlice Φ (X := Fin r) x i = true ∧ encBob Φ (eqGadget r) y i = false) ↔
          (∀ v : Φ.vars c.1, x v.1 = c.2 v) ∧
            Φ.sat c.1 (fun k => eqGadget r (x k) (y k)) = false := by
        simpa [ExceedsAt, encAlice, encBob, c] using
          exceedsAt_encAliceRaw_encBobRaw_iff Φ (eqGadget r) x y c
      rw [heval c.1]
      by_cases hα : ∀ v : Φ.vars c.1, x v.1 = c.2 v
      · cases hsat : Φ.sat c.1 (fun k => eqGadget r (x k) (y k))
        · have hlhs : encAlice Φ (X := Fin r) x i = true ∧ encBob Φ (eqGadget r) y i = false :=
            hex.2 ⟨hα, hsat⟩
          simp [hlhs, hα]
        · have hlhs : ¬ (encAlice Φ (X := Fin r) x i = true ∧
              encBob Φ (eqGadget r) y i = false) := by
            intro h'
            have hfalse := (hex.1 h').2
            rw [hsat] at hfalse
            exact Bool.false_ne_true hfalse.symm
          simp only [hlhs, hα, ↓reduceIte, mul_zero]
      · have hlhs : ¬ (encAlice Φ (X := Fin r) x i = true ∧ encBob Φ (eqGadget r) y i = false) :=
          fun h' => hα (hex.1 h').1
        simp only [hlhs, hα, ↓reduceIte, zero_mul]
    rw [hmask_eq]
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    refine rank_eqMatrix_le_of_mobiusCoeff_eq_zero hr fun S hS => ?_
    have hmem : poly c.1 ∈ (List.finRange m).map poly :=
      List.mem_map.2 ⟨c.1, List.mem_finRange c.1, rfl⟩
    have hdeg_le : (poly c.1).totalDegree + (n - S.card) ≤ d := by
      have hwj := hdeg c.1
      omega
    exact mobiusCoeff_parityTwist_mul_eval_eq_zero hψ hmem hdeg_le
  exact hM_lb.trans (hrank_bound.trans (Nat.mul_le_mul_right P.size hsup_le))

/-- **Real exponential lifting theorem for monotone span programs.** Under the same Nullstellensatz
degree lower bound hypotheses, if `0 < n`, `2 ≤ r`, and `n ≤ (r - 1) * (d - w + 1)`, then
`((r - 1) * (d - w + 1) / (e * n)) ^ (d - w + 1) ≤ P.size`. -/
theorem lifting_monotoneSpanProgram_real {n m w d r : ℕ} {K : Type*} [Field K]
    (Φ : BoolCSP n m) (poly : Fin m → MvPolynomial (Fin n) K)
    (hdeg : ∀ j, (poly j).totalDegree ≤ w)
    (heval : ∀ j z, eval (bitPoint z) (poly j) = if Φ.sat j z then 0 else 1)
    (hns : ¬ NS.RefutableInDegree ((List.finRange m).map poly ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0) (hn : 0 < n) (hr2 : 2 ≤ r)
    (hrn : (n : ℝ) ≤ (r - 1 : ℕ) * (d - w + 1 : ℕ))
    (P : MonotoneSpanProgram K (Fin (liftedDim Φ (Fin r))))
    (hP : P.Separates (Set.range (encAlice Φ (X := Fin r)))
      (Set.range (encBob Φ (eqGadget r)))) :
    (((r - 1 : ℕ) : ℝ) * (d - w + 1 : ℕ) / (Real.exp 1 * n)) ^ (d - w + 1) ≤ P.size := by
  have hbin := lifting_monotoneSpanProgram_binomial Φ poly hdeg heval hns hwd hr P hP
  let δ := d - w + 1
  have hδ : 0 < δ := Nat.succ_pos _
  have hrange : n + 1 - δ = n - (d - w) := by omega
  let S : ℕ := ∑ t ∈ Finset.range (n - (d - w)), n.choose t * (r - 1) ^ t
  have hqpos : (0 : ℝ) < (r - 1 : ℕ) := by
    have : 0 < r - 1 := by omega
    exact_mod_cast this
  have hSpos : (0 : ℝ) < S := by
    have hpow_pos : 0 < (r - 1) ^ n := Nat.pow_pos (by omega)
    have hSnz : 0 < S := by
      by_contra h0
      have hSeq : S = 0 := by omega
      have : (r - 1) ^ n ≤ 0 := by simpa [S, hSeq] using hbin
      omega
    exact_mod_cast hSnz
  have hbin_real : ((r - 1 : ℕ) : ℝ) ^ n ≤ (S : ℝ) * P.size := by exact_mod_cast hbin
  have htilt := real_tilted_binomial_bound hn hδ hqpos hrn
  rw [hrange] at htilt
  have hS_cast :
      ∑ t ∈ Finset.range (n - (d - w)), (n.choose t : ℝ) * ((r - 1 : ℕ) : ℝ) ^ t = (S : ℝ) := by
    simp [S]
  rw [hS_cast] at htilt
  have hle : (((r - 1 : ℕ) : ℝ) * (δ : ℕ) / (Real.exp 1 * n)) ^ δ * (S : ℝ) ≤
      (S : ℝ) * P.size := htilt.trans hbin_real
  rw [mul_comm (S : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hSpos

/-- **Pure natural-number exponential lifting theorem for monotone span programs.** If
`3 * n * B ≤ (r - 1) * (d - w + 1)`, then `B ^ (d - w + 1) ≤ P.size`. -/
theorem lifting_monotoneSpanProgram_nat {n m w d r B : ℕ} {K : Type*} [Field K]
    (Φ : BoolCSP n m) (poly : Fin m → MvPolynomial (Fin n) K)
    (hdeg : ∀ j, (poly j).totalDegree ≤ w)
    (heval : ∀ j z, eval (bitPoint z) (poly j) = if Φ.sat j z then 0 else 1)
    (hns : ¬ NS.RefutableInDegree ((List.finRange m).map poly ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0) (hn : 0 < n)
    (hB : 3 * n * B ≤ (r - 1) * (d - w + 1))
    (P : MonotoneSpanProgram K (Fin (liftedDim Φ (Fin r))))
    (hP : P.Separates (Set.range (encAlice Φ (X := Fin r)))
      (Set.range (encBob Φ (eqGadget r)))) :
    B ^ (d - w + 1) ≤ P.size := by
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · simp [Nat.zero_pow (Nat.succ_pos _)]
  have hbin := lifting_monotoneSpanProgram_binomial Φ poly hdeg heval hns hwd hr P hP
  let δ := d - w + 1
  have hδ : 0 < δ := Nat.succ_pos _
  have hrange : n + 1 - δ = n - (d - w) := by omega
  have hr2 : 1 ≤ r - 1 := by
    by_contra h0
    have hreq : r - 1 = 0 := by omega
    rw [hreq, zero_mul] at hB
    have : 0 < 3 * n * B := by positivity
    omega
  let S : ℕ := ∑ t ∈ Finset.range (n - (d - w)), n.choose t * (r - 1) ^ t
  have hSpos : 0 < S := by
    have hpow_pos : 0 < (r - 1) ^ n := Nat.pow_pos hr2
    by_contra h0
    have hSeq : S = 0 := by omega
    have : (r - 1) ^ n ≤ 0 := by simpa [S, hSeq] using hbin
    omega
  have htilt := nat_tilted_binomial_bound (q := r - 1) hn hδ hB
  rw [hrange] at htilt
  have hle : B ^ δ * S ≤ P.size * S := by
    calc B ^ δ * S ≤ (r - 1) ^ n := htilt
      _ ≤ S * P.size := hbin
      _ = P.size * S := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hle hSpos

/-- **Lifting from an arbitrary bounded-arity `BoolCSP`'s canonical falsification polynomials.** -/
theorem lifting_boolCSP_monotoneSpanProgram_nat {n m w d r B : ℕ} {K : Type*} [Field K]
    (Φ : BoolCSP n m) (hw : ∀ j, (Φ.vars j).card ≤ w)
    (hns : ¬ NS.RefutableInDegree (Φ.falsifyPolys K ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0) (hn : 0 < n)
    (hB : 3 * n * B ≤ (r - 1) * (d - w + 1))
    (P : MonotoneSpanProgram K (Fin (liftedDim Φ (Fin r))))
    (hP : P.Computes (liftedFn Φ (eqGadget r))) :
    B ^ (d - w + 1) ≤ P.size :=
  lifting_monotoneSpanProgram_nat Φ (Φ.falsifyPoly K)
    (fun j => (Φ.totalDegree_falsifyPoly_le K j).trans (hw j))
    (fun j z => Φ.eval_falsifyPoly K j z)
    hns hwd hr hn hB P
    (hP.separates.mono (by rintro _ ⟨x, rfl⟩; exact liftedFn_encAlice Φ (eqGadget r) x)
      (by rintro _ ⟨y, rfl⟩; exact liftedFn_encBob Φ (eqGadget r) y))

/-- **Lifting from CNF Nullstellensatz degree to monotone span-program size.** -/
theorem lifting_cnf_monotoneSpanProgram_nat {n w d r B : ℕ} {K : Type*} [Field K]
    (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable)
    (hw : ∀ c ∈ φ, c.length ≤ w)
    (hns : ¬ NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0) (hn : 0 < n)
    (hB : 3 * n * B ≤ (r - 1) * (d - w + 1))
    (P : MonotoneSpanProgram K (Fin (liftedDim (cnfToBoolCSP φ hunsat) (Fin r))))
    (hP : P.Computes (liftedFn (cnfToBoolCSP φ hunsat) (eqGadget r))) :
    B ^ (d - w + 1) ≤ P.size := by
  have hmap : (List.finRange φ.length).map (fun j => (φ.get j).toBoolPoly K) = φ.toBoolPolys K := by
    rw [CNF.toBoolPolys]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  refine lifting_monotoneSpanProgram_nat (cnfToBoolCSP φ hunsat)
    (fun j => (φ.get j).toBoolPoly K)
    (fun j => (Clause.totalDegree_toBoolPoly_le _).trans (hw _ (List.get_mem φ j)))
    (fun j z => Clause.eval_toBoolPoly z (φ.get j))
    (hmap.symm ▸ hns) hwd hr hn hB P
    (hP.separates.mono (by rintro _ ⟨x, rfl⟩; exact liftedFn_encAlice _ _ x)
      (by rintro _ ⟨y, rfl⟩; exact liftedFn_encBob _ _ y))

/-- **Lifting from CNF Polynomial Calculus degree to monotone span-program size.** -/
theorem lifting_cnf_pc_monotoneSpanProgram_nat {n w d r B : ℕ} {K : Type*} [Field K]
    (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable)
    (hw : ∀ c ∈ φ, c.length ≤ w)
    (hpc : ¬ PC.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0) (hn : 0 < n)
    (hB : 3 * n * B ≤ (r - 1) * (d - w + 1))
    (P : MonotoneSpanProgram K (Fin (liftedDim (cnfToBoolCSP φ hunsat) (Fin r))))
    (hP : P.Computes (liftedFn (cnfToBoolCSP φ hunsat) (eqGadget r))) :
    B ^ (d - w + 1) ≤ P.size :=
  lifting_cnf_monotoneSpanProgram_nat φ hunsat hw (fun hns => hpc (PC.RefutableInDegree.of_ns hns))
    hwd hr hn hB P hP

/-- **Lifting from CNF Nullstellensatz degree to monotone formula size, monotone formula depth,
monotone Karchmer–Wigderson communication complexity, and monotone circuit depth.** -/
theorem lifting_cnf_monotone_models {n w d r : ℕ} {K : Type*} [Field K]
    (φ : CNF (Fin n)) (hunsat : ¬ φ.Satisfiable)
    (hw : ∀ c ∈ φ, c.length ≤ w)
    (hns : ¬ NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms (Fin n) K) d)
    (hwd : w ≤ d) (hr : (r : K) ≠ 0) (hn : 0 < n)
    (hB : 6 * n ≤ (r - 1) * (d - w + 1)) :
    let Φ := cnfToBoolCSP φ hunsat
    let N := liftedDim Φ (Fin r)
    let f : BooleanFunction N := liftedFn Φ (eqGadget r)
    (∀ F : Formula Monotone.signature N, F.Computes Monotone.interpretation f →
      2 ^ (d - w + 1) ≤ F.leafSize ∧ 2 ^ (d - w + 1) ≤ F.size + 1 ∧
      d - w + 1 ≤ F.depthWith Monotone.binaryCost) ∧
    ((d - w + 1 : ℕ) : ℕ∞) ≤ Monotone.eformulaDepth f ∧
    (∀ [NeZero N], ((d - w + 1 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false}) ∧
    (∀ C : Circuit Monotone.signature N 1,
      C.Computes Monotone.interpretation (single f) →
      d - w + 1 ≤ C.depth) := by
  intro Φ N f
  have hB2 : 3 * n * 2 ≤ (r - 1) * (d - w + 1) := by omega
  have hf_false : f (fun _ => false) = false := liftedFn_false Φ (eqGadget r)
  have hF_all : ∀ F : Formula Monotone.signature N, F.Computes Monotone.interpretation f →
      2 ^ (d - w + 1) ≤ F.leafSize ∧ 2 ^ (d - w + 1) ≤ F.size + 1 ∧
      d - w + 1 ≤ F.depthWith Monotone.binaryCost := by
    intro F hF
    have hF0 : F.eval Monotone.interpretation (fun _ => false) = false :=
      (hF _).trans hf_false
    obtain ⟨P, hP, hPsize⟩ := exists_monotoneSpanProgram_of_formula (K := K) hF0
    have hPcomp : P.Computes f := fun x => (hP x).trans (by rw [hF x])
    have hlb : 2 ^ (d - w + 1) ≤ P.size :=
      lifting_cnf_monotoneSpanProgram_nat φ hunsat hw hns hwd hr hn hB2 P hPcomp
    have hleaf : 2 ^ (d - w + 1) ≤ F.leafSize := hlb.trans hPsize
    have hsize : 2 ^ (d - w + 1) ≤ F.size + 1 := by
      have har : ∀ op : Monotone.signature.Op, Monotone.signature.Arity op ≤ 2 := fun op => by
        cases op <;> simp
      have := Formula.leafSize_le har F
      omega
    have hdepth : d - w + 1 ≤ F.depthWith Monotone.binaryCost := by
      have h2 := hleaf.trans (leafSize_le_two_pow_depthWith_binaryCost F)
      exact (Nat.pow_le_pow_iff_right one_lt_two).1 h2
    exact ⟨hleaf, hsize, hdepth⟩
  have hed : ((d - w + 1 : ℕ) : ℕ∞) ≤ Monotone.eformulaDepth f :=
    Formula.le_minDepthWith_iff.2 fun F hF => by exact_mod_cast (hF_all F hF).2.2
  refine ⟨hF_all, hed, ?_, ?_⟩
  · intro _
    rwa [← Monotone.eformulaDepth_eq_ecomplexity f]
  · intro C hC
    have hC0 : C.eval Monotone.interpretation (fun _ => false) 0 = false := by
      simpa [single_apply] using (congrFun (hC (fun _ => false)) 0).trans hf_false
    obtain ⟨P, hP, hPsize⟩ := exists_monotoneSpanProgram_of_circuit_depth (K := K) hC0
    have hPcomp : P.Computes f := fun x =>
      (hP x).trans (by simpa [single_apply] using congrFun (hC x) 0)
    have hlb : 2 ^ (d - w + 1) ≤ P.size :=
      lifting_cnf_monotoneSpanProgram_nat φ hunsat hw hns hwd hr hn hB2 P hPcomp
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 (hlb.trans hPsize)

end CSPLifting

/-! ### Strongly exponential monotone lower bounds from expander Tseitin formulas -/

section StronglyExponential

universe u

/-- On any connected multigraph with at least `2` vertices, every vertex has an incident non-loop
edge, so the Tseitin formula has at least `|V|` clauses. -/
theorem card_le_length_tseitinFormula {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ (CNF.tseitinFormula ends χ).length := by
  have hpos_v (v : V) : 1 ≤ (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).length := by
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne v
    have hreach := hG v w
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ u _ hadj _ =>
      obtain ⟨hne, e, he⟩ := (Multigraph.toSimpleGraph_adj).1 hadj
      have he_inc : e ∈ Multigraph.incidence ends v := by
        rw [Multigraph.mem_incidence_of_ends_eq he]
        exact ⟨Or.inl rfl, hne⟩
      have hne_set : ({A ∈ (Multigraph.incidence ends v).powerset |
          parityOn (Multigraph.incidence ends v) (fun i => decide (i ∈ A)) ≠ χ v}).Nonempty := by
        by_cases hχ : χ v = true
        · refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩⟩
          simp [hχ, parityOn]
        · have hχf : χ v = false := Bool.eq_false_iff.2 hχ
          refine ⟨{e}, Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 he_inc), ?_⟩⟩
          have hfilt : {i ∈ Multigraph.incidence ends v | i = e} = {e} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ he_inc, h⟩⟩
          have hpar : parityOn (Multigraph.incidence ends v) (fun i => decide (i = e)) = true := by
            simp [parityOn, hfilt]
          simp [hpar, hχf]
      rw [CNF.parityOnEq, List.length_map, Finset.length_toList]
      exact Finset.card_pos.2 hne_set
  rw [CNF.tseitinFormula, List.length_flatMap]
  have hsum : (Finset.univ.toList.map fun v =>
      (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).length).sum =
      ∑ v : V, (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).length := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).length :=
      Finset.sum_le_sum fun v _ => hpos_v v

/-- **Strongly exponential monotone lower bounds from expander Tseitin formulas.**
For every `n ≥ 8640000`, there exists an input length `N` with `n ≤ N ≤ 2 ^ 3240 * n` and a
single monotone Boolean function `f : BooleanFunction N` (the lifted Tseitin search function on an
expander with constant equality-gadget size `2 ^ 26`) such that:

1. Over every field `K` of characteristic other than `2` (in particular every finite field of odd
   characteristic), every monotone span program computing `f` has size at least
   `2 ^ (n / 72000)` (hence at least `2 ^ (N / (72000 * 2 ^ 3240))`).
2. Every monotone formula computing `f` has leaf size at least `2 ^ (n / 72000)` and gate size at
   least `2 ^ (n / 72000) - 1`.
3. The monotone formula depth and monotone Karchmer–Wigderson communication complexity of `f` are
   both at least `n / 72000` (hence at least `N / (72000 * 2 ^ 3240)`).
4. Every monotone circuit computing `f` has depth at least `n / 72000` (hence at least
   `N / (72000 * 2 ^ 3240)`). -/
theorem exists_strongly_exponential_monotone_family :
    ∀ n ≥ 8640000, ∃ N : ℕ, n ≤ N ∧ N ≤ 2 ^ 3240 * n ∧ ∃ f : BooleanFunction N,
      Monotone f ∧
      (∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
        ∀ P : MonotoneSpanProgram K (Fin N), P.Computes f →
          2 ^ (n / 72000) ≤ P.size ∧ 2 ^ (N / (72000 * 2 ^ 3240)) ≤ P.size) ∧
      (∀ F : Formula Monotone.signature N, F.Computes Monotone.interpretation f →
        2 ^ (n / 72000) ≤ F.leafSize ∧ 2 ^ (n / 72000) ≤ F.size + 1) ∧
      ((n / 72000 : ℕ) : ℕ∞) ≤ Monotone.eformulaDepth f ∧
      (∀ [NeZero N], ((n / 72000 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false}) ∧
      (∀ C : Circuit Monotone.signature N 1,
        C.Computes Monotone.interpretation (single f) →
        n / 72000 ≤ C.depth ∧ N / (72000 * 2 ^ 3240) ≤ C.depth) := by
  intro n hn
  obtain ⟨m, hm_le, ends, χ, hdeg, hG, he, hlen_le, hcl_len, -, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  let φ : CNF (Fin m) := CNF.tseitinFormula ends χ
  let Φ : BoolCSP m φ.length := cnfToBoolCSP φ hunsat
  let r : ℕ := 2 ^ 26
  let N : ℕ := liftedDim Φ (Fin r)
  let f : BooleanFunction N := liftedFn Φ (eqGadget r)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmeq : m = 0 := by omega
    obtain ⟨v₁, hv₁⟩ : ∃ v : Fin n, v ≠ ⟨0, by omega⟩ :=
      ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this⟩
    obtain ⟨p⟩ := hG ⟨0, by omega⟩ v₁
    cases p with
    | nil => exact hv₁ rfl
    | @cons _ _ _ hadj _ =>
      obtain ⟨_, e, _⟩ := (Multigraph.toSimpleGraph_adj).1 hadj
      exact Nat.not_lt_zero e.val (hmeq ▸ e.isLt)
  have hlen_ge : n ≤ φ.length := by
    simpa [Fintype.card_fin] using
      card_le_length_tseitinFormula (ends := ends) (χ := χ) hG (by rw [Fintype.card_fin]; omega)
  have hN_ge : n ≤ N :=
    hlen_ge.trans (le_liftedDim Φ (Fin r) (by simp [r]))
  have hN_le : N ≤ 2 ^ 3240 * n := by
    have harity : ∀ j, (Φ.vars j).card ≤ 120 := fun j =>
      (card_vars_cnfToBoolCSP_le φ hunsat j).trans (hcl_len _ (List.get_mem φ j))
    have h1 := liftedDim_le_of_arity Φ (Fin r) (by simp [r]) harity
    simp only [Fintype.card_fin] at h1
    calc N ≤ φ.length * r ^ 120 := h1
      _ ≤ (2 ^ 120 * n) * (2 ^ 26) ^ 120 := Nat.mul_le_mul_right _ hlen_le
      _ = (2 ^ 120 * (2 ^ 26) ^ 120) * n := by ac_rfl
      _ = 2 ^ 3240 * n := by rw [← pow_mul, ← pow_add]
  have hN_div : N / (72000 * 2 ^ 3240) ≤ n / 72000 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have hq : n ≤ 72000 * (n / 72000) + 71999 := by omega
    have hmul : 2 ^ 3240 * n ≤ 2 ^ 3240 * (72000 * (n / 72000) + 71999) :=
      Nat.mul_le_mul_left _ hq
    omega
  let d : ℕ := n / 36000 - 1
  have hwd : 120 ≤ d := by omega
  have hδ_ge : n / 72000 ≤ d - 120 + 1 := by omega
  have hB6 : 6 * m ≤ (r - 1) * (d - 120 + 1) := by
    have h1 : 6 * m ≤ 720 * n := by omega
    have h2 : 720 * n ≤ (2 ^ 26 - 1) * (n / 72000) := by omega
    exact h1.trans (h2.trans (Nat.mul_le_mul_left _ hδ_ge))
  have hns_field : ∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
      ¬ NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms (Fin m) K) d := by
    intro K _ h2 href
    have hcut : Multigraph.minBalancedCut ends ≤ 2 * d :=
      Tseitin.minBalancedCut_le_two_mul_of_ns_refutableInDegree h2 hG href
    have hcut_real : (n : ℝ) / 18000 ≤ 2 * (d : ℝ) := he.trans (by exact_mod_cast hcut)
    have hnd : n ≤ 36000 * d := by
      have : (n : ℝ) ≤ 36000 * (d : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hr_ne_zero : ∀ (K : Type u) [Field K], (2 : K) ≠ 0 → (r : K) ≠ 0 := by
    intro K _ h2
    change ((2 ^ 26 : ℕ) : K) ≠ 0
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero 26 h2
  have hmod_Q := lifting_cnf_monotone_models (K := ℚ) φ hunsat hcl_len
    (by
      intro href
      have hcut : Multigraph.minBalancedCut ends ≤ 2 * d :=
        Tseitin.minBalancedCut_le_two_mul_of_ns_refutableInDegree (by norm_num) hG href
      have hcut_real : (n : ℝ) / 18000 ≤ 2 * (d : ℝ) := he.trans (by exact_mod_cast hcut)
      have hnd : n ≤ 36000 * d := by
        have : (n : ℝ) ≤ 36000 * (d : ℝ) := by linarith
        exact_mod_cast this
      omega)
    hwd (by norm_num [r]) hm_pos hB6
  refine ⟨N, hN_ge, hN_le, f, monotone_liftedFn Φ (eqGadget r), ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 P hP
    have hlb : 2 ^ (d - 120 + 1) ≤ P.size :=
      lifting_cnf_monotoneSpanProgram_nat φ hunsat hcl_len (hns_field K h2) hwd (hr_ne_zero K h2)
        hm_pos (by omega) P hP
    have h1 : 2 ^ (n / 72000) ≤ P.size := (Nat.pow_le_pow_right two_pos hδ_ge).trans hlb
    exact ⟨h1, (Nat.pow_le_pow_right two_pos hN_div).trans h1⟩
  · intro F hF
    have h1 := hmod_Q.1 F hF
    exact ⟨(Nat.pow_le_pow_right two_pos hδ_ge).trans h1.1,
      (Nat.pow_le_pow_right two_pos hδ_ge).trans h1.2.1⟩
  · exact (by exact_mod_cast hδ_ge : ((n / 72000 : ℕ) : ℕ∞) ≤ ((d - 120 + 1 : ℕ) : ℕ∞)).trans
      hmod_Q.2.1
  · intro _
    exact (by exact_mod_cast hδ_ge : ((n / 72000 : ℕ) : ℕ∞) ≤ ((d - 120 + 1 : ℕ) : ℕ∞)).trans
      hmod_Q.2.2.1
  · intro C hC
    have h1 := hδ_ge.trans (hmod_Q.2.2.2 C hC)
    exact ⟨h1, hN_div.trans h1⟩

/-- Instantiation of `exists_strongly_exponential_monotone_family` over the finite field `ZMod p`
for every odd prime `p`. -/
theorem exists_strongly_exponential_monotone_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∀ n ≥ 8640000, ∃ N : ℕ, n ≤ N ∧ N ≤ 2 ^ 3240 * n ∧ ∃ f : BooleanFunction N,
      Monotone f ∧
      ∀ P : MonotoneSpanProgram (ZMod p) (Fin N), P.Computes f →
        2 ^ (n / 72000) ≤ P.size ∧ 2 ^ (N / (72000 * 2 ^ 3240)) ≤ P.size := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd two_pos hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  intro n hn
  obtain ⟨N, hN_ge, hN_le, f, hmono, hsp, -, -, -, -⟩ :=
    exists_strongly_exponential_monotone_family.{0} n hn
  exact ⟨N, hN_ge, hN_le, f, hmono, hsp (ZMod p) h2⟩

end StronglyExponential

/-! ### Concrete finite non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete 2-variable conjunction monotone span program of size `2` over any field `K`. -/
def andTwoSP (K : Type*) [Field K] : MonotoneSpanProgram K (Fin 2) :=
  (MonotoneSpanProgram.var (K := K) (0 : Fin 2)).and (MonotoneSpanProgram.var (K := K) (1 : Fin 2))

theorem andTwoSP_size_and_computes (K : Type*) [Field K] :
    (andTwoSP K).size = 2 ∧
    (andTwoSP K).Computes (fun x : BitString 2 => x 0 && x 1) := by
  refine ⟨by simp [andTwoSP], fun x => ?_⟩
  simp [andTwoSP, MonotoneSpanProgram.accepts_and_iff, MonotoneSpanProgram.accepts_var_iff]

/-- Concrete 2-variable disjunction monotone span program of size `2` over any field `K`. -/
def orTwoSP (K : Type*) [Field K] : MonotoneSpanProgram K (Fin 2) :=
  (MonotoneSpanProgram.var (K := K) (0 : Fin 2)).or (MonotoneSpanProgram.var (K := K) (1 : Fin 2))

theorem orTwoSP_size_and_computes (K : Type*) [Field K] :
    (orTwoSP K).size = 2 ∧
    (orTwoSP K).Computes (fun x : BitString 2 => x 0 || x 1) := by
  refine ⟨by simp [orTwoSP], fun x => ?_⟩
  simp [orTwoSP, MonotoneSpanProgram.accepts_or_iff, MonotoneSpanProgram.accepts_var_iff]

/-- Concrete non-vacuity witness over the finite field `ZMod 3`: the linear system
`[X 0 + X 1 - 1, X 0 - X 1]` has no Boolean solution, yet the constant weight `1` on `{0, 1}^2`
is a degree-`1` Nullstellensatz dual, ruling out any degree-`1` Nullstellensatz refutation over
`ZMod 3`. -/
theorem concrete_nsDual_zmod3 :
    let F : List (MvPolynomial (Fin 2) (ZMod 3)) := [X 0 + X 1 - 1, X 0 - X 1]
    (∀ x : Fin 2 → Bool, ¬ Algebraic.IsBoolSolution F x) ∧
    IsNSDual F 1 (fun _ => (1 : ZMod 3)) ∧
    ¬ NS.RefutableInDegree (F ++ boolAxioms (Fin 2) (ZMod 3)) 1 := by
  intro F
  have hunsat : ∀ x : Fin 2 → Bool, ¬ Algebraic.IsBoolSolution F x := by
    intro x hx
    have h1 := hx (X 0 + X 1 - 1) (by simp [F])
    have h2 := hx (X 0 - X 1) (by simp [F])
    simp only [map_sub, map_add, eval_X, map_one] at h1 h2
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [hx0, hx1, bitVal] at h1 h2
  have hdeg_add : (X 0 + X 1 - 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree = 1 := by
    refine le_antisymm ?_ ?_
    · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one 0) (totalDegree_X_le_one 1)))
        (by rw [totalDegree_one]; omega))
    · have hcoeff :
          (X 0 + X 1 - 1 : MvPolynomial (Fin 2) (ZMod 3)).coeff (Finsupp.single 0 1) ≠ 0 := by
        simp [coeff_X, coeff_one, Finsupp.single_eq_single_iff, eq_comm, Finsupp.single_eq_zero]
      have hmem : Finsupp.single (0 : Fin 2) 1 ∈
          (X 0 + X 1 - 1 : MvPolynomial (Fin 2) (ZMod 3)).support :=
        MvPolynomial.mem_support_iff.2 hcoeff
      simpa using MvPolynomial.le_totalDegree hmem
  have hdeg_sub : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree = 1 := by
    refine le_antisymm ?_ ?_
    · exact (totalDegree_sub _ _).trans
        (max_le (totalDegree_X_le_one 0) (totalDegree_X_le_one 1))
    · have hcoeff : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)).coeff (Finsupp.single 0 1) ≠ 0 := by
        simp [coeff_X, Finsupp.single_eq_single_iff]
      have hmem : Finsupp.single (0 : Fin 2) 1 ∈
          (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)).support :=
        MvPolynomial.mem_support_iff.2 hcoeff
      simpa using MvPolynomial.le_totalDegree hmem
  have hsum_one : (∑ _z : Fin 2 → Bool, (1 : ZMod 3)) = 1 := by decide
  have hdual : IsNSDual F 1 (fun _ => (1 : ZMod 3)) := by
    refine ⟨hsum_one, ?_⟩
    intro f hf g hfg
    have hsum_eval : ∀ (p : MvPolynomial (Fin 2) (ZMod 3)),
        p = X 0 + X 1 - 1 ∨ p = X 0 - X 1 →
        ∑ z : Fin 2 → Bool, eval (bitPoint z) p = 0 := by
      intro p hp
      have hcube : ∀ u : (Fin 2 → Bool) → ZMod 3,
          ∑ z : Fin 2 → Bool, u z =
            u (fun _ => false) + u (fun i => decide (i = 0)) +
            u (fun i => decide (i = 1)) + u (fun _ => true) := by
        intro u
        have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
            {fun _ => false, fun i => decide (i = 0), fun i => decide (i = 1), fun _ => true} := by
          ext z
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          cases h0 : z 0 <;> cases h1 : z 1
          · left; funext i; fin_cases i <;> assumption
          · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
          · right; left; funext i; fin_cases i <;> simp [h0, h1]
          · right; right; right; funext i; fin_cases i <;> assumption
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [hcube]
      rcases hp with rfl | rfl <;> simp [bitVal]
    have hf_cases : f = X 0 + X 1 - 1 ∨ f = X 0 - X 1 := by simpa [F] using hf
    have hf_deg : f.totalDegree = 1 := by
      rcases hf_cases with rfl | rfl
      · exact hdeg_add
      · exact hdeg_sub
    have hg0 : g.totalDegree = 0 := by omega
    have hgC : g = C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hg0
    rw [hgC]
    simp only [one_mul, eval_C, ← Finset.sum_mul, hsum_eval f hf_cases, zero_mul]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨hunsat, hdual, not_ns_refutableInDegree_of_isNSDual hdual⟩

/-- Concrete non-vacuity witness for `rank_eqMatrix` over `ZMod 3`: for `n = 1` and `r = 2`, the
equality-gadget lifted matrix of the parity sign function has rank `1` (matching `(2 - 1) ^ 1`). -/
theorem concrete_rank_eqMatrix_zmod3 :
    (eqMatrix (n := 1) 2 (fun z : Fin 1 → Bool => if z 0 then (1 : ZMod 3) else -1)).rank = 1 := by
  have h2 : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, ({0} : Finset (Fin 1))} := by
    ext T
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ T
    · right; ext i; fin_cases i; simp [h0]
    · left; ext i; fin_cases i; simp [h0]
  have hmc0 : mobiusCoeff (fun z : Fin 1 → Bool => if z 0 then (1 : ZMod 3) else -1) ∅ = -1 := by
    decide
  have hmc1 :
      mobiusCoeff (fun z : Fin 1 → Bool => if z 0 then (1 : ZMod 3) else -1)
        ({0} : Finset (Fin 1)) = 2 := by
    decide
  have heig0 :
      eqEigenvalue 2 (fun z : Fin 1 → Bool => if z 0 then (1 : ZMod 3) else -1) ∅ = 0 := by
    unfold eqEigenvalue
    rw [huniv, Finset.sum_pair (by decide)]
    simp [hmc0, hmc1]
  have heig1 :
      eqEigenvalue 2 (fun z : Fin 1 → Bool => if z 0 then (1 : ZMod 3) else -1)
        ({0} : Finset (Fin 1)) ≠ 0 := by
    have hu : ({0} : Finset (Fin 1)) = Finset.univ := by decide
    rw [hu, eqEigenvalue_univ, ← hu, hmc1]
    decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [rank_eqMatrix h2, huniv, Finset.sum_pair (by decide)]
  simp [heig0, heig1]

end ConcreteWitnesses

end Monotone

end Cslib.Circuits
