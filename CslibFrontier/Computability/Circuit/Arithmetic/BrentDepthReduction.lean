module

public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.VP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brent's Depth Reduction for Arithmetic Formulas over Commutative Semirings

Any arithmetic formula `F` over `Cslib.Circuits.arithSignature K` for a commutative semiring `K`
can be rewritten into a balanced equivalent formula `F'` with polynomially bounded size and
logarithmic depth:

* `nodeWeight F' ≤ (nodeWeight F) ^ 3` (equivalently, `F'.size ≤ (2 * F.size + 1) ^ 3`),
* `F'.depth ≤ 6 * Nat.log 2 (nodeWeight F) + 7`,
* `F'` computes the exact same formal polynomial in `MvPolynomial (Fin n) K` and the same function
  under every commutative semiring homomorphism evaluation `K →+* R`.

Because the balanced-subtree decomposition `F = A * (L ⊕/⊗ R) + B` maintains the path product `A`
and off-path sum `B` directly along the root-to-subtree path without subtracting `F(1) - F(0)`,
it requires no additive inverses and holds over arbitrary commutative semirings (including
idempotent
and tropical semirings).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

variable {K : Type*} {n : ℕ}

/-- Binary addition gate in an arithmetic formula. -/
@[expose] def addFormula (F G : Formula (arithSignature K) n) : Formula (arithSignature K) n :=
  Formula.gate₂ (σ := arithSignature K) .add rfl F G

/-- Binary multiplication gate in an arithmetic formula. -/
@[expose] def mulFormula (F G : Formula (arithSignature K) n) : Formula (arithSignature K) n :=
  Formula.gate₂ (σ := arithSignature K) .mul rfl F G

/-- Total number of nodes (operation gates, constants, and input leaves) in a formula. -/
@[expose] def nodeWeight (F : Formula (arithSignature K) n) : ℕ :=
  F.size + F.leafSize

@[simp] theorem nodeWeight_input (i : Fin n) :
    nodeWeight (Formula.input i : Formula (arithSignature K) n) = 1 := by
  simp [nodeWeight]

@[simp] theorem nodeWeight_const (c : K) :
    nodeWeight (Formula.gate (σ := arithSignature K) (.const c) Fin.elim0 :
      Formula (arithSignature K) n) = 1 := by
  simp [nodeWeight, Formula.size_gate, Formula.leafSize_gate]

@[simp] theorem nodeWeight_addFormula (F G : Formula (arithSignature K) n) :
    nodeWeight (addFormula F G) = nodeWeight F + nodeWeight G + 1 := by
  simp only [nodeWeight, addFormula, Formula.size_gate₂, Formula.leafSize_gate₂]
  omega

@[simp] theorem nodeWeight_mulFormula (F G : Formula (arithSignature K) n) :
    nodeWeight (mulFormula F G) = nodeWeight F + nodeWeight G + 1 := by
  simp only [nodeWeight, mulFormula, Formula.size_gate₂, Formula.leafSize_gate₂]
  omega

theorem one_le_nodeWeight (F : Formula (arithSignature K) n) : 1 ≤ nodeWeight F := by
  cases F with
  | input i => simp
  | gate op args =>
    simp only [nodeWeight, Formula.size_gate, Formula.leafSize_gate]
    omega

theorem nodeWeight_le_two_mul_size_add_one (F : Formula (arithSignature K) n) :
    nodeWeight F ≤ 2 * F.size + 1 := by
  have hr : ∀ op : ArithOp K, (arithSignature K).Arity op ≤ 2 := by
    intro op
    cases op <;> simp
  have hleaf := Formula.leafSize_le hr F
  simp only [nodeWeight]
  omega

@[simp] theorem eval_addFormula {R : Type*} [Semiring R] (constant : K → R)
    (F G : Formula (arithSignature K) n) (x : Fin n → R) :
    (addFormula F G).eval (arithInterpretationWith K constant) x =
      F.eval (arithInterpretationWith K constant) x +
        G.eval (arithInterpretationWith K constant) x := by
  simp [addFormula, Formula.eval_gate₂]

@[simp] theorem eval_mulFormula {R : Type*} [Semiring R] (constant : K → R)
    (F G : Formula (arithSignature K) n) (x : Fin n → R) :
    (mulFormula F G).eval (arithInterpretationWith K constant) x =
      F.eval (arithInterpretationWith K constant) x *
        G.eval (arithInterpretationWith K constant) x := by
  simp [mulFormula, Formula.eval_gate₂]

@[simp] theorem depth_addFormula (F G : Formula (arithSignature K) n) :
    (addFormula F G).depth = max F.depth G.depth + 1 := by
  simpa [addFormula] using Formula.depthWith_gate₂ (σ := arithSignature K) 1 F G

@[simp] theorem depth_mulFormula (F G : Formula (arithSignature K) n) :
    (mulFormula F G).depth = max F.depth G.depth + 1 := by
  simpa [mulFormula] using Formula.depthWith_gate₂ (σ := arithSignature K) 1 F G

private def optWeight : Option (Formula (arithSignature K) n) → ℕ
  | none => 0
  | some F => nodeWeight F

private def optEvalOne {R : Type*} [Semiring R] (constant : K → R)
    (F : Option (Formula (arithSignature K) n)) (x : Fin n → R) : R :=
  match F with
  | none => 1
  | some f => f.eval (arithInterpretationWith K constant) x

private def optEvalZero {R : Type*} [Semiring R] (constant : K → R)
    (F : Option (Formula (arithSignature K) n)) (x : Fin n → R) : R :=
  match F with
  | none => 0
  | some f => f.eval (arithInterpretationWith K constant) x

private theorem gate_args_eq_addFormula (args : Fin 2 → Formula (arithSignature K) n) :
    Formula.gate (σ := arithSignature K) .add args = addFormula (args 0) (args 1) := by
  simp only [addFormula, Formula.gate₂]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem gate_args_eq_mulFormula (args : Fin 2 → Formula (arithSignature K) n) :
    Formula.gate (σ := arithSignature K) .mul args = mulFormula (args 0) (args 1) := by
  simp only [mulFormula, Formula.gate₂]
  congr 1
  funext j
  fin_cases j <;> rfl

private structure FormulaSplit (K : Type*) (n : ℕ) where
  isMul : Bool
  L : Formula (arithSignature K) n
  R : Formula (arithSignature K) n
  A : Option (Formula (arithSignature K) n)
  B : Option (Formula (arithSignature K) n)

private def evalSplit {R : Type*} [Semiring R] (constant : K → R)
    (s : FormulaSplit K n) (x : Fin n → R) : R :=
  let lr := if s.isMul then
    s.L.eval (arithInterpretationWith K constant) x *
      s.R.eval (arithInterpretationWith K constant) x
  else
    s.L.eval (arithInterpretationWith K constant) x +
      s.R.eval (arithInterpretationWith K constant) x
  optEvalOne constant s.A x * lr + optEvalZero constant s.B x

private theorem splitFormula_exists (F : Formula (arithSignature K) n)
    (m : ℕ) (_ : 1 ≤ m) (hmF : m < nodeWeight F) :
    ∃ s : FormulaSplit K n,
      nodeWeight s.L ≤ m ∧
      nodeWeight s.R ≤ m ∧
      m < nodeWeight s.L + nodeWeight s.R + 1 ∧
      optWeight s.A + (nodeWeight s.L + nodeWeight s.R + 1) ≤ nodeWeight F ∧
      optWeight s.B + (nodeWeight s.L + nodeWeight s.R + 1) ≤ nodeWeight F ∧
      ∀ {R : Type*} [CommSemiring R] (constant : K → R) (x : Fin n → R),
        F.eval (arithInterpretationWith K constant) x = evalSplit constant s x := by
  induction F with
  | input i =>
    simp only [nodeWeight_input] at hmF
    omega
  | gate op args ih =>
    cases op with
    | const c =>
      have h0 : nodeWeight (Formula.gate (σ := arithSignature K) (.const c) args) = 1 := by
        simp [nodeWeight, Formula.size_gate, Formula.leafSize_gate]
      omega
    | add =>
      have heq := gate_args_eq_addFormula args
      rw [heq]
      have hnw : nodeWeight (addFormula (args 0) (args 1)) =
          nodeWeight (args 0) + nodeWeight (args 1) + 1 := nodeWeight_addFormula _ _
      by_cases h0 : nodeWeight (args 0) ≤ m
      · by_cases h1 : nodeWeight (args 1) ≤ m
        · refine ⟨⟨false, args 0, args 1, none, none⟩, h0, h1, ?_,
            by simp [optWeight, hnw], by simp [optWeight, hnw], fun constant x => ?_⟩
          · rw [heq] at hmF
            rw [hnw] at hmF
            exact hmF
          · simp [evalSplit, optEvalOne, optEvalZero]
        · have hm1' : m < nodeWeight (args 1) := by omega
          obtain ⟨s, hsL, hsR, hsg, hsA, hsB, hse⟩ := ih 1 hm1'
          refine ⟨⟨s.isMul, s.L, s.R, s.A,
              some (match s.B with | none => args 0 | some b => addFormula (args 0) b)⟩,
            hsL, hsR, hsg, ?_, ?_, fun constant x => ?_⟩
          · simp only [hnw]
            omega
          · cases hB : s.B with
            | none =>
              simp only [optWeight, hnw]
              omega
            | some b =>
              simp only [optWeight, hB] at hsB
              simp only [optWeight, nodeWeight_addFormula, hnw]
              omega
          · simp only [eval_addFormula, hse constant x, evalSplit]
            cases hB : s.B with
            | none =>
              simp only [optEvalZero]
              ring
            | some b =>
              simp only [optEvalZero, eval_addFormula]
              ring
      · have hm0' : m < nodeWeight (args 0) := by omega
        obtain ⟨s, hsL, hsR, hsg, hsA, hsB, hse⟩ := ih 0 hm0'
        refine ⟨⟨s.isMul, s.L, s.R, s.A,
            some (match s.B with | none => args 1 | some b => addFormula b (args 1))⟩,
          hsL, hsR, hsg, ?_, ?_, fun constant x => ?_⟩
        · simp only [hnw]
          omega
        · cases hB : s.B with
          | none =>
            simp only [optWeight, hnw]
            omega
          | some b =>
            simp only [optWeight, hB] at hsB
            simp only [optWeight, nodeWeight_addFormula, hnw]
            omega
        · simp only [eval_addFormula, hse constant x, evalSplit]
          cases hB : s.B with
          | none =>
            simp only [optEvalZero, add_zero]
          | some b =>
            simp only [optEvalZero, eval_addFormula, add_assoc]
    | mul =>
      have heq := gate_args_eq_mulFormula args
      rw [heq]
      have hnw : nodeWeight (mulFormula (args 0) (args 1)) =
          nodeWeight (args 0) + nodeWeight (args 1) + 1 := nodeWeight_mulFormula _ _
      by_cases h0 : nodeWeight (args 0) ≤ m
      · by_cases h1 : nodeWeight (args 1) ≤ m
        · refine ⟨⟨true, args 0, args 1, none, none⟩, h0, h1, ?_,
            by simp [optWeight, hnw], by simp [optWeight, hnw], fun constant x => ?_⟩
          · rw [heq] at hmF
            rw [hnw] at hmF
            exact hmF
          · simp [evalSplit, optEvalOne, optEvalZero]
        · have hm1' : m < nodeWeight (args 1) := by omega
          obtain ⟨s, hsL, hsR, hsg, hsA, hsB, hse⟩ := ih 1 hm1'
          refine ⟨⟨s.isMul, s.L, s.R,
              some (match s.A with | none => args 0 | some a => mulFormula (args 0) a),
              s.B.map (fun b => mulFormula (args 0) b)⟩,
            hsL, hsR, hsg, ?_, ?_, fun constant x => ?_⟩
          · cases hA : s.A with
            | none =>
              simp only [optWeight, hnw]
              omega
            | some a =>
              simp only [optWeight, hA] at hsA
              simp only [optWeight, nodeWeight_mulFormula, hnw]
              omega
          · cases hB : s.B with
            | none =>
              simp only [Option.map_none, optWeight, hnw]
              omega
            | some b =>
              simp only [optWeight, hB] at hsB
              simp only [Option.map_some, optWeight, nodeWeight_mulFormula, hnw]
              omega
          · simp only [eval_mulFormula, hse constant x, evalSplit]
            rw [mul_add]
            congr 1
            · cases hA : s.A with
              | none =>
                simp only [optEvalOne, one_mul]
              | some a =>
                simp only [optEvalOne, eval_mulFormula, mul_assoc]
            · cases hB : s.B with
              | none =>
                simp only [Option.map_none, optEvalZero, mul_zero]
              | some b =>
                simp only [Option.map_some, optEvalZero, eval_mulFormula]
      · have hm0' : m < nodeWeight (args 0) := by omega
        obtain ⟨s, hsL, hsR, hsg, hsA, hsB, hse⟩ := ih 0 hm0'
        refine ⟨⟨s.isMul, s.L, s.R,
            some (match s.A with | none => args 1 | some a => mulFormula a (args 1)),
            s.B.map (fun b => mulFormula b (args 1))⟩,
          hsL, hsR, hsg, ?_, ?_, fun constant x => ?_⟩
        · cases hA : s.A with
          | none =>
            simp only [optWeight, hnw]
            omega
          | some a =>
            simp only [optWeight, hA] at hsA
            simp only [optWeight, nodeWeight_mulFormula, hnw]
            omega
        · cases hB : s.B with
          | none =>
            simp only [Option.map_none, optWeight, hnw]
            omega
          | some b =>
            simp only [optWeight, hB] at hsB
            simp only [Option.map_some, optWeight, nodeWeight_mulFormula, hnw]
            omega
        · simp only [eval_mulFormula, hse constant x, evalSplit]
          rw [add_mul]
          congr 1
          · cases hA : s.A with
            | none =>
              simp only [optEvalOne]
              ring
            | some a =>
              simp only [optEvalOne, eval_mulFormula]
              ring
          · cases hB : s.B with
            | none =>
              simp only [Option.map_none, optEvalZero, zero_mul]
            | some b =>
              simp only [Option.map_some, optEvalZero, eval_mulFormula]

private theorem two_mul_cubed_ineq {N a b c d : ℕ} (hN : 3 ≤ N)
    (ha : a ≤ 2 * N / 3) (hb : b ≤ 2 * N / 3) (hc : c ≤ N / 3) (hd : d ≤ N / 3) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + 3 ≤ N ^ 3 := by
  have ha' : a ^ 3 ≤ (2 * N / 3) ^ 3 := Nat.pow_le_pow_left ha 3
  have hb' : b ^ 3 ≤ (2 * N / 3) ^ 3 := Nat.pow_le_pow_left hb 3
  have hc' : c ^ 3 ≤ (N / 3) ^ 3 := Nat.pow_le_pow_left hc 3
  have hd' : d ^ 3 ≤ (N / 3) ^ 3 := Nat.pow_le_pow_left hd 3
  have hq : 3 * (2 * N / 3) ≤ 2 * N := Nat.mul_div_le (2 * N) 3
  have hr : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
  have hq3 : 27 * (2 * N / 3) ^ 3 ≤ 8 * N ^ 3 := by
    calc 27 * (2 * N / 3) ^ 3 = (3 * (2 * N / 3)) ^ 3 := by ring
      _ ≤ (2 * N) ^ 3 := Nat.pow_le_pow_left hq 3
      _ = 8 * N ^ 3 := by ring
  have hr3 : 27 * (N / 3) ^ 3 ≤ N ^ 3 := by
    calc 27 * (N / 3) ^ 3 = (3 * (N / 3)) ^ 3 := by ring
      _ ≤ N ^ 3 := Nat.pow_le_pow_left hr 3
  have hN3 : 9 ≤ N ^ 3 := by
    have : 27 ≤ N ^ 3 := calc 27 = 3 ^ 3 := by norm_num
      _ ≤ N ^ 3 := Nat.pow_le_pow_left hN 3
    omega
  nlinarith

private theorem depth_le_one_of_nodeWeight_eq_one (F : Formula (arithSignature K) n)
    (hw : nodeWeight F = 1) : F.depth ≤ 1 := by
  cases F with
  | input i => simp
  | gate op args =>
    cases op with
    | const c => simp [Formula.depth_gate]
    | add =>
      rw [gate_args_eq_addFormula, nodeWeight_addFormula] at hw
      have := one_le_nodeWeight (args 0)
      omega
    | mul =>
      rw [gate_args_eq_mulFormula, nodeWeight_mulFormula] at hw
      have := one_le_nodeWeight (args 0)
      omega

private theorem brent_aux [CommSemiring K] :
    ∀ N : ℕ, ∀ F : Formula (arithSignature K) n, nodeWeight F ≤ N →
      ∃ F' : Formula (arithSignature K) n,
        nodeWeight F' ≤ (nodeWeight F) ^ 3 ∧
        (∀ k : ℕ, (nodeWeight F : ℚ) ≤ (3 / 2 : ℚ) ^ k → F'.depth ≤ 3 * k + 1) ∧
        F'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X =
          F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro F hFN
    have hwpos : 1 ≤ nodeWeight F := one_le_nodeWeight F
    rcases le_or_gt (nodeWeight F) 1 with hw1 | hw2
    · have hw_eq : nodeWeight F = 1 := by omega
      have hdep : F.depth ≤ 1 := depth_le_one_of_nodeWeight_eq_one F hw_eq
      refine ⟨F, ?_, fun k _ => by omega, rfl⟩
      rw [hw_eq]
      norm_num
    · have hN3 : 3 ≤ nodeWeight F := by
        cases F with
        | input i => simp at hw2
        | gate op args =>
          cases op with
          | const c =>
            have : nodeWeight (Formula.gate (σ := arithSignature K) (.const c) args) = 1 := by
              simp [nodeWeight, Formula.size_gate, Formula.leafSize_gate]
            omega
          | add =>
            rw [gate_args_eq_addFormula, nodeWeight_addFormula]
            have h0 := one_le_nodeWeight (args 0)
            have h1 := one_le_nodeWeight (args 1)
            omega
          | mul =>
            rw [gate_args_eq_mulFormula, nodeWeight_mulFormula]
            have h0 := one_le_nodeWeight (args 0)
            have h1 := one_le_nodeWeight (args 1)
            omega
      let m := 2 * nodeWeight F / 3
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hmF : m < nodeWeight F := by dsimp only [m]; omega
      obtain ⟨s, hsL, hsR, _, hsA, hsB, hse⟩ := splitFormula_exists F m hm1 hmF
      have hLN : nodeWeight s.L < N := by omega
      have hRN : nodeWeight s.R < N := by omega
      obtain ⟨L', _, hLd, hLe⟩ := ih (nodeWeight s.L) hLN s.L le_rfl
      obtain ⟨R', _, hRd, hRe⟩ := ih (nodeWeight s.R) hRN s.R le_rfl
      have hoptA : ∃ A' : Option (Formula (arithSignature K) n),
          optWeight A' ≤ (optWeight s.A) ^ 3 ∧
          (∀ k : ℕ, (optWeight s.A : ℚ) ≤ (3 / 2 : ℚ) ^ k →
            (match A' with | none => 0 | some a => a.depth) ≤ 3 * k + 1) ∧
          optEvalOne (C : K → MvPolynomial (Fin n) K) A' X =
            optEvalOne (C : K → MvPolynomial (Fin n) K) s.A X := by
        cases hA : s.A with
        | none =>
          exact ⟨none, by simp [optWeight], fun _ _ => by simp, rfl⟩
        | some a =>
          have haN : nodeWeight a < N := by
            simp only [optWeight, hA] at hsA
            omega
          obtain ⟨a', haw, had, hae⟩ := ih (nodeWeight a) haN a le_rfl
          exact ⟨some a', by simpa [optWeight, hA] using haw,
            fun k hk => by simpa using had k (by simpa [optWeight, hA] using hk), hae⟩
      have hoptB : ∃ B' : Option (Formula (arithSignature K) n),
          optWeight B' ≤ (optWeight s.B) ^ 3 ∧
          (∀ k : ℕ, (optWeight s.B : ℚ) ≤ (3 / 2 : ℚ) ^ k →
            (match B' with | none => 0 | some b => b.depth) ≤ 3 * k + 1) ∧
          optEvalZero (C : K → MvPolynomial (Fin n) K) B' X =
            optEvalZero (C : K → MvPolynomial (Fin n) K) s.B X := by
        cases hB : s.B with
        | none =>
          exact ⟨none, by simp [optWeight], fun _ _ => by simp, rfl⟩
        | some b =>
          have hbN : nodeWeight b < N := by
            simp only [optWeight, hB] at hsB
            omega
          obtain ⟨b', hbw, hbd, hbe⟩ := ih (nodeWeight b) hbN b le_rfl
          exact ⟨some b', by simpa [optWeight, hB] using hbw,
            fun k hk => by simpa using hbd k (by simpa [optWeight, hB] using hk), hbe⟩
      obtain ⟨A', hAw, hAd, hAe⟩ := hoptA
      obtain ⟨B', hBw, hBd, hBe⟩ := hoptB
      let G' : Formula (arithSignature K) n :=
        if s.isMul then mulFormula L' R' else addFormula L' R'
      let AG' : Formula (arithSignature K) n := match A' with
        | none => G'
        | some a => mulFormula a G'
      let F' : Formula (arithSignature K) n := match B' with
        | none => AG'
        | some b => addFormula AG' b
      refine ⟨F', ?_, ?_, ?_⟩
      · have hGw : nodeWeight G' = nodeWeight L' + nodeWeight R' + 1 := by
          cases hmul : s.isMul <;> simp [G', hmul]
        have hAGw : nodeWeight AG' ≤ optWeight A' + nodeWeight G' + 1 := by
          cases A' with
          | none =>
            dsimp only [AG']
            omega
          | some a =>
            simp only [AG', optWeight, nodeWeight_mulFormula]
            omega
        have hFw : nodeWeight F' ≤ nodeWeight AG' + optWeight B' + 1 := by
          cases B' with
          | none =>
            dsimp only [F']
            omega
          | some b =>
            simp only [F', optWeight, nodeWeight_addFormula]
            omega
        have hc : optWeight s.A ≤ nodeWeight F / 3 := by omega
        have hd : optWeight s.B ≤ nodeWeight F / 3 := by omega
        have hsum3 : nodeWeight F' ≤
            (nodeWeight s.L) ^ 3 + (nodeWeight s.R) ^ 3 + (optWeight s.A) ^ 3 +
              (optWeight s.B) ^ 3 + 3 := by
          omega
        exact hsum3.trans (two_mul_cubed_ineq hN3 hsL hsR hc hd)
      · intro k hk
        have hk3 : 3 ≤ k := by
          by_contra! hklt
          have hpow : (3 / 2 : ℚ) ^ k ≤ 9 / 4 := by
            rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
            · have hk0' : k = 0 := by omega
              subst hk0'; norm_num
            · norm_num
            · have hk2' : k = 2 := by omega
              subst hk2'; norm_num
          have hF3 : (3 : ℚ) ≤ (nodeWeight F : ℚ) := by exact_mod_cast hN3
          linarith
        have hL_pow : (nodeWeight s.L : ℚ) ≤ (3 / 2 : ℚ) ^ (k - 1) := by
          have hq : (nodeWeight s.L : ℚ) ≤ (2 / 3 : ℚ) * (nodeWeight F : ℚ) := by
            have h1 : 3 * nodeWeight s.L ≤ 2 * nodeWeight F := by omega
            have h2 : (3 : ℚ) * (nodeWeight s.L : ℚ) ≤ 2 * (nodeWeight F : ℚ) := by
              exact_mod_cast h1
            linarith
          have hpow : (3 / 2 : ℚ) ^ k = (3 / 2 : ℚ) ^ (k - 1) * (3 / 2 : ℚ) := by
            have ht1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [ht1, pow_succ]
          calc (nodeWeight s.L : ℚ)
              ≤ (2 / 3 : ℚ) * (nodeWeight F : ℚ) := hq
            _ ≤ (2 / 3 : ℚ) * (3 / 2 : ℚ) ^ k := by linarith
            _ = (2 / 3 : ℚ) * ((3 / 2 : ℚ) ^ (k - 1) * (3 / 2 : ℚ)) := by rw [hpow]
            _ = (3 / 2 : ℚ) ^ (k - 1) := by ring
        have hR_pow : (nodeWeight s.R : ℚ) ≤ (3 / 2 : ℚ) ^ (k - 1) := by
          have hq : (nodeWeight s.R : ℚ) ≤ (2 / 3 : ℚ) * (nodeWeight F : ℚ) := by
            have h1 : 3 * nodeWeight s.R ≤ 2 * nodeWeight F := by omega
            have h2 : (3 : ℚ) * (nodeWeight s.R : ℚ) ≤ 2 * (nodeWeight F : ℚ) := by
              exact_mod_cast h1
            linarith
          have hpow : (3 / 2 : ℚ) ^ k = (3 / 2 : ℚ) ^ (k - 1) * (3 / 2 : ℚ) := by
            have ht1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [ht1, pow_succ]
          calc (nodeWeight s.R : ℚ)
              ≤ (2 / 3 : ℚ) * (nodeWeight F : ℚ) := hq
            _ ≤ (2 / 3 : ℚ) * (3 / 2 : ℚ) ^ k := by linarith
            _ = (2 / 3 : ℚ) * ((3 / 2 : ℚ) ^ (k - 1) * (3 / 2 : ℚ)) := by rw [hpow]
            _ = (3 / 2 : ℚ) ^ (k - 1) := by ring
        have hA_pow : (optWeight s.A : ℚ) ≤ (3 / 2 : ℚ) ^ (k - 2) := by
          have hq : (optWeight s.A : ℚ) ≤ (4 / 9 : ℚ) * (nodeWeight F : ℚ) := by
            have h1 : 3 * optWeight s.A ≤ nodeWeight F := by omega
            have h2 : (3 : ℚ) * (optWeight s.A : ℚ) ≤ (nodeWeight F : ℚ) := by
              exact_mod_cast h1
            have hF0 : (0 : ℚ) ≤ (nodeWeight F : ℚ) := by exact_mod_cast (Nat.zero_le _)
            linarith
          have hpow : (3 / 2 : ℚ) ^ k = (3 / 2 : ℚ) ^ (k - 2) * (3 / 2 : ℚ) ^ 2 := by
            have ht2 : k = (k - 2) + 2 := by omega
            conv_lhs => rw [ht2, pow_add]
          calc (optWeight s.A : ℚ)
              ≤ (4 / 9 : ℚ) * (nodeWeight F : ℚ) := hq
            _ ≤ (4 / 9 : ℚ) * (3 / 2 : ℚ) ^ k := by linarith
            _ = (4 / 9 : ℚ) * ((3 / 2 : ℚ) ^ (k - 2) * (3 / 2 : ℚ) ^ 2) := by rw [hpow]
            _ = (3 / 2 : ℚ) ^ (k - 2) := by ring
        have hB_pow : (optWeight s.B : ℚ) ≤ (3 / 2 : ℚ) ^ (k - 2) := by
          have hq : (optWeight s.B : ℚ) ≤ (4 / 9 : ℚ) * (nodeWeight F : ℚ) := by
            have h1 : 3 * optWeight s.B ≤ nodeWeight F := by omega
            have h2 : (3 : ℚ) * (optWeight s.B : ℚ) ≤ (nodeWeight F : ℚ) := by
              exact_mod_cast h1
            have hF0 : (0 : ℚ) ≤ (nodeWeight F : ℚ) := by exact_mod_cast (Nat.zero_le _)
            linarith
          have hpow : (3 / 2 : ℚ) ^ k = (3 / 2 : ℚ) ^ (k - 2) * (3 / 2 : ℚ) ^ 2 := by
            have ht2 : k = (k - 2) + 2 := by omega
            conv_lhs => rw [ht2, pow_add]
          calc (optWeight s.B : ℚ)
              ≤ (4 / 9 : ℚ) * (nodeWeight F : ℚ) := hq
            _ ≤ (4 / 9 : ℚ) * (3 / 2 : ℚ) ^ k := by linarith
            _ = (4 / 9 : ℚ) * ((3 / 2 : ℚ) ^ (k - 2) * (3 / 2 : ℚ) ^ 2) := by rw [hpow]
            _ = (3 / 2 : ℚ) ^ (k - 2) := by ring
        have hLd' := hLd (k - 1) hL_pow
        have hRd' := hRd (k - 1) hR_pow
        have hAd' := hAd (k - 2) hA_pow
        have hBd' := hBd (k - 2) hB_pow
        have hGd' : G'.depth ≤ 3 * (k - 1) + 2 := by
          cases hmul : s.isMul with
          | false =>
            simp only [G', hmul, Bool.false_eq_true, ite_false, depth_addFormula]
            omega
          | true =>
            simp only [G', hmul, ↓reduceIte, depth_mulFormula]
            omega
        have hAGd' : AG'.depth ≤ 3 * (k - 1) + 3 := by
          rcases A' with _ | a
          · dsimp only [AG']
            omega
          · have ha_dep : a.depth ≤ 3 * (k - 2) + 1 := by
              simpa using hAd'
            change (mulFormula a G').depth ≤ 3 * (k - 1) + 3
            rw [depth_mulFormula]
            omega
        rcases B' with _ | b
        · change AG'.depth ≤ 3 * k + 1
          omega
        · have hb_dep : b.depth ≤ 3 * (k - 2) + 1 := by
            simpa using hBd'
          change (addFormula AG' b).depth ≤ 3 * k + 1
          rw [depth_addFormula]
          omega
      · rw [hse (C : K → MvPolynomial (Fin n) K) X]
        have hGe : G'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X =
            if s.isMul then
              s.L.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X *
                s.R.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X
            else
              s.L.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X +
                s.R.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X := by
          cases hmul : s.isMul
          · simp only [G', hmul, Bool.false_eq_true, ↓reduceIte, eval_addFormula]
            rw [hLe, hRe]
          · simp only [G', hmul, ↓reduceIte, eval_mulFormula]
            rw [hLe, hRe]
        have hAGe : AG'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X =
            optEvalOne (C : K → MvPolynomial (Fin n) K) s.A X *
              G'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X := by
          rw [← hAe]
          cases A' with
          | none => simp [AG', optEvalOne]
          | some a => simp [AG', optEvalOne]
        rcases B' with _ | b
        · have hBe0 : (0 : MvPolynomial (Fin n) K) = optEvalZero _ s.B X := hBe
          simp only [F', hAGe, hGe, evalSplit, ← hBe0, add_zero]
        · have hBeb : b.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X =
              optEvalZero (C : K → MvPolynomial (Fin n) K) s.B X := hBe
          simp only [F', eval_addFormula, hAGe, hGe, evalSplit, hBeb]

private theorem nat_lt_three_div_two_pow_two_log_add_two (w : ℕ) :
    (w : ℚ) ≤ (3 / 2 : ℚ) ^ (2 * Nat.log 2 w + 2) := by
  have hpow : (9 / 4 : ℚ) ^ (Nat.log 2 w + 1) = (3 / 2 : ℚ) ^ (2 * Nat.log 2 w + 2) := by
    calc (9 / 4 : ℚ) ^ (Nat.log 2 w + 1)
        = ((3 / 2 : ℚ) ^ 2) ^ (Nat.log 2 w + 1) := by norm_num
      _ = (3 / 2 : ℚ) ^ (2 * (Nat.log 2 w + 1)) := (pow_mul _ _ _).symm
      _ = (3 / 2 : ℚ) ^ (2 * Nat.log 2 w + 2) := by ring_nf
  rw [← hpow]
  have h2lt : (2 : ℚ) ^ (Nat.log 2 w + 1) ≤ (9 / 4 : ℚ) ^ (Nat.log 2 w + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hw2 : w < 2 ^ (Nat.log 2 w + 1) := Nat.lt_pow_succ_log_self (by norm_num) w
  have hw2q : (w : ℚ) < (2 : ℚ) ^ (Nat.log 2 w + 1) := by exact_mod_cast hw2
  linarith

private theorem formula_eval_ringHom [CommSemiring K] {R : Type*} [CommSemiring R] (φ : K →+* R)
    (F : Formula (arithSignature K) n) (x : Fin n → R) :
    F.eval (arithInterpretationWith K φ) x =
      MvPolynomial.eval₂ φ x
        (F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X) := by
  let h : Homomorphism (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K))
      (arithInterpretationWith K φ) :=
    ⟨MvPolynomial.eval₂ φ x, fun op args => by
      cases op with
      | add => simp [arithInterpretationWith]
      | mul => simp [arithInterpretationWith]
      | const c => simp [arithInterpretationWith]⟩
  have hmap := (F.map_eval h X).symm
  have hcomp : h.map ∘ (X : Fin n → MvPolynomial (Fin n) K) = x := by
    funext i
    simp [h]
  simpa [h, hcomp] using hmap

/-- **Brent's depth reduction for formulas over any commutative semiring**:
any formula `F` over `arithSignature K` has an equivalent formula `F'` computing the exact same
formal polynomial (and function under any commutative semiring homomorphism interpretation) with
`nodeWeight F' ≤ (nodeWeight F) ^ 3` and `F'.depth ≤ 6 * Nat.log 2 (nodeWeight F) + 7`. -/
theorem brent_depth_reduction [CommSemiring K] (F : Formula (arithSignature K) n) :
    ∃ F' : Formula (arithSignature K) n,
      F'.size + F'.leafSize ≤ (F.size + F.leafSize) ^ 3 ∧
      F'.depth ≤ 6 * Nat.log 2 (F.size + F.leafSize) + 7 ∧
      (∀ {R : Type*} [CommSemiring R] (φ : K →+* R) (x : Fin n → R),
        F'.eval (arithInterpretationWith K φ) x = F.eval (arithInterpretationWith K φ) x) ∧
      F'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X =
        F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X := by
  obtain ⟨F', hFw, hFd, hFp⟩ := brent_aux (nodeWeight F) F le_rfl
  refine ⟨F', hFw, ?_, ?_, hFp⟩
  · have hk := hFd (2 * Nat.log 2 (nodeWeight F) + 2)
      (nat_lt_three_div_two_pow_two_log_add_two (nodeWeight F))
    change F'.depth ≤ 6 * Nat.log 2 (nodeWeight F) + 7
    omega
  · intro R _ φ x
    rw [formula_eval_ringHom φ F' x, formula_eval_ringHom φ F x, hFp]

/-- Size/gate-count version of `brent_depth_reduction` matching `Formula.size` (`s` gates ->
`(2 * s + 1) ^ 3` gates and depth `≤ 6 * Nat.log 2 (2 * s + 1) + 7`). -/
theorem brent_depth_reduction_size [CommSemiring K] (F : Formula (arithSignature K) n) :
    ∃ F' : Formula (arithSignature K) n,
      F'.size ≤ (2 * F.size + 1) ^ 3 ∧
      F'.depth ≤ 6 * Nat.log 2 (2 * F.size + 1) + 7 ∧
      F'.eval (arithInterpretation K) = F.eval (arithInterpretation K) ∧
      F'.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X =
        F.eval (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) X := by
  obtain ⟨F', hFw, hFd, hFe, hFp⟩ := brent_depth_reduction F
  have hnw : nodeWeight F ≤ 2 * F.size + 1 := nodeWeight_le_two_mul_size_add_one F
  have hF's : F'.size ≤ (2 * F.size + 1) ^ 3 := by
    calc F'.size ≤ F'.size + F'.leafSize := Nat.le_add_right _ _
      _ ≤ (nodeWeight F) ^ 3 := hFw
      _ ≤ (2 * F.size + 1) ^ 3 := Nat.pow_le_pow_left hnw 3
  have hF'd : F'.depth ≤ 6 * Nat.log 2 (2 * F.size + 1) + 7 := by
    have hlog : Nat.log 2 (nodeWeight F) ≤ Nat.log 2 (2 * F.size + 1) := Nat.log_mono_right hnw
    have h1 : F'.depth ≤ 6 * Nat.log 2 (nodeWeight F) + 7 := hFd
    have h2 : 6 * Nat.log 2 (nodeWeight F) ≤ 6 * Nat.log 2 (2 * F.size + 1) :=
      Nat.mul_le_mul_left 6 hlog
    omega
  refine ⟨F', hF's, hF'd, funext fun x => ?_, hFp⟩
  exact hFe (RingHom.id K) x

end CslibFrontier.Computability.Circuit.Arithmetic
