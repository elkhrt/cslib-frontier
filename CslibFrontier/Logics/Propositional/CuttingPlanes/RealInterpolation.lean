module

public import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone real circuits and monotone real feasible interpolation for Cutting Planes

This module defines binary monotone real circuits (`MonotoneRealGate`, `MonotoneRealCircuit`)
and proves monotone real feasible interpolation for unrestricted Cutting Planes refutations
without any bound on coefficient magnitudes: any `s`-line Cutting Planes refutation of a split
inequality system `Γ_A(x, y) ∪ Γ_B(x, z)` where shared variables `x` occur with nonnegative
coefficients in `Γ_A` yields a monotone real circuit of size at most `s + 1` separating
`Γ_A`-satisfiable inputs (`≥ 0`) from `Γ_B`-satisfiable inputs (`≤ -1`).

As a direct application, any `s`-line Cutting Planes refutation of the clique-coloring formula
`CNF.cliqueColoring n k g` yields a monotone real circuit of size at most `s + 1` separating
graphs with a `k`-clique from `g`-colorable graphs.

## Main definitions

* `MonotoneRealGate`: a binary nondecreasing real-valued gate.
* `MonotoneRealCircuit`: an acyclic circuit of binary monotone real gates over Boolean inputs.
* `MonotoneRealCircuit.evalWire`, `MonotoneRealCircuit.eval`: wire and output semantics.

## Main results

* `monotone_real_interpolation`: monotone real feasible interpolation for unrestricted
  Cutting Planes refutations.
* `cp_cliqueColoring_real_interpolant`: monotone real interpolant extraction from Cutting Planes
  refutations of clique-coloring formulas.
-/

public section

namespace CslibFrontier.Logics.Propositional.CuttingPlanes.RealInterpolation

open Finset Cslib.Logic.PL Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
open Cslib.Circuits.Monotone

/-! ### Part 1: Monotone Real Circuits -/

/-- A binary monotone real gate `φ : ℝ → ℝ → ℝ`, nondecreasing in both arguments. -/
structure MonotoneRealGate where
  /-- Gate evaluation function. -/
  eval : ℝ → ℝ → ℝ
  /-- Monotonicity in both arguments. -/
  mono : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → b₁ ≤ b₂ → eval a₁ b₁ ≤ eval a₂ b₂

/-- A straight-line **monotone real circuit** on `m` Boolean inputs (represented as `{0, 1} ⊆ ℝ`).
Wire `0` is the constant `0`, wires `1, ..., m` are the inputs `x 0, ..., x (m - 1)`, and gate
`j : Fin size` sits at wire `m + 1 + j`, combining two earlier wires `left j, right j`. -/
structure MonotoneRealCircuit (m : ℕ) where
  /-- Number of binary monotone real gates. -/
  size : ℕ
  /-- Left input wire of gate `j`. -/
  left : (j : Fin size) → Fin (m + 1 + j.1)
  /-- Right input wire of gate `j`. -/
  right : (j : Fin size) → Fin (m + 1 + j.1)
  /-- Binary monotone real operation at gate `j`. -/
  gate : Fin size → MonotoneRealGate
  /-- Output wire index. -/
  out : Fin (m + 1 + size)

namespace MonotoneRealCircuit

/-- Evaluate wire `idx < m + 1 + C.size` on input `x : Fin m → Bool`. -/
def evalWire {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) :
    (idx : ℕ) → idx < m + 1 + C.size → ℝ
  | 0, _ => 0
  | i + 1, hi =>
    if h : i < m then
      if x ⟨i, h⟩ then 1 else 0
    else
      let j : Fin C.size := ⟨i - m, by omega⟩
      let a := C.evalWire x (C.left j).1 (by have := (C.left j).2; omega)
      let b := C.evalWire x (C.right j).1 (by have := (C.right j).2; omega)
      (C.gate j).eval a b
termination_by idx => idx
decreasing_by
  · have := (C.left j).2; omega
  · have := (C.right j).2; omega

/-- Evaluate the output of a monotone real circuit `C` on `x : Fin m → Bool`. -/
def eval {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) : ℝ :=
  C.evalWire x C.out.1 C.out.2

theorem eval_eq_evalWire {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) :
    C.eval x = C.evalWire x C.out.1 C.out.2 := by
  unfold eval; rfl

theorem evalWire_zero {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) :
    C.evalWire x 0 (by omega) = 0 := by
  simp [evalWire]

theorem evalWire_input {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) (i : Fin m) :
    C.evalWire x (i.1 + 1) (by omega) = if x i then 1 else 0 := by
  simp [evalWire, i.2]

theorem evalWire_gate {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) (j : Fin C.size) :
    C.evalWire x (m + 1 + j.1) (by omega) =
      (C.gate j).eval
        (C.evalWire x (C.left j).1 (by have := (C.left j).2; omega))
        (C.evalWire x (C.right j).1 (by have := (C.right j).2; omega)) := by
  have heq : ∀ k (hk : k < m + 1 + C.size), k = (m + j.1) + 1 →
      C.evalWire x k hk =
        (C.gate j).eval
          (C.evalWire x (C.left j).1 (by have := (C.left j).2; omega))
          (C.evalWire x (C.right j).1 (by have := (C.right j).2; omega)) := by
    intro k hk hkeq
    subst hkeq
    rw [evalWire]
    have hnot : ¬ (m + j.1 < m) := by omega
    simp only [hnot, ↓reduceDIte]
    have hcongr : ∀ (j₁ j₂ : Fin C.size), j₁ = j₂ →
        (C.gate j₁).eval
          (C.evalWire x (C.left j₁).1 (by have := (C.left j₁).2; omega))
          (C.evalWire x (C.right j₁).1 (by have := (C.right j₁).2; omega)) =
        (C.gate j₂).eval
          (C.evalWire x (C.left j₂).1 (by have := (C.left j₂).2; omega))
          (C.evalWire x (C.right j₂).1 (by have := (C.right j₂).2; omega)) := by
      rintro j₁ j₂ rfl; rfl
    exact hcongr ⟨m + j.1 - m, by omega⟩ j (Fin.ext (by simp))
  exact heq (m + 1 + j.1) (by omega) (by omega)

/-- Wire evaluation depends only on `(size, left, right, gate)`, not on the output wire `out`. -/
theorem evalWire_congr_out {m size : ℕ} (left right : (j : Fin size) → Fin (m + 1 + j.1))
    (gate : Fin size → MonotoneRealGate) (out₁ out₂ : Fin (m + 1 + size))
    (x : Fin m → Bool) :
    ∀ (k : ℕ) (hk : k < m + 1 + size),
      (MonotoneRealCircuit.mk size left right gate out₁).evalWire x k hk =
        (MonotoneRealCircuit.mk size left right gate out₂).evalWire x k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => simp [evalWire]
    | succ i =>
      by_cases hi : i < m
      · simp only [evalWire, hi, ↓reduceDIte]
      · simp only [evalWire, hi, ↓reduceDIte]
        have hj : i - m < size := by omega
        exact congrArg₂ (gate ⟨i - m, hj⟩).eval
          (ih _ (by have := (left ⟨i - m, hj⟩).2; dsimp only at this; omega) _)
          (ih _ (by have := (right ⟨i - m, hj⟩).2; dsimp only at this; omega) _)

end MonotoneRealCircuit

/-! ### Part 2: Monotone Real Feasible Interpolation for Unrestricted CP -/

section PudlakInterpolation

/-- Auxiliary builder: a monotone real circuit prefix computing wires for a list of lines
`ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))`. We store gate definitions in reverse order (appending one
gate per step) and prove the invariant directly by induction on `CuttingPlanes.IsProof`. -/
private structure GateSeq (m : ℕ) where
  size : ℕ
  left : (j : Fin size) → Fin (m + 1 + j.1)
  right : (j : Fin size) → Fin (m + 1 + j.1)
  gate : Fin size → MonotoneRealGate

private def GateSeq.toCircuit {m : ℕ} (G : GateSeq m) (out : Fin (m + 1 + G.size)) :
    MonotoneRealCircuit m :=
  ⟨G.size, G.left, G.right, G.gate, out⟩

private def GateSeq.evalWire {m : ℕ} (G : GateSeq m) (x : Fin m → Bool)
    (w : Fin (m + 1 + G.size)) : ℝ :=
  (G.toCircuit w).eval x

/-- Append one binary monotone real gate `(op, l, r)` to a `GateSeq`. -/
private def GateSeq.snoc {m : ℕ} (G : GateSeq m) (l r : Fin (m + 1 + G.size))
    (op : MonotoneRealGate) : GateSeq m where
  size := G.size + 1
  left j :=
    if h : j.1 < G.size then
      ⟨(G.left ⟨j.1, h⟩).1, (G.left ⟨j.1, h⟩).2⟩
    else
      ⟨l.1, by have := l.2; omega⟩
  right j :=
    if h : j.1 < G.size then
      ⟨(G.right ⟨j.1, h⟩).1, (G.right ⟨j.1, h⟩).2⟩
    else
      ⟨r.1, by have := r.2; omega⟩
  gate j :=
    if h : j.1 < G.size then G.gate ⟨j.1, h⟩ else op

private theorem GateSeq.size_snoc {m : ℕ} (G : GateSeq m) (l r : Fin (m + 1 + G.size))
    (op : MonotoneRealGate) : (G.snoc l r op).size = G.size + 1 := rfl

private theorem GateSeq.evalWire_snoc_old {m : ℕ} (G : GateSeq m) (l r : Fin (m + 1 + G.size))
    (op : MonotoneRealGate) (x : Fin m → Bool) :
    ∀ (idx : ℕ) (h : idx < m + 1 + G.size),
      (G.snoc l r op).evalWire x ⟨idx, by rw [GateSeq.size_snoc]; omega⟩ =
        G.evalWire x ⟨idx, h⟩ := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro h
    have hcongr_idx : ∀ (C : MonotoneRealCircuit m) {k₁ k₂ : ℕ}
        (hk₁ : k₁ < m + 1 + C.size) (hk₂ : k₂ < m + 1 + C.size),
        k₁ = k₂ → C.evalWire x k₁ hk₁ = C.evalWire x k₂ hk₂ := by
      intro C k₁ k₂ hk₁ hk₂ hk; subst hk; rfl
    cases idx with
    | zero =>
      exact (MonotoneRealCircuit.evalWire_zero _ x).trans
        (MonotoneRealCircuit.evalWire_zero _ x).symm
    | succ i =>
      by_cases hi : i < m
      · exact (MonotoneRealCircuit.evalWire_input _ x ⟨i, hi⟩).trans
          (MonotoneRealCircuit.evalWire_input _ x ⟨i, hi⟩).symm
      · let j : Fin G.size := ⟨i - m, by omega⟩
        let j' : Fin (G.snoc l r op).size := ⟨i - m, by rw [GateSeq.size_snoc]; omega⟩
        have hlt : j'.1 < G.size := by dsimp [j']; omega
        have hl : ((G.snoc l r op).left j').1 = (G.left j).1 := by
          simp [GateSeq.snoc, hlt, j', j]
        have hr : ((G.snoc l r op).right j').1 = (G.right j).1 := by
          simp [GateSeq.snoc, hlt, j', j]
        have hg : (G.snoc l r op).gate j' = G.gate j := by
          simp [GateSeq.snoc, hlt, j', j]
        have heq1 : i + 1 = m + 1 + j.1 := by dsimp [j]; omega
        have heq2 : i + 1 = m + 1 + j'.1 := by dsimp [j']; omega
        let C' : MonotoneRealCircuit m :=
          (G.snoc l r op).toCircuit ⟨i + 1, by rw [GateSeq.size_snoc]; omega⟩
        let C : MonotoneRealCircuit m := G.toCircuit ⟨i + 1, h⟩
        have hC'size : C'.size = (G.snoc l r op).size := rfl
        have hCsize : C.size = G.size := rfl
        have hLHS : (G.snoc l r op).evalWire x ⟨i + 1, by rw [GateSeq.size_snoc]; omega⟩ =
            C'.evalWire x (m + 1 + j'.1)
              (by rw [hC'size]; exact Nat.add_lt_add_left j'.2 (m + 1)) :=
          hcongr_idx C' C'.out.2 _ heq2
        have hRHS : G.evalWire x ⟨i + 1, h⟩ =
            C.evalWire x (m + 1 + j.1)
              (by rw [hCsize]; exact Nat.add_lt_add_left j.2 (m + 1)) :=
          hcongr_idx C C.out.2 _ heq1
        rw [hLHS, hRHS]
        have hgateL := MonotoneRealCircuit.evalWire_gate C' x j'
        have hgateR := MonotoneRealCircuit.evalWire_gate C x j
        rw [hgateL, hgateR]
        have hgC : C'.gate j' = C.gate j := hg
        rw [hgC]
        congr 1
        · have hidxL : (G.left j).1 < i + 1 := by
            have := (G.left j).2; dsimp [j] at this; omega
          have hLltG : (G.left j).1 < m + 1 + G.size := by have := (G.left j).2; omega
          have hLlt' : (G.left j).1 < m + 1 + (G.snoc l r op).size := by
            rw [GateSeq.size_snoc]; omega
          have hlC : (C'.left j').1 = (G.left j).1 := hl
          have h1 : C'.evalWire x (C'.left j').1 (by have := (C'.left j').2; omega) =
              ((G.snoc l r op).toCircuit ⟨(G.left j).1, hLlt'⟩).evalWire x (G.left j).1 hLlt' := by
            refine (hcongr_idx C' _ hLlt' hlC).trans ?_
            exact MonotoneRealCircuit.evalWire_congr_out
              (G.snoc l r op).left (G.snoc l r op).right (G.snoc l r op).gate _ _ x _ _
          have h2 : C.evalWire x (C.left j).1 (by have := (C.left j).2; omega) =
              (G.toCircuit ⟨(G.left j).1, hLltG⟩).evalWire x (G.left j).1 hLltG :=
            MonotoneRealCircuit.evalWire_congr_out G.left G.right G.gate _ _ x _ _
          rw [h1, h2]
          exact ih (G.left j).1 hidxL hLltG
        · have hidxR : (G.right j).1 < i + 1 := by
            have := (G.right j).2; dsimp [j] at this; omega
          have hRltG : (G.right j).1 < m + 1 + G.size := by have := (G.right j).2; omega
          have hRlt' : (G.right j).1 < m + 1 + (G.snoc l r op).size := by
            rw [GateSeq.size_snoc]; omega
          have hrC : (C'.right j').1 = (G.right j).1 := hr
          have h1 : C'.evalWire x (C'.right j').1 (by have := (C'.right j').2; omega) =
              ((G.snoc l r op).toCircuit ⟨(G.right j).1, hRlt'⟩).evalWire
                x (G.right j).1 hRlt' := by
            refine (hcongr_idx C' _ hRlt' hrC).trans ?_
            exact MonotoneRealCircuit.evalWire_congr_out
              (G.snoc l r op).left (G.snoc l r op).right (G.snoc l r op).gate _ _ x _ _
          have h2 : C.evalWire x (C.right j).1 (by have := (C.right j).2; omega) =
              (G.toCircuit ⟨(G.right j).1, hRltG⟩).evalWire x (G.right j).1 hRltG :=
            MonotoneRealCircuit.evalWire_congr_out G.left G.right G.gate _ _ x _ _
          rw [h1, h2]
          exact ih (G.right j).1 hidxR hRltG

private theorem GateSeq.evalWire_snoc_last {m : ℕ} (G : GateSeq m) (l r : Fin (m + 1 + G.size))
    (op : MonotoneRealGate) (x : Fin m → Bool) :
    (G.snoc l r op).evalWire x ⟨m + 1 + G.size, by rw [GateSeq.size_snoc]; omega⟩ =
      op.eval (G.evalWire x l) (G.evalWire x r) := by
  have hcongr_idx : ∀ (C : MonotoneRealCircuit m) {k₁ k₂ : ℕ}
      (hk₁ : k₁ < m + 1 + C.size) (hk₂ : k₂ < m + 1 + C.size),
      k₁ = k₂ → C.evalWire x k₁ hk₁ = C.evalWire x k₂ hk₂ := by
    intro C k₁ k₂ hk₁ hk₂ hk; subst hk; rfl
  let C' : MonotoneRealCircuit m :=
    (G.snoc l r op).toCircuit ⟨m + 1 + G.size, by rw [GateSeq.size_snoc]; omega⟩
  let j : Fin C'.size :=
    ⟨G.size, by change G.size < (G.snoc l r op).size; rw [GateSeq.size_snoc]; omega⟩
  have hnot : ¬ (j.1 < G.size) := by dsimp [j]; omega
  have hl : (C'.left j).1 = l.1 := by simp [C', GateSeq.toCircuit, GateSeq.snoc, hnot]
  have hr : (C'.right j).1 = r.1 := by simp [C', GateSeq.toCircuit, GateSeq.snoc, hnot]
  have hg : C'.gate j = op := by simp [C', GateSeq.toCircuit, GateSeq.snoc, hnot]
  change C'.evalWire x (m + 1 + j.1) _ = _
  rw [MonotoneRealCircuit.evalWire_gate C' x j, hg]
  congr 1
  · have hlt_l : l.1 < m + 1 + C'.size := by
      change l.1 < m + 1 + (G.snoc l r op).size; rw [GateSeq.size_snoc]; have := l.2; omega
    rw [hcongr_idx C' _ hlt_l hl]
    exact (MonotoneRealCircuit.evalWire_congr_out
      (G.snoc l r op).left (G.snoc l r op).right (G.snoc l r op).gate _ _ x _ _).trans
      (G.evalWire_snoc_old l r op x l.1 l.2)
  · have hlt_r : r.1 < m + 1 + C'.size := by
      change r.1 < m + 1 + (G.snoc l r op).size; rw [GateSeq.size_snoc]; have := r.2; omega
    rw [hcongr_idx C' _ hlt_r hr]
    exact (MonotoneRealCircuit.evalWire_congr_out
      (G.snoc l r op).left (G.snoc l r op).right (G.snoc l r op).gate _ _ x _ _).trans
      (G.evalWire_snoc_old l r op x r.1 r.2)

/-- Helper: split the integer left-hand side of an inequality over `Fin m ⊕ (Y ⊕ Z)` into its
`X` (`Fin m`), `Y`, and `Z` parts. -/
private def lhsX {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (x : Fin m → Bool) : ℤ :=
  I.coeff.sum fun v a => match v with | .inl i => a * (x i).toInt | .inr _ => 0

private def lhsY {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (y : Y → Bool) : ℤ :=
  I.coeff.sum fun v a => match v with | .inr (.inl j) => a * (y j).toInt | _ => 0

private def lhsZ {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z))) (z : Z → Bool) : ℤ :=
  I.coeff.sum fun v a => match v with | .inr (.inr k) => a * (z k).toInt | _ => 0

private theorem lhs_eq_add_add {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (x : Fin m → Bool) (y : Y → Bool) (z : Z → Bool) :
    I.lhs (Sum.elim x (Sum.elim y z)) = lhsX I x + lhsY I y + lhsZ I z := by
  rw [Ineq.lhs_eq_finsuppSum, lhsX, lhsY, lhsZ, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases v with i | (j | k) <;> simp

private theorem lhsX_add {m : ℕ} {Y Z : Type*} (I J : Ineq (Fin m ⊕ (Y ⊕ Z))) (x : Fin m → Bool) :
    lhsX (I + J) x = lhsX I x + lhsX J x := by
  classical
  simp only [lhsX, Ineq.coeff_add]
  rw [Finsupp.sum_add_index']
  · intro v; cases v <;> simp
  · intro v a b; cases v <;> simp [add_mul]

private theorem lhsY_add {m : ℕ} {Y Z : Type*} (I J : Ineq (Fin m ⊕ (Y ⊕ Z))) (y : Y → Bool) :
    lhsY (I + J) y = lhsY I y + lhsY J y := by
  classical
  simp only [lhsY, Ineq.coeff_add]
  rw [Finsupp.sum_add_index']
  · intro v; rcases v with _ | (_ | _) <;> simp
  · intro v a b; rcases v with _ | (_ | _) <;> simp [add_mul]

private theorem lhsZ_add {m : ℕ} {Y Z : Type*} (I J : Ineq (Fin m ⊕ (Y ⊕ Z))) (z : Z → Bool) :
    lhsZ (I + J) z = lhsZ I z + lhsZ J z := by
  classical
  simp only [lhsZ, Ineq.coeff_add]
  rw [Finsupp.sum_add_index']
  · intro v; rcases v with _ | (_ | _) <;> simp
  · intro v a b; rcases v with _ | (_ | _) <;> simp [add_mul]

private theorem lhsX_nsmul {m : ℕ} {Y Z : Type*} (c : ℕ) (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (x : Fin m → Bool) : lhsX (c • I) x = (c : ℤ) * lhsX I x := by
  induction c with
  | zero => simp [lhsX]
  | succ k ih => rw [succ_nsmul, lhsX_add, ih]; push_cast; ring

private theorem lhsY_nsmul {m : ℕ} {Y Z : Type*} (c : ℕ) (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (y : Y → Bool) : lhsY (c • I) y = (c : ℤ) * lhsY I y := by
  induction c with
  | zero => simp [lhsY]
  | succ k ih => rw [succ_nsmul, lhsY_add, ih]; push_cast; ring

private theorem lhsZ_nsmul {m : ℕ} {Y Z : Type*} (c : ℕ) (I : Ineq (Fin m ⊕ (Y ⊕ Z)))
    (z : Z → Bool) : lhsZ (c • I) z = (c : ℤ) * lhsZ I z := by
  induction c with
  | zero => simp [lhsZ]
  | succ k ih => rw [succ_nsmul, lhsZ_add, ih]; push_cast; ring

private theorem lhsX_div_scale {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z))) {c : ℕ}
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (x : Fin m → Bool) :
    lhsX I x = (c : ℤ) * lhsX (I.div c) x := by
  simp only [lhsX, Ineq.div, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset Finsupp.support_mapRange]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hdv := Int.mul_ediv_cancel' (hdvd v)
    cases v with
    | inl i => simp only [Finsupp.mapRange_apply]; rw [← mul_assoc, hdv]
    | inr _ => simp
  · intro v _ hv'
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq, not_not] at hv'
    have hdv := Int.mul_ediv_cancel' (hdvd v)
    rw [hv', mul_zero] at hdv
    cases v <;> simp [← hdv]

private theorem lhsY_div_scale {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z))) {c : ℕ}
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (y : Y → Bool) :
    lhsY I y = (c : ℤ) * lhsY (I.div c) y := by
  simp only [lhsY, Ineq.div, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset Finsupp.support_mapRange]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hdv := Int.mul_ediv_cancel' (hdvd v)
    rcases v with _ | (j | _)
    · simp
    · simp only [Finsupp.mapRange_apply]; rw [← mul_assoc, hdv]
    · simp
  · intro v _ hv'
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq, not_not] at hv'
    have hdv := Int.mul_ediv_cancel' (hdvd v)
    rw [hv', mul_zero] at hdv
    rcases v with _ | (_ | _) <;> simp [← hdv]

private theorem lhsZ_div_scale {m : ℕ} {Y Z : Type*} (I : Ineq (Fin m ⊕ (Y ⊕ Z))) {c : ℕ}
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) (z : Z → Bool) :
    lhsZ I z = (c : ℤ) * lhsZ (I.div c) z := by
  simp only [lhsZ, Ineq.div, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_subset Finsupp.support_mapRange]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hdv := Int.mul_ediv_cancel' (hdvd v)
    rcases v with _ | (_ | k)
    · simp
    · simp
    · simp only [Finsupp.mapRange_apply]; rw [← mul_assoc, hdv]
  · intro v _ hv'
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq, not_not] at hv'
    have hdv := Int.mul_ediv_cancel' (hdvd v)
    rw [hv', mul_zero] at hdv
    rcases v with _ | (_ | _) <;> simp [← hdv]

/-- **Monotone Real Feasible Interpolation** for unrestricted
Cutting Planes when each inequality of `ΓA` uses at most one shared variable with coefficient `≥ 0`
(which holds for `CNF.clique`, where every clause has at most one shared edge literal, occurring
positively). A Cutting Planes refutation of length `s` yields a monotone real circuit of size at
most `s` evaluating to `≥ 0` on `ΓA`-extendible inputs and `≤ -1` on `ΓB`-extendible inputs.
-/
theorem monotone_real_interpolation {m : ℕ} {Y Z : Type*}
    {ΓA : Set (Ineq (Fin m ⊕ Y))} {ΓB : Set (Ineq (Fin m ⊕ Z))}
    (hA_one : ∀ E ∈ ΓA,
      (∀ i : Fin m, E.coeff (.inl i) = 0) ∨
      ∃ (i : Fin m) (a : ℕ), (∀ j : Fin m, E.coeff (.inl j) = if j = i then (a : ℤ) else 0))
    {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))}
    (hproof : CuttingPlanes.IsProof
      (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
        Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hcontra : Ineq.contra ∈ ls) :
    ∃ C : MonotoneRealCircuit m, C.size ≤ ls.length ∧
      (∀ (x : Fin m → Bool) (y : Y → Bool),
        (∀ E ∈ ΓA, E.Holds (Sum.elim x y)) → 0 ≤ C.eval x) ∧
      (∀ (x : Fin m → Bool) (z : Z → Bool),
        (∀ E ∈ ΓB, E.Holds (Sum.elim x z)) → C.eval x ≤ -1) := by
  -- Build a `GateSeq` by induction on `hproof`, maintaining a valid wire for every `I ∈ ls`.
  let Γ := Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪ Ineq.relabel (Sum.map id Sum.inr) '' ΓB
  have hbuild : ∀ {ls : List (Ineq (Fin m ⊕ (Y ⊕ Z)))},
      CuttingPlanes.IsProof Γ ls →
      ∃ (G : GateSeq m), G.size ≤ ls.length ∧
        ∀ I ∈ ls, ∃ w : Fin (m + 1 + G.size),
          (∀ (x : Fin m → Bool) (y : Y → Bool),
            (∀ E ∈ ΓA, E.Holds (Sum.elim x y)) → 0 ≤ G.evalWire x w + (lhsY I y : ℝ)) ∧
          (∀ (x : Fin m → Bool) (z : Z → Bool),
            (∀ E ∈ ΓB, E.Holds (Sum.elim x z)) →
              (I.bound : ℝ) + G.evalWire x w ≤ (lhsX I x : ℝ) + (lhsZ I z : ℝ)) := by
    intro ls hp
    induction hp with
    | nil =>
      refine ⟨⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, le_rfl, ?_⟩
      intro _ h; cases h
    | @hyp ls I h hI ih =>
      obtain ⟨G, hGsize, hG⟩ := ih
      rcases hI with ⟨E, hEA, rfl⟩ | ⟨E, hEB, rfl⟩
      · -- `I = E.relabel (Sum.map id Sum.inl)` with `E ∈ ΓA`: add 1 gate computing `a * x_i - d`.
        set I' := E.relabel (Sum.map id Sum.inl)
        have hZ0 : ∀ z : Z → Bool, lhsZ I' z = 0 := by
          intro z
          simp only [lhsZ, I', Ineq.coeff_relabel]
          rw [Finsupp.sum_mapDomain_index (by intro v; rcases v with _ | (_ | _) <;> simp)
            (by intro v a b; rcases v with _ | (_ | _) <;> simp [add_mul])]
          refine Finset.sum_eq_zero fun v _ => ?_
          cases v <;> simp
        have hXY : ∀ (x : Fin m → Bool) (y : Y → Bool),
            lhsX I' x + lhsY I' y = E.lhs (Sum.elim x y) := by
          intro x y
          have h1 := lhs_eq_add_add I' x y (fun _ => false)
          rw [hZ0, add_zero] at h1
          rw [← h1, Ineq.lhs_relabel]
          congr 1; ext v; cases v <;> rfl
        have hEbound : I'.bound = E.bound := rfl
        rcases hA_one E hEA with hX0 | ⟨i₀, a, hXa⟩
        · -- No shared variables: constant gate `-E.bound`.
          let op : MonotoneRealGate := ⟨fun _ _ => -(E.bound : ℝ), fun _ _ => le_rfl⟩
          let G' := G.snoc ⟨0, by omega⟩ ⟨0, by omega⟩ op
          have hXzero : ∀ x : Fin m → Bool, lhsX I' x = 0 := by
            intro x
            simp only [lhsX, I', Ineq.coeff_relabel]
            rw [Finsupp.sum_mapDomain_index (by intro v; cases v <;> simp)
              (by intro v a b; cases v <;> simp [add_mul])]
            refine Finset.sum_eq_zero fun v _ => ?_
            cases v with
            | inl i => simp [hX0 i]
            | inr _ => simp
          refine ⟨G', by simp [G', GateSeq.snoc]; omega, fun J hJ => ?_⟩
          rw [List.mem_cons] at hJ
          rcases hJ with rfl | hJ
          · refine ⟨⟨m + 1 + G.size, by simp [G', GateSeq.snoc]⟩, ?_, ?_⟩
            · intro x y hy
              rw [GateSeq.evalWire_snoc_last]
              have hholds : E.bound ≤ E.lhs (Sum.elim x y) := hy E hEA
              have hEq := hXY x y
              rw [hXzero x, zero_add] at hEq
              have hR : (E.bound : ℝ) ≤ (lhsY I' y : ℝ) := by exact_mod_cast (hEq ▸ hholds)
              change 0 ≤ -(E.bound : ℝ) + (lhsY I' y : ℝ)
              linarith
            · intro x z _
              rw [GateSeq.evalWire_snoc_last, hXzero x, hZ0 z, hEbound]
              change (E.bound : ℝ) + -(E.bound : ℝ) ≤ (0 : ℤ) + (0 : ℤ)
              simp
          · obtain ⟨w, hA, hB⟩ := hG J hJ
            refine ⟨⟨w.1, by simp [G', GateSeq.snoc]; have := w.2; omega⟩, ?_, ?_⟩
            · intro x y hy
              rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]
              exact hA x y hy
            · intro x z hz
              rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]
              exact hB x z hz
        · -- Single shared variable `i₀` with nonnegative coeff `a`: gate `a * u - E.bound`.
          let op : MonotoneRealGate :=
            ⟨fun u _ => (a : ℝ) * u - (E.bound : ℝ),
             fun h1 _ => by nlinarith [Nat.cast_nonneg (α := ℝ) a]⟩
          let wi₀ : Fin (m + 1 + G.size) := ⟨i₀.1 + 1, by omega⟩
          let G' := G.snoc wi₀ ⟨0, by omega⟩ op
          have hXeq : ∀ x : Fin m → Bool,
              (lhsX I' x : ℝ) = (a : ℝ) * (if x i₀ then 1 else 0) := by
            intro x
            have h1 : lhsX I' x = (a : ℤ) * (x i₀).toInt := by
              simp only [lhsX, I', Ineq.coeff_relabel]
              rw [Finsupp.sum_mapDomain_index (by intro v; cases v <;> simp)
                (by intro v c d; cases v <;> simp [add_mul])]
              by_cases ha0 : a = 0
              · subst ha0
                simp only [Nat.cast_zero, zero_mul]
                refine Finset.sum_eq_zero fun v _ => ?_
                cases v with
                | inl j => simp [hXa j]
                | inr _ => simp
              · have hmem : Sum.inl i₀ ∈ E.coeff.support := by
                  rw [Finsupp.mem_support_iff, hXa i₀]
                  simp [ha0]
                rw [Finsupp.sum, Finset.sum_eq_single (Sum.inl i₀)]
                · simp [hXa i₀]
                · intro v _ hne
                  cases v with
                  | inl j =>
                    have hj : j ≠ i₀ := fun heq => hne (heq ▸ rfl)
                    simp [hXa j, hj]
                  | inr _ => simp
                · intro hnot; exact absurd hmem hnot
            rw [h1]; push_cast; cases x i₀ <;> simp
          refine ⟨G', by simp [G', GateSeq.snoc]; omega, fun J hJ => ?_⟩
          rw [List.mem_cons] at hJ
          rcases hJ with rfl | hJ
          · refine ⟨⟨m + 1 + G.size, by simp [G', GateSeq.snoc]⟩, ?_, ?_⟩
            · intro x y hy
              rw [GateSeq.evalWire_snoc_last]
              have hwi : G.evalWire x wi₀ = if x i₀ then 1 else 0 := by
                unfold GateSeq.evalWire MonotoneRealCircuit.eval
                exact MonotoneRealCircuit.evalWire_input _ x i₀
              change 0 ≤ (a : ℝ) * G.evalWire x wi₀ - (E.bound : ℝ) + (lhsY I' y : ℝ)
              rw [hwi, ← hXeq x]
              have hholds : E.bound ≤ E.lhs (Sum.elim x y) := hy E hEA
              rw [← hXY x y] at hholds
              have hR : (E.bound : ℝ) ≤ (lhsX I' x : ℝ) + (lhsY I' y : ℝ) := by
                exact_mod_cast hholds
              linarith
            · intro x z _
              rw [GateSeq.evalWire_snoc_last, hZ0 z, hEbound]
              have hwi : G.evalWire x wi₀ = if x i₀ then 1 else 0 := by
                unfold GateSeq.evalWire MonotoneRealCircuit.eval
                exact MonotoneRealCircuit.evalWire_input _ x i₀
              change (E.bound : ℝ) + ((a : ℝ) * G.evalWire x wi₀ - (E.bound : ℝ)) ≤
                (lhsX I' x : ℝ) + ((0 : ℤ) : ℝ)
              rw [hwi, ← hXeq x]
              simp
          · obtain ⟨w, hA, hB⟩ := hG J hJ
            refine ⟨⟨w.1, by simp [G', GateSeq.snoc]; have := w.2; omega⟩, ?_, ?_⟩
            · intro x y hy
              rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hA x y hy
            · intro x z hz
              rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hB x z hz
      · -- `I = E.relabel (Sum.map id Sum.inr)` with `E ∈ ΓB`: reuse constant wire `0`!
        set I' := E.relabel (Sum.map id Sum.inr)
        have hY0 : ∀ y : Y → Bool, lhsY I' y = 0 := by
          intro y
          simp only [lhsY, I', Ineq.coeff_relabel]
          rw [Finsupp.sum_mapDomain_index (by intro v; rcases v with _ | (_ | _) <;> simp)
            (by intro v a b; rcases v with _ | (_ | _) <;> simp [add_mul])]
          refine Finset.sum_eq_zero fun v _ => ?_
          cases v <;> simp
        have hXZ : ∀ (x : Fin m → Bool) (z : Z → Bool),
            lhsX I' x + lhsZ I' z = E.lhs (Sum.elim x z) := by
          intro x z
          have h1 := lhs_eq_add_add I' x (fun _ => false) z
          rw [hY0, add_zero] at h1
          rw [← h1, Ineq.lhs_relabel]
          congr 1; ext v; cases v <;> rfl
        refine ⟨G, by simp; omega, fun J hJ => ?_⟩
        rw [List.mem_cons] at hJ
        rcases hJ with rfl | hJ
        · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
          · intro x y _
            have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
              unfold GateSeq.evalWire MonotoneRealCircuit.eval
              exact MonotoneRealCircuit.evalWire_zero _ x
            rw [h0, hY0 y]; simp
          · intro x z hz
            have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
              unfold GateSeq.evalWire MonotoneRealCircuit.eval
              exact MonotoneRealCircuit.evalWire_zero _ x
            rw [h0, add_zero]
            have hholds : E.bound ≤ E.lhs (Sum.elim x z) := hz E hEB
            rw [← hXZ x z] at hholds
            have hR : (E.bound : ℝ) ≤ (lhsX I' x : ℝ) + (lhsZ I' z : ℝ) := by
              exact_mod_cast hholds
            simpa [I'] using hR
        · exact hG J hJ
    | @nonneg ls h v ih =>
      obtain ⟨G, hGsize, hG⟩ := ih
      refine ⟨G, by simp; omega, fun J hJ => ?_⟩
      rw [List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · intro x y _
          have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
            unfold GateSeq.evalWire MonotoneRealCircuit.eval
            exact MonotoneRealCircuit.evalWire_zero _ x
          rw [h0, zero_add]
          have hnn : 0 ≤ lhsY (Ineq.nonneg v) y := by
            simp only [lhsY, Ineq.coeff_nonneg]
            rw [Finsupp.sum_single_index (by rcases v with _ | (_ | _) <;> simp)]
            rcases v with _ | (j | _)
            · simp
            · dsimp only; generalize y j = b; cases b <;> decide
            · simp
          exact_mod_cast hnn
        · intro x z _
          have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
            unfold GateSeq.evalWire MonotoneRealCircuit.eval
            exact MonotoneRealCircuit.evalWire_zero _ x
          rw [h0, Ineq.bound_nonneg, Int.cast_zero, add_zero]
          have hnn : 0 ≤ lhsX (Ineq.nonneg v) x + lhsZ (Ineq.nonneg v) z := by
            simp only [lhsX, lhsZ, Ineq.coeff_nonneg]
            rw [Finsupp.sum_single_index (by cases v <;> simp),
              Finsupp.sum_single_index (by rcases v with _ | (_ | _) <;> simp)]
            rcases v with i | (_ | k)
            · dsimp only; generalize x i = b; cases b <;> decide
            · simp
            · dsimp only; generalize z k = b; cases b <;> decide
          exact_mod_cast hnn
      · exact hG J hJ
    | @leOne ls h v ih =>
      obtain ⟨G, hGsize, hG⟩ := ih
      rcases v with i | (j | k)
      · -- Shared variable `x_i`: wire `0` works!
        refine ⟨G, by simp; omega, fun J hJ => ?_⟩
        rw [List.mem_cons] at hJ
        rcases hJ with rfl | hJ
        · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
          · intro x y _
            have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
              unfold GateSeq.evalWire MonotoneRealCircuit.eval
              exact MonotoneRealCircuit.evalWire_zero _ x
            rw [h0, zero_add]
            have hy0 : lhsY (Ineq.leOne (.inl i : Fin m ⊕ Y ⊕ Z)) y = 0 := by
              simp only [lhsY, Ineq.coeff_leOne]
              rw [Finsupp.sum_single_index (by simp)]
            simp [hy0]
          · intro x z _
            have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
              unfold GateSeq.evalWire MonotoneRealCircuit.eval
              exact MonotoneRealCircuit.evalWire_zero _ x
            rw [h0, add_zero, Ineq.bound_leOne]
            have h1 : (-1 : ℤ) ≤
                lhsX (Ineq.leOne (.inl i : Fin m ⊕ Y ⊕ Z)) x +
                  lhsZ (Ineq.leOne (.inl i : Fin m ⊕ Y ⊕ Z)) z := by
              simp only [lhsX, lhsZ, Ineq.coeff_leOne]
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
              dsimp only; generalize x i = b; cases b <;> decide
            exact_mod_cast h1
        · exact hG J hJ
      · -- Alice variable `y_j`: add constant gate `1`!
        let op : MonotoneRealGate := ⟨fun _ _ => 1, fun _ _ => le_rfl⟩
        let G' := G.snoc ⟨0, by omega⟩ ⟨0, by omega⟩ op
        refine ⟨G', by simp [G', GateSeq.snoc]; omega, fun J hJ => ?_⟩
        rw [List.mem_cons] at hJ
        rcases hJ with rfl | hJ
        · refine ⟨⟨m + 1 + G.size, by simp [G', GateSeq.snoc]⟩, ?_, ?_⟩
          · intro x y _
            rw [GateSeq.evalWire_snoc_last]
            change 0 ≤ (1 : ℝ) + (lhsY (Ineq.leOne (.inr (.inl j) : Fin m ⊕ Y ⊕ Z)) y : ℝ)
            have h1 : (-1 : ℤ) ≤ lhsY (Ineq.leOne (.inr (.inl j) : Fin m ⊕ Y ⊕ Z)) y := by
              simp only [lhsY, Ineq.coeff_leOne]
              rw [Finsupp.sum_single_index (by simp)]
              dsimp only; generalize y j = b; cases b <;> decide
            have hR : (-1 : ℝ) ≤ (lhsY (Ineq.leOne (.inr (.inl j) : Fin m ⊕ Y ⊕ Z)) y : ℝ) := by
              exact_mod_cast h1
            linarith
          · intro x z _
            rw [GateSeq.evalWire_snoc_last, Ineq.bound_leOne]
            have hx0 : lhsX (Ineq.leOne (.inr (.inl j) : Fin m ⊕ Y ⊕ Z)) x = 0 := by
              simp only [lhsX, Ineq.coeff_leOne]; rw [Finsupp.sum_single_index (by simp)]
            have hz0 : lhsZ (Ineq.leOne (.inr (.inl j) : Fin m ⊕ Y ⊕ Z)) z = 0 := by
              simp only [lhsZ, Ineq.coeff_leOne]; rw [Finsupp.sum_single_index (by simp)]
            simp [op, hx0, hz0]
        · obtain ⟨w, hA, hB⟩ := hG J hJ
          refine ⟨⟨w.1, by simp [G', GateSeq.snoc]; have := w.2; omega⟩, ?_, ?_⟩
          · intro x y hy; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hA x y hy
          · intro x z hz; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hB x z hz
      · -- Bob variable `z_k`: wire `0` works!
        refine ⟨G, by simp; omega, fun J hJ => ?_⟩
        rw [List.mem_cons] at hJ
        rcases hJ with rfl | hJ
        · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
          · intro x y _
            have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
              unfold GateSeq.evalWire MonotoneRealCircuit.eval
              exact MonotoneRealCircuit.evalWire_zero _ x
            rw [h0, zero_add]
            have hy0 : lhsY (Ineq.leOne (.inr (.inr k) : Fin m ⊕ Y ⊕ Z)) y = 0 := by
              simp only [lhsY, Ineq.coeff_leOne]; rw [Finsupp.sum_single_index (by simp)]
            simp [hy0]
          · intro x z _
            have h0 : G.evalWire x ⟨0, by omega⟩ = 0 := by
              unfold GateSeq.evalWire MonotoneRealCircuit.eval
              exact MonotoneRealCircuit.evalWire_zero _ x
            rw [h0, add_zero, Ineq.bound_leOne]
            have h1 : (-1 : ℤ) ≤
                lhsX (Ineq.leOne (.inr (.inr k) : Fin m ⊕ Y ⊕ Z)) x +
                  lhsZ (Ineq.leOne (.inr (.inr k) : Fin m ⊕ Y ⊕ Z)) z := by
              simp only [lhsX, lhsZ, Ineq.coeff_leOne]
              rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
              dsimp only; generalize z k = b; cases b <;> decide
            exact_mod_cast h1
        · exact hG J hJ
    | @add ls I J h hI hJ ih =>
      obtain ⟨G, hGsize, hG⟩ := ih
      obtain ⟨wI, hIA, hIB⟩ := hG I hI
      obtain ⟨wJ, hJA, hJB⟩ := hG J hJ
      let op : MonotoneRealGate := ⟨fun a b => a + b, fun h1 h2 => add_le_add h1 h2⟩
      let G' := G.snoc wI wJ op
      refine ⟨G', by simp [G', GateSeq.snoc]; omega, fun K hK => ?_⟩
      rw [List.mem_cons] at hK
      rcases hK with rfl | hK
      · refine ⟨⟨m + 1 + G.size, by simp [G', GateSeq.snoc]⟩, ?_, ?_⟩
        · intro x y hy
          rw [GateSeq.evalWire_snoc_last, lhsY_add, Int.cast_add]
          change 0 ≤ (G.evalWire x wI + G.evalWire x wJ) + ((lhsY I y : ℝ) + (lhsY J y : ℝ))
          linarith [hIA x y hy, hJA x y hy]
        · intro x z hz
          rw [GateSeq.evalWire_snoc_last, Ineq.bound_add, Int.cast_add, lhsX_add, lhsZ_add,
            Int.cast_add, Int.cast_add]
          change (I.bound : ℝ) + (J.bound : ℝ) + (G.evalWire x wI + G.evalWire x wJ) ≤
            (lhsX I x : ℝ) + (lhsX J x : ℝ) + ((lhsZ I z : ℝ) + (lhsZ J z : ℝ))
          linarith [hIB x z hz, hJB x z hz]
      · obtain ⟨w, hA, hB⟩ := hG K hK
        refine ⟨⟨w.1, by simp [G', GateSeq.snoc]; have := w.2; omega⟩, ?_, ?_⟩
        · intro x y hy; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hA x y hy
        · intro x z hz; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hB x z hz
    | @smul ls I h c hc hI ih =>
      obtain ⟨G, hGsize, hG⟩ := ih
      obtain ⟨wI, hIA, hIB⟩ := hG I hI
      let op : MonotoneRealGate :=
        ⟨fun a _ => (c : ℝ) * a, fun h1 _ => mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)⟩
      let G' := G.snoc wI wI op
      refine ⟨G', by simp [G', GateSeq.snoc]; omega, fun K hK => ?_⟩
      rw [List.mem_cons] at hK
      rcases hK with rfl | hK
      · refine ⟨⟨m + 1 + G.size, by simp [G', GateSeq.snoc]⟩, ?_, ?_⟩
        · intro x y hy
          rw [GateSeq.evalWire_snoc_last, lhsY_nsmul, Int.cast_mul, Int.cast_natCast]
          change 0 ≤ (c : ℝ) * G.evalWire x wI + (c : ℝ) * (lhsY I y : ℝ)
          have := mul_le_mul_of_nonneg_left (hIA x y hy) (Nat.cast_nonneg (α := ℝ) c)
          linarith
        · intro x z hz
          rw [GateSeq.evalWire_snoc_last, Ineq.bound_nsmul, nsmul_eq_mul, Int.cast_mul,
            Int.cast_natCast, lhsX_nsmul, lhsZ_nsmul, Int.cast_mul, Int.cast_mul,
            Int.cast_natCast]
          change (c : ℝ) * (I.bound : ℝ) + (c : ℝ) * G.evalWire x wI ≤
            (c : ℝ) * (lhsX I x : ℝ) + (c : ℝ) * (lhsZ I z : ℝ)
          have := mul_le_mul_of_nonneg_left (hIB x z hz) (Nat.cast_nonneg (α := ℝ) c)
          linarith
      · obtain ⟨w, hA, hB⟩ := hG K hK
        refine ⟨⟨w.1, by simp [G', GateSeq.snoc]; have := w.2; omega⟩, ?_, ?_⟩
        · intro x y hy; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hA x y hy
        · intro x z hz; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hB x z hz
    | @div ls I h c hc hdvd hI ih =>
      obtain ⟨G, hGsize, hG⟩ := ih
      obtain ⟨wI, hIA, hIB⟩ := hG I hI
      let op : MonotoneRealGate :=
        ⟨fun a _ => ((⌊a / (c : ℝ)⌋ : ℤ) : ℝ),
         fun h1 _ => by
           exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg c))⟩
      let G' := G.snoc wI wI op
      refine ⟨G', by simp [G', GateSeq.snoc]; omega, fun K hK => ?_⟩
      rw [List.mem_cons] at hK
      rcases hK with rfl | hK
      · refine ⟨⟨m + 1 + G.size, by simp [G', GateSeq.snoc]⟩, ?_, ?_⟩
        · intro x y hy
          rw [GateSeq.evalWire_snoc_last]
          change 0 ≤ ((⌊G.evalWire x wI / (c : ℝ)⌋ : ℤ) : ℝ) + (lhsY (I.div c) y : ℝ)
          have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
          have hscale := lhsY_div_scale I hdvd y
          have h1 := hIA x y hy
          rw [hscale, Int.cast_mul, Int.cast_natCast] at h1
          have hle : ((-(lhsY (I.div c) y) : ℤ) : ℝ) ≤ G.evalWire x wI / (c : ℝ) := by
            rw [le_div_iff₀ hcpos, Int.cast_neg]
            linarith
          have hfl : -(lhsY (I.div c) y) ≤ ⌊G.evalWire x wI / (c : ℝ)⌋ := Int.le_floor.2 hle
          have hflR : (-(lhsY (I.div c) y) : ℝ) ≤ ((⌊G.evalWire x wI / (c : ℝ)⌋ : ℤ) : ℝ) := by
            exact_mod_cast hfl
          linarith
        · intro x z hz
          rw [GateSeq.evalWire_snoc_last]
          change ((I.div c).bound : ℝ) + ((⌊G.evalWire x wI / (c : ℝ)⌋ : ℤ) : ℝ) ≤
            (lhsX (I.div c) x : ℝ) + (lhsZ (I.div c) z : ℝ)
          have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
          have h1 := hIB x z hz
          rw [lhsX_div_scale I hdvd x, lhsZ_div_scale I hdvd z, Int.cast_mul, Int.cast_mul,
            Int.cast_natCast] at h1
          set qf : ℤ := ⌊G.evalWire x wI / (c : ℝ)⌋
          have hqf : (c : ℝ) * (qf : ℝ) ≤ G.evalWire x wI := by
            have := Int.floor_le (G.evalWire x wI / (c : ℝ))
            rwa [le_div_iff₀ hcpos, mul_comm] at this
          -- Also `((I.div c).bound - 1) * c < I.bound`.
          have hbd_lt : (((I.div c).bound - 1) * (c : ℤ) : ℤ) < I.bound := by
            have hnot : ¬ (I.div c).bound ≤ (I.div c).bound - 1 := by omega
            have hnot2 : ¬ I.bound ≤ (c : ℤ) * ((I.div c).bound - 1) :=
              mt (Ineq.bound_div_le_iff hc).2 hnot
            linarith
          have hbdR : (((I.div c).bound : ℝ) - 1) * (c : ℝ) < (I.bound : ℝ) := by
            exact_mod_cast hbd_lt
          set M : ℤ := lhsX (I.div c) x + lhsZ (I.div c) z
          have hMR : (c : ℝ) * (((I.div c).bound : ℝ) + (qf : ℝ) - 1) < (c : ℝ) * (M : ℝ) := by
            have hMcast : (M : ℝ) = (lhsX (I.div c) x : ℝ) + (lhsZ (I.div c) z : ℝ) := by
              simp [M]
            rw [hMcast]
            linarith
          have hlt_int : ((I.div c).bound : ℝ) + (qf : ℝ) - 1 < (M : ℝ) := by
            nlinarith
          have hltZ : (I.div c).bound + qf - 1 < M := by exact_mod_cast hlt_int
          have hleZ : (I.div c).bound + qf ≤ M := by omega
          have hleR : ((I.div c).bound : ℝ) + (qf : ℝ) ≤ (M : ℝ) := by exact_mod_cast hleZ
          simpa [M] using hleR
      · obtain ⟨w, hA, hB⟩ := hG K hK
        refine ⟨⟨w.1, by simp [G', GateSeq.snoc]; have := w.2; omega⟩, ?_, ?_⟩
        · intro x y hy; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hA x y hy
        · intro x z hz; rw [G.evalWire_snoc_old _ _ _ x w.1 w.2]; exact hB x z hz
  obtain ⟨G, hGsize, hG⟩ := hbuild hproof
  obtain ⟨w, hA, hB⟩ := hG Ineq.contra hcontra
  refine ⟨G.toCircuit w, hGsize, ?_, ?_⟩
  · intro x y hy
    have h1 := hA x y hy
    have hy0 : lhsY (Ineq.contra : Ineq (Fin m ⊕ (Y ⊕ Z))) y = 0 := by simp [lhsY, Ineq.contra]
    rw [hy0, Int.cast_zero, add_zero] at h1
    exact h1
  · intro x z hz
    have h1 := hB x z hz
    have hx0 : lhsX (Ineq.contra : Ineq (Fin m ⊕ (Y ⊕ Z))) x = 0 := by simp [lhsX, Ineq.contra]
    have hz0 : lhsZ (Ineq.contra : Ineq (Fin m ⊕ (Y ⊕ Z))) z = 0 := by simp [lhsZ, Ineq.contra]
    rw [Ineq.bound_contra, Int.cast_one, hx0, hz0, Int.cast_zero, add_zero] at h1
    unfold GateSeq.evalWire at h1
    linarith

/-- Specialization of monotone real feasible interpolation to `CNF.cliqueColoring n k g`:
every `s`-line unrestricted Cutting Planes refutation yields a monotone real circuit of size at
most `s` evaluating to `≥ 0` on every graph with a `k`-clique and `≤ -1` on every `g`-colorable
graph. -/
theorem cp_cliqueColoring_real_interpolant {n k g s : ℕ}
    (href : CuttingPlanes.RefutableInSize (CNF.cliqueColoring n k g).toIneqs s) :
    ∃ C : MonotoneRealCircuit (edgeCount n), C.size ≤ s ∧
      (∀ c : CliqueSet n k, 0 ≤ C.eval (ofFinset c.1)) ∧
      (∀ c : Coloring n g, C.eval (ofColoring c) ≤ -1) := by
  obtain ⟨ls, hproof, hcontra, hlen⟩ := href
  have happ : ∀ (φ₁ φ₂ : CNF (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin g))),
      (φ₁ ++ φ₂).toIneqs = φ₁.toIneqs ∪ φ₂.toIneqs := by
    intro φ₁ φ₂
    ext I
    simp only [CNF.toIneqs, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro ⟨c, h1 | h2, rfl⟩
      · exact Or.inl ⟨c, h1, rfl⟩
      · exact Or.inr ⟨c, h2, rfl⟩
    · rintro (⟨c, h1, rfl⟩ | ⟨c, h2, rfl⟩)
      · exact ⟨c, Or.inl h1, rfl⟩
      · exact ⟨c, Or.inr h2, rfl⟩
  have htoIneqs : (CNF.cliqueColoring n k g).toIneqs =
      Ineq.relabel (Sum.map id Sum.inl) '' (CNF.clique n k).toIneqs ∪
        Ineq.relabel (Sum.map id Sum.inr) '' (CNF.coloring n g).toIneqs := by
    unfold CNF.cliqueColoring CNF.appendShared
    rw [happ,
      CNF.toIneqs_relabel (Function.Injective.sumMap Function.injective_id Sum.inl_injective),
      CNF.toIneqs_relabel (Function.Injective.sumMap Function.injective_id Sum.inr_injective)]
  rw [htoIneqs] at hproof
  -- Check `hA_one`: every clause of `CNF.clique n k` has at most one shared variable, with coeff 1.
  have hA_one : ∀ E ∈ (CNF.clique n k).toIneqs,
      (∀ i : Fin (edgeCount n), E.coeff (.inl i) = 0) ∨
      ∃ (i : Fin (edgeCount n)) (a : ℕ),
        (∀ j : Fin (edgeCount n), E.coeff (.inl j) = if j = i then (a : ℤ) else 0) := by
    rintro _ ⟨cl, hcl, rfl⟩
    rcases CNF.mem_clique.1 hcl with ⟨u, rfl⟩ | ⟨u, v, _, i, rfl⟩ | ⟨u, v, huv, i, j, hij, rfl⟩
    · left
      intro e
      rw [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum]
      trans (Finsupp.applyAddHom (.inl e)) (∑ l ∈ (CNF.cliqueMemberClause n u).toFinset,
        l.toIneq.coeff)
      · rfl
      · rw [map_sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hmem : l ∈ CNF.cliqueMemberClause n u := List.mem_toFinset.1 hl
        simp only [CNF.cliqueMemberClause, List.mem_map] at hmem
        obtain ⟨_, _, rfl⟩ := hmem
        simp [Finsupp.applyAddHom_apply, Literal.toIneq]
    · left
      intro e
      rw [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum]
      trans (Finsupp.applyAddHom (.inl e)) (∑ l ∈ (CNF.cliqueDistinctClause u v i).toFinset,
        l.toIneq.coeff)
      · rfl
      · rw [map_sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hmem : l ∈ CNF.cliqueDistinctClause u v i := List.mem_toFinset.1 hl
        simp only [CNF.cliqueDistinctClause, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Finsupp.applyAddHom_apply, Literal.toIneq]
    · right
      refine ⟨edgeEquiv n (edge hij), 1, fun e => ?_⟩
      rw [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum]
      trans (Finsupp.applyAddHom (.inl e)) (∑ l ∈ (CNF.cliqueEdgeClause u v hij).toFinset,
        l.toIneq.coeff)
      · rfl
      · rw [map_sum]
        have hnodup : (CNF.cliqueEdgeClause u v hij).Nodup := by
          simp only [CNF.cliqueEdgeClause, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, and_false, not_false_eq_true,
            and_true, List.nodup_nil, or_false]
          rintro ⟨h1, _⟩
          exact huv.ne h1
        rw [List.sum_toFinset _ hnodup]
        simp only [CNF.cliqueEdgeClause, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, Finsupp.applyAddHom_apply, Literal.toIneq, Nat.cast_one]
        by_cases he : e = edgeEquiv n (edge hij)
        · subst he; simp
        · simp [he]
  obtain ⟨C, hCsize, hCA, hCB⟩ := monotone_real_interpolation hA_one hproof hcontra
  refine ⟨C, hCsize.trans hlen, ?_, ?_⟩
  · intro c
    have hclq : clique n k (ofFinset c.1) = true :=
      clique_ofFinset (Finset.mem_powersetCard.1 c.2).2
    obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff (ofFinset c.1)).2 hclq
    exact hCA (ofFinset c.1) q ((CNF.holds_toIneqs_iff _ _).2 hq)
  · intro c
    have hcol : (graph (ofColoring c)).Colorable g := colorable_graph_ofColoring c
    obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff (ofColoring c)).2 hcol
    exact hCB (ofColoring c) z ((CNF.holds_toIneqs_iff _ _).2 hz)

end PudlakInterpolation

end CslibFrontier.Logics.Propositional.CuttingPlanes.RealInterpolation
