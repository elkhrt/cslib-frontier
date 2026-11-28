/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Sigma
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Cook–Levin Computation Tableaux, 3-CNF Translation, and SAT NP-Completeness

This module formalizes polynomial-time verifier computation tableaux for finite stack Turing
machines (`Turing.FinTM2`), translates their execution traces via local window consistency clauses
into polynomial-size CNF and 3-CNF formulas in `Cslib.Logic.PL.CNF`, proves soundness, completeness,
explicit polynomial size bounds, and polynomial-time computability of the reduction, and derives
unconditional `NP`-completeness of `SAT` and `ThreeSAT` together with `coNP`-completeness of
`UNSAT`.

## Overview of the construction

1. **Reachable stack alphabets and micro-step dynamics.** A `Turing.FinTM2` guarantees finiteness
   of the stack index set, labels, internal register state, and input stack alphabet, without
   requiring finiteness of auxiliary stack alphabets. Statically collecting every sub-statement
   reachable in `tm.m` (`allSubStmts`) and every symbol pushed by any sub-statement yields a finite
   reachable alphabet `ReachSym tm outEquiv k` for every stack `k`. Each macro-step of `TM2.stepAux`
   unrolls into at most `tmMaxStmtSteps tm` uniform micro-steps (`microStep`), where every stack
   updates according to one of three local rules (`CellUpdateRule`: `.push`, `.pop`, `.keep`).
   Halted configurations stutter so that every run halting in `s ≤ T` macro-steps reaches its final
   configuration after exactly `U = T * tmMaxStmtSteps tm` micro-steps inside stack height
   `H ≥ L₀ + U` (`macro_halt_to_micro_exact`).

2. **Propositional tableau encoding and local consistency clauses.** Over structured variables
   `TableauVar`, the formula `tableauCNF` combines five clause families:
   - monotone witness-prefix constraints (`witPrefixCNF`), supporting both variable-length
     witnesses (`w.length ≤ W`) and exact-length witnesses (`w.length = W`);
   - one-hot uniqueness and existence clauses (`oneHotTableauCNF`, using `CNF.exactlyOne`) for
     micro-control states and stack cells;
   - initial-row clauses (`initRowCNF`) fixing the input prefix and binding witness variables to
     initial input cells;
   - local step transition clauses (`stepTransitionCNF`) of width at most 3 encoding `nextMicroCtrl`
     and `CellUpdateRule` between consecutive rows `t` and `t + 1`;
   - accepting final-row unit clauses (`acceptRowCNF`).

3. **Computable arithmetic variable numbering and 3-CNF translation.** Purely computable arithmetic
   equivalences (`finAddEquiv`, `finProdEquiv`, `finSigmaEquiv`, `tableauVarFinEquiv`) map
   `TableauVar` bijectively into `Fin (tableauNumVars ...)` with explicit closed-form indices. A
   finite machine specification `FinVerifierTableauSpec` yields a computable formula compiler
   `specTableauCNF : List Bool → ℕ → ℕ → ℕ → CNF ℕ` that agrees pointwise with the relabeled
   machine tableau (`relabel_tableauCNF_eq_specTableauCNF`) and is certified `ComputableInPolyTime`.
   Composing with `toThreeSAT` yields polynomial-size 3-CNF formulas (`tm2Tableau3CNFReduce`) whose
   clauses all have width at most 3.

4. **Soundness, completeness, polynomial size bounds, and `NP`-completeness.** We prove exact
   equisatisfiability (`tableauCNF_satisfiable_iff`, `tm2TableauReduce_mem_SAT_iff`,
   `tm2TableauBoundedReduce_mem_SAT_iff`, `tm2Tableau3CNFReduce_mem_ThreeSAT_iff`), explicit
   `Polynomial ℕ` bounds on variable counts, clause counts, and total literals for both CNF and
   3-CNF tableaux, and unconditional `NP`-completeness of `SAT` and `ThreeSAT` (`SAT_npComplete`,
   `ThreeSAT_npComplete`), `coNP`-completeness of `UNSAT` (`UNSAT_coNPComplete`), and the resulting
   `P = NP` and `NP = coNP` characterizations, accompanied by concrete positive and negative
   non-vacuity witnesses.

## Main definitions

* `Cslib.Complexity.CookLevinTableau.ReachSym`, `Cslib.Complexity.CookLevinTableau.MicroCtrl`,
  `Cslib.Complexity.CookLevinTableau.CellUpdateRule`, `Cslib.Complexity.CookLevinTableau.MicroCfg`,
  `Cslib.Complexity.CookLevinTableau.microStep`.
* `Cslib.Complexity.CookLevinTableau.TableauVar`,
  `Cslib.Complexity.CookLevinTableau.tableauVarFinEquiv`,
  `Cslib.Complexity.CookLevinTableau.FinVerifierTableauSpec`,
  `Cslib.Complexity.CookLevinTableau.specTableauCNF`.
* `Cslib.Complexity.CookLevinTableau.tableauCNF`,
  `Cslib.Complexity.CookLevinTableau.tm2TableauReduce`,
  `Cslib.Complexity.CookLevinTableau.tm2Tableau3CNFReduce`.

## Main results

* `Cslib.Complexity.CookLevinTableau.stepAux_microStep_sim`,
  `Cslib.Complexity.CookLevinTableau.macro_halt_to_micro_exact`.
* `Cslib.Complexity.CookLevinTableau.tableauCNF_satisfiable_iff`,
  `Cslib.Complexity.CookLevinTableau.tm2TableauReduce_mem_SAT_iff`,
  `Cslib.Complexity.CookLevinTableau.tm2Tableau3CNFReduce_mem_ThreeSAT_iff`.
* `Cslib.Complexity.CookLevinTableau.tm2TableauNumVars_le_poly`,
  `Cslib.Complexity.CookLevinTableau.tm2TableauReduceWith_size_le_poly`,
  `Cslib.Complexity.CookLevinTableau.tm2Tableau3CNFReduce_width_le_three`,
  `Cslib.Complexity.CookLevinTableau.tm2Tableau3CNFReduce_size_le_poly`.
* `Cslib.Complexity.CookLevinTableau.computableInPolyTime_tm2TableauReduce`,
  `Cslib.Complexity.CookLevinTableau.computableInPolyTime_tm2Tableau3CNFReduce`.
* `Cslib.Complexity.CookLevinTableau.SAT_npHard`,
  `Cslib.Complexity.CookLevinTableau.SAT_npComplete`,
  `Cslib.Complexity.CookLevinTableau.ThreeSAT_npHard`,
  `Cslib.Complexity.CookLevinTableau.ThreeSAT_npComplete`,
  `Cslib.Complexity.CookLevinTableau.UNSAT_coNPComplete`.
-/

public section

namespace Cslib.Complexity.CookLevinTableau

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

/-! ## 1. Statement Depth, Sub-Statements, and Finite Reachable Stack Alphabets -/

/-- Number of micro-steps along the longest execution path of a `TM2.Stmt` (at least `1`). -/
def stmtSteps {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtSteps q + 1
  | .peek _ _ q => stmtSteps q + 1
  | .pop _ _ q => stmtSteps q + 1
  | .load _ q => stmtSteps q + 1
  | .branch _ q₁ q₂ => max (stmtSteps q₁) (stmtSteps q₂) + 1
  | .goto _ => 1
  | .halt => 1

/-- Every statement requires at least one micro-step. -/
theorem one_le_stmtSteps {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtSteps q := by
  cases q <;> simp [stmtSteps]

/-- Machine constant `D ≥ 1` bounding `stmtSteps (tm.m l)` across all labels `l : tm.Λ`. -/
noncomputable def tmMaxStmtSteps (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin
  max 1 (Finset.univ.sup fun l : tm.Λ => stmtSteps (tm.m l))

/-- The maximum statement micro-step depth of a `FinTM2` is at least `1`. -/
theorem one_le_tmMaxStmtSteps (tm : FinTM2) : 1 ≤ tmMaxStmtSteps tm :=
  le_max_left 1 _

/-- Every label's statement depth is bounded by `tmMaxStmtSteps tm`. -/
theorem stmtSteps_le_tmMaxStmtSteps (tm : FinTM2) (l : tm.Λ) :
    stmtSteps (tm.m l) ≤ tmMaxStmtSteps tm := by
  let _ := tm.ΛFin
  exact le_trans (Finset.le_sup (f := fun l' : tm.Λ => stmtSteps (tm.m l')) (Finset.mem_univ l))
    (le_max_right 1 _)

/-! ### Computable arithmetic `Fin` bijections -/

/-- Explicit computable sum equivalence `Fin A ⊕ Fin B ≃ Fin (A + B)`. -/
def finAddEquiv (A B : ℕ) : Fin A ⊕ Fin B ≃ Fin (A + B) where
  toFun
    | .inl a => ⟨a.val, by omega⟩
    | .inr b => ⟨A + b.val, by omega⟩
  invFun z :=
    if h : z.val < A then .inl ⟨z.val, h⟩
    else .inr ⟨z.val - A, by omega⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr b =>
      have hNot : ¬(A + b.val < A) := by omega
      simp [hNot]
  right_inv z := by
    by_cases h : z.val < A
    · simp [h]
    · simp only [dite_eq_right h]
      apply Fin.ext
      dsimp only
      have hz := z.isLt
      omega

@[simp]
theorem finAddEquiv_inl_val (A B : ℕ) (a : Fin A) :
    (finAddEquiv A B (.inl a)).val = a.val := by
  unfold finAddEquiv; rfl

@[simp]
theorem finAddEquiv_inr_val (A B : ℕ) (b : Fin B) :
    (finAddEquiv A B (.inr b)).val = A + b.val := by
  unfold finAddEquiv; rfl

private theorem finProd_add_lt (A B : ℕ) (a : Fin A) (b : Fin B) :
    a.val * B + b.val < A * B := by
  have h1 : (a.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B a.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := b.isLt
  omega

private def finProdInv : ∀ (A B : ℕ), Fin (A * B) → Fin A × Fin B
  | 0, B, z =>
    False.elim (Nat.not_lt_zero z.val (Nat.lt_of_lt_of_eq z.isLt (Nat.zero_mul B)))
  | A + 1, B, z =>
    if h : z.val < B then
      (0, ⟨z.val, h⟩)
    else
      let p := finProdInv A B ⟨z.val - B, by
        have hz : z.val < A * B + B :=
          Nat.lt_of_lt_of_eq z.isLt (by rw [Nat.add_mul, Nat.one_mul])
        omega⟩
      (p.1.succ, p.2)

private theorem finProdInv_left :
    ∀ (A B : ℕ) (p : Fin A × Fin B),
      finProdInv A B ⟨p.1.val * B + p.2.val, finProd_add_lt A B p.1 p.2⟩ = p
  | 0, _, ⟨a, _⟩ => a.elim0
  | A + 1, B, ⟨a, b⟩ => by
    cases a using Fin.cases with
    | zero =>
      unfold finProdInv
      have hLt : (0 : Fin (A + 1)).val * B + b.val < B := by simp [b.isLt]
      rw [dite_eq_left hLt]
      exact Prod.ext rfl (Fin.ext (by simp))
    | succ j =>
      unfold finProdInv
      have hStep : (j.succ).val * B + b.val = j.val * B + B + b.val := by
        change (j.val + 1) * B + b.val = j.val * B + B + b.val
        rw [Nat.add_mul, Nat.one_mul]
      have hNot : ¬((j.succ).val * B + b.val < B) := by omega
      rw [dite_eq_right hNot]
      have hSub :
          (⟨(j.succ).val * B + b.val - B, by
            have hz : (j.succ).val * B + b.val < (A + 1) * B :=
              finProd_add_lt (A + 1) B j.succ b
            rw [Nat.add_mul, Nat.one_mul] at hz
            omega⟩ : Fin (A * B)) =
          ⟨j.val * B + b.val, finProd_add_lt A B j b⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [hSub, finProdInv_left A B (j, b)]

private theorem finProdInv_right :
    ∀ (A B : ℕ) (z : Fin (A * B)),
      (⟨(finProdInv A B z).1.val * B + (finProdInv A B z).2.val,
        finProd_add_lt A B (finProdInv A B z).1 (finProdInv A B z).2⟩ : Fin (A * B)) = z
  | 0, B, z =>
    False.elim (Nat.not_lt_zero z.val (Nat.lt_of_lt_of_eq z.isLt (Nat.zero_mul B)))
  | A + 1, B, z => by
    apply Fin.ext
    dsimp only [finProdInv]
    by_cases h : z.val < B
    · rw [dite_eq_left h]
      simp
    · rw [dite_eq_right h]
      let z' : Fin (A * B) := ⟨z.val - B, by
        have hz : z.val < A * B + B :=
          Nat.lt_of_lt_of_eq z.isLt (by rw [Nat.add_mul, Nat.one_mul])
        omega⟩
      have ih : (finProdInv A B z').1.val * B + (finProdInv A B z').2.val = z'.val :=
        congrArg Fin.val (finProdInv_right A B z')
      change ((finProdInv A B z').1.val + 1) * B + (finProdInv A B z').2.val = z.val
      rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, ih]
      dsimp only [z']
      omega

/-- Explicit computable row-major product equivalence `Fin A × Fin B ≃ Fin (A * B)`. -/
def finProdEquiv (A B : ℕ) : Fin A × Fin B ≃ Fin (A * B) where
  toFun p := ⟨p.1.val * B + p.2.val, finProd_add_lt A B p.1 p.2⟩
  invFun z := finProdInv A B z
  left_inv p := finProdInv_left A B p
  right_inv z := finProdInv_right A B z

@[simp]
theorem finProdEquiv_val (A B : ℕ) (a : Fin A) (b : Fin B) :
    (finProdEquiv A B (a, b)).val = a.val * B + b.val := by
  unfold finProdEquiv; rfl

/-- Computable sum `∑ i : Fin m, f i`. -/
def finTotal : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + finTotal (fun i => f i.succ)

/-- Computable prefix offset `∑ j < i, f j`. -/
def finOffset : ∀ {m : ℕ}, (Fin m → ℕ) → Fin m → ℕ
  | 0, _, i => i.elim0
  | _ + 1, f, i => Fin.cases 0 (fun j => f 0 + finOffset (fun r => f r.succ) j) i

private theorem finOffset_add_lt :
    ∀ {m : ℕ} (f : Fin m → ℕ) (i : Fin m) (y : Fin (f i)),
      finOffset f i + y.val < finTotal f
  | 0, _, i, _ => i.elim0
  | _ + 1, f, i, y => by
    cases i using Fin.cases with
    | zero =>
      dsimp only [finOffset, finTotal]
      simp only [Fin.cases_zero, Nat.zero_add]
      exact Nat.lt_of_lt_of_le y.isLt (Nat.le_add_right _ _)
    | succ j =>
      dsimp only [finOffset, finTotal]
      simp only [Fin.cases_succ]
      have ih := finOffset_add_lt (fun r => f r.succ) j y
      omega

private def finSigmaInv : ∀ {m : ℕ} (f : Fin m → ℕ), Fin (finTotal f) → Σ i : Fin m, Fin (f i)
  | 0, _, z => z.elim0
  | _ + 1, f, z =>
    if h : z.val < f 0 then
      ⟨0, ⟨z.val, h⟩⟩
    else
      let p := finSigmaInv (fun r => f r.succ) ⟨z.val - f 0, by
        have hz : z.val < f 0 + finTotal (fun r => f r.succ) := z.isLt
        omega⟩
      ⟨p.1.succ, p.2⟩

private theorem finSigmaInv_left :
    ∀ {m : ℕ} (f : Fin m → ℕ) (p : Σ i : Fin m, Fin (f i)),
      finSigmaInv f ⟨finOffset f p.1 + p.2.val, finOffset_add_lt f p.1 p.2⟩ = p
  | 0, _, ⟨i, _⟩ => i.elim0
  | _ + 1, f, ⟨i, y⟩ => by
    cases i using Fin.cases with
    | zero =>
      unfold finSigmaInv
      have hLt : finOffset f 0 + y.val < f 0 := by simp [finOffset, y.isLt]
      rw [dite_eq_left hLt]
      congr 1
      exact Fin.ext (by simp [finOffset])
    | succ j =>
      unfold finSigmaInv
      have hNot : ¬(finOffset f j.succ + y.val < f 0) := by
        simp only [finOffset, Fin.cases_succ]
        omega
      rw [dite_eq_right hNot]
      have hSub :
          (⟨finOffset f j.succ + y.val - f 0, by
            have hz := finOffset_add_lt f j.succ y
            dsimp only [finTotal] at hz
            omega⟩ : Fin (finTotal (fun r => f r.succ))) =
          ⟨finOffset (fun r => f r.succ) j + y.val, finOffset_add_lt (fun r => f r.succ) j y⟩ :=
        Fin.ext (by simp only [finOffset, Fin.cases_succ]; omega)
      rw [hSub, finSigmaInv_left (fun r => f r.succ) ⟨j, y⟩]

private theorem finSigmaInv_right :
    ∀ {m : ℕ} (f : Fin m → ℕ) (z : Fin (finTotal f)),
      (⟨finOffset f (finSigmaInv f z).1 + (finSigmaInv f z).2.val,
        finOffset_add_lt f (finSigmaInv f z).1 (finSigmaInv f z).2⟩ : Fin (finTotal f)) = z
  | 0, _, z => z.elim0
  | _ + 1, f, z => by
    apply Fin.ext
    dsimp only [finSigmaInv]
    by_cases h : z.val < f 0
    · rw [dite_eq_left h]
      simp [finOffset]
    · rw [dite_eq_right h]
      let z' : Fin (finTotal (fun r => f r.succ)) := ⟨z.val - f 0, by
        have hz : z.val < f 0 + finTotal (fun r => f r.succ) := z.isLt
        omega⟩
      have ih :
          finOffset (fun r => f r.succ) (finSigmaInv (fun r => f r.succ) z').1 +
            (finSigmaInv (fun r => f r.succ) z').2.val = z'.val :=
        congrArg Fin.val (finSigmaInv_right (fun r => f r.succ) z')
      simp only [finOffset, Fin.cases_succ]
      rw [Nat.add_assoc]
      change f 0 + (finOffset (fun r => f r.succ) (finSigmaInv (fun r => f r.succ) z').1 +
        (finSigmaInv (fun r => f r.succ) z').2.val) = z.val
      rw [ih]
      dsimp only [z']
      omega

/-- Explicit computable dependent-sum equivalence `(Σ i : Fin m, Fin (f i)) ≃ Fin (finTotal f)`. -/
def finSigmaEquiv {m : ℕ} (f : Fin m → ℕ) : (Σ i : Fin m, Fin (f i)) ≃ Fin (finTotal f) where
  toFun p := ⟨finOffset f p.1 + p.2.val, finOffset_add_lt f p.1 p.2⟩
  invFun z := finSigmaInv f z
  left_inv p := finSigmaInv_left f p
  right_inv z := finSigmaInv_right f z

@[simp]
theorem finSigmaEquiv_val {m : ℕ} (f : Fin m → ℕ) (i : Fin m) (y : Fin (f i)) :
    (finSigmaEquiv f ⟨i, y⟩).val = finOffset f i + y.val := by
  unfold finSigmaEquiv; rfl

/-- `finTotal f` agrees with the `Finset` sum `∑ i : Fin m, f i`. -/
theorem finTotal_eq_sum : ∀ {m : ℕ} (f : Fin m → ℕ), finTotal f = ∑ i : Fin m, f i
  | 0, _ => rfl
  | _ + 1, f => by
    rw [finTotal, Fin.sum_univ_succ, finTotal_eq_sum (fun i => f i.succ)]

/-- Enumerate a type from an explicit equivalence with `Fin n`. -/
def enumFromFinEquiv {α : Type} {n : ℕ} (e : α ≃ Fin n) : List α :=
  (List.finRange n).map e.symm

/-- Every element of `α` belongs to `enumFromFinEquiv e`. -/
theorem mem_enumFromFinEquiv {α : Type} {n : ℕ} (e : α ≃ Fin n) (a : α) :
    a ∈ enumFromFinEquiv e := by
  unfold enumFromFinEquiv
  exact List.mem_map.mpr ⟨e a, List.mem_finRange (e a), e.symm_apply_apply a⟩

/-- The length of `enumFromFinEquiv e` equals `n`. -/
theorem length_enumFromFinEquiv {α : Type} {n : ℕ} (e : α ≃ Fin n) :
    (enumFromFinEquiv e).length = n := by
  simp [enumFromFinEquiv]

/-! ### Local cell update rules and reachable alphabets -/

/-- Local stack-cell transition rule executed during a single micro-step on one stack:
- `push topSym`: write `topSym` at cell `0` and shift cell `idx - 1` into cell `idx` (`idx > 0`);
- `pop botSym`: shift cell `idx + 1` into cell `idx` (`idx < H`) and write `botSym` at cell `H`;
- `keep`: preserve every cell unchanged. -/
inductive CellUpdateRule (α : Type) : Type
  | push (topSym : α)
  | pop (botSym : α)
  | keep
  deriving DecidableEq

/-- Functorial action of a symbol map on `CellUpdateRule`. -/
def CellUpdateRule.map {α β : Type} (f : α → β) : CellUpdateRule α → CellUpdateRule β
  | .push s => .push (f s)
  | .pop s => .pop (f s)
  | .keep => .keep

/-- Apply a local `CellUpdateRule` to a bounded stack row `Fin (H + 1) → α`. -/
def applyCellRule {α : Type} {H : ℕ} (rule : CellUpdateRule α) (row : Fin (H + 1) → α)
    (idx : Fin (H + 1)) : α :=
  match rule with
  | .push topSym =>
    if h0 : idx.val = 0 then topSym else row ⟨idx.val - 1, by omega⟩
  | .pop botSym =>
    if hlt : idx.val + 1 < H + 1 then row ⟨idx.val + 1, hlt⟩ else botSym
  | .keep => row idx

/-- All syntactic sub-statements of a `TM2.Stmt`, including itself. -/
noncomputable def stmtSubterms {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → Finset (TM2.Stmt Γ Λ σ)
  | .push k f q =>
    let _ := Classical.decEq (TM2.Stmt Γ Λ σ)
    insert (.push k f q) (stmtSubterms q)
  | .peek k f q =>
    let _ := Classical.decEq (TM2.Stmt Γ Λ σ)
    insert (.peek k f q) (stmtSubterms q)
  | .pop k f q =>
    let _ := Classical.decEq (TM2.Stmt Γ Λ σ)
    insert (.pop k f q) (stmtSubterms q)
  | .load a q =>
    let _ := Classical.decEq (TM2.Stmt Γ Λ σ)
    insert (.load a q) (stmtSubterms q)
  | .branch p q₁ q₂ =>
    let _ := Classical.decEq (TM2.Stmt Γ Λ σ)
    insert (.branch p q₁ q₂) (stmtSubterms q₁ ∪ stmtSubterms q₂)
  | .goto f => {.goto f}
  | .halt => {.halt}

/-- Every statement belongs to its own set of sub-statements. -/
theorem self_mem_stmtSubterms {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    q ∈ stmtSubterms q := by
  classical
  cases q <;> simp [stmtSubterms]

/-- Finite set of all syntactic sub-statements occurring in `tm.m`. -/
noncomputable def allSubStmts (tm : FinTM2) : Finset (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  let _ := tm.ΛFin
  let _ := Classical.decEq (TM2.Stmt tm.Γ tm.Λ tm.σ)
  Finset.univ.biUnion fun l : tm.Λ => stmtSubterms (tm.m l)

/-- Finite subtype of sub-statements of `tm`. -/
abbrev SubStmt (tm : FinTM2) : Type :=
  { q : TM2.Stmt tm.Γ tm.Λ tm.σ // q ∈ allSubStmts tm }

/-- Every entry-point statement `tm.m l` belongs to `allSubStmts tm`. -/
theorem tm_m_mem_allSubStmts (tm : FinTM2) (l : tm.Λ) : tm.m l ∈ allSubStmts tm := by
  classical
  let _ := tm.ΛFin
  unfold allSubStmts
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, self_mem_stmtSubterms (tm.m l)⟩

private theorem stmtSubterms_trans {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ {r p q : TM2.Stmt Γ Λ σ}, p ∈ stmtSubterms r → q ∈ stmtSubterms p → q ∈ stmtSubterms r
  | .push _ _ _, _, _, hp, hq => by
    classical
    simp only [stmtSubterms, Finset.mem_insert] at hp ⊢
    rcases hp with rfl | hp'
    · simpa only [stmtSubterms, Finset.mem_insert] using hq
    · exact Or.inr (stmtSubterms_trans hp' hq)
  | .peek _ _ _, _, _, hp, hq => by
    classical
    simp only [stmtSubterms, Finset.mem_insert] at hp ⊢
    rcases hp with rfl | hp'
    · simpa only [stmtSubterms, Finset.mem_insert] using hq
    · exact Or.inr (stmtSubterms_trans hp' hq)
  | .pop _ _ _, _, _, hp, hq => by
    classical
    simp only [stmtSubterms, Finset.mem_insert] at hp ⊢
    rcases hp with rfl | hp'
    · simpa only [stmtSubterms, Finset.mem_insert] using hq
    · exact Or.inr (stmtSubterms_trans hp' hq)
  | .load _ _, _, _, hp, hq => by
    classical
    simp only [stmtSubterms, Finset.mem_insert] at hp ⊢
    rcases hp with rfl | hp'
    · simpa only [stmtSubterms, Finset.mem_insert] using hq
    · exact Or.inr (stmtSubterms_trans hp' hq)
  | .branch _ _ _, _, _, hp, hq => by
    classical
    simp only [stmtSubterms, Finset.mem_insert, Finset.mem_union] at hp ⊢
    rcases hp with rfl | hp₁ | hp₂
    · simpa only [stmtSubterms, Finset.mem_insert, Finset.mem_union] using hq
    · exact Or.inr (Or.inl (stmtSubterms_trans hp₁ hq))
    · exact Or.inr (Or.inr (stmtSubterms_trans hp₂ hq))
  | .goto _, _, _, hp, hq => by
    simp only [stmtSubterms, Finset.mem_singleton] at hp
    exact hp ▸ hq
  | .halt, _, _, hp, hq => by
    simp only [stmtSubterms, Finset.mem_singleton] at hp
    exact hp ▸ hq

private theorem mem_allSubStmts_of_sub {tm : FinTM2} {p q : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hp : p ∈ allSubStmts tm) (hq : q ∈ stmtSubterms p) : q ∈ allSubStmts tm := by
  classical
  let _ := tm.ΛFin
  unfold allSubStmts at hp ⊢
  rcases Finset.mem_biUnion.mp hp with ⟨l, hl, hpl⟩
  exact Finset.mem_biUnion.mpr ⟨l, hl, stmtSubterms_trans hpl hq⟩

private theorem subStmt_push_child {tm : FinTM2} {k : tm.K} {f : tm.σ → tm.Γ k}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : .push k f q ∈ allSubStmts tm) :
    q ∈ allSubStmts tm := by
  classical
  exact mem_allSubStmts_of_sub h (by simp [stmtSubterms, self_mem_stmtSubterms])

private theorem subStmt_peek_child {tm : FinTM2} {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : .peek k f q ∈ allSubStmts tm) :
    q ∈ allSubStmts tm := by
  classical
  exact mem_allSubStmts_of_sub h (by simp [stmtSubterms, self_mem_stmtSubterms])

private theorem subStmt_pop_child {tm : FinTM2} {k : tm.K} {f : tm.σ → Option (tm.Γ k) → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : .pop k f q ∈ allSubStmts tm) :
    q ∈ allSubStmts tm := by
  classical
  exact mem_allSubStmts_of_sub h (by simp [stmtSubterms, self_mem_stmtSubterms])

private theorem subStmt_load_child {tm : FinTM2} {a : tm.σ → tm.σ}
    {q : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : .load a q ∈ allSubStmts tm) :
    q ∈ allSubStmts tm := by
  classical
  exact mem_allSubStmts_of_sub h (by simp [stmtSubterms, self_mem_stmtSubterms])

private theorem subStmt_branch_left {tm : FinTM2} {p : tm.σ → Bool}
    {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : .branch p q₁ q₂ ∈ allSubStmts tm) :
    q₁ ∈ allSubStmts tm := by
  classical
  exact mem_allSubStmts_of_sub h (by simp [stmtSubterms, self_mem_stmtSubterms])

private theorem subStmt_branch_right {tm : FinTM2} {p : tm.σ → Bool}
    {q₁ q₂ : TM2.Stmt tm.Γ tm.Λ tm.σ} (h : .branch p q₁ q₂ ∈ allSubStmts tm) :
    q₂ ∈ allSubStmts tm := by
  classical
  exact mem_allSubStmts_of_sub h (by simp [stmtSubterms, self_mem_stmtSubterms])

private noncomputable def stmtSinglePushSyms (tm : FinTM2) (k : tm.K) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' f _ =>
    let _ := tm.kDecidableEq
    let _ := tm.σFin
    let _ := Classical.decEq (tm.Γ k)
    if h : k' = k then Finset.univ.image (fun v : tm.σ => h ▸ f v) else ∅
  | _ => ∅

/-- Finite set of stack symbols reachable on stack `k`: input symbols on `k₀`, Boolean output
symbols on `k₁`, and all symbols pushed by any sub-statement in `allSubStmts tm`. This avoids any
auxiliary `[∀ k, Finite (tm.Γ k)]` hypothesis. -/
noncomputable def reachableSyms (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (k : tm.K) : Finset (tm.Γ k) :=
  let _ := tm.kDecidableEq
  let _ := tm.Γk₀Fin
  let _ := Classical.decEq (tm.Γ k)
  let inSyms : Finset (tm.Γ k) :=
    if h₀ : tm.k₀ = k then Finset.univ.image (fun a : tm.Γ tm.k₀ => h₀ ▸ a) else ∅
  let outSyms : Finset (tm.Γ k) :=
    if h₁ : tm.k₁ = k then {h₁ ▸ outEquiv.symm true, h₁ ▸ outEquiv.symm false} else ∅
  let pushSyms : Finset (tm.Γ k) := (allSubStmts tm).biUnion (stmtSinglePushSyms tm k)
  inSyms ∪ outSyms ∪ pushSyms

/-- Finite subtype of reachable stack symbols on stack `k`. -/
abbrev ReachSym (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) : Type :=
  { a : tm.Γ k // a ∈ reachableSyms tm outEquiv k }

/-- Every input-alphabet symbol belongs to `reachableSyms tm outEquiv tm.k₀`. -/
theorem mem_reachableSyms_k0 (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (a : tm.Γ tm.k₀) :
    a ∈ reachableSyms tm outEquiv tm.k₀ := by
  classical
  let _ := tm.Γk₀Fin
  unfold reachableSyms
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rw [dite_eq_left rfl]
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

/-- Both encoded Boolean output symbols belong to `reachableSyms tm outEquiv tm.k₁`. -/
theorem mem_reachableSyms_out (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (b : Bool) :
    outEquiv.symm b ∈ reachableSyms tm outEquiv tm.k₁ := by
  classical
  unfold reachableSyms
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rw [dite_eq_left rfl]
  cases b <;> simp

/-- Every symbol pushed by a sub-statement of `tm` belongs to `reachableSyms`. -/
theorem mem_reachableSyms_push {tm : FinTM2} (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    {k : tm.K} {f : tm.σ → tm.Γ k} {q : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hq : .push k f q ∈ allSubStmts tm) (v : tm.σ) :
    f v ∈ reachableSyms tm outEquiv k := by
  classical
  let _ := tm.σFin
  unfold reachableSyms
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨.push k f q, hq, ?_⟩
  simp only [stmtSinglePushSyms]
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

/-! ## 2. Micro-Control State, Uniform Local Cell Rules, and Deterministic `microStep` -/

/-- Micro-step control state of `tm`: either executing a sub-statement with register `v`, or
stuttering in a halted state with register `v`. -/
inductive MicroCtrl (tm : FinTM2) : Type
  | running (sub : SubStmt tm) (var : tm.σ)
  | halted (var : tm.σ)

noncomputable instance instFintypeMicroCtrl (tm : FinTM2) : Fintype (MicroCtrl tm) := by
  let _ := tm.σFin
  let e : MicroCtrl tm ≃ (SubStmt tm × tm.σ) ⊕ tm.σ :=
    { toFun := fun
        | .running q v => .inl (q, v)
        | .halted v => .inr v
      invFun := fun
        | .inl (q, v) => .running q v
        | .inr v => .halted v
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun s => by rcases s with ⟨q, v⟩ | v <;> rfl }
  exact Fintype.ofEquiv ((SubStmt tm × tm.σ) ⊕ tm.σ) e.symm

/-- Stack whose top cell (index `0`) is inspected by `ctrl` (`k₀` when none is read). -/
def ctrlReadStack (tm : FinTM2) : MicroCtrl tm → tm.K
  | .running ⟨.peek k _ _, _⟩ _ => k
  | .running ⟨.pop k _ _, _⟩ _ => k
  | _ => tm.k₀

/-- Deterministic next micro-control state given `ctrl` and the top symbol on `ctrlReadStack`. -/
noncomputable def nextMicroCtrl (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (ctrl : MicroCtrl tm) :
    Option (ReachSym tm outEquiv (ctrlReadStack tm ctrl)) → MicroCtrl tm :=
  match ctrl with
  | .halted v => fun _ => .halted v
  | .running ⟨q, hq⟩ v =>
    match q, hq with
    | .push _ _ q', hq => fun _ => .running ⟨q', subStmt_push_child hq⟩ v
    | .peek _ f q', hq => fun top =>
      .running ⟨q', subStmt_peek_child hq⟩ (f v (top.map Subtype.val))
    | .pop _ f q', hq => fun top =>
      .running ⟨q', subStmt_pop_child hq⟩ (f v (top.map Subtype.val))
    | .load a q', hq => fun _ => .running ⟨q', subStmt_load_child hq⟩ (a v)
    | .branch p q₁ q₂, hq => fun _ =>
      if p v then .running ⟨q₁, subStmt_branch_left hq⟩ v
      else .running ⟨q₂, subStmt_branch_right hq⟩ v
    | .goto f, _ => fun _ => .running ⟨tm.m (f v), tm_m_mem_allSubStmts tm (f v)⟩ v
    | .halt, _ => fun _ => .halted v

/-- Local cell update rule executed on stack `k'` when in micro-control state `ctrl`. -/
noncomputable def ctrlCellRule (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (ctrl : MicroCtrl tm) (k' : tm.K) : CellUpdateRule (Option (ReachSym tm outEquiv k')) :=
  let _ := tm.kDecidableEq
  match ctrl with
  | .running ⟨.push k f _, hq⟩ v =>
    if hk : k = k' then .push (some (hk ▸ ⟨f v, mem_reachableSyms_push outEquiv hq v⟩))
    else .keep
  | .running ⟨.pop k _ _, _⟩ _ =>
    if _ : k = k' then .pop none else .keep
  | _ => .keep

/-- Bounded-height micro-configuration of `tm` with stack cells `0, …, H`. -/
structure MicroCfg (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ) : Type where
  /-- Current micro-control state. -/
  ctrl : MicroCtrl tm
  /-- Contents of cell `idx` on stack `k` (`none` indicates empty beyond stack height). -/
  cell : ∀ k : tm.K, Fin (H + 1) → Option (ReachSym tm outEquiv k)

private theorem MicroCfg.ext {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {H : ℕ}
    {c₁ c₂ : MicroCfg tm outEquiv H}
    (hCtrl : c₁.ctrl = c₂.ctrl)
    (hCell : ∀ (k : tm.K) (idx : Fin (H + 1)), c₁.cell k idx = c₂.cell k idx) :
    c₁ = c₂ := by
  rcases c₁ with ⟨ctrl₁, cell₁⟩
  rcases c₂ with ⟨ctrl₂, cell₂⟩
  subst hCtrl
  congr 1
  funext k idx
  exact hCell k idx

/-- Single deterministic micro-step on `MicroCfg tm outEquiv H`. -/
noncomputable def microStep (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ)
    (c : MicroCfg tm outEquiv H) : MicroCfg tm outEquiv H where
  ctrl := nextMicroCtrl tm outEquiv c.ctrl
    (c.cell (ctrlReadStack tm c.ctrl) ⟨0, Nat.zero_lt_succ H⟩)
  cell := fun k' idx => applyCellRule (ctrlCellRule tm outEquiv c.ctrl k') (c.cell k') idx

/-- A halted micro-configuration is fixed by `microStep`. -/
theorem microStep_halted (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ)
    {c : MicroCfg tm outEquiv H} {v : tm.σ} (h : c.ctrl = .halted v) :
    microStep tm outEquiv H c = c := by
  rcases c with ⟨ctrl, cell⟩
  dsimp only at h
  subst h
  rfl

/-- Iterating `microStep` on a halted micro-configuration leaves it fixed. -/
theorem microStep_iterate_halted (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ)
    {c : MicroCfg tm outEquiv H} {v : tm.σ} (h : c.ctrl = .halted v) :
    ∀ m : ℕ, (microStep tm outEquiv H)^[m] c = c
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply, microStep_halted tm outEquiv H h,
      microStep_iterate_halted tm outEquiv H h m]

/-! ## 3. Exact Forward Simulation of `TM2.stepAux` and Bounded Macro-Runs -/

/-- Every symbol currently on any stack of `S` belongs to `reachableSyms tm outEquiv k`. -/
def StackValid (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (S : ∀ k : tm.K, List (tm.Γ k)) : Prop :=
  ∀ (k : tm.K) (a : tm.Γ k), a ∈ S k → a ∈ reachableSyms tm outEquiv k

/-- Initial stack configurations satisfy `StackValid`. -/
theorem stackValid_initList (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (inp : List (tm.Γ tm.k₀)) :
    StackValid tm outEquiv (initList tm inp).stk := by
  let _ := tm.kDecidableEq
  intro k a ha
  unfold initList at ha
  dsimp only at ha
  by_cases hk : k = tm.k₀
  · subst hk
    exact mem_reachableSyms_k0 tm outEquiv a
  · simp [hk] at ha

/-- Embed stack lists `S` into bounded cells `Fin (H + 1)`. -/
noncomputable def embedStacksToCells (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ)
    (S : ∀ k : tm.K, List (tm.Γ k)) (hS : StackValid tm outEquiv S)
    (k : tm.K) (idx : Fin (H + 1)) : Option (ReachSym tm outEquiv k) :=
  if hlt : idx.val < (S k).length then
    some ⟨(S k)[idx.val], hS k _ (List.getElem_mem hlt)⟩
  else
    none

private theorem option_val_dite_zero {α : Type} {P : α → Prop}
    (xs : List α) (hxs : ∀ a ∈ xs, P a) :
    Option.map Subtype.val
      (if hlt : 0 < xs.length then
        some (⟨xs[0], hxs _ (List.getElem_mem hlt)⟩ : { a // P a })
      else none) = xs.head? := by
  cases xs <;> simp

private theorem option_dite_cons {α : Type} {P : α → Prop}
    (hd : α) (tl : List α) (hxs : ∀ a ∈ hd :: tl, P a) (hys : ∀ a ∈ tl, P a) (i : ℕ) :
    (if h : i + 1 < (hd :: tl).length then
      some (⟨(hd :: tl)[i + 1], hxs _ (List.getElem_mem h)⟩ : { a // P a })
    else none) =
    (if h : i < tl.length then
      some (⟨tl[i], hys _ (List.getElem_mem h)⟩ : { a // P a })
    else none) := by
  by_cases hi : i < tl.length
  · have hi1 : i + 1 < (hd :: tl).length := Nat.succ_lt_succ hi
    rw [dite_eq_left hi1, dite_eq_left hi]
    rfl
  · have hi1 : ¬(i + 1 < (hd :: tl).length) := fun h => hi (Nat.lt_of_succ_lt_succ h)
    rw [dite_eq_right hi1, dite_eq_right hi]

private theorem option_dite_eq_tail {α : Type} {P : α → Prop}
    (xs ys : List α) (hxs : ∀ a ∈ xs, P a) (hys : ∀ a ∈ ys, P a)
    (hEq : ys = xs.tail) (i : ℕ) :
    (if h : i + 1 < xs.length then
      some (⟨xs[i + 1], hxs _ (List.getElem_mem h)⟩ : { a // P a })
    else none) =
    (if h : i < ys.length then
      some (⟨ys[i], hys _ (List.getElem_mem h)⟩ : { a // P a })
    else none) := by
  subst hEq
  cases xs with
  | nil => rfl
  | cons hd tl => exact option_dite_cons hd tl hxs hys i

private theorem embedStacksToCells_zero_val (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ)
    (S : ∀ k : tm.K, List (tm.Γ k)) (hS : StackValid tm outEquiv S) (k : tm.K) :
    (embedStacksToCells tm outEquiv H S hS k ⟨0, Nat.zero_lt_succ H⟩).map Subtype.val =
      (S k).head? :=
  option_val_dite_zero (S k) (hS k)

/-- Embed a macro-configuration `c : tm.Cfg` into `MicroCfg tm outEquiv H`. -/
noncomputable def embedTM2Cfg (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ)
    (c : tm.Cfg) (hS : StackValid tm outEquiv c.stk) : MicroCfg tm outEquiv H where
  ctrl :=
    match c.l with
    | some l => .running ⟨tm.m l, tm_m_mem_allSubStmts tm l⟩ c.var
    | none => .halted c.var
  cell := embedStacksToCells tm outEquiv H c.stk hS

/-- **Sub-statement forward simulation:** every sub-statement `q ∈ allSubStmts tm` is simulated
exactly by `d` micro-steps (`1 ≤ d ≤ stmtSteps q`) whenever `(S k).length + stmtSteps q ≤ H`. -/
theorem stepAux_microStep_sim (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ) :
    ∀ (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ allSubStmts tm)
      (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k)) (hS : StackValid tm outEquiv S),
      (∀ k : tm.K, (S k).length + stmtSteps q ≤ H) →
      ∃ (hS' : StackValid tm outEquiv (TM2.stepAux q v S).stk) (d : ℕ),
        1 ≤ d ∧ d ≤ stmtSteps q ∧
        (∀ k : tm.K, ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtSteps q) ∧
        (microStep tm outEquiv H)^[d]
          ⟨.running ⟨q, hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
          embedTM2Cfg tm outEquiv H (TM2.stepAux q v S) hS' := by
  intro q
  induction q with
  | push k f q' ih =>
    intro hq v S hS hBound
    let _ := tm.kDecidableEq
    let S₁ := Function.update S k (f v :: S k)
    have hS₁ : StackValid tm outEquiv S₁ := by
      intro k' a ha
      by_cases hk : k' = k
      · subst hk
        simp only [S₁, Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha'
        · exact mem_reachableSyms_push outEquiv hq v
        · exact hS k' a ha'
      · simp only [S₁, Function.update_of_ne hk] at ha
        exact hS k' a ha
    have hBound₁ : ∀ k' : tm.K, (S₁ k').length + stmtSteps q' ≤ H := by
      intro k'
      have hb := hBound k'
      simp only [stmtSteps] at hb
      by_cases hk : k' = k
      · subst hk; simp only [S₁, Function.update_self, List.length_cons]; omega
      · simp only [S₁, Function.update_of_ne hk]; omega
    have hStep1 : microStep tm outEquiv H
        ⟨.running ⟨.push k f q', hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
        ⟨.running ⟨q', subStmt_push_child hq⟩ v, embedStacksToCells tm outEquiv H S₁ hS₁⟩ := by
      refine MicroCfg.ext rfl fun k' idx => ?_
      simp only [microStep, ctrlCellRule, applyCellRule]
      by_cases hk : k = k'
      · subst hk
        rw [dite_eq_left rfl]
        dsimp only
        by_cases h0 : idx.val = 0
        · rw [dite_eq_left h0]
          unfold embedStacksToCells
          have hPos : idx.val < (S₁ k).length := by simp [S₁, h0]
          rw [dite_eq_left hPos]
          exact congrArg some (Subtype.ext (by simp [S₁, h0]))
        · rw [dite_eq_right h0]
          unfold embedStacksToCells
          rcases idx with ⟨i, hi⟩
          cases i with
          | zero => exact absurd rfl h0
          | succ j =>
            dsimp only
            simp only [Nat.add_sub_cancel]
            have hLenS₁ : (S₁ k).length = (S k).length + 1 := by simp [S₁]
            by_cases hj : j < (S k).length
            · have hj1 : j + 1 < (S₁ k).length := by omega
              rw [dite_eq_left hj, dite_eq_left hj1]
              exact congrArg some (Subtype.ext (by simp [S₁]))
            · have hj1 : ¬(j + 1 < (S₁ k).length) := by omega
              rw [dite_eq_right hj, dite_eq_right hj1]
      · rw [dite_eq_right hk]
        have hne : k' ≠ k := fun heq => hk heq.symm
        unfold embedStacksToCells
        simp [S₁, Function.update_of_ne hne]
    rcases ih (subStmt_push_child hq) v S₁ hS₁ hBound₁ with
      ⟨hS', d, hd1, hdLe, hLen', hIter⟩
    refine ⟨hS', d + 1, by omega, ?_, ?_, ?_⟩
    · simp only [stmtSteps]; omega
    · intro k'
      have hl := hLen' k'
      simp only [TM2.stepAux, stmtSteps]
      by_cases hk : k' = k
      · subst hk; simp only [S₁, Function.update_self, List.length_cons] at hl; omega
      · simp only [S₁, Function.update_of_ne hk] at hl; omega
    · rw [Function.iterate_succ_apply, hStep1]
      exact hIter
  | peek k f q' ih =>
    intro hq v S hS hBound
    have hBound₁ : ∀ k' : tm.K, (S k').length + stmtSteps q' ≤ H := by
      intro k'; have := hBound k'; simp only [stmtSteps] at this; omega
    have hStep1 : microStep tm outEquiv H
        ⟨.running ⟨.peek k f q', hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
        ⟨.running ⟨q', subStmt_peek_child hq⟩ (f v (S k).head?),
          embedStacksToCells tm outEquiv H S hS⟩ := by
      refine MicroCfg.ext ?_ fun _ _ => rfl
      exact congrArg (fun x => MicroCtrl.running ⟨q', subStmt_peek_child hq⟩ (f v x))
        (embedStacksToCells_zero_val tm outEquiv H S hS k)
    rcases ih (subStmt_peek_child hq) (f v (S k).head?) S hS hBound₁ with
      ⟨hS', d, hd1, hdLe, hLen', hIter⟩
    refine ⟨hS', d + 1, by omega, ?_, ?_, ?_⟩
    · simp only [stmtSteps]; omega
    · intro k'; have := hLen' k'; simp only [TM2.stepAux, stmtSteps]; omega
    · rw [Function.iterate_succ_apply, hStep1]
      exact hIter
  | pop k f q' ih =>
    intro hq v S hS hBound
    let _ := tm.kDecidableEq
    let S₁ := Function.update S k (S k).tail
    have hS₁ : StackValid tm outEquiv S₁ := by
      intro k' a ha
      by_cases hk : k' = k
      · subst hk
        simp only [S₁, Function.update_self] at ha
        exact hS k' a (List.mem_of_mem_tail ha)
      · simp only [S₁, Function.update_of_ne hk] at ha
        exact hS k' a ha
    have hBound₁ : ∀ k' : tm.K, (S₁ k').length + stmtSteps q' ≤ H := by
      intro k'
      have hb := hBound k'
      simp only [stmtSteps] at hb
      by_cases hk : k' = k
      · subst hk; simp only [S₁, Function.update_self, List.length_tail]; omega
      · simp only [S₁, Function.update_of_ne hk]; omega
    have hStep1 : microStep tm outEquiv H
        ⟨.running ⟨.pop k f q', hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
        ⟨.running ⟨q', subStmt_pop_child hq⟩ (f v (S k).head?),
          embedStacksToCells tm outEquiv H S₁ hS₁⟩ := by
      refine MicroCfg.ext ?_ fun k' idx => ?_
      · exact congrArg (fun x => MicroCtrl.running ⟨q', subStmt_pop_child hq⟩ (f v x))
          (embedStacksToCells_zero_val tm outEquiv H S hS k)
      · simp only [microStep, ctrlCellRule, applyCellRule]
        by_cases hk : k = k'
        · subst hk
          rw [dite_eq_left rfl]
          dsimp only
          by_cases hlt : idx.val + 1 < H + 1
          · rw [dite_eq_left hlt]
            unfold embedStacksToCells
            exact option_dite_eq_tail (S k) (S₁ k) (hS k) (hS₁ k) (by simp [S₁]) idx.val
          · rw [dite_eq_right hlt]
            have hSkLeH : (S k).length ≤ H := by
              have hb := hBound k
              have h1 := one_le_stmtSteps (.pop k f q')
              omega
            unfold embedStacksToCells
            have hNotLt : ¬(idx.val < (S₁ k).length) := by
              simp only [S₁, Function.update_self, List.length_tail]
              cases hLen : (S k).length with
              | zero => omega
              | succ m => omega
            rw [dite_eq_right hNotLt]
        · rw [dite_eq_right hk]
          have hne : k' ≠ k := fun heq => hk heq.symm
          unfold embedStacksToCells
          simp [S₁, Function.update_of_ne hne]
    rcases ih (subStmt_pop_child hq) (f v (S k).head?) S₁ hS₁ hBound₁ with
      ⟨hS', d, hd1, hdLe, hLen', hIter⟩
    refine ⟨hS', d + 1, by omega, ?_, ?_, ?_⟩
    · simp only [stmtSteps]; omega
    · intro k'
      have hl := hLen' k'
      simp only [TM2.stepAux, stmtSteps]
      by_cases hk : k' = k
      · subst hk; simp only [S₁, Function.update_self, List.length_tail] at hl; omega
      · simp only [S₁, Function.update_of_ne hk] at hl; omega
    · rw [Function.iterate_succ_apply, hStep1]
      exact hIter
  | load a q' ih =>
    intro hq v S hS hBound
    have hBound₁ : ∀ k' : tm.K, (S k').length + stmtSteps q' ≤ H := by
      intro k'; have := hBound k'; simp only [stmtSteps] at this; omega
    have hStep1 : microStep tm outEquiv H
        ⟨.running ⟨.load a q', hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
        ⟨.running ⟨q', subStmt_load_child hq⟩ (a v), embedStacksToCells tm outEquiv H S hS⟩ := rfl
    rcases ih (subStmt_load_child hq) (a v) S hS hBound₁ with
      ⟨hS', d, hd1, hdLe, hLen', hIter⟩
    refine ⟨hS', d + 1, by omega, ?_, ?_, ?_⟩
    · simp only [stmtSteps]; omega
    · intro k'; have := hLen' k'; simp only [TM2.stepAux, stmtSteps]; omega
    · rw [Function.iterate_succ_apply, hStep1]
      exact hIter
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro hq v S hS hBound
    cases hpv : p v
    · have hBound₂ : ∀ k' : tm.K, (S k').length + stmtSteps q₂ ≤ H := by
        intro k'; have := hBound k'; simp only [stmtSteps] at this; omega
      have hStep1 : microStep tm outEquiv H
          ⟨.running ⟨.branch p q₁ q₂, hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
          ⟨.running ⟨q₂, subStmt_branch_right hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ := by
        refine MicroCfg.ext ?_ fun _ _ => rfl
        simp [microStep, nextMicroCtrl, hpv]
      rcases ih₂ (subStmt_branch_right hq) v S hS hBound₂ with
        ⟨hS', d, hd1, hdLe, hLen', hIter⟩
      simp only [TM2.stepAux, hpv, Bool.cond_false]
      refine ⟨hS', d + 1, by omega, ?_, ?_, ?_⟩
      · simp only [stmtSteps]; omega
      · intro k'; have := hLen' k'; simp only [stmtSteps]; omega
      · rw [Function.iterate_succ_apply, hStep1]
        exact hIter
    · have hBound₁ : ∀ k' : tm.K, (S k').length + stmtSteps q₁ ≤ H := by
        intro k'; have := hBound k'; simp only [stmtSteps] at this; omega
      have hStep1 : microStep tm outEquiv H
          ⟨.running ⟨.branch p q₁ q₂, hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ =
          ⟨.running ⟨q₁, subStmt_branch_left hq⟩ v, embedStacksToCells tm outEquiv H S hS⟩ := by
        refine MicroCfg.ext ?_ fun _ _ => rfl
        simp [microStep, nextMicroCtrl, hpv]
      rcases ih₁ (subStmt_branch_left hq) v S hS hBound₁ with
        ⟨hS', d, hd1, hdLe, hLen', hIter⟩
      simp only [TM2.stepAux, hpv, Bool.cond_true]
      refine ⟨hS', d + 1, by omega, ?_, ?_, ?_⟩
      · simp only [stmtSteps]; omega
      · intro k'; have := hLen' k'; simp only [stmtSteps]; omega
      · rw [Function.iterate_succ_apply, hStep1]
        exact hIter
  | goto f =>
    intro _ v S hS _
    refine ⟨hS, 1, le_refl 1, le_refl 1, ?_, rfl⟩
    intro k'; simp [TM2.stepAux, stmtSteps]
  | halt =>
    intro _ v S hS _
    refine ⟨hS, 1, le_refl 1, le_refl 1, ?_, rfl⟩
    intro k'; simp [TM2.stepAux, stmtSteps]

private theorem macro_steps_to_micro (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H : ℕ) :
    ∀ (s : ℕ) (c₀ c₁ : tm.Cfg) (hS₀ : StackValid tm outEquiv c₀.stk) (L₀ : ℕ),
      (∀ k : tm.K, (c₀.stk k).length ≤ L₀) →
      L₀ + s * tmMaxStmtSteps tm ≤ H →
      (flip bind tm.step)^[s] (some c₀) = some c₁ →
      ∃ (hS₁ : StackValid tm outEquiv c₁.stk) (u : ℕ),
        u ≤ s * tmMaxStmtSteps tm ∧
        (microStep tm outEquiv H)^[u] (embedTM2Cfg tm outEquiv H c₀ hS₀) =
          embedTM2Cfg tm outEquiv H c₁ hS₁
  | 0, c₀, c₁, hS₀, _, _, _, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact ⟨hS₀, 0, Nat.zero_le _, rfl⟩
  | s + 1, c₀, c₁, hS₀, L₀, hLen₀, hH, h => by
    rw [Function.iterate_succ_apply] at h
    rcases c₀ with ⟨optL, v₀, S₀⟩
    dsimp only at hLen₀
    cases optL with
    | none =>
      have hNone : ∀ m : ℕ, (flip bind tm.step)^[m] (none : Option tm.Cfg) = none := by
        intro m; induction m with | zero => rfl | succ _ ih => exact ih
      rw [show flip bind tm.step (some ⟨none, v₀, S₀⟩) = none from rfl, hNone] at h
      cases h
    | some l₀ =>
      change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l₀) v₀ S₀)) = some c₁ at h
      have hMul : (s + 1) * tmMaxStmtSteps tm = tmMaxStmtSteps tm + s * tmMaxStmtSteps tm := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hD := stmtSteps_le_tmMaxStmtSteps tm l₀
      have hStepBound : ∀ k : tm.K, (S₀ k).length + stmtSteps (tm.m l₀) ≤ H := by
        intro k
        have hk := hLen₀ k
        have hHMul : L₀ + (tmMaxStmtSteps tm + s * tmMaxStmtSteps tm) ≤ H := by rwa [← hMul]
        omega
      rcases stepAux_microStep_sim tm outEquiv H (tm.m l₀) (tm_m_mem_allSubStmts tm l₀)
          v₀ S₀ hS₀ hStepBound with ⟨hSMid, d, _, hdLe, hLenMid, hMicro1⟩
      have hLenMidD : ∀ k : tm.K, ((TM2.stepAux (tm.m l₀) v₀ S₀).stk k).length ≤
          L₀ + tmMaxStmtSteps tm :=
        fun k => le_trans (hLenMid k) (Nat.add_le_add (hLen₀ k) hD)
      have hHMid : (L₀ + tmMaxStmtSteps tm) + s * tmMaxStmtSteps tm ≤ H := by
        rw [hMul] at hH; omega
      rcases macro_steps_to_micro tm outEquiv H s (TM2.stepAux (tm.m l₀) v₀ S₀) c₁ hSMid
          (L₀ + tmMaxStmtSteps tm) hLenMidD hHMid h with ⟨hS₁, u₂, hu₂Le, hMicro2⟩
      refine ⟨hS₁, u₂ + d, by rw [hMul]; omega, ?_⟩
      rw [Function.iterate_add_apply]
      change (microStep tm outEquiv H)^[u₂]
        ((microStep tm outEquiv H)^[d]
          ⟨.running ⟨tm.m l₀, tm_m_mem_allSubStmts tm l₀⟩ v₀,
            embedStacksToCells tm outEquiv H S₀ hS₀⟩) = _
      rw [hMicro1, hMicro2]

/-- **Exact padded micro-step simulation:** if `tm` halts at `cHalt` in `s ≤ T` macro-steps from
`c₀` with initial stack lengths at most `L₀`, then after exactly `U = T * tmMaxStmtSteps tm`
micro-steps inside stack height `H ≥ L₀ + U`, the embedded configuration reaches `cHalt`. -/
theorem macro_halt_to_micro_exact (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (H T L₀ : ℕ)
    {s : ℕ} (hsLe : s ≤ T) {c₀ cHalt : tm.Cfg}
    (hS₀ : StackValid tm outEquiv c₀.stk)
    (hLen₀ : ∀ k : tm.K, (c₀.stk k).length ≤ L₀)
    (hH : L₀ + T * tmMaxStmtSteps tm ≤ H)
    (hRun : (flip bind tm.step)^[s] (some c₀) = some cHalt)
    (hHalt : cHalt.l = none) :
    ∃ hSHalt : StackValid tm outEquiv cHalt.stk,
      (microStep tm outEquiv H)^[T * tmMaxStmtSteps tm] (embedTM2Cfg tm outEquiv H c₀ hS₀) =
        embedTM2Cfg tm outEquiv H cHalt hSHalt := by
  have hsMul : s * tmMaxStmtSteps tm ≤ T * tmMaxStmtSteps tm :=
    Nat.mul_le_mul_right _ hsLe
  rcases macro_steps_to_micro tm outEquiv H s c₀ cHalt hS₀ L₀ hLen₀ (by omega) hRun with
    ⟨hSHalt, u, huLe, hIterU⟩
  refine ⟨hSHalt, ?_⟩
  have hSplit : T * tmMaxStmtSteps tm = (T * tmMaxStmtSteps tm - u) + u := by omega
  rw [hSplit, Function.iterate_add_apply, hIterU]
  have hCtrlHalted : (embedTM2Cfg tm outEquiv H cHalt hSHalt).ctrl = .halted cHalt.var := by
    simp [embedTM2Cfg, hHalt]
  exact microStep_iterate_halted tm outEquiv H hCtrlHalted (T * tmMaxStmtSteps tm - u)

/-! ## 4. Propositional Tableau Variables, Witness Prefix Encoding, and Arithmetic Indexing -/

/-- Parametric propositional variables of a computation tableau with stack indices `K`, control
states `Ctrl`, per-stack cell alphabets `Sym`, witness budget `W`, micro-step horizon `U`, and
stack height `H`. -/
inductive TableauVar (K Ctrl : Type) (Sym : K → Type) (W U H : ℕ) : Type
  /-- Indicator that witness position `j < W` is present. -/
  | witPresent (j : Fin W)
  /-- Bit value at witness position `j < W`. -/
  | witBit (j : Fin W)
  /-- Indicator that row `t` is in control state `q`. -/
  | ctrlAt (t : Fin (U + 1)) (q : Ctrl)
  /-- Indicator that row `t`, stack `k`, position `idx` holds symbol `s`. -/
  | cellAt (t : Fin (U + 1)) (k : K) (idx : Fin (H + 1)) (s : Sym k)

/-- Explicit decidable equality on `TableauVar`. -/
instance instDecidableEqTableauVar {K Ctrl : Type} {Sym : K → Type}
    [DecidableEq K] [DecidableEq Ctrl] [∀ k, DecidableEq (Sym k)] {W U H : ℕ} :
    DecidableEq (TableauVar K Ctrl Sym W U H)
  | .witPresent j₁, .witPresent j₂ =>
    if h : j₁ = j₂ then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | .witBit j₁, .witBit j₂ =>
    if h : j₁ = j₂ then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | .ctrlAt t₁ q₁, .ctrlAt t₂ q₂ =>
    if ht : t₁ = t₂ then
      if hq : q₁ = q₂ then isTrue (by rw [ht, hq])
      else isFalse (by intro heq; cases heq; exact hq rfl)
    else isFalse (by intro heq; cases heq; exact ht rfl)
  | .cellAt t₁ k₁ i₁ s₁, .cellAt t₂ k₂ i₂ s₂ =>
    if hk : k₁ = k₂ then by
      subst hk
      exact if ht : t₁ = t₂ then
        if hi : i₁ = i₂ then
          if hs : s₁ = s₂ then isTrue (by rw [ht, hi, hs])
          else isFalse (by intro heq; cases heq; exact hs rfl)
        else isFalse (by intro heq; cases heq; exact hi rfl)
      else isFalse (by intro heq; cases heq; exact ht rfl)
    else isFalse (by intro heq; cases heq; exact hk rfl)
  | .witPresent _, .witBit _ => isFalse (fun h => by cases h)
  | .witPresent _, .ctrlAt _ _ => isFalse (fun h => by cases h)
  | .witPresent _, .cellAt _ _ _ _ => isFalse (fun h => by cases h)
  | .witBit _, .witPresent _ => isFalse (fun h => by cases h)
  | .witBit _, .ctrlAt _ _ => isFalse (fun h => by cases h)
  | .witBit _, .cellAt _ _ _ _ => isFalse (fun h => by cases h)
  | .ctrlAt _ _, .witPresent _ => isFalse (fun h => by cases h)
  | .ctrlAt _ _, .witBit _ => isFalse (fun h => by cases h)
  | .ctrlAt _ _, .cellAt _ _ _ _ => isFalse (fun h => by cases h)
  | .cellAt _ _ _ _, .witPresent _ => isFalse (fun h => by cases h)
  | .cellAt _ _ _ _, .witBit _ => isFalse (fun h => by cases h)
  | .cellAt _ _ _ _, .ctrlAt _ _ => isFalse (fun h => by cases h)

/-- Closed-form number of propositional variables in a tableau of dimensions `(W, U, H)`. -/
def tableauNumVars (cCtrl totalSym W U H : ℕ) : ℕ :=
  W + (W + ((U + 1) * cCtrl + (U + 1) * (H + 1) * totalSym))

/-- Computable arithmetic equivalence mapping `TableauVar K Ctrl Sym W U H` bijectively into
`Fin (tableauNumVars cCtrl (finTotal cSym) W U H)`. -/
def tableauVarFinEquiv {K Ctrl : Type} {Sym : K → Type} {cK cCtrl : ℕ}
    (eK : K ≃ Fin cK) (eCtrl : Ctrl ≃ Fin cCtrl) (cSym : Fin cK → ℕ)
    (eSym : ∀ k : K, Sym k ≃ Fin (cSym (eK k))) (W U H : ℕ) :
    TableauVar K Ctrl Sym W U H ≃ Fin (tableauNumVars cCtrl (finTotal cSym) W U H) :=
  let eSum : TableauVar K Ctrl Sym W U H ≃
      Fin W ⊕ (Fin W ⊕ ((Fin (U + 1) × Fin cCtrl) ⊕
        ((Fin (U + 1) × Fin (H + 1)) × (Σ ik : Fin cK, Fin (cSym ik))))) :=
    { toFun := fun
        | .witPresent j => .inl j
        | .witBit j => .inr (.inl j)
        | .ctrlAt t q => .inr (.inr (.inl (t, eCtrl q)))
        | .cellAt t k idx s => .inr (.inr (.inr ((t, idx), ⟨eK k, eSym k s⟩)))
      invFun := fun
        | .inl j => .witPresent j
        | .inr (.inl j) => .witBit j
        | .inr (.inr (.inl (t, ic))) => .ctrlAt t (eCtrl.symm ic)
        | .inr (.inr (.inr ((t, idx), ⟨ik, is⟩))) =>
          .cellAt t (eK.symm ik) idx
            ((eSym (eK.symm ik)).symm (Fin.cast (congrArg cSym (eK.apply_symm_apply ik).symm) is))
      left_inv := fun v => by
        cases v with
        | witPresent _ => rfl
        | witBit _ => rfl
        | ctrlAt t q => simp
        | cellAt t k idx s =>
          dsimp only
          have hInv : ∀ (k' : K) (hk : k' = k) (s' : Fin (cSym (eK k'))),
              TableauVar.cellAt (Ctrl := Ctrl) (W := W) t k' idx ((eSym k').symm s') =
                TableauVar.cellAt t k idx
                  ((eSym k).symm (Fin.cast (congrArg (fun x => cSym (eK x)) hk) s')) := by
            intro k' hk s'
            subst hk
            rfl
          rw [hInv (eK.symm (eK k)) (eK.symm_apply_apply k)]
          congr 1
          have hCast : Fin.cast (congrArg (fun x => cSym (eK x)) (eK.symm_apply_apply k))
              (Fin.cast (congrArg cSym (eK.apply_symm_apply (eK k)).symm) (eSym k s)) =
              eSym k s := by
            apply Fin.ext
            rfl
          rw [hCast, Equiv.symm_apply_apply]
      right_inv := fun y => by
        rcases y with j | j | ⟨t, ic⟩ | ⟨⟨t, idx⟩, ⟨ik, is⟩⟩
        · rfl
        · rfl
        · simp
        · dsimp only
          apply congrArg Sum.inr
          apply congrArg Sum.inr
          apply congrArg Sum.inr
          apply congrArg (Prod.mk (t, idx))
          have hEq : eK (eK.symm ik) = ik := eK.apply_symm_apply ik
          refine Sigma.ext hEq ?_
          have hApp : (eSym (eK.symm ik)) ((eSym (eK.symm ik)).symm
              (Fin.cast (congrArg cSym hEq.symm) is)) =
              Fin.cast (congrArg cSym hEq.symm) is :=
            Equiv.apply_symm_apply _ _
          rw [hApp]
          have hFinCast : ∀ {m n : ℕ} (h : n = m) (x : Fin n), HEq (Fin.cast h x) x := by
            rintro _ _ rfl x; rfl
          exact hFinCast (congrArg cSym hEq.symm) is }
  let eCells : (Fin (U + 1) × Fin (H + 1)) × (Σ ik : Fin cK, Fin (cSym ik)) ≃
      Fin ((U + 1) * (H + 1) * finTotal cSym) :=
    (Equiv.prodCongr (finProdEquiv (U + 1) (H + 1)) (finSigmaEquiv cSym)).trans
      (finProdEquiv ((U + 1) * (H + 1)) (finTotal cSym))
  let eCtrlFin : Fin (U + 1) × Fin cCtrl ≃ Fin ((U + 1) * cCtrl) :=
    finProdEquiv (U + 1) cCtrl
  let eTail : (Fin (U + 1) × Fin cCtrl) ⊕
      ((Fin (U + 1) × Fin (H + 1)) × (Σ ik : Fin cK, Fin (cSym ik))) ≃
      Fin ((U + 1) * cCtrl + (U + 1) * (H + 1) * finTotal cSym) :=
    (Equiv.sumCongr eCtrlFin eCells).trans
      (finAddEquiv ((U + 1) * cCtrl) ((U + 1) * (H + 1) * finTotal cSym))
  eSum.trans
    ((Equiv.sumCongr (Equiv.refl (Fin W))
      ((Equiv.sumCongr (Equiv.refl (Fin W)) eTail).trans
        (finAddEquiv W ((U + 1) * cCtrl + (U + 1) * (H + 1) * finTotal cSym)))).trans
      (finAddEquiv W (W + ((U + 1) * cCtrl + (U + 1) * (H + 1) * finTotal cSym))))

@[simp]
theorem tableauVarFinEquiv_witPresent_val {K Ctrl : Type} {Sym : K → Type} {cK cCtrl : ℕ}
    (eK : K ≃ Fin cK) (eCtrl : Ctrl ≃ Fin cCtrl) (cSym : Fin cK → ℕ)
    (eSym : ∀ k : K, Sym k ≃ Fin (cSym (eK k))) (W U H : ℕ) (j : Fin W) :
    (tableauVarFinEquiv eK eCtrl cSym eSym W U H (.witPresent j)).val = j.val := by
  unfold tableauVarFinEquiv; rfl

@[simp]
theorem tableauVarFinEquiv_witBit_val {K Ctrl : Type} {Sym : K → Type} {cK cCtrl : ℕ}
    (eK : K ≃ Fin cK) (eCtrl : Ctrl ≃ Fin cCtrl) (cSym : Fin cK → ℕ)
    (eSym : ∀ k : K, Sym k ≃ Fin (cSym (eK k))) (W U H : ℕ) (j : Fin W) :
    (tableauVarFinEquiv eK eCtrl cSym eSym W U H (.witBit j)).val = W + j.val := by
  unfold tableauVarFinEquiv; rfl

@[simp]
theorem tableauVarFinEquiv_ctrlAt_val {K Ctrl : Type} {Sym : K → Type} {cK cCtrl : ℕ}
    (eK : K ≃ Fin cK) (eCtrl : Ctrl ≃ Fin cCtrl) (cSym : Fin cK → ℕ)
    (eSym : ∀ k : K, Sym k ≃ Fin (cSym (eK k))) (W U H : ℕ) (t : Fin (U + 1)) (q : Ctrl) :
    (tableauVarFinEquiv eK eCtrl cSym eSym W U H (.ctrlAt t q)).val =
      W + (W + (t.val * cCtrl + (eCtrl q).val)) := by
  unfold tableauVarFinEquiv; rfl

@[simp]
theorem tableauVarFinEquiv_cellAt_val {K Ctrl : Type} {Sym : K → Type} {cK cCtrl : ℕ}
    (eK : K ≃ Fin cK) (eCtrl : Ctrl ≃ Fin cCtrl) (cSym : Fin cK → ℕ)
    (eSym : ∀ k : K, Sym k ≃ Fin (cSym (eK k))) (W U H : ℕ)
    (t : Fin (U + 1)) (k : K) (idx : Fin (H + 1)) (s : Sym k) :
    (tableauVarFinEquiv eK eCtrl cSym eSym W U H (.cellAt t k idx s)).val =
      W + (W + ((U + 1) * cCtrl +
        ((t.val * (H + 1) + idx.val) * finTotal cSym +
          (finOffset cSym (eK k) + (eSym k s).val)))) := by
  unfold tableauVarFinEquiv; rfl

/-! ### Variable-length and exact-length witness decoding -/

/-- Decode a witness bitstring of length at most `W` from presence flags `pres` and bits `bit`. -/
def decodeWitness : (W : ℕ) → (Fin W → Bool) → (Fin W → Bool) → List Bool
  | 0, _, _ => []
  | W + 1, pres, bit =>
    if pres 0 then
      bit 0 :: decodeWitness W (fun j => pres j.succ) (fun j => bit j.succ)
    else
      []

/-- The decoded witness has length at most `W`. -/
theorem decodeWitness_length_le :
    ∀ (W : ℕ) (pres bit : Fin W → Bool), (decodeWitness W pres bit).length ≤ W
  | 0, _, _ => by simp [decodeWitness]
  | W + 1, pres, bit => by
    unfold decodeWitness
    cases pres 0
    · simp
    · simp only [↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ (decodeWitness_length_le W _ _)

/-- Monotone-prefix predicate: if position `b` is present, every earlier position `a ≤ b` is
present. -/
def IsMonotonePrefix (W : ℕ) (pres : Fin W → Bool) : Prop :=
  ∀ (a b : Fin W), a.val ≤ b.val → pres b = true → pres a = true

/-- Under `IsMonotonePrefix`, `decodeWitness` places `bit j` at index `j` iff `pres j = true`. -/
theorem decodeWitness_spec_of_mono :
    ∀ (W : ℕ) (pres bit : Fin W → Bool), IsMonotonePrefix W pres →
      ∀ (j : Fin W),
        (pres j = true →
          ∃ hlt : j.val < (decodeWitness W pres bit).length,
            (decodeWitness W pres bit)[j.val] = bit j) ∧
        (pres j = false → ¬(j.val < (decodeWitness W pres bit).length))
  | 0, _, _, _, j => Fin.elim0 j
  | W + 1, pres, bit, hMono, j => by
    have hMonoTail : IsMonotonePrefix W (fun i => pres i.succ) :=
      fun a b hab hb => hMono a.succ b.succ (Nat.succ_le_succ hab) hb
    cases j using Fin.cases with
    | zero =>
      unfold decodeWitness
      by_cases hp0 : pres 0 = true
      · simp [hp0]
      · have hp0f : pres 0 = false := Bool.eq_false_iff.mpr hp0
        simp [hp0f]
    | succ j' =>
      unfold decodeWitness
      by_cases hp0 : pres 0 = true
      · simp only [hp0, ↓reduceIte, List.length_cons]
        rcases decodeWitness_spec_of_mono W (fun i => pres i.succ) (fun i => bit i.succ)
            hMonoTail j' with ⟨hTrue, hFalse⟩
        refine ⟨fun hpj => ?_, fun hpj hlt => hFalse hpj (Nat.lt_of_succ_lt_succ hlt)⟩
        rcases hTrue hpj with ⟨hlt, hEq⟩
        exact ⟨Nat.succ_lt_succ hlt, hEq⟩
      · have hp0f : pres 0 = false := Bool.eq_false_iff.mpr hp0
        refine ⟨fun hpj => False.elim (hp0 (hMono 0 j'.succ (Nat.zero_le _) hpj)), fun _ => ?_⟩
        simp [hp0f]

/-- If `pres` is monotone and the final slot `W - 1` is present (whenever `0 < W`), then
`decodeWitness` has length exactly `W`. -/
theorem decodeWitness_length_eq_of_last :
    ∀ (W : ℕ) (pres bit : Fin W → Bool), IsMonotonePrefix W pres →
      (∀ hW : 0 < W, pres ⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩ = true) →
      (decodeWitness W pres bit).length = W
  | 0, _, _, _, _ => rfl
  | W + 1, pres, bit, hMono, hLast => by
    have hLast' : pres ⟨W, Nat.lt_succ_self W⟩ = true := hLast (Nat.zero_lt_succ W)
    have h0 : pres 0 = true := hMono 0 ⟨W, Nat.lt_succ_self W⟩ (Nat.zero_le W) hLast'
    have hMonoTail : IsMonotonePrefix W (fun i => pres i.succ) :=
      fun a b hab hb => hMono a.succ b.succ (Nat.succ_le_succ hab) hb
    have hLastTail :
        ∀ hW : 0 < W, pres (⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩ : Fin W).succ = true :=
      fun hW => by
        have hEq : (⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩ : Fin W).succ = ⟨W, Nat.lt_succ_self W⟩ :=
          Fin.ext (by simp; omega)
        rwa [hEq]
    simp only [decodeWitness, h0, ↓reduceIte, List.length_cons,
      decodeWitness_length_eq_of_last W _ _ hMonoTail hLastTail]

/-- Encoding a bitstring `w` of length `≤ W` as presence flags and bits recovers `w`. -/
theorem decodeWitness_of_list :
    ∀ (W : ℕ) (w : List Bool), w.length ≤ W →
      decodeWitness W (fun j => decide (j.val < w.length)) (fun j => w.getD j.val false) = w
  | 0, w, hw => by
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | W + 1, [], _ => by simp [decodeWitness]
  | W + 1, b :: ws, hw => by
    unfold decodeWitness
    simp only [Fin.val_zero, List.length_cons, Nat.zero_lt_succ, decide_true, ↓reduceIte,
      List.getD_cons_zero]
    congr 1
    have hSub : (fun j : Fin W => decide (j.succ.val < ws.length + 1)) =
        (fun j : Fin W => decide (j.val < ws.length)) := by
      funext j; simp
    have hBit : (fun j : Fin W => (b :: ws).getD j.succ.val false) =
        (fun j : Fin W => ws.getD j.val false) := by
      funext j; simp [List.getD]
    rw [hSub, hBit]
    simp only [List.length_cons] at hw
    exact decodeWitness_of_list W ws (by omega)

/-! ## 5. Machine-Level Cook–Levin Tableau CNF and Exact Soundness & Completeness -/

/-- Propositional variables of the Cook–Levin computation tableau of `tm : FinTM2`. -/
abbrev TMTableauVar (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ) : Type :=
  TableauVar tm.K (MicroCtrl tm) (fun k => Option (ReachSym tm outEquiv k)) W U H

/-- Per-machine stack count `|tm.K|`. -/
noncomputable def tmStackCard (tm : FinTM2) : ℕ :=
  let _ := tm.kFin
  Fintype.card tm.K

/-- Fixed per-machine stack equivalence `tm.K ≃ Fin (tmStackCard tm)`. -/
noncomputable def tmStackFinEquiv (tm : FinTM2) : tm.K ≃ Fin (tmStackCard tm) :=
  let _ := tm.kFin
  Fintype.equivFin tm.K

/-- Fixed per-machine stack enumeration `List tm.K`. -/
noncomputable def tmStackList (tm : FinTM2) : List tm.K :=
  enumFromFinEquiv (tmStackFinEquiv tm)

/-- Per-machine micro-control cardinality `|MicroCtrl tm|`. -/
noncomputable def tmCtrlCard (tm : FinTM2) : ℕ :=
  Fintype.card (MicroCtrl tm)

/-- Fixed per-machine micro-control equivalence `MicroCtrl tm ≃ Fin (tmCtrlCard tm)`. -/
noncomputable def tmCtrlFinEquiv (tm : FinTM2) : MicroCtrl tm ≃ Fin (tmCtrlCard tm) :=
  Fintype.equivFin (MicroCtrl tm)

/-- Fixed per-machine micro-control enumeration `List (MicroCtrl tm)`. -/
noncomputable def tmCtrlList (tm : FinTM2) : List (MicroCtrl tm) :=
  enumFromFinEquiv (tmCtrlFinEquiv tm)

/-- Per-machine reachable-cell alphabet cardinality `|Option (ReachSym tm outEquiv k)|`. -/
noncomputable def tmSymCardK (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) : ℕ :=
  Fintype.card (Option (ReachSym tm outEquiv k))

/-- Fixed per-machine symbol equivalence `Option (ReachSym tm outEquiv k) ≃ Fin (tmSymCardK …)`. -/
noncomputable def tmSymFinEquivK (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    Option (ReachSym tm outEquiv k) ≃ Fin (tmSymCardK tm outEquiv k) :=
  Fintype.equivFin (Option (ReachSym tm outEquiv k))

/-- Fixed per-machine symbol enumeration for stack `k`. -/
noncomputable def tmSymList (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    List (Option (ReachSym tm outEquiv k)) :=
  enumFromFinEquiv (tmSymFinEquivK tm outEquiv k)

/-- Indexed symbol-cardinality table `Fin (tmStackCard tm) → ℕ`. -/
noncomputable abbrev tmSymCard (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (ik : Fin (tmStackCard tm)) : ℕ :=
  tmSymCardK tm outEquiv ((tmStackFinEquiv tm).symm ik)

/-- Fixed per-machine symbol equivalence typed over
`tmSymCard tm outEquiv (tmStackFinEquiv tm k)`. -/
noncomputable def tmSymFinEquiv (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    Option (ReachSym tm outEquiv k) ≃ Fin (tmSymCard tm outEquiv (tmStackFinEquiv tm k)) :=
  (tmSymFinEquivK tm outEquiv k).trans
    { toFun := Fin.cast (congrArg (tmSymCardK tm outEquiv)
        ((tmStackFinEquiv tm).symm_apply_apply k).symm)
      invFun := Fin.cast (congrArg (tmSymCardK tm outEquiv)
        ((tmStackFinEquiv tm).symm_apply_apply k))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp]
private theorem tmSymFinEquiv_val (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K)
    (s : Option (ReachSym tm outEquiv k)) :
    (tmSymFinEquiv tm outEquiv k s).val = (tmSymFinEquivK tm outEquiv k s).val := rfl

@[simp]
private theorem mem_tmStackList (tm : FinTM2) (k : tm.K) : k ∈ tmStackList tm :=
  mem_enumFromFinEquiv _ k

@[simp]
private theorem length_tmStackList (tm : FinTM2) : (tmStackList tm).length = tmStackCard tm :=
  length_enumFromFinEquiv _

@[simp]
private theorem mem_tmCtrlList (tm : FinTM2) (q : MicroCtrl tm) : q ∈ tmCtrlList tm :=
  mem_enumFromFinEquiv _ q

@[simp]
private theorem length_tmCtrlList (tm : FinTM2) : (tmCtrlList tm).length = tmCtrlCard tm :=
  length_enumFromFinEquiv _

@[simp]
private theorem mem_tmSymList (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K)
    (s : Option (ReachSym tm outEquiv k)) : s ∈ tmSymList tm outEquiv k :=
  mem_enumFromFinEquiv _ s

@[simp]
private theorem length_tmSymList (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    (tmSymList tm outEquiv k).length = tmSymCardK tm outEquiv k :=
  length_enumFromFinEquiv _

private theorem ctrlAt_injective {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {W U H : ℕ}
    (t : Fin (U + 1)) :
    Function.Injective
      (TableauVar.ctrlAt t : MicroCtrl tm → TMTableauVar tm outEquiv W U H) := by
  intro a b h; cases h; rfl

private theorem cellAt_injective {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {W U H : ℕ}
    (t : Fin (U + 1)) (k : tm.K) (idx : Fin (H + 1)) :
    Function.Injective
      (fun s : Option (ReachSym tm outEquiv k) =>
        (TableauVar.cellAt t k idx s : TMTableauVar tm outEquiv W U H)) := by
  intro a b h; cases h; rfl

/-- Clauses enforcing that witness presence flags form a monotone prefix (and, when
`exactLen = true` and `0 < W`, that all `W` witness bits are present). -/
def witPrefixCNF (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (exactLen : Bool) (W U H : ℕ) :
    CNF (TMTableauVar tm outEquiv W U H) :=
  (((List.finRange W).filter (fun j => decide (j.val + 1 < W))).map fun j =>
    if h : j.val + 1 < W then
      Clause.imp [.witPresent ⟨j.val + 1, h⟩] (.witPresent j)
    else
      [(.witPresent j, true)]) ++
  if exactLen then
    if hW : 0 < W then [[(.witPresent ⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩, true)]] else []
  else []

/-- Exact semantics of `witPrefixCNF`. -/
theorem eval_witPrefixCNF_iff (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (exactLen : Bool)
    (W U H : ℕ) (β : TMTableauVar tm outEquiv W U H → Bool) :
    (witPrefixCNF tm outEquiv exactLen W U H).eval β = true ↔
      IsMonotonePrefix W (fun j => β (.witPresent j)) ∧
        (exactLen = true →
          ∀ hW : 0 < W, β (.witPresent ⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩) = true) := by
  unfold witPrefixCNF
  rw [CNF.eval_append, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · rw [CNF.eval_eq_true_iff]
    constructor
    · intro hAdj a b hab hb
      have hStep : ∀ d m : ℕ, (hm : m + d < W) →
          β (.witPresent ⟨m + d, hm⟩) = true → β (.witPresent ⟨m, by omega⟩) = true := by
        intro d
        induction d with
        | zero => intro m hm h; exact h
        | succ d ih =>
          intro m hm h
          have h1 : m + d + 1 < W := by omega
          let j0 : Fin W := ⟨m + d, by omega⟩
          have hj0Mem : j0 ∈ (List.finRange W).filter (fun j => decide (j.val + 1 < W)) := by
            simp [j0, h1]
          have hClause := hAdj _ (List.mem_map_of_mem hj0Mem)
          dsimp only [j0] at hClause
          rw [dite_eq_left h1, Clause.eval_imp] at hClause
          have hArg : β (.witPresent ⟨m + d + 1, h1⟩) = true := by
            have hEq : (⟨m + d + 1, h1⟩ : Fin W) = ⟨m + (d + 1), hm⟩ :=
              Fin.ext (Nat.add_assoc m d 1)
            rwa [hEq]
          exact ih m (by omega) (hClause (by simp [hArg]))
      have hDiff : a.val + (b.val - a.val) = b.val := by omega
      have hb' : β (.witPresent ⟨a.val + (b.val - a.val), by omega⟩) = true := by
        have hFinEq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin W) = b := Fin.ext hDiff
        rwa [hFinEq]
      exact hStep (b.val - a.val) a.val (by omega) hb'
    · intro hMono C hCMem
      rcases List.mem_map.mp hCMem with ⟨j, hjMem, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hjMem
      rw [dite_eq_left hjMem, Clause.eval_imp]
      intro hAll
      exact hMono j ⟨j.val + 1, hjMem⟩ (Nat.le_succ _) (hAll _ (List.mem_singleton_self _))
  · cases exactLen
    · simp
    · by_cases hW : 0 < W <;> simp [hW]

/-- One-hot clauses (`CNF.exactlyOne`) enforcing that every time step has a unique micro-control
state and every `(t, k, idx)` cell holds a unique symbol. -/
noncomputable def oneHotTableauCNF (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ) :
    CNF (TMTableauVar tm outEquiv W U H) :=
  let _ := Classical.decEq (TMTableauVar tm outEquiv W U H)
  let ctrlOH := (List.finRange (U + 1)).flatMap fun t =>
    CNF.exactlyOne ((tmCtrlList tm).map (TableauVar.ctrlAt t))
  let cellOH := (List.finRange (U + 1)).flatMap fun t =>
    (tmStackList tm).flatMap fun k =>
      (List.finRange (H + 1)).flatMap fun idx =>
        CNF.exactlyOne ((tmSymList tm outEquiv k).map fun s =>
          (TableauVar.cellAt t k idx s : TMTableauVar tm outEquiv W U H))
  ctrlOH ++ cellOH

/-- Initial-row (`t = 0`) clauses fixing the initial micro-control state, the fixed input prefix
`u` followed by the witness cells on stack `k₀`, and empty contents on all stacks `k ≠ k₀`. -/
noncomputable def initRowCNF (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ) (u : List Bool) :
    CNF (TMTableauVar tm outEquiv W U H) :=
  let _ := tm.kDecidableEq
  let inSym (b : Bool) : Option (ReachSym tm outEquiv tm.k₀) :=
    some ⟨inEquiv.symm b, mem_reachableSyms_k0 tm outEquiv (inEquiv.symm b)⟩
  let initCtrlClause : CNF (TMTableauVar tm outEquiv W U H) :=
    [[(.ctrlAt 0 (.running ⟨tm.m tm.main, tm_m_mem_allSubStmts tm tm.main⟩ tm.initialState), true)]]
  let k0Clauses : CNF (TMTableauVar tm outEquiv W U H) :=
    (List.finRange (H + 1)).flatMap fun idx =>
      if hx : idx.val < u.length then
        [[(.cellAt 0 tm.k₀ idx (inSym u[idx.val]), true)]]
      else if hw : idx.val - u.length < W then
        let j : Fin W := ⟨idx.val - u.length, hw⟩
        [ [(.witPresent j, true), (.cellAt 0 tm.k₀ idx none, true)],
          [(.witPresent j, false), (.witBit j, true), (.cellAt 0 tm.k₀ idx (inSym false), true)],
          [(.witPresent j, false), (.witBit j, false), (.cellAt 0 tm.k₀ idx (inSym true), true)] ]
      else
        [[(.cellAt 0 tm.k₀ idx none, true)]]
  let otherStackClauses : CNF (TMTableauVar tm outEquiv W U H) :=
    ((tmStackList tm).filter (fun k : tm.K => decide (k ≠ tm.k₀))).flatMap fun k =>
      (List.finRange (H + 1)).map fun idx => [(.cellAt 0 k idx none, true)]
  initCtrlClause ++ k0Clauses ++ otherStackClauses

/-- Local window transition clauses from row `t = step.castSucc` to row `t' = step.succ`. Every
clause has width at most `3`. -/
noncomputable def stepTransitionCNF (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (W U H : ℕ) (step : Fin U) : CNF (TMTableauVar tm outEquiv W U H) :=
  let t : Fin (U + 1) := step.castSucc
  let t' : Fin (U + 1) := step.succ
  let ctrlTrans := (tmCtrlList tm).flatMap fun ctrl =>
    let rk := ctrlReadStack tm ctrl
    (tmSymList tm outEquiv rk).map fun top =>
      Clause.imp [.ctrlAt t ctrl, .cellAt t rk ⟨0, Nat.zero_lt_succ H⟩ top]
        (.ctrlAt t' (nextMicroCtrl tm outEquiv ctrl top))
  let cellTrans := (tmCtrlList tm).flatMap fun ctrl =>
    (tmStackList tm).flatMap fun k' =>
      (List.finRange (H + 1)).flatMap fun idx =>
        match ctrlCellRule tm outEquiv ctrl k' with
        | .push topSym =>
          if _ : idx.val = 0 then
            [Clause.imp [.ctrlAt t ctrl] (.cellAt t' k' idx topSym)]
          else
            (tmSymList tm outEquiv k').map fun sym =>
              Clause.imp [.ctrlAt t ctrl, .cellAt t k' ⟨idx.val - 1, by omega⟩ sym]
                (.cellAt t' k' idx sym)
        | .pop botSym =>
          if hlt : idx.val + 1 < H + 1 then
            (tmSymList tm outEquiv k').map fun sym =>
              Clause.imp [.ctrlAt t ctrl, .cellAt t k' ⟨idx.val + 1, hlt⟩ sym]
                (.cellAt t' k' idx sym)
          else
            [Clause.imp [.ctrlAt t ctrl] (.cellAt t' k' idx botSym)]
        | .keep =>
          (tmSymList tm outEquiv k').map fun sym =>
            Clause.imp [.ctrlAt t ctrl, .cellAt t k' idx sym] (.cellAt t' k' idx sym)
  ctrlTrans ++ cellTrans

/-- Accepting final-row (`t = U`) unit clauses requiring a halted state with `true` on top of
output stack `k₁`. -/
noncomputable def acceptRowCNF (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ) :
    CNF (TMTableauVar tm outEquiv W U H) :=
  let uLast : Fin (U + 1) := Fin.last U
  let trueSym : Option (ReachSym tm outEquiv tm.k₁) :=
    some ⟨outEquiv.symm true, mem_reachableSyms_out tm outEquiv true⟩
  [ [(.ctrlAt uLast (.halted tm.initialState), true)],
    [(.cellAt uLast tm.k₁ ⟨0, Nat.zero_lt_succ H⟩ trueSym, true)] ]

/-- Full typed Cook–Levin computation-tableau CNF for `tm` on input prefix `u` with witness budget
`W`, micro-step horizon `U`, stack height `H`, and witness length mode `exactLen`. -/
noncomputable def tableauCNF (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (exactLen : Bool) (W U H : ℕ) (u : List Bool) :
    CNF (TMTableauVar tm outEquiv W U H) :=
  witPrefixCNF tm outEquiv exactLen W U H ++
    oneHotTableauCNF tm outEquiv W U H ++
    initRowCNF tm inEquiv outEquiv W U H u ++
    (List.finRange U).flatMap (stepTransitionCNF tm outEquiv W U H) ++
    acceptRowCNF tm outEquiv W U H

/-- One-hot validity predicate for an assignment `β` to `TMTableauVar`. -/
def OneHotValid {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {W U H : ℕ}
    (β : TMTableauVar tm outEquiv W U H → Bool) : Prop :=
  (∀ t : Fin (U + 1), ∃! q : MicroCtrl tm, β (.ctrlAt t q) = true) ∧
  (∀ (t : Fin (U + 1)) (k : tm.K) (idx : Fin (H + 1)),
    ∃! sym : Option (ReachSym tm outEquiv k), β (.cellAt t k idx sym) = true)

private theorem eval_exactlyOne_map_iff_existsUnique {α V : Type} [DecidableEq V]
    {l : List α} (hMem : ∀ a : α, a ∈ l) {f : α → V} (hf : Function.Injective f) (β : V → Bool) :
    (CNF.exactlyOne (l.map f)).eval β = true ↔ ∃! a : α, β (f a) = true := by
  rw [CNF.eval_exactlyOne]
  constructor
  · rintro ⟨⟨v, hv, hβv⟩, hAtMost⟩
    rcases List.mem_map.mp hv with ⟨a, -, rfl⟩
    refine ⟨a, hβv, fun b hβb => hf (hAtMost (f b) (List.mem_map_of_mem (hMem b))
      (f a) (List.mem_map_of_mem (hMem a)) hβb hβv)⟩
  · rintro ⟨a, hβa, hUniq⟩
    refine ⟨⟨f a, List.mem_map_of_mem (hMem a), hβa⟩, ?_⟩
    intro v hv w hw hβv hβw
    rcases List.mem_map.mp hv with ⟨a₁, -, rfl⟩
    rcases List.mem_map.mp hw with ⟨a₂, -, rfl⟩
    rw [hUniq a₁ hβv, hUniq a₂ hβw]

private theorem eval_oneHotTableauCNF_iff (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (W U H : ℕ) (β : TMTableauVar tm outEquiv W U H → Bool) :
    (oneHotTableauCNF tm outEquiv W U H).eval β = true ↔ OneHotValid β := by
  let _ := Classical.decEq (TMTableauVar tm outEquiv W U H)
  unfold oneHotTableauCNF OneHotValid
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    List.mem_finRange, mem_tmStackList, forall_true_left]
  refine and_congr (forall_congr' fun t => ?_)
    (forall_congr' fun t => forall_congr' fun k => forall_congr' fun idx => ?_)
  · exact eval_exactlyOne_map_iff_existsUnique (mem_tmCtrlList tm) (ctrlAt_injective t) β
  · exact eval_exactlyOne_map_iff_existsUnique (mem_tmSymList tm outEquiv k)
      (cellAt_injective t k idx) β

/-- Extract the unique `MicroCfg` at row `t` from a `OneHotValid` assignment `β`. -/
noncomputable def decodeTableauRow {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {W U H : ℕ}
    (β : TMTableauVar tm outEquiv W U H → Bool) (hOH : OneHotValid β)
    (t : Fin (U + 1)) : MicroCfg tm outEquiv H where
  ctrl := Classical.choose (hOH.1 t).exists
  cell := fun k idx => Classical.choose (hOH.2 t k idx).exists

private theorem decodeTableauRow_ctrl_iff {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {W U H : ℕ}
    {β : TMTableauVar tm outEquiv W U H → Bool} (hOH : OneHotValid β)
    (t : Fin (U + 1)) (q : MicroCtrl tm) :
    β (.ctrlAt t q) = true ↔ q = (decodeTableauRow β hOH t).ctrl := by
  unfold decodeTableauRow
  dsimp only
  have hSpec := Classical.choose_spec (hOH.1 t).exists
  exact ⟨fun hq => (hOH.1 t).unique hq hSpec, fun h => h ▸ hSpec⟩

private theorem decodeTableauRow_cell_iff {tm : FinTM2} {outEquiv : tm.Γ tm.k₁ ≃ Bool} {W U H : ℕ}
    {β : TMTableauVar tm outEquiv W U H → Bool} (hOH : OneHotValid β)
    (t : Fin (U + 1)) (k : tm.K) (idx : Fin (H + 1))
    (sym : Option (ReachSym tm outEquiv k)) :
    β (.cellAt t k idx sym) = true ↔ sym = (decodeTableauRow β hOH t).cell k idx := by
  unfold decodeTableauRow
  dsimp only
  have hSpec := Classical.choose_spec (hOH.2 t k idx).exists
  exact ⟨fun hs => (hOH.2 t k idx).unique hs hSpec, fun h => h ▸ hSpec⟩

/-- **Exact step-clause soundness and completeness:** under `OneHotValid β`,
`stepTransitionCNF step` evaluates to `true` iff row `step + 1` equals `microStep` of row `step`. -/
theorem eval_stepTransitionCNF_iff (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (W U H : ℕ) {β : TMTableauVar tm outEquiv W U H → Bool} (hOH : OneHotValid β)
    (step : Fin U) :
    (stepTransitionCNF tm outEquiv W U H step).eval β = true ↔
      decodeTableauRow β hOH step.succ =
        microStep tm outEquiv H (decodeTableauRow β hOH step.castSucc) := by
  unfold stepTransitionCNF
  simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    mem_tmCtrlList, mem_tmStackList, List.mem_finRange, forall_true_left]
  set c := decodeTableauRow β hOH step.castSucc
  set c' := decodeTableauRow β hOH step.succ
  constructor
  · rintro ⟨hCtrlAll, hCellAll⟩
    refine MicroCfg.ext ?_ fun k' idx => ?_
    · have hC := (CNF.eval_map_eq_true_iff β _ _).mp (hCtrlAll c.ctrl)
      let rk := ctrlReadStack tm c.ctrl
      let top := c.cell rk ⟨0, Nat.zero_lt_succ H⟩
      have hImp := (Clause.eval_imp β _ _).mp (hC top (mem_tmSymList tm outEquiv rk top))
      have h1 : β (.ctrlAt step.castSucc c.ctrl) = true :=
        (decodeTableauRow_ctrl_iff hOH step.castSucc c.ctrl).mpr rfl
      have h2 : β (.cellAt step.castSucc rk ⟨0, Nat.zero_lt_succ H⟩ top) = true :=
        (decodeTableauRow_cell_iff hOH step.castSucc rk ⟨0, Nat.zero_lt_succ H⟩ top).mpr rfl
      have h3 : β (.ctrlAt step.succ (nextMicroCtrl tm outEquiv c.ctrl top)) = true :=
        hImp (fun _ hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption)
      exact ((decodeTableauRow_ctrl_iff hOH step.succ _).mp h3).symm
    · have hCell := hCellAll c.ctrl k' idx
      have h1 : β (.ctrlAt step.castSucc c.ctrl) = true :=
        (decodeTableauRow_ctrl_iff hOH step.castSucc c.ctrl).mpr rfl
      simp only [microStep, applyCellRule]
      cases hRule : ctrlCellRule tm outEquiv c.ctrl k' with
      | push topSym =>
        rw [hRule] at hCell
        dsimp only at hCell ⊢
        by_cases h0 : idx.val = 0
        · rw [dite_eq_left h0] at hCell ⊢
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
            List.mem_singleton, forall_eq] at hCell
          exact ((decodeTableauRow_cell_iff hOH step.succ k' idx topSym).mp (hCell h1)).symm
        · rw [dite_eq_right h0] at hCell ⊢
          let sym := c.cell k' ⟨idx.val - 1, by omega⟩
          have hImp := (Clause.eval_imp β _ _).mp
            ((CNF.eval_map_eq_true_iff β _ _).mp hCell sym (mem_tmSymList tm outEquiv k' sym))
          have h2 : β (.cellAt step.castSucc k' ⟨idx.val - 1, by omega⟩ sym) = true :=
            (decodeTableauRow_cell_iff hOH step.castSucc k' _ sym).mpr rfl
          have h3 : β (.cellAt step.succ k' idx sym) = true :=
            hImp (fun _ hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> assumption)
          exact ((decodeTableauRow_cell_iff hOH step.succ k' idx sym).mp h3).symm
      | pop botSym =>
        rw [hRule] at hCell
        dsimp only at hCell ⊢
        by_cases hlt : idx.val + 1 < H + 1
        · rw [dite_eq_left hlt] at hCell ⊢
          let sym := c.cell k' ⟨idx.val + 1, hlt⟩
          have hImp := (Clause.eval_imp β _ _).mp
            ((CNF.eval_map_eq_true_iff β _ _).mp hCell sym (mem_tmSymList tm outEquiv k' sym))
          have h2 : β (.cellAt step.castSucc k' ⟨idx.val + 1, hlt⟩ sym) = true :=
            (decodeTableauRow_cell_iff hOH step.castSucc k' _ sym).mpr rfl
          have h3 : β (.cellAt step.succ k' idx sym) = true :=
            hImp (fun _ hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> assumption)
          exact ((decodeTableauRow_cell_iff hOH step.succ k' idx sym).mp h3).symm
        · rw [dite_eq_right hlt] at hCell ⊢
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
            List.mem_singleton, forall_eq] at hCell
          exact ((decodeTableauRow_cell_iff hOH step.succ k' idx botSym).mp (hCell h1)).symm
      | keep =>
        rw [hRule] at hCell
        dsimp only at hCell ⊢
        let sym := c.cell k' idx
        have hImp := (Clause.eval_imp β _ _).mp
          ((CNF.eval_map_eq_true_iff β _ _).mp hCell sym (mem_tmSymList tm outEquiv k' sym))
        have h2 : β (.cellAt step.castSucc k' idx sym) = true :=
          (decodeTableauRow_cell_iff hOH step.castSucc k' idx sym).mpr rfl
        have h3 : β (.cellAt step.succ k' idx sym) = true :=
          hImp (fun _ hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> assumption)
        exact ((decodeTableauRow_cell_iff hOH step.succ k' idx sym).mp h3).symm
  · intro hStepEq
    have hCtrlEq : c'.ctrl = (microStep tm outEquiv H c).ctrl := congrArg MicroCfg.ctrl hStepEq
    have hCellEq : ∀ k' idx, c'.cell k' idx = (microStep tm outEquiv H c).cell k' idx :=
      fun k' idx => congrFun (congrFun (congrArg MicroCfg.cell hStepEq) k') idx
    refine ⟨?_, ?_⟩
    · intro ctrl
      rw [CNF.eval_map_eq_true_iff]
      intro top _
      rw [Clause.eval_imp]
      intro hAll
      have hcEq : ctrl = c.ctrl :=
        (decodeTableauRow_ctrl_iff hOH step.castSucc ctrl).mp (hAll _ (by simp))
      subst hcEq
      have htEq : top = c.cell (ctrlReadStack tm c.ctrl) ⟨0, Nat.zero_lt_succ H⟩ :=
        (decodeTableauRow_cell_iff hOH step.castSucc _ _ top).mp (hAll _ (by simp))
      subst htEq
      rw [decodeTableauRow_ctrl_iff hOH step.succ]
      exact hCtrlEq.symm
    · intro ctrl k' idx
      cases hRule : ctrlCellRule tm outEquiv ctrl k' with
      | push topSym =>
        dsimp only
        by_cases h0 : idx.val = 0
        · rw [dite_eq_left h0]
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
            List.mem_singleton, forall_eq]
          intro hCtrl
          have hcEq : ctrl = c.ctrl := (decodeTableauRow_ctrl_iff hOH step.castSucc ctrl).mp hCtrl
          subst hcEq
          rw [decodeTableauRow_cell_iff hOH step.succ, hCellEq k' idx]
          simp only [microStep, applyCellRule, hRule, dite_eq_left h0]
        · rw [dite_eq_right h0, CNF.eval_map_eq_true_iff]
          intro sym _
          rw [Clause.eval_imp]
          intro hAll
          have hcEq : ctrl = c.ctrl :=
            (decodeTableauRow_ctrl_iff hOH step.castSucc ctrl).mp (hAll _ (by simp))
          subst hcEq
          have hsEq : sym = c.cell k' ⟨idx.val - 1, by omega⟩ :=
            (decodeTableauRow_cell_iff hOH step.castSucc k' _ sym).mp (hAll _ (by simp))
          subst hsEq
          rw [decodeTableauRow_cell_iff hOH step.succ, hCellEq k' idx]
          simp only [microStep, applyCellRule, hRule, dite_eq_right h0]
      | pop botSym =>
        dsimp only
        by_cases hlt : idx.val + 1 < H + 1
        · rw [dite_eq_left hlt, CNF.eval_map_eq_true_iff]
          intro sym _
          rw [Clause.eval_imp]
          intro hAll
          have hcEq : ctrl = c.ctrl :=
            (decodeTableauRow_ctrl_iff hOH step.castSucc ctrl).mp (hAll _ (by simp))
          subst hcEq
          have hsEq : sym = c.cell k' ⟨idx.val + 1, hlt⟩ :=
            (decodeTableauRow_cell_iff hOH step.castSucc k' _ sym).mp (hAll _ (by simp))
          subst hsEq
          rw [decodeTableauRow_cell_iff hOH step.succ, hCellEq k' idx]
          simp only [microStep, applyCellRule, hRule, dite_eq_left hlt]
        · rw [dite_eq_right hlt]
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_imp,
            List.mem_singleton, forall_eq]
          intro hCtrl
          have hcEq : ctrl = c.ctrl := (decodeTableauRow_ctrl_iff hOH step.castSucc ctrl).mp hCtrl
          subst hcEq
          rw [decodeTableauRow_cell_iff hOH step.succ, hCellEq k' idx]
          simp only [microStep, applyCellRule, hRule, dite_eq_right hlt]
      | keep =>
        dsimp only
        rw [CNF.eval_map_eq_true_iff]
        intro sym _
        rw [Clause.eval_imp]
        intro hAll
        have hcEq : ctrl = c.ctrl :=
          (decodeTableauRow_ctrl_iff hOH step.castSucc ctrl).mp (hAll _ (by simp))
        subst hcEq
        have hsEq : sym = c.cell k' idx :=
          (decodeTableauRow_cell_iff hOH step.castSucc k' idx sym).mp (hAll _ (by simp))
        subst hsEq
        rw [decodeTableauRow_cell_iff hOH step.succ, hCellEq k' idx]
        simp only [microStep, applyCellRule, hRule]

/-- Initial `TM2.Cfg` for `tm` started on `u ++ w` mapped through `inEquiv.symm`. -/
def wordInitCfg (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool) (u w : List Bool) : tm.Cfg :=
  initList tm ((u ++ w).map inEquiv.symm)

/-- `wordInitCfg` always has valid reachable stack symbols. -/
theorem stackValid_wordInitCfg (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (u w : List Bool) :
    StackValid tm outEquiv (wordInitCfg tm inEquiv u w).stk :=
  stackValid_initList tm outEquiv _

private theorem decodeTableauRow_zero_eq_of_initRowCNF (tm : FinTM2)
    (inEquiv : tm.Γ tm.k₀ ≃ Bool) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    {W U H : ℕ} {u : List Bool} {β : TMTableauVar tm outEquiv W U H → Bool}
    (hOH : OneHotValid β)
    (hMono : IsMonotonePrefix W (fun j => β (.witPresent j)))
    (hInit : (initRowCNF tm inEquiv outEquiv W U H u).eval β = true) :
    let w := decodeWitness W (fun j => β (.witPresent j)) (fun j => β (.witBit j))
    decodeTableauRow β hOH 0 =
      embedTM2Cfg tm outEquiv H (wordInitCfg tm inEquiv u w)
        (stackValid_wordInitCfg tm inEquiv outEquiv u w) := by
  let _ := tm.kDecidableEq
  set w := decodeWitness W (fun j => β (.witPresent j)) (fun j => β (.witBit j))
  unfold initRowCNF at hInit
  simp only [CNF.eval_append, Bool.and_eq_true] at hInit
  rcases hInit with ⟨⟨hInitCtrl, hK0⟩, hOther⟩
  simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Literal.eval_eq_true_iff] at hInitCtrl
  rw [CNF.eval_flatMap_eq_true_iff] at hK0 hOther
  refine MicroCfg.ext ?_ fun k idx => ?_
  · exact ((decodeTableauRow_ctrl_iff hOH 0 _).mp hInitCtrl).symm
  · by_cases hk : k = tm.k₀
    · subst hk
      have hIdxClause := hK0 idx (List.mem_finRange idx)
      have hInpEq : (wordInitCfg tm inEquiv u w).stk tm.k₀ =
          u.map inEquiv.symm ++ w.map inEquiv.symm := by
        simp [wordInitCfg, initList, List.map_append]
      unfold embedTM2Cfg embedStacksToCells
      dsimp only
      by_cases hx : idx.val < u.length
      · rw [dite_eq_left hx] at hIdxClause
        simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
          Bool.or_false, Literal.eval_eq_true_iff] at hIdxClause
        rw [← (decodeTableauRow_cell_iff hOH 0 tm.k₀ idx _).mp hIdxClause]
        have hLtInp : idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length := by
          rw [hInpEq]; simp; omega
        rw [dite_eq_left hLtInp]
        refine congrArg some (Subtype.ext ?_)
        have hGet : ((wordInitCfg tm inEquiv u w).stk tm.k₀)[idx.val] =
            inEquiv.symm u[idx.val] := by
          simp only [hInpEq]
          rw [List.getElem_append_left (by simp [hx]), List.getElem_map]
        exact hGet.symm
      · rw [dite_eq_right hx] at hIdxClause
        by_cases hw : idx.val - u.length < W
        · rw [dite_eq_left hw] at hIdxClause
          set j : Fin W := ⟨idx.val - u.length, hw⟩
          rcases decodeWitness_spec_of_mono W _ _ hMono j with ⟨hPresTrue, hPresFalse⟩
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hIdxClause
          rcases hIdxClause with ⟨hC1, hC2, hC3⟩
          cases hPj : β (.witPresent j)
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              hPj, Bool.false_or, beq_true] at hC1
            rw [← (decodeTableauRow_cell_iff hOH 0 tm.k₀ idx none).mp hC1]
            have hNotJW : ¬(j.val < w.length) := hPresFalse hPj
            have hNotLtInp : ¬(idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length) := by
              rw [hInpEq]; simp only [List.length_append, List.length_map]
              have hjVal : j.val = idx.val - u.length := rfl
              omega
            rw [dite_eq_right hNotLtInp]
          · rcases hPresTrue hPj with ⟨hltW, hWjEq⟩
            change j.val < w.length at hltW
            change w[j.val]'hltW = β (.witBit j) at hWjEq
            have hLtInp : idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length := by
              rw [hInpEq]; simp only [List.length_append, List.length_map]
              have hjVal : j.val = idx.val - u.length := rfl
              omega
            rw [dite_eq_left hLtInp]
            have hGet : ((wordInitCfg tm inEquiv u w).stk tm.k₀)[idx.val] =
                inEquiv.symm (β (.witBit j)) := by
              simp only [hInpEq]
              rw [List.getElem_append_right (by simp; omega), List.getElem_map]
              have hSub : idx.val - (u.map inEquiv.symm).length = j.val := by simp [j]
              simp only [hSub, hWjEq]
            cases hBj : β (.witBit j)
            · have hC2' : β (.cellAt 0 tm.k₀ idx
                  (some ⟨inEquiv.symm false, mem_reachableSyms_k0 tm outEquiv _⟩)) = true := by
                simpa [Clause.eval, Literal.eval, hPj, hBj] using hC2
              rw [← (decodeTableauRow_cell_iff hOH 0 tm.k₀ idx _).mp hC2']
              exact congrArg some (Subtype.ext (hGet.trans (by rw [hBj])).symm)
            · have hC3' : β (.cellAt 0 tm.k₀ idx
                  (some ⟨inEquiv.symm true, mem_reachableSyms_k0 tm outEquiv _⟩)) = true := by
                simpa [Clause.eval, Literal.eval, hPj, hBj] using hC3
              rw [← (decodeTableauRow_cell_iff hOH 0 tm.k₀ idx _).mp hC3']
              exact congrArg some (Subtype.ext (hGet.trans (by rw [hBj])).symm)
        · rw [dite_eq_right hw] at hIdxClause
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
            Bool.or_false, Literal.eval_eq_true_iff] at hIdxClause
          rw [← (decodeTableauRow_cell_iff hOH 0 tm.k₀ idx none).mp hIdxClause]
          have hwLen : w.length ≤ W := decodeWitness_length_le W _ _
          have hNotLtInp : ¬(idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length) := by
            rw [hInpEq]; simp only [List.length_append, List.length_map]
            omega
          rw [dite_eq_right hNotLtInp]
    · have hMemK : k ∈ (tmStackList tm).filter (fun k' : tm.K => decide (k' ≠ tm.k₀)) := by
        simp [hk]
      have hKClauses :=
        (CNF.eval_map_eq_true_iff β _ _).mp (hOther k hMemK) idx (List.mem_finRange _)
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Literal.eval_eq_true_iff] at hKClauses
      rw [← (decodeTableauRow_cell_iff hOH 0 k idx none).mp hKClauses]
      unfold embedTM2Cfg embedStacksToCells
      dsimp only
      have hEmpty : (wordInitCfg tm inEquiv u w).stk k = [] := by
        simp [wordInitCfg, initList, hk]
      simp [hEmpty]

/-- Canonical truth assignment read off the deterministic micro-step trajectory on `u ++ w`. -/
noncomputable def trajectoryAssignment (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ) (u w : List Bool) :
    TMTableauVar tm outEquiv W U H → Bool :=
  let _ := Classical.decEq (MicroCtrl tm)
  let _ := fun k => Classical.decEq (Option (ReachSym tm outEquiv k))
  let c₀ := embedTM2Cfg tm outEquiv H (wordInitCfg tm inEquiv u w)
    (stackValid_wordInitCfg tm inEquiv outEquiv u w)
  let traj (t : Fin (U + 1)) : MicroCfg tm outEquiv H := (microStep tm outEquiv H)^[t.val] c₀
  fun
    | .witPresent j => decide (j.val < w.length)
    | .witBit j => w.getD j.val false
    | .ctrlAt t q => decide (q = (traj t).ctrl)
    | .cellAt t k idx sym => decide (sym = (traj t).cell k idx)

/-- **Machine-level tableau soundness and completeness:** `tableauCNF` is satisfiable iff there
exists a witness `w` (of length `= W` when `exactLen = true`, or `≤ W` when `exactLen = false`)
whose `U`-micro-step run on `u ++ w` reaches `halted initialState` with `true` on top of `k₁`. -/
theorem tableauCNF_satisfiable_iff (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (exactLen : Bool) {W U H : ℕ} {u : List Bool} :
    (tableauCNF tm inEquiv outEquiv exactLen W U H u).Satisfiable ↔
      ∃ w : List Bool, (if exactLen then w.length = W else w.length ≤ W) ∧
        let cEnd := (microStep tm outEquiv H)^[U]
          (embedTM2Cfg tm outEquiv H (wordInitCfg tm inEquiv u w)
            (stackValid_wordInitCfg tm inEquiv outEquiv u w))
        cEnd.ctrl = .halted tm.initialState ∧
        cEnd.cell tm.k₁ ⟨0, Nat.zero_lt_succ H⟩ =
          some ⟨outEquiv.symm true, mem_reachableSyms_out tm outEquiv true⟩ := by
  let _ := tm.kDecidableEq
  constructor
  · rintro ⟨β, hβ⟩
    unfold tableauCNF at hβ
    simp only [CNF.eval_append, Bool.and_eq_true] at hβ
    rcases hβ with ⟨⟨⟨⟨hPre, hOHRaw⟩, hInit⟩, hSteps⟩, hAcc⟩
    rcases (eval_witPrefixCNF_iff tm outEquiv exactLen W U H β).mp hPre with ⟨hMono, hExact⟩
    have hOH : OneHotValid β := (eval_oneHotTableauCNF_iff tm outEquiv W U H β).mp hOHRaw
    let w := decodeWitness W (fun j => β (.witPresent j)) (fun j => β (.witBit j))
    have hwLen : if exactLen then w.length = W else w.length ≤ W := by
      cases exactLen
      · exact decodeWitness_length_le W _ _
      · exact decodeWitness_length_eq_of_last W _ _ hMono (hExact rfl)
    have hRow0 : decodeTableauRow β hOH 0 =
        embedTM2Cfg tm outEquiv H (wordInitCfg tm inEquiv u w)
          (stackValid_wordInitCfg tm inEquiv outEquiv u w) :=
      decodeTableauRow_zero_eq_of_initRowCNF tm inEquiv outEquiv hOH hMono hInit
    rw [CNF.eval_flatMap_eq_true_iff] at hSteps
    have hRowIter : ∀ (m : ℕ) (hm : m < U + 1),
        decodeTableauRow β hOH ⟨m, hm⟩ =
          (microStep tm outEquiv H)^[m] (decodeTableauRow β hOH 0) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hmU : m < U := by omega
        have hEq := (eval_stepTransitionCNF_iff tm outEquiv W U H hOH ⟨m, hmU⟩).mp
          (hSteps ⟨m, hmU⟩ (List.mem_finRange _))
        have hSucc : (⟨m, hmU⟩ : Fin U).succ = ⟨m + 1, hm⟩ := rfl
        have hCast : (⟨m, hmU⟩ : Fin U).castSucc = ⟨m, by omega⟩ := rfl
        rw [← hSucc, hEq, hCast, ih (by omega), Function.iterate_succ_apply']
    have hLastRow : decodeTableauRow β hOH (Fin.last U) =
        (microStep tm outEquiv H)^[U]
          (embedTM2Cfg tm outEquiv H (wordInitCfg tm inEquiv u w)
            (stackValid_wordInitCfg tm inEquiv outEquiv u w)) := by
      rw [← hRow0]
      exact hRowIter U (Nat.lt_succ_self U)
    unfold acceptRowCNF at hAcc
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
      Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff] at hAcc
    have hEndCtrl := (decodeTableauRow_ctrl_iff hOH (Fin.last U) _).mp hAcc.1
    have hEndCell := (decodeTableauRow_cell_iff hOH (Fin.last U) tm.k₁
      ⟨0, Nat.zero_lt_succ H⟩ _).mp hAcc.2
    rw [hLastRow] at hEndCtrl hEndCell
    exact ⟨w, hwLen, hEndCtrl.symm, hEndCell.symm⟩
  · rintro ⟨w, hwCond, hEndCtrl, hEndCell⟩
    let β := trajectoryAssignment tm inEquiv outEquiv W U H u w
    let c₀ := embedTM2Cfg tm outEquiv H (wordInitCfg tm inEquiv u w)
      (stackValid_wordInitCfg tm inEquiv outEquiv u w)
    let traj (t : Fin (U + 1)) : MicroCfg tm outEquiv H := (microStep tm outEquiv H)^[t.val] c₀
    have hOH : OneHotValid β := by
      refine ⟨fun t => ⟨(traj t).ctrl, ?_, ?_⟩, fun t k idx => ⟨(traj t).cell k idx, ?_, ?_⟩⟩ <;>
        simp [β, trajectoryAssignment, traj, c₀]
    have hDecodeEq : ∀ t : Fin (U + 1), decodeTableauRow β hOH t = traj t := by
      intro t
      refine MicroCfg.ext ?_ fun k idx => ?_
      · have h1 : β (.ctrlAt t (traj t).ctrl) = true := by simp [β, trajectoryAssignment, traj, c₀]
        exact ((decodeTableauRow_ctrl_iff hOH t (traj t).ctrl).mp h1).symm
      · have h2 : β (.cellAt t k idx ((traj t).cell k idx)) = true := by
          simp [β, trajectoryAssignment, traj, c₀]
        exact ((decodeTableauRow_cell_iff hOH t k idx _).mp h2).symm
    refine ⟨β, ?_⟩
    unfold tableauCNF
    simp only [CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [eval_witPrefixCNF_iff]
      refine ⟨fun a b hab hb => ?_, fun hEx hW => ?_⟩
      · simp only [β, trajectoryAssignment, decide_eq_true_eq] at hb ⊢
        omega
      · rw [hEx, ite_eq_left rfl] at hwCond
        simp only [β, trajectoryAssignment, decide_eq_true_eq]
        omega
    · exact (eval_oneHotTableauCNF_iff tm outEquiv W U H β).mpr hOH
    · unfold initRowCNF
      simp only [CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [β, trajectoryAssignment, embedTM2Cfg, wordInitCfg, initList]
      · rw [CNF.eval_flatMap_eq_true_iff]
        intro idx _
        have hInpEq : (wordInitCfg tm inEquiv u w).stk tm.k₀ =
            u.map inEquiv.symm ++ w.map inEquiv.symm := by
          simp [wordInitCfg, initList, List.map_append]
        have hwLe : w.length ≤ W := by
          cases exactLen
          · exact hwCond
          · exact le_of_eq hwCond
        by_cases hx : idx.val < u.length
        · rw [dite_eq_left hx]
          have hCellX : c₀.cell tm.k₀ idx =
              some ⟨inEquiv.symm u[idx.val], mem_reachableSyms_k0 tm outEquiv _⟩ := by
            unfold c₀ embedTM2Cfg embedStacksToCells
            dsimp only
            have hLtInp : idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length := by
              rw [hInpEq]; simp; omega
            rw [dite_eq_left hLtInp]
            refine congrArg some (Subtype.ext ?_)
            simp only [hInpEq]
            rw [List.getElem_append_left (by simp [hx]), List.getElem_map]
          simp [β, trajectoryAssignment, c₀, hCellX]
        · rw [dite_eq_right hx]
          by_cases hw : idx.val - u.length < W
          · rw [dite_eq_left hw]
            set j : Fin W := ⟨idx.val - u.length, hw⟩
            by_cases hjw : j.val < w.length
            · have hCellW : c₀.cell tm.k₀ idx =
                  some ⟨inEquiv.symm (w.getD j.val false), mem_reachableSyms_k0 tm outEquiv _⟩ := by
                unfold c₀ embedTM2Cfg embedStacksToCells
                dsimp only
                have hLtInp : idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length := by
                  rw [hInpEq]; simp only [List.length_append, List.length_map]
                  have : j.val = idx.val - u.length := rfl
                  omega
                rw [dite_eq_left hLtInp]
                refine congrArg some (Subtype.ext ?_)
                simp only [hInpEq]
                rw [List.getElem_append_right (by simp; omega), List.getElem_map]
                have hSub : idx.val - (u.map inEquiv.symm).length = j.val := by simp [j]
                simp only [hSub]
                congr 1
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw]
              cases w.getD j.val false <;>
                simp [β, trajectoryAssignment, hjw, c₀, hCellW]
            · have hCellNone : c₀.cell tm.k₀ idx = none := by
                unfold c₀ embedTM2Cfg embedStacksToCells
                dsimp only
                have hNotLtInp : ¬(idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length) := by
                  rw [hInpEq]; simp only [List.length_append, List.length_map]
                  have : j.val = idx.val - u.length := rfl
                  omega
                rw [dite_eq_right hNotLtInp]
              simp [β, trajectoryAssignment, hjw, c₀, hCellNone]
          · rw [dite_eq_right hw]
            have hCellNone : c₀.cell tm.k₀ idx = none := by
              unfold c₀ embedTM2Cfg embedStacksToCells
              dsimp only
              have hNotLtInp : ¬(idx.val < ((wordInitCfg tm inEquiv u w).stk tm.k₀).length) := by
                rw [hInpEq]; simp only [List.length_append, List.length_map]
                omega
              rw [dite_eq_right hNotLtInp]
            simp [β, trajectoryAssignment, c₀, hCellNone]
      · rw [CNF.eval_flatMap_eq_true_iff]
        intro k hkMem
        simp only [List.mem_filter, mem_tmStackList, true_and, decide_eq_true_eq] at hkMem
        rw [CNF.eval_map_eq_true_iff]
        intro idx _
        have hCellNone : c₀.cell k idx = none := by
          unfold c₀ embedTM2Cfg embedStacksToCells
          dsimp only
          have hEmpty : (wordInitCfg tm inEquiv u w).stk k = [] := by
            simp [wordInitCfg, initList, hkMem]
          simp [hEmpty]
        simp [β, trajectoryAssignment, c₀, hCellNone]
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro step _
      rw [eval_stepTransitionCNF_iff tm outEquiv W U H hOH step,
        hDecodeEq step.succ, hDecodeEq step.castSucc]
      simp [traj, Function.iterate_succ_apply']
    · unfold acceptRowCNF
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff,
        β, trajectoryAssignment, Fin.val_last, decide_eq_true_eq]
      exact ⟨hEndCtrl.symm, hEndCell.symm⟩

/-! ## 6. Computable Finite Specification Compiler and Polynomial-Time Certification -/

/-- Purely computable finite specification of a stack-machine computation tableau, completely
independent of runtime inputs. -/
structure FinVerifierTableauSpec : Type where
  /-- Number of machine stacks. -/
  cK : ℕ
  /-- Input stack index. -/
  k₀ : Fin cK
  /-- Output stack index. -/
  k₁ : Fin cK
  /-- Number of micro-control states. -/
  cCtrl : ℕ
  /-- Initial micro-control state index. -/
  initCtrl : Fin cCtrl
  /-- Halted accepting micro-control state index. -/
  haltCtrl : Fin cCtrl
  /-- Number of reachable cell symbols (including `none`) per stack. -/
  cSym : Fin cK → ℕ
  /-- Input symbol index for `false` on stack `k₀`. -/
  symInFalse : Fin (cSym k₀)
  /-- Input symbol index for `true` on stack `k₀`. -/
  symInTrue : Fin (cSym k₀)
  /-- Blank (`none`) cell symbol index for each stack. -/
  symNone : ∀ ik : Fin cK, Fin (cSym ik)
  /-- Output symbol index for `true` on stack `k₁`. -/
  symOutTrue : Fin (cSym k₁)
  /-- Stack whose top cell is inspected in each micro-control state. -/
  readStack : Fin cCtrl → Fin cK
  /-- Next micro-control state table. -/
  nextCtrl : ∀ ic : Fin cCtrl, Fin (cSym (readStack ic)) → Fin cCtrl
  /-- Local cell update rule for each micro-control state and stack. -/
  cellRule : Fin cCtrl → ∀ (ik : Fin cK), CellUpdateRule (Fin (cSym ik))
  /-- Whether to enforce exact witness length `W` (`true`) or bounded length `≤ W` (`false`). -/
  exactLen : Bool

/-- Variable index for witness presence flag `j`. -/
def varWitPresent (j : ℕ) : ℕ := j

/-- Variable index for witness bit `j`. -/
def varWitBit (W j : ℕ) : ℕ := W + j

/-- Variable index for micro-control state `ic` at time `t`. -/
def varCtrlAt (cCtrl W t ic : ℕ) : ℕ := W + (W + (t * cCtrl + ic))

/-- Variable index for stack cell `(t, idx, offset + is)`. -/
def varCellAt (cCtrl totalSym W U H t idx offset is : ℕ) : ℕ :=
  W + (W + ((U + 1) * cCtrl + ((t * (H + 1) + idx) * totalSym + (offset + is))))

/-- Purely computable `CNF ℕ` tableau compiler from a fixed `FinVerifierTableauSpec`, input prefix
`u`, witness budget `W`, micro-step horizon `U`, and stack height `H`. -/
def specTableauCNF (S : FinVerifierTableauSpec) (u : List Bool) (W U H : ℕ) : CNF ℕ :=
  let totalSym := finTotal S.cSym
  let off0 := finOffset S.cSym S.k₀
  let off1 := finOffset S.cSym S.k₁
  let witPre : CNF ℕ :=
    (((List.range W).filter (fun j => decide (j + 1 < W))).map fun j =>
      Clause.imp [varWitPresent (j + 1)] (varWitPresent j)) ++
    if S.exactLen then
      if decide (0 < W) then [[(varWitPresent (W - 1), true)]] else []
    else []
  let ctrlOH : CNF ℕ :=
    (List.range (U + 1)).flatMap fun t =>
      CNF.exactlyOne ((List.finRange S.cCtrl).map fun ic => varCtrlAt S.cCtrl W t ic.val)
  let cellOH : CNF ℕ :=
    (List.range (U + 1)).flatMap fun t =>
      (List.finRange S.cK).flatMap fun ik =>
        (List.range (H + 1)).flatMap fun idx =>
          CNF.exactlyOne ((List.finRange (S.cSym ik)).map fun is =>
            varCellAt S.cCtrl totalSym W U H t idx (finOffset S.cSym ik) is.val)
  let initCtrl : CNF ℕ := [[(varCtrlAt S.cCtrl W 0 S.initCtrl.val, true)]]
  let k0Clauses : CNF ℕ :=
    (List.range (H + 1)).flatMap fun idx =>
      if decide (idx < u.length) then
        [[(varCellAt S.cCtrl totalSym W U H 0 idx off0
            (if u.getD idx false then S.symInTrue.val else S.symInFalse.val), true)]]
      else if decide (idx - u.length < W) then
        let j := idx - u.length
        [ [(varWitPresent j, true),
            (varCellAt S.cCtrl totalSym W U H 0 idx off0 (S.symNone S.k₀).val, true)],
          [(varWitPresent j, false), (varWitBit W j, true),
            (varCellAt S.cCtrl totalSym W U H 0 idx off0 S.symInFalse.val, true)],
          [(varWitPresent j, false), (varWitBit W j, false),
            (varCellAt S.cCtrl totalSym W U H 0 idx off0 S.symInTrue.val, true)] ]
      else
        [[(varCellAt S.cCtrl totalSym W U H 0 idx off0 (S.symNone S.k₀).val, true)]]
  let otherStackClauses : CNF ℕ :=
    ((List.finRange S.cK).filter (fun ik => decide (ik ≠ S.k₀))).flatMap fun ik =>
      (List.range (H + 1)).map fun idx =>
        [(varCellAt S.cCtrl totalSym W U H 0 idx (finOffset S.cSym ik) (S.symNone ik).val, true)]
  let stepClauses : CNF ℕ :=
    (List.range U).flatMap fun t =>
      let t' := t + 1
      let ctrlTrans : CNF ℕ :=
        (List.finRange S.cCtrl).flatMap fun ic =>
          let rk := S.readStack ic
          let rOff := finOffset S.cSym rk
          (List.finRange (S.cSym rk)).map fun itop =>
            Clause.imp
              [varCtrlAt S.cCtrl W t ic.val,
                varCellAt S.cCtrl totalSym W U H t 0 rOff itop.val]
              (varCtrlAt S.cCtrl W t' (S.nextCtrl ic itop).val)
      let cellTrans : CNF ℕ :=
        (List.finRange S.cCtrl).flatMap fun ic =>
          (List.finRange S.cK).flatMap fun ik =>
            let kOff := finOffset S.cSym ik
            (List.range (H + 1)).flatMap fun idx =>
              match S.cellRule ic ik with
              | .push topSym =>
                if idx == 0 then
                  [Clause.imp [varCtrlAt S.cCtrl W t ic.val]
                    (varCellAt S.cCtrl totalSym W U H t' idx kOff topSym.val)]
                else
                  (List.finRange (S.cSym ik)).map fun is =>
                    Clause.imp
                      [varCtrlAt S.cCtrl W t ic.val,
                        varCellAt S.cCtrl totalSym W U H t (idx - 1) kOff is.val]
                      (varCellAt S.cCtrl totalSym W U H t' idx kOff is.val)
              | .pop botSym =>
                if decide (idx + 1 < H + 1) then
                  (List.finRange (S.cSym ik)).map fun is =>
                    Clause.imp
                      [varCtrlAt S.cCtrl W t ic.val,
                        varCellAt S.cCtrl totalSym W U H t (idx + 1) kOff is.val]
                      (varCellAt S.cCtrl totalSym W U H t' idx kOff is.val)
                else
                  [Clause.imp [varCtrlAt S.cCtrl W t ic.val]
                    (varCellAt S.cCtrl totalSym W U H t' idx kOff botSym.val)]
              | .keep =>
                (List.finRange (S.cSym ik)).map fun is =>
                  Clause.imp
                    [varCtrlAt S.cCtrl W t ic.val,
                      varCellAt S.cCtrl totalSym W U H t idx kOff is.val]
                    (varCellAt S.cCtrl totalSym W U H t' idx kOff is.val)
      ctrlTrans ++ cellTrans
  let acceptClauses : CNF ℕ :=
    [ [(varCtrlAt S.cCtrl W U S.haltCtrl.val, true)],
      [(varCellAt S.cCtrl totalSym W U H U 0 off1 S.symOutTrue.val, true)] ]
  witPre ++ (ctrlOH ++ cellOH) ++ (initCtrl ++ k0Clauses ++ otherStackClauses) ++
    stepClauses ++ acceptClauses

/-- Encoding of the four runtime tableau arguments `(u, W, U, H)`: framed raw input bits `u`
followed by framed unary `W`, framed unary `U`, and unary `H`. -/
abbrev encTableauParams : (List Bool × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encBits (encPair encUnary (encPair encUnary encUnary))

section SpecPolyTime

open ComputableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_varWitPresent {α : Type} {encIn : α ↪ List Bool}
    {j : α → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => varWitPresent (j x)) encIn encUnary := hj

@[local fun_prop]
private theorem computableInPolyTime_varWitBit {α : Type} {encIn : α ↪ List Bool}
    {W j : α → ℕ}
    (hW : ComputableInPolyTime W encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => varWitBit (W x) (j x)) encIn encUnary := by
  unfold varWitBit; fun_prop

@[local fun_prop]
private theorem computableInPolyTime_varCtrlAt {α : Type} {encIn : α ↪ List Bool}
    {cCtrl W t ic : α → ℕ}
    (hc : ComputableInPolyTime cCtrl encIn encUnary)
    (hW : ComputableInPolyTime W encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hic : ComputableInPolyTime ic encIn encUnary) :
    ComputableInPolyTime (fun x => varCtrlAt (cCtrl x) (W x) (t x) (ic x)) encIn encUnary := by
  unfold varCtrlAt; fun_prop

@[local fun_prop]
private theorem computableInPolyTime_varCellAt {α : Type} {encIn : α ↪ List Bool}
    {cCtrl totalSym W U H t idx offset is : α → ℕ}
    (hc : ComputableInPolyTime cCtrl encIn encUnary)
    (htot : ComputableInPolyTime totalSym encIn encUnary)
    (hW : ComputableInPolyTime W encIn encUnary)
    (hU : ComputableInPolyTime U encIn encUnary)
    (hH : ComputableInPolyTime H encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hoff : ComputableInPolyTime offset encIn encUnary)
    (his : ComputableInPolyTime is encIn encUnary) :
    ComputableInPolyTime
      (fun x => varCellAt (cCtrl x) (totalSym x) (W x) (U x) (H x) (t x) (idx x)
        (offset x) (is x))
      encIn encUnary := by
  unfold varCellAt; fun_prop

private theorem computableInPolyTime_imp1 {α : Type} {encIn : α ↪ List Bool}
    {v₁ v₂ : α → ℕ}
    (h₁ : ComputableInPolyTime v₁ encIn encUnary)
    (h₂ : ComputableInPolyTime v₂ encIn encUnary) :
    ComputableInPolyTime (fun x => Clause.imp [v₁ x] (v₂ x)) encIn (encClause encUnary) := by
  fun_prop [Clause.imp, Clause.impLits]

private theorem computableInPolyTime_imp2 {α : Type} {encIn : α ↪ List Bool}
    {v₁ v₂ v₃ : α → ℕ}
    (h₁ : ComputableInPolyTime v₁ encIn encUnary)
    (h₂ : ComputableInPolyTime v₂ encIn encUnary)
    (h₃ : ComputableInPolyTime v₃ encIn encUnary) :
    ComputableInPolyTime (fun x => Clause.imp [v₁ x, v₂ x] (v₃ x)) encIn (encClause encUnary) := by
  fun_prop [Clause.imp, Clause.impLits]

private theorem computableInPolyTime_specWitPre (S : FinVerifierTableauSpec) :
    ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ =>
      (((List.range q.2.1).filter (fun j => decide (j + 1 < q.2.1))).map fun j =>
        Clause.imp [varWitPresent (j + 1)] (varWitPresent j)) ++
      if S.exactLen then
        if decide (0 < q.2.1) then [[(varWitPresent (q.2.1 - 1), true)]] else []
      else []) encTableauParams (encCNFOver encUnary) := by
  refine listAppend' ?_ ?_
  · have hFilt : ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ =>
        (List.range q.2.1).filter (fun j => decide (j + 1 < q.2.1)))
        encTableauParams (encList encUnary) :=
      filterWithInput (by fun_prop) (by fun_prop)
    exact mapWithInput hFilt (computableInPolyTime_imp1 (by fun_prop) (by fun_prop))
  · cases S.exactLen
    · exact const []
    · simp only [↓reduceIte]
      have hCond : ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ => decide (0 < q.2.1))
          encTableauParams encBool := by fun_prop
      exact hCond.ite' (by fun_prop) (const [])

private theorem computableInPolyTime_specOneHot (S : FinVerifierTableauSpec) :
    ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ =>
      ((List.range (q.2.2.1 + 1)).flatMap fun t =>
        CNF.exactlyOne ((List.finRange S.cCtrl).map fun ic => varCtrlAt S.cCtrl q.2.1 t ic.val)) ++
      (List.range (q.2.2.1 + 1)).flatMap fun t =>
        (List.finRange S.cK).flatMap fun ik =>
          (List.range (q.2.2.2 + 1)).flatMap fun idx =>
            CNF.exactlyOne ((List.finRange (S.cSym ik)).map fun is =>
              varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t idx
                (finOffset S.cSym ik) is.val))
      encTableauParams (encCNFOver encUnary) := by
  refine listAppend' ?_ ?_
  · refine flatMapWithInput (by fun_prop) ?_
    refine (CNF.computableInPolyTime_exactlyOne encUnary).comp ?_
    exact mapConst (List.finRange S.cCtrl) fun _ _ => by fun_prop
  · refine flatMapWithInput (by fun_prop) ?_
    refine flatMapConst (List.finRange S.cK) fun ik _ => ?_
    refine flatMapWithInput (by fun_prop) ?_
    refine (CNF.computableInPolyTime_exactlyOne encUnary).comp ?_
    exact mapConst (List.finRange (S.cSym ik)) fun _ _ => by fun_prop

private theorem computableInPolyTime_specInitRow (S : FinVerifierTableauSpec) :
    ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ =>
      ([[(varCtrlAt S.cCtrl q.2.1 0 S.initCtrl.val, true)]] ++
        (List.range (q.2.2.2 + 1)).flatMap fun idx =>
          if decide (idx < q.1.length) then
            [[(varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 0 idx
                (finOffset S.cSym S.k₀)
                (if q.1.getD idx false then S.symInTrue.val else S.symInFalse.val), true)]]
          else if decide (idx - q.1.length < q.2.1) then
            let j := idx - q.1.length
            [ [(varWitPresent j, true),
                (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 0 idx
                  (finOffset S.cSym S.k₀) (S.symNone S.k₀).val, true)],
              [(varWitPresent j, false), (varWitBit q.2.1 j, true),
                (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 0 idx
                  (finOffset S.cSym S.k₀) S.symInFalse.val, true)],
              [(varWitPresent j, false), (varWitBit q.2.1 j, false),
                (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 0 idx
                  (finOffset S.cSym S.k₀) S.symInTrue.val, true)] ]
          else
            [[(varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 0 idx
                (finOffset S.cSym S.k₀) (S.symNone S.k₀).val, true)]]) ++
      ((List.finRange S.cK).filter (fun ik => decide (ik ≠ S.k₀))).flatMap fun ik =>
        (List.range (q.2.2.2 + 1)).map fun idx =>
          [(varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 0 idx
            (finOffset S.cSym ik) (S.symNone ik).val, true)])
      encTableauParams (encCNFOver encUnary) := by
  refine listAppend' (listAppend' (by fun_prop) ?_) ?_
  · refine flatMapWithInput (by fun_prop) ?_
    have hCond1 : ComputableInPolyTime
        (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ => decide (p.2 < p.1.1.length))
        (encPair encTableauParams encUnary) encBool := by fun_prop
    refine hCond1.ite' ?_ ?_
    · have hBit : ComputableInPolyTime
          (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ => p.1.1.getD p.2 false)
          (encPair encTableauParams encUnary) encBool := by fun_prop
      have hSym : ComputableInPolyTime
          (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
            if p.1.1.getD p.2 false then S.symInTrue.val else S.symInFalse.val)
          (encPair encTableauParams encUnary) encUnary :=
        hBit.ite' (const S.symInTrue.val) (const S.symInFalse.val)
      have hVar : ComputableInPolyTime
          (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
            varCellAt S.cCtrl (finTotal S.cSym) p.1.2.1 p.1.2.2.1 p.1.2.2.2 0 p.2
              (finOffset S.cSym S.k₀)
              (if p.1.1.getD p.2 false then S.symInTrue.val else S.symInFalse.val))
          (encPair encTableauParams encUnary) encUnary :=
        computableInPolyTime_varCellAt (const _) (const _) (by fun_prop) (by fun_prop)
          (by fun_prop) (const 0) (by fun_prop) (const _) hSym
      fun_prop
    · have hCond2 : ComputableInPolyTime
          (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ => decide (p.2 - p.1.1.length < p.1.2.1))
          (encPair encTableauParams encUnary) encBool := by fun_prop
      refine hCond2.ite' ?_ ?_
      · have hC1 : ComputableInPolyTime
            (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
              [(varWitPresent (p.2 - p.1.1.length), true),
                (varCellAt S.cCtrl (finTotal S.cSym) p.1.2.1 p.1.2.2.1 p.1.2.2.2 0 p.2
                  (finOffset S.cSym S.k₀) (S.symNone S.k₀).val, true)])
            (encPair encTableauParams encUnary) (encClause encUnary) := by fun_prop
        have hC2 : ComputableInPolyTime
            (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
              [(varWitPresent (p.2 - p.1.1.length), false),
                (varWitBit p.1.2.1 (p.2 - p.1.1.length), true),
                (varCellAt S.cCtrl (finTotal S.cSym) p.1.2.1 p.1.2.2.1 p.1.2.2.2 0 p.2
                  (finOffset S.cSym S.k₀) S.symInFalse.val, true)])
            (encPair encTableauParams encUnary) (encClause encUnary) := by fun_prop
        have hC3 : ComputableInPolyTime
            (fun p : (List Bool × ℕ × ℕ × ℕ) × ℕ =>
              [(varWitPresent (p.2 - p.1.1.length), false),
                (varWitBit p.1.2.1 (p.2 - p.1.1.length), false),
                (varCellAt S.cCtrl (finTotal S.cSym) p.1.2.1 p.1.2.2.1 p.1.2.2.2 0 p.2
                  (finOffset S.cSym S.k₀) S.symInTrue.val, true)])
            (encPair encTableauParams encUnary) (encClause encUnary) := by fun_prop
        exact hC1.cons' (hC2.cons' (hC3.cons' (const [])))
      · fun_prop
  · refine flatMapConst _ fun _ _ => ?_
    refine mapWithInput (by fun_prop) ?_
    fun_prop

private theorem computableInPolyTime_specStepClauses (S : FinVerifierTableauSpec) :
    ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ =>
      (List.range q.2.2.1).flatMap fun t =>
        let t' := t + 1
        let ctrlTrans : CNF ℕ :=
          (List.finRange S.cCtrl).flatMap fun ic =>
            let rk := S.readStack ic
            let rOff := finOffset S.cSym rk
            (List.finRange (S.cSym rk)).map fun itop =>
              Clause.imp
                [varCtrlAt S.cCtrl q.2.1 t ic.val,
                  varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t 0 rOff itop.val]
                (varCtrlAt S.cCtrl q.2.1 t' (S.nextCtrl ic itop).val)
        let cellTrans : CNF ℕ :=
          (List.finRange S.cCtrl).flatMap fun ic =>
            (List.finRange S.cK).flatMap fun ik =>
              let kOff := finOffset S.cSym ik
              (List.range (q.2.2.2 + 1)).flatMap fun idx =>
                match S.cellRule ic ik with
                | .push topSym =>
                  if idx == 0 then
                    [Clause.imp [varCtrlAt S.cCtrl q.2.1 t ic.val]
                      (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t' idx
                        kOff topSym.val)]
                  else
                    (List.finRange (S.cSym ik)).map fun is =>
                      Clause.imp
                        [varCtrlAt S.cCtrl q.2.1 t ic.val,
                          varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t (idx - 1)
                            kOff is.val]
                        (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t' idx
                          kOff is.val)
                | .pop botSym =>
                  if decide (idx + 1 < q.2.2.2 + 1) then
                    (List.finRange (S.cSym ik)).map fun is =>
                      Clause.imp
                        [varCtrlAt S.cCtrl q.2.1 t ic.val,
                          varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t (idx + 1)
                            kOff is.val]
                        (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t' idx
                          kOff is.val)
                  else
                    [Clause.imp [varCtrlAt S.cCtrl q.2.1 t ic.val]
                      (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t' idx
                        kOff botSym.val)]
                | .keep =>
                  (List.finRange (S.cSym ik)).map fun is =>
                    Clause.imp
                      [varCtrlAt S.cCtrl q.2.1 t ic.val,
                        varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t idx
                          kOff is.val]
                      (varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 t' idx
                        kOff is.val)
        ctrlTrans ++ cellTrans)
      encTableauParams (encCNFOver encUnary) := by
  refine flatMapWithInput (by fun_prop) ?_
  refine listAppend' ?_ ?_
  · refine flatMapConst (List.finRange S.cCtrl) fun ic _ => ?_
    refine mapConst (List.finRange (S.cSym (S.readStack ic))) fun _ _ => ?_
    exact computableInPolyTime_imp2 (by fun_prop) (by fun_prop) (by fun_prop)
  · refine flatMapConst (List.finRange S.cCtrl) fun ic _ => ?_
    refine flatMapConst (List.finRange S.cK) fun ik _ => ?_
    refine flatMapWithInput (by fun_prop) ?_
    cases S.cellRule ic ik with
    | push topSym =>
      have hCond : ComputableInPolyTime
          (fun p : ((List Bool × ℕ × ℕ × ℕ) × ℕ) × ℕ => p.2 == 0)
          (encPair (encPair encTableauParams encUnary) encUnary) encBool := by fun_prop
      refine hCond.ite' ?_ ?_
      · exact (computableInPolyTime_imp1 (by fun_prop) (by fun_prop)).cons' (const [])
      · refine mapConst (List.finRange (S.cSym ik)) fun _ _ => ?_
        exact computableInPolyTime_imp2 (by fun_prop) (by fun_prop) (by fun_prop)
    | pop botSym =>
      have hCond : ComputableInPolyTime
          (fun p : ((List Bool × ℕ × ℕ × ℕ) × ℕ) × ℕ => decide (p.2 + 1 < p.1.1.2.2.2 + 1))
          (encPair (encPair encTableauParams encUnary) encUnary) encBool := by fun_prop
      refine hCond.ite' ?_ ?_
      · refine mapConst (List.finRange (S.cSym ik)) fun _ _ => ?_
        exact computableInPolyTime_imp2 (by fun_prop) (by fun_prop) (by fun_prop)
      · exact (computableInPolyTime_imp1 (by fun_prop) (by fun_prop)).cons' (const [])
    | keep =>
      refine mapConst (List.finRange (S.cSym ik)) fun _ _ => ?_
      exact computableInPolyTime_imp2 (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_specTableauCNF_unary (S : FinVerifierTableauSpec) :
    ComputableInPolyTime
      (fun q : List Bool × ℕ × ℕ × ℕ => specTableauCNF S q.1 q.2.1 q.2.2.1 q.2.2.2)
      encTableauParams (encCNFOver encUnary) := by
  have hAccept : ComputableInPolyTime (fun q : List Bool × ℕ × ℕ × ℕ =>
      [ [(varCtrlAt S.cCtrl q.2.1 q.2.2.1 S.haltCtrl.val, true)],
        [(varCellAt S.cCtrl (finTotal S.cSym) q.2.1 q.2.2.1 q.2.2.2 q.2.2.1 0
          (finOffset S.cSym S.k₁) S.symOutTrue.val, true)] ])
      encTableauParams (encCNFOver encUnary) := by fun_prop
  unfold specTableauCNF
  exact ((((computableInPolyTime_specWitPre S).listAppend'
    (computableInPolyTime_specOneHot S)).listAppend'
    (computableInPolyTime_specInitRow S)).listAppend'
    (computableInPolyTime_specStepClauses S)).listAppend' hAccept

/-- **Polynomial-time computability of the tableau compiler:** for every fixed finite specification
`S`, `specTableauCNF S` is computable in polynomial time under `encTableauParams` and `encCNF`. -/
theorem computableInPolyTime_specTableauCNF (S : FinVerifierTableauSpec) :
    ComputableInPolyTime
      (fun q : List Bool × ℕ × ℕ × ℕ => specTableauCNF S q.1 q.2.1 q.2.2.1 q.2.2.2)
      encTableauParams encCNF := by
  have hRel := (CNF.computableInPolyTime_relabel unary_to_binary).comp
    (computableInPolyTime_specTableauCNF_unary S)
  refine hRel.of_enc_eq fun q => ?_
  change (encCNFOver encNat) _ = (encCNFOver encNat) _
  congr 1
  exact (CNF.relabel_id _).symm

end SpecPolyTime

/-! ## 7. Verifier-Level Reduction, Exact Equivalence, Polynomial Size Bounds, and 3-CNF -/

/-- Polynomial bounding the encoded verifier input length `2 * |enc a| + 1 + p(|enc a|)`. -/
noncomputable def inputPairBoundPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p

/-- Macro-step time-bound polynomial `T(n) = time(2n + 1 + p(n))`. -/
noncomputable def verifierMacroTimePoly (time p : Polynomial ℕ) : Polynomial ℕ :=
  time.comp (inputPairBoundPoly p)

/-- Micro-step horizon polynomial `U(n) = T(n) * tmMaxStmtSteps tm`. -/
noncomputable def verifierMicroTimePoly (tm : FinTM2) (time p : Polynomial ℕ) : Polynomial ℕ :=
  verifierMacroTimePoly time p * Polynomial.C (tmMaxStmtSteps tm)

/-- Stack-height bound polynomial `H(n) = L₀(n) + U(n)`. -/
noncomputable def verifierStackHeightPoly (tm : FinTM2) (time p : Polynomial ℕ) : Polynomial ℕ :=
  inputPairBoundPoly p + verifierMicroTimePoly tm time p

/-- Variable numbering `TMTableauVar → ℕ` produced by `tableauVarFinEquiv`. -/
noncomputable def tmTableauVarIdx (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (W U H : ℕ) (v : TMTableauVar tm outEquiv W U H) : ℕ :=
  (tableauVarFinEquiv (tmStackFinEquiv tm) (tmCtrlFinEquiv tm)
    (tmSymCard tm outEquiv) (tmSymFinEquiv tm outEquiv) W U H v).val

/-- The variable numbering `tmTableauVarIdx` is injective. -/
theorem tmTableauVarIdx_injective (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ) :
    Function.Injective (tmTableauVarIdx tm outEquiv W U H) :=
  Fin.val_injective.comp (tableauVarFinEquiv _ _ _ _ W U H).injective

/-- Every variable index produced by `tmTableauVarIdx` is strictly below `tableauNumVars`. -/
theorem tmTableauVarIdx_lt (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (W U H : ℕ)
    (v : TMTableauVar tm outEquiv W U H) :
    tmTableauVarIdx tm outEquiv W U H v <
      tableauNumVars (tmCtrlCard tm) (finTotal (tmSymCard tm outEquiv)) W U H :=
  (tableauVarFinEquiv _ _ _ _ W U H v).isLt

/-- Extract the finite specification `FinVerifierTableauSpec` of a `FinTM2` verifier (completely
independent of runtime inputs). -/
noncomputable def toFinVerifierTableauSpec (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (exactLen : Bool) : FinVerifierTableauSpec :=
  let eK := tmStackFinEquiv tm
  let eCtrl := tmCtrlFinEquiv tm
  let cSym := tmSymCard tm outEquiv
  let eSymK := tmSymFinEquivK tm outEquiv
  let inSym (b : Bool) : Option (ReachSym tm outEquiv tm.k₀) :=
    some ⟨inEquiv.symm b, mem_reachableSyms_k0 tm outEquiv (inEquiv.symm b)⟩
  { cK := tmStackCard tm
    k₀ := eK tm.k₀
    k₁ := eK tm.k₁
    cCtrl := tmCtrlCard tm
    initCtrl := eCtrl (.running ⟨tm.m tm.main, tm_m_mem_allSubStmts tm tm.main⟩ tm.initialState)
    haltCtrl := eCtrl (.halted tm.initialState)
    cSym := cSym
    symInFalse := tmSymFinEquiv tm outEquiv tm.k₀ (inSym false)
    symInTrue := tmSymFinEquiv tm outEquiv tm.k₀ (inSym true)
    symNone := fun ik => eSymK (eK.symm ik) none
    symOutTrue := tmSymFinEquiv tm outEquiv tm.k₁
      (some ⟨outEquiv.symm true, mem_reachableSyms_out tm outEquiv true⟩)
    readStack := fun ic => eK (ctrlReadStack tm (eCtrl.symm ic))
    nextCtrl := fun ic itop =>
      eCtrl (nextMicroCtrl tm outEquiv (eCtrl.symm ic)
        ((tmSymFinEquiv tm outEquiv (ctrlReadStack tm (eCtrl.symm ic))).symm itop))
    cellRule := fun ic ik =>
      CellUpdateRule.map (eSymK (eK.symm ik))
        (ctrlCellRule tm outEquiv (eCtrl.symm ic) (eK.symm ik))
    exactLen := exactLen }

private theorem relabel_append {V W : Type*} (f : V → W) (φ ψ : CNF V) :
    CNF.relabel f (φ ++ ψ) = CNF.relabel f φ ++ CNF.relabel f ψ :=
  List.map_append

private theorem relabel_flatMap {α V W : Type*} (f : V → W) (l : List α) (g : α → CNF V) :
    CNF.relabel f (l.flatMap g) = l.flatMap fun a => CNF.relabel f (g a) := by
  unfold CNF.relabel
  rw [List.map_flatMap]

private theorem relabel_imp {V W : Type*} (f : V → W) (hyps : List V) (concl : V) :
    Clause.relabel f (Clause.imp hyps concl) = Clause.imp (hyps.map f) (f concl) := by
  unfold Clause.imp Clause.impLits Clause.relabel
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

private theorem relabel_exactlyOne {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (vs : List V) :
    CNF.relabel f (CNF.exactlyOne vs) = CNF.exactlyOne (vs.map f) := by
  unfold CNF.exactlyOne CNF.atLeastOne CNF.atMostOne
  rw [relabel_append]
  congr 1
  · unfold CNF.relabel Clause.relabel
    simp only [List.map_cons, List.map_nil, List.map_map]
    rfl
  · rw [relabel_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    have hFilt : (vs.map f).filter (· ≠ f x) = (vs.filter (· ≠ x)).map f := by
      rw [List.filter_map]
      congr 2
      funext y
      simp only [Function.comp_apply, ne_eq, decide_eq_decide]
      exact hf.ne_iff
    rw [hFilt]
    unfold CNF.relabel Clause.relabel
    simp only [List.map_map]
    rfl

private theorem list_finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp

private theorem list_flatMap_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → List α)
    (g : ℕ → List α) (hfg : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← list_finRange_map_val n, List.flatMap_map]
  exact List.flatMap_congr fun i _ => hfg i

private theorem list_map_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (hfg : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  rw [← list_finRange_map_val n, List.map_map]
  exact List.map_congr_left fun i _ => hfg i

/-- **Exact pointwise equality between the relabeled machine tableau and the computable
specification compiler.** -/
theorem relabel_tableauCNF_eq_specTableauCNF (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (exactLen : Bool) (W U H : ℕ) (u : List Bool) :
    CNF.relabel (tmTableauVarIdx tm outEquiv W U H)
        (tableauCNF tm inEquiv outEquiv exactLen W U H u) =
      specTableauCNF (toFinVerifierTableauSpec tm inEquiv outEquiv exactLen) u W U H := by
  let _ := tm.kDecidableEq
  let _ := Classical.decEq (TMTableauVar tm outEquiv W U H)
  let S := toFinVerifierTableauSpec tm inEquiv outEquiv exactLen
  set idxV := tmTableauVarIdx tm outEquiv W U H
  have hInj : Function.Injective idxV := tmTableauVarIdx_injective tm outEquiv W U H
  unfold tableauCNF specTableauCNF oneHotTableauCNF
  simp only [relabel_append]
  -- 1. witPrefixCNF
  have h1 : CNF.relabel idxV (witPrefixCNF tm outEquiv exactLen W U H) =
      (((List.range W).filter (fun j => decide (j + 1 < W))).map fun j =>
        Clause.imp [varWitPresent (j + 1)] (varWitPresent j)) ++
      if S.exactLen then
        if decide (0 < W) then [[(varWitPresent (W - 1), true)]] else []
      else [] := by
    unfold witPrefixCNF
    rw [relabel_append]
    congr 1
    · rw [← list_finRange_map_val W, List.filter_map]
      unfold CNF.relabel
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun j hj => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
      dsimp only [Function.comp_apply]
      rw [dite_eq_left hj, relabel_imp]
      rfl
    · cases exactLen
      · rfl
      · by_cases hW : 0 < W <;> simp [S, toFinVerifierTableauSpec, hW, CNF.relabel, Clause.relabel,
          idxV, tmTableauVarIdx, varWitPresent]
  -- 2a. ctrlOH
  have h2a : CNF.relabel idxV ((List.finRange (U + 1)).flatMap fun t =>
        CNF.exactlyOne ((tmCtrlList tm).map (TableauVar.ctrlAt t))) =
      (List.range (U + 1)).flatMap fun t =>
        CNF.exactlyOne ((List.finRange S.cCtrl).map fun ic => varCtrlAt S.cCtrl W t ic.val) := by
    rw [relabel_flatMap]
    refine list_flatMap_finRange_eq_range (U + 1) _ _ fun t => ?_
    rw [relabel_exactlyOne hInj]
    congr 1
    unfold tmCtrlList enumFromFinEquiv
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun ic _ => ?_
    simp only [Function.comp_apply, idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val,
      varCtrlAt, S, toFinVerifierTableauSpec, (tmCtrlFinEquiv tm).apply_symm_apply]
  -- 2b. cellOH
  have h2b : CNF.relabel idxV ((List.finRange (U + 1)).flatMap fun t =>
        (tmStackList tm).flatMap fun k =>
          (List.finRange (H + 1)).flatMap fun idx =>
            CNF.exactlyOne ((tmSymList tm outEquiv k).map fun s =>
              (TableauVar.cellAt t k idx s : TMTableauVar tm outEquiv W U H))) =
      (List.range (U + 1)).flatMap fun t =>
        (List.finRange S.cK).flatMap fun ik =>
          (List.range (H + 1)).flatMap fun idx =>
            CNF.exactlyOne ((List.finRange (S.cSym ik)).map fun is =>
              varCellAt S.cCtrl (finTotal S.cSym) W U H t idx (finOffset S.cSym ik) is.val) := by
    rw [relabel_flatMap]
    refine list_flatMap_finRange_eq_range (U + 1) _ _ fun t => ?_
    rw [relabel_flatMap]
    unfold tmStackList enumFromFinEquiv
    rw [List.flatMap_map]
    refine List.flatMap_congr fun ik _ => ?_
    rw [relabel_flatMap]
    refine list_flatMap_finRange_eq_range (H + 1) _ _ fun idx => ?_
    rw [relabel_exactlyOne hInj]
    congr 1
    unfold tmSymList enumFromFinEquiv
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun is _ => ?_
    simp only [Function.comp_apply, idxV, tmTableauVarIdx, tableauVarFinEquiv_cellAt_val,
      varCellAt, S, toFinVerifierTableauSpec, tmSymFinEquiv_val,
      (tmStackFinEquiv tm).apply_symm_apply, (tmSymFinEquivK tm outEquiv _).apply_symm_apply]
  -- 3. initRowCNF
  have h3 : CNF.relabel idxV (initRowCNF tm inEquiv outEquiv W U H u) =
      ([[(varCtrlAt S.cCtrl W 0 S.initCtrl.val, true)]] ++
        (List.range (H + 1)).flatMap fun idx =>
          if decide (idx < u.length) then
            [[(varCellAt S.cCtrl (finTotal S.cSym) W U H 0 idx (finOffset S.cSym S.k₀)
                (if u.getD idx false then S.symInTrue.val else S.symInFalse.val), true)]]
          else if decide (idx - u.length < W) then
            let j := idx - u.length
            [ [(varWitPresent j, true),
                (varCellAt S.cCtrl (finTotal S.cSym) W U H 0 idx (finOffset S.cSym S.k₀)
                  (S.symNone S.k₀).val, true)],
              [(varWitPresent j, false), (varWitBit W j, true),
                (varCellAt S.cCtrl (finTotal S.cSym) W U H 0 idx (finOffset S.cSym S.k₀)
                  S.symInFalse.val, true)],
              [(varWitPresent j, false), (varWitBit W j, false),
                (varCellAt S.cCtrl (finTotal S.cSym) W U H 0 idx (finOffset S.cSym S.k₀)
                  S.symInTrue.val, true)] ]
          else
            [[(varCellAt S.cCtrl (finTotal S.cSym) W U H 0 idx (finOffset S.cSym S.k₀)
                (S.symNone S.k₀).val, true)]]) ++
      ((List.finRange S.cK).filter (fun ik => decide (ik ≠ S.k₀))).flatMap fun ik =>
        (List.range (H + 1)).map fun idx =>
          [(varCellAt S.cCtrl (finTotal S.cSym) W U H 0 idx (finOffset S.cSym ik)
            (S.symNone ik).val, true)] := by
    unfold initRowCNF
    simp only [relabel_append]
    refine congrArg₂ List.append (congrArg₂ List.append rfl ?_) ?_
    · rw [relabel_flatMap]
      refine list_flatMap_finRange_eq_range (H + 1) _ _ fun idx => ?_
      by_cases hx : idx.val < u.length
      · rw [dite_eq_left hx, ite_eq_left (decide_eq_true hx)]
        have hGetD : u.getD idx.val false = u[idx.val] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
        rw [hGetD]
        cases hBit : u[idx.val] <;>
          simp [CNF.relabel, Clause.relabel, idxV, tmTableauVarIdx, varCellAt,
            S, toFinVerifierTableauSpec]
      · rw [dite_eq_right hx, ite_eq_right (by simp [hx])]
        by_cases hw : idx.val - u.length < W
        · rw [dite_eq_left hw, ite_eq_left (decide_eq_true hw)]
          simp only [CNF.relabel, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply,
            id_eq, idxV, tmTableauVarIdx, tableauVarFinEquiv_witPresent_val,
            tableauVarFinEquiv_witBit_val, tableauVarFinEquiv_cellAt_val,
            varWitPresent, varWitBit, varCellAt, S, toFinVerifierTableauSpec, tmSymFinEquiv_val,
            Fin.val_zero]
          have hNone : (tmSymFinEquivK tm outEquiv ((tmStackFinEquiv tm).symm
              (tmStackFinEquiv tm tm.k₀)) none).val =
              (tmSymFinEquivK tm outEquiv tm.k₀ none).val := by
            have hEq : (tmStackFinEquiv tm).symm (tmStackFinEquiv tm tm.k₀) = tm.k₀ :=
              (tmStackFinEquiv tm).symm_apply_apply tm.k₀
            generalize (tmStackFinEquiv tm).symm (tmStackFinEquiv tm tm.k₀) = k' at hEq ⊢
            subst hEq; rfl
          rw [hNone]
        · rw [dite_eq_right hw, ite_eq_right (by simp [hw])]
          simp only [CNF.relabel, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply,
            id_eq, idxV, tmTableauVarIdx, tableauVarFinEquiv_cellAt_val,
            varCellAt, S, toFinVerifierTableauSpec, tmSymFinEquiv_val, Fin.val_zero]
          have hNone : (tmSymFinEquivK tm outEquiv ((tmStackFinEquiv tm).symm
              (tmStackFinEquiv tm tm.k₀)) none).val =
              (tmSymFinEquivK tm outEquiv tm.k₀ none).val := by
            have hEq : (tmStackFinEquiv tm).symm (tmStackFinEquiv tm tm.k₀) = tm.k₀ :=
              (tmStackFinEquiv tm).symm_apply_apply tm.k₀
            generalize (tmStackFinEquiv tm).symm (tmStackFinEquiv tm tm.k₀) = k' at hEq ⊢
            subst hEq; rfl
          rw [hNone]
    · rw [relabel_flatMap]
      have hPredEq : ((fun k => decide (k ≠ tm.k₀)) ∘ (tmStackFinEquiv tm).symm) =
          (fun ik : Fin (tmStackCard tm) => decide (ik ≠ tmStackFinEquiv tm tm.k₀)) := by
        funext ik
        simp only [Function.comp_apply, ne_eq, decide_eq_decide]
        exact ⟨fun h heq => h (heq ▸ (tmStackFinEquiv tm).symm_apply_apply tm.k₀),
          fun h heq => h (by rw [← heq]; simp)⟩
      unfold tmStackList enumFromFinEquiv
      dsimp only [S, toFinVerifierTableauSpec]
      rw [List.filter_map, hPredEq, List.flatMap_map]
      refine List.flatMap_congr fun ik _ => ?_
      unfold CNF.relabel
      rw [List.map_map]
      refine list_map_finRange_eq_range (H + 1) _ _ fun idx => ?_
      simp only [Function.comp_apply, Clause.relabel, List.map_cons, List.map_nil, Prod.map_apply,
        id_eq, idxV, tmTableauVarIdx, tableauVarFinEquiv_cellAt_val, varCellAt, tmSymFinEquiv_val,
        (tmStackFinEquiv tm).apply_symm_apply, Fin.val_zero]
  -- 4. stepTransitionCNF
  have h4 : CNF.relabel idxV ((List.finRange U).flatMap (stepTransitionCNF tm outEquiv W U H)) =
      (List.range U).flatMap fun t =>
        let t' := t + 1
        let ctrlTrans : CNF ℕ :=
          (List.finRange S.cCtrl).flatMap fun ic =>
            let rk := S.readStack ic
            let rOff := finOffset S.cSym rk
            (List.finRange (S.cSym rk)).map fun itop =>
              Clause.imp
                [varCtrlAt S.cCtrl W t ic.val,
                  varCellAt S.cCtrl (finTotal S.cSym) W U H t 0 rOff itop.val]
                (varCtrlAt S.cCtrl W t' (S.nextCtrl ic itop).val)
        let cellTrans : CNF ℕ :=
          (List.finRange S.cCtrl).flatMap fun ic =>
            (List.finRange S.cK).flatMap fun ik =>
              let kOff := finOffset S.cSym ik
              (List.range (H + 1)).flatMap fun idx =>
                match S.cellRule ic ik with
                | .push topSym =>
                  if idx == 0 then
                    [Clause.imp [varCtrlAt S.cCtrl W t ic.val]
                      (varCellAt S.cCtrl (finTotal S.cSym) W U H t' idx kOff topSym.val)]
                  else
                    (List.finRange (S.cSym ik)).map fun is =>
                      Clause.imp
                        [varCtrlAt S.cCtrl W t ic.val,
                          varCellAt S.cCtrl (finTotal S.cSym) W U H t (idx - 1) kOff is.val]
                        (varCellAt S.cCtrl (finTotal S.cSym) W U H t' idx kOff is.val)
                | .pop botSym =>
                  if decide (idx + 1 < H + 1) then
                    (List.finRange (S.cSym ik)).map fun is =>
                      Clause.imp
                        [varCtrlAt S.cCtrl W t ic.val,
                          varCellAt S.cCtrl (finTotal S.cSym) W U H t (idx + 1) kOff is.val]
                        (varCellAt S.cCtrl (finTotal S.cSym) W U H t' idx kOff is.val)
                  else
                    [Clause.imp [varCtrlAt S.cCtrl W t ic.val]
                      (varCellAt S.cCtrl (finTotal S.cSym) W U H t' idx kOff botSym.val)]
                | .keep =>
                  (List.finRange (S.cSym ik)).map fun is =>
                    Clause.imp
                      [varCtrlAt S.cCtrl W t ic.val,
                        varCellAt S.cCtrl (finTotal S.cSym) W U H t idx kOff is.val]
                      (varCellAt S.cCtrl (finTotal S.cSym) W U H t' idx kOff is.val)
        ctrlTrans ++ cellTrans := by
    rw [relabel_flatMap]
    refine list_flatMap_finRange_eq_range U _ _ fun step => ?_
    unfold stepTransitionCNF
    rw [relabel_append]
    refine congrArg₂ List.append ?_ ?_
    · rw [relabel_flatMap]
      unfold tmCtrlList enumFromFinEquiv
      rw [List.flatMap_map]
      refine List.flatMap_congr fun ic _ => ?_
      dsimp only [S, toFinVerifierTableauSpec]
      have hCardEq : tmSymCard tm outEquiv
          (tmStackFinEquiv tm (ctrlReadStack tm ((tmCtrlFinEquiv tm).symm ic))) =
          tmSymCardK tm outEquiv (ctrlReadStack tm ((tmCtrlFinEquiv tm).symm ic)) :=
        congrArg (tmSymCardK tm outEquiv) ((tmStackFinEquiv tm).symm_apply_apply _)
      unfold tmSymList enumFromFinEquiv CNF.relabel
      rw [List.map_map, List.map_map]
      refine List.ext_getElem
        (by simp only [List.length_map, List.length_finRange]; exact hCardEq.symm)
        fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, relabel_imp,
        List.map_cons, List.map_nil, idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val,
        tableauVarFinEquiv_cellAt_val, varCtrlAt, varCellAt, tmSymFinEquiv_val,
        (tmCtrlFinEquiv tm).apply_symm_apply, (tmSymFinEquivK tm outEquiv _).apply_symm_apply,
        Fin.val_castSucc, Fin.val_succ]
      unfold tmSymFinEquiv
      rfl
    · rw [relabel_flatMap]
      unfold tmCtrlList tmStackList enumFromFinEquiv
      rw [List.flatMap_map]
      refine List.flatMap_congr fun ic _ => ?_
      rw [relabel_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun ik _ => ?_
      rw [relabel_flatMap]
      refine list_flatMap_finRange_eq_range (H + 1) _ _ fun idx => ?_
      dsimp only [S, toFinVerifierTableauSpec]
      cases hRule : ctrlCellRule tm outEquiv ((tmCtrlFinEquiv tm).symm ic)
          ((tmStackFinEquiv tm).symm ik) with
      | push topSym =>
        dsimp only [CellUpdateRule.map]
        by_cases h0 : idx.val = 0
        · rw [dite_eq_left h0, ite_eq_left (by simp [h0])]
          simp only [CNF.relabel, List.map_cons, List.map_nil, relabel_imp,
            idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val, tableauVarFinEquiv_cellAt_val,
            varCtrlAt, varCellAt, tmSymFinEquiv_val, (tmCtrlFinEquiv tm).apply_symm_apply,
            (tmStackFinEquiv tm).apply_symm_apply, Fin.val_castSucc, Fin.val_succ]
        · rw [dite_eq_right h0, ite_eq_right (by simp [h0])]
          unfold tmSymList enumFromFinEquiv CNF.relabel
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun is _ => ?_
          simp only [Function.comp_apply, relabel_imp, List.map_cons, List.map_nil,
            idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val, tableauVarFinEquiv_cellAt_val,
            varCtrlAt, varCellAt, tmSymFinEquiv_val, (tmCtrlFinEquiv tm).apply_symm_apply,
            (tmStackFinEquiv tm).apply_symm_apply, (tmSymFinEquivK tm outEquiv _).apply_symm_apply,
            Fin.val_castSucc, Fin.val_succ]
      | pop botSym =>
        dsimp only [CellUpdateRule.map]
        by_cases hlt : idx.val + 1 < H + 1
        · rw [dite_eq_left hlt, ite_eq_left (decide_eq_true hlt)]
          unfold tmSymList enumFromFinEquiv CNF.relabel
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun is _ => ?_
          simp only [Function.comp_apply, relabel_imp, List.map_cons, List.map_nil,
            idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val, tableauVarFinEquiv_cellAt_val,
            varCtrlAt, varCellAt, tmSymFinEquiv_val, (tmCtrlFinEquiv tm).apply_symm_apply,
            (tmStackFinEquiv tm).apply_symm_apply, (tmSymFinEquivK tm outEquiv _).apply_symm_apply,
            Fin.val_castSucc, Fin.val_succ]
        · rw [dite_eq_right hlt, ite_eq_right (by simp [hlt])]
          simp only [CNF.relabel, List.map_cons, List.map_nil, relabel_imp,
            idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val, tableauVarFinEquiv_cellAt_val,
            varCtrlAt, varCellAt, tmSymFinEquiv_val, (tmCtrlFinEquiv tm).apply_symm_apply,
            (tmStackFinEquiv tm).apply_symm_apply, Fin.val_castSucc, Fin.val_succ]
      | keep =>
        dsimp only [CellUpdateRule.map]
        unfold tmSymList enumFromFinEquiv CNF.relabel
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun is _ => ?_
        simp only [Function.comp_apply, relabel_imp, List.map_cons, List.map_nil,
          idxV, tmTableauVarIdx, tableauVarFinEquiv_ctrlAt_val, tableauVarFinEquiv_cellAt_val,
          varCtrlAt, varCellAt, tmSymFinEquiv_val, (tmCtrlFinEquiv tm).apply_symm_apply,
          (tmStackFinEquiv tm).apply_symm_apply, (tmSymFinEquivK tm outEquiv _).apply_symm_apply,
          Fin.val_castSucc, Fin.val_succ]
  -- 5. acceptRowCNF
  have h5 : CNF.relabel idxV (acceptRowCNF tm outEquiv W U H) =
      [ [(varCtrlAt S.cCtrl W U S.haltCtrl.val, true)],
        [(varCellAt S.cCtrl (finTotal S.cSym) W U H U 0 (finOffset S.cSym S.k₁)
          S.symOutTrue.val, true)] ] := by
    simp [acceptRowCNF, CNF.relabel, Clause.relabel, idxV, tmTableauVarIdx,
      varCtrlAt, varCellAt, S, toFinVerifierTableauSpec]
  rw [h1, h2a, h2b, h3, h4, h5]

/-- Variable count of the `FinTM2` verifier tableau on instance `a`. -/
noncomputable def tm2TableauNumVars {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) : ℕ :=
  tableauNumVars (tmCtrlCard hV.tm) (finTotal (tmSymCard hV.tm hV.outputAlphabet))
    (p.eval (enc a).length)
    ((verifierMicroTimePoly hV.tm hV.time p).eval (enc a).length)
    ((verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length)

/-- **Cook–Levin `FinTM2` tableau-to-CNF reduction** (`exactLen = true` for exact-length witnesses
`w.length = p(|enc a|)`, or `exactLen = false` for `w.length ≤ p(|enc a|)`). -/
noncomputable def tm2TableauReduceWith {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (exactLen : Bool) (a : α) : CNF ℕ :=
  let W := p.eval (enc a).length
  let U := (verifierMicroTimePoly hV.tm hV.time p).eval (enc a).length
  let H := (verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length
  CNF.relabel (tmTableauVarIdx hV.tm hV.outputAlphabet W U H)
    (tableauCNF hV.tm hV.inputAlphabet hV.outputAlphabet exactLen W U H (frame (enc a)))

/-- Cook–Levin `FinTM2` tableau-to-CNF reduction for exact-length `NP` verifiers. -/
noncomputable def tm2TableauReduce {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) : CNF ℕ :=
  tm2TableauReduceWith hV p true a

/-- Cook–Levin `FinTM2` tableau-to-CNF reduction for bounded-length verifiers (`w.length ≤ p`). -/
noncomputable def tm2TableauBoundedReduce {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) : CNF ℕ :=
  tm2TableauReduceWith hV p false a

/-- **Cook–Levin `FinTM2` tableau-to-3-CNF reduction**: composes `tm2TableauReduce` with clause
splitting (`toThreeSAT`), yielding a polynomial-size 3-CNF formula. -/
noncomputable def tm2Tableau3CNFReduce {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) : CNF ℕ :=
  toThreeSAT (tm2TableauReduce hV p a)

/-- Every variable occurring in `tm2TableauReduceWith hV p exactLen a` is strictly below
`tm2TableauNumVars hV p a`. -/
theorem mem_vars_tm2TableauReduceWith_lt {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (exactLen : Bool) (a : α) {v : ℕ}
    (hv : v ∈ (tm2TableauReduceWith hV p exactLen a).vars) :
    v < tm2TableauNumVars hV p a := by
  unfold tm2TableauReduceWith at hv
  rw [CNF.vars_relabel] at hv
  rcases List.mem_map.mp hv with ⟨x, -, rfl⟩
  exact tmTableauVarIdx_lt hV.tm hV.outputAlphabet _ _ _ x

/-- **Soundness and completeness of `tm2TableauReduceWith`:** for any `TM2ComputableInPolyTime`
verifier (without requiring finite auxiliary stack alphabets!), the tableau CNF is satisfiable iff
some witness of the prescribed length is accepted by `V`. -/
theorem tm2TableauReduceWith_mem_SAT_iff {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (exactLen : Bool) (a : α) :
    tm2TableauReduceWith hV p exactLen a ∈ SAT ↔
      ∃ w : List Bool, (if exactLen then w.length = p.eval (enc a).length
        else w.length ≤ p.eval (enc a).length) ∧ V (a, w) = true := by
  unfold tm2TableauReduceWith
  set W := p.eval (enc a).length
  set L₀ := (inputPairBoundPoly p).eval (enc a).length
  set T := (verifierMacroTimePoly hV.time p).eval (enc a).length
  set D := tmMaxStmtSteps hV.tm
  set U := (verifierMicroTimePoly hV.tm hV.time p).eval (enc a).length
  set H := (verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length
  have hL₀Eq : L₀ = 2 * (enc a).length + 1 + W := by
    simp [L₀, W, inputPairBoundPoly]
  have hUEq : U = T * D := by
    simp [U, T, D, verifierMicroTimePoly]
  have hHEq : H = L₀ + U := by
    simp [H, L₀, U, verifierStackHeightPoly]
  rw [mem_SAT, CNF.satisfiable_relabel (tmTableauVarIdx_injective hV.tm hV.outputAlphabet W U H),
    tableauCNF_satisfiable_iff]
  have hDetRun : ∀ w : List Bool, w.length ≤ W →
      ∃ hSHalt : StackValid hV.tm hV.outputAlphabet
          (haltList hV.tm [hV.outputAlphabet.symm (V (a, w))]).stk,
        (microStep hV.tm hV.outputAlphabet H)^[U]
          (embedTM2Cfg hV.tm hV.outputAlphabet H
            (wordInitCfg hV.tm hV.inputAlphabet (frame (enc a)) w)
            (stackValid_wordInitCfg hV.tm hV.inputAlphabet hV.outputAlphabet (frame (enc a)) w)) =
          embedTM2Cfg hV.tm hV.outputAlphabet H
            (haltList hV.tm [hV.outputAlphabet.symm (V (a, w))]) hSHalt := by
    intro w hwLe
    have hOut := hV.outputsFun (a, w)
    unfold TM2OutputsInTime at hOut
    simp only [encPair_apply, encBits_apply, encBool_apply, Option.map_some, List.map_cons,
      List.map_nil] at hOut
    have hEncLen : (frame (enc a) ++ w).length ≤ L₀ := by
      rw [List.length_append, length_frame, hL₀Eq]
      omega
    have hTimeLe : hV.time.eval (frame (enc a) ++ w).length ≤ T := by
      simp only [T, verifierMacroTimePoly, Polynomial.eval_comp]
      exact Polynomial.eval_mono hV.time hEncLen
    have hsLeT : hOut.steps ≤ T := le_trans hOut.steps_le_m hTimeLe
    have hInitLen : ∀ k : hV.tm.K,
        ((wordInitCfg hV.tm hV.inputAlphabet (frame (enc a)) w).stk k).length ≤ L₀ := by
      let _ := hV.tm.kDecidableEq
      intro k
      unfold wordInitCfg initList
      dsimp only
      by_cases hk : k = hV.tm.k₀
      · subst hk; simpa using hEncLen
      · simp [hk]
    have hHBound : L₀ + T * tmMaxStmtSteps hV.tm ≤ H := by
      change L₀ + T * D ≤ H
      omega
    rw [hUEq]
    exact macro_halt_to_micro_exact hV.tm hV.outputAlphabet H T L₀ hsLeT
      (stackValid_wordInitCfg hV.tm hV.inputAlphabet hV.outputAlphabet (frame (enc a)) w)
      hInitLen hHBound hOut.evals_in_steps rfl
  constructor
  · rintro ⟨w, hwCond, -, hEndCell⟩
    have hwLe : w.length ≤ W := by
      cases exactLen with
      | false => exact hwCond
      | true => exact le_of_eq hwCond
    refine ⟨w, hwCond, ?_⟩
    rcases hDetRun w hwLe with ⟨hSHalt, hEqEnd⟩
    rw [hEqEnd] at hEndCell
    unfold embedTM2Cfg embedStacksToCells at hEndCell
    dsimp only at hEndCell
    have hHaltK1 : (haltList hV.tm [hV.outputAlphabet.symm (V (a, w))]).stk hV.tm.k₁ =
        [hV.outputAlphabet.symm (V (a, w))] := by
      let _ := hV.tm.kDecidableEq
      simp [haltList]
    simp only [hHaltK1, List.length_singleton, Nat.zero_lt_one, dite_eq_left,
      List.getElem_singleton, Option.some.injEq, Subtype.mk.injEq] at hEndCell
    exact hV.outputAlphabet.symm.injective hEndCell
  · rintro ⟨w, hwCond, hVw⟩
    have hwLe : w.length ≤ W := by
      cases exactLen with
      | false => exact hwCond
      | true => exact le_of_eq hwCond
    refine ⟨w, hwCond, ?_⟩
    rcases hDetRun w hwLe with ⟨hSHalt, hEqEnd⟩
    dsimp only
    rw [hEqEnd]
    refine ⟨rfl, ?_⟩
    unfold embedTM2Cfg embedStacksToCells
    dsimp only
    have hHaltK1 : (haltList hV.tm [hV.outputAlphabet.symm (V (a, w))]).stk hV.tm.k₁ =
        [hV.outputAlphabet.symm (V (a, w))] := by
      let _ := hV.tm.kDecidableEq
      simp [haltList]
    simp only [hHaltK1, List.length_singleton, Nat.zero_lt_one, dite_eq_left]
    exact congrArg some (Subtype.ext (by simp [hVw]))

/-- **Soundness and completeness of `tm2TableauReduce` (exact-length witnesses).** -/
theorem tm2TableauReduce_mem_SAT_iff {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) :
    tm2TableauReduce hV p a ∈ SAT ↔
      ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true :=
  tm2TableauReduceWith_mem_SAT_iff hV p true a

/-- **Soundness and completeness of `tm2TableauBoundedReduce` (bounded-length witnesses).** -/
theorem tm2TableauBoundedReduce_mem_SAT_iff {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) :
    tm2TableauBoundedReduce hV p a ∈ SAT ↔
      ∃ w : List Bool, w.length ≤ p.eval (enc a).length ∧ V (a, w) = true :=
  tm2TableauReduceWith_mem_SAT_iff hV p false a

/-- **Soundness and completeness of `tm2Tableau3CNFReduce` (3-CNF reduction).** -/
theorem tm2Tableau3CNFReduce_mem_ThreeSAT_iff {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) :
    tm2Tableau3CNFReduce hV p a ∈ ThreeSAT ↔
      ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true := by
  unfold tm2Tableau3CNFReduce
  rw [mem_ThreeSAT_toThreeSAT_iff, tm2TableauReduce_mem_SAT_iff]

/-- Every clause of `tm2Tableau3CNFReduce hV p a` has width at most `3`. -/
theorem tm2Tableau3CNFReduce_width_le_three {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (a : α) {c : Clause ℕ}
    (hc : c ∈ tm2Tableau3CNFReduce hV p a) : c.length ≤ 3 := by
  unfold tm2Tableau3CNFReduce toThreeSAT at hc
  rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
  simpa using CNF.length_le_three_of_mem_to3CNF hd

/-! ### Explicit polynomial size bounds (variables, clauses, literals, and 3-CNF) -/

/-- Maximum reachable cell alphabet cardinality across all stacks of `tm`. -/
noncomputable def tmMaxOptSymCard (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) : ℕ :=
  let _ := tm.kFin
  Finset.univ.sup fun k : tm.K => tmSymCardK tm outEquiv k

private theorem card_opt_reachSym_le (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (k : tm.K) :
    tmSymCardK tm outEquiv k ≤ tmMaxOptSymCard tm outEquiv := by
  let _ := tm.kFin
  exact Finset.le_sup (f := fun j : tm.K => tmSymCardK tm outEquiv j) (Finset.mem_univ k)

/-- Fixed machine-only upper bound on the width of any clause in `tableauCNF`. -/
noncomputable def tmMaxClauseWidth (tm : FinTM2) (outEquiv : tm.Γ tm.k₁ ≃ Bool) : ℕ :=
  max 3 (max (tmCtrlCard tm) (tmMaxOptSymCard tm outEquiv))

/-- **Explicit polynomial bound on tableau variable count.** -/
theorem tm2TableauNumVars_le_poly {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) :
    ∃ qVars : Polynomial ℕ, ∀ a : α, tm2TableauNumVars hV p a ≤ qVars.eval (enc a).length := by
  let cCtrl := tmCtrlCard hV.tm
  let cSyms := finTotal (tmSymCard hV.tm hV.outputAlphabet)
  let u1 := verifierMicroTimePoly hV.tm hV.time p + Polynomial.C 1
  let h1 := verifierStackHeightPoly hV.tm hV.time p + Polynomial.C 1
  refine ⟨Polynomial.C 2 * p + u1 * Polynomial.C cCtrl + u1 * h1 * Polynomial.C cSyms, fun a => ?_⟩
  unfold tm2TableauNumVars tableauNumVars
  dsimp only [cCtrl, cSyms, u1, h1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

private theorem length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (B : ℕ)
    (hB : ∀ a ∈ l, (g a).length ≤ B) : (l.flatMap g).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hHd := hB hd List.mem_cons_self
    have hTl := ih (fun a ha => hB a (List.mem_cons_of_mem _ ha))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (tl.length * B) B]
    exact Nat.add_le_add hHd hTl

private theorem length_exactlyOne_le {V : Type*} [DecidableEq V] (vs : List V) :
    (CNF.exactlyOne vs).length ≤ 1 + vs.length * vs.length := by
  unfold CNF.exactlyOne CNF.atLeastOne CNF.atMostOne
  simp only [List.length_append, List.length_singleton]
  refine Nat.add_le_add_left ?_ 1
  refine length_flatMap_le vs _ vs.length fun x _ => ?_
  rw [List.length_map]
  exact List.length_filter_le _ _

private theorem width_exactlyOne_le {V : Type*} [DecidableEq V] (vs : List V) {c : Clause V}
    (hc : c ∈ CNF.exactlyOne vs) : c.length ≤ max 2 vs.length := by
  unfold CNF.exactlyOne CNF.atLeastOne CNF.atMostOne at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain rfl := List.mem_singleton.mp h1
    simp
  · simp only [List.mem_flatMap, List.mem_map] at h2
    rcases h2 with ⟨_, _, _, _, rfl⟩
    simp

/-- Every clause of `tm2TableauReduceWith hV p exactLen a` has width bounded by the machine
constant `tmMaxClauseWidth hV.tm hV.outputAlphabet`. -/
theorem tm2TableauReduceWith_clause_width_le {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (exactLen : Bool) (a : α) {c : Clause ℕ}
    (hc : c ∈ tm2TableauReduceWith hV p exactLen a) :
    c.length ≤ tmMaxClauseWidth hV.tm hV.outputAlphabet := by
  unfold tm2TableauReduceWith at hc
  rcases List.mem_map.mp hc with ⟨C, hC, rfl⟩
  rw [Clause.length_relabel]
  let cCtrl := tmCtrlCard hV.tm
  let cSym := tmMaxOptSymCard hV.tm hV.outputAlphabet
  let M := tmMaxClauseWidth hV.tm hV.outputAlphabet
  have h3M : 3 ≤ M := le_max_left 3 _
  unfold tableauCNF at hC
  simp only [List.mem_append] at hC
  rcases hC with (((hPre | hOH) | hInit) | hStep) | hAcc
  · unfold witPrefixCNF at hPre
    rcases List.mem_append.mp hPre with hPre1 | hPre2
    · rcases List.mem_map.mp hPre1 with ⟨j, _, rfl⟩
      by_cases hj : j.val + 1 < p.eval (enc a).length
      · rw [dite_eq_left hj]; simp [Clause.imp, Clause.impLits]; omega
      · rw [dite_eq_right hj]; simp; omega
    · cases exactLen
      · simp at hPre2
      · by_cases hW : 0 < p.eval (enc a).length
        · simp only [↓reduceIte, dite_eq_left hW, List.mem_singleton] at hPre2
          subst hPre2; simp; omega
        · simp [hW] at hPre2
  · let _ := Classical.decEq (TMTableauVar hV.tm hV.outputAlphabet (p.eval (enc a).length)
      ((verifierMicroTimePoly hV.tm hV.time p).eval (enc a).length)
      ((verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length))
    unfold oneHotTableauCNF at hOH
    dsimp only at hOH
    simp only [List.mem_append, List.mem_flatMap] at hOH
    rcases hOH with ⟨t, _, hCOH⟩ | ⟨t, _, k, _, idx, _, hCeOH⟩
    · have hw := width_exactlyOne_le _ hCOH
      rw [List.length_map, length_tmCtrlList] at hw
      exact le_trans hw (max_le (by omega) (le_trans (le_max_left cCtrl cSym) (le_max_right 3 _)))
    · have hw := width_exactlyOne_le _ hCeOH
      rw [List.length_map, length_tmSymList] at hw
      have hSymLe := card_opt_reachSym_le hV.tm hV.outputAlphabet k
      exact le_trans hw (max_le (by omega)
        (le_trans hSymLe (le_trans (le_max_right cCtrl cSym) (le_max_right 3 _))))
  · unfold initRowCNF at hInit
    simp only [List.mem_append] at hInit
    rcases hInit with (hIC | hIK0) | hIOth
    · obtain rfl := List.mem_singleton.mp hIC; simp; omega
    · rcases List.mem_flatMap.mp hIK0 with ⟨idx, _, hBr⟩
      by_cases hx : idx.val < (frame (enc a)).length
      · rw [dite_eq_left hx] at hBr; obtain rfl := List.mem_singleton.mp hBr; simp; omega
      · rw [dite_eq_right hx] at hBr
        by_cases hw : idx.val - (frame (enc a)).length < p.eval (enc a).length
        · rw [dite_eq_left hw] at hBr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hBr
          rcases hBr with rfl | rfl | rfl <;> (simp; omega)
        · rw [dite_eq_right hw] at hBr; obtain rfl := List.mem_singleton.mp hBr; simp; omega
    · rcases List.mem_flatMap.mp hIOth with ⟨k, _, hMap⟩
      rcases List.mem_map.mp hMap with ⟨idx, _, rfl⟩
      simp; omega
  · rcases List.mem_flatMap.mp hStep with ⟨st, _, hSt⟩
    unfold stepTransitionCNF at hSt
    rcases List.mem_append.mp hSt with hCT | hCeT
    · rcases List.mem_flatMap.mp hCT with ⟨ctrl, _, hMap⟩
      rcases List.mem_map.mp hMap with ⟨top, _, rfl⟩
      simp [Clause.imp, Clause.impLits]; omega
    · rcases List.mem_flatMap.mp hCeT with ⟨ctrl, _, hK⟩
      rcases List.mem_flatMap.mp hK with ⟨k', _, hI⟩
      rcases List.mem_flatMap.mp hI with ⟨idx, _, hRule⟩
      cases hR : ctrlCellRule hV.tm hV.outputAlphabet ctrl k' with
      | push topSym =>
        rw [hR] at hRule
        dsimp only at hRule
        by_cases h0 : idx.val = 0
        · rw [dite_eq_left h0] at hRule; obtain rfl := List.mem_singleton.mp hRule
          simp [Clause.imp, Clause.impLits]; omega
        · rw [dite_eq_right h0] at hRule
          rcases List.mem_map.mp hRule with ⟨sym, _, rfl⟩
          simp [Clause.imp, Clause.impLits]; omega
      | pop botSym =>
        rw [hR] at hRule
        dsimp only at hRule
        by_cases hlt :
            idx.val + 1 < (verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length + 1
        · rw [dite_eq_left hlt] at hRule
          rcases List.mem_map.mp hRule with ⟨sym, _, rfl⟩
          simp [Clause.imp, Clause.impLits]; omega
        · rw [dite_eq_right hlt] at hRule; obtain rfl := List.mem_singleton.mp hRule
          simp [Clause.imp, Clause.impLits]; omega
      | keep =>
        rw [hR] at hRule
        dsimp only at hRule
        rcases List.mem_map.mp hRule with ⟨sym, _, rfl⟩
        simp [Clause.imp, Clause.impLits]; omega
  · unfold acceptRowCNF at hAcc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hAcc
    rcases hAcc with rfl | rfl <;> (simp; omega)

/-- **Explicit polynomial bounds on tableau CNF clause count and total literal count.** -/
theorem tm2TableauReduceWith_size_le_poly {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (exactLen : Bool) :
    ∃ qClauses qLits : Polynomial ℕ,
      (∀ a : α, (tm2TableauReduceWith hV p exactLen a).length ≤ qClauses.eval (enc a).length) ∧
      (∀ a : α,
        (tm2TableauReduceWith hV p exactLen a).vars.length ≤ qLits.eval (enc a).length) := by
  let cK := tmStackCard hV.tm
  let cCtrl := tmCtrlCard hV.tm
  let cSym := tmMaxOptSymCard hV.tm hV.outputAlphabet
  let M := tmMaxClauseWidth hV.tm hV.outputAlphabet
  let uPoly := verifierMicroTimePoly hV.tm hV.time p
  let u1 := uPoly + Polynomial.C 1
  let h1 := verifierStackHeightPoly hV.tm hV.time p + Polynomial.C 1
  let qClauses : Polynomial ℕ :=
    (p + Polynomial.C 1) +
    u1 * Polynomial.C (1 + cCtrl * cCtrl) +
    u1 * h1 * Polynomial.C (cK * (1 + cSym * cSym)) +
    (Polynomial.C 1 + Polynomial.C (3 + cK) * h1) +
    uPoly * (Polynomial.C (cCtrl * cSym) + h1 * Polynomial.C (cCtrl * cK * (1 + cSym))) +
    Polynomial.C 2
  have hClauses :
      ∀ a : α, (tm2TableauReduceWith hV p exactLen a).length ≤ qClauses.eval (enc a).length := by
    intro a
    unfold tm2TableauReduceWith
    rw [CNF.relabel, List.length_map]
    dsimp only [qClauses, uPoly, u1, h1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    set W := p.eval (enc a).length
    set U := (verifierMicroTimePoly hV.tm hV.time p).eval (enc a).length
    set H := (verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length
    unfold tableauCNF
    simp only [List.length_append]
    have b1 : (witPrefixCNF hV.tm hV.outputAlphabet exactLen W U H).length ≤ W + 1 := by
      unfold witPrefixCNF
      rw [List.length_append, List.length_map]
      have h1a : ((List.finRange W).filter (fun j => decide (j.val + 1 < W))).length ≤ W :=
        le_trans (List.length_filter_le _ _) (by simp)
      have h1b : (if exactLen then
          if hW : 0 < W then [[(TableauVar.witPresent ⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩, true)]]
          else ([] : CNF (TMTableauVar hV.tm hV.outputAlphabet W U H))
        else []).length ≤ 1 := by
        cases exactLen
        · simp
        · by_cases hW : 0 < W <;> simp [hW]
      omega
    have b2 : (oneHotTableauCNF hV.tm hV.outputAlphabet W U H).length ≤
        (U + 1) * (1 + cCtrl * cCtrl) + (U + 1) * (H + 1) * (cK * (1 + cSym * cSym)) := by
      let _ := Classical.decEq (TMTableauVar hV.tm hV.outputAlphabet W U H)
      unfold oneHotTableauCNF
      rw [List.length_append]
      refine Nat.add_le_add ?_ ?_
      · refine le_trans (length_flatMap_le (List.finRange (U + 1)) _ (1 + cCtrl * cCtrl)
            fun t _ => ?_) (by simp)
        simpa [cCtrl] using length_exactlyOne_le ((tmCtrlList hV.tm).map (TableauVar.ctrlAt t))
      · have hAssoc : (U + 1) * (cK * ((H + 1) * (1 + cSym * cSym))) =
            (U + 1) * (H + 1) * (cK * (1 + cSym * cSym)) := by ring
        rw [← hAssoc]
        refine le_trans (length_flatMap_le (List.finRange (U + 1)) _
            (cK * ((H + 1) * (1 + cSym * cSym))) fun t _ => ?_) (by simp)
        refine le_trans (length_flatMap_le (tmStackList hV.tm) _
            ((H + 1) * (1 + cSym * cSym)) fun k _ => ?_) (by rw [length_tmStackList])
        refine le_trans (length_flatMap_le (List.finRange (H + 1)) _
            (1 + cSym * cSym) fun idx _ => ?_) (by simp)
        have hoh := length_exactlyOne_le
          ((tmSymList hV.tm hV.outputAlphabet k).map fun s =>
            (TableauVar.cellAt t k idx s : TMTableauVar hV.tm hV.outputAlphabet W U H))
        rw [List.length_map, length_tmSymList] at hoh
        have hcs := card_opt_reachSym_le hV.tm hV.outputAlphabet k
        have hcs2 := Nat.mul_le_mul hcs hcs
        exact le_trans hoh (Nat.add_le_add_left hcs2 1)
    have b3 : (initRowCNF hV.tm hV.inputAlphabet hV.outputAlphabet W U H (frame (enc a))).length ≤
        1 + (3 + cK) * (H + 1) := by
      unfold initRowCNF
      simp only [List.length_append, List.length_singleton]
      have hDistr : 1 + (3 + cK) * (H + 1) = 1 + (H + 1) * 3 + cK * (H + 1) := by ring
      rw [hDistr]
      refine Nat.add_le_add (Nat.add_le_add (le_refl 1) ?_) ?_
      · refine le_trans (length_flatMap_le (List.finRange (H + 1)) _ 3 fun idx _ => ?_) (by simp)
        by_cases hx : idx.val < (frame (enc a)).length
        · rw [dite_eq_left hx]; simp
        · rw [dite_eq_right hx]
          by_cases hw : idx.val - (frame (enc a)).length < W
          · rw [dite_eq_left hw]; simp
          · rw [dite_eq_right hw]; simp
      · have hFilt : ((tmStackList hV.tm).filter (fun k => decide (k ≠ hV.tm.k₀))).length ≤ cK :=
          le_trans (List.length_filter_le _ _) (by rw [length_tmStackList])
        refine le_trans (length_flatMap_le _ _ (H + 1) (fun _ _ => by simp)) ?_
        exact Nat.mul_le_mul_right (H + 1) hFilt
    have b4 : ((List.finRange U).flatMap
        (stepTransitionCNF hV.tm hV.outputAlphabet W U H)).length ≤
        U * (cCtrl * cSym + (H + 1) * (cCtrl * cK * (1 + cSym))) := by
      refine le_trans (length_flatMap_le (List.finRange U) _
        (cCtrl * cSym + (H + 1) * (cCtrl * cK * (1 + cSym))) fun st _ => ?_) (by simp)
      unfold stepTransitionCNF
      rw [List.length_append]
      have hRearr : cCtrl * (cK * ((H + 1) * (1 + cSym))) =
          (H + 1) * (cCtrl * cK * (1 + cSym)) := by ring
      rw [← hRearr]
      refine Nat.add_le_add ?_ ?_
      · refine le_trans (length_flatMap_le (tmCtrlList hV.tm) _ cSym fun ctrl _ => ?_)
            (by rw [length_tmCtrlList])
        rw [List.length_map, length_tmSymList]
        exact card_opt_reachSym_le hV.tm hV.outputAlphabet _
      · refine le_trans (length_flatMap_le (tmCtrlList hV.tm) _
            (cK * ((H + 1) * (1 + cSym))) fun ctrl _ => ?_) (by rw [length_tmCtrlList])
        refine le_trans (length_flatMap_le (tmStackList hV.tm) _
            ((H + 1) * (1 + cSym)) fun k' _ => ?_) (by rw [length_tmStackList])
        refine le_trans (length_flatMap_le (List.finRange (H + 1)) _
            (1 + cSym) fun idx _ => ?_) (by simp)
        cases ctrlCellRule hV.tm hV.outputAlphabet ctrl k' with
        | push _ =>
          dsimp only
          by_cases h0 : idx.val = 0
          · rw [dite_eq_left h0]; simp
          · rw [dite_eq_right h0, List.length_map, length_tmSymList]
            have := card_opt_reachSym_le hV.tm hV.outputAlphabet k'; omega
        | pop _ =>
          dsimp only
          by_cases hlt : idx.val + 1 < H + 1
          · rw [dite_eq_left hlt, List.length_map, length_tmSymList]
            have := card_opt_reachSym_le hV.tm hV.outputAlphabet k'; omega
          · rw [dite_eq_right hlt]; simp
        | keep =>
          dsimp only
          rw [List.length_map, length_tmSymList]
          have := card_opt_reachSym_le hV.tm hV.outputAlphabet k'; omega
    have b5 : (acceptRowCNF hV.tm hV.outputAlphabet W U H).length = 2 := rfl
    omega
  refine ⟨qClauses, Polynomial.C M * qClauses, hClauses, fun a => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  exact le_trans
    (CNF.length_vars_le_mul_length fun _ hc =>
      tm2TableauReduceWith_clause_width_le hV p exactLen a hc)
    (Nat.mul_le_mul_left M (hClauses a))

/-- **Explicit polynomial bounds on 3-CNF tableau clause count and total literal count.** -/
theorem tm2Tableau3CNFReduce_size_le_poly {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) :
    ∃ qClauses qLits : Polynomial ℕ,
      (∀ a : α, (tm2Tableau3CNFReduce hV p a).length ≤ qClauses.eval (enc a).length) ∧
      (∀ a : α, (tm2Tableau3CNFReduce hV p a).vars.length ≤ qLits.eval (enc a).length) := by
  rcases tm2TableauReduceWith_size_le_poly hV p true with ⟨qC, -, hC, -⟩
  let M := tmMaxClauseWidth hV.tm hV.outputAlphabet
  have hLen3 : ∀ a : α, (tm2Tableau3CNFReduce hV p a).length ≤
      (qC * Polynomial.C M).eval (enc a).length := by
    intro a
    unfold tm2Tableau3CNFReduce toThreeSAT
    rw [CNF.relabel, List.length_map, CNF.length_to3CNF]
    have hMapLe :
        ((tm2TableauReduce hV p a).map fun c => max 1 (c.length - 2)).sum ≤
          (tm2TableauReduce hV p a).length * M := by
      have hEach : ∀ c ∈ tm2TableauReduce hV p a, max 1 (c.length - 2) ≤ M := by
        intro c hc
        have hw := tm2TableauReduceWith_clause_width_le hV p true a hc
        have h3M : 3 ≤ M := le_max_left 3 _
        omega
      have hSum := List.sum_le_length_nsmul
        ((tm2TableauReduce hV p a).map fun c => max 1 (c.length - 2)) M
        (by
          intro n hn
          rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
          exact hEach c hc)
      simpa [smul_eq_mul] using hSum
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact le_trans hMapLe (Nat.mul_le_mul_right M (hC a))
  refine ⟨qC * Polynomial.C M, Polynomial.C 3 * (qC * Polynomial.C M), hLen3, fun a => ?_⟩
  have h3 := hLen3 a
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h3 ⊢
  exact le_trans
    (CNF.length_vars_le_mul_length fun _ hc => tm2Tableau3CNFReduce_width_le_three hV p a hc)
    (Nat.mul_le_mul_left 3 h3)

/-! ### Polynomial-time computability of the verifier tableau reductions -/

/-- **Polynomial-time computability of `tm2TableauReduceWith`:** for any `FinTM2` verifier `hV`
and witness polynomial `p`, the tableau-to-CNF reduction is computable in polynomial time. -/
theorem computableInPolyTime_tm2TableauReduceWith {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) (exactLen : Bool) :
    ComputableInPolyTime (tm2TableauReduceWith hV p exactLen) enc encCNF := by
  let S := toFinVerifierTableauSpec hV.tm hV.inputAlphabet hV.outputAlphabet exactLen
  have hParams : ComputableInPolyTime
      (fun a : α => (frame (enc a), p.eval (enc a).length,
        (verifierMicroTimePoly hV.tm hV.time p).eval (enc a).length,
        (verifierStackHeightPoly hV.tm hV.time p).eval (enc a).length))
      enc encTableauParams := by
    unfold encTableauParams
    fun_prop
  have hComp := (computableInPolyTime_specTableauCNF S).comp hParams
  exact hComp.of_enc_eq fun a => by
    simp only [Function.comp_apply, tm2TableauReduceWith, S]
    exact congrArg encCNF (relabel_tableauCNF_eq_specTableauCNF hV.tm hV.inputAlphabet
      hV.outputAlphabet exactLen _ _ _ (frame (enc a)))

/-- **Polynomial-time computability of `tm2TableauReduce`.** -/
theorem computableInPolyTime_tm2TableauReduce {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) :
    ComputableInPolyTime (tm2TableauReduce hV p) enc encCNF :=
  computableInPolyTime_tm2TableauReduceWith hV p true

/-- **Polynomial-time computability of `tm2Tableau3CNFReduce` (3-CNF reduction).** -/
theorem computableInPolyTime_tm2Tableau3CNFReduce {α : Type} {V : α × List Bool → Bool}
    {enc : α ↪ List Bool}
    (hV : TM2ComputableInPolyTime (encPair enc encBits) encBool V)
    (p : Polynomial ℕ) :
    ComputableInPolyTime (tm2Tableau3CNFReduce hV p) enc encCNF :=
  computableInPolyTime_toThreeSAT.comp (computableInPolyTime_tm2TableauReduce hV p)

/-! ## 8. Unconditional `NP`-Completeness of `SAT` & `3-SAT`, and `coNP`-Completeness of `UNSAT` -/

/-- **Cook–Levin `NP`-hardness of `SAT` via `FinTM2` computation tableaux:** every problem in `NP`
reduces in polynomial time to `SAT` through `tm2TableauReduce`. -/
theorem SAT_npHard : NPHard encCNF SAT := by
  intro α enc A hA
  obtain ⟨p, V, hVPoly, hVer⟩ := mem_NP.mp hA
  obtain ⟨hV, -⟩ := hVPoly.exists_tm2ComputableInPolyTime
  exact ⟨tm2TableauReduce hV p, computableInPolyTime_tm2TableauReduce hV p,
    fun a => (hVer a).trans (tm2TableauReduce_mem_SAT_iff hV p a).symm⟩

/-- **Cook–Levin theorem (`SAT`):** Boolean CNF satisfiability is `NP`-complete. -/
theorem SAT_npComplete : NPComplete encCNF SAT :=
  ⟨SAT.mem_NP, SAT_npHard⟩

/-- **Cook–Levin `NP`-hardness of `3-SAT` via 3-CNF tableaux:** every problem in `NP` reduces in
polynomial time to `ThreeSAT` through `tm2Tableau3CNFReduce`. -/
theorem ThreeSAT_npHard : NPHard encCNF ThreeSAT := by
  intro α enc A hA
  obtain ⟨p, V, hVPoly, hVer⟩ := mem_NP.mp hA
  obtain ⟨hV, -⟩ := hVPoly.exists_tm2ComputableInPolyTime
  exact ⟨tm2Tableau3CNFReduce hV p, computableInPolyTime_tm2Tableau3CNFReduce hV p,
    fun a => (hVer a).trans (tm2Tableau3CNFReduce_mem_ThreeSAT_iff hV p a).symm⟩

/-- **Cook–Levin theorem (`3-SAT`):** 3-CNF Boolean satisfiability is `NP`-complete. -/
theorem ThreeSAT_npComplete : NPComplete encCNF ThreeSAT :=
  ⟨ThreeSAT.mem_NP, ThreeSAT_npHard⟩

/-- **`coNP`-completeness of `UNSAT`:** Boolean CNF unsatisfiability is `coNP`-complete. -/
theorem UNSAT_coNPComplete : coNPComplete encCNF UNSAT :=
  compl_SAT ▸ SAT_npComplete.compl

/-- `SAT ∈ P` if and only if `P = NP` for every encoding of instances. -/
theorem SAT_mem_P_iff_P_eq_NP :
    SAT ∈ P encCNF ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  SAT_npComplete.mem_P_iff

/-- `ThreeSAT ∈ P` if and only if `P = NP` for every encoding of instances. -/
theorem ThreeSAT_mem_P_iff_P_eq_NP :
    ThreeSAT ∈ P encCNF ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  ThreeSAT_npComplete.mem_P_iff

/-- `SAT ∈ P` if and only if `ThreeSAT ∈ P`. -/
theorem SAT_mem_P_iff_ThreeSAT_mem_P :
    SAT ∈ P encCNF ↔ ThreeSAT ∈ P encCNF :=
  SAT_npComplete.mem_P_iff_mem_P ThreeSAT_npComplete

/-- `UNSAT ∈ NP` if and only if `NP = coNP` for every encoding of instances. -/
theorem UNSAT_mem_NP_iff_NP_eq_coNP :
    UNSAT ∈ NP encCNF ↔ ∀ {α : Type} (enc : α ↪ List Bool), NP enc = coNP enc := by
  rw [NP_eq_coNP_iff_coNP_subset_NP]
  refine ⟨fun hUNSAT α enc A hA => ?_, fun hAll => hAll encCNF UNSAT_coNPComplete.1⟩
  obtain ⟨f, hf, hred⟩ := UNSAT_coNPComplete.2 enc A hA
  exact PolyTimeReducible.mem_NP ⟨f, hf, hred⟩ hUNSAT

/-! ## 9. Concrete Positive and Negative Non-Vacuity Witnesses -/

/-- Concrete 2-stack `FinTM2` that drains its input stack `false`, pushes a fixed bit `b` onto its
output stack `true`, and halts cleanly in `|input| + 1` steps. -/
def drainConstTM (b : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun () =>
    .pop false (fun _ o => o)
      (.branch Option.isSome
        (.goto fun _ => ())
        (.push true (fun _ => b) (.load (fun _ => none) .halt)))

private def drainConstStk (inp out : List Bool) : Bool → List Bool
  | false => inp
  | true => out

private theorem drainConstTM_run (b : Bool) :
    ∀ (inp : List Bool) (v : Option Bool),
      (flip bind (drainConstTM b).step)^[inp.length + 1]
        (some ⟨some (), v, drainConstStk inp []⟩) =
        some (haltList (drainConstTM b) [b])
  | [], v => by
    simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip]
    change some ⟨none, none,
      Function.update (Function.update (drainConstStk [] []) false []) true [b]⟩ =
      some (haltList (drainConstTM b) [b])
    congr 1
    unfold haltList drainConstTM
    congr 1
    funext k
    cases k <;> rfl
  | a :: tl, v => by
    have hIter :
        (flip bind (drainConstTM b).step)^[(a :: tl).length + 1]
          (some ⟨some (), v, drainConstStk (a :: tl) []⟩) =
        (flip bind (drainConstTM b).step)^[tl.length + 1]
          (flip bind (drainConstTM b).step (some ⟨some (), v, drainConstStk (a :: tl) []⟩)) :=
      Function.iterate_succ_apply (flip bind (drainConstTM b).step) (tl.length + 1) _
    have hStep : flip bind (drainConstTM b).step
        (some ⟨some (), v, drainConstStk (a :: tl) []⟩) =
        some ⟨some (), some a, drainConstStk tl []⟩ := by
      change (some ⟨some (), some a,
        Function.update (drainConstStk (a :: tl) []) false tl⟩ : Option (drainConstTM b).Cfg) = _
      congr 2
      funext k
      cases k <;> rfl
    exact hIter.trans ((congrArg _ hStep).trans (drainConstTM_run b tl (some a)))

/-- Explicit `TM2ComputableInPolyTime` certificate for the constant Boolean verifier `fun _ => b`
using `drainConstTM b`. -/
noncomputable def drainConstVerifier (b : Bool) :
    TM2ComputableInPolyTime (encPair encBits encBits) encBool
      (fun _ : List Bool × List Bool => b) where
  tm := drainConstTM b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 1
  outputsFun x := by
    refine ⟨⟨(encPair encBits encBits x).length + 1, ?_⟩, ?_⟩
    · have hInit : initList (drainConstTM b) ((encPair encBits encBits x).map id) =
          ⟨some (), none, drainConstStk (encPair encBits encBits x) []⟩ := by
        unfold initList drainConstTM
        congr 1
        funext k
        cases k <;> simp [drainConstStk]
      exact (congrArg
        (fun c => (flip bind (drainConstTM b).step)^[
          (encPair encBits encBits x).length + 1] (some c)) hInit).trans
        (drainConstTM_run b (encPair encBits encBits x) none)
    · simp

/-- Concrete positive non-vacuity witness: the CNF and 3-CNF tableaux of `drainConstVerifier true`
are both satisfiable. -/
theorem drainConstVerifier_true_tableau_sat (x : List Bool) :
    tm2TableauReduce (drainConstVerifier true) (Polynomial.C 1) x ∈ SAT ∧
      tm2Tableau3CNFReduce (drainConstVerifier true) (Polynomial.C 1) x ∈ ThreeSAT := by
  rw [tm2TableauReduce_mem_SAT_iff, tm2Tableau3CNFReduce_mem_ThreeSAT_iff]
  exact ⟨⟨[false], by simp, rfl⟩, ⟨[false], by simp, rfl⟩⟩

/-- Concrete negative non-vacuity witness: the CNF and 3-CNF tableaux of `drainConstVerifier false`
are both unsatisfiable. -/
theorem drainConstVerifier_false_tableau_unsat (x : List Bool) :
    tm2TableauReduce (drainConstVerifier false) (Polynomial.C 1) x ∉ SAT ∧
      tm2Tableau3CNFReduce (drainConstVerifier false) (Polynomial.C 1) x ∉ ThreeSAT := by
  rw [tm2TableauReduce_mem_SAT_iff, tm2Tableau3CNFReduce_mem_ThreeSAT_iff]
  constructor <;> rintro ⟨_, _, h⟩ <;> exact Bool.false_ne_true h

/-- Concrete self-reduction non-vacuity witness on `SAT.verifier`: instantiating
`tm2TableauReduce` and `tm2Tableau3CNFReduce` on a `FinTM2` verifier for `SAT` accepts the empty
formula `[]` and rejects both `[[]]` and `[[(0, true)], [(0, false)]]`. -/
theorem satVerifier_tableau_nonvacuous :
    ∃ hV : TM2ComputableInPolyTime (encPair encCNF encBits) encBool SAT.verifier,
      tm2TableauReduce hV Polynomial.X ([] : CNF ℕ) ∈ SAT ∧
      tm2Tableau3CNFReduce hV Polynomial.X ([] : CNF ℕ) ∈ ThreeSAT ∧
      tm2TableauReduce hV Polynomial.X ([[]] : CNF ℕ) ∉ SAT ∧
      tm2Tableau3CNFReduce hV Polynomial.X ([[]] : CNF ℕ) ∉ ThreeSAT ∧
      tm2TableauReduce hV Polynomial.X ([[(0, true)], [(0, false)]] : CNF ℕ) ∉ SAT := by
  obtain ⟨hV, -⟩ := SAT.computableInPolyTime_verifier.exists_tm2ComputableInPolyTime
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tm2TableauReduce_mem_SAT_iff, ← SAT.isVerifier []]
    exact ⟨fun _ => false, rfl⟩
  · rw [tm2Tableau3CNFReduce_mem_ThreeSAT_iff, ← SAT.isVerifier []]
    exact ⟨fun _ => false, rfl⟩
  · rw [tm2TableauReduce_mem_SAT_iff, ← SAT.isVerifier [[]]]
    rintro ⟨σ, hσ⟩
    simp at hσ
  · rw [tm2Tableau3CNFReduce_mem_ThreeSAT_iff, ← SAT.isVerifier [[]]]
    rintro ⟨σ, hσ⟩
    simp at hσ
  · rw [tm2TableauReduce_mem_SAT_iff, ← SAT.isVerifier [[(0, true)], [(0, false)]]]
    rintro ⟨σ, hσ⟩
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hσ
    cases h0 : σ 0 <;> simp [h0] at hσ

/-- Concrete computable `FinVerifierTableauSpec` witness exercising `specTableauCNF` directly. -/
def trivialFinTableauSpec : FinVerifierTableauSpec where
  cK := 1
  k₀ := 0
  k₁ := 0
  cCtrl := 1
  initCtrl := 0
  haltCtrl := 0
  cSym := fun _ => 1
  symInFalse := 0
  symInTrue := 0
  symNone := fun _ => 0
  symOutTrue := 0
  readStack := fun _ => 0
  nextCtrl := fun _ _ => 0
  cellRule := fun _ _ => .keep
  exactLen := true

/-- Non-vacuity witness for the computable specification compiler: `specTableauCNF` emits a
nonempty formula whose `toThreeSAT` translation has clause width at most `3`. -/
theorem specTableauCNF_nonvacuous :
    0 < (specTableauCNF trivialFinTableauSpec [] 1 1 2).length ∧
      ∀ c ∈ toThreeSAT (specTableauCNF trivialFinTableauSpec [] 1 1 2), c.length ≤ 3 := by
  refine ⟨?_, fun c hc => ?_⟩
  · simp [specTableauCNF, trivialFinTableauSpec]
  · unfold toThreeSAT at hc
    rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    simpa using CNF.length_le_three_of_mem_to3CNF hd

end Cslib.Complexity.CookLevinTableau
