/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.PV
import Mathlib.Tactic.Linarith

/-!
# Bounded Quantifier Hierarchy over PV

This module formalizes first-order bounded-arithmetic formulas over the language of `PV`, the
standard bounded quantifier hierarchy (`Σ^b_0 = Π^b_0`, `Σ^b_k`, `Π^b_k`), and the polynomial-time
decidability of all sharply bounded (`Σ^b_0`) predicates.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.Formula`: first-order formulas with equality, ordering,
  propositional connectives, bounded quantifiers (`∃ y ≤ b`, `∀ y ≤ b`), and sharply bounded
  quantifiers (`∃ y ≤ |b|`, `∀ y ≤ |b|`).
* `Cslib.Logic.BoundedArithmetic.Formula.Holds`: standard truth semantics in `ℕ`.
* `Cslib.Logic.BoundedArithmetic.IsOpen`: quantifier-free formulas.
* `Cslib.Logic.BoundedArithmetic.IsSharplyBounded`: sharply bounded (`Σ^b_0 = Π^b_0`) formulas.
* `Cslib.Logic.BoundedArithmetic.IsSigmaB`, `Cslib.Logic.BoundedArithmetic.IsPiB`: the mutually
  inductive bounded quantifier hierarchy `Σ^b_k` and `Π^b_k`.
* `Cslib.Logic.BoundedArithmetic.sbSearch`: bounded linear search over `0, ..., |b|`.

## Main results

* `Cslib.Logic.BoundedArithmetic.isSigmaB_zero_iff` and `.isPiB_zero_iff`: `Σ^b_0` and `Π^b_0`
  coincide with `IsSharplyBounded`.
* `Cslib.Logic.BoundedArithmetic.IsSigmaB.mono` and `.IsPiB.mono`: monotonicity of the hierarchy
  (`Σ^b_j ⊆ Σ^b_k` for `j ≤ k`).
* `Cslib.Logic.BoundedArithmetic.IsSharplyBounded.exists_pv_decider`: every sharply bounded
  formula is decided by a `PVFunc`.
* `Cslib.Logic.BoundedArithmetic.IsSharplyBounded.computableInPolyTime_decider`: every sharply
  bounded formula is decidable in polynomial time on a multi-tape Turing machine.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Turing.MultiTapeTM

/-! ### Bounded-arithmetic formulas and semantics -/

/-- First-order bounded-arithmetic formulas over `PVTerm` with `n` free variables.
In `bExists b φ`, `bForall b φ`, `sbExists b φ`, and `sbForall b φ`, the bound term `b : PVTerm n`
does not depend on the bound variable, which is index `0` in `φ : Formula (n + 1)`. -/
inductive Formula : ℕ → Type where
  /-- Equality `s = t`. -/
  | eq {n : ℕ} (s t : PVTerm n) : Formula n
  /-- Ordering `s ≤ t`. -/
  | le {n : ℕ} (s t : PVTerm n) : Formula n
  /-- Falsity `⊥`. -/
  | bot {n : ℕ} : Formula n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : Formula n) : Formula n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : Formula n) : Formula n
  /-- Implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : Formula n) : Formula n
  /-- Bounded existential quantifier `∃ y ≤ b, φ(y)`. -/
  | bExists {n : ℕ} (b : PVTerm n) (φ : Formula (n + 1)) : Formula n
  /-- Bounded universal quantifier `∀ y ≤ b, φ(y)`. -/
  | bForall {n : ℕ} (b : PVTerm n) (φ : Formula (n + 1)) : Formula n
  /-- Sharply bounded existential quantifier `∃ y ≤ |b|, φ(y)`. -/
  | sbExists {n : ℕ} (b : PVTerm n) (φ : Formula (n + 1)) : Formula n
  /-- Sharply bounded universal quantifier `∀ y ≤ |b|, φ(y)`. -/
  | sbForall {n : ℕ} (b : PVTerm n) (φ : Formula (n + 1)) : Formula n

namespace Formula

/-- Truth `⊤` defined as `0 = 0`. -/
def top {n : ℕ} : Formula n := .eq .zero .zero

/-- Negation `¬φ` defined as `φ → ⊥`. -/
def neg {n : ℕ} (φ : Formula n) : Formula n := .imp φ .bot

/-- Standard truth semantics of `Formula n` in `ℕ`. -/
def Holds : {n : ℕ} → (Fin n → ℕ) → Formula n → Prop
  | _, env, .eq s t => s.eval env = t.eval env
  | _, env, .le s t => s.eval env ≤ t.eval env
  | _, _, .bot => False
  | _, env, .and φ ψ => φ.Holds env ∧ ψ.Holds env
  | _, env, .or φ ψ => φ.Holds env ∨ ψ.Holds env
  | _, env, .imp φ ψ => φ.Holds env → ψ.Holds env
  | _, env, .bExists b φ => ∃ y ≤ b.eval env, φ.Holds (Fin.cons y env)
  | _, env, .bForall b φ => ∀ y ≤ b.eval env, φ.Holds (Fin.cons y env)
  | _, env, .sbExists b φ => ∃ y ≤ (b.eval env).size, φ.Holds (Fin.cons y env)
  | _, env, .sbForall b φ => ∀ y ≤ (b.eval env).size, φ.Holds (Fin.cons y env)

@[simp] theorem holds_top {n : ℕ} (env : Fin n → ℕ) : (top (n := n)).Holds env ↔ True := by
  simp [top, Holds]

@[simp] theorem holds_neg {n : ℕ} (env : Fin n → ℕ) (φ : Formula n) :
    φ.neg.Holds env ↔ ¬ φ.Holds env := Iff.rfl

/-- Lift a variable renaming `ρ : Fin n → Fin m` under one binder. -/
def liftRename {n m : ℕ} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

/-- Rename free variables of a formula along `ρ : Fin n → Fin m`. -/
def rename : {n m : ℕ} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, ρ, .eq s t => .eq (s.rename ρ) (t.rename ρ)
  | _, _, ρ, .le s t => .le (s.rename ρ) (t.rename ρ)
  | _, _, _, .bot => .bot
  | _, _, ρ, .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .bExists b φ => .bExists (b.rename ρ) (φ.rename (liftRename ρ))
  | _, _, ρ, .bForall b φ => .bForall (b.rename ρ) (φ.rename (liftRename ρ))
  | _, _, ρ, .sbExists b φ => .sbExists (b.rename ρ) (φ.rename (liftRename ρ))
  | _, _, ρ, .sbForall b φ => .sbForall (b.rename ρ) (φ.rename (liftRename ρ))

/-- Shift all free variable indices up by `1`. -/
def weaken {n : ℕ} (φ : Formula n) : Formula (n + 1) :=
  φ.rename Fin.succ

/-- Simultaneous substitution of `PVTerm`s for free variables in a formula. -/
def subst : {n m : ℕ} → (Fin n → PVTerm m) → Formula n → Formula m
  | _, _, σ, .eq s t => .eq (s.subst σ) (t.subst σ)
  | _, _, σ, .le s t => .le (s.subst σ) (t.subst σ)
  | _, _, _, .bot => .bot
  | _, _, σ, .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .bExists b φ => .bExists (b.subst σ) (φ.subst (PVTerm.liftSubst σ))
  | _, _, σ, .bForall b φ => .bForall (b.subst σ) (φ.subst (PVTerm.liftSubst σ))
  | _, _, σ, .sbExists b φ => .sbExists (b.subst σ) (φ.subst (PVTerm.liftSubst σ))
  | _, _, σ, .sbForall b φ => .sbForall (b.subst σ) (φ.subst (PVTerm.liftSubst σ))

/-- Substitute `t : PVTerm n` for free variable `0` in `φ : Formula (n + 1)`. -/
def subst0 {n : ℕ} (φ : Formula (n + 1)) (t : PVTerm n) : Formula n :=
  φ.subst (Fin.cons t PVTerm.var)

private lemma fin_cons_liftRename {n m : ℕ} (ρ : Fin n → Fin m) (y : ℕ) (env : Fin m → ℕ) :
    (fun i : Fin (n + 1) => (Fin.cons y env : Fin (m + 1) → ℕ) (liftRename ρ i)) =
      Fin.cons y (fun i => env (ρ i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ _ => rfl

private lemma fin_cons_liftSubst {n m : ℕ} (σ : Fin n → PVTerm m) (y : ℕ) (env : Fin m → ℕ) :
    (fun i : Fin (n + 1) => (PVTerm.liftSubst σ i).eval (Fin.cons y env)) =
      Fin.cons y (fun i => (σ i).eval env) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp [PVTerm.liftSubst]

/-- Renaming semantics: `(φ.rename ρ).Holds env ↔ φ.Holds (env ∘ ρ)`. -/
theorem holds_rename : {n m : ℕ} → (ρ : Fin n → Fin m) → (φ : Formula n) →
    ∀ env : Fin m → ℕ, (φ.rename ρ).Holds env ↔ φ.Holds (fun i => env (ρ i))
  | _, _, ρ, .eq s t, env => by simp [rename, Holds]
  | _, _, ρ, .le s t, env => by simp [rename, Holds]
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, ρ, .and φ ψ, env =>
    and_congr (holds_rename ρ φ env) (holds_rename ρ ψ env)
  | _, _, ρ, .or φ ψ, env =>
    or_congr (holds_rename ρ φ env) (holds_rename ρ ψ env)
  | _, _, ρ, .imp φ ψ, env =>
    imp_congr (holds_rename ρ φ env) (holds_rename ρ ψ env)
  | _, _, ρ, .bExists b φ, env => by
    simp only [rename, Holds, PVTerm.eval_rename]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [holds_rename (liftRename ρ) φ (Fin.cons y env), fin_cons_liftRename]
  | _, _, ρ, .bForall b φ, env => by
    simp only [rename, Holds, PVTerm.eval_rename]
    refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [holds_rename (liftRename ρ) φ (Fin.cons y env), fin_cons_liftRename]
  | _, _, ρ, .sbExists b φ, env => by
    simp only [rename, Holds, PVTerm.eval_rename]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [holds_rename (liftRename ρ) φ (Fin.cons y env), fin_cons_liftRename]
  | _, _, ρ, .sbForall b φ, env => by
    simp only [rename, Holds, PVTerm.eval_rename]
    refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [holds_rename (liftRename ρ) φ (Fin.cons y env), fin_cons_liftRename]

@[simp] theorem holds_weaken {n : ℕ} (y : ℕ) (env : Fin n → ℕ) (φ : Formula n) :
    φ.weaken.Holds (Fin.cons y env) ↔ φ.Holds env := by
  simpa [weaken] using holds_rename Fin.succ φ (Fin.cons y env)

/-- Substitution semantics: `(φ.subst σ).Holds env ↔ φ.Holds (fun i => (σ i).eval env)`. -/
theorem holds_subst : {n m : ℕ} → (σ : Fin n → PVTerm m) → (φ : Formula n) →
    ∀ env : Fin m → ℕ, (φ.subst σ).Holds env ↔ φ.Holds (fun i => (σ i).eval env)
  | _, _, σ, .eq s t, env => by simp [subst, Holds]
  | _, _, σ, .le s t, env => by simp [subst, Holds]
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, σ, .and φ ψ, env =>
    and_congr (holds_subst σ φ env) (holds_subst σ ψ env)
  | _, _, σ, .or φ ψ, env =>
    or_congr (holds_subst σ φ env) (holds_subst σ ψ env)
  | _, _, σ, .imp φ ψ, env =>
    imp_congr (holds_subst σ φ env) (holds_subst σ ψ env)
  | _, _, σ, .bExists b φ, env => by
    simp only [subst, Holds, PVTerm.eval_subst]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [holds_subst (PVTerm.liftSubst σ) φ (Fin.cons y env), fin_cons_liftSubst]
  | _, _, σ, .bForall b φ, env => by
    simp only [subst, Holds, PVTerm.eval_subst]
    refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [holds_subst (PVTerm.liftSubst σ) φ (Fin.cons y env), fin_cons_liftSubst]
  | _, _, σ, .sbExists b φ, env => by
    simp only [subst, Holds, PVTerm.eval_subst]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [holds_subst (PVTerm.liftSubst σ) φ (Fin.cons y env), fin_cons_liftSubst]
  | _, _, σ, .sbForall b φ, env => by
    simp only [subst, Holds, PVTerm.eval_subst]
    refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [holds_subst (PVTerm.liftSubst σ) φ (Fin.cons y env), fin_cons_liftSubst]

@[simp] theorem holds_subst0 {n : ℕ} (t : PVTerm n) (φ : Formula (n + 1)) (env : Fin n → ℕ) :
    (φ.subst0 t).Holds env ↔ φ.Holds (Fin.cons (t.eval env) env) := by
  rw [subst0, holds_subst]
  have harg : (fun i : Fin (n + 1) =>
      PVTerm.eval env ((Fin.cons t PVTerm.var : Fin (n + 1) → PVTerm n) i)) =
      Fin.cons (t.eval env) env := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [harg]

private lemma liftSubst_var {n : ℕ} :
    PVTerm.liftSubst (PVTerm.var (n := n)) = PVTerm.var := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem subst_var : {n : ℕ} → (φ : Formula n) → φ.subst PVTerm.var = φ
  | _, .eq s t => by simp [subst, PVTerm.subst_var]
  | _, .le s t => by simp [subst, PVTerm.subst_var]
  | _, .bot => rfl
  | _, .and φ ψ => by simp [subst, subst_var φ, subst_var ψ]
  | _, .or φ ψ => by simp [subst, subst_var φ, subst_var ψ]
  | _, .imp φ ψ => by simp [subst, subst_var φ, subst_var ψ]
  | _, .bExists b φ => by simp [subst, PVTerm.subst_var, liftSubst_var, subst_var φ]
  | _, .bForall b φ => by simp [subst, PVTerm.subst_var, liftSubst_var, subst_var φ]
  | _, .sbExists b φ => by simp [subst, PVTerm.subst_var, liftSubst_var, subst_var φ]
  | _, .sbForall b φ => by simp [subst, PVTerm.subst_var, liftSubst_var, subst_var φ]

private lemma liftSubst_comp_liftRename {n m p : ℕ} (ρ : Fin n → Fin m)
    (σ : Fin m → PVTerm p) :
    (fun i : Fin (n + 1) => PVTerm.liftSubst σ (liftRename ρ i)) =
      PVTerm.liftSubst (fun j => σ (ρ j)) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem subst_rename : {n m p : ℕ} → (ρ : Fin n → Fin m) → (σ : Fin m → PVTerm p) →
    (φ : Formula n) → (φ.rename ρ).subst σ = φ.subst (fun i => σ (ρ i))
  | _, _, _, ρ, σ, .eq s t => by simp [rename, subst, PVTerm.subst_rename]
  | _, _, _, ρ, σ, .le s t => by simp [rename, subst, PVTerm.subst_rename]
  | _, _, _, _, _, .bot => rfl
  | _, _, _, ρ, σ, .and φ ψ => by
    simp [rename, subst, subst_rename ρ σ φ, subst_rename ρ σ ψ]
  | _, _, _, ρ, σ, .or φ ψ => by
    simp [rename, subst, subst_rename ρ σ φ, subst_rename ρ σ ψ]
  | _, _, _, ρ, σ, .imp φ ψ => by
    simp [rename, subst, subst_rename ρ σ φ, subst_rename ρ σ ψ]
  | _, _, _, ρ, σ, .bExists b φ => by
    simp [rename, subst, PVTerm.subst_rename, subst_rename (liftRename ρ) (PVTerm.liftSubst σ) φ,
      liftSubst_comp_liftRename]
  | _, _, _, ρ, σ, .bForall b φ => by
    simp [rename, subst, PVTerm.subst_rename, subst_rename (liftRename ρ) (PVTerm.liftSubst σ) φ,
      liftSubst_comp_liftRename]
  | _, _, _, ρ, σ, .sbExists b φ => by
    simp [rename, subst, PVTerm.subst_rename, subst_rename (liftRename ρ) (PVTerm.liftSubst σ) φ,
      liftSubst_comp_liftRename]
  | _, _, _, ρ, σ, .sbForall b φ => by
    simp [rename, subst, PVTerm.subst_rename, subst_rename (liftRename ρ) (PVTerm.liftSubst σ) φ,
      liftSubst_comp_liftRename]

@[simp] theorem subst0_weaken {n : ℕ} (t : PVTerm n) (φ : Formula n) :
    φ.weaken.subst0 t = φ := by
  rw [weaken, subst0, subst_rename]
  simpa using subst_var φ

end Formula

/-! ### Bounded quantifier hierarchy (`IsOpen`, `Σ^b_0`, `Σ^b_k`, `Π^b_k`) -/

/-- Quantifier-free (open) formulas over `PV`. -/
inductive IsOpen : {n : ℕ} → Formula n → Prop where
  | eq {n : ℕ} (s t : PVTerm n) : IsOpen (.eq s t)
  | le {n : ℕ} (s t : PVTerm n) : IsOpen (.le s t)
  | bot {n : ℕ} : IsOpen (.bot (n := n))
  | and {n : ℕ} {φ ψ : Formula n} : IsOpen φ → IsOpen ψ → IsOpen (.and φ ψ)
  | or {n : ℕ} {φ ψ : Formula n} : IsOpen φ → IsOpen ψ → IsOpen (.or φ ψ)
  | imp {n : ℕ} {φ ψ : Formula n} : IsOpen φ → IsOpen ψ → IsOpen (.imp φ ψ)

/-- Sharply bounded (`Σ^b_0 = Π^b_0`) formulas: all quantifiers are bounded by bit-lengths `|b|`. -/
inductive IsSharplyBounded : {n : ℕ} → Formula n → Prop where
  | eq {n : ℕ} (s t : PVTerm n) : IsSharplyBounded (.eq s t)
  | le {n : ℕ} (s t : PVTerm n) : IsSharplyBounded (.le s t)
  | bot {n : ℕ} : IsSharplyBounded (.bot (n := n))
  | and {n : ℕ} {φ ψ : Formula n} :
      IsSharplyBounded φ → IsSharplyBounded ψ → IsSharplyBounded (.and φ ψ)
  | or {n : ℕ} {φ ψ : Formula n} :
      IsSharplyBounded φ → IsSharplyBounded ψ → IsSharplyBounded (.or φ ψ)
  | imp {n : ℕ} {φ ψ : Formula n} :
      IsSharplyBounded φ → IsSharplyBounded ψ → IsSharplyBounded (.imp φ ψ)
  | sbExists {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
      IsSharplyBounded φ → IsSharplyBounded (.sbExists b φ)
  | sbForall {n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
      IsSharplyBounded φ → IsSharplyBounded (.sbForall b φ)

/-- Every quantifier-free formula is sharply bounded. -/
theorem IsOpen.isSharplyBounded {n : ℕ} {φ : Formula n} (h : IsOpen φ) :
    IsSharplyBounded φ := by
  induction h with
  | eq s t => exact .eq s t
  | le s t => exact .le s t
  | bot => exact .bot
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | imp _ _ ih1 ih2 => exact .imp ih1 ih2

theorem IsSharplyBounded.rename {n m : ℕ} {φ : Formula n} (h : IsSharplyBounded φ)
    (ρ : Fin n → Fin m) : IsSharplyBounded (φ.rename ρ) := by
  induction h generalizing m with
  | eq s t => exact .eq _ _
  | le s t => exact .le _ _
  | bot => exact .bot
  | and _ _ ih1 ih2 => exact .and (ih1 ρ) (ih2 ρ)
  | or _ _ ih1 ih2 => exact .or (ih1 ρ) (ih2 ρ)
  | imp _ _ ih1 ih2 => exact .imp (ih1 ρ) (ih2 ρ)
  | sbExists _ ih => exact .sbExists (ih _)
  | sbForall _ ih => exact .sbForall (ih _)

theorem IsSharplyBounded.subst {n m : ℕ} {φ : Formula n} (h : IsSharplyBounded φ)
    (σ : Fin n → PVTerm m) : IsSharplyBounded (φ.subst σ) := by
  induction h generalizing m with
  | eq s t => exact .eq _ _
  | le s t => exact .le _ _
  | bot => exact .bot
  | and _ _ ih1 ih2 => exact .and (ih1 σ) (ih2 σ)
  | or _ _ ih1 ih2 => exact .or (ih1 σ) (ih2 σ)
  | imp _ _ ih1 ih2 => exact .imp (ih1 σ) (ih2 σ)
  | sbExists _ ih => exact .sbExists (ih _)
  | sbForall _ ih => exact .sbForall (ih _)

theorem IsSharplyBounded.weaken {n : ℕ} {φ : Formula n} (h : IsSharplyBounded φ) :
    IsSharplyBounded φ.weaken := h.rename Fin.succ

theorem IsSharplyBounded.subst0 {n : ℕ} {φ : Formula (n + 1)} (h : IsSharplyBounded φ)
    (t : PVTerm n) : IsSharplyBounded (φ.subst0 t) := h.subst _

mutual
  /-- The `k`-th existential level `Σ^b_k` of the bounded quantifier hierarchy. -/
  inductive IsSigmaB : ℕ → {n : ℕ} → Formula n → Prop where
    | ofSharplyBounded {k n : ℕ} {φ : Formula n} :
        IsSharplyBounded φ → IsSigmaB k φ
    | ofPiB {k n : ℕ} {φ : Formula n} :
        IsPiB k φ → IsSigmaB (k + 1) φ
    | and {k n : ℕ} {φ ψ : Formula n} :
        IsSigmaB k φ → IsSigmaB k ψ → IsSigmaB k (.and φ ψ)
    | or {k n : ℕ} {φ ψ : Formula n} :
        IsSigmaB k φ → IsSigmaB k ψ → IsSigmaB k (.or φ ψ)
    | imp {k n : ℕ} {φ ψ : Formula n} :
        IsPiB k φ → IsSigmaB k ψ → IsSigmaB k (.imp φ ψ)
    | sbExists {k n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
        IsSigmaB k φ → IsSigmaB k (.sbExists b φ)
    | sbForall {k n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
        IsSigmaB k φ → IsSigmaB k (.sbForall b φ)
    | bExists {k n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
        IsSigmaB (k + 1) φ → IsSigmaB (k + 1) (.bExists b φ)

  /-- The `k`-th universal level `Π^b_k` of the bounded quantifier hierarchy. -/
  inductive IsPiB : ℕ → {n : ℕ} → Formula n → Prop where
    | ofSharplyBounded {k n : ℕ} {φ : Formula n} :
        IsSharplyBounded φ → IsPiB k φ
    | ofSigmaB {k n : ℕ} {φ : Formula n} :
        IsSigmaB k φ → IsPiB (k + 1) φ
    | and {k n : ℕ} {φ ψ : Formula n} :
        IsPiB k φ → IsPiB k ψ → IsPiB k (.and φ ψ)
    | or {k n : ℕ} {φ ψ : Formula n} :
        IsPiB k φ → IsPiB k ψ → IsPiB k (.or φ ψ)
    | imp {k n : ℕ} {φ ψ : Formula n} :
        IsSigmaB k φ → IsPiB k ψ → IsPiB k (.imp φ ψ)
    | sbExists {k n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
        IsPiB k φ → IsPiB k (.sbExists b φ)
    | sbForall {k n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
        IsPiB k φ → IsPiB k (.sbForall b φ)
    | bForall {k n : ℕ} {b : PVTerm n} {φ : Formula (n + 1)} :
        IsPiB (k + 1) φ → IsPiB (k + 1) (.bForall b φ)
end

private theorem isSigmaB_isPiB_zero_mutual :
    ∀ {n : ℕ} (φ : Formula n),
      (IsSigmaB 0 φ → IsSharplyBounded φ) ∧ (IsPiB 0 φ → IsSharplyBounded φ) := by
  intro n φ
  induction φ with
  | eq s t => exact ⟨fun _ => .eq s t, fun _ => .eq s t⟩
  | le s t => exact ⟨fun _ => .le s t, fun _ => .le s t⟩
  | bot => exact ⟨fun _ => .bot, fun _ => .bot⟩
  | and φ ψ ih1 ih2 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | and h1 h2 => exact .and (ih1.1 h1) (ih2.1 h2)
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | and h1 h2 => exact .and (ih1.2 h1) (ih2.2 h2)
  | or φ ψ ih1 ih2 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | or h1 h2 => exact .or (ih1.1 h1) (ih2.1 h2)
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | or h1 h2 => exact .or (ih1.2 h1) (ih2.2 h2)
  | imp φ ψ ih1 ih2 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | imp h1 h2 => exact .imp (ih1.2 h1) (ih2.1 h2)
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | imp h1 h2 => exact .imp (ih1.1 h1) (ih2.2 h2)
  | bExists b φ _ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with | ofSharplyBounded hsb => exact hsb
    · cases h with | ofSharplyBounded hsb => exact hsb
  | bForall b φ _ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with | ofSharplyBounded hsb => exact hsb
    · cases h with | ofSharplyBounded hsb => exact hsb
  | sbExists b φ ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | sbExists h1 => exact .sbExists (ih.1 h1)
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | sbExists h1 => exact .sbExists (ih.2 h1)
  | sbForall b φ ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | sbForall h1 => exact .sbForall (ih.1 h1)
    · cases h with
      | ofSharplyBounded hsb => exact hsb
      | sbForall h1 => exact .sbForall (ih.2 h1)

/-- `Σ^b_0` coincides exactly with the sharply bounded formulas. -/
theorem isSigmaB_zero_iff {n : ℕ} {φ : Formula n} :
    IsSigmaB 0 φ ↔ IsSharplyBounded φ :=
  ⟨(isSigmaB_isPiB_zero_mutual φ).1, .ofSharplyBounded⟩

/-- `Π^b_0` coincides exactly with the sharply bounded formulas. -/
theorem isPiB_zero_iff {n : ℕ} {φ : Formula n} :
    IsPiB 0 φ ↔ IsSharplyBounded φ :=
  ⟨(isSigmaB_isPiB_zero_mutual φ).2, .ofSharplyBounded⟩

mutual
  /-- Lifting `Σ^b_k` to `Σ^b_{k+1}`. -/
  theorem IsSigmaB.lift : {k n : ℕ} → {φ : Formula n} → IsSigmaB k φ → IsSigmaB (k + 1) φ
    | _, _, _, .ofSharplyBounded h => .ofSharplyBounded h
    | _, _, _, .ofPiB h => .ofPiB (IsPiB.lift h)
    | _, _, _, .and h1 h2 => .and (IsSigmaB.lift h1) (IsSigmaB.lift h2)
    | _, _, _, .or h1 h2 => .or (IsSigmaB.lift h1) (IsSigmaB.lift h2)
    | _, _, _, .imp h1 h2 => .imp (IsPiB.lift h1) (IsSigmaB.lift h2)
    | _, _, _, .sbExists h => .sbExists (IsSigmaB.lift h)
    | _, _, _, .sbForall h => .sbForall (IsSigmaB.lift h)
    | _, _, _, .bExists h => .bExists (IsSigmaB.lift h)

  /-- Lifting `Π^b_k` to `Π^b_{k+1}`. -/
  theorem IsPiB.lift : {k n : ℕ} → {φ : Formula n} → IsPiB k φ → IsPiB (k + 1) φ
    | _, _, _, .ofSharplyBounded h => .ofSharplyBounded h
    | _, _, _, .ofSigmaB h => .ofSigmaB (IsSigmaB.lift h)
    | _, _, _, .and h1 h2 => .and (IsPiB.lift h1) (IsPiB.lift h2)
    | _, _, _, .or h1 h2 => .or (IsPiB.lift h1) (IsPiB.lift h2)
    | _, _, _, .imp h1 h2 => .imp (IsSigmaB.lift h1) (IsPiB.lift h2)
    | _, _, _, .sbExists h => .sbExists (IsPiB.lift h)
    | _, _, _, .sbForall h => .sbForall (IsPiB.lift h)
    | _, _, _, .bForall h => .bForall (IsPiB.lift h)
end

/-- Monotonicity of `Σ^b_k` in the quantifier alternation rank `k`. -/
theorem IsSigmaB.mono {j k n : ℕ} {φ : Formula n} (hjk : j ≤ k) (h : IsSigmaB j φ) :
    IsSigmaB k φ := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih.lift

/-- Monotonicity of `Π^b_k` in the quantifier alternation rank `k`. -/
theorem IsPiB.mono {j k n : ℕ} {φ : Formula n} (hjk : j ≤ k) (h : IsPiB j φ) :
    IsPiB k φ := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih.lift

mutual
  /-- `Σ^b_k` is closed under variable renaming. -/
  theorem IsSigmaB.rename : {k n m : ℕ} → {φ : Formula n} →
      IsSigmaB k φ → (ρ : Fin n → Fin m) → IsSigmaB k (φ.rename ρ)
    | _, _, _, _, .ofSharplyBounded h, ρ => .ofSharplyBounded (h.rename ρ)
    | _, _, _, _, .ofPiB h, ρ => .ofPiB (IsPiB.rename h ρ)
    | _, _, _, _, .and h1 h2, ρ => .and (IsSigmaB.rename h1 ρ) (IsSigmaB.rename h2 ρ)
    | _, _, _, _, .or h1 h2, ρ => .or (IsSigmaB.rename h1 ρ) (IsSigmaB.rename h2 ρ)
    | _, _, _, _, .imp h1 h2, ρ => .imp (IsPiB.rename h1 ρ) (IsSigmaB.rename h2 ρ)
    | _, _, _, _, .sbExists h, ρ => .sbExists (IsSigmaB.rename h (Formula.liftRename ρ))
    | _, _, _, _, .sbForall h, ρ => .sbForall (IsSigmaB.rename h (Formula.liftRename ρ))
    | _, _, _, _, .bExists h, ρ => .bExists (IsSigmaB.rename h (Formula.liftRename ρ))

  /-- `Π^b_k` is closed under variable renaming. -/
  theorem IsPiB.rename : {k n m : ℕ} → {φ : Formula n} →
      IsPiB k φ → (ρ : Fin n → Fin m) → IsPiB k (φ.rename ρ)
    | _, _, _, _, .ofSharplyBounded h, ρ => .ofSharplyBounded (h.rename ρ)
    | _, _, _, _, .ofSigmaB h, ρ => .ofSigmaB (IsSigmaB.rename h ρ)
    | _, _, _, _, .and h1 h2, ρ => .and (IsPiB.rename h1 ρ) (IsPiB.rename h2 ρ)
    | _, _, _, _, .or h1 h2, ρ => .or (IsPiB.rename h1 ρ) (IsPiB.rename h2 ρ)
    | _, _, _, _, .imp h1 h2, ρ => .imp (IsSigmaB.rename h1 ρ) (IsPiB.rename h2 ρ)
    | _, _, _, _, .sbExists h, ρ => .sbExists (IsPiB.rename h (Formula.liftRename ρ))
    | _, _, _, _, .sbForall h, ρ => .sbForall (IsPiB.rename h (Formula.liftRename ρ))
    | _, _, _, _, .bForall h, ρ => .bForall (IsPiB.rename h (Formula.liftRename ρ))
end

mutual
  /-- `Σ^b_k` is closed under term substitution. -/
  theorem IsSigmaB.subst : {k n m : ℕ} → {φ : Formula n} →
      IsSigmaB k φ → (σ : Fin n → PVTerm m) → IsSigmaB k (φ.subst σ)
    | _, _, _, _, .ofSharplyBounded h, σ => .ofSharplyBounded (h.subst σ)
    | _, _, _, _, .ofPiB h, σ => .ofPiB (IsPiB.subst h σ)
    | _, _, _, _, .and h1 h2, σ => .and (IsSigmaB.subst h1 σ) (IsSigmaB.subst h2 σ)
    | _, _, _, _, .or h1 h2, σ => .or (IsSigmaB.subst h1 σ) (IsSigmaB.subst h2 σ)
    | _, _, _, _, .imp h1 h2, σ => .imp (IsPiB.subst h1 σ) (IsSigmaB.subst h2 σ)
    | _, _, _, _, .sbExists h, σ => .sbExists (IsSigmaB.subst h (PVTerm.liftSubst σ))
    | _, _, _, _, .sbForall h, σ => .sbForall (IsSigmaB.subst h (PVTerm.liftSubst σ))
    | _, _, _, _, .bExists h, σ => .bExists (IsSigmaB.subst h (PVTerm.liftSubst σ))

  /-- `Π^b_k` is closed under term substitution. -/
  theorem IsPiB.subst : {k n m : ℕ} → {φ : Formula n} →
      IsPiB k φ → (σ : Fin n → PVTerm m) → IsPiB k (φ.subst σ)
    | _, _, _, _, .ofSharplyBounded h, σ => .ofSharplyBounded (h.subst σ)
    | _, _, _, _, .ofSigmaB h, σ => .ofSigmaB (IsSigmaB.subst h σ)
    | _, _, _, _, .and h1 h2, σ => .and (IsPiB.subst h1 σ) (IsPiB.subst h2 σ)
    | _, _, _, _, .or h1 h2, σ => .or (IsPiB.subst h1 σ) (IsPiB.subst h2 σ)
    | _, _, _, _, .imp h1 h2, σ => .imp (IsSigmaB.subst h1 σ) (IsPiB.subst h2 σ)
    | _, _, _, _, .sbExists h, σ => .sbExists (IsPiB.subst h (PVTerm.liftSubst σ))
    | _, _, _, _, .sbForall h, σ => .sbForall (IsPiB.subst h (PVTerm.liftSubst σ))
    | _, _, _, _, .bForall h, σ => .bForall (IsPiB.subst h (PVTerm.liftSubst σ))
end

theorem IsSigmaB.weaken {k n : ℕ} {φ : Formula n} (h : IsSigmaB k φ) :
    IsSigmaB k φ.weaken := h.rename Fin.succ

theorem IsSigmaB.subst0 {k n : ℕ} {φ : Formula (n + 1)} (h : IsSigmaB k φ) (t : PVTerm n) :
    IsSigmaB k (φ.subst0 t) := h.subst _

theorem IsPiB.weaken {k n : ℕ} {φ : Formula n} (h : IsPiB k φ) :
    IsPiB k φ.weaken := h.rename Fin.succ

theorem IsPiB.subst0 {k n : ℕ} {φ : Formula (n + 1)} (h : IsPiB k φ) (t : PVTerm n) :
    IsPiB k (φ.subst0 t) := h.subst _

/-! ### Sharply bounded search in Cobham's algebra -/

/-- Bounded linear search over `0, ..., n - 1`: returns `y + 1` for the least `y < n` satisfying
`χ (Fin.cons y x) ≠ 0`, or `0` if none exists. -/
def sbSearchAux {k : ℕ} (χ : (Fin (k + 1) → ℕ) → ℕ) (x : Fin k → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let prev := sbSearchAux χ x i
    if prev ≠ 0 then prev
    else if χ (Fin.cons i x) ≠ 0 then i + 1
    else 0

/-- Sharply bounded search over `y ≤ (b x).size`, returning `y + 1` for a satisfying `y` or `0`. -/
def sbSearch {k : ℕ} (χ : (Fin (k + 1) → ℕ) → ℕ) (b : (Fin k → ℕ) → ℕ) (x : Fin k → ℕ) : ℕ :=
  sbSearchAux χ x ((b x).size + 1)

theorem sbSearchAux_le {k : ℕ} (χ : (Fin (k + 1) → ℕ) → ℕ) (x : Fin k → ℕ) (n : ℕ) :
    sbSearchAux χ x n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ i ih =>
    dsimp [sbSearchAux]
    split_ifs <;> omega

theorem sbSearchAux_ne_zero_iff {k : ℕ} (χ : (Fin (k + 1) → ℕ) → ℕ) (x : Fin k → ℕ) (n : ℕ) :
    sbSearchAux χ x n ≠ 0 ↔ ∃ y < n, χ (Fin.cons y x) ≠ 0 := by
  induction n with
  | zero => simp [sbSearchAux]
  | succ i ih =>
    dsimp [sbSearchAux]
    by_cases hprev : sbSearchAux χ x i = 0
    · simp only [hprev, not_true_eq_false, ↓reduceIte]
      by_cases hcur : χ (Fin.cons i x) = 0
      · simp only [hcur, not_true_eq_false, ↓reduceIte, false_iff, not_exists, not_and,
          not_not]
        intro y hy
        by_cases hlt : y < i
        · by_contra hne
          exact (ih.mpr ⟨y, hlt, hne⟩) hprev
        · have hyi : y = i := by omega
          subst hyi
          exact hcur
      · simp only [hcur, not_false_eq_true, ↓reduceIte, Nat.succ_ne_zero, true_iff]
        exact ⟨i, Nat.lt_succ_self i, hcur⟩
    · simp only [hprev, not_false_eq_true, ↓reduceIte, true_iff]
      obtain ⟨y, hy, hχ⟩ := ih.mp hprev
      exact ⟨y, by omega, hχ⟩

theorem sbSearchAux_spec {k : ℕ} {χ : (Fin (k + 1) → ℕ) → ℕ} {x : Fin k → ℕ} {n : ℕ}
    (h : sbSearchAux χ x n ≠ 0) :
    sbSearchAux χ x n - 1 < n ∧ χ (Fin.cons (sbSearchAux χ x n - 1) x) ≠ 0 := by
  induction n with
  | zero => exact absurd rfl h
  | succ i ih =>
    dsimp [sbSearchAux] at h ⊢
    by_cases hprev : sbSearchAux χ x i = 0
    · simp only [hprev, not_true_eq_false, ↓reduceIte] at h ⊢
      by_cases hcur : χ (Fin.cons i x) = 0
      · simp [hcur] at h
      · simp only [hcur, not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨Nat.lt_succ_self i, trivial⟩
    · simp only [hprev, not_false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hlt, hχ⟩ := ih hprev
      exact ⟨by omega, hχ⟩

theorem sbSearch_ne_zero_iff {k : ℕ} (χ : (Fin (k + 1) → ℕ) → ℕ) (b : (Fin k → ℕ) → ℕ)
    (x : Fin k → ℕ) :
    sbSearch χ b x ≠ 0 ↔ ∃ y ≤ (b x).size, χ (Fin.cons y x) ≠ 0 := by
  rw [sbSearch, sbSearchAux_ne_zero_iff]
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  omega

theorem sbSearch_spec {k : ℕ} {χ : (Fin (k + 1) → ℕ) → ℕ} {b : (Fin k → ℕ) → ℕ} {x : Fin k → ℕ}
    (h : sbSearch χ b x ≠ 0) :
    sbSearch χ b x - 1 ≤ (b x).size ∧ χ (Fin.cons (sbSearch χ b x - 1) x) ≠ 0 := by
  dsimp [sbSearch] at h ⊢
  obtain ⟨hlt, hχ⟩ := sbSearchAux_spec h
  exact ⟨by omega, hχ⟩

/-- Sharply bounded search stays inside Cobham's algebra. -/
theorem Cobham.sbSearch_mem {k : ℕ} {χ : (Fin (k + 1) → ℕ) → ℕ} {b : (Fin k → ℕ) → ℕ}
    (hχ : Cobham χ) (hb : Cobham b) :
    Cobham (sbSearch χ b) := by
  let step : (Fin (k + 1) → ℕ) → ℕ := fun w =>
    let acc := unpairLeft (w 0)
    let idx := unpairRight (w 0)
    let x := Fin.tail w
    let acc' := if acc = 0 then (if χ (Fin.cons idx x) = 0 then 0 else idx + 1) else acc
    interleave acc' (idx + 1)
  have hstep : Cobham step := by
    have hacc : Cobham (fun w : Fin (k + 1) → ℕ => unpairLeft (w 0)) :=
      Cobham.unpairLeft' (Cobham.proj 0)
    have hidx : Cobham (fun w : Fin (k + 1) → ℕ => unpairRight (w 0)) :=
      Cobham.unpairRight' (Cobham.proj 0)
    let χArgs : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℕ :=
      Fin.cases (fun w => unpairRight (w 0)) (fun j w => w j.succ)
    have hχArgs : ∀ j, Cobham (χArgs j) := fun j =>
      Fin.cases hidx (fun j' => Cobham.proj j'.succ) j
    have hχw : Cobham (fun w : Fin (k + 1) → ℕ =>
        χ (Fin.cons (unpairRight (w 0)) (Fin.tail w))) := by
      refine (Cobham.comp hχ hχArgs).of_eq fun w => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hacc' := Cobham.cond' hacc (Cobham.cond' hχw Cobham.zero (Cobham.succ' hidx)) hacc
    exact Cobham.interleave' hacc' (Cobham.succ' hidx)
  let B : (Fin (k + 1) → ℕ) → ℕ := fun v => interleaveBound (v 0) (v 0)
  have hB : Cobham B :=
    Cobham.mul'
      (Cobham.smash' (Cobham.s1' (Cobham.proj 0)) (Cobham.s1' (Cobham.proj 0)))
      (Cobham.smash' (Cobham.s1' (Cobham.proj 0)) (Cobham.s1' (Cobham.proj 0)))
  have hiter_eq : ∀ i x,
      (fun z => step (Fin.cons z x))^[i] 0 = interleave (sbSearchAux χ x i) i := by
    intro i x
    induction i with
    | zero => simp [sbSearchAux]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [step, sbSearchAux]
      simp only [Fin.cons_zero, Fin.tail_cons, unpairLeft_interleave, unpairRight_interleave]
      by_cases h1 : sbSearchAux χ x i = 0
      · by_cases h2 : χ (Fin.cons i x) = 0
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have hiter := Cobham.iterLen (k := k) (init := fun _ => 0) (step := step) (b := B)
    Cobham.zero hstep hB (fun y x => by
      rw [hiter_eq]
      dsimp [B]
      simp only [Fin.cons_zero]
      exact (interleave_le_bound _ _).trans
        (interleaveBound_mono ((sbSearchAux_le χ x y.size).trans (Nat.size_le_self y))
          (Nat.size_le_self y)))
  let args : Fin (k + 1) → (Fin k → ℕ) → ℕ :=
    Fin.cases (fun x => 2 * b x + 1) (fun j x => x j)
  have hargs : ∀ j, Cobham (args j) := fun j =>
    Fin.cases (Cobham.s1' hb) (fun j' => Cobham.proj j') j
  have hrun : Cobham (fun x : Fin k → ℕ =>
      (fun z => step (Fin.cons z x))^[(2 * b x + 1).size] 0) := by
    refine (Cobham.comp hiter hargs).of_eq fun x => ?_
    dsimp only
    have h0 : args 0 x = 2 * b x + 1 := rfl
    have htail : Fin.tail (fun j => args j x) = x := by funext j; rfl
    rw [h0, htail]
  refine (Cobham.unpairLeft' hrun).of_eq fun x => ?_
  rw [hiter_eq, unpairLeft_interleave, size_two_mul_add_one]
  rfl

/-! ### Polynomial-time decidability of sharply bounded formulas -/

/-- Every sharply bounded (`Σ^b_0`) formula is decided by a syntactic `PVFunc`. -/
theorem IsSharplyBounded.exists_pv_decider {n : ℕ} {φ : Formula n} (h : IsSharplyBounded φ) :
    ∃ χ : PVFunc n, ∀ env : Fin n → ℕ, φ.Holds env ↔ χ.eval env ≠ 0 := by
  induction h with
  | @eq n s t =>
    have hc : Cobham (fun env : Fin n → ℕ => if s.eval env = t.eval env then 1 else 0) :=
      Cobham.iteEq
        (s.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc s env)
        (t.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc t env)
        (Cobham.const 1) Cobham.zero
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    simp only [PVFunc.eval_ofCobham, Formula.Holds]
    split_ifs <;> simp_all
  | @le n s t =>
    have hc : Cobham (fun env : Fin n → ℕ => if s.eval env ≤ t.eval env then 1 else 0) :=
      Cobham.leInd'
        (s.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc s env)
        (t.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc t env)
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    simp only [PVFunc.eval_ofCobham, Formula.Holds]
    split_ifs <;> simp_all
  | bot =>
    refine ⟨.zero, fun _ => by simp [Formula.Holds]⟩
  | and _ _ ih1 ih2 =>
    rcases ih1 with ⟨χ1, h1⟩
    rcases ih2 with ⟨χ2, h2⟩
    have hc : Cobham (fun env => if χ1.eval env = 0 then 0 else χ2.eval env) :=
      Cobham.cond' χ1.cobham Cobham.zero χ2.cobham
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    simp only [PVFunc.eval_ofCobham, Formula.Holds, h1, h2]
    split_ifs <;> simp_all
  | or _ _ ih1 ih2 =>
    rcases ih1 with ⟨χ1, h1⟩
    rcases ih2 with ⟨χ2, h2⟩
    have hc : Cobham (fun env => if χ1.eval env = 0 then χ2.eval env else 1) :=
      Cobham.cond' χ1.cobham χ2.cobham (Cobham.const 1)
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    simp only [PVFunc.eval_ofCobham, Formula.Holds, h1, h2]
    split_ifs <;> simp_all
  | imp _ _ ih1 ih2 =>
    rcases ih1 with ⟨χ1, h1⟩
    rcases ih2 with ⟨χ2, h2⟩
    have hc : Cobham (fun env => if χ1.eval env = 0 then 1 else χ2.eval env) :=
      Cobham.cond' χ1.cobham (Cobham.const 1) χ2.cobham
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    simp only [PVFunc.eval_ofCobham, Formula.Holds, h1, h2]
    split_ifs <;> simp_all
  | @sbExists n b φ _ ih =>
    rcases ih with ⟨χ, hχ⟩
    have hb : Cobham (fun env : Fin n → ℕ => b.eval env) :=
      b.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc b env
    have hc : Cobham (sbSearch χ.eval (fun env => b.eval env)) :=
      Cobham.sbSearch_mem χ.cobham hb
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    rw [PVFunc.eval_ofCobham, sbSearch_ne_zero_iff]
    simp only [Formula.Holds]
    exact exists_congr fun y => and_congr Iff.rfl (hχ (Fin.cons y env))
  | @sbForall n b φ _ ih =>
    rcases ih with ⟨χ, hχ⟩
    have hb : Cobham (fun env : Fin n → ℕ => b.eval env) :=
      b.toFunc.cobham.of_eq fun env => PVTerm.eval_toFunc b env
    let negχ : (Fin (n + 1) → ℕ) → ℕ := fun w => if χ.eval w = 0 then 1 else 0
    have hnegχ : Cobham negχ := Cobham.cond' χ.cobham (Cobham.const 1) Cobham.zero
    have hs : Cobham (sbSearch negχ (fun env => b.eval env)) :=
      Cobham.sbSearch_mem hnegχ hb
    have hc : Cobham (fun env => if sbSearch negχ (fun env => b.eval env) env = 0 then 1 else 0) :=
      Cobham.cond' hs (Cobham.const 1) Cobham.zero
    refine ⟨PVFunc.ofCobham hc, fun env => ?_⟩
    rw [PVFunc.eval_ofCobham]
    simp only [Formula.Holds]
    by_cases h0 : sbSearch negχ (fun env => b.eval env) env = 0
    · simp only [h0, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, iff_true]
      intro y hy
      rw [hχ (Fin.cons y env)]
      intro hzero
      have hne : sbSearch negχ (fun env => b.eval env) env ≠ 0 :=
        (sbSearch_ne_zero_iff negχ (fun env => b.eval env) env).mpr
          ⟨y, hy, by simp [negχ, hzero]⟩
      exact hne h0
    · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, iff_false, not_forall]
      obtain ⟨y, hy, hneg⟩ := (sbSearch_ne_zero_iff negχ (fun env => b.eval env) env).mp h0
      refine ⟨y, hy, fun hφ => ?_⟩
      have htrue := (hχ (Fin.cons y env)).mp hφ
      simp [negχ, htrue] at hneg

/-- Every sharply bounded (`Σ^b_0`) formula is decidable in polynomial time on a deterministic
multi-tape Turing machine. -/
theorem IsSharplyBounded.computableInPolyTime_decider {n : ℕ} {φ : Formula n}
    (h : IsSharplyBounded φ) :
    ∃ χ : (Fin n → ℕ) → ℕ,
      ComputableInPolyTime χ (encPi encNat) encNat ∧
      ∀ env : Fin n → ℕ, φ.Holds env ↔ χ env ≠ 0 := by
  obtain ⟨χ, hχ⟩ := h.exists_pv_decider
  exact ⟨χ.eval, χ.computableInPolyTime, hχ⟩

end Cslib.Logic.BoundedArithmetic
