/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Resolution with Bounded-Support Literal Symmetries

This module formalizes Resolution proof systems augmented with literal symmetry inference rules
parameterized by support size (`k`), symmetry scope (global, local, and dynamic), and whether
negation-flipping (complementary) symmetries are allowed alongside variable permutations (positive).

## Main definitions

* `LitSym`: literal bijections commuting with negation, together with positivity (`IsPositive`),
  bounded variable support (`IsKSymmetry`), and global/local formula invariance (`IsGlobalSym`,
  `IsLocalSym`).
* `SymScope`, `SymConfig`: symmetry scopes (`global`, `local_`, `dynamic`) and proof system
  configurations (`srI`, `srcI`, `srII`, `srcII`, `srIII`, `srcIII`).
* `SymStep`, `IsSymProof`, `SymRefutableInSize`, `minSymSize`: symmetry-enhanced Resolution
  derivations and shortest proof size.
* `SymStepW`, `IsSymProofW`, `SymRefutableInSizeW`: static symmetry derivations augmented with
  clause weakening.

## Main results

* `symProof_sound` and `exists_symRefutableInSize_iff_not_satisfiable`: soundness and completeness
  of every bounded symmetry Resolution system.
* `SymRefutableInSize.mono_config` and `minSymSize_mono_config`: monotonicity across symmetry
  support bound, scope, and complementation.
* `weakening_elim_static`: elimination of weakening steps in global and local symmetry proofs
  without increasing proof length.
-/

@[expose] public section

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib.Logic.PL

/-! ### Clause equivalence, inclusion, and tautologies -/

/-- Two clauses are set-equivalent when they contain the same literals. -/
def ClauseEquiv {V : Type*} (c₁ c₂ : Clause V) : Prop :=
  ∀ l, l ∈ c₁ ↔ l ∈ c₂

/-- Clause set-inclusion (`c₁ ⊆ c₂` as sets of literals). -/
def ClauseSub {V : Type*} (c₁ c₂ : Clause V) : Prop :=
  ∀ l, l ∈ c₁ → l ∈ c₂

/-- A clause is a tautology if it contains some variable with both polarities. -/
def ClauseTaut {V : Type*} (c : Clause V) : Prop :=
  ∃ v : V, (v, true) ∈ c ∧ (v, false) ∈ c

theorem ClauseEquiv.refl {V : Type*} (c : Clause V) : ClauseEquiv c c :=
  fun _ => Iff.rfl

theorem ClauseEquiv.symm {V : Type*} {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂) :
    ClauseEquiv c₂ c₁ :=
  fun l => (h l).symm

theorem ClauseEquiv.trans {V : Type*} {c₁ c₂ c₃ : Clause V}
    (h₁ : ClauseEquiv c₁ c₂) (h₂ : ClauseEquiv c₂ c₃) : ClauseEquiv c₁ c₃ :=
  fun l => (h₁ l).trans (h₂ l)

theorem ClauseEquiv.sub {V : Type*} {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂) :
    ClauseSub c₁ c₂ :=
  fun l hl => (h l).1 hl

theorem ClauseEquiv.eval_eq {V : Type*} {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂)
    (σ : V → Bool) : c₁.eval σ = c₂.eval σ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_left fun _ => h l

theorem ClauseSub.refl {V : Type*} (c : Clause V) : ClauseSub c c :=
  fun _ h => h

theorem ClauseSub.trans {V : Type*} {c₁ c₂ c₃ : Clause V}
    (h₁ : ClauseSub c₁ c₂) (h₂ : ClauseSub c₂ c₃) : ClauseSub c₁ c₃ :=
  fun l hl => h₂ l (h₁ l hl)

theorem ClauseSub.eval_eq_true {V : Type*} {c₁ c₂ : Clause V} (h : ClauseSub c₁ c₂)
    {σ : V → Bool} (h₁ : c₁.eval σ = true) : c₂.eval σ = true := by
  rw [Clause.eval_eq_true_iff] at h₁ ⊢
  obtain ⟨l, hl, hσ⟩ := h₁
  exact ⟨l, h l hl, hσ⟩

theorem ClauseSub.taut {V : Type*} {c₁ c₂ : Clause V} (h : ClauseSub c₁ c₂)
    (ht : ClauseTaut c₁) : ClauseTaut c₂ := by
  obtain ⟨v, h1, h2⟩ := ht
  exact ⟨v, h _ h1, h _ h2⟩

theorem ClauseSub.eq_nil {V : Type*} {c : Clause V} (h : ClauseSub c []) : c = [] := by
  cases c with
  | nil => rfl
  | cons l _ => exact absurd (h l List.mem_cons_self) (by simp)

theorem ClauseTaut.eval_eq_true {V : Type*} {c : Clause V} (h : ClauseTaut c)
    (σ : V → Bool) : c.eval σ = true := by
  obtain ⟨v, ht, hf⟩ := h
  rw [Clause.eval_eq_true_iff]
  cases hσ : σ v
  · exact ⟨(v, false), hf, hσ⟩
  · exact ⟨(v, true), ht, hσ⟩

theorem ClauseTaut.not_nil {V : Type*} : ¬ ClauseTaut ([] : Clause V) := by
  rintro ⟨_, h, _⟩
  simp at h

/-! ### Literal symmetries and `k`-symmetries -/

/-- A symmetry of literals over variable type `V`: a bijection on variables `varEquiv` together
with a negation mask `flip`, acting on literals by `(v, b) ↦ (varEquiv v, xor b (flip v))`. -/
structure LitSym (V : Type*) where
  /-- Permutation of variables. -/
  varEquiv : V ≃ V
  /-- Negation flag for each variable (`true` flips the polarity). -/
  flip : V → Bool

namespace LitSym

variable {V : Type*}

/-- Identity symmetry. -/
def id : LitSym V where
  varEquiv := Equiv.refl V
  flip _ := false

/-- Inverse of a literal symmetry. -/
def symm (φ : LitSym V) : LitSym V where
  varEquiv := φ.varEquiv.symm
  flip v := φ.flip (φ.varEquiv.symm v)

/-- Composition `ψ.comp φ` applies `φ` first and then `ψ`. -/
def comp (ψ φ : LitSym V) : LitSym V where
  varEquiv := φ.varEquiv.trans ψ.varEquiv
  flip v := xor (φ.flip v) (ψ.flip (φ.varEquiv v))

/-- Action of a literal symmetry on a literal. -/
def applyLit (φ : LitSym V) (l : Literal V) : Literal V :=
  (φ.varEquiv l.1, xor l.2 (φ.flip l.1))

/-- Action of a literal symmetry on a clause. -/
def applyClause (φ : LitSym V) (c : Clause V) : Clause V :=
  c.map φ.applyLit

/-- Action of a literal symmetry on a truth assignment (pulled back so that
`(φ.applyLit l).eval σ = l.eval (φ.pullback σ)`). -/
def pullback (φ : LitSym V) (σ : V → Bool) (v : V) : Bool :=
  xor (σ (φ.varEquiv v)) (φ.flip v)

/-- A symmetry is positive if it never negates any variable. -/
def IsPositive (φ : LitSym V) : Prop :=
  ∀ v, φ.flip v = false

/-- A variable is fixed by `φ` if `φ` maps both of its literals to themselves. -/
def FixesVar (φ : LitSym V) (v : V) : Prop :=
  φ.varEquiv v = v ∧ φ.flip v = false

/-- `φ` is a `k`-symmetry if all variables outside some finite set of size at most `k` are fixed
by `φ`. -/
def IsKSymmetry (k : ℕ) (φ : LitSym V) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ v, v ∉ S → φ.FixesVar v

@[simp] theorem applyLit_id (l : Literal V) : (id : LitSym V).applyLit l = l := by
  obtain ⟨v, b⟩ := l
  simp [id, applyLit]

@[simp] theorem applyClause_id (c : Clause V) : (id : LitSym V).applyClause c = c := by
  unfold applyClause
  exact (List.map_congr_left fun l _ => applyLit_id l).trans (List.map_id c)

@[simp] theorem applyClause_nil (φ : LitSym V) : φ.applyClause [] = [] := rfl

theorem applyLit_negate (φ : LitSym V) (l : Literal V) :
    φ.applyLit l.negate = (φ.applyLit l).negate := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : φ.flip v <;> simp [applyLit, Std.Sat.Literal.negate, h]

@[simp] theorem applyLit_symm_applyLit (φ : LitSym V) (l : Literal V) :
    φ.symm.applyLit (φ.applyLit l) = l := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : φ.flip v <;> simp [applyLit, symm, h]

@[simp] theorem applyLit_applyLit_symm (φ : LitSym V) (l : Literal V) :
    φ.applyLit (φ.symm.applyLit l) = l := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : φ.flip (φ.varEquiv.symm v) <;> simp [applyLit, symm, h]

theorem applyLit_injective (φ : LitSym V) : Function.Injective φ.applyLit := by
  intro l₁ l₂ h
  have := congrArg φ.symm.applyLit h
  simpa using this

theorem applyLit_comp (ψ φ : LitSym V) (l : Literal V) :
    (ψ.comp φ).applyLit l = ψ.applyLit (φ.applyLit l) := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h₁ : φ.flip v <;> cases h₂ : ψ.flip (φ.varEquiv v) <;>
    simp [comp, applyLit, h₁, h₂]

theorem applyLit_comp_symm (ψ φ : LitSym V) (l : Literal V) :
    (ψ.comp φ).symm.applyLit l = φ.symm.applyLit (ψ.symm.applyLit l) := by
  apply (ψ.comp φ).applyLit_injective
  rw [applyLit_applyLit_symm, applyLit_comp, applyLit_applyLit_symm, applyLit_applyLit_symm]

theorem applyClause_comp (ψ φ : LitSym V) (c : Clause V) :
    (ψ.comp φ).applyClause c = ψ.applyClause (φ.applyClause c) := by
  simp only [applyClause, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  exact applyLit_comp ψ φ l

@[simp] theorem mem_applyClause {φ : LitSym V} {c : Clause V} {l : Literal V} :
    l ∈ φ.applyClause c ↔ φ.symm.applyLit l ∈ c := by
  simp only [applyClause, List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    simpa using hl'
  · intro h
    exact ⟨φ.symm.applyLit l, h, applyLit_applyLit_symm φ l⟩

theorem applyClause_symm_applyClause (φ : LitSym V) (c : Clause V) :
    φ.symm.applyClause (φ.applyClause c) = c := by
  simp [applyClause, List.map_map, Function.comp_def]

theorem applyClause_applyClause_symm (φ : LitSym V) (c : Clause V) :
    φ.applyClause (φ.symm.applyClause c) = c := by
  simp [applyClause, List.map_map, Function.comp_def]

theorem applyClause_sub {φ : LitSym V} {c₁ c₂ : Clause V} (h : ClauseSub c₁ c₂) :
    ClauseSub (φ.applyClause c₁) (φ.applyClause c₂) := fun _ hl =>
  mem_applyClause.2 (h _ (mem_applyClause.1 hl))

theorem applyClause_equiv {φ : LitSym V} {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂) :
    ClauseEquiv (φ.applyClause c₁) (φ.applyClause c₂) := fun l => by
  rw [mem_applyClause, mem_applyClause, h]

theorem eval_applyLit (φ : LitSym V) (σ : V → Bool) (l : Literal V) :
    Literal.eval σ (φ.applyLit l) = Literal.eval (φ.pullback σ) l := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h₁ : σ (φ.varEquiv v) <;> cases h₂ : φ.flip v <;>
    simp [applyLit, pullback, Literal.eval, h₁, h₂]

theorem eval_applyClause (φ : LitSym V) (σ : V → Bool) (c : Clause V) :
    (φ.applyClause c).eval σ = c.eval (φ.pullback σ) := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [applyClause, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨v, b⟩, hl, rfl⟩, hev⟩
    refine ⟨(v, b), hl, ?_⟩
    cases b <;> cases h₁ : σ (φ.varEquiv v) <;> cases h₂ : φ.flip v <;>
      simp [applyLit, pullback, h₁, h₂] at hev ⊢
  · rintro ⟨⟨v, b⟩, hl, hev⟩
    refine ⟨φ.applyLit (v, b), ⟨(v, b), hl, rfl⟩, ?_⟩
    cases b <;> cases h₁ : σ (φ.varEquiv v) <;> cases h₂ : φ.flip v <;>
      simp [applyLit, pullback, h₁, h₂] at hev ⊢

theorem isKSymmetry_mono {k₁ k₂ : ℕ} {φ : LitSym V} (h : φ.IsKSymmetry k₁) (hk : k₁ ≤ k₂) :
    φ.IsKSymmetry k₂ := by
  obtain ⟨S, hS, hfix⟩ := h
  exact ⟨S, hS.trans hk, hfix⟩

theorem isKSymmetry_id (k : ℕ) : (id : LitSym V).IsKSymmetry k :=
  ⟨∅, Nat.zero_le k, fun _ _ => ⟨rfl, rfl⟩⟩

theorem isPositive_id : (id : LitSym V).IsPositive :=
  fun _ => rfl

theorem isPositive_symm {φ : LitSym V} (h : φ.IsPositive) : φ.symm.IsPositive :=
  fun v => h (φ.varEquiv.symm v)

theorem isKSymmetry_symm {k : ℕ} {φ : LitSym V} (h : φ.IsKSymmetry k) :
    φ.symm.IsKSymmetry k := by
  obtain ⟨S, hS, hfix⟩ := h
  refine ⟨S, hS, fun v hv => ?_⟩
  have hv' : φ.varEquiv v = v ∧ φ.flip v = false := hfix v hv
  have hsymm : φ.varEquiv.symm v = v := by
    apply φ.varEquiv.injective
    simp [hv'.1]
  exact ⟨hsymm, by simp [symm, hsymm, hv'.2]⟩

theorem applyClause_taut {φ : LitSym V} {c : Clause V} (h : ClauseTaut c) :
    ClauseTaut (φ.applyClause c) := by
  obtain ⟨v, ht, hf⟩ := h
  refine ⟨φ.varEquiv v, ?_, ?_⟩
  · cases hfl : φ.flip v
    · rw [mem_applyClause]; simpa [symm, applyLit, hfl] using ht
    · rw [mem_applyClause]; simpa [symm, applyLit, hfl] using hf
  · cases hfl : φ.flip v
    · rw [mem_applyClause]; simpa [symm, applyLit, hfl] using hf
    · rw [mem_applyClause]; simpa [symm, applyLit, hfl] using ht

theorem applyClause_not_taut {φ : LitSym V} {c : Clause V} (h : ¬ ClauseTaut c) :
    ¬ ClauseTaut (φ.applyClause c) := fun ht => by
  have := applyClause_taut (φ := φ.symm) ht
  rw [applyClause_symm_applyClause] at this
  exact h this

/-- Construct a pure flip symmetry negating every variable in a finite set `S`. -/
def flipSet [DecidableEq V] (S : Finset V) : LitSym V where
  varEquiv := Equiv.refl V
  flip v := decide (v ∈ S)

theorem flipSet_isKSymmetry [DecidableEq V] (S : Finset V) :
    (flipSet S).IsKSymmetry S.card := by
  refine ⟨S, le_rfl, fun v hv => ?_⟩
  simp [FixesVar, flipSet, hv]

/-- Construct a pure flip symmetry negating a single variable `v`. -/
def flipOne [DecidableEq V] (v : V) : LitSym V :=
  flipSet {v}

theorem flipOne_isKSymmetry [DecidableEq V] (v : V) :
    (flipOne v).IsKSymmetry 1 := by
  simpa [flipOne] using flipSet_isKSymmetry ({v} : Finset V)

/-- Construct a pure variable-permutation (positive) symmetry from `e : V ≃ V`. -/
def ofEquiv (e : V ≃ V) : LitSym V where
  varEquiv := e
  flip _ := false

theorem ofEquiv_isPositive (e : V ≃ V) : (ofEquiv e).IsPositive :=
  fun _ => rfl

/-- A symmetry is a global symmetry of a CNF formula `F` if it maps `F` onto `F`
up to clause set-equivalence. -/
def IsGlobalSym (φ : LitSym V) (F : CNF V) : Prop :=
  (∀ c ∈ F, ∃ c' ∈ F, ClauseEquiv (φ.applyClause c) c') ∧
  (∀ c ∈ F, ∃ c' ∈ F, ClauseEquiv (φ.symm.applyClause c) c')

/-- A symmetry is a local symmetry of a subformula `B ⊆ F` if it maps `B` into `F`
up to clause set-equivalence. -/
def IsLocalSym (φ : LitSym V) (F B : CNF V) : Prop :=
  (∀ c ∈ B, c ∈ F) ∧
  (∀ c ∈ B, ∃ c' ∈ F, ClauseEquiv (φ.applyClause c) c')

theorem IsGlobalSym.isLocalSym {φ : LitSym V} {F B : CNF V}
    (hG : φ.IsGlobalSym F) (hB : ∀ c ∈ B, c ∈ F) : φ.IsLocalSym F B :=
  ⟨hB, fun c hc => hG.1 c (hB c hc)⟩

theorem IsGlobalSym.symm {φ : LitSym V} {F : CNF V} (h : φ.IsGlobalSym F) :
    φ.symm.IsGlobalSym F :=
  ⟨h.2, fun c hc => by
    obtain ⟨c', hc', heq⟩ := h.1 c hc
    refine ⟨c', hc', fun l => ?_⟩
    simpa [LitSym.symm, LitSym.applyClause, LitSym.applyLit] using heq l⟩

end LitSym

/-! ### Symmetry Resolution systems -/

/-- The scope of the symmetry rule: global, local, or dynamic. -/
inductive SymScope where
  | global
  | local_
  | dynamic
  deriving DecidableEq

/-- Scope ordering: `global ≤ local_ ≤ dynamic`. -/
def SymScope.le : SymScope → SymScope → Prop
  | .global, _ => True
  | .local_, .local_ => True
  | .local_, .dynamic => True
  | .dynamic, .dynamic => True
  | _, _ => False

/-- Configuration of a symmetry-enhanced Resolution system. -/
structure SymConfig where
  scope : SymScope
  allowComp : Bool
  bound : ℕ

/-- `k-SR-I`: Resolution with global positive `k`-symmetries. -/
def SymConfig.srI (k : ℕ) : SymConfig := ⟨.global, false, k⟩
/-- `k-SRC-I`: Resolution with global complementary `k`-symmetries. -/
def SymConfig.srcI (k : ℕ) : SymConfig := ⟨.global, true, k⟩
/-- `k-SR-II`: Resolution with local positive `k`-symmetries. -/
def SymConfig.srII (k : ℕ) : SymConfig := ⟨.local_, false, k⟩
/-- `k-SRC-II`: Resolution with local complementary `k`-symmetries. -/
def SymConfig.srcII (k : ℕ) : SymConfig := ⟨.local_, true, k⟩
/-- `k-SR-III`: Resolution with dynamic positive `k`-symmetries. -/
def SymConfig.srIII (k : ℕ) : SymConfig := ⟨.dynamic, false, k⟩
/-- `k-SRC-III`: Resolution with dynamic complementary `k`-symmetries. -/
def SymConfig.srcIII (k : ℕ) : SymConfig := ⟨.dynamic, true, k⟩

/-- Whether a symmetry `φ` is admissible under configuration `cfg`. -/
def SymConfig.Admissible {V : Type*} (cfg : SymConfig) (φ : LitSym V) : Prop :=
  φ.IsKSymmetry cfg.bound ∧ (cfg.allowComp = false → φ.IsPositive)

/-- One inference step in a symmetry-enhanced Resolution proof. -/
inductive SymStep (V : Type*) where
  /-- Input clause from the formula `F`. -/
  | ax (c : Clause V)
  /-- Resolution of earlier lines `i` and `j` on pivot `v`. -/
  | res (i j : ℕ) (v : V) (c : Clause V)
  /-- Symmetry rule: apply `φ` to earlier line `target`, justified by premises `B`. -/
  | sym (φ : LitSym V) (target : ℕ) (B : List (Clause V)) (c : Clause V)

/-- Extract the derived clause of a proof step. -/
def SymStep.clause {V : Type*} : SymStep V → Clause V
  | .ax c => c
  | .res _ _ _ c => c
  | .sym _ _ _ c => c

/-- Static justification (`global`/`local_`): line `idx` is derived solely from input axioms in
`B`. -/
inductive IsStaticJustified {V : Type*} (steps : List (SymStep V))
    (B : List (Clause V)) : ℕ → Prop
  | ax {idx : ℕ} {c : Clause V} (hidx : idx < steps.length)
      (hstep : steps[idx] = .ax c) {b : Clause V} (hb : b ∈ B) (heq : ClauseEquiv c b) :
      IsStaticJustified steps B idx
  | res {idx i j : ℕ} {v : V} {c : Clause V} (hidx : idx < steps.length)
      (hstep : steps[idx] = .res i j v c) (hi : i < idx) (hj : j < idx)
      (hJi : IsStaticJustified steps B i) (hJj : IsStaticJustified steps B j) :
      IsStaticJustified steps B idx
  | sym {idx target : ℕ} {φ : LitSym V} {B₀ : List (Clause V)} {c : Clause V}
      (hidx : idx < steps.length) (hstep : steps[idx] = .sym φ target B₀ c)
      (hprem : ∀ b ∈ B₀, ∃ b' ∈ B, ClauseEquiv (φ.applyClause b) b') :
      IsStaticJustified steps B idx

/-- Dynamic justification: line `idx` is derived from clauses in `B` (which may be earlier derived
clauses). -/
def IsDynJustified {V : Type*} (steps : List (SymStep V))
    (B : List (Clause V)) (idx : ℕ) : Prop :=
  if hidx : idx < steps.length then
    (∃ b ∈ B, ClauseEquiv (steps[idx]'hidx).clause b) ∨
    match steps[idx]'hidx with
    | .ax _ => False
    | .res i j _ _ =>
        ∃ (_ : i < idx) (_ : j < idx),
          IsDynJustified steps B i ∧ IsDynJustified steps B j
    | .sym φ _ B₀ _ =>
        ∀ b ∈ B₀, (∃ b' ∈ B, ClauseEquiv (φ.applyClause b) b') ∨
          ∃ (k : ℕ) (hk : k < idx), IsDynJustified steps B k ∧
            ClauseEquiv (φ.applyClause b) (steps[k]'(hk.trans hidx)).clause
  else False
termination_by idx

/-- Validity of step `idx` in `steps` for formula `F` under configuration `cfg`. -/
def SymStepValid {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (steps : List (SymStep V)) (idx : ℕ) (hidx : idx < steps.length) : Prop :=
  match steps[idx] with
  | .ax c => ∃ c' ∈ F, ClauseEquiv c c'
  | .res i j v c =>
      ∃ (hi : i < idx) (hj : j < idx),
        (v, true) ∈ (steps[i]'(hi.trans hidx)).clause ∧
        (v, false) ∈ (steps[j]'(hj.trans hidx)).clause ∧
        c = (steps[i]'(hi.trans hidx)).clause.resolvent (steps[j]'(hj.trans hidx)).clause v
  | .sym φ target B c =>
      ∃ (ht : target < idx),
        cfg.Admissible φ ∧
        c = φ.applyClause (steps[target]'(ht.trans hidx)).clause ∧
        match cfg.scope with
        | .global =>
            IsStaticJustified steps B target ∧ φ.IsGlobalSym F ∧ (∀ b ∈ B, b ∈ F)
        | .local_ =>
            IsStaticJustified steps B target ∧ φ.IsLocalSym F B
        | .dynamic =>
            IsDynJustified steps B target ∧
            (∀ b ∈ B, b ∈ F ∨ ∃ (k : ℕ) (hk : k < idx),
              ClauseEquiv b (steps[k]'(hk.trans hidx)).clause) ∧
            (∀ b ∈ B, (∃ b' ∈ F, ClauseEquiv (φ.applyClause b) b') ∨
              ∃ (k : ℕ) (hk : k < idx),
                ClauseEquiv (φ.applyClause b) (steps[k]'(hk.trans hidx)).clause)

/-- A valid proof in configuration `cfg` from formula `F`. -/
def IsSymProof {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (steps : List (SymStep V)) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < steps.length), SymStepValid cfg F steps idx hidx

/-- `F` has a refutation in `cfg` of at most `s` steps. -/
def SymRefutableInSize {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (s : ℕ) : Prop :=
  ∃ steps : List (SymStep V), IsSymProof cfg F steps ∧
    (∃ st ∈ steps, st.clause = []) ∧ steps.length ≤ s

/-- Shortest proof size in symmetry configuration `cfg`. -/
noncomputable def minSymSize {V : Type*} [DecidableEq V] (cfg : SymConfig)
    (F : CNF V) : ℕ :=
  sInf {s | SymRefutableInSize cfg F s}

/-- Shortest Resolution proof size. -/
noncomputable def minResSize {V : Type*} [DecidableEq V] (F : CNF V) : ℕ :=
  sInf {s | F.RefutableInSize s}

theorem SymRefutableInSize.mono {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {s t : ℕ} (h : SymRefutableInSize cfg F s) (hst : s ≤ t) :
    SymRefutableInSize cfg F t := by
  obtain ⟨steps, hp, hnil, hlen⟩ := h
  exact ⟨steps, hp, hnil, hlen.trans hst⟩

theorem minSymSize_le_of_refutable {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {s : ℕ} (h : SymRefutableInSize cfg F s) : minSymSize cfg F ≤ s :=
  Nat.sInf_le h

theorem minResSize_le_of_refutable {V : Type*} [DecidableEq V] {F : CNF V}
    {s : ℕ} (h : F.RefutableInSize s) : minResSize F ≤ s :=
  Nat.sInf_le h

theorem le_minSymSize_of_forall {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {m : ℕ} (hunsat : ∃ s, SymRefutableInSize cfg F s)
    (h : ∀ s, SymRefutableInSize cfg F s → m ≤ s) : m ≤ minSymSize cfg F :=
  le_csInf hunsat h

theorem le_minResSize_of_forall {V : Type*} [DecidableEq V] {F : CNF V}
    {m : ℕ} (hunsat : ∃ s, F.RefutableInSize s)
    (h : ∀ s, F.RefutableInSize s → m ≤ s) : m ≤ minResSize F :=
  le_csInf hunsat h

/-! ### Prefix/append stability and soundness -/

theorem IsStaticJustified.toDyn {V : Type*} {steps : List (SymStep V)} {B : List (Clause V)}
    {idx : ℕ} (h : IsStaticJustified steps B idx) : IsDynJustified steps B idx := by
  induction h with
  | @ax idx c hidx hstep b hb heq =>
    unfold IsDynJustified
    simp only [hidx, ↓reduceDIte]
    exact Or.inl ⟨b, hb, by simpa [hstep, SymStep.clause] using heq⟩
  | @res idx i j v c hidx hstep hi hj _ _ ih₁ ih₂ =>
    unfold IsDynJustified
    simp only [hidx, ↓reduceDIte, hstep]
    exact Or.inr ⟨hi, hj, ih₁, ih₂⟩
  | @sym idx target φ B₀ c hidx hstep hprem =>
    unfold IsDynJustified
    simp only [hidx, ↓reduceDIte, hstep]
    exact Or.inr fun b hb => Or.inl (hprem b hb)

theorem IsStaticJustified.append {V : Type*} {steps extra : List (SymStep V)}
    {B : List (Clause V)} {idx : ℕ} (h : IsStaticJustified steps B idx) :
    IsStaticJustified (steps ++ extra) B idx := by
  induction h with
  | @ax idx c hidx hstep b hb heq =>
    have hlt : idx < (steps ++ extra).length := by simp; omega
    have hget : (steps ++ extra)[idx]'hlt = steps[idx] := List.getElem_append_left hidx
    exact .ax hlt (hget.trans hstep) hb heq
  | @res idx i j v c hidx hstep hi hj _ _ ih₁ ih₂ =>
    have hlt : idx < (steps ++ extra).length := by simp; omega
    have hget : (steps ++ extra)[idx]'hlt = steps[idx] := List.getElem_append_left hidx
    exact .res hlt (hget.trans hstep) hi hj ih₁ ih₂
  | @sym idx target φ B₀ c hidx hstep hprem =>
    have hlt : idx < (steps ++ extra).length := by simp; omega
    have hget : (steps ++ extra)[idx]'hlt = steps[idx] := List.getElem_append_left hidx
    exact .sym hlt (hget.trans hstep) hprem

theorem IsDynJustified.append {V : Type*} {steps extra : List (SymStep V)}
    {B : List (Clause V)} {idx : ℕ} (h : IsDynJustified steps B idx) :
    IsDynJustified (steps ++ extra) B idx := by
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    unfold IsDynJustified at h ⊢
    split_ifs at h with hidx
    have hlt : idx < (steps ++ extra).length := by simp; omega
    simp only [hlt, ↓reduceDIte]
    have hget : (steps ++ extra)[idx]'hlt = steps[idx]'hidx := List.getElem_append_left hidx
    rcases h with ⟨b, hb, heq⟩ | h2
    · exact Or.inl ⟨b, hb, hget ▸ heq⟩
    · refine Or.inr ?_
      rw [hget]
      cases hst : steps[idx]'hidx with
      | ax c => rw [hst] at h2; exact h2
      | res i j v c =>
        rw [hst] at h2
        obtain ⟨hi, hj, hJi, hJj⟩ := h2
        exact ⟨hi, hj, ih i hi hJi, ih j hj hJj⟩
      | sym φ target B₀ c =>
        rw [hst] at h2
        intro b hb
        rcases h2 b hb with h1 | ⟨k, hk, hJk, heq⟩
        · exact Or.inl h1
        · have hgetk : (steps ++ extra)[k]'(hk.trans hlt) = steps[k]'(hk.trans hidx) :=
            List.getElem_append_left (hk.trans hidx)
          exact Or.inr ⟨k, hk, ih k hk hJk, hgetk ▸ heq⟩

theorem IsStaticJustified.mono {V : Type*} {steps : List (SymStep V)} {B B' : List (Clause V)}
    {idx : ℕ} (h : IsStaticJustified steps B idx) (hsub : ∀ b ∈ B, b ∈ B') :
    IsStaticJustified steps B' idx := by
  induction h with
  | ax hidx hstep hb heq => exact .ax hidx hstep (hsub _ hb) heq
  | res hidx hstep hi hj _ _ ih₁ ih₂ => exact .res hidx hstep hi hj ih₁ ih₂
  | sym hidx hstep hprem =>
    exact .sym hidx hstep fun b hb => let ⟨b', hb', heq⟩ := hprem b hb; ⟨b', hsub _ hb', heq⟩

theorem SymStepValid.append {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {steps extra : List (SymStep V)} {idx : ℕ} (hidx : idx < steps.length)
    (hv : SymStepValid cfg F steps idx hidx) :
    SymStepValid cfg F (steps ++ extra) idx (by simp; omega) := by
  have hlt : idx < (steps ++ extra).length := by simp; omega
  have hget : (steps ++ extra)[idx]'hlt = steps[idx] := List.getElem_append_left hidx
  unfold SymStepValid at hv ⊢
  rw [hget]
  cases hst : steps[idx] with
  | ax c => rw [hst] at hv; exact hv
  | res i j v c =>
    rw [hst] at hv
    obtain ⟨hi, hj, h1, h2, rfl⟩ := hv
    have hgi : (steps ++ extra)[i]'(hi.trans hlt) = steps[i]'(hi.trans hidx) :=
      List.getElem_append_left (hi.trans hidx)
    have hgj : (steps ++ extra)[j]'(hj.trans hlt) = steps[j]'(hj.trans hidx) :=
      List.getElem_append_left (hj.trans hidx)
    exact ⟨hi, hj, hgi ▸ h1, hgj ▸ h2, by rw [hgi, hgj]⟩
  | sym φ target B c =>
    rw [hst] at hv
    obtain ⟨ht, hadm, rfl, hsc⟩ := hv
    have hgt : (steps ++ extra)[target]'(ht.trans hlt) = steps[target]'(ht.trans hidx) :=
      List.getElem_append_left (ht.trans hidx)
    refine ⟨ht, hadm, by rw [hgt], ?_⟩
    cases hscope : cfg.scope with
    | global =>
      rw [hscope] at hsc; exact ⟨hsc.1.append, hsc.2⟩
    | local_ =>
      rw [hscope] at hsc; exact ⟨hsc.1.append, hsc.2⟩
    | dynamic =>
      rw [hscope] at hsc
      obtain ⟨hJ, h1, h2⟩ := hsc
      refine ⟨hJ.append, fun b hb => ?_, fun b hb => ?_⟩
      · rcases h1 b hb with hbF | ⟨k, hk, heq⟩
        · exact Or.inl hbF
        · have hgk : (steps ++ extra)[k]'(hk.trans hlt) = steps[k]'(hk.trans hidx) :=
            List.getElem_append_left (hk.trans hidx)
          exact Or.inr ⟨k, hk, hgk ▸ heq⟩
      · rcases h2 b hb with hbF | ⟨k, hk, heq⟩
        · exact Or.inl hbF
        · have hgk : (steps ++ extra)[k]'(hk.trans hlt) = steps[k]'(hk.trans hidx) :=
            List.getElem_append_left (hk.trans hidx)
          exact Or.inr ⟨k, hk, hgk ▸ heq⟩

/-- Appending one valid step to a valid proof yields a valid proof. -/
theorem IsSymProof.snoc {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {steps : List (SymStep V)} {st : SymStep V} (hp : IsSymProof cfg F steps)
    (hst : SymStepValid cfg F (steps ++ [st]) steps.length (by simp)) :
    IsSymProof cfg F (steps ++ [st]) := by
  intro idx hidx
  rw [List.length_append, List.length_singleton] at hidx
  by_cases hlt : idx < steps.length
  · exact (hp idx hlt).append hlt
  · have heq : idx = steps.length := by omega
    subst heq
    exact hst

/-- Every line in a static proof (`global` or `local_`) is statically justified by `F`. -/
theorem isStaticJustified_formula_of_static {V : Type*} [DecidableEq V] {cfg : SymConfig}
    {F : CNF V} {steps : List (SymStep V)} (hstat : cfg.scope = .global ∨ cfg.scope = .local_)
    (hp : IsSymProof cfg F steps) :
    ∀ (idx : ℕ), idx < steps.length → IsStaticJustified steps F idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx
    have hv := hp idx hidx
    unfold SymStepValid at hv
    cases hst : steps[idx] with
    | ax c =>
      rw [hst] at hv
      obtain ⟨c', hc', heq⟩ := hv
      exact .ax hidx hst hc' heq
    | res i j v c =>
      rw [hst] at hv
      obtain ⟨hi, hj, -, -, -⟩ := hv
      exact .res hidx hst hi hj (ih i hi (hi.trans hidx)) (ih j hj (hj.trans hidx))
    | sym φ target B c =>
      rw [hst] at hv
      obtain ⟨-, -, -, hsc⟩ := hv
      refine .sym hidx hst fun b hb => ?_
      rcases hstat with hglob | hloc
      · rw [hglob] at hsc
        exact hsc.2.1.1 b (hsc.2.2 b hb)
      · rw [hloc] at hsc
        exact hsc.2.2 b hb

private theorem eval_of_dynJustified {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {steps : List (SymStep V)} (hproof : IsSymProof cfg F steps) :
    ∀ (idx : ℕ) (B : List (Clause V)), IsDynJustified steps B idx →
      ∀ {σ : V → Bool}, (∀ b ∈ B, b.eval σ = true) →
        ∀ (hidx : idx < steps.length), steps[idx].clause.eval σ = true := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro B hJ σ hσ hidx
    unfold IsDynJustified at hJ
    simp only [hidx, ↓reduceDIte] at hJ
    rcases hJ with ⟨b, hb, heq⟩ | h2
    · rw [heq.eval_eq σ]; exact hσ b hb
    · have hv := hproof idx hidx
      unfold SymStepValid at hv
      cases hstep : steps[idx] with
      | ax c => rw [hstep] at h2; exact False.elim h2
      | res i j v c =>
        rw [hstep] at h2 hv
        obtain ⟨hi, hj, hJi, hJj⟩ := h2
        obtain ⟨_, _, -, -, rfl⟩ := hv
        exact Clause.eval_resolvent v
          (ih i hi B hJi hσ (hi.trans hidx))
          (ih j hj B hJj hσ (hj.trans hidx))
      | sym φ target B₀ c =>
        rw [hstep] at h2 hv
        obtain ⟨ht, -, rfl, hsc⟩ := hv
        have hJ₀ : IsDynJustified steps B₀ target := by
          cases hscope : cfg.scope <;> rw [hscope] at hsc
          · exact hsc.1.toDyn
          · exact hsc.1.toDyn
          · exact hsc.1
        have hpull : ∀ b ∈ B₀, b.eval (φ.pullback σ) = true := by
          intro b hb
          rw [← LitSym.eval_applyClause]
          rcases h2 b hb with ⟨b', hb', heq⟩ | ⟨k, hk, hJk, heq⟩
          · rw [heq.eval_eq σ]; exact hσ b' hb'
          · rw [heq.eval_eq σ]; exact ih k hk B hJk hσ (hk.trans hidx)
        simpa [SymStep.clause, LitSym.eval_applyClause] using
          ih target ht B₀ hJ₀ hpull (ht.trans hidx)

/-- Every line of a valid `SymProof` is satisfied by every satisfying assignment of `F`. -/
theorem symProof_eval_eq_true {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V}
    {steps : List (SymStep V)} (hproof : IsSymProof cfg F steps)
    {σ : V → Bool} (hσ : F.eval σ = true) :
    ∀ (idx : ℕ) (hidx : idx < steps.length), steps[idx].clause.eval σ = true := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx
    have hv := hproof idx hidx
    unfold SymStepValid at hv
    cases hs : steps[idx] with
    | ax c =>
      rw [hs] at hv
      obtain ⟨c', hc', heq⟩ := hv
      rw [SymStep.clause, heq.eval_eq σ]
      exact (CNF.eval_eq_true_iff σ F).1 hσ c' hc'
    | res i j v c =>
      rw [hs] at hv
      obtain ⟨hi, hj, -, -, rfl⟩ := hv
      exact Clause.eval_resolvent v (ih i hi (hi.trans hidx)) (ih j hj (hj.trans hidx))
    | sym φ target B c =>
      rw [hs] at hv
      obtain ⟨ht, -, rfl, hscope⟩ := hv
      rw [SymStep.clause, LitSym.eval_applyClause]
      cases hsc : cfg.scope with
      | global =>
        rw [hsc] at hscope
        obtain ⟨hJ, hG, hBF⟩ := hscope
        refine eval_of_dynJustified hproof target B hJ.toDyn (fun b hb => ?_) (ht.trans hidx)
        rw [← LitSym.eval_applyClause]
        obtain ⟨b', hb', heq⟩ := hG.1 b (hBF b hb)
        rw [heq.eval_eq σ]
        exact (CNF.eval_eq_true_iff σ F).1 hσ b' hb'
      | local_ =>
        rw [hsc] at hscope
        obtain ⟨hJ, -, hloc⟩ := hscope
        refine eval_of_dynJustified hproof target B hJ.toDyn (fun b hb => ?_) (ht.trans hidx)
        rw [← LitSym.eval_applyClause]
        obtain ⟨b', hb', heq⟩ := hloc b hb
        rw [heq.eval_eq σ]
        exact (CNF.eval_eq_true_iff σ F).1 hσ b' hb'
      | dynamic =>
        rw [hsc] at hscope
        obtain ⟨hJ, -, hdyn⟩ := hscope
        refine eval_of_dynJustified hproof target B hJ (fun b hb => ?_) (ht.trans hidx)
        rw [← LitSym.eval_applyClause]
        rcases hdyn b hb with ⟨b', hb', heq⟩ | ⟨k, hk, heq⟩
        · rw [heq.eval_eq σ]
          exact (CNF.eval_eq_true_iff σ F).1 hσ b' hb'
        · rw [heq.eval_eq σ]
          exact ih k hk (hk.trans hidx)

/-- Soundness: if `F` is refutable in any symmetry system `cfg`, then `F` is unsatisfiable. -/
theorem symProof_sound {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V} {s : ℕ}
    (h : SymRefutableInSize cfg F s) : ¬ F.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨steps, hproof, ⟨st, hst, hnil⟩, -⟩ := h
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hst
  have hev := symProof_eval_eq_true hproof hσ idx hidx
  rw [hnil] at hev
  exact Bool.false_ne_true hev

/-- Every Resolution proof (`CNF.IsProof`) embeds directly into any symmetry system `cfg`
with the exact same number of lines. -/
theorem exists_symProof_of_resProof {V : Type*} [DecidableEq V] (cfg : SymConfig)
    {F : CNF V} {ls : List (Clause V)} (h : F.IsProof ls) :
    ∃ steps : List (SymStep V), IsSymProof cfg F steps ∧
      steps.map SymStep.clause = ls.reverse := by
  induction h with
  | nil =>
    exact ⟨[], fun idx hidx => by simp at hidx, rfl⟩
  | @mem ls c _ hc ih =>
    obtain ⟨steps, hproof, hmap⟩ := ih
    refine ⟨steps ++ [.ax c], hproof.snoc ?_, by simp [hmap, SymStep.clause]⟩
    unfold SymStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨c, hc, ClauseEquiv.refl c⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨steps, hproof, hmap⟩ := ih
    have hc₁ : c₁ ∈ steps.map SymStep.clause := by rw [hmap]; simpa using h₁
    have hc₂ : c₂ ∈ steps.map SymStep.clause := by rw [hmap]; simpa using h₂
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hc₁
    obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.1 hc₂
    rw [List.length_map] at hi hj
    rw [List.getElem_map] at hci hcj
    refine ⟨steps ++ [.res i j v (c₁.resolvent c₂ v)], hproof.snoc ?_,
      by simp [hmap, SymStep.clause]⟩
    unfold SymStepValid
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    have hgi : (steps ++ [.res i j v (c₁.resolvent c₂ v)])[i]'(by simp; omega) = steps[i] :=
      List.getElem_append_left hi
    have hgj : (steps ++ [.res i j v (c₁.resolvent c₂ v)])[j]'(by simp; omega) = steps[j] :=
      List.getElem_append_left hj
    exact ⟨hi, hj, hgi ▸ hci.symm ▸ hv₁, hgj ▸ hcj.symm ▸ hv₂, by rw [hgi, hgj, hci, hcj]⟩

/-- Every Resolution refutation of size `s` is a valid refutation of size `s` in any symmetry
system `cfg`. -/
theorem symRefutableInSize_of_res {V : Type*} [DecidableEq V] (cfg : SymConfig) {F : CNF V}
    {s : ℕ} (h : F.RefutableInSize s) : SymRefutableInSize cfg F s := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨steps, hsp, hmap⟩ := exists_symProof_of_resProof cfg hp
  have hmem : ([] : Clause V) ∈ steps.map SymStep.clause := by rw [hmap]; simpa using hnil
  obtain ⟨st, hst, hcl⟩ := List.mem_map.1 hmem
  have hslen : steps.length = ls.length := by
    have := congrArg List.length hmap
    simpa using this
  exact ⟨steps, hsp, ⟨st, hst, hcl⟩, hslen.le.trans hlen⟩

/-- Completeness and soundness: a formula `F` is refutable in `cfg` iff `F` is unsatisfiable. -/
theorem exists_symRefutableInSize_iff_not_satisfiable {V : Type*} [DecidableEq V]
    (cfg : SymConfig) (F : CNF V) :
    (∃ s, SymRefutableInSize cfg F s) ↔ ¬ F.Satisfiable := by
  constructor
  · rintro ⟨s, hs⟩
    exact symProof_sound hs
  · intro hunsat
    obtain ⟨s, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
    exact ⟨s, symRefutableInSize_of_res cfg hs⟩

/-- Resolution is simulated by every symmetry system. -/
theorem minSymSize_le_minResSize {V : Type*} [DecidableEq V] (cfg : SymConfig) {F : CNF V}
    (hunsat : ¬ F.Satisfiable) : minSymSize cfg F ≤ minResSize F := by
  obtain ⟨s, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
  have hmem : minResSize F ∈ {s | F.RefutableInSize s} := Nat.sInf_mem ⟨s, hs⟩
  exact minSymSize_le_of_refutable (symRefutableInSize_of_res cfg hmem)

/-! ### Monotonicity across symmetry configurations -/

/-- Monotonicity of valid symmetry proofs in support size, scope, and complementation. -/
theorem IsSymProof.mono_config {V : Type*} [DecidableEq V] {cfg₁ cfg₂ : SymConfig} {F : CNF V}
    {steps : List (SymStep V)}
    (hscope : cfg₁.scope.le cfg₂.scope)
    (hcomp : cfg₁.allowComp = true → cfg₂.allowComp = true)
    (hbound : cfg₁.bound ≤ cfg₂.bound)
    (hp : IsSymProof cfg₁ F steps) : IsSymProof cfg₂ F steps := by
  intro idx hidx
  have hv := hp idx hidx
  unfold SymStepValid at hv ⊢
  cases hst : steps[idx] with
  | ax c => rw [hst] at hv; exact hv
  | res i j v c => rw [hst] at hv; exact hv
  | sym φ target B c =>
    rw [hst] at hv
    obtain ⟨ht, ⟨hk, hpos⟩, rfl, hsc⟩ := hv
    have hadm₂ : cfg₂.Admissible φ :=
      ⟨LitSym.isKSymmetry_mono hk hbound, fun h2 => hpos (by
        cases h1 : cfg₁.allowComp
        · rfl
        · exact absurd (hcomp h1) (by rw [h2]; decide))⟩
    refine ⟨ht, hadm₂, rfl, ?_⟩
    cases hs1 : cfg₁.scope <;> cases hs2 : cfg₂.scope <;>
      simp only [SymScope.le, hs1, hs2] at hscope hsc ⊢
    · exact hsc
    · exact ⟨hsc.1, hsc.2.1.isLocalSym hsc.2.2⟩
    · exact ⟨hsc.1.toDyn, fun b hb => Or.inl (hsc.2.2 b hb),
        fun b hb => Or.inl (hsc.2.1.1 b (hsc.2.2 b hb))⟩
    · exact hsc
    · exact ⟨hsc.1.toDyn, fun b hb => Or.inl (hsc.2.1 b hb),
        fun b hb => Or.inl (hsc.2.2 b hb)⟩
    · exact hsc

/-- Monotonicity of refutation size across symmetry configurations. -/
theorem SymRefutableInSize.mono_config {V : Type*} [DecidableEq V] {cfg₁ cfg₂ : SymConfig}
    {F : CNF V} {s : ℕ}
    (hscope : cfg₁.scope.le cfg₂.scope)
    (hcomp : cfg₁.allowComp = true → cfg₂.allowComp = true)
    (hbound : cfg₁.bound ≤ cfg₂.bound)
    (h : SymRefutableInSize cfg₁ F s) : SymRefutableInSize cfg₂ F s := by
  obtain ⟨steps, hp, hnil, hlen⟩ := h
  exact ⟨steps, hp.mono_config hscope hcomp hbound, hnil, hlen⟩

theorem minSymSize_mono_config {V : Type*} [DecidableEq V] {cfg₁ cfg₂ : SymConfig}
    {F : CNF V} (hunsat : ¬ F.Satisfiable)
    (hscope : cfg₁.scope.le cfg₂.scope)
    (hcomp : cfg₁.allowComp = true → cfg₂.allowComp = true)
    (hbound : cfg₁.bound ≤ cfg₂.bound) :
    minSymSize cfg₂ F ≤ minSymSize cfg₁ F := by
  obtain ⟨s, hs⟩ := (exists_symRefutableInSize_iff_not_satisfiable cfg₁ F).2 hunsat
  have hmem : minSymSize cfg₁ F ∈ {s | SymRefutableInSize cfg₁ F s} := Nat.sInf_mem ⟨s, hs⟩
  exact minSymSize_le_of_refutable (hmem.mono_config hscope hcomp hbound)

/-! ### Weakening elimination for static symmetry systems -/

/-- Proof steps augmented with the weakening rule (`A ⊢ A ∨ x`). -/
inductive SymStepW (V : Type*) where
  | ax (c : Clause V)
  | res (i j : ℕ) (v : V) (c : Clause V)
  | weaken (i : ℕ) (c : Clause V)
  | sym (φ : LitSym V) (target : ℕ) (B : List (Clause V)) (c : Clause V)

/-- Extract the clause of a weakening-augmented proof step. -/
def SymStepW.clause {V : Type*} : SymStepW V → Clause V
  | .ax c => c
  | .res _ _ _ c => c
  | .weaken _ c => c
  | .sym _ _ _ c => c

/-- Static justification relation for weakening-augmented proofs. -/
inductive IsStaticJustifiedW {V : Type*} (steps : List (SymStepW V))
    (B : List (Clause V)) : ℕ → Prop
  | ax {idx : ℕ} {c : Clause V} (hidx : idx < steps.length)
      (hstep : steps[idx] = .ax c) {b : Clause V} (hb : b ∈ B) (heq : ClauseEquiv c b) :
      IsStaticJustifiedW steps B idx
  | res {idx i j : ℕ} {v : V} {c : Clause V} (hidx : idx < steps.length)
      (hstep : steps[idx] = .res i j v c) (hi : i < idx) (hj : j < idx)
      (hJi : IsStaticJustifiedW steps B i) (hJj : IsStaticJustifiedW steps B j) :
      IsStaticJustifiedW steps B idx
  | weaken {idx i : ℕ} {c : Clause V} (hidx : idx < steps.length)
      (hstep : steps[idx] = .weaken i c) (hi : i < idx)
      (hJi : IsStaticJustifiedW steps B i) :
      IsStaticJustifiedW steps B idx
  | sym {idx target : ℕ} {φ : LitSym V} {B₀ : List (Clause V)} {c : Clause V}
      (hidx : idx < steps.length) (hstep : steps[idx] = .sym φ target B₀ c)
      (hprem : ∀ b ∈ B₀, ∃ b' ∈ B, ClauseEquiv (φ.applyClause b) b') :
      IsStaticJustifiedW steps B idx

/-- Step validity for static symmetry systems with weakening. -/
def SymStepValidW {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (steps : List (SymStepW V)) (idx : ℕ) (hidx : idx < steps.length) : Prop :=
  match steps[idx] with
  | .ax c => ∃ c' ∈ F, ClauseEquiv c c'
  | .res i j v c =>
      ∃ (hi : i < idx) (hj : j < idx),
        (v, true) ∈ (steps[i]'(hi.trans hidx)).clause ∧
        (v, false) ∈ (steps[j]'(hj.trans hidx)).clause ∧
        c = (steps[i]'(hi.trans hidx)).clause.resolvent (steps[j]'(hj.trans hidx)).clause v
  | .weaken i c =>
      ∃ (hi : i < idx), ClauseSub (steps[i]'(hi.trans hidx)).clause c
  | .sym φ target B c =>
      ∃ (ht : target < idx),
        cfg.Admissible φ ∧
        c = φ.applyClause (steps[target]'(ht.trans hidx)).clause ∧
        IsStaticJustifiedW steps B target ∧
        match cfg.scope with
        | .global => φ.IsGlobalSym F ∧ (∀ b ∈ B, b ∈ F)
        | .local_ => φ.IsLocalSym F B
        | .dynamic => False

/-- A valid static symmetry proof with weakening. -/
def IsSymProofW {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (steps : List (SymStepW V)) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < steps.length), SymStepValidW cfg F steps idx hidx

/-- Refutability with weakening in at most `s` steps. -/
def SymRefutableInSizeW {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (s : ℕ) : Prop :=
  ∃ steps : List (SymStepW V), IsSymProofW cfg F steps ∧
    (∃ st ∈ steps, st.clause = []) ∧ steps.length ≤ s

private structure WeakenElimState {V : Type*} [DecidableEq V] (cfg : SymConfig) (F : CNF V)
    (stepsW : List (SymStepW V)) (n : ℕ) where
  out : List (SymStep V)
  hproof : IsSymProof cfg F out
  hlen : out.length ≤ n
  mapIdx : ∀ i, i < n → ℕ
  hmapLt : ∀ i (hi : i < n), mapIdx i hi < out.length
  hsub : ∀ i (hi : i < n) (hiW : i < stepsW.length),
    ClauseSub (out[mapIdx i hi]'(hmapLt i hi)).clause stepsW[i].clause
  hjust : ∀ i (hi : i < n) (B : List (Clause V)),
    IsStaticJustifiedW stepsW B i → IsStaticJustified out B (mapIdx i hi)

/-- For every static symmetry system (`global` or `local_`), any proof with weakening can be
transformed into a weakening-free proof of at most the same length. -/
theorem weakening_elim_static {V : Type*} [DecidableEq V] {cfg : SymConfig} {F : CNF V} {s : ℕ}
    (hstat : cfg.scope = .global ∨ cfg.scope = .local_)
    (h : SymRefutableInSizeW cfg F s) : SymRefutableInSize cfg F s := by
  obtain ⟨stepsW, hpW, ⟨st, hst, hnil⟩, hlenW⟩ := h
  have hbuild : ∀ n, n ≤ stepsW.length → Nonempty (WeakenElimState cfg F stepsW n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨{
        out := []
        hproof := fun idx hidx => by simp at hidx
        hlen := le_rfl
        mapIdx := fun _ hi => absurd hi (Nat.not_lt_zero _)
        hmapLt := fun _ hi => absurd hi (Nat.not_lt_zero _)
        hsub := fun _ hi _ => absurd hi (Nat.not_lt_zero _)
        hjust := fun _ hi _ _ => absurd hi (Nat.not_lt_zero _)
      }⟩
    | succ n ih =>
      intro hn
      obtain ⟨stN⟩ := ih (Nat.le_of_succ_le hn)
      have hnW : n < stepsW.length := hn
      have hv := hpW n hnW
      unfold SymStepValidW at hv
      cases hstep : stepsW[n] with
      | ax c =>
        rw [hstep] at hv
        obtain ⟨c', hc', heq⟩ := hv
        let out' := stN.out ++ [.ax c]
        have hp' : IsSymProof cfg F out' := stN.hproof.snoc (by
          unfold SymStepValid
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          exact ⟨c', hc', heq⟩)
        refine ⟨{
          out := out'
          hproof := hp'
          hlen := by
            have := stN.hlen
            simp only [out', List.length_append, List.length_singleton]
            omega
          mapIdx := fun i hi => if hlt : i < n then stN.mapIdx i hlt else stN.out.length
          hmapLt := fun i hi => by
            by_cases hlt : i < n
            · simp only [hlt, ↓reduceDIte, out', List.length_append, List.length_singleton]
              have := stN.hmapLt i hlt; omega
            · simp [hlt, out']
          hsub := fun i hi hiW => by
            by_cases hlt : i < n
            · simp only [hlt, ↓reduceDIte]
              have hget : out'[stN.mapIdx i hlt]'(by
                  simp only [out', List.length_append, List.length_singleton]
                  have := stN.hmapLt i hlt; omega) =
                stN.out[stN.mapIdx i hlt]'(stN.hmapLt i hlt) :=
                List.getElem_append_left (stN.hmapLt i hlt)
              rw [hget]
              exact stN.hsub i hlt hiW
            · have hin : i = n := by omega
              subst hin
              simp only [hlt, ↓reduceDIte, out', List.getElem_append_right (le_refl _),
                Nat.sub_self, List.getElem_singleton, hstep, SymStep.clause, SymStepW.clause]
              exact ClauseSub.refl c
          hjust := fun i hi B hJ => by
            by_cases hlt : i < n
            · simp only [hlt, ↓reduceDIte]
              exact (stN.hjust i hlt B hJ).append
            · have hin : i = n := by omega
              subst hin
              simp only [hlt, ↓reduceDIte]
              cases hJ with
              | ax _ hst' hb heq' =>
                rw [hstep] at hst'; cases hst'
                exact .ax (by simp [out']) (by simp [out']) hb heq'
              | res _ hst' => rw [hstep] at hst'; cases hst'
              | weaken _ hst' => rw [hstep] at hst'; cases hst'
              | sym _ hst' => rw [hstep] at hst'; cases hst'
        }⟩
      | weaken i c =>
        rw [hstep] at hv
        obtain ⟨hi, hsubic⟩ := hv
        refine ⟨{
          out := stN.out
          hproof := stN.hproof
          hlen := stN.hlen.trans (Nat.le_succ n)
          mapIdx := fun k hk => if hlt : k < n then stN.mapIdx k hlt else stN.mapIdx i hi
          hmapLt := fun k hk => by
            by_cases hlt : k < n
            · simp only [hlt, ↓reduceDIte]; exact stN.hmapLt k hlt
            · simp only [hlt, ↓reduceDIte]; exact stN.hmapLt i hi
          hsub := fun k hk hkW => by
            by_cases hlt : k < n
            · simp only [hlt, ↓reduceDIte]; exact stN.hsub k hlt hkW
            · have hkn : k = n := by omega
              subst hkn
              simp only [hlt, ↓reduceDIte, hstep, SymStepW.clause]
              exact (stN.hsub i hi (hi.trans hnW)).trans hsubic
          hjust := fun k hk B hJ => by
            by_cases hlt : k < n
            · simp only [hlt, ↓reduceDIte]; exact stN.hjust k hlt B hJ
            · have hkn : k = n := by omega
              subst hkn
              simp only [hlt, ↓reduceDIte]
              cases hJ with
              | ax _ hst' => rw [hstep] at hst'; cases hst'
              | res _ hst' => rw [hstep] at hst'; cases hst'
              | weaken _ hst' _ hJi =>
                rw [hstep] at hst'; cases hst'
                exact stN.hjust i hi B hJi
              | sym _ hst' => rw [hstep] at hst'; cases hst'
        }⟩
      | res i j v c =>
        rw [hstep] at hv
        obtain ⟨hi, hj, _, _, rfl⟩ := hv
        set i' := stN.mapIdx i hi
        set j' := stN.mapIdx j hj
        have hi' : i' < stN.out.length := stN.hmapLt i hi
        have hj' : j' < stN.out.length := stN.hmapLt j hj
        set D₁ := stN.out[i'].clause
        set D₂ := stN.out[j'].clause
        by_cases hv1 : (v, true) ∈ D₁
        · by_cases hv2 : (v, false) ∈ D₂
          · let R := D₁.resolvent D₂ v
            let out' := stN.out ++ [.res i' j' v R]
            have hp' : IsSymProof cfg F out' := stN.hproof.snoc (by
              unfold SymStepValid
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_singleton]
              have hgi : out'[i']'(by simp [out']; omega) = stN.out[i'] :=
                List.getElem_append_left hi'
              have hgj : out'[j']'(by simp [out']; omega) = stN.out[j'] :=
                List.getElem_append_left hj'
              exact ⟨hi', hj', hgi ▸ hv1, hgj ▸ hv2, by rw [hgi, hgj]⟩)
            refine ⟨{
              out := out'
              hproof := hp'
              hlen := by
                have := stN.hlen
                simp only [out', List.length_append, List.length_singleton]
                omega
              mapIdx := fun k hk => if hlt : k < n then stN.mapIdx k hlt else stN.out.length
              hmapLt := fun k hk => by
                by_cases hlt : k < n
                · simp only [hlt, ↓reduceDIte, out', List.length_append, List.length_singleton]
                  have := stN.hmapLt k hlt; omega
                · simp [hlt, out']
              hsub := fun k hk hkW => by
                by_cases hlt : k < n
                · simp only [hlt, ↓reduceDIte]
                  have hget : out'[stN.mapIdx k hlt]'(by
                      simp only [out', List.length_append, List.length_singleton]
                      have := stN.hmapLt k hlt; omega) =
                    stN.out[stN.mapIdx k hlt]'(stN.hmapLt k hlt) :=
                    List.getElem_append_left (stN.hmapLt k hlt)
                  rw [hget]; exact stN.hsub k hlt hkW
                · have hkn : k = n := by omega
                  subst hkn
                  simp only [hlt, ↓reduceDIte, out', List.getElem_append_right (le_refl _),
                    Nat.sub_self, List.getElem_singleton, hstep, SymStep.clause, SymStepW.clause]
                  exact Clause.resolvent_subset_resolvent
                    (stN.hsub i hi (hi.trans hnW)) (stN.hsub j hj (hj.trans hnW))
              hjust := fun k hk B hJ => by
                by_cases hlt : k < n
                · simp only [hlt, ↓reduceDIte]; exact (stN.hjust k hlt B hJ).append
                · have hkn : k = n := by omega
                  subst hkn
                  simp only [hlt, ↓reduceDIte]
                  cases hJ with
                  | ax _ hst' => rw [hstep] at hst'; cases hst'
                  | weaken _ hst' => rw [hstep] at hst'; cases hst'
                  | sym _ hst' => rw [hstep] at hst'; cases hst'
                  | res _ hst' _ _ hJi hJj =>
                    rw [hstep] at hst'; cases hst'
                    exact .res (v := v) (c := R) (by simp [out']) (by simp [out']) hi' hj'
                      (stN.hjust i hi B hJi).append (stN.hjust j hj B hJj).append
            }⟩
          · refine ⟨{
              out := stN.out
              hproof := stN.hproof
              hlen := stN.hlen.trans (Nat.le_succ n)
              mapIdx := fun k hk => if hlt : k < n then stN.mapIdx k hlt else j'
              hmapLt := fun k hk => by
                by_cases hlt : k < n
                · simp only [hlt, ↓reduceDIte]; exact stN.hmapLt k hlt
                · simp only [hlt, ↓reduceDIte]; exact hj'
              hsub := fun k hk hkW => by
                by_cases hlt : k < n
                · simp only [hlt, ↓reduceDIte]; exact stN.hsub k hlt hkW
                · have hkn : k = n := by omega
                  subst hkn
                  simp only [hlt, ↓reduceDIte, hstep, SymStepW.clause]
                  exact Clause.subset_resolvent_right (stN.hsub j hj (hj.trans hnW)) hv2
              hjust := fun k hk B hJ => by
                by_cases hlt : k < n
                · simp only [hlt, ↓reduceDIte]; exact stN.hjust k hlt B hJ
                · have hkn : k = n := by omega
                  subst hkn
                  simp only [hlt, ↓reduceDIte]
                  cases hJ with
                  | ax _ hst' => rw [hstep] at hst'; cases hst'
                  | weaken _ hst' => rw [hstep] at hst'; cases hst'
                  | sym _ hst' => rw [hstep] at hst'; cases hst'
                  | res _ hst' _ _ _ hJj =>
                    rw [hstep] at hst'; cases hst'
                    exact stN.hjust j hj B hJj
            }⟩
        · refine ⟨{
            out := stN.out
            hproof := stN.hproof
            hlen := stN.hlen.trans (Nat.le_succ n)
            mapIdx := fun k hk => if hlt : k < n then stN.mapIdx k hlt else i'
            hmapLt := fun k hk => by
              by_cases hlt : k < n
              · simp only [hlt, ↓reduceDIte]; exact stN.hmapLt k hlt
              · simp only [hlt, ↓reduceDIte]; exact hi'
            hsub := fun k hk hkW => by
              by_cases hlt : k < n
              · simp only [hlt, ↓reduceDIte]; exact stN.hsub k hlt hkW
              · have hkn : k = n := by omega
                subst hkn
                simp only [hlt, ↓reduceDIte, hstep, SymStepW.clause]
                exact Clause.subset_resolvent_left (stN.hsub i hi (hi.trans hnW)) hv1
            hjust := fun k hk B hJ => by
              by_cases hlt : k < n
              · simp only [hlt, ↓reduceDIte]; exact stN.hjust k hlt B hJ
              · have hkn : k = n := by omega
                subst hkn
                simp only [hlt, ↓reduceDIte]
                cases hJ with
                | ax _ hst' => rw [hstep] at hst'; cases hst'
                | weaken _ hst' => rw [hstep] at hst'; cases hst'
                | sym _ hst' => rw [hstep] at hst'; cases hst'
                | res _ hst' _ _ hJi _ =>
                  rw [hstep] at hst'; cases hst'
                  exact stN.hjust i hi B hJi
          }⟩
      | sym φ target B c =>
        rw [hstep] at hv
        obtain ⟨ht, hadm, rfl, hJW, hsc⟩ := hv
        set t' := stN.mapIdx target ht
        have ht' : t' < stN.out.length := stN.hmapLt target ht
        let out' := stN.out ++ [.sym φ t' B (φ.applyClause stN.out[t'].clause)]
        have hJt' : IsStaticJustified stN.out B t' := stN.hjust target ht B hJW
        have hp' : IsSymProof cfg F out' := stN.hproof.snoc (by
          unfold SymStepValid
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          have hgt : out'[t']'(by simp [out']; omega) = stN.out[t'] :=
            List.getElem_append_left ht'
          refine ⟨ht', hadm, by rw [hgt], ?_⟩
          rcases hstat with hglob | hloc
          · rw [hglob] at hsc ⊢; exact ⟨hJt'.append, hsc⟩
          · rw [hloc] at hsc ⊢; exact ⟨hJt'.append, hsc⟩)
        refine ⟨{
          out := out'
          hproof := hp'
          hlen := by
            have := stN.hlen
            simp only [out', List.length_append, List.length_singleton]
            omega
          mapIdx := fun k hk => if hlt : k < n then stN.mapIdx k hlt else stN.out.length
          hmapLt := fun k hk => by
            by_cases hlt : k < n
            · simp only [hlt, ↓reduceDIte, out', List.length_append, List.length_singleton]
              have := stN.hmapLt k hlt; omega
            · simp [hlt, out']
          hsub := fun k hk hkW => by
            by_cases hlt : k < n
            · simp only [hlt, ↓reduceDIte]
              have hget : out'[stN.mapIdx k hlt]'(by
                  simp only [out', List.length_append, List.length_singleton]
                  have := stN.hmapLt k hlt; omega) =
                stN.out[stN.mapIdx k hlt]'(stN.hmapLt k hlt) :=
                List.getElem_append_left (stN.hmapLt k hlt)
              rw [hget]; exact stN.hsub k hlt hkW
            · have hkn : k = n := by omega
              subst hkn
              simp only [hlt, ↓reduceDIte, out', List.getElem_append_right (le_refl _),
                Nat.sub_self, List.getElem_singleton, hstep, SymStep.clause, SymStepW.clause]
              exact LitSym.applyClause_sub (stN.hsub target ht (ht.trans hnW))
          hjust := fun k hk B' hJ => by
            by_cases hlt : k < n
            · simp only [hlt, ↓reduceDIte]; exact (stN.hjust k hlt B' hJ).append
            · have hkn : k = n := by omega
              subst hkn
              simp only [hlt, ↓reduceDIte]
              cases hJ with
              | ax _ hst' => rw [hstep] at hst'; cases hst'
              | res _ hst' => rw [hstep] at hst'; cases hst'
              | weaken _ hst' => rw [hstep] at hst'; cases hst'
              | sym _ hst' hprem =>
                rw [hstep] at hst'; cases hst'
                exact .sym (target := t') (c := φ.applyClause stN.out[t'].clause)
                  (by simp [out']) (by simp [out']) hprem
        }⟩
  obtain ⟨stFinal⟩ := hbuild stepsW.length le_rfl
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hst
  have hsubNil : ClauseSub (stFinal.out[stFinal.mapIdx idx hidx]'(stFinal.hmapLt idx hidx)).clause
      [] := by
    simpa [hnil] using stFinal.hsub idx hidx hidx
  exact ⟨stFinal.out, stFinal.hproof,
    ⟨stFinal.out[stFinal.mapIdx idx hidx]'(stFinal.hmapLt idx hidx),
      List.getElem_mem (stFinal.hmapLt idx hidx), hsubNil.eq_nil⟩,
    stFinal.hlen.trans hlenW⟩

end CslibFrontier.Logics.Propositional.Resolution
