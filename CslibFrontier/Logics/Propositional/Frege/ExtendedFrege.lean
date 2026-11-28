module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Propositional Extended Frege Systems and Frege Completeness

This module develops propositional proof-complexity foundations on top of the Hilbert-style
propositional Frege system (`Cslib.Logic.PL.Frege`):

- Formula utilities for biconditionals (`propIff`), atom occurrence sets (`propVars`), uniform
  substitution (`Proposition.subst`) preserving Frege axioms and derivations (`isProof_subst`,
  `derivSubst`), single-variable substitution (`substVar`), and clause-to-formula lifting into
  an extended atom space (`liftClauseFormula`).
- Size-tracked natural-deduction combinators (`derivMonoHyp`, `derivDeduct`, `derivDeductList`,
  `derivCut1`, `derivByContra`, `derivEfq`, `derivExFalso`, `derivTop`, `derivAndI`, `derivAndEL`,
  `derivAndER`, `derivOrIL`, `derivOrIR`, `derivOrE`, `derivIffI`, `derivIffMP`, `derivIffMPR`,
  `derivLem`, `derivCaseSplit`, `derivImpsElim`).
- Semantic completeness of propositional Frege (`frege_complete_tautology`): every propositional
  tautology over any atom type is derivable from no hypotheses.
- Propositional Extended Frege (`EFrege`): acyclic extension definitions (`EFrege.ExtDef`,
  `EFrege.ValidExts`), size-bounded CNF refutations (`EFrege.RefutableInSize`), semantic soundness
  (`EFrege.sound`), CNF size (`cnfSize`), and polynomial boundedness
  (`PropositionalEFregePolyBounded`).

## Main definitions

- `CslibFrontier.Logics.Propositional.Frege.propIff`,
  `CslibFrontier.Logics.Propositional.Frege.propVars`,
  `CslibFrontier.Logics.Propositional.Frege.substVar`,
  `CslibFrontier.Logics.Propositional.Frege.liftClauseFormula`: propositional formula utilities.
- `CslibFrontier.Logics.Propositional.Frege.EFrege.ExtDef`,
  `CslibFrontier.Logics.Propositional.Frege.EFrege.ValidExts`,
  `CslibFrontier.Logics.Propositional.Frege.EFrege.RefutableInSize`: propositional Extended Frege.
- `CslibFrontier.Logics.Propositional.Frege.cnfSize`,
  `CslibFrontier.Logics.Propositional.Frege.PropositionalEFregePolyBounded`: CNF syntactic size
  and polynomial boundedness of Extended Frege.

## Main results

- `CslibFrontier.Logics.Propositional.Frege.isProof_subst`,
  `CslibFrontier.Logics.Propositional.Frege.derivSubst`: substitution closure of Frege proofs.
- `CslibFrontier.Logics.Propositional.Frege.frege_complete_tautology`: semantic completeness of
  propositional Frege.
- `CslibFrontier.Logics.Propositional.Frege.EFrege.sound`: soundness of propositional Extended
  Frege.
-/

public section

namespace CslibFrontier.Logics.Propositional.Frege

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

/-! ### Formula utilities: biconditional, variables, substitution -/

section FormulaUtils

variable {W W' : Type*}

/-- Propositional biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def propIff (φ ψ : Formula W) : Formula W :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Boolean semantics of `propIff`. -/
@[simp] theorem eval_propIff (σ : W → Bool) (φ ψ : Formula W) :
    (propIff φ ψ).eval σ = decide (φ.eval σ = ψ.eval σ) := by
  simp only [propIff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases φ.eval σ <;> cases ψ.eval σ <;> rfl

/-- Boolean semantics of `⊤ : Formula W`. -/
@[simp] theorem eval_top_bool (σ : W → Bool) : (⊤ : Formula W).eval σ = true := rfl

/-- Boolean semantics of `Proposition.neg`. -/
theorem eval_neg_bool (σ : W → Bool) (φ : Formula W) :
    (Proposition.neg φ).eval σ = !φ.eval σ := by
  simp [Proposition.neg]

/-- Finite set of atoms occurring in a propositional formula. -/
@[expose] def propVars [DecidableEq W] : Formula W → Finset W
  | .atom x => {x}
  | .falsum => ∅
  | .and a b => propVars a ∪ propVars b
  | .or a b => propVars a ∪ propVars b
  | .imp a b => propVars a ∪ propVars b

/-- Formula evaluation depends only on the atoms in `propVars`. -/
theorem eval_congr_propVars [DecidableEq W] {φ : Formula W} {σ₁ σ₂ : W → Bool}
    (h : ∀ x ∈ propVars φ, σ₁ x = σ₂ x) : φ.eval σ₁ = φ.eval σ₂ := by
  induction φ with
  | atom x => exact h x (by simp [propVars])
  | falsum => rfl
  | and a b iha ihb =>
    simp only [Proposition.eval_and_bool,
      iha fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihb fun x hx ↦ h x (Finset.mem_union_right _ hx)]
  | or a b iha ihb =>
    simp only [Proposition.eval_or_bool,
      iha fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihb fun x hx ↦ h x (Finset.mem_union_right _ hx)]
  | imp a b iha ihb =>
    simp only [Proposition.eval_imp_bool,
      iha fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihb fun x hx ↦ h x (Finset.mem_union_right _ hx)]

/-- Variables occurring in an iterated implication `imps Δ φ`. -/
theorem propVars_imps [DecidableEq W] (Δ : List (Formula W)) (φ : Formula W) :
    ∀ x, x ∈ propVars (imps Δ φ) ↔ (∃ δ ∈ Δ, x ∈ propVars δ) ∨ x ∈ propVars φ := by
  induction Δ with
  | nil => simp [imps]
  | cons a Δ ih =>
    intro x
    simp only [imps_cons, propVars, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨δ, hδ, hx⟩ | hφ)
      · exact Or.inl ⟨a, Or.inl rfl, ha⟩
      · exact Or.inl ⟨δ, Or.inr hδ, hx⟩
      · exact Or.inr hφ
    · rintro (⟨δ, rfl | hδ, hx⟩ | hφ)
      · exact Or.inl hx
      · exact Or.inr (Or.inl ⟨δ, hδ, hx⟩)
      · exact Or.inr (Or.inr hφ)

/-- Variables of `Literal.negFormula`. -/
theorem propVars_negFormula [DecidableEq W] (l : Literal W) :
    propVars l.negFormula = {l.1} := by
  rcases l with ⟨w, b⟩
  cases b <;> simp [Literal.negFormula, Proposition.neg, propVars]

/-- Variables occurring in `Clause.toFormula` come from literals of the clause. -/
theorem mem_propVars_toFormula [DecidableEq W] {c : Clause W} {x : W} :
    x ∈ propVars c.toFormula → ∃ b : Bool, (x, b) ∈ c := by
  intro hx
  rw [Clause.toFormula, propVars_imps] at hx
  rcases hx with ⟨δ, hδ, hxδ⟩ | hxbot
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hδ
    rw [propVars_negFormula, Finset.mem_singleton] at hxδ
    exact ⟨l.2, hxδ ▸ List.mem_dedup.1 hl⟩
  · simp [propVars] at hxbot

/-- Structural simp rule for `Proposition.subst` on atoms. -/
@[simp] theorem subst_atom (f : W → Formula W') (x : W) :
    (Proposition.atom x).subst f = f x := rfl

/-- Structural simp rule for `Proposition.subst` on falsum. -/
@[simp] theorem subst_falsum (f : W → Formula W') :
    (Proposition.falsum : Formula W).subst f = .falsum := rfl

/-- Structural simp rule for `Proposition.subst` on conjunctions. -/
@[simp] theorem subst_and (f : W → Formula W') (a b : Formula W) :
    (Proposition.and a b).subst f = .and (a.subst f) (b.subst f) := rfl

/-- Structural simp rule for `Proposition.subst` on disjunctions. -/
@[simp] theorem subst_or (f : W → Formula W') (a b : Formula W) :
    (Proposition.or a b).subst f = .or (a.subst f) (b.subst f) := rfl

/-- Structural simp rule for `Proposition.subst` on implications. -/
@[simp] theorem subst_imp (f : W → Formula W') (a b : Formula W) :
    (Proposition.imp a b).subst f = .imp (a.subst f) (b.subst f) := rfl

/-- Evaluation commutes with `Proposition.subst`. -/
theorem eval_subst (f : W → Formula W') (σ : W' → Bool) (φ : Formula W) :
    (φ.subst f).eval σ = φ.eval (fun x ↦ (f x).eval σ) := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | and a b iha ihb => simp [iha, ihb]
  | or a b iha ihb => simp [iha, ihb]
  | imp a b iha ihb => simp [iha, ihb]

/-- `Proposition.subst` distributes over `imps`. -/
theorem subst_imps (f : W → Formula W') (Δ : List (Formula W)) (φ : Formula W) :
    (imps Δ φ).subst f = imps (Δ.map (·.subst f)) (φ.subst f) := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih => simp [imps_cons, ih]

/-- `Proposition.subst` distributes over `propIff`. -/
theorem subst_propIff (f : W → Formula W') (φ ψ : Formula W) :
    (propIff φ ψ).subst f = propIff (φ.subst f) (ψ.subst f) := rfl

/-- `Proposition.subst` preserves `Frege.IsAxiom`. -/
theorem isAxiom_subst {φ : Formula W} (h : IsAxiom φ) (f : W → Formula W') :
    IsAxiom (φ.subst f) := by
  cases h with
  | k a b => exact .k (a.subst f) (b.subst f)
  | s a b c => exact .s (a.subst f) (b.subst f) (c.subst f)
  | dne a => exact .dne (a.subst f)
  | andElimL a b => exact .andElimL (a.subst f) (b.subst f)
  | andElimR a b => exact .andElimR (a.subst f) (b.subst f)
  | andIntro a b => exact .andIntro (a.subst f) (b.subst f)
  | orIntroL a b => exact .orIntroL (a.subst f) (b.subst f)
  | orIntroR a b => exact .orIntroR (a.subst f) (b.subst f)
  | orElim a b c => exact .orElim (a.subst f) (b.subst f) (c.subst f)

/-- `Proposition.subst` preserves `Frege.IsProof`. -/
theorem isProof_subst {Γ L : List (Formula W)} (h : IsProof Γ L) (f : W → Formula W') :
    IsProof (Γ.map (·.subst f)) (L.map (·.subst f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hγ ih => exact ih.hyp (List.mem_map_of_mem hγ)
  | ax _ hax ih => exact ih.ax (isAxiom_subst hax f)
  | mp _ h1 h2 ih => exact ih.mp (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)

/-- `Proposition.subst` preserves `DerivableInSize`. -/
theorem derivSubst {Γ : List (Formula W)} {φ : Formula W} {n : ℕ}
    (h : DerivableInSize Γ φ n) (f : W → Formula W') :
    DerivableInSize (Γ.map (·.subst f)) (φ.subst f) n := by
  obtain ⟨L, hL, hφ, hlen⟩ := h
  exact ⟨L.map (·.subst f), isProof_subst hL f, List.mem_map_of_mem hφ, by simpa using hlen⟩

/-- Substitute a single atom `w` by a formula `ψ`. -/
@[expose] def substVar [DecidableEq W] (w : W) (ψ φ : Formula W) : Formula W :=
  φ.subst fun x ↦ if x = w then ψ else .atom x

/-- Evaluation of `substVar`. -/
theorem eval_substVar [DecidableEq W] (w : W) (ψ φ : Formula W) (σ : W → Bool) :
    (substVar w ψ φ).eval σ = φ.eval (Function.update σ w (ψ.eval σ)) := by
  rw [substVar, eval_subst]
  congr 1
  funext x
  by_cases hxw : x = w
  · subst hxw; simp
  · simp [hxw]

/-- Atoms occurring in `substVar w ψ φ` when `ψ` has no atoms (`⊥` or `⊤`). -/
theorem propVars_substVar_subset [DecidableEq W] (w : W) {ψ : Formula W}
    (hψ : propVars ψ = ∅) (φ : Formula W) :
    propVars (substVar w ψ φ) ⊆ (propVars φ).erase w := by
  induction φ with
  | atom x =>
    intro y hy
    by_cases hxw : x = w
    · subst hxw; simp [substVar, hψ] at hy
    · simp only [substVar, subst_atom, hxw, ↓reduceIte, propVars, Finset.mem_singleton] at hy
      subst hy
      exact Finset.mem_erase.2 ⟨hxw, Finset.mem_singleton_self _⟩
  | falsum => simp [substVar, propVars]
  | and a b iha ihb =>
    intro y hy
    simp only [substVar, subst_and, propVars, Finset.mem_union] at hy
    rcases hy with ha | hb
    · have h1 := iha ha
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_left _ (Finset.mem_erase.1 h1).2⟩
    · have h1 := ihb hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_right _ (Finset.mem_erase.1 h1).2⟩
  | or a b iha ihb =>
    intro y hy
    simp only [substVar, subst_or, propVars, Finset.mem_union] at hy
    rcases hy with ha | hb
    · have h1 := iha ha
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_left _ (Finset.mem_erase.1 h1).2⟩
    · have h1 := ihb hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_right _ (Finset.mem_erase.1 h1).2⟩
  | imp a b iha ihb =>
    intro y hy
    simp only [substVar, subst_imp, propVars, Finset.mem_union] at hy
    rcases hy with ha | hb
    · have h1 := iha ha
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_left _ (Finset.mem_erase.1 h1).2⟩
    · have h1 := ihb hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_right _ (Finset.mem_erase.1 h1).2⟩

/-- Lift a clause formula over `W` into `Formula (W ⊕ ℕ)` via `Sum.inl`. -/
@[expose] def liftClauseFormula [DecidableEq W] (c : Clause W) : Formula (W ⊕ ℕ) :=
  c.toFormula.subst fun x ↦ .atom (Sum.inl x)

/-- Evaluation of `liftClauseFormula`. -/
theorem eval_liftClauseFormula [DecidableEq W] (c : Clause W) (σ : W ⊕ ℕ → Bool) :
    (liftClauseFormula c).eval σ = c.eval (fun x ↦ σ (Sum.inl x)) := by
  rw [liftClauseFormula, eval_subst]
  simpa using Clause.eval_toFormula (fun x ↦ σ (Sum.inl x)) c

/-- Variables of `liftClauseFormula` are all of the form `Sum.inl x` with `x` occurring in `c`. -/
theorem mem_propVars_liftClauseFormula [DecidableEq W] {c : Clause W} {w : W ⊕ ℕ} :
    w ∈ propVars (liftClauseFormula c) → ∃ x b, w = Sum.inl x ∧ (x, b) ∈ c := by
  have hsub : ∀ (φ : Formula W) (z : W ⊕ ℕ),
      z ∈ propVars (φ.subst fun x ↦ .atom (Sum.inl x)) →
      ∃ x, z = Sum.inl x ∧ x ∈ propVars φ := by
    intro φ
    induction φ with
    | atom x =>
      intro z hz
      simp only [subst_atom, propVars, Finset.mem_singleton] at hz
      exact ⟨x, hz, Finset.mem_singleton_self x⟩
    | falsum => intro z hz; simp [propVars] at hz
    | and a b iha ihb =>
      intro z hz
      simp only [subst_and, propVars, Finset.mem_union] at hz
      rcases hz with ha | hb
      · obtain ⟨x, rfl, hx⟩ := iha _ ha
        exact ⟨x, rfl, Finset.mem_union_left _ hx⟩
      · obtain ⟨x, rfl, hx⟩ := ihb _ hb
        exact ⟨x, rfl, Finset.mem_union_right _ hx⟩
    | or a b iha ihb =>
      intro z hz
      simp only [subst_or, propVars, Finset.mem_union] at hz
      rcases hz with ha | hb
      · obtain ⟨x, rfl, hx⟩ := iha _ ha
        exact ⟨x, rfl, Finset.mem_union_left _ hx⟩
      · obtain ⟨x, rfl, hx⟩ := ihb _ hb
        exact ⟨x, rfl, Finset.mem_union_right _ hx⟩
    | imp a b iha ihb =>
      intro z hz
      simp only [subst_imp, propVars, Finset.mem_union] at hz
      rcases hz with ha | hb
      · obtain ⟨x, rfl, hx⟩ := iha _ ha
        exact ⟨x, rfl, Finset.mem_union_left _ hx⟩
      · obtain ⟨x, rfl, hx⟩ := ihb _ hb
        exact ⟨x, rfl, Finset.mem_union_right _ hx⟩
  intro hw
  obtain ⟨x, rfl, hx⟩ := hsub c.toFormula w hw
  obtain ⟨b, hb⟩ := mem_propVars_toFormula hx
  exact ⟨x, b, rfl, hb⟩

end FormulaUtils

/-! ### Natural-deduction combinators for `Cslib.Logic.PL.Frege` -/

section FregeCombinators

variable {W : Type*}

/-- Monotonicity of `DerivableInSize` in hypotheses. -/
theorem derivMonoHyp {Γ Γ' : List (Formula W)} {φ : Formula W} {n : ℕ}
    (h : DerivableInSize Γ φ n) (hsub : Γ ⊆ Γ') : DerivableInSize Γ' φ n := by
  obtain ⟨L, hL, hφ, hlen⟩ := h
  exact ⟨L, hL.mono hsub, hφ, hlen⟩

/-- Single-hypothesis deduction theorem (`20 * n` lines). -/
theorem derivDeduct {Γ : List (Formula W)} {a b : Formula W} {n : ℕ}
    (h : DerivableInSize (Γ ++ [a]) b n) : DerivableInSize Γ (.imp a b) (20 * n) := by
  obtain ⟨M, hM, hb, hlen⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction (L := []) .nil
  refine ⟨L', g.proof, hmem b hb, ?_⟩
  have h1 := g.length_of_nil
  simp only [List.length_cons, List.length_nil] at h1
  omega

/-- Multi-hypothesis deduction theorem (`10 * (|Δ| + 1) * n` lines). -/
theorem derivDeductList {Γ Δ : List (Formula W)} {b : Formula W} {n : ℕ}
    (h : DerivableInSize (Γ ++ Δ) b n) :
    DerivableInSize Γ (imps Δ b) (10 * (Δ.length + 1) * n) := by
  obtain ⟨M, hM, hb, hlen⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction (L := []) .nil
  exact ⟨L', g.proof, hmem b hb, g.length_of_nil.trans (Nat.mul_le_mul_left _ hlen)⟩

/-- Cut for `DerivableInSize`: derive `ψ` using an intermediate lemma `φ`. -/
theorem derivCut1 {Γ : List (Formula W)} {φ ψ : Formula W} {m n : ℕ}
    (hφ : DerivableInSize Γ φ m) (hψ : DerivableInSize (Γ ++ [φ]) ψ n) :
    DerivableInSize Γ ψ (m + n) := by
  obtain ⟨L, hL, hφL, hLlen⟩ := hφ
  obtain ⟨M, hM, hψM, hMlen⟩ := hψ
  obtain ⟨M', hM', hM'len, hmem⟩ := hM.cut hL fun δ hδ ↦ by
    simp only [List.mem_singleton] at hδ; subst hδ; exact hφL
  exact ⟨M' ++ L, hM', hmem ψ hψM, by simp; omega⟩

/-- Proof by contradiction (`¬φ ⊢ ⊥` gives `⊢ φ`). -/
theorem derivByContra {Γ : List (Formula W)} {φ : Formula W} {n : ℕ}
    (h : DerivableInSize (Γ ++ [Proposition.neg φ]) ⊥ n) :
    DerivableInSize Γ φ (20 * n + 2) :=
  ((DerivableInSize.ax (.dne φ)).mp (derivDeduct h)).mono (by omega)

/-- Principle of explosion (`⊥ → φ` in 7 lines). -/
theorem derivEfq (Γ : List (Formula W)) (φ : Formula W) :
    DerivableInSize Γ (.imp ⊥ φ) 7 :=
  ((DerivableInSize.ax (.k ⊥ (Proposition.neg φ))).trans (.ax (.dne φ))).mono (by omega)

/-- Derive any formula from `⊥`. -/
theorem derivExFalso {Γ : List (Formula W)} {n : ℕ} (φ : Formula W)
    (h : DerivableInSize Γ ⊥ n) : DerivableInSize Γ φ (n + 8) :=
  ((derivEfq Γ φ).mp h).mono (by omega)

/-- `⊤` is derivable in 5 lines. -/
theorem derivTop (Γ : List (Formula W)) : DerivableInSize Γ ⊤ 5 :=
  DerivableInSize.id ⊥

/-- Conjunction introduction. -/
theorem derivAndI {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (ha : DerivableInSize Γ a m) (hb : DerivableInSize Γ b n) :
    DerivableInSize Γ (.and a b) (m + n + 3) :=
  (((DerivableInSize.ax (.andIntro a b)).mp ha).mp hb).mono (by omega)

/-- Conjunction left elimination. -/
theorem derivAndEL {Γ : List (Formula W)} {a b : Formula W} {n : ℕ}
    (h : DerivableInSize Γ (.and a b) n) : DerivableInSize Γ a (n + 2) :=
  ((DerivableInSize.ax (.andElimL a b)).mp h).mono (by omega)

/-- Conjunction right elimination. -/
theorem derivAndER {Γ : List (Formula W)} {a b : Formula W} {n : ℕ}
    (h : DerivableInSize Γ (.and a b) n) : DerivableInSize Γ b (n + 2) :=
  ((DerivableInSize.ax (.andElimR a b)).mp h).mono (by omega)

/-- Disjunction left introduction. -/
theorem derivOrIL {Γ : List (Formula W)} {a : Formula W} (b : Formula W) {n : ℕ}
    (ha : DerivableInSize Γ a n) : DerivableInSize Γ (.or a b) (n + 2) :=
  ((DerivableInSize.ax (.orIntroL a b)).mp ha).mono (by omega)

/-- Disjunction right introduction. -/
theorem derivOrIR {Γ : List (Formula W)} (a : Formula W) {b : Formula W} {n : ℕ}
    (hb : DerivableInSize Γ b n) : DerivableInSize Γ (.or a b) (n + 2) :=
  ((DerivableInSize.ax (.orIntroR a b)).mp hb).mono (by omega)

/-- Disjunction elimination (`a ∨ b` together with sub-proofs under `a` and `b`). -/
theorem derivOrE {Γ : List (Formula W)} {a b c : Formula W} {k m n : ℕ}
    (hab : DerivableInSize Γ (.or a b) k)
    (ha : DerivableInSize (Γ ++ [a]) c m) (hb : DerivableInSize (Γ ++ [b]) c n) :
    DerivableInSize Γ c (20 * m + 20 * n + k + 4) :=
  ((((DerivableInSize.ax (.orElim a b c)).mp (derivDeduct ha)).mp
    (derivDeduct hb)).mp hab).mono (by omega)

/-- Biconditional introduction. -/
theorem derivIffI {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (h1 : DerivableInSize (Γ ++ [a]) b m) (h2 : DerivableInSize (Γ ++ [b]) a n) :
    DerivableInSize Γ (propIff a b) (20 * m + 20 * n + 3) :=
  (derivAndI (derivDeduct h1) (derivDeduct h2)).mono (by omega)

/-- Biconditional left-to-right elimination. -/
theorem derivIffMP {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (h : DerivableInSize Γ (propIff a b) m) (ha : DerivableInSize Γ a n) :
    DerivableInSize Γ b (m + n + 3) :=
  ((derivAndEL h).mp ha).mono (by omega)

/-- Biconditional right-to-left elimination. -/
theorem derivIffMPR {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (h : DerivableInSize Γ (propIff a b) m) (hb : DerivableInSize Γ b n) :
    DerivableInSize Γ a (m + n + 3) :=
  ((derivAndER h).mp hb).mono (by omega)

/-- Law of excluded middle `φ ∨ ¬φ` in constant size (`2100` lines). -/
theorem derivLem (Γ : List (Formula W)) (φ : Formula W) :
    DerivableInSize Γ (.or φ (Proposition.neg φ)) 2100 := by
  have h1 : DerivableInSize ((Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ++ [φ]) ⊥ 5 := by
    have hneg : DerivableInSize ((Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ++ [φ])
        (Proposition.neg (.or φ (Proposition.neg φ))) 1 := .hyp (by simp)
    have hφ : DerivableInSize ((Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ++ [φ]) φ 1 :=
      .hyp (by simp)
    exact (hneg.mp (derivOrIL (Proposition.neg φ) hφ)).mono (by omega)
  have h2 : DerivableInSize (Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ⊥ 104 := by
    have hneg : DerivableInSize (Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))])
        (Proposition.neg (.or φ (Proposition.neg φ))) 1 := .hyp (by simp)
    exact (hneg.mp (derivOrIR φ (derivDeduct h1))).mono (by omega)
  exact (derivByContra h2).mono (by omega)

/-- Classical case split on `p`: from `Γ, p ⊢ c` and `Γ, ¬p ⊢ c`, derive `Γ ⊢ c`. -/
theorem derivCaseSplit {Γ : List (Formula W)} {p c : Formula W} {m n : ℕ}
    (hp : DerivableInSize (Γ ++ [p]) c m) (hnp : DerivableInSize (Γ ++ [Proposition.neg p]) c n) :
    DerivableInSize Γ c (20 * m + 20 * n + 2104) :=
  (derivOrE (derivLem Γ p) hp hnp).mono (by omega)

/-- Detach a list of antecedents `Δ` from `imps Δ φ` when every `δ ∈ Δ` is derivable. -/
theorem derivImpsElim {Γ : List (Formula W)} {Δ : List (Formula W)} {φ : Formula W}
    {m k : ℕ} (h : DerivableInSize Γ (imps Δ φ) m)
    (hΔ : ∀ δ ∈ Δ, DerivableInSize Γ δ k) :
    DerivableInSize Γ φ (m + Δ.length * (k + 1)) := by
  induction Δ generalizing m with
  | nil => simpa using h
  | cons a Δ ih =>
    have ha := hΔ a List.mem_cons_self
    have hstep := h.mp ha
    have hrec := ih hstep (fun δ hδ ↦ hΔ δ (List.mem_cons_of_mem _ hδ))
    exact hrec.mono (by simp only [List.length_cons]; nlinarith)

end FregeCombinators

/-! ### Semantic completeness of propositional Frege -/

/-- Semantic completeness of `Cslib.Logic.PL.Frege`: every propositional tautology over any atom
type is derivable in `Frege` from no hypotheses. -/
theorem frege_complete_tautology {W : Type*} (φ : Formula W)
    (htaut : ∀ σ : W → Bool, φ.eval σ = true) :
    ∃ n : ℕ, DerivableInSize ([] : List (Formula W)) φ n := by
  classical
  have hGround : ∀ ψ : Formula W, propVars ψ = ∅ →
      (ψ.eval (fun _ ↦ false) = true → ∃ n, DerivableInSize [] ψ n) ∧
      (ψ.eval (fun _ ↦ false) = false → ∃ n, DerivableInSize [] (Proposition.neg ψ) n) := by
    intro ψ
    induction ψ with
    | atom x => intro h; simp [propVars] at h
    | falsum => intro _; exact ⟨fun h ↦ (by cases h), fun _ ↦ ⟨5, DerivableInSize.id ⊥⟩⟩
    | and a b iha ihb =>
      intro h
      simp only [propVars, Finset.union_eq_empty] at h
      obtain ⟨haT, haF⟩ := iha h.1
      obtain ⟨hbT, hbF⟩ := ihb h.2
      constructor
      · intro hev
        simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hev
        obtain ⟨na, hda⟩ := haT hev.1
        obtain ⟨nb, hdb⟩ := hbT hev.2
        exact ⟨_, derivAndI hda hdb⟩
      · intro hev
        simp only [Proposition.eval_and_bool, Bool.and_eq_false_iff] at hev
        rcases hev with ha | hb
        · obtain ⟨na, hda⟩ := haF ha
          have hhyp : DerivableInSize ([] ++ [.and a b]) (.and a b) 1 := .hyp (by simp)
          have h1 : DerivableInSize ([] ++ [.and a b]) ⊥ _ :=
            (derivMonoHyp hda (List.nil_subset _)).mp (derivAndEL hhyp)
          exact ⟨_, derivDeduct h1⟩
        · obtain ⟨nb, hdb⟩ := hbF hb
          have hhyp : DerivableInSize ([] ++ [.and a b]) (.and a b) 1 := .hyp (by simp)
          have h1 : DerivableInSize ([] ++ [.and a b]) ⊥ _ :=
            (derivMonoHyp hdb (List.nil_subset _)).mp (derivAndER hhyp)
          exact ⟨_, derivDeduct h1⟩
    | or a b iha ihb =>
      intro h
      simp only [propVars, Finset.union_eq_empty] at h
      obtain ⟨haT, haF⟩ := iha h.1
      obtain ⟨hbT, hbF⟩ := ihb h.2
      constructor
      · intro hev
        simp only [Proposition.eval_or_bool, Bool.or_eq_true] at hev
        rcases hev with ha | hb
        · obtain ⟨na, hda⟩ := haT ha; exact ⟨_, derivOrIL b hda⟩
        · obtain ⟨nb, hdb⟩ := hbT hb; exact ⟨_, derivOrIR a hdb⟩
      · intro hev
        simp only [Proposition.eval_or_bool, Bool.or_eq_false_iff] at hev
        obtain ⟨na, hda⟩ := haF hev.1
        obtain ⟨nb, hdb⟩ := hbF hev.2
        have h1 : DerivableInSize (([] ++ [.or a b]) ++ [a]) ⊥ _ :=
          (derivMonoHyp hda (List.nil_subset _)).mp (.hyp (by simp))
        have h2 : DerivableInSize (([] ++ [.or a b]) ++ [b]) ⊥ _ :=
          (derivMonoHyp hdb (List.nil_subset _)).mp (.hyp (by simp))
        have hhyp : DerivableInSize ([] ++ [.or a b]) (.or a b) 1 := .hyp (by simp)
        exact ⟨_, derivDeduct (derivOrE hhyp h1 h2)⟩
    | imp a b iha ihb =>
      intro h
      simp only [propVars, Finset.union_eq_empty] at h
      obtain ⟨haT, haF⟩ := iha h.1
      obtain ⟨hbT, hbF⟩ := ihb h.2
      constructor
      · intro hev
        simp only [Proposition.eval_imp_bool, Bool.or_eq_true, Bool.not_eq_true'] at hev
        rcases hev with ha | hb
        · obtain ⟨na, hda⟩ := haF ha
          have h1 : DerivableInSize ([] ++ [a]) b _ :=
            derivExFalso b ((derivMonoHyp hda (List.nil_subset _)).mp (.hyp (by simp)))
          exact ⟨_, derivDeduct h1⟩
        · obtain ⟨nb, hdb⟩ := hbT hb
          exact ⟨_, hdb.lift a⟩
      · intro hev
        simp only [Proposition.eval_imp_bool, Bool.or_eq_false_iff, Bool.not_eq_false'] at hev
        obtain ⟨na, hda⟩ := haT hev.1
        obtain ⟨nb, hdb⟩ := hbF hev.2
        have hstep : DerivableInSize ([] ++ [.imp a b]) ⊥ _ :=
          (derivMonoHyp hdb (List.nil_subset _)).mp
            ((DerivableInSize.hyp (by simp)).mp (derivMonoHyp hda (List.nil_subset _)))
        exact ⟨_, derivDeduct hstep⟩
  have hSubstEquiv : ∀ (x : W) (b : Bool) (ψ : Formula W) (Γ : List (Formula W)),
      ((if b then .atom x else Proposition.neg (.atom x)) ∈ Γ) →
      ∃ n, DerivableInSize Γ (propIff ψ (substVar x (if b then ⊤ else ⊥) ψ)) n := by
    intro x b ψ
    induction ψ with
    | atom y =>
      intro Γ hmem
      by_cases hyx : y = x
      · subst hyx
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, substVar, subst_atom] at hmem ⊢
          exact ⟨_, derivIffI
            ((DerivableInSize.hyp (List.mem_append_left _ hmem)).mp (.hyp (by simp)))
            ((derivEfq _ _).mp (.hyp (by simp)))⟩
        · simp only [↓reduceIte, substVar, subst_atom] at hmem ⊢
          exact ⟨_, derivIffI (derivTop _) (.hyp (List.mem_append_left _ hmem))⟩
      · simp only [substVar, subst_atom, hyx, ↓reduceIte]
        exact ⟨_, derivIffI (.hyp (by simp)) (.hyp (by simp))⟩
    | falsum =>
      intro Γ _; simp only [substVar, subst_falsum]
      exact ⟨_, derivIffI (.hyp (by simp)) (.hyp (by simp))⟩
    | and a c iha ihc =>
      intro Γ hmem
      obtain ⟨na, ha⟩ := iha Γ hmem
      obtain ⟨nc, hc⟩ := ihc Γ hmem
      simp only [substVar, subst_and]
      have hhyp1 : DerivableInSize (Γ ++ [.and a c]) (.and a c) 1 := .hyp (by simp)
      have hhyp2 : DerivableInSize
          (Γ ++ [.and (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)])
          (.and (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)) 1 :=
        .hyp (by simp)
      have h1 := derivAndI
        (derivIffMP (derivMonoHyp ha (List.subset_append_left _ _)) (derivAndEL hhyp1))
        (derivIffMP (derivMonoHyp hc (List.subset_append_left _ _)) (derivAndER hhyp1))
      have h2 := derivAndI
        (derivIffMPR (derivMonoHyp ha (List.subset_append_left _ _)) (derivAndEL hhyp2))
        (derivIffMPR (derivMonoHyp hc (List.subset_append_left _ _)) (derivAndER hhyp2))
      exact ⟨_, derivIffI h1 h2⟩
    | or a c iha ihc =>
      intro Γ hmem
      obtain ⟨na, ha⟩ := iha Γ hmem
      obtain ⟨nc, hc⟩ := ihc Γ hmem
      simp only [substVar, subst_or]
      have hsub2 : ∀ {L₁ L₂ L₃ : List (Formula W)}, L₁ ⊆ (L₁ ++ L₂) ++ L₃ :=
        fun {_ _ _} ↦ List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
      have hhyp1 : DerivableInSize (Γ ++ [.or a c]) (.or a c) 1 := .hyp (by simp)
      have hhyp2 : DerivableInSize
          (Γ ++ [.or (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)])
          (.or (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)) 1 :=
        .hyp (by simp)
      have h1 := derivOrE hhyp1
        (derivOrIL (substVar x (if b then ⊤ else ⊥) c)
          (derivIffMP (derivMonoHyp ha hsub2) (.hyp (by simp))))
        (derivOrIR (substVar x (if b then ⊤ else ⊥) a)
          (derivIffMP (derivMonoHyp hc hsub2) (.hyp (by simp))))
      have h2 := derivOrE hhyp2
        (derivOrIL c (derivIffMPR (derivMonoHyp ha hsub2) (.hyp (by simp))))
        (derivOrIR a (derivIffMPR (derivMonoHyp hc hsub2) (.hyp (by simp))))
      exact ⟨_, derivIffI h1 h2⟩
    | imp a c iha ihc =>
      intro Γ hmem
      obtain ⟨na, ha⟩ := iha Γ hmem
      obtain ⟨nc, hc⟩ := ihc Γ hmem
      simp only [substVar, subst_imp]
      have hsub2 : ∀ {L₁ L₂ L₃ : List (Formula W)}, L₁ ⊆ (L₁ ++ L₂) ++ L₃ :=
        fun {_ _ _} ↦ List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
      have h1 : ∃ n, DerivableInSize (Γ ++ [.imp a c])
          (.imp (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)) n := by
        have hsub := derivIffMP (derivMonoHyp hc hsub2)
          ((DerivableInSize.hyp (by simp) :
              DerivableInSize ((Γ ++ [.imp a c]) ++ [substVar x (if b then ⊤ else ⊥) a])
                (.imp a c) 1).mp
            (derivIffMPR (derivMonoHyp ha hsub2) (.hyp (by simp))))
        exact ⟨_, derivDeduct hsub⟩
      have h2 : ∃ n, DerivableInSize (Γ ++ [.imp (substVar x (if b then ⊤ else ⊥) a)
          (substVar x (if b then ⊤ else ⊥) c)]) (.imp a c) n := by
        have hsub := derivIffMPR (derivMonoHyp hc hsub2)
          ((DerivableInSize.hyp (by simp) :
              DerivableInSize ((Γ ++ [.imp (substVar x (if b then ⊤ else ⊥) a)
                (substVar x (if b then ⊤ else ⊥) c)]) ++ [a])
                (.imp (substVar x (if b then ⊤ else ⊥) a)
                  (substVar x (if b then ⊤ else ⊥) c)) 1).mp
            (derivIffMP (derivMonoHyp ha hsub2) (.hyp (by simp))))
        exact ⟨_, derivDeduct hsub⟩
      obtain ⟨_, h1'⟩ := h1
      obtain ⟨_, h2'⟩ := h2
      exact ⟨_, derivIffI h1' h2'⟩
  suffices ∀ m (φ : Formula W), (propVars φ).card ≤ m →
      (∀ σ : W → Bool, φ.eval σ = true) → ∃ n, DerivableInSize [] φ n from
    this (propVars φ).card φ le_rfl htaut
  intro m
  induction m with
  | zero =>
    intro φ hcard ht
    have hemp : propVars φ = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    exact (hGround φ hemp).1 (ht _)
  | succ m ih =>
    intro φ hcard ht
    by_cases hemp : propVars φ = ∅
    · exact (hGround φ hemp).1 (ht _)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hcardT : (propVars (substVar x ⊤ φ)).card ≤ m := by
        have hsub := propVars_substVar_subset x (ψ := ⊤) (by simp [propVars]) φ
        have hle := Finset.card_le_card hsub
        have he := Finset.card_erase_of_mem hx
        omega
      have hcardF : (propVars (substVar x ⊥ φ)).card ≤ m := by
        have hsub := propVars_substVar_subset x (ψ := ⊥) (by simp [propVars]) φ
        have hle := Finset.card_le_card hsub
        have he := Finset.card_erase_of_mem hx
        omega
      obtain ⟨nT, hT⟩ := ih (substVar x ⊤ φ) hcardT fun σ ↦ by
        rw [eval_substVar]; exact ht _
      obtain ⟨nF, hF⟩ := ih (substVar x ⊥ φ) hcardF fun σ ↦ by
        rw [eval_substVar]; exact ht _
      obtain ⟨neT, heT⟩ := hSubstEquiv x true φ ([.atom x]) (by simp)
      obtain ⟨neF, heF⟩ := hSubstEquiv x false φ ([Proposition.neg (.atom x)]) (by simp)
      have hPos : DerivableInSize ([] ++ [.atom x]) φ _ :=
        derivIffMPR heT (derivMonoHyp hT (List.nil_subset _))
      have hNeg : DerivableInSize ([] ++ [Proposition.neg (.atom x)]) φ _ :=
        derivIffMPR heF (derivMonoHyp hF (List.nil_subset _))
      exact ⟨_, derivCaseSplit hPos hNeg⟩

/-! ### Propositional Extended Frege (`EFrege`) and Polynomial Boundedness -/

namespace EFrege

/-- An extension definition introducing fresh atom `Sum.inr idx` equivalent to `rhs`. -/
@[ext]
structure ExtDef (W : Type v) where
  /-- Index of the fresh extension variable `Sum.inr idx`. -/
  idx : ℕ
  /-- Defining formula over original variables and earlier extension variables. -/
  rhs : Formula (W ⊕ ℕ)

/-- The defining biconditional axiom `e_idx ↔ rhs`. -/
@[expose] def ExtDef.formula {W : Type v} (d : ExtDef W) : Formula (W ⊕ ℕ) :=
  propIff (.atom (Sum.inr d.idx)) d.rhs

/-- Acyclic list of extension definitions (newest first): each `d.idx` is fresh and `d.rhs`
mentions only original variables `Sum.inl _` and previously defined extension variables in `ds`. -/
inductive ValidExts {W : Type v} [DecidableEq W] : List (ExtDef W) → Prop where
  /-- Empty extension list. -/
  | nil : ValidExts []
  /-- Prepending a fresh extension definition referencing only earlier extensions. -/
  | cons {d : ExtDef W} {ds : List (ExtDef W)} :
      ValidExts ds →
      (∀ d' ∈ ds, d.idx ≠ d'.idx) →
      (∀ k, Sum.inr k ∈ propVars d.rhs → ∃ d' ∈ ds, d'.idx = k) →
      ValidExts (d :: ds)

/-- Every extension variable occurring in an earlier definition's `rhs` is also defined in `ds`. -/
theorem ValidExts.rhs_closed {W : Type v} [DecidableEq W] {ds : List (ExtDef W)}
    (h : ValidExts ds) :
    ∀ d ∈ ds, ∀ k, Sum.inr k ∈ propVars d.rhs → ∃ d' ∈ ds, d'.idx = k := by
  induction h with
  | nil => intro d hd; cases hd
  | @cons d ds hds _ hclosed ih =>
    intro d₀ hd₀ k hk
    rcases List.mem_cons.1 hd₀ with rfl | hmem
    · obtain ⟨d', hd', rfl⟩ := hclosed k hk
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl⟩
    · obtain ⟨d', hd', rfl⟩ := ih d₀ hmem k hk
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl⟩

/-- Extend any original assignment `σ : W → Bool` to `W ⊕ ℕ → Bool` satisfying all extension
axioms in `ds`. -/
theorem ValidExts.exists_assign {W : Type v} [DecidableEq W] {ds : List (ExtDef W)}
    (h : ValidExts ds) (σ : W → Bool) :
    ∃ σ' : W ⊕ ℕ → Bool,
      (∀ x : W, σ' (Sum.inl x) = σ x) ∧
      (∀ d ∈ ds, d.formula.eval σ' = true) := by
  induction h with
  | nil => exact ⟨Sum.elim σ (fun _ ↦ false), fun _ ↦ rfl, fun _ h ↦ by cases h⟩
  | @cons d ds hds hfresh hclosed ih =>
    obtain ⟨σ₁, hbase, hsat⟩ := ih
    let σ' : W ⊕ ℕ → Bool := Function.update σ₁ (Sum.inr d.idx) (d.rhs.eval σ₁)
    refine ⟨σ', fun x ↦ by simp [σ', hbase], fun d₀ hd₀ ↦ ?_⟩
    rcases List.mem_cons.1 hd₀ with rfl | hmem
    · have hrhs : Proposition.eval σ' d₀.rhs = Proposition.eval σ₁ d₀.rhs := by
        apply eval_congr_propVars
        intro w hw
        cases w with
        | inl x => simp [σ']
        | inr k =>
          obtain ⟨d', hd', rfl⟩ := hclosed k hw
          have hne : (Sum.inr d'.idx : W ⊕ ℕ) ≠ Sum.inr d₀.idx :=
            fun heq ↦ hfresh d' hd' (Sum.inr.inj heq).symm
          simp [σ', hne]
      simp [ExtDef.formula, σ', hrhs]
    · have hEq : d₀.formula.eval σ' = d₀.formula.eval σ₁ := by
        apply eval_congr_propVars
        intro w hw
        cases w with
        | inl x => simp [σ']
        | inr k =>
          have hne : k ≠ d.idx := by
            simp only [ExtDef.formula, propIff, propVars, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with (h1 | h1) | (h1 | h1)
            · cases h1; exact (hfresh d₀ hmem).symm
            · obtain ⟨d', hd', rfl⟩ := hds.rhs_closed d₀ hmem k h1
              exact (hfresh d' hd').symm
            · obtain ⟨d', hd', rfl⟩ := hds.rhs_closed d₀ hmem k h1
              exact (hfresh d' hd').symm
            · cases h1; exact (hfresh d₀ hmem).symm
          simp [σ', hne]
      rw [hEq]
      exact hsat d₀ hmem

/-- A propositional Extended Frege refutation of a CNF `φ` of size at most `s`
(`|exts| + |L| ≤ s`). -/
@[expose] def RefutableInSize {W : Type v} [DecidableEq W] (φ : CNF W) (s : ℕ) : Prop :=
  ∃ (exts : List (ExtDef W)) (L : List (Formula (W ⊕ ℕ))),
    ValidExts exts ∧
    Frege.IsProof (φ.map liftClauseFormula ++ exts.map ExtDef.formula) L ∧
    (⊥ : Formula (W ⊕ ℕ)) ∈ L ∧
    exts.length + L.length ≤ s

/-- Monotonicity of `EFrege.RefutableInSize` in the size bound. -/
theorem RefutableInSize.mono {W : Type v} [DecidableEq W] {φ : CNF W} {s t : ℕ}
    (h : RefutableInSize φ s) (hst : s ≤ t) : RefutableInSize φ t := by
  obtain ⟨exts, L, hv, hp, hbot, hlen⟩ := h
  exact ⟨exts, L, hv, hp, hbot, hlen.trans hst⟩

/-- Soundness of propositional Extended Frege. -/
theorem sound {W : Type v} [DecidableEq W] {φ : CNF W} {s : ℕ}
    (h : RefutableInSize φ s) : ¬ φ.Satisfiable := by
  obtain ⟨exts, L, hv, hp, hbot, -⟩ := h
  rintro ⟨σ, hσ⟩
  obtain ⟨σ', hbase, hsat⟩ := hv.exists_assign σ
  have hΓ : ∀ γ ∈ φ.map liftClauseFormula ++ exts.map ExtDef.formula, γ.eval σ' = true := by
    intro γ hγ
    rcases List.mem_append.1 hγ with hc | hd
    · obtain ⟨c, hcMem, rfl⟩ := List.mem_map.1 hc
      rw [eval_liftClauseFormula]
      have heq : (fun x ↦ σ' (Sum.inl x)) = σ := funext hbase
      rw [heq]
      exact List.all_eq_true.1 hσ c hcMem
    · obtain ⟨d, hdMem, rfl⟩ := List.mem_map.1 hd
      exact hsat d hdMem
  have := hp.eval hΓ ⊥ hbot
  simp at this

/-- A CNF containing the empty clause has a 1-line Extended Frege refutation. -/
theorem refutableInSize_of_mem_nil {W : Type v} [DecidableEq W] {φ : CNF W}
    (h : ([] : Clause W) ∈ φ) : RefutableInSize φ 1 := by
  refine ⟨[], [⊥], .nil, ?_, List.mem_cons_self, by simp⟩
  have hmem : (⊥ : Formula (W ⊕ ℕ)) ∈ φ.map liftClauseFormula ++ ([] : List (ExtDef W)).map
      ExtDef.formula := by
    apply List.mem_append_left
    exact List.mem_map.2 ⟨[], h, rfl⟩
  exact IsProof.nil.hyp hmem

end EFrege

/-- Syntactic size of a CNF formula (total literal occurrences plus clause count plus 1). -/
@[expose] def cnfSize {W : Type v} (φ : CNF W) : ℕ :=
  (φ.map List.length).sum + φ.length + 1

/-- Polynomial boundedness of propositional Extended Frege on unsatisfiable CNFs. -/
@[expose] def PropositionalEFregePolyBounded : Prop :=
  ∃ c k : ℕ, ∀ (n : ℕ) (φ : CNF (Fin n)),
    ¬ φ.Satisfiable → EFrege.RefutableInSize φ (c * (n + cnfSize φ) ^ k)

end CslibFrontier.Logics.Propositional.Frege
