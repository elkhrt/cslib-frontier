module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Shoenfield's Propositional Frege Proof System

This module formalizes Shoenfield's propositional Frege proof system over the basis
`{0, 1, ¬, ∨}`, including formula size, operator-block alternation depth, unbounded-fanin
disjunction depth, subformula occurrence positions, formula isomorphism up to `∨`-commutativity
and `∨`-associativity, clause encoding from `Cslib.Logic.PL.Clause`, soundness, and closure of
refutations under simultaneous variable substitution.

## Main definitions

* `CslibFrontier.Logics.Propositional.ShoenfieldFrege.ShoenfieldFormula`: propositional formulas
  over `{0, 1, ¬, ∨}` with truth-table evaluation `eval`, tree size `size`, alternation depth
  `logicalDepth`, disjunction-block depth `orBlockDepth`, substitution `subst`, subformula
  positions `Pos`, and `∨`-reordering isomorphism `FormulaIso`.
* `CslibFrontier.Logics.Propositional.ShoenfieldFrege.ShoenfieldFormula.clauseToFormula`:
  encoding of `Cslib.Logic.PL.Clause` as a depth-`≤ 2` `ShoenfieldFormula`.
* `CslibFrontier.Logics.Propositional.ShoenfieldFrege.ShoenfieldStep`, `ShoenfieldProof`,
  `ShoenfieldRefutation`, and `HasSizeDepth`: Shoenfield's 5-rule Frege system (Excluded Middle,
  Expansion, Contraction, Associativity, Cut) and size/depth proof complexity parameters.

## Main results

* `ShoenfieldFormula.orBlockDepth_le_logicalDepth`: disjunction-block depth is bounded by logical
  alternation depth.
* `CslibFrontier.Logics.Propositional.ShoenfieldFrege.ShoenfieldFormula.eval_clauseToFormula`,
  `logicalDepth_clauseToFormula_le_two`, and `size_clauseToFormula_le`: semantic preservation and
  size/depth bounds for the CNF clause encoding.
* `CslibFrontier.Logics.Propositional.ShoenfieldFrege.shoenfieldStep_sound` and
  `shoenfieldRefutation_unsat`: soundness of Shoenfield Frege derivations and refutations.
* `CslibFrontier.Logics.Propositional.ShoenfieldFrege.shoenfieldRefutation_subst`: closure of
  Shoenfield Frege refutations under simultaneous formula substitution.
-/

public section

namespace CslibFrontier.Logics.Propositional.ShoenfieldFrege

open Cslib.Logic.PL

/-- Propositional formulas over `{0, 1, ¬, ∨}`. -/
inductive ShoenfieldFormula (α : Type*) where
  /-- Propositional constant `0` (`false`) or `1` (`true`). -/
  | const (b : Bool)
  /-- Propositional variable. -/
  | var (v : α)
  /-- Negation `¬ φ`. -/
  | neg (φ : ShoenfieldFormula α)
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : ShoenfieldFormula α)
  deriving DecidableEq

namespace ShoenfieldFormula

variable {α β : Type*}

/-- Truth-table evaluation of a `ShoenfieldFormula`. -/
@[expose] def eval (σ : α → Bool) : ShoenfieldFormula α → Bool
  | const b => b
  | var v => σ v
  | neg φ => !(φ.eval σ)
  | or φ ψ => φ.eval σ || ψ.eval σ

/-- Total number of nodes (subformula occurrences) in the formula tree. -/
@[expose] def size : ShoenfieldFormula α → ℕ
  | const _ => 1
  | var _ => 1
  | neg φ => φ.size + 1
  | or φ ψ => φ.size + ψ.size + 1

/-- Every formula has `size ≥ 1`. -/
theorem one_le_size (φ : ShoenfieldFormula α) : 1 ≤ φ.size := by
  cases φ <;> simp [size]

/-- Helper computing operator-block alternation depth, where `lastOp` is `none` at the root,
`some false` inside a `¬`-block, and `some true` inside an `∨`-block. -/
@[expose] def altDepthAux (lastOp : Option Bool) : ShoenfieldFormula α → ℕ
  | const _ => 0
  | var _ => 0
  | neg φ => (if lastOp = some false then 0 else 1) + altDepthAux (some false) φ
  | or φ ψ =>
    (if lastOp = some true then 0 else 1) +
      max (altDepthAux (some true) φ) (altDepthAux (some true) ψ)

/-- The logical depth of a formula: the maximum number of alternating `∨`/`¬` blocks along any
root-to-leaf branch. -/
@[expose] def logicalDepth (φ : ShoenfieldFormula α) : ℕ :=
  altDepthAux none φ

/-- Number of `∨`-blocks along any root-to-leaf branch (`inOr = true` inside an `∨`-block). -/
@[expose] def orBlockDepthAux (inOr : Bool) : ShoenfieldFormula α → ℕ
  | const _ => 0
  | var _ => 0
  | neg φ => orBlockDepthAux false φ
  | or φ ψ =>
    (if inOr then 0 else 1) + max (orBlockDepthAux true φ) (orBlockDepthAux true ψ)

/-- Maximum number of unbounded-fanin `∨` layers on any root-to-leaf branch. -/
@[expose] def orBlockDepth (φ : ShoenfieldFormula α) : ℕ :=
  orBlockDepthAux false φ

/-- `orBlockDepth` is always at most `logicalDepth`. -/
theorem orBlockDepth_le_logicalDepth (φ : ShoenfieldFormula α) :
    φ.orBlockDepth ≤ φ.logicalDepth := by
  have haux : ∀ (ψ : ShoenfieldFormula α) (lastOp : Option Bool),
      orBlockDepthAux (lastOp == some true) ψ ≤ altDepthAux lastOp ψ := by
    intro ψ
    induction ψ with
    | const _ => intro _; simp [orBlockDepthAux, altDepthAux]
    | var _ => intro _; simp [orBlockDepthAux, altDepthAux]
    | neg φ ih =>
      intro lastOp
      simp only [orBlockDepthAux, altDepthAux]
      exact (ih (some false)).trans (Nat.le_add_left _ _)
    | or φ ψ ih₁ ih₂ =>
      intro lastOp
      have h1 := ih₁ (some true)
      have h2 := ih₂ (some true)
      cases lastOp with
      | none =>
        simp only [orBlockDepthAux, altDepthAux, show (none == some true) = false from rfl,
          beq_self_eq_true, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        omega
      | some b =>
        cases b <;>
          simp only [orBlockDepthAux, altDepthAux, show (some false == some true) = false from rfl,
            beq_self_eq_true, Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
          omega
  simpa [orBlockDepth, logicalDepth] using haux φ none

/-- Flatten top-level binary `∨` gates into an unbounded-fanin list of disjuncts. -/
@[expose] def orDisjuncts : ShoenfieldFormula α → List (ShoenfieldFormula α)
  | or φ ψ => φ.orDisjuncts ++ ψ.orDisjuncts
  | φ => [φ]

/-- `orDisjuncts` evaluates to `true` iff some disjunct evaluates to `true`. -/
theorem eval_eq_any_orDisjuncts (σ : α → Bool) (φ : ShoenfieldFormula α) :
    φ.eval σ = φ.orDisjuncts.any (·.eval σ) := by
  induction φ with
  | const b => simp [orDisjuncts, eval]
  | var v => simp [orDisjuncts, eval]
  | neg ψ _ => simp [orDisjuncts, eval]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [orDisjuncts, eval, List.any_append, ih₁, ih₂]

/-- The number of top-level disjuncts is at most `φ.size`. -/
theorem length_orDisjuncts_le_size (φ : ShoenfieldFormula α) :
    φ.orDisjuncts.length ≤ φ.size := by
  induction φ with
  | const _ => simp [orDisjuncts, size]
  | var _ => simp [orDisjuncts, size]
  | neg ψ _ => simp [orDisjuncts, size]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [orDisjuncts, List.length_append, size]
    omega

/-- Simultaneous variable substitution `φ[f]`. -/
@[expose] def subst (f : α → ShoenfieldFormula β) : ShoenfieldFormula α → ShoenfieldFormula β
  | const b => const b
  | var v => f v
  | neg φ => neg (φ.subst f)
  | or φ ψ => or (φ.subst f) (ψ.subst f)

/-- Evaluation of a substituted formula. -/
theorem eval_subst (f : α → ShoenfieldFormula β) (σ : β → Bool) (φ : ShoenfieldFormula α) :
    (φ.subst f).eval σ = φ.eval (fun a => (f a).eval σ) := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | neg _ ih => simp [subst, eval, ih]
  | or _ _ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]

/-- Syntactic position of a subformula occurrence inside a `ShoenfieldFormula` tree. -/
inductive Pos : ShoenfieldFormula α → Type _ where
  /-- Root of the formula. -/
  | root {φ : ShoenfieldFormula α} : Pos φ
  /-- Inside the operand of `neg φ`. -/
  | negSub {φ : ShoenfieldFormula α} (p : Pos φ) : Pos (neg φ)
  /-- Inside the left child of `or φ ψ`. -/
  | orLeft {φ ψ : ShoenfieldFormula α} (p : Pos φ) : Pos (or φ ψ)
  /-- Inside the right child of `or φ ψ`. -/
  | orRight {φ ψ : ShoenfieldFormula α} (p : Pos ψ) : Pos (or φ ψ)

/-- The subformula at position `p` inside `φ`. -/
@[expose] def subAt : {φ : ShoenfieldFormula α} → Pos φ → ShoenfieldFormula α
  | φ, .root => φ
  | _, .negSub p => subAt p
  | _, .orLeft p => subAt p
  | _, .orRight p => subAt p

/-- Formula isomorphism up to reordering and reassociation of `∨` gates: the equivalence relation
generated by `or` commutativity, associativity, and congruence. -/
inductive FormulaIso : ShoenfieldFormula α → ShoenfieldFormula α → Prop where
  | refl (φ : ShoenfieldFormula α) : FormulaIso φ φ
  | symm {φ ψ} : FormulaIso φ ψ → FormulaIso ψ φ
  | trans {φ ψ χ} : FormulaIso φ ψ → FormulaIso ψ χ → FormulaIso φ χ
  | neg {φ ψ} : FormulaIso φ ψ → FormulaIso (neg φ) (neg ψ)
  | or {φ₁ φ₂ ψ₁ ψ₂} : FormulaIso φ₁ φ₂ → FormulaIso ψ₁ ψ₂ → FormulaIso (or φ₁ ψ₁) (or φ₂ ψ₂)
  | or_comm (φ ψ) : FormulaIso (or φ ψ) (or ψ φ)
  | or_assoc (φ ψ χ) : FormulaIso (or (or φ ψ) χ) (or φ (or ψ χ))

/-- Encode a `Cslib.Logic.PL.Literal α` as a `ShoenfieldFormula α`. -/
@[expose] def literalToFormula : Literal α → ShoenfieldFormula α
  | ⟨v, true⟩ => var v
  | ⟨v, false⟩ => neg (var v)

/-- Encode a `Cslib.Logic.PL.Clause α` as a right-nested disjunction of literals (with
`const false` for the empty clause). -/
@[expose] def clauseToFormula : Clause α → ShoenfieldFormula α
  | [] => const false
  | [l] => literalToFormula l
  | l :: l' :: rest => or (literalToFormula l) (clauseToFormula (l' :: rest))

/-- `clauseToFormula` preserves truth-table evaluation 1:1 with `Cslib.Logic.PL.Clause.eval`. -/
theorem eval_clauseToFormula (σ : α → Bool) (c : Clause α) :
    (clauseToFormula c).eval σ = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    cases rest with
    | nil =>
      rcases l with ⟨v, _ | _⟩ <;> simp [clauseToFormula, literalToFormula, eval,
        Clause.eval, Literal.eval]
    | cons l' rest' =>
      rcases l with ⟨v, _ | _⟩ <;>
        simp [clauseToFormula, literalToFormula, eval, Clause.eval, Literal.eval, ih]

/-- Every `clauseToFormula c` has logical depth at most 2. -/
theorem logicalDepth_clauseToFormula_le_two (c : Clause α) :
    (clauseToFormula c).logicalDepth ≤ 2 := by
  have haux : ∀ (c : Clause α), altDepthAux (some true) (clauseToFormula c) ≤ 1 := by
    intro c
    induction c with
    | nil => simp [clauseToFormula, altDepthAux]
    | cons l rest ih =>
      cases rest with
      | nil =>
        rcases l with ⟨v, _ | _⟩ <;> simp [clauseToFormula, literalToFormula, altDepthAux]
      | cons l' rest' =>
        rcases l with ⟨v, _ | _⟩ <;>
          simp [clauseToFormula, literalToFormula, altDepthAux] <;> omega
  cases c with
  | nil => simp [logicalDepth, clauseToFormula, altDepthAux]
  | cons l rest =>
    cases rest with
    | nil =>
      rcases l with ⟨v, _ | _⟩ <;>
        simp [logicalDepth, clauseToFormula, literalToFormula, altDepthAux]
    | cons l' rest' =>
      have h1 : altDepthAux (some true) (literalToFormula l) ≤ 1 := by
        rcases l with ⟨v, _ | _⟩ <;> simp [literalToFormula, altDepthAux]
      have h2 := haux (l' :: rest')
      simp only [logicalDepth, clauseToFormula, altDepthAux, reduceCtorEq, ↓reduceIte]
      omega

/-- Every `clauseToFormula c` has size at most `3 * c.length + 1`. -/
theorem size_clauseToFormula_le (c : Clause α) : (clauseToFormula c).size ≤ 3 * c.length + 1 := by
  induction c with
  | nil => simp [clauseToFormula, size]
  | cons l rest ih =>
    cases rest with
    | nil =>
      rcases l with ⟨v, _ | _⟩ <;> simp [clauseToFormula, literalToFormula, size]
    | cons l' rest' =>
      have hl : (literalToFormula l).size ≤ 2 := by
        rcases l with ⟨v, _ | _⟩ <;> simp [literalToFormula, size]
      simp only [clauseToFormula, size, List.length_cons] at ih ⊢
      omega

end ShoenfieldFormula

open ShoenfieldFormula

variable {α : Type*}

/-- One inference step of Shoenfield's propositional Frege system. -/
inductive ShoenfieldStep (axioms : List (ShoenfieldFormula α))
    (prev : List (ShoenfieldFormula α)) : ShoenfieldFormula α → Prop where
  /-- Initial axiom from the input hypothesis list. -/
  | ax {φ} : φ ∈ axioms → ShoenfieldStep axioms prev φ
  /-- Excluded Middle: `¬p ∨ p`. -/
  | em (p : ShoenfieldFormula α) : ShoenfieldStep axioms prev (.or (.neg p) p)
  /-- Expansion: `p ⊢ q ∨ p`. -/
  | expand {p} (q : ShoenfieldFormula α) : p ∈ prev → ShoenfieldStep axioms prev (.or q p)
  /-- Contraction: `p ∨ p ⊢ p`. -/
  | contract {p} : ShoenfieldFormula.or p p ∈ prev → ShoenfieldStep axioms prev p
  /-- Associativity: `p ∨ (q ∨ r) ⊢ (p ∨ q) ∨ r`. -/
  | assoc {p q r} :
      ShoenfieldFormula.or p (.or q r) ∈ prev → ShoenfieldStep axioms prev (.or (.or p q) r)
  /-- Cut: `p ∨ q, ¬p ∨ r ⊢ q ∨ r`. -/
  | cut {p q r} :
      ShoenfieldFormula.or p q ∈ prev →
      ShoenfieldFormula.or (.neg p) r ∈ prev →
      ShoenfieldStep axioms prev (.or q r)

/-- A valid Shoenfield Frege derivation `P` from `axioms`. -/
@[expose] def ShoenfieldProof (axioms : List (ShoenfieldFormula α))
    (P : List (ShoenfieldFormula α)) : Prop :=
  ∀ (i : ℕ) (hi : i < P.length), ShoenfieldStep axioms (P.take i) P[i]

/-- A Shoenfield Frege refutation of `axioms`: a valid derivation ending in `const false`. -/
@[expose] def ShoenfieldRefutation (axioms : List (ShoenfieldFormula α))
    (P : List (ShoenfieldFormula α)) : Prop :=
  ShoenfieldProof axioms P ∧ P.getLast? = some (.const false)

/-- Size and depth bounds for a Shoenfield Frege derivation: at most `S` lines, each of tree size
at most `s` and logical alternation depth at most `d`. -/
@[expose] def HasSizeDepth (P : List (ShoenfieldFormula α)) (s S d : ℕ) : Prop :=
  P.length ≤ S ∧ ∀ φ ∈ P, φ.size ≤ s ∧ φ.logicalDepth ≤ d

/-- Soundness of a single `ShoenfieldStep`. -/
theorem shoenfieldStep_sound {axioms prev : List (ShoenfieldFormula α)}
    {φ : ShoenfieldFormula α} (hstep : ShoenfieldStep axioms prev φ) (σ : α → Bool)
    (hax : ∀ ψ ∈ axioms, ψ.eval σ = true) (hprev : ∀ ψ ∈ prev, ψ.eval σ = true) :
    φ.eval σ = true := by
  cases hstep with
  | ax h => exact hax _ h
  | em p => simp only [ShoenfieldFormula.eval]; cases p.eval σ <;> rfl
  | expand q hp => simp [ShoenfieldFormula.eval, hprev _ hp]
  | contract hp =>
    have h := hprev _ hp
    simp only [ShoenfieldFormula.eval, Bool.or_self] at h
    exact h
  | assoc hp =>
    have h := hprev _ hp
    simp only [ShoenfieldFormula.eval] at h ⊢
    rwa [Bool.or_assoc]
  | @cut p _ _ hp1 hp2 =>
    have h1 := hprev _ hp1
    have h2 := hprev _ hp2
    simp only [ShoenfieldFormula.eval] at h1 h2 ⊢
    cases h : ShoenfieldFormula.eval σ p <;> simp_all

/-- Soundness of Shoenfield's Frege system: if `axioms` admits a `ShoenfieldRefutation`, then no
truth assignment satisfies all formulas in `axioms`. -/
theorem shoenfieldRefutation_unsat {axioms P : List (ShoenfieldFormula α)}
    (href : ShoenfieldRefutation axioms P) : ¬ ∃ σ : α → Bool, ∀ φ ∈ axioms, φ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  have hall : ∀ (i : ℕ) (hi : i < P.length), P[i].eval σ = true := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      refine shoenfieldStep_sound (href.1 i hi) σ hσ ?_
      intro ψ hψ
      rw [List.mem_take_iff_getElem] at hψ
      obtain ⟨j, hj, rfl⟩ := hψ
      have hj' : j < i := by omega
      exact ih j hj' (by omega)
  have hne : P ≠ [] := by
    intro hE; subst hE; simp [ShoenfieldRefutation] at href
  have hlast : P[P.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
      .const false := by
    have := href.2
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at this
    rwa [← List.getLast_eq_getElem hne]
  have htrue := hall (P.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
  rw [hlast] at htrue
  exact Bool.false_ne_true htrue

/-- Substitution preserves Shoenfield Frege refutations. -/
theorem shoenfieldRefutation_subst {β : Type*} (f : α → ShoenfieldFormula β)
    {axioms P : List (ShoenfieldFormula α)} (href : ShoenfieldRefutation axioms P) :
    ShoenfieldRefutation (axioms.map (·.subst f)) (P.map (·.subst f)) := by
  constructor
  · intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, ← List.map_take]
    have hstep := href.1 i hi
    generalize hPi : P[i] = φ at hstep
    cases hstep with
    | ax h => exact ShoenfieldStep.ax (List.mem_map.2 ⟨_, h, rfl⟩)
    | em p => exact ShoenfieldStep.em (p.subst f)
    | expand q hp => exact ShoenfieldStep.expand (q.subst f) (List.mem_map.2 ⟨_, hp, rfl⟩)
    | contract hp => exact ShoenfieldStep.contract (List.mem_map.2 ⟨_, hp, rfl⟩)
    | assoc hp => exact ShoenfieldStep.assoc (List.mem_map.2 ⟨_, hp, rfl⟩)
    | cut hp1 hp2 =>
      exact ShoenfieldStep.cut (List.mem_map.2 ⟨_, hp1, rfl⟩) (List.mem_map.2 ⟨_, hp2, rfl⟩)
  · rw [List.getLast?_map, href.2]
    rfl

end CslibFrontier.Logics.Propositional.ShoenfieldFrege
