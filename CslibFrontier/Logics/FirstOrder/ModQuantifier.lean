module

public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
public import Mathlib.Data.Finset.Card
public import Mathlib.ModelTheory.Syntax
import CslibFrontier.Foundations.ModelTheory.Basic
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option

/-!
# Ordered First-Order Logic with Modulo Quantifiers and the Dynamic Setting

This module defines ordered first-order logic with modulo counting quantifiers and dynamic
relational programs:

* `ModFormula L p α`: first-order formulas over language `L` extended with modulo-`p`
  counting quantifiers `∃^{≡ r (mod p)} x, φ(x)` (matching `FO + Mod p`), together with
  derived connectives, variable relabeling, term substitution, relation substitution, and
  embedding from Mathlib's `FirstOrder.Language.Formula`.
* `Change L_in n`, `applyChange`, `applyChanges`: bulk relational updates inserting and
  deleting finite sets of tuples, with total change size `Change.size`.
* `DynFOProg`, `DynFOModProg`, `MaintainsInDynFO`, `MaintainsInDynFOMod`: dynamic programs
  with built-in canonical arithmetic (`Cslib.Logic.FO.Ordered.language`, providing `≤`, `BIT`,
  `0`, `1`, `max` and hence `+` and `×` via `Cslib.Logic.FO.Ordered.addition` and
  `Cslib.Logic.FO.Ordered.multiplication`).
* Sequential composition of dynamic update programs (splitting simultaneous insertions and
  deletions into an insertion phase followed by a deletion phase).
-/

public section

namespace CslibFrontier.Logics.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language Finset
open Cslib.Logic.FO.Ordered (language numericLanguage)

/-! ### First-order logic extended with modulo-`p` quantifiers -/

/-- First-order formulas over language `L` extended with modulo-`p` counting quantifiers.
A bound variable introduced by `all` or `mod` is represented as `none : Option α`, while
outer free variables `a : α` are lifted to `some a`. -/
inductive ModFormula (L : Language.{0, 0}) (p : ℕ) : Type → Type 1
  /-- Logical falsity `⊥`. -/
  | falsum {α : Type} : ModFormula L p α
  /-- Equality of terms `t₁ = t₂`. -/
  | equal {α : Type} : L.Term α → L.Term α → ModFormula L p α
  /-- Atomic relational formula `R(t₁, …, tₗ)`. -/
  | rel {α : Type} {l : ℕ} : L.Relations l → (Fin l → L.Term α) → ModFormula L p α
  /-- Implication `φ → ψ`. -/
  | imp {α : Type} : ModFormula L p α → ModFormula L p α → ModFormula L p α
  /-- Universal quantification `∀ x, φ(x)`. -/
  | all {α : Type} : ModFormula L p (Option α) → ModFormula L p α
  /-- Modulo-`p` counting quantifier `∃^{≡ r (mod p)} x, φ(x)`: the number of elements
  satisfying `φ` is congruent to `r` modulo `p`. -/
  | mod {α : Type} : ℕ → ModFormula L p (Option α) → ModFormula L p α

namespace ModFormula

variable {L : Language.{0, 0}} {p : ℕ}

/-- Negation `¬φ`. -/
@[expose] def not {α : Type} (φ : ModFormula L p α) : ModFormula L p α :=
  φ.imp .falsum

/-- Logical truth `⊤`. -/
@[expose] def top {α : Type} : ModFormula L p α :=
  .not .falsum

/-- Disjunction `φ ∨ ψ`. -/
@[expose] def or {α : Type} (φ ψ : ModFormula L p α) : ModFormula L p α :=
  φ.not.imp ψ

/-- Conjunction `φ ∧ ψ`. -/
@[expose] def and {α : Type} (φ ψ : ModFormula L p α) : ModFormula L p α :=
  (φ.imp ψ.not).not

/-- Biconditional `φ ↔ ψ`. -/
@[expose] def iff {α : Type} (φ ψ : ModFormula L p α) : ModFormula L p α :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Existential quantification `∃ x, φ(x)`. -/
@[expose] def ex {α : Type} (φ : ModFormula L p (Option α)) : ModFormula L p α :=
  (ModFormula.all φ.not).not

/-- Odd-cardinality (parity) quantifier `∃^{odd} x, φ(x)` for `p = 2`. -/
@[expose] def parity {α : Type} (φ : ModFormula L 2 (Option α)) : ModFormula L 2 α :=
  .mod 1 φ

/-- Satisfaction of a `ModFormula` in a finite `L`-structure `M` under valuation `v`. -/
@[expose] noncomputable def Realize {M : Type*} [Fintype M] [L.Structure M] :
    ∀ {α : Type}, ModFormula L p α → (α → M) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | _, .rel R ts, v => Language.Structure.RelMap R (fun i => (ts i).realize v)
  | _, .imp φ ψ, v => φ.Realize v → ψ.Realize v
  | _, .all φ, v => ∀ x : M, φ.Realize (Option.elim' x v)
  | _, .mod r φ, v =>
      let _ := Classical.decPred fun x : M => φ.Realize (Option.elim' x v)
      (Finset.univ.filter fun x : M => φ.Realize (Option.elim' x v)).card % p = r % p

variable {M : Type*} [Fintype M] [L.Structure M]

@[simp] theorem realize_falsum {α : Type} (v : α → M) :
    (ModFormula.falsum (L := L) (p := p)).Realize v ↔ False := Iff.rfl

@[simp] theorem realize_equal {α : Type} (t₁ t₂ : L.Term α) (v : α → M) :
    (ModFormula.equal (p := p) t₁ t₂).Realize v ↔ t₁.realize v = t₂.realize v := Iff.rfl

@[simp] theorem realize_rel {α : Type} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α)
    (v : α → M) :
    (ModFormula.rel (p := p) R ts).Realize v ↔
      Language.Structure.RelMap R (fun i => (ts i).realize v) := Iff.rfl

@[simp] theorem realize_imp {α : Type} (φ ψ : ModFormula L p α) (v : α → M) :
    (φ.imp ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) := Iff.rfl

@[simp] theorem realize_all {α : Type} (φ : ModFormula L p (Option α)) (v : α → M) :
    φ.all.Realize v ↔ ∀ x : M, φ.Realize (Option.elim' x v) := Iff.rfl

@[simp] theorem realize_mod {α : Type} (r : ℕ) (φ : ModFormula L p (Option α)) (v : α → M) :
    (ModFormula.mod r φ).Realize v ↔
      let _ := Classical.decPred fun x : M => φ.Realize (Option.elim' x v)
      (Finset.univ.filter fun x : M => φ.Realize (Option.elim' x v)).card % p = r % p := Iff.rfl

@[simp] theorem realize_not {α : Type} (φ : ModFormula L p α) (v : α → M) :
    φ.not.Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp] theorem realize_top {α : Type} (v : α → M) :
    (ModFormula.top (L := L) (p := p)).Realize v ↔ True := by
  simp [top]

@[simp] theorem realize_or {α : Type} (φ ψ : ModFormula L p α) (v : α → M) :
    (φ.or ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := by
  simp [or, imp_iff_not_or]

@[simp] theorem realize_and {α : Type} (φ ψ : ModFormula L p α) (v : α → M) :
    (φ.and ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  simp [and]

@[simp] theorem realize_iff {α : Type} (φ ψ : ModFormula L p α) (v : α → M) :
    (φ.iff ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  simp [iff, iff_iff_implies_and_implies]

@[simp] theorem realize_ex {α : Type} (φ : ModFormula L p (Option α)) (v : α → M) :
    φ.ex.Realize v ↔ ∃ x : M, φ.Realize (Option.elim' x v) := by
  simp [ex]

@[simp] theorem realize_parity {α : Type} (φ : ModFormula L 2 (Option α)) (v : α → M) :
    φ.parity.Realize v ↔
      let _ := Classical.decPred fun x : M => φ.Realize (Option.elim' x v)
      (Finset.univ.filter fun x : M => φ.Realize (Option.elim' x v)).card % 2 = 1 := Iff.rfl

/-- Rename free variables along `f : α → β`. -/
@[expose] def relabel : ∀ {α β : Type}, (α → β) → ModFormula L p α → ModFormula L p β
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (t₁.relabel f) (t₂.relabel f)
  | _, _, f, .rel R ts => .rel R (fun i => (ts i).relabel f)
  | _, _, f, .imp φ ψ => .imp (φ.relabel f) (ψ.relabel f)
  | _, _, f, .all φ => .all (φ.relabel (Option.map f))
  | _, _, f, .mod r φ => .mod r (φ.relabel (Option.map f))

theorem realize_relabel {α β : Type} (f : α → β) (φ : ModFormula L p α) (v : β → M) :
    (φ.relabel f).Realize v ↔ φ.Realize (v ∘ f) := by
  induction φ generalizing β with
  | falsum => rfl
  | equal t₁ t₂ => simp [relabel, Term.realize_relabel]
  | rel R ts =>
    simp only [relabel, realize_rel]
    exact iff_of_eq (congrArg (Language.Structure.RelMap R) (funext fun _ => Term.realize_relabel))
  | imp φ ψ ihφ ihψ => simp [relabel, ihφ, ihψ]
  | all φ ih =>
    simp only [relabel, realize_all]
    refine forall_congr' fun x => (ih (Option.map f) (Option.elim' x v)).trans ?_
    have hcomp : Option.elim' x v ∘ Option.map f = Option.elim' x (v ∘ f) := by
      funext a; cases a <;> rfl
    rw [hcomp]
  | mod r φ ih =>
    simp only [relabel, realize_mod]
    have hpred : ∀ x : M,
        (φ.relabel (Option.map f)).Realize (Option.elim' x v) ↔
          φ.Realize (Option.elim' x (v ∘ f)) := by
      intro x
      refine (ih (Option.map f) (Option.elim' x v)).trans ?_
      have hcomp : Option.elim' x v ∘ Option.map f = Option.elim' x (v ∘ f) := by
        funext a; cases a <;> rfl
      rw [hcomp]
    have hfilt :
        (let _ := Classical.decPred fun x : M =>
          (φ.relabel (Option.map f)).Realize (Option.elim' x v)
        Finset.univ.filter fun x : M =>
          (φ.relabel (Option.map f)).Realize (Option.elim' x v)) =
        (let _ := Classical.decPred fun x : M => φ.Realize (Option.elim' x (v ∘ f))
        Finset.univ.filter fun x : M => φ.Realize (Option.elim' x (v ∘ f))) := by
      ext x; simp [hpred]
    rw [hfilt]

/-- Substitute terms `σ : α → L.Term β` for the free variables of a `ModFormula`. -/
@[expose] def subst : ∀ {α β : Type}, (α → L.Term β) → ModFormula L p α → ModFormula L p β
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ => .equal (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .rel R ts => .rel R (fun i => (ts i).subst σ)
  | _, _, σ, .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .all φ => .all (φ.subst (Option.elim' (.var none) fun a => (σ a).relabel some))
  | _, _, σ, .mod r φ => .mod r (φ.subst (Option.elim' (.var none) fun a => (σ a).relabel some))

theorem realize_subst {α β : Type} (σ : α → L.Term β) (φ : ModFormula L p α) (v : β → M) :
    (φ.subst σ).Realize v ↔ φ.Realize (fun a => (σ a).realize v) := by
  induction φ generalizing β with
  | falsum => rfl
  | equal t₁ t₂ => simp [subst, Term.realize_subst]
  | rel R ts =>
    simp only [subst, realize_rel]
    exact iff_of_eq (congrArg (Language.Structure.RelMap R) (funext fun _ => Term.realize_subst))
  | imp φ ψ ihφ ihψ => simp [subst, ihφ, ihψ]
  | all φ ih =>
    simp only [subst, realize_all]
    refine forall_congr' fun x => (ih _ (Option.elim' x v)).trans ?_
    have heq : (fun a => (Option.elim' (.var none) (fun b => (σ b).relabel some) a).realize
        (Option.elim' x v)) = Option.elim' x (fun b => (σ b).realize v) := by
      funext a
      cases a with
      | none => rfl
      | some b =>
        change ((σ b).relabel some).realize (Option.elim' x v) = (σ b).realize v
        rw [Term.realize_relabel]
        rfl
    rw [heq]
  | mod r φ ih =>
    simp only [subst, realize_mod]
    have hpred : ∀ x : M,
        (φ.subst (Option.elim' (.var none) fun b => (σ b).relabel some)).Realize
            (Option.elim' x v) ↔
          φ.Realize (Option.elim' x (fun b => (σ b).realize v)) := by
      intro x
      refine (ih _ (Option.elim' x v)).trans ?_
      have heq : (fun a => (Option.elim' (.var none) (fun b => (σ b).relabel some) a).realize
          (Option.elim' x v)) = Option.elim' x (fun b => (σ b).realize v) := by
        funext a
        cases a with
        | none => rfl
        | some b =>
          change ((σ b).relabel some).realize (Option.elim' x v) = (σ b).realize v
          rw [Term.realize_relabel]
          rfl
      rw [heq]
    have hfilt :
        (let _ := Classical.decPred fun x : M =>
          (φ.subst (Option.elim' (.var none) fun b => (σ b).relabel some)).Realize
            (Option.elim' x v)
        Finset.univ.filter fun x : M =>
          (φ.subst (Option.elim' (.var none) fun b => (σ b).relabel some)).Realize
            (Option.elim' x v)) =
        (let _ := Classical.decPred fun x : M =>
          φ.Realize (Option.elim' x (fun b => (σ b).realize v))
        Finset.univ.filter fun x : M =>
          φ.Realize (Option.elim' x (fun b => (σ b).realize v))) := by
      ext x; simp [hpred]
    rw [hfilt]

/-- Embed a Mathlib bounded first-order formula into `ModFormula`. -/
@[expose] def ofBoundedFormula :
    ∀ {α : Type} {k : ℕ}, L.BoundedFormula α k → ModFormula L p (α ⊕ Fin k)
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal t₁ t₂
  | _, _, .rel R ts => .rel R ts
  | _, _, .imp φ ψ => .imp (ofBoundedFormula φ) (ofBoundedFormula ψ)
  | _, _, .all φ =>
      .all ((ofBoundedFormula φ).relabel fun
        | .inl a => some (.inl a)
        | .inr i => Fin.lastCases none (fun j => some (.inr j)) i)

theorem realize_ofBoundedFormula {α : Type} {k : ℕ} (φ : L.BoundedFormula α k)
    (v : α → M) (xs : Fin k → M) :
    (ofBoundedFormula (p := p) φ).Realize (Sum.elim v xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [ofBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ => simp [ofBoundedFormula, BoundedFormula.Realize]
  | rel R ts => simp [ofBoundedFormula, BoundedFormula.Realize]
  | imp φ ψ ihφ ihψ =>
    simp only [ofBoundedFormula, realize_imp, BoundedFormula.Realize, ihφ, ihψ]
  | all φ ih =>
    simp only [ofBoundedFormula, realize_all, BoundedFormula.Realize]
    refine forall_congr' fun x => ?_
    rw [realize_relabel]
    have hcomp : Option.elim' x (Sum.elim v xs) ∘
        (fun s : α ⊕ Fin (_ + 1) => match s with
          | .inl a => some (.inl a)
          | .inr i => Fin.lastCases none (fun j => some (.inr j)) i) =
        Sum.elim v (Fin.snoc xs x) := by
      funext s
      rcases s with a | i
      · rfl
      · refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
    rw [hcomp]
    exact ih (Fin.snoc xs x)

/-- Embed a Mathlib first-order formula `L.Formula α` into `ModFormula L p α`. -/
@[expose] def ofFO {α : Type} (φ : L.Formula α) : ModFormula L p α :=
  (ofBoundedFormula φ).relabel (Sum.elim id Fin.elim0)

theorem realize_ofFO {α : Type} (φ : L.Formula α) (v : α → M) :
    (ofFO (p := p) φ).Realize v ↔ φ.Realize v := by
  rw [ofFO, realize_relabel]
  have hcomp : v ∘ Sum.elim id Fin.elim0 = Sum.elim v Fin.elim0 := by
    funext s
    rcases s with a | i
    · rfl
    · exact Fin.elim0 i
  rw [hcomp]
  exact realize_ofBoundedFormula φ v Fin.elim0

/-- Map a `ModFormula` along a language homomorphism `f : L →ᴸ L'`. -/
@[expose] def onLHom {L' : Language.{0, 0}} (f : L →ᴸ L') :
    ∀ {α : Type}, ModFormula L p α → ModFormula L' p α
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (f.onTerm t₁) (f.onTerm t₂)
  | _, .rel R ts => .rel (f.onRelation R) (fun i => f.onTerm (ts i))
  | _, .imp φ ψ => .imp (φ.onLHom f) (ψ.onLHom f)
  | _, .all φ => .all (φ.onLHom f)
  | _, .mod r φ => .mod r (φ.onLHom f)

/-- Syntactically replace every relation symbol `R` of `L` with a `ModFormula` over `L'`
whenever `L` and `L'` share a function-symbol map `fFunc`. -/
@[expose] def substRels {L' : Language.{0, 0}}
    (onTerm : ∀ {α : Type}, L.Term α → L'.Term α)
    (onRel : ∀ {l : ℕ}, L.Relations l → ModFormula L' p (Fin l)) :
    ∀ {α : Type}, ModFormula L p α → ModFormula L' p α
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (onTerm t₁) (onTerm t₂)
  | _, .rel R ts => (onRel R).subst (fun i => onTerm (ts i))
  | _, .imp φ ψ => .imp (substRels onTerm onRel φ) (substRels onTerm onRel ψ)
  | _, .all φ => .all (substRels onTerm onRel φ)
  | _, .mod r φ => .mod r (substRels onTerm onRel φ)

theorem realize_substRels {L' : Language.{0, 0}} [L'.Structure M]
    (onTerm : ∀ {α : Type}, L.Term α → L'.Term α)
    (honTerm : ∀ {α : Type} (t : L.Term α) (v : α → M), (onTerm t).realize v = t.realize v)
    (onRel : ∀ {l : ℕ}, L.Relations l → ModFormula L' p (Fin l))
    (honRel : ∀ {l : ℕ} (R : L.Relations l) (x : Fin l → M),
      (onRel R).Realize x ↔ Language.Structure.RelMap R x)
    {α : Type} (φ : ModFormula L p α) (v : α → M) :
    (substRels onTerm onRel φ).Realize v ↔ φ.Realize v := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [substRels, honTerm]
  | rel R ts =>
    simp only [substRels, realize_subst, realize_rel]
    refine (honRel R _).trans (iff_of_eq (congrArg (Language.Structure.RelMap R) ?_))
    funext i; exact honTerm (ts i) v
  | imp φ ψ ihφ ihψ => simp [substRels, ihφ, ihψ]
  | all φ ih =>
    simp only [substRels, realize_all]
    exact forall_congr' fun x => ih (Option.elim' x v)
  | mod r φ ih =>
    simp only [substRels, realize_mod]
    have hfilt :
        (let _ := Classical.decPred fun x : M =>
          (substRels onTerm onRel φ).Realize (Option.elim' x v)
        Finset.univ.filter fun x : M =>
          (substRels onTerm onRel φ).Realize (Option.elim' x v)) =
        (let _ := Classical.decPred fun x : M => φ.Realize (Option.elim' x v)
        Finset.univ.filter fun x : M => φ.Realize (Option.elim' x v)) := by
      ext x
      simp [ih]
    rw [hfilt]

/-- Quantifier-and-connective depth of a `ModFormula` (for circuit compilation). -/
@[expose] def depth : ∀ {α : Type}, ModFormula L p α → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => max φ.depth ψ.depth + 2
  | _, .all φ => φ.depth + 1
  | _, .mod _ φ => φ.depth + 2

/-- Syntactic node count of a `ModFormula` (for polynomial circuit size bounds). -/
@[expose] def size : ∀ {α : Type}, ModFormula L p α → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => φ.size + ψ.size + 1
  | _, .all φ => φ.size + 1
  | _, .mod _ φ => φ.size + 2

theorem size_pos {α : Type} (φ : ModFormula L p α) : 0 < φ.size := by
  cases φ <;> simp [size]

end ModFormula

/-! ### Relational structures and bulk changes -/

/-- The empty relational structure on `M`, in which every relation is `False`. -/
@[expose, instance_reducible] def emptyStructure (L : Language.{0, 0}) [L.IsRelational]
    (M : Type*) : L.Structure M where
  funMap f := isEmptyElim f
  RelMap _ _ := False

/-- A bulk change `Δℐ` to a relational `L`-structure on `Fin n`, consisting of finite sets
of inserted tuples `ins R` and deleted tuples `del R` for each relation symbol `R`. -/
structure Change (L : Language.{0, 0}) (n : ℕ) where
  /-- Tuples inserted into each relation symbol `R`. -/
  ins : ∀ {l : ℕ}, L.Relations l → Finset (Fin l → Fin n)
  /-- Tuples deleted from each relation symbol `R`. -/
  del : ∀ {l : ℕ}, L.Relations l → Finset (Fin l → Fin n)

namespace Change

variable {L : Language.{0, 0}} {n : ℕ}

/-- The total number of changed tuples across all relations. -/
@[expose] def size [Fintype (Σ l, L.Relations l)] (Δ : Change L n) : ℕ :=
  ∑ R : Σ l, L.Relations l, ((Δ.ins R.2).card + (Δ.del R.2).card)

/-- A change is insertion-only if all deletion sets are empty. -/
@[expose] def IsInsertionOnly (Δ : Change L n) : Prop :=
  ∀ {l : ℕ} (R : L.Relations l), Δ.del R = ∅

/-- A change is deletion-only if all insertion sets are empty. -/
@[expose] def IsDeletionOnly (Δ : Change L n) : Prop :=
  ∀ {l : ℕ} (R : L.Relations l), Δ.ins R = ∅

/-- The insertion-only half of a change `Δ`. -/
@[expose] def insOnly (Δ : Change L n) : Change L n where
  ins R := Δ.ins R
  del _ := ∅

/-- The deletion-only half of a change `Δ`. -/
@[expose] def delOnly (Δ : Change L n) : Change L n where
  ins _ := ∅
  del R := Δ.del R

theorem insOnly_size_le [Fintype (Σ l, L.Relations l)] (Δ : Change L n) :
    Δ.insOnly.size ≤ Δ.size := by
  refine Finset.sum_le_sum fun R _ => ?_
  simp [insOnly]

theorem delOnly_size_le [Fintype (Σ l, L.Relations l)] (Δ : Change L n) :
    Δ.delOnly.size ≤ Δ.size := by
  refine Finset.sum_le_sum fun R _ => ?_
  simp [delOnly]

/-- The set of affected elements: domain elements occurring in some inserted or deleted tuple. -/
@[expose] def affected [Fintype (Σ l, L.Relations l)] (Δ : Change L n) : Finset (Fin n) :=
  Finset.univ.filter fun x =>
    ∃ R : Σ l, L.Relations l, ∃ t : Fin R.1 → Fin n,
      (t ∈ Δ.ins R.2 ∨ t ∈ Δ.del R.2) ∧ ∃ i : Fin R.1, t i = x

end Change

/-- Apply a single bulk change `Δ` to a relational structure `I`:
`R^{I + Δ} = (R^I ∪ R⁺) \ R⁻`. -/
@[expose, instance_reducible] def applyChange {L : Language.{0, 0}} [L.IsRelational] {n : ℕ}
    (I : L.Structure (Fin n)) (Δ : Change L n) : L.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap R t := (I.RelMap R t ∨ t ∈ Δ.ins R) ∧ t ∉ Δ.del R

/-- Applying `Δ` equals first applying `Δ.insOnly` and then `Δ.delOnly`. -/
theorem applyChange_eq_del_ins {L : Language.{0, 0}} [L.IsRelational] {n : ℕ}
    (I : L.Structure (Fin n)) (Δ : Change L n) :
    applyChange I Δ = applyChange (applyChange I Δ.insOnly) Δ.delOnly := by
  refine FirstOrder.Language.Structure.ext_of_isRelational fun R t => ?_
  change ((I.RelMap R t ∨ t ∈ Δ.ins R) ∧ t ∉ Δ.del R) ↔
    ((((I.RelMap R t ∨ t ∈ Δ.ins R) ∧ t ∉ (∅ : Finset _)) ∨ t ∈ (∅ : Finset _)) ∧ t ∉ Δ.del R)
  simp

/-- Apply a sequence of bulk changes `α` left-to-right to a relational structure `I`. -/
@[expose, instance_reducible] def applyChanges {L : Language.{0, 0}} [L.IsRelational] {n : ℕ}
    (I : L.Structure (Fin n)) : List (Change L n) → L.Structure (Fin n)
  | [] => I
  | Δ :: α => applyChanges (applyChange I Δ) α

/-- Active domain of a finite relational structure `I` on `Fin n`. -/
@[expose] noncomputable def activeDomain {L : Language.{0, 0}}
    {n : ℕ} (I : L.Structure (Fin n)) : Finset (Fin n) :=
  let _ := Classical.decPred fun x : Fin n =>
    ∃ R : Σ l, L.Relations l, ∃ t : Fin R.1 → Fin n, I.RelMap R.2 t ∧ ∃ i, t i = x
  Finset.univ.filter fun x =>
    ∃ R : Σ l, L.Relations l, ∃ t : Fin R.1 → Fin n, I.RelMap R.2 t ∧ ∃ i, t i = x

/-! ### Dynamic programs (`DynFO(≤, +, ×)` and `DynFO + Mod p(≤, +, ×)`) -/

/-- Combine an input structure `I` and an auxiliary structure `A` on `Fin n` into a
`(L_in.sum L_aux)`-structure. -/
@[expose, instance_reducible] def pairStructure {L_in L_aux : Language.{0, 0}} {n : ℕ}
    (I : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    (L_in.sum L_aux).Structure (Fin n) :=
  let _ := I
  let _ := A
  inferInstance

/-- Combine `(I, A)` with the canonical numeric structure on `Fin n` (`2 ≤ n`). -/
@[expose, instance_reducible] def orderedPairStructure {L_in L_aux : Language.{0, 0}}
    {n : ℕ} [Fact (2 ≤ n)]
    (I : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    (language (L_in.sum L_aux)).Structure (Fin n) :=
  let _ := pairStructure I A
  inferInstance

/-- A dynamic program in `DynFO(≤, +, ×)` (equivalently `DynFO(≤, BIT)`) over input schema
`L_in` and auxiliary schema `L_aux`, updating each `l`-ary auxiliary relation `T` by a
first-order formula `update T` over `language (L_in.sum L_aux)` evaluated on `(I + Δ, A)`. -/
structure DynFOProg (L_in L_aux : Language.{0, 0}) where
  /-- Update formula for each `l`-ary auxiliary relation symbol `T`. -/
  update : ∀ {l : ℕ}, L_aux.Relations l → (language (L_in.sum L_aux)).Formula (Fin l)

/-- A dynamic program in `DynFO + Mod p(≤, +, ×)` over input schema `L_in` and auxiliary
schema `L_aux`, allowing modulo-`p` quantifiers in its update formulas. -/
structure DynFOModProg (L_in L_aux : Language.{0, 0}) (p : ℕ) where
  /-- Update `FO + Mod p` formula for each `l`-ary auxiliary relation symbol `T`. -/
  update : ∀ {l : ℕ}, L_aux.Relations l → ModFormula (language (L_in.sum L_aux)) p (Fin l)

/-- Every `DynFO(≤, +, ×)` program is a `DynFO + Mod p(≤, +, ×)` program. -/
@[expose] def DynFOProg.toMod {L_in L_aux : Language.{0, 0}} (p : ℕ)
    (P : DynFOProg L_in L_aux) : DynFOModProg L_in L_aux p where
  update T := ModFormula.ofFO (P.update T)

/-- State `(I, A)` of a dynamic program on universe `Fin n`. -/
structure DynState (L_in L_aux : Language.{0, 0}) (n : ℕ) where
  /-- Current input structure. -/
  input : L_in.Structure (Fin n)
  /-- Current auxiliary structure. -/
  aux : L_aux.Structure (Fin n)

/-- Initial empty state `𝒮_∅ = (ℐ_∅, 𝒜_∅)` on `Fin n`. -/
@[expose] def DynState.empty (L_in L_aux : Language.{0, 0}) [L_in.IsRelational] [L_aux.IsRelational]
    (n : ℕ) : DynState L_in L_aux n :=
  ⟨emptyStructure L_in (Fin n), emptyStructure L_aux (Fin n)⟩

/-- Update the auxiliary structure of a `DynFOProg` given the new input `I'` and old auxiliary
structure `A`. -/
@[expose, instance_reducible] def DynFOProg.updateAux {L_in L_aux : Language.{0, 0}}
    [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOProg L_in L_aux) (I' : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    L_aux.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap T x :=
    let _ := orderedPairStructure I' A
    (P.update T).Realize x

/-- Single dynamic step of a `DynFOProg` on change `Δ`. -/
@[expose] def DynFOProg.step {L_in L_aux : Language.{0, 0}}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOProg L_in L_aux) (S : DynState L_in L_aux n) (Δ : Change L_in n) :
    DynState L_in L_aux n :=
  let I' := applyChange S.input Δ
  ⟨I', P.updateAux I' S.aux⟩

/-- Execute a `DynFOProg` along a change sequence `α`. -/
@[expose] def DynFOProg.run {L_in L_aux : Language.{0, 0}}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOProg L_in L_aux) (S : DynState L_in L_aux n) :
    List (Change L_in n) → DynState L_in L_aux n
  | [] => S
  | Δ :: α => P.run (P.step S Δ) α

/-- Update the auxiliary structure of a `DynFOModProg` given new input `I'` and old `A`. -/
@[expose, instance_reducible] noncomputable def DynFOModProg.updateAux
    {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOModProg L_in L_aux p) (I' : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    L_aux.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap T x :=
    let _ := orderedPairStructure I' A
    (P.update T).Realize x

/-- Single dynamic step of a `DynFOModProg` on change `Δ`. -/
@[expose] noncomputable def DynFOModProg.step {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOModProg L_in L_aux p) (S : DynState L_in L_aux n) (Δ : Change L_in n) :
    DynState L_in L_aux n :=
  let I' := applyChange S.input Δ
  ⟨I', P.updateAux I' S.aux⟩

/-- Execute a `DynFOModProg` along a change sequence `α`. -/
@[expose] noncomputable def DynFOModProg.run {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOModProg L_in L_aux p) (S : DynState L_in L_aux n) :
    List (Change L_in n) → DynState L_in L_aux n
  | [] => S
  | Δ :: α => P.run (P.step S Δ) α

theorem DynFOProg.toMod_updateAux {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOProg L_in L_aux) (I' : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    (P.toMod p).updateAux I' A = P.updateAux I' A := by
  refine FirstOrder.Language.Structure.ext_of_isRelational fun T x => ?_
  let _ := orderedPairStructure I' A
  exact ModFormula.realize_ofFO (P.update T) x

theorem DynFOProg.toMod_run {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOProg L_in L_aux) (S : DynState L_in L_aux n) (α : List (Change L_in n)) :
    (P.toMod p).run S α = P.run S α := by
  induction α generalizing S with
  | nil => rfl
  | cons Δ α ih =>
    simp only [DynFOProg.run, DynFOModProg.run, DynFOProg.step, DynFOModProg.step,
      P.toMod_updateAux]
    exact ih _

theorem DynFOProg.run_input {L_in L_aux : Language.{0, 0}}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOProg L_in L_aux) (S : DynState L_in L_aux n) (α : List (Change L_in n)) :
    (P.run S α).input = applyChanges S.input α := by
  induction α generalizing S with
  | nil => rfl
  | cons Δ α ih => exact ih _

theorem DynFOModProg.run_input {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P : DynFOModProg L_in L_aux p) (S : DynState L_in L_aux n) (α : List (Change L_in n)) :
    (P.run S α).input = applyChanges S.input α := by
  induction α generalizing S with
  | nil => rfl
  | cons Δ α ih => exact ih _

/-- A `q`-ary query on `L_in`-structures over `Fin n`. -/
abbrev RelQuery (L_in : Language.{0, 0}) (q : ℕ) :=
  ∀ {n : ℕ}, L_in.Structure (Fin n) → (Fin q → Fin n) → Prop

/-- A `DynFO(≤, +, ×)` program `P` with designated `q`-ary answer symbol `ans` maintains
query `Q` under admissible change sequences `Adm` (e.g., changes of size `≤ f n`,
insertions only, or sequences preserving a graph class). -/
@[expose] def MaintainsInDynFO {L_in L_aux : Language.{0, 0}}
    [L_in.IsRelational] [L_aux.IsRelational] {q : ℕ}
    (P : DynFOProg L_in L_aux) (ans : L_aux.Relations q)
    (Q : RelQuery L_in q)
    (Adm : ∀ n : ℕ, List (Change L_in n) → Prop) : Prop :=
  ∀ (n : ℕ) [Fact (2 ≤ n)] (α : List (Change L_in n)),
    α ≠ [] → Adm n α →
    ∀ x : Fin q → Fin n,
      (P.run (DynState.empty L_in L_aux n) α).aux.RelMap ans x ↔
        Q (applyChanges (emptyStructure L_in (Fin n)) α) x

/-- A `DynFO + Mod p(≤, +, ×)` program `P` with designated `q`-ary answer symbol `ans`
maintains query `Q` under admissible change sequences `Adm`. -/
@[expose] def MaintainsInDynFOMod {L_in L_aux : Language.{0, 0}}
    [L_in.IsRelational] [L_aux.IsRelational] {q p : ℕ}
    (P : DynFOModProg L_in L_aux p) (ans : L_aux.Relations q)
    (Q : RelQuery L_in q)
    (Adm : ∀ n : ℕ, List (Change L_in n) → Prop) : Prop :=
  ∀ (n : ℕ) [Fact (2 ≤ n)] (α : List (Change L_in n)),
    α ≠ [] → Adm n α →
    ∀ x : Fin q → Fin n,
      (P.run (DynState.empty L_in L_aux n) α).aux.RelMap ans x ↔
        Q (applyChanges (emptyStructure L_in (Fin n)) α) x

/-- Membership of a `q`-ary query `Q` in `DynFO(≤, +, ×)` under admissible sequences `Adm`. -/
@[expose] def InDynFO {L_in : Language.{0, 0}} [L_in.IsRelational] {q : ℕ}
    (Q : RelQuery L_in q) (Adm : ∀ n : ℕ, List (Change L_in n) → Prop) : Prop :=
  ∃ (L_aux : Language.{0, 0}) (_ : L_aux.IsRelational) (_ : Finite (Σ l, L_aux.Relations l))
    (P : DynFOProg L_in L_aux) (ans : L_aux.Relations q),
    MaintainsInDynFO P ans Q Adm

/-- Membership of a `q`-ary query `Q` in `DynFO + Mod p(≤, +, ×)` under admissible sequences. -/
@[expose] def InDynFOMod {L_in : Language.{0, 0}} [L_in.IsRelational] {q : ℕ}
    (p : ℕ) (Q : RelQuery L_in q) (Adm : ∀ n : ℕ, List (Change L_in n) → Prop) : Prop :=
  ∃ (L_aux : Language.{0, 0}) (_ : L_aux.IsRelational) (_ : Finite (Σ l, L_aux.Relations l))
    (P : DynFOModProg L_in L_aux p) (ans : L_aux.Relations q),
    MaintainsInDynFOMod P ans Q Adm

theorem InDynFO.inDynFOMod {L_in : Language.{0, 0}} [L_in.IsRelational] {q : ℕ}
    (p : ℕ) {Q : RelQuery L_in q} {Adm : ∀ n : ℕ, List (Change L_in n) → Prop}
    (h : InDynFO Q Adm) : InDynFOMod p Q Adm := by
  obtain ⟨L_aux, hrel, hfin, P, ans, hP⟩ := h
  refine ⟨L_aux, hrel, hfin, P.toMod p, ans, fun n _ α hne hadm x => ?_⟩
  rw [P.toMod_run]
  exact hP n α hne hadm x

/-- Bounded-size change sequences: every change in `α` has size at most `f n`. -/
@[expose] def SizeBoundedChanges (L_in : Language.{0, 0}) [Fintype (Σ l, L_in.Relations l)]
    (f : ℕ → ℕ) (n : ℕ) (α : List (Change L_in n)) : Prop :=
  ∀ Δ ∈ α, Δ.size ≤ f n

/-! ### Sequential composition of dynamic programs (insertions + deletions) -/

/-- Substitute auxiliary relations in `φ` using `P₁.update` (while keeping input relations and
numeric symbols unchanged), composing two `DynFOModProg` update steps on the same input `I'`. -/
@[expose] def DynFOModProg.compSameInput {L_in L_aux : Language.{0, 0}} {p : ℕ}
    (P₂ P₁ : DynFOModProg L_in L_aux p) : DynFOModProg L_in L_aux p where
  update T :=
    ModFormula.substRels
      (fun t => t)
      (fun {l} (R : (language (L_in.sum L_aux)).Relations l) => match R with
        | Sum.inl (Sum.inl R_in) => .rel (Sum.inl (Sum.inl R_in)) (fun i => .var i)
        | Sum.inl (Sum.inr R_aux) => P₁.update R_aux
        | Sum.inr R_num => .rel (Sum.inr R_num) (fun i => .var i))
      (P₂.update T)

theorem DynFOModProg.compSameInput_updateAux {L_in L_aux : Language.{0, 0}} {p : ℕ}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P₂ P₁ : DynFOModProg L_in L_aux p)
    (I' : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    (P₂.compSameInput P₁).updateAux I' A = P₂.updateAux I' (P₁.updateAux I' A) := by
  refine FirstOrder.Language.Structure.ext_of_isRelational fun T x => ?_
  let s1 : (language (L_in.sum L_aux)).Structure (Fin n) := orderedPairStructure I' A
  let s2 : (language (L_in.sum L_aux)).Structure (Fin n) :=
    orderedPairStructure I' (P₁.updateAux I' A)
  have hterm : ∀ {α : Type} (t : (language (L_in.sum L_aux)).Term α) (v : α → Fin n),
      @Term.realize _ _ s1 _ v t = @Term.realize _ _ s2 _ v t := by
    intro α t v
    induction t with
    | var a => rfl
    | func f ts _ =>
      rcases f with (f | f) | f
      · exact isEmptyElim f
      · exact isEmptyElim f
      · rfl
  have hrel : ∀ {l : ℕ} (R : (language (L_in.sum L_aux)).Relations l) (y : Fin l → Fin n),
      @ModFormula.Realize _ _ _ _ s1 _
        (match R with
          | Sum.inl (Sum.inl R_in) => .rel (Sum.inl (Sum.inl R_in)) (fun i => .var i)
          | Sum.inl (Sum.inr R_aux) => P₁.update R_aux
          | Sum.inr R_num => .rel (Sum.inr R_num) (fun i => .var i)) y ↔
      @Language.Structure.RelMap _ _ s2 _ R y := by
    intro l R y
    rcases R with (R_in | R_aux) | R_num
    · rfl
    · rfl
    · rfl
  exact @ModFormula.realize_substRels _ _ _ _ s2 _ s1
    (fun t => t) hterm _ hrel _ (P₂.update T) x

/-- Substitute `L_aux` relations in a Mathlib `FirstOrder.Language.Formula` over
`language (L_in.sum L_aux)` — syntactic helper for composing `DynFOProg` steps. -/
@[expose] def substBoundedFormulaRels {L L' : Language.{0, 0}}
    (onTerm : ∀ {α : Type}, L.Term α → L'.Term α)
    (onRel : ∀ {l : ℕ}, L.Relations l → L'.Formula (Fin l)) :
    ∀ {α : Type} {k : ℕ}, L.BoundedFormula α k → L'.BoundedFormula α k
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (onTerm t₁) (onTerm t₂)
  | _, _, .rel R ts =>
      BoundedFormula.relabel id ((onRel R).subst (fun i => onTerm (ts i)))
  | _, _, .imp φ ψ =>
      .imp (substBoundedFormulaRels onTerm onRel φ) (substBoundedFormulaRels onTerm onRel ψ)
  | _, _, .all φ => .all (substBoundedFormulaRels onTerm onRel φ)

theorem realize_substBoundedFormulaRels {L L' : Language.{0, 0}} {M : Type*}
    [L.Structure M] [L'.Structure M]
    (onTerm : ∀ {α : Type}, L.Term α → L'.Term α)
    (honTerm : ∀ {α : Type} (t : L.Term α) (v : α → M), (onTerm t).realize v = t.realize v)
    (onRel : ∀ {l : ℕ}, L.Relations l → L'.Formula (Fin l))
    (honRel : ∀ {l : ℕ} (R : L.Relations l) (x : Fin l → M),
      (onRel R).Realize x ↔ Language.Structure.RelMap R x)
    {α : Type} {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (substBoundedFormulaRels onTerm onRel φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [substBoundedFormulaRels, BoundedFormula.Realize]
  | equal t₁ t₂ => simp [substBoundedFormulaRels, BoundedFormula.Realize, honTerm]
  | rel R ts =>
    simp only [substBoundedFormulaRels, BoundedFormula.Realize, BoundedFormula.realize_relabel]
    have hcomp : Sum.elim v (xs ∘ Fin.castAdd 0) ∘ id = Sum.elim v xs := by
      funext s
      rcases s with a | i
      · rfl
      · rfl
    have h0 : xs ∘ Fin.natAdd _ = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hcomp, h0]
    rw [BoundedFormula.realize_subst]
    refine (honRel R _).trans (iff_of_eq (congrArg (Language.Structure.RelMap R) ?_))
    funext i; exact honTerm (ts i) (Sum.elim v xs)
  | imp φ ψ ihφ ihψ =>
    simp only [substBoundedFormulaRels, BoundedFormula.Realize, ihφ, ihψ]
  | all φ ih =>
    simp only [substBoundedFormulaRels, BoundedFormula.Realize]
    exact forall_congr' fun x => ih (Fin.snoc xs x)

/-- Compose two `DynFOProg` update passes on the same input `I'`. -/
@[expose] def DynFOProg.compSameInput {L_in L_aux : Language.{0, 0}}
    (P₂ P₁ : DynFOProg L_in L_aux) : DynFOProg L_in L_aux where
  update T :=
    substBoundedFormulaRels
      (fun t => t)
      (fun {l} (R : (language (L_in.sum L_aux)).Relations l) => match R with
        | Sum.inl (Sum.inl R_in) => Relations.formula (Sum.inl (Sum.inl R_in)) (fun i => .var i)
        | Sum.inl (Sum.inr R_aux) => P₁.update R_aux
        | Sum.inr R_num => Relations.formula (Sum.inr R_num) (fun i => .var i))
      (P₂.update T)

theorem DynFOProg.compSameInput_updateAux {L_in L_aux : Language.{0, 0}}
    [L_in.IsRelational] [L_aux.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    (P₂ P₁ : DynFOProg L_in L_aux)
    (I' : L_in.Structure (Fin n)) (A : L_aux.Structure (Fin n)) :
    (P₂.compSameInput P₁).updateAux I' A = P₂.updateAux I' (P₁.updateAux I' A) := by
  refine FirstOrder.Language.Structure.ext_of_isRelational fun T x => ?_
  let s1 : (language (L_in.sum L_aux)).Structure (Fin n) := orderedPairStructure I' A
  let s2 : (language (L_in.sum L_aux)).Structure (Fin n) :=
    orderedPairStructure I' (P₁.updateAux I' A)
  have hterm : ∀ {α : Type} (t : (language (L_in.sum L_aux)).Term α) (v : α → Fin n),
      @Term.realize _ _ s1 _ v t = @Term.realize _ _ s2 _ v t := by
    intro α t v
    induction t with
    | var a => rfl
    | func f ts _ =>
      rcases f with (f | f) | f
      · exact isEmptyElim f
      · exact isEmptyElim f
      · rfl
  have hrel : ∀ {l : ℕ} (R : (language (L_in.sum L_aux)).Relations l) (y : Fin l → Fin n),
      @Formula.Realize _ _ s1 _
        (match R with
          | Sum.inl (Sum.inl R_in) => Relations.formula (Sum.inl (Sum.inl R_in)) (fun i => .var i)
          | Sum.inl (Sum.inr R_aux) => P₁.update R_aux
          | Sum.inr R_num => Relations.formula (Sum.inr R_num) (fun i => .var i)) y ↔
      @Language.Structure.RelMap _ _ s2 _ R y := by
    intro l R y
    rcases R with (R_in | R_aux) | R_num
    · exact @Formula.realize_rel _ _ s1 _ _ _ _ _
    · rfl
    · exact @Formula.realize_rel _ _ s1 _ _ _ _ _
  exact @realize_substBoundedFormulaRels _ _ _ s2 s1 (fun t => t) hterm _ hrel _ 0
    (P₂.update T) x Fin.elim0

end CslibFrontier.Logics.FirstOrder
