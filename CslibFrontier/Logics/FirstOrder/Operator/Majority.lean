/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Operator.Basic
public import CslibFrontier.Logics.FirstOrder.Operator.Quantifiers
public import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
public import CslibFrontier.Logics.FirstOrder.Ordered.BitSum
public import CslibFrontier.Logics.FirstOrder.Ordered.Division
public import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import CslibFrontier.Logics.FirstOrder.Ordered.Tuple
public import CslibFrontier.Logics.FirstOrder.Ordered.TupleBit
import CslibFrontier.Tactic.FirstOrder
import Mathlib.Tactic.Linarith

/-!
# First-Order Logic with Majority Quantifiers on Ordered Finite Structures

Formalizes ordered finite relational structures with built-in linear order and `BIT` predicates
over every non-empty finite domain `Fin n` (`n ≥ 1`), together with first-order logic extended by
`k`-tuple strict majority quantifiers (`FOM`) built on `Cslib.Logic.FO.Operator.Formula`.

Provides lifting of ordered-structure arithmetic predicates (`addEq`, `mulEq`, `divNatEq`,
`modNatEq`, `powerOfTwo`, `highestBit`, `shiftLeft`, `bitSum`, `tupleBit`, `tupleLe`) to all
non-empty finite domains (`n ≥ 1`), and proves exact `k`-tuple counting definability (`countGt`,
`countGe`, `countEq`, `countEq1`) from strict majority quantifiers.

## Main definitions

* `relNumericLanguage`, `relOrderedLanguage`, `OrderedStruct`: purely relational ordered finite
  structures with `≤` and `BIT` over arbitrary non-empty `Fin n`.
* `majShape`, `majInterpretation`, `FOMFormula`, `FOMFormula.Realize`, `FOMFormula.IsFO`:
  `k`-tuple strict majority quantifier operator and FOM syntax/semantics.
* `FOMFormula.countGt`, `FOMFormula.countGe`, `FOMFormula.countEq`, `FOMFormula.countEq1`:
  threshold and exact `k`-tuple counting formulas defined via strict majority quantifiers.

## Main results

* `FOMFormula.realize_maj`: exact cardinality semantics of the `k`-tuple majority quantifier.
* `FOMFormula.realize_countGt`, `FOMFormula.realize_countGe`, `FOMFormula.realize_countEq`,
  `FOMFormula.realize_countEq1`: correctness of majority-based exact tuple counting on all
  non-empty finite ordered structures.
-/

public section

namespace CslibFrontier.Logics.FirstOrder.Operator.Majority

universe u

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
open Cslib.Logic.FO.Ordered (NumericRelation lexEquiv lexRank lexRank_apply lexRank_lt
  lexRank_lt_iff)
open Cslib.Logic.FO.Operator (Binder Shape RelEnv)

/-! ### Relational ordered structures (any non-empty finite domain `Fin n`, `n ≥ 1`) -/

/-- Purely relational numeric language with built-in `≤` and `BIT` (no constant symbols, so it
interprets cleanly on `Fin n` for every `n ≥ 1`). -/
@[expose] def relNumericLanguage : FirstOrder.Language where
  Functions _ := Empty
  Relations := NumericRelation

instance (n : ℕ) : IsEmpty (relNumericLanguage.Functions n) := inferInstanceAs (IsEmpty Empty)

instance : relNumericLanguage.IsRelational := fun _ => inferInstance

/-- Adjoin relational `≤` and `BIT` to a relational vocabulary `L`. -/
abbrev relOrderedLanguage (L : FirstOrder.Language) : FirstOrder.Language :=
  L.sum relNumericLanguage

/-- Canonical relational numeric structure on `Fin n` for any `n : ℕ`. -/
@[instance_reducible, expose]
def relNumericStructure (n : ℕ) : relNumericLanguage.Structure (Fin n) where
  funMap f := f.elim
  RelMap := fun {_} r x => match r with
    | .le => x 0 ≤ x 1
    | .bit => (x 0).val.testBit (x 1).val = true

/-- Canonical relational numeric instance on `Fin n`. -/
instance instRelNumericStructure (n : ℕ) : relNumericLanguage.Structure (Fin n) :=
  relNumericStructure n

/-- A finite non-empty ordered structure over a relational vocabulary `L` on `Fin size`
(`size > 0`), with implicit built-in `≤` and `BIT`. -/
structure OrderedStruct (L : FirstOrder.Language) where
  /-- Domain size `|𝒢| ≥ 1`. -/
  size : ℕ
  /-- Non-emptiness of the domain. -/
  size_pos : 0 < size
  /-- Interpretation of the vocabulary relations on `Fin size`. -/
  input : L.Structure (Fin size)

namespace OrderedStruct

variable {L : FirstOrder.Language}

/-- Extensionality for `OrderedStruct` over a relational language. -/
theorem ext [L.IsRelational] {M N : OrderedStruct L} (h : M.size = N.size)
    (hrel : ∀ {r} (R : L.Relations r) (x : Fin r → Fin M.size),
      @RelMap L (Fin M.size) M.input r R x ↔
        @RelMap L (Fin N.size) N.input r R (Fin.cast h ∘ x)) : M = N := by
  cases M with | mk s₁ h₁ i₁ =>
  cases N with | mk s₂ h₂ i₂ =>
  dsimp only at h hrel
  subst h
  congr 1
  ext r f x
  · exact isEmptyElim f
  · exact hrel f x

/-- Convert a `Cslib.Logic.FO.Ordered.Structure L` (`size ≥ 2`) to an `OrderedStruct L`. -/
@[expose] def ofCslib (M : Cslib.Logic.FO.Ordered.Structure L) : OrderedStruct L where
  size := M.size
  size_pos := Nat.lt_of_lt_of_le (by decide) M.size_ge_two
  input := M.input

/-- Convert an `OrderedStruct L` with `2 ≤ M.size` to a `Cslib.Logic.FO.Ordered.Structure L`. -/
@[expose] def toCslib (M : OrderedStruct L) (h : 2 ≤ M.size) :
    Cslib.Logic.FO.Ordered.Structure L where
  size := M.size
  size_ge_two := h
  input := M.input

end OrderedStruct

/-! ### Majority operator and FOM syntax/semantics -/

/-- Operator shape for the `k`-tuple strict majority quantifier `M (x₁, …, xₖ). φ`. -/
@[expose] def majShape (k : ℕ) : Shape where
  arity := 0
  slots := 1
  binder _ := { relations := [], vars := k }

/-- Semantics of the `k`-tuple strict majority quantifier on a finite carrier `M`: holds iff
strictly more than half of all `k`-tuples satisfy the body. -/
@[expose] noncomputable def majInterpretation {M : Type*} [Fintype M] :
    Cslib.Logic.FO.Operator.Interpretation majShape M :=
  fun k bodies _ =>
    letI := Classical.decPred fun xs : Fin k → M =>
      bodies ⟨0, Nat.zero_lt_one⟩ RelEnv.empty xs
    Fintype.card M ^ k <
      2 * (Finset.univ.filter fun xs : Fin k → M =>
        bodies ⟨0, Nat.zero_lt_one⟩ RelEnv.empty xs).card

/-- FOM formulas over `L` with free variables in `α`: first-order logic over `(L, ≤, BIT)`
extended by tuple majority quantifiers. -/
abbrev FOMFormula (L : FirstOrder.Language) (α : Type*) :=
  Cslib.Logic.FO.Operator.Formula (relOrderedLanguage L) majShape [] α

namespace FOMFormula

variable {L : FirstOrder.Language} {α β : Type*}

/-- Satisfaction of an FOM formula in a structure on `Fin n`. -/
@[expose] def Realize {n : ℕ} [L.Structure (Fin n)] (φ : FOMFormula L α)
    (v : α → Fin n) : Prop :=
  Cslib.Logic.FO.Operator.Formula.Realize (L := relOrderedLanguage L) majInterpretation φ
    RelEnv.empty v

/-- Predicate indicating that an FOM formula uses no majority quantifiers (pure ordered FO). -/
@[expose] def IsFO : {Γ : List ℕ} → {α : Type*} →
    Cslib.Logic.FO.Operator.Formula (relOrderedLanguage L) majShape Γ α → Prop
  | _, _, .ofFO _ => True
  | _, _, .rel _ _ => True
  | _, _, .neg φ => IsFO φ
  | _, _, .conj φ ψ => IsFO φ ∧ IsFO ψ
  | _, _, .ex φ => IsFO φ
  | _, _, .op _ _ _ => False

/-- Satisfaction of an FOM formula in an `OrderedStruct L`. -/
@[expose] def RealizeIn (M : OrderedStruct L) (φ : FOMFormula L α)
    (v : α → Fin M.size) : Prop :=
  letI := M.input
  φ.Realize v

/-- Embed an ordinary relational FO formula into `FOMFormula`. -/
@[expose] def ofFO (φ : (relOrderedLanguage L).Formula α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO φ

/-- Logical truth `⊤`. -/
@[expose] def top : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO ⊤

/-- Logical falsum `⊥`. -/
@[expose] def bot : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO ⊥

/-- Negation `¬φ`. -/
@[expose] def not (φ : FOMFormula L α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.neg φ

/-- Conjunction `φ ∧ ψ`. -/
@[expose] def and (φ ψ : FOMFormula L α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.conj φ ψ

/-- Disjunction `φ ∨ ψ`. -/
@[expose] def or (φ ψ : FOMFormula L α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.disj φ ψ

/-- Implication `φ → ψ`. -/
@[expose] def imp (φ ψ : FOMFormula L α) : FOMFormula L α := or (not φ) ψ

/-- Equivalence `φ ↔ ψ`. -/
@[expose] def iff (φ ψ : FOMFormula L α) : FOMFormula L α := and (imp φ ψ) (imp ψ φ)

/-- Existential quantification `∃ x, φ`. -/
@[expose] def ex (φ : FOMFormula L (Option α)) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ex φ

/-- Universal quantification `∀ x, φ`. -/
@[expose] def all (φ : FOMFormula L (Option α)) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.all φ

/-- Block of `k` existential quantifiers. -/
@[expose] def exs (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.exs k φ

/-- Block of `k` universal quantifiers. -/
@[expose] def alls (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) : FOMFormula L α :=
  not (exs k (not φ))

/-- `k`-tuple strict majority quantifier `M (x : Fin k). φ`. -/
@[expose] def maj (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.op k (fun _ => φ) Fin.elim0

/-- Variable equality `x = y`. -/
@[expose] def eq (x y : α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO (Term.equal (.var x) (.var y))

/-- Built-in weak order `x ≤ y`. -/
@[expose] def le (x y : α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO
    (Relations.formula₂ ((LHom.sumInr : relNumericLanguage →ᴸ relOrderedLanguage L).onRelation
      .le) (.var x) (.var y))

/-- Built-in strict order `x < y`. -/
@[expose] def lt (x y : α) : FOMFormula L α :=
  and (le x y) (not (eq x y))

/-- Built-in `BIT(x, i)` predicate. -/
@[expose] def bit (x i : α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO
    (Relations.formula₂ ((LHom.sumInr : relNumericLanguage →ᴸ relOrderedLanguage L).onRelation
      .bit) (.var x) (.var i))

/-- Application of a relation symbol `R ∈ L` to free variables `xs`. -/
@[expose] def inputRel {r : ℕ} (R : L.Relations r) (xs : Fin r → α) : FOMFormula L α :=
  Cslib.Logic.FO.Operator.Formula.ofFO
    (Relations.formula ((LHom.sumInl : L →ᴸ relOrderedLanguage L).onRelation R)
      (fun i => .var (xs i)))

/-- Finite conjunction over a list of formulas. -/
@[expose] def andList : List (FOMFormula L α) → FOMFormula L α
  | [] => top
  | φ :: rest => and φ (andList rest)

/-- Finite disjunction over a list of formulas. -/
@[expose] def orList : List (FOMFormula L α) → FOMFormula L α
  | [] => bot
  | φ :: rest => or φ (orList rest)

/-- Finite conjunction over a `Fintype` index type. -/
noncomputable def iAnd {ι : Type*} [Fintype ι] (f : ι → FOMFormula L α) : FOMFormula L α :=
  andList ((Finset.univ.toList).map f)

/-- Finite disjunction over a `Fintype` index type. -/
noncomputable def iOr {ι : Type*} [Fintype ι] (f : ι → FOMFormula L α) : FOMFormula L α :=
  orList ((Finset.univ.toList).map f)

/-! ### Basic realization and `IsFO` lemmas -/

section RealizeLemmas

variable {n : ℕ} [L.Structure (Fin n)]

@[simp] theorem realize_ofFO (φ : (relOrderedLanguage L).Formula α) (v : α → Fin n) :
    (ofFO φ).Realize v ↔ φ.Realize v := Iff.rfl

@[simp] theorem realize_top (v : α → Fin n) : (top (L := L)).Realize v ↔ True := by
  simp [top, Realize]

@[simp] theorem realize_bot (v : α → Fin n) : (bot (L := L)).Realize v ↔ False := by
  simp [bot, Realize]

@[simp] theorem realize_not (φ : FOMFormula L α) (v : α → Fin n) :
    φ.not.Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp] theorem realize_and (φ ψ : FOMFormula L α) (v : α → Fin n) :
    (φ.and ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := Iff.rfl

@[simp] theorem realize_or (φ ψ : FOMFormula L α) (v : α → Fin n) :
    (φ.or ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v :=
  Cslib.Logic.FO.Operator.Formula.realize_disj _ _ _ _ _

@[simp] theorem realize_imp (φ ψ : FOMFormula L α) (v : α → Fin n) :
    (φ.imp ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) := by
  simp only [imp, realize_or, realize_not, imp_iff_not_or]

@[simp] theorem realize_iff (φ ψ : FOMFormula L α) (v : α → Fin n) :
    (φ.iff ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  simp only [iff, realize_and, realize_imp, iff_iff_implies_and_implies]

@[simp] theorem realize_ex (φ : FOMFormula L (Option α)) (v : α → Fin n) :
    φ.ex.Realize v ↔ ∃ x : Fin n, φ.Realize (Option.elim · x v) := Iff.rfl

@[simp] theorem realize_all (φ : FOMFormula L (Option α)) (v : α → Fin n) :
    φ.all.Realize v ↔ ∀ x : Fin n, φ.Realize (Option.elim · x v) :=
  Cslib.Logic.FO.Operator.Formula.realize_all _ _ _ _

@[simp] theorem realize_exs (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) :
    (exs k φ).Realize v ↔ ∃ xs : Fin k → Fin n, φ.Realize (Sum.elim v xs) :=
  Cslib.Logic.FO.Operator.Formula.realize_exs _ _ _ _ _

@[simp] theorem realize_alls (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) :
    (alls k φ).Realize v ↔ ∀ xs : Fin k → Fin n, φ.Realize (Sum.elim v xs) := by
  simp only [alls, realize_not, realize_exs, not_exists, not_not]

@[simp] theorem realize_relabel {α β : Type u} (f : α → β) (φ : FOMFormula L α) (v : β → Fin n) :
    FOMFormula.Realize (φ.relabel f) v ↔ φ.Realize (v ∘ f) :=
  Cslib.Logic.FO.Operator.Formula.realize_relabel majInterpretation φ f RelEnv.empty v

@[simp] theorem realize_maj (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) :
    (maj k φ).Realize v ↔
      letI := Classical.decPred fun xs : Fin k → Fin n => φ.Realize (Sum.elim v xs)
      n ^ k <
        2 * (Finset.univ.filter fun xs : Fin k → Fin n => φ.Realize (Sum.elim v xs)).card := by
  simp only [maj, Realize, Cslib.Logic.FO.Operator.Formula.Realize, majInterpretation,
    Fintype.card_fin]
  rfl

@[simp] theorem realize_eq (x y : α) (v : α → Fin n) :
    (eq (L := L) x y).Realize v ↔ v x = v y := by
  simp [eq, Realize]

@[simp] theorem realize_le (x y : α) (v : α → Fin n) :
    (le (L := L) x y).Realize v ↔ v x ≤ v y := by
  simp [le, Realize, Formula.realize_rel₂]
  rfl

@[simp] theorem realize_lt (x y : α) (v : α → Fin n) :
    (lt (L := L) x y).Realize v ↔ v x < v y := by
  simp [lt, lt_iff_le_and_ne]

@[simp] theorem realize_bit (x i : α) (v : α → Fin n) :
    (bit (L := L) x i).Realize v ↔ (v x).val.testBit (v i).val = true := by
  simp [bit, Realize, Formula.realize_rel₂]
  rfl

@[simp] theorem realize_inputRel {r : ℕ} (R : L.Relations r) (xs : Fin r → α) (v : α → Fin n) :
    (inputRel R xs).Realize v ↔ RelMap R (fun i => v (xs i)) := by
  simp [inputRel, Realize]
  rfl

@[simp] theorem realize_andList (l : List (FOMFormula L α)) (v : α → Fin n) :
    (andList l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [andList]
  | cons φ rest ih => simp [andList, ih]

@[simp] theorem realize_orList (l : List (FOMFormula L α)) (v : α → Fin n) :
    (orList l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [orList]
  | cons φ rest ih => simp [orList, ih]

@[simp] theorem realize_iAnd {ι : Type*} [Fintype ι] (f : ι → FOMFormula L α) (v : α → Fin n) :
    (iAnd f).Realize v ↔ ∀ i, (f i).Realize v := by
  simp [iAnd]

@[simp] theorem realize_iOr {ι : Type*} [Fintype ι] (f : ι → FOMFormula L α) (v : α → Fin n) :
    (iOr f).Realize v ↔ ∃ i, (f i).Realize v := by
  simp [iOr]

@[simp] theorem isFO_ofFO (φ : (relOrderedLanguage L).Formula α) : IsFO (ofFO φ) := trivial
@[simp] theorem isFO_top : IsFO (top (L := L) (α := α)) := trivial
@[simp] theorem isFO_bot : IsFO (bot (L := L) (α := α)) := trivial
@[simp] theorem isFO_eq (x y : α) : IsFO (eq (L := L) x y) := trivial
@[simp] theorem isFO_le (x y : α) : IsFO (le (L := L) x y) := trivial
@[simp] theorem isFO_lt (x y : α) : IsFO (lt (L := L) x y) := ⟨trivial, trivial⟩
@[simp] theorem isFO_bit (x i : α) : IsFO (bit (L := L) x i) := trivial
@[simp] theorem isFO_inputRel {r : ℕ} (R : L.Relations r) (xs : Fin r → α) :
    IsFO (inputRel R xs) := trivial

theorem isFO_relabel {Γ : List ℕ} {α β : Type u} (f : α → β)
    (φ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage L) majShape Γ α)
    (h : IsFO φ) : IsFO (φ.relabel f) := by
  induction φ generalizing β with
  | ofFO _ => trivial
  | rel _ _ => trivial
  | neg _ ih => exact ih f h
  | conj _ _ ih₁ ih₂ => exact ⟨ih₁ f h.1, ih₂ f h.2⟩
  | ex _ ih => exact ih (Option.map f) h
  | op _ _ _ => exact h.elim

theorem isFO_exs (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) (h : IsFO φ) : IsFO (exs k φ) := by
  induction k generalizing α with
  | zero => exact isFO_relabel _ φ h
  | succ k ih => exact ih _ (isFO_relabel _ φ h)

theorem isFO_alls (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) (h : IsFO φ) : IsFO (alls k φ) :=
  isFO_exs k φ.not h

theorem isFO_andList (l : List (FOMFormula L α)) (h : ∀ φ ∈ l, IsFO φ) : IsFO (andList l) := by
  induction l with
  | nil => exact isFO_top
  | cons φ rest ih => exact ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

theorem isFO_orList (l : List (FOMFormula L α)) (h : ∀ φ ∈ l, IsFO φ) : IsFO (orList l) := by
  induction l with
  | nil => exact isFO_bot
  | cons φ rest ih => exact ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

theorem isFO_iAnd {ι : Type*} [Fintype ι] (f : ι → FOMFormula L α) (h : ∀ i, IsFO (f i)) :
    IsFO (iAnd f) :=
  isFO_andList _ fun _ hmem => by
    simp only [List.mem_map] at hmem
    obtain ⟨i, _, rfl⟩ := hmem
    exact h i

theorem isFO_iOr {ι : Type*} [Fintype ι] (f : ι → FOMFormula L α) (h : ∀ i, IsFO (f i)) :
    IsFO (iOr f) :=
  isFO_orList _ fun _ hmem => by
    simp only [List.mem_map] at hmem
    obtain ⟨i, _, rfl⟩ := hmem
    exact h i

end RealizeLemmas

/-! ### Basic order predicates and lifting `Cslib.Logic.FO.Ordered` formulas -/

/-- `x` is the minimum element `0 : Fin n`. -/
@[expose] def isZero (x : α) : FOMFormula L α :=
  all (le (some x) none)

/-- `x` is the maximum element `n - 1 : Fin n`. -/
@[expose] def isMax (x : α) : FOMFormula L α :=
  all (le none (some x))

/-- `y` is the immediate successor of `x` (`y = x + 1`). -/
@[expose] def isSucc (x y : α) : FOMFormula L α :=
  and (lt x y) (all (imp (lt (some x) none) (le (some y) none)))

/-- `x` is the element `1 : Fin n` (holds iff `x.val = 1`, which requires `n ≥ 2`). -/
@[expose] def isOne (x : α) : FOMFormula L α :=
  ex (and (isZero none) (isSucc none (some x)))

/-- The universe is a singleton (`n = 1`). -/
@[expose] def isSingleton : FOMFormula L α :=
  all (all (eq (some none) none))

@[simp] theorem isFO_isZero (x : α) : IsFO (isZero (L := L) x) := trivial
@[simp] theorem isFO_isMax (x : α) : IsFO (isMax (L := L) x) := trivial
@[simp] theorem isFO_isSucc (x y : α) : IsFO (isSucc (L := L) x y) :=
  ⟨isFO_lt _ _, ⟨isFO_lt _ _, isFO_le _ _⟩⟩
@[simp] theorem isFO_isOne (x : α) : IsFO (isOne (L := L) x) :=
  ⟨isFO_isZero _, isFO_isSucc _ _⟩
@[simp] theorem isFO_isSingleton : IsFO (isSingleton (L := L) (α := α)) := trivial

section OrderPreds

variable {n : ℕ} [L.Structure (Fin n)]

@[simp] theorem realize_isZero (x : α) (v : α → Fin n) :
    (isZero (L := L) x).Realize v ↔ (v x).val = 0 := by
  simp only [isZero, realize_all, realize_le, Option.elim_some, Option.elim_none]
  constructor
  · intro h
    have h0 := h ⟨0, Nat.zero_lt_of_lt (v x).isLt⟩
    exact Nat.eq_zero_of_le_zero h0
  · intro h y
    change (v x).val ≤ y.val
    omega

@[simp] theorem realize_isMax (x : α) (v : α → Fin n) :
    (isMax (L := L) x).Realize v ↔ (v x).val = n - 1 := by
  simp only [isMax, realize_all, realize_le, Option.elim_some, Option.elim_none]
  constructor
  · intro h
    have hlt := (v x).isLt
    have hm := h ⟨n - 1, by omega⟩
    exact le_antisymm (Nat.le_sub_one_of_lt hlt) hm
  · intro h y
    change y.val ≤ (v x).val
    have := y.isLt
    omega

@[simp] theorem realize_isSucc (x y : α) (v : α → Fin n) :
    (isSucc (L := L) x y).Realize v ↔ (v x).val + 1 = (v y).val := by
  simp only [isSucc, realize_and, realize_lt, realize_all, realize_imp, realize_le,
    Option.elim_some, Option.elim_none, Fin.lt_def, Fin.le_def]
  constructor
  · rintro ⟨hlt, hmin⟩
    have hsucc : (v x).val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) (v y).isLt
    have hle : (v y).val ≤ (v x).val + 1 := hmin ⟨(v x).val + 1, hsucc⟩ (Nat.lt_succ_self _)
    omega
  · intro h
    refine ⟨by omega, fun z hz => by omega⟩

@[simp] theorem realize_isOne (x : α) (v : α → Fin n) :
    (isOne (L := L) x).Realize v ↔ (v x).val = 1 := by
  simp only [isOne, realize_ex, realize_and, realize_isZero, realize_isSucc,
    Option.elim_none, Option.elim_some]
  constructor
  · rintro ⟨z, hz, hs⟩; omega
  · intro h
    exact ⟨⟨0, Nat.zero_lt_of_lt (v x).isLt⟩, rfl, by dsimp; omega⟩

@[simp] theorem realize_isSingleton (hn : 0 < n) (v : α → Fin n) :
    (isSingleton (L := L)).Realize v ↔ n = 1 := by
  simp only [isSingleton, realize_all, realize_eq, Option.elim_some, Option.elim_none]
  constructor
  · intro h
    by_contra hne
    have h2 : 2 ≤ n := by omega
    have h01 := h ⟨0, hn⟩ ⟨1, by omega⟩
    have := congrArg Fin.val h01
    norm_num at this
  · intro h x y
    subst h
    exact Subsingleton.elim x y

end OrderPreds

/-- Strict lexicographic comparison on `k`-tuples `lexRank x < lexRank y`, for any free variable
type `α` and valid for all `n ≥ 1`. -/
noncomputable def tupleLt {k : ℕ} (x y : Fin k → α) : FOMFormula L α :=
  iOr fun i : Fin k =>
    and (lt (x i) (y i)) (iAnd fun j : Fin k => if j < i then eq (x j) (y j) else top)

/-- Weak lexicographic comparison on `k`-tuples `lexRank x ≤ lexRank y`, for any free variable
type `α` and valid for all `n ≥ 1`. -/
noncomputable def tupleLe {k : ℕ} (x y : Fin k → α) : FOMFormula L α :=
  not (tupleLt y x)

/-- Strict lexicographic comparison on `Fin 2 × Fin k` variables. -/
noncomputable def tupleLtFOM (k : ℕ) : FOMFormula L (Fin 2 × Fin k) :=
  tupleLt (fun i => (0, i)) (fun i => (1, i))

/-- Weak lexicographic comparison on `Fin 2 × Fin k` variables. -/
noncomputable def tupleLeFOM (k : ℕ) : FOMFormula L (Fin 2 × Fin k) :=
  tupleLe (fun i => (0, i)) (fun i => (1, i))

theorem isFO_tupleLt {k : ℕ} (x y : Fin k → α) : IsFO (tupleLt (L := L) x y) :=
  isFO_iOr _ fun _ => ⟨isFO_lt _ _, isFO_iAnd _ fun _ => by split_ifs <;> simp⟩

theorem isFO_tupleLe {k : ℕ} (x y : Fin k → α) : IsFO (tupleLe (L := L) x y) :=
  isFO_tupleLt y x

theorem isFO_tupleLtFOM (k : ℕ) : IsFO (tupleLtFOM (L := L) k) :=
  isFO_tupleLt _ _

theorem isFO_tupleLeFOM (k : ℕ) : IsFO (tupleLeFOM (L := L) k) :=
  isFO_tupleLe _ _

@[simp] theorem realize_tupleLt {n : ℕ} [L.Structure (Fin n)] {k : ℕ}
    (x y : Fin k → α) (v : α → Fin n) :
    (tupleLt (L := L) x y).Realize v ↔
      lexRank (fun i => v (x i)) < lexRank (fun i => v (y i)) := by
  simp only [tupleLt, realize_iOr, realize_and, realize_lt, realize_iAnd, lexRank_lt_iff]
  refine exists_congr fun i => and_congr_right fun _ => forall_congr' fun j => ?_
  by_cases hji : j < i <;> simp [hji]

@[simp] theorem realize_tupleLe {n : ℕ} [L.Structure (Fin n)] {k : ℕ}
    (x y : Fin k → α) (v : α → Fin n) :
    (tupleLe (L := L) x y).Realize v ↔
      lexRank (fun i => v (x i)) ≤ lexRank (fun i => v (y i)) := by
  simp only [tupleLe, realize_not, realize_tupleLt]
  exact not_lt

@[simp] theorem realize_tupleLtFOM {n : ℕ} [L.Structure (Fin n)] (k : ℕ)
    (v : Fin 2 × Fin k → Fin n) :
    (tupleLtFOM (L := L) k).Realize v ↔
      lexRank (fun i => v (0, i)) < lexRank (fun i => v (1, i)) :=
  realize_tupleLt _ _ v

@[simp] theorem realize_tupleLeFOM {n : ℕ} [L.Structure (Fin n)] (k : ℕ)
    (v : Fin 2 × Fin k → Fin n) :
    (tupleLeFOM (L := L) k).Realize v ↔
      lexRank (fun i => v (0, i)) ≤ lexRank (fun i => v (1, i)) :=
  realize_tupleLe _ _ v

/-- Translate a `Cslib.Logic.FO.Ordered.language L` term into a `relOrderedLanguage L` term,
replacing the three numeric constants `zero`, `one`, `max` by designated free variables. -/
private def ordTermToRel [L.IsRelational] {α β : Type*} (z₀ z₁ zₘ : β) (f : α → β) :
    (Cslib.Logic.FO.Ordered.language L).Term α → (relOrderedLanguage L).Term β
  | .var a => .var (f a)
  | .func (.inl g) _ => isEmptyElim g
  | .func (.inr .zero) _ => .var z₀
  | .func (.inr .one) _ => .var z₁
  | .func (.inr .max) _ => .var zₘ

private theorem realize_ordTermToRel [L.IsRelational] {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {α β : Type*} (z₀ z₁ zₘ : β) (f : α → β) (v : α → Fin n) (w : β → Fin n)
    (hwf : ∀ a, w (f a) = v a) (h0 : (w z₀).val = 0) (h1 : (w z₁).val = 1)
    (hm : (w zₘ).val = n - 1) (t : (Cslib.Logic.FO.Ordered.language L).Term α) :
    (ordTermToRel z₀ z₁ zₘ f t).realize w = t.realize v := by
  cases t with
  | var a => exact hwf a
  | func g ts =>
      cases g with
      | inl g => exact isEmptyElim g
      | inr g =>
          cases g <;> apply Fin.ext
          · exact h0
          · exact h1
          · exact hm

/-- Translate a bounded formula of `Cslib.Logic.FO.Ordered.language L` into a relational bounded
formula over `relOrderedLanguage L`. -/
private def ordBoundedToRel [L.IsRelational] {α β : Type*} (z₀ z₁ zₘ : β) (f : α → β) :
    {k : ℕ} → (Cslib.Logic.FO.Ordered.language L).BoundedFormula α k →
      (relOrderedLanguage L).BoundedFormula β k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      .equal (ordTermToRel (Sum.inl z₀) (Sum.inl z₁) (Sum.inl zₘ) (Sum.map f id) t₁)
        (ordTermToRel (Sum.inl z₀) (Sum.inl z₁) (Sum.inl zₘ) (Sum.map f id) t₂)
  | _, .rel R ts =>
      .rel R (fun i => ordTermToRel (Sum.inl z₀) (Sum.inl z₁) (Sum.inl zₘ) (Sum.map f id) (ts i))
  | _, .imp φ ψ =>
      .imp (ordBoundedToRel z₀ z₁ zₘ f φ) (ordBoundedToRel z₀ z₁ zₘ f ψ)
  | _, .all φ => .all (ordBoundedToRel z₀ z₁ zₘ f φ)

private theorem realize_ordBoundedToRel [L.IsRelational] {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {α β : Type*} (z₀ z₁ zₘ : β) (f : α → β) (v : α → Fin n)
    (w : β → Fin n) (hwf : ∀ a, w (f a) = v a) (h0 : (w z₀).val = 0) (h1 : (w z₁).val = 1)
    (hm : (w zₘ).val = n - 1) :
    ∀ {k : ℕ} (φ : (Cslib.Logic.FO.Ordered.language L).BoundedFormula α k) (xs : Fin k → Fin n),
      (ordBoundedToRel z₀ z₁ zₘ f φ).Realize w xs ↔ φ.Realize v xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      simp only [ordBoundedToRel, BoundedFormula.Realize]
      have ht := realize_ordTermToRel (L := L) (Sum.inl z₀) (Sum.inl z₁) (Sum.inl zₘ)
        (Sum.map f id) (Sum.elim v xs) (Sum.elim w xs) (fun a => by cases a <;> simp [hwf])
        h0 h1 hm
      rw [ht t₁, ht t₂]
  | _, .rel R ts, xs => by
      simp only [ordBoundedToRel, BoundedFormula.Realize]
      have ht := realize_ordTermToRel (L := L) (Sum.inl z₀) (Sum.inl z₁) (Sum.inl zₘ)
        (Sum.map f id) (Sum.elim v xs) (Sum.elim w xs) (fun a => by cases a <;> simp [hwf])
        h0 h1 hm
      have harg :
          (fun i => (ordTermToRel (L := L) (Sum.inl z₀) (Sum.inl z₁) (Sum.inl zₘ)
            (Sum.map f id) (ts i)).realize (Sum.elim w xs)) =
          fun i => (ts i).realize (Sum.elim v xs) :=
        funext fun i => ht (ts i)
      rw [harg]
      cases R with
      | inl R => rfl
      | inr R => cases R <;> rfl
  | _, .imp φ ψ, xs => by
      simp only [ordBoundedToRel, BoundedFormula.realize_imp]
      exact imp_congr (realize_ordBoundedToRel z₀ z₁ zₘ f v w hwf h0 h1 hm φ xs)
        (realize_ordBoundedToRel z₀ z₁ zₘ f v w hwf h0 h1 hm ψ xs)
  | _, .all φ, xs => by
      simp only [ordBoundedToRel, BoundedFormula.realize_all]
      exact forall_congr' fun a =>
        realize_ordBoundedToRel z₀ z₁ zₘ f v w hwf h0 h1 hm φ (Fin.snoc xs a)

/-- Lift any ordered first-order formula from `Cslib.Logic.FO.Ordered` into `FOMFormula`
(preserving pure FO-ness). On any structure of size `n ≥ 2`, realization agrees verbatim. -/
def ofOrderedFO [L.IsRelational] (φ : (Cslib.Logic.FO.Ordered.language L).Formula α) :
    FOMFormula L α :=
  exs 3 (and (isZero (.inr (0 : Fin 3)))
    (and (isOne (.inr (1 : Fin 3)))
      (and (isMax (.inr (2 : Fin 3)))
        (ofFO (ordBoundedToRel (.inr (0 : Fin 3)) (.inr (1 : Fin 3)) (.inr (2 : Fin 3))
          Sum.inl φ)))))

/-- `ofOrderedFO φ` is always a pure FO formula (no majority quantifiers). -/
theorem isFO_ofOrderedFO [L.IsRelational] (φ : (Cslib.Logic.FO.Ordered.language L).Formula α) :
    IsFO (ofOrderedFO φ) :=
  isFO_exs 3 _ ⟨isFO_isZero _, ⟨isFO_isOne _, ⟨isFO_isMax _, trivial⟩⟩⟩

/-- On any ordered structure of size `n ≥ 2`, `ofOrderedFO φ` has the exact same semantics as
`φ` in `Cslib.Logic.FO.Ordered`. -/
@[simp] theorem realize_ofOrderedFO [L.IsRelational] {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (φ : (Cslib.Logic.FO.Ordered.language L).Formula α) (v : α → Fin n) :
    (ofOrderedFO φ).Realize v ↔ φ.Realize v := by
  simp only [ofOrderedFO, realize_exs, realize_and, realize_isZero, realize_isOne, realize_isMax,
    realize_ofFO, Sum.elim_inr]
  constructor
  · rintro ⟨zs, h0, h1, hm, hφ⟩
    have := realize_ordBoundedToRel (L := L) (β := α ⊕ Fin 3) (.inr 0) (.inr 1) (.inr 2) Sum.inl
      v (Sum.elim v zs) (fun _ => rfl) h0 h1 hm φ Fin.elim0
    exact this.mp hφ
  · intro hφ
    have hn : 2 ≤ n := Fact.out
    let zs : Fin 3 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 1, by omega⟩]
    refine ⟨zs, rfl, rfl, rfl, ?_⟩
    have := realize_ordBoundedToRel (L := L) (β := α ⊕ Fin 3) (.inr 0) (.inr 1) (.inr 2) Sum.inl
      v (Sum.elim v zs) (fun _ => rfl) rfl rfl rfl φ Fin.elim0
    exact this.mpr hφ

/-! ### Lifted arithmetic and tuple formulas (valid for ALL `n ≥ 1`) -/

section Arithmetic

variable [L.IsRelational]

/-- Helper: branch between `n = 1` (singleton) and `n ≥ 2` (using `ofOrderedFO`). -/
def branchSingleton (φ₁ : FOMFormula L α)
    (φ₂ : (Cslib.Logic.FO.Ordered.language L).Formula α) : FOMFormula L α :=
  or (and isSingleton φ₁) (and (not isSingleton) (ofOrderedFO φ₂))

theorem isFO_branchSingleton (φ₁ : FOMFormula L α) (h₁ : IsFO φ₁)
    (φ₂ : (Cslib.Logic.FO.Ordered.language L).Formula α) :
    IsFO (branchSingleton φ₁ φ₂) :=
  ⟨⟨isFO_isSingleton, h₁⟩, ⟨isFO_isSingleton, isFO_ofOrderedFO φ₂⟩⟩

/-- Equality `v x = k` for a fixed natural numeral `k`, valid for all `n ≥ 1`. -/
noncomputable def natEqFOM (k : ℕ) (x : α) : FOMFormula L α :=
  branchSingleton (if k = 0 then top else bot)
    (Cslib.Logic.FO.Ordered.natEq L k (.var x))

/-- Addition `v x + v y = v z`, valid for all `n ≥ 1`. -/
noncomputable def addEqFOM (x y z : α) : FOMFormula L α :=
  branchSingleton top (Cslib.Logic.FO.Ordered.addEq L (.var x) (.var y) (.var z))

/-- Multiplication `v x * v y = v z`, valid for all `n ≥ 1`. -/
noncomputable def mulEqFOM (x y z : α) : FOMFormula L α :=
  branchSingleton top (Cslib.Logic.FO.Ordered.mulEq L (.var x) (.var y) (.var z))

/-- Quotient by a fixed positive literal `d`: `v y = v x / d`, valid for all `n ≥ 1`. -/
noncomputable def divNatEqFOM (d : ℕ) (x y : α) : FOMFormula L α :=
  branchSingleton top (Cslib.Logic.FO.Ordered.divNatEq L d (.var x) (.var y))

/-- Remainder by a fixed positive literal `d`: `v y = v x % d`, valid for all `n ≥ 1`. -/
noncomputable def modNatEqFOM (d : ℕ) (x y : α) : FOMFormula L α :=
  branchSingleton top (Cslib.Logic.FO.Ordered.modNatEq L d (.var x) (.var y))

/-- Power of two `v p = 2 ^ v e`, valid for all `n ≥ 1`. -/
noncomputable def powerOfTwoFOM (p e : α) : FOMFormula L α :=
  branchSingleton bot (Cslib.Logic.FO.Ordered.powerOfTwo L (.var p) (.var e))

/-- Highest set bit `2 ^ v h ≤ v x < 2 ^ (v h + 1)`, valid for all `n ≥ 1`. -/
noncomputable def highestBitFOM (x h : α) : FOMFormula L α :=
  branchSingleton bot (Cslib.Logic.FO.Ordered.highestBit L (.var x) (.var h))

/-- Exact left shift `v x * 2 ^ v e = v z`, valid for all `n ≥ 1`. -/
noncomputable def shiftLeftFOM (x e z : α) : FOMFormula L α :=
  branchSingleton top (Cslib.Logic.FO.Ordered.shiftLeft L (.var x) (.var e) (.var z))

/-- Number of set bits `v y = (v x).bitIndices.length`, valid for all `n ≥ 1`. -/
noncomputable def bitSumFOM (x y : α) : FOMFormula L α :=
  branchSingleton top ((Cslib.Logic.FO.Ordered.bitSum L).relabel ![x, y])

/-- Full-tuple `BIT(lexRank x, lexRank y)`, valid for all `n ≥ 1`. -/
noncomputable def tupleBitFOM (k : ℕ) : FOMFormula L (Fin 2 × Fin k) :=
  branchSingleton bot (Cslib.Logic.FO.Ordered.tupleBit L k)

theorem isFO_natEqFOM (k : ℕ) (x : α) : IsFO (natEqFOM (L := L) k x) :=
  isFO_branchSingleton _ (by split_ifs <;> simp) _

theorem isFO_addEqFOM (x y z : α) : IsFO (addEqFOM (L := L) x y z) :=
  isFO_branchSingleton _ isFO_top _

theorem isFO_mulEqFOM (x y z : α) : IsFO (mulEqFOM (L := L) x y z) :=
  isFO_branchSingleton _ isFO_top _

theorem isFO_divNatEqFOM (d : ℕ) (x y : α) : IsFO (divNatEqFOM (L := L) d x y) :=
  isFO_branchSingleton _ isFO_top _

theorem isFO_modNatEqFOM (d : ℕ) (x y : α) : IsFO (modNatEqFOM (L := L) d x y) :=
  isFO_branchSingleton _ isFO_top _

theorem isFO_powerOfTwoFOM (p e : α) : IsFO (powerOfTwoFOM (L := L) p e) :=
  isFO_branchSingleton _ isFO_bot _

theorem isFO_highestBitFOM (x h : α) : IsFO (highestBitFOM (L := L) x h) :=
  isFO_branchSingleton _ isFO_bot _

theorem isFO_shiftLeftFOM (x e z : α) : IsFO (shiftLeftFOM (L := L) x e z) :=
  isFO_branchSingleton _ isFO_top _

theorem isFO_bitSumFOM (x y : α) : IsFO (bitSumFOM (L := L) x y) :=
  isFO_branchSingleton _ isFO_top _

theorem isFO_tupleBitFOM (k : ℕ) : IsFO (tupleBitFOM (L := L) k) :=
  isFO_branchSingleton _ isFO_bot _

variable {n : ℕ} [L.Structure (Fin n)]

theorem realize_natEqFOM (hn : 0 < n) (k : ℕ) (x : α) (v : α → Fin n) :
    (natEqFOM (L := L) k x).Realize v ↔ (v x).val = k := by
  unfold natEqFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1
    by_cases hk : k = 0 <;> simp [hk, eq_comm]
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

theorem realize_addEqFOM (hn : 0 < n) (x y z : α) (v : α → Fin n) :
    (addEqFOM (L := L) x y z).Realize v ↔ (v x).val + (v y).val = (v z).val := by
  unfold addEqFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

theorem realize_mulEqFOM (hn : 0 < n) (x y z : α) (v : α → Fin n) :
    (mulEqFOM (L := L) x y z).Realize v ↔ (v x).val * (v y).val = (v z).val := by
  unfold mulEqFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

theorem realize_divNatEqFOM (hn : 0 < n) {d : ℕ} (hd : 0 < d) (x y : α) (v : α → Fin n) :
    (divNatEqFOM (L := L) d x y).Realize v ↔ (v y).val = (v x).val / d := by
  unfold divNatEqFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1, Cslib.Logic.FO.Ordered.realize_divNatEq hd]

theorem realize_modNatEqFOM (hn : 0 < n) {d : ℕ} (hd : 0 < d) (x y : α) (v : α → Fin n) :
    (modNatEqFOM (L := L) d x y).Realize v ↔ (v y).val = (v x).val % d := by
  unfold modNatEqFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1, Cslib.Logic.FO.Ordered.realize_modNatEq hd]

theorem realize_powerOfTwoFOM (hn : 0 < n) (p e : α) (v : α → Fin n) :
    (powerOfTwoFOM (L := L) p e).Realize v ↔ (v p).val = 2 ^ (v e).val := by
  unfold powerOfTwoFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

theorem realize_highestBitFOM (hn : 0 < n) (x h : α) (v : α → Fin n) :
    (highestBitFOM (L := L) x h).Realize v ↔
      2 ^ (v h).val ≤ (v x).val ∧ (v x).val < 2 ^ ((v h).val + 1) := by
  unfold highestBitFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

theorem realize_shiftLeftFOM (hn : 0 < n) (x e z : α) (v : α → Fin n) :
    (shiftLeftFOM (L := L) x e z).Realize v ↔ (v x).val * 2 ^ (v e).val = (v z).val := by
  unfold shiftLeftFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

theorem realize_bitSumFOM (hn : 0 < n) (x y : α) (v : α → Fin n) :
    (bitSumFOM (L := L) x y).Realize v ↔ (v y).val = (v x).val.bitIndices.length := by
  unfold bitSumFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1; simp
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp only [h1, false_and, not_false_eq_true, true_and, false_or, realize_ofOrderedFO,
      Formula.realize_relabel, Cslib.Logic.FO.Ordered.realize_bitSum]
    simp

theorem realize_tupleBitFOM (hn : 0 < n) (k : ℕ) (v : Fin 2 × Fin k → Fin n) :
    (tupleBitFOM (L := L) k).Realize v ↔
      (lexRank (fun i => v (0, i))).testBit (lexRank (fun i => v (1, i))) = true := by
  unfold tupleBitFOM branchSingleton
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1
    have h0 : lexRank (fun i => v (0, i)) = 0 :=
      Nat.lt_one_iff.mp (by simpa using lexRank_lt (fun i => v (0, i)))
    simp [h0]
  · have : Fact (2 ≤ n) := ⟨by omega⟩
    simp [h1]

end Arithmetic

/-! ### Exact `k`-tuple counting from the majority quantifier -/

section ExactCounting

variable [L.IsRelational]

/-- Body formula for the even-universe `(k + 1)`-tuple majority quantifier in `countGt`. -/
private noncomputable def countGtEvenBody (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) :
    FOMFormula L (Option (α ⊕ Fin k) ⊕ Fin (k + 1)) :=
  or (and (isZero (.inr 0))
        (φ.relabel (Sum.elim (fun a => .inl (some (.inl a))) (fun i => .inr i.succ))))
    (or (and (isOne (.inr 0))
          (tupleLe (fun i : Fin k => .inl (some (.inr i))) (fun i => .inr i.succ)))
      (and (not (isZero (.inr 0)))
        (and (not (isOne (.inr 0)))
          (ex (and (isSucc (some (.inl none)) none)
            (le (some (.inr 0)) none))))))

/-- Body formula for the odd-universe `(k + 1)`-tuple majority quantifier in `countGt`. -/
private noncomputable def countGtOddBody (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) :
    FOMFormula L (Option (α ⊕ Fin k) ⊕ Fin (k + 1)) :=
  or (and (isZero (.inr 0))
        (φ.relabel (Sum.elim (fun a => .inl (some (.inl a))) (fun i => .inr i.succ))))
    (or (and (isOne (.inr 0))
          (tupleLe (fun i : Fin k => .inl (some (.inr i))) (fun i => .inr i.succ)))
      (or (and (not (isZero (.inr 0)))
            (and (not (isOne (.inr 0)))
              (le (.inr 0) (.inl none))))
        (and (isMax (.inr 0))
          (tupleLt (fun i : Fin k => .inr i.succ) (fun _ => .inl none)))))

/-- Helper for `countGt` on universes of size `n ≥ 2`: uses a `(k + 1)`-tuple majority quantifier
with exact parity padding (works for both even and odd `n ≥ 2`). -/
private noncomputable def countGtGeTwo (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) :
    FOMFormula L (α ⊕ Fin k) :=
  let evenBranch : FOMFormula L (α ⊕ Fin k) :=
    ex (and (ex (and (isMax none)
          (ex (and (addEqFOM (some (some none)) (some (some none)) none)
            (isSucc none (some none))))))
      (maj (k + 1) (countGtEvenBody k φ)))
  let oddBranch : FOMFormula L (α ⊕ Fin k) :=
    ex (and (ex (and (isMax none)
          (addEqFOM (some none) (some none) none)))
      (maj (k + 1) (countGtOddBody k φ)))
  or evenBranch oddBranch

/-- `countGt k φ`: holds of `(v, r)` iff strictly more than `lexRank r` tuples `z : Fin k → Fin n`
satisfy `φ(v, z)`. Works for ALL `n ≥ 1` and ALL `k ≥ 0`. -/
noncomputable def countGt (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) : FOMFormula L (α ⊕ Fin k) :=
  or (and isSingleton (exs k (φ.relabel (Sum.map Sum.inl id))))
    (and (not isSingleton) (countGtGeTwo k φ))

/-- Helper arithmetic for `lexRank` of the constant tuple `fun _ => m` when `n = 2 * m + 1`. -/
private theorem two_mul_lexRank_const_add_one {n k m : ℕ} (hn : n = 2 * m + 1)
    (hm : m < n) :
    2 * lexRank (fun _ : Fin k => (⟨m, hm⟩ : Fin n)) + 1 = n ^ k := by
  have hgeom : (2 * m) * (∑ i : Fin k, n ^ i.val) + 1 = n ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last, mul_add, pow_succ]
        simp only [Fin.val_castSucc]
        have : 2 * m * n ^ k + n ^ k = n ^ k * n := by rw [hn]; ring
        linarith
  rw [lexRank_apply]
  have hsum :
      ∑ i : Fin k, m * n ^ i.rev.val = m * ∑ i : Fin k, n ^ i.val := by
    rw [Finset.mul_sum]
    simpa only [Fin.revPerm_apply, Fin.rev_rev] using
      (Equiv.sum_comp Fin.revPerm (fun i : Fin k => m * n ^ i.val))
  rw [hsum]
  linarith

/-- Helper: counting pairs `(a, z)` by summing fibers over `a : Fin n`. -/
private theorem card_filter_fin_succ {n k : ℕ} (P : (Fin (k + 1) → Fin n) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : Fin n, (Finset.univ.filter fun z : Fin k → Fin n => P (Fin.cons a z)).card := by
  let e : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨a, z⟩ => by ext <;> simp
      right_inv := fun x => Fin.cons_self_tail x }
  have hcard : (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : Fin n × (Fin k → Fin n) => P (Fin.cons p.1 p.2)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact (Fintype.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)).symm
  rw [hcard]
  have hprod :
      (Finset.univ.filter fun p : Fin n × (Fin k → Fin n) => P (Fin.cons p.1 p.2)) =
        Finset.univ.biUnion (fun a : Fin n =>
          (Finset.univ.filter fun z : Fin k → Fin n => P (Fin.cons a z)).map
            ⟨fun z => (a, z), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun h => ⟨a, z, h, rfl⟩, by
      rintro ⟨a', z', h, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h⟩
  rw [hprod, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => Finset.card_map _
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h⟩ := hp2
    exact hab (Prod.mk.inj h).1.symm

/-- Number of `k`-tuples with `lexRank z ≥ R` is `n ^ k - R`. -/
private theorem card_filter_lexRank_ge {n k : ℕ} (r : Fin k → Fin n) :
    (Finset.univ.filter fun z : Fin k → Fin n => lexRank r ≤ lexRank z).card =
      n ^ k - lexRank r := by
  have h1 :
      (Finset.univ.filter fun z : Fin k → Fin n => lexRank r ≤ lexRank z).card =
        (Finset.univ.filter fun i : Fin (n ^ k) => lexRank r ≤ i.val).card := by
    refine Finset.card_bij (fun z _ => lexEquiv z) (fun z hz => ?_)
      (fun _ _ _ _ h => lexEquiv.injective h) (fun i hi => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨lexEquiv.symm i, ?_, lexEquiv.apply_symm_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change lexRank r ≤ (lexEquiv (lexEquiv.symm i)).val
      rwa [lexEquiv.apply_symm_apply]
  rw [h1]
  have h2 :
      (Finset.univ.filter fun i : Fin (n ^ k) => lexRank r ≤ i.val).card +
        (Finset.univ.filter fun i : Fin (n ^ k) => i.val < lexRank r).card = n ^ k := by
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n ^ k)))) (p := fun i : Fin (n ^ k) => lexRank r ≤ i.val)
    simpa only [not_le, Finset.card_univ, Fintype.card_fin] using hcomp
  have h3 :
      (Finset.univ.filter fun i : Fin (n ^ k) => i.val < lexRank r).card = lexRank r := by
    have hr : lexRank r < n ^ k := lexRank_lt r
    refine (Finset.card_bij (fun (i : Fin (n ^ k)) _ => i.val)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) hr⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩)).trans (Finset.card_range _)
  omega

/-- Number of `k`-tuples with `lexRank z < R` is `R`. -/
private theorem card_filter_lexRank_lt {n k : ℕ} (r : Fin k → Fin n) :
    (Finset.univ.filter fun z : Fin k → Fin n => lexRank z < lexRank r).card = lexRank r := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k → Fin n)))
    (p := fun z => lexRank r ≤ lexRank z)
  simp only [not_le, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const] at hcomp
  rw [card_filter_lexRank_ge] at hcomp
  have := lexRank_lt r
  omega

omit [L.IsRelational] in
/-- Exact fiber sum for `countGtEvenBody` when `n = m + m` (`m ≥ 1`). -/
private theorem card_countGtEvenBody {n m k : ℕ} (hn : 0 < n) (hm : n = m + m) (_hm1 : 1 ≤ m)
    [L.Structure (Fin n)] (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) (r : Fin k → Fin n)
    (mf : Fin n) (hmf : mf.val = m - 1) :
    letI := Classical.decPred fun x : Fin (k + 1) → Fin n =>
      (countGtEvenBody k φ).Realize (Sum.elim (Option.elim · mf (Sum.elim v r)) x)
    letI := Classical.decPred fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)
    (Finset.univ.filter fun x : Fin (k + 1) → Fin n =>
      (countGtEvenBody k φ).Realize (Sum.elim (Option.elim · mf (Sum.elim v r)) x)).card =
      (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card +
        (n ^ k - lexRank r) + (m - 1) * n ^ k := by
  classical
  set c := (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card
  set T := n ^ k
  rw [card_filter_fin_succ]
  have hfiber : ∀ a : Fin n,
      (Finset.univ.filter fun z : Fin k → Fin n =>
        (countGtEvenBody k φ).Realize
          (Sum.elim (Option.elim · mf (Sum.elim v r)) (Fin.cons a z))).card =
      if a.val = 0 then c else if a.val = 1 then T - lexRank r else
        if a.val ≤ m then T else 0 := by
    intro a
    have hrel : ∀ z : Fin k → Fin n,
        (countGtEvenBody k φ).Realize
          (Sum.elim (Option.elim · mf (Sum.elim v r)) (Fin.cons a z)) ↔
        (a.val = 0 ∧ φ.Realize (Sum.elim v z)) ∨
        (a.val = 1 ∧ lexRank r ≤ lexRank z) ∨
        (a.val ≠ 0 ∧ a.val ≠ 1 ∧ a.val ≤ m) := by
      intro z
      simp only [countGtEvenBody, realize_or, realize_and, realize_not, realize_isZero,
        realize_isOne, realize_relabel, realize_tupleLe, realize_ex, realize_isSucc, realize_le,
        Sum.elim_inr, Sum.elim_inl, Fin.cons_zero, Fin.cons_succ, Option.elim_some,
        Option.elim_none, Fin.le_def]
      have hφ :
          (Sum.elim (Option.elim · mf (Sum.elim v r)) (Fin.cons a z) ∘
            Sum.elim (fun x => Sum.inl (some (Sum.inl x))) (fun i => Sum.inr i.succ)) =
          Sum.elim v z := by funext x; cases x <;> simp
      rw [hφ]
      refine or_congr_right (or_congr_right (and_congr_right fun _ =>
        and_congr_right fun _ => ?_))
      constructor
      · rintro ⟨w, hw1, hw2⟩; omega
      · intro ham
        exact ⟨⟨m, by omega⟩, by dsimp; omega, ham⟩
    simp_rw [hrel]
    by_cases ha0 : a.val = 0
    · simp [ha0, c]
    · by_cases ha1 : a.val = 1
      · simp [ha1, card_filter_lexRank_ge, T]
      · by_cases ham : a.val ≤ m
        · simp [ha0, ha1, ham, T]
        · simp [ha0, ha1, ham]
  simp_rw [hfiber]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : Fin n => a.val = 0)]
  have h0 : (Finset.univ.filter fun a : Fin n => a.val = 0) = {⟨0, hn⟩} := by
    ext a; simp [Fin.ext_iff]
  rw [h0, Finset.sum_singleton]
  simp only [ite_true]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : Fin n => a.val = 1)]
  have h1s : ((Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
      fun a : Fin n => a.val = 1) = {⟨1, by omega⟩} := by
    ext a; simp [Fin.ext_iff]; omega
  rw [h1s, Finset.sum_singleton]
  simp only [Nat.one_ne_zero, ite_false, ite_true]
  have hrest :
      (∑ x ∈ (Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
          (fun a : Fin n => ¬a.val = 1),
        if x.val = 0 then c else if x.val = 1 then T - lexRank r else
          if x.val ≤ m then T else 0) = (m - 1) * T := by
    have hcongr :
        (∑ x ∈ (Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
            (fun a : Fin n => ¬a.val = 1),
          if x.val = 0 then c else if x.val = 1 then T - lexRank r else
            if x.val ≤ m then T else 0) =
        ∑ x ∈ (Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
            (fun a : Fin n => ¬a.val = 1),
          if x.val ≤ m then T else 0 :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx.1, hx.2]
    rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    refine (Finset.card_bij (fun (x : Fin n) _ => x.val - 2)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega))
      (fun x hx y hy hxy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.ext (by omega))
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine ⟨⟨j + 2, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)).trans (Finset.card_range _)
  rw [hrest]
  omega

omit [L.IsRelational] in
/-- Exact fiber sum for `countGtOddBody` when `n = 2 * m + 1` (`m ≥ 1`). -/
private theorem card_countGtOddBody {n m k : ℕ} (hn : 0 < n) (hm : n = 2 * m + 1) (hm1 : 1 ≤ m)
    [L.Structure (Fin n)] (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) (r : Fin k → Fin n)
    (mf : Fin n) (hmf : mf.val = m) :
    letI := Classical.decPred fun x : Fin (k + 1) → Fin n =>
      (countGtOddBody k φ).Realize (Sum.elim (Option.elim · mf (Sum.elim v r)) x)
    letI := Classical.decPred fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)
    (Finset.univ.filter fun x : Fin (k + 1) → Fin n =>
      (countGtOddBody k φ).Realize (Sum.elim (Option.elim · mf (Sum.elim v r)) x)).card =
      (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card +
        (n ^ k - lexRank r) + (m - 1) * n ^ k + lexRank (fun _ : Fin k => mf) := by
  classical
  set c := (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card
  set T := n ^ k
  let zMid : Fin k → Fin n := fun _ => mf
  rw [card_filter_fin_succ]
  have hfiber : ∀ a : Fin n,
      (Finset.univ.filter fun z : Fin k → Fin n =>
        (countGtOddBody k φ).Realize
          (Sum.elim (Option.elim · mf (Sum.elim v r)) (Fin.cons a z))).card =
      if a.val = 0 then c else if a.val = 1 then T - lexRank r else
        if a.val ≤ m then T else if a.val = n - 1 then lexRank zMid else 0 := by
    intro a
    have hrel : ∀ z : Fin k → Fin n,
        (countGtOddBody k φ).Realize
          (Sum.elim (Option.elim · mf (Sum.elim v r)) (Fin.cons a z)) ↔
        (a.val = 0 ∧ φ.Realize (Sum.elim v z)) ∨
        (a.val = 1 ∧ lexRank r ≤ lexRank z) ∨
        (a.val ≠ 0 ∧ a.val ≠ 1 ∧ a.val ≤ m) ∨
        (a.val = n - 1 ∧ lexRank z < lexRank zMid) := by
      intro z
      simp only [countGtOddBody, realize_or, realize_and, realize_not, realize_isZero,
        realize_isOne, realize_isMax, realize_relabel, realize_tupleLe, realize_tupleLt,
        realize_le, Sum.elim_inr, Sum.elim_inl, Fin.cons_zero, Fin.cons_succ, Option.elim_some,
        Option.elim_none, Fin.le_def, hmf]
      have hφ :
          (Sum.elim (Option.elim · mf (Sum.elim v r)) (Fin.cons a z) ∘
            Sum.elim (fun x => Sum.inl (some (Sum.inl x))) (fun i => Sum.inr i.succ)) =
          Sum.elim v z := by funext x; cases x <;> simp
      rw [hφ]
    simp_rw [hrel]
    have hne0 : (0 : ℕ) ≠ n - 1 := by omega
    have hne1 : (1 : ℕ) ≠ n - 1 := by omega
    have hmax0 : n - 1 ≠ 0 := by omega
    have hmax1 : n - 1 ≠ 1 := by omega
    have hmaxm : ¬ n - 1 ≤ m := by omega
    by_cases ha0 : a.val = 0
    · simp [ha0, hne0, c]
    · by_cases ha1 : a.val = 1
      · simp [ha1, hne1, card_filter_lexRank_ge, T]
      · by_cases ham : a.val ≤ m
        · have hne : a.val ≠ n - 1 := by omega
          simp [ha0, ha1, ham, hne, T]
        · by_cases hamax : a.val = n - 1
          · simp [hamax, hmax0, hmax1, hmaxm, card_filter_lexRank_lt]
          · simp [ha0, ha1, ham, hamax]
  simp_rw [hfiber]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : Fin n => a.val = 0)]
  have h0 : (Finset.univ.filter fun a : Fin n => a.val = 0) = {⟨0, hn⟩} := by
    ext a; simp [Fin.ext_iff]
  rw [h0, Finset.sum_singleton]
  simp only [ite_true]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : Fin n => a.val = 1)]
  have h1s : ((Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
      fun a : Fin n => a.val = 1) = {⟨1, by omega⟩} := by
    ext a; simp [Fin.ext_iff]; omega
  rw [h1s, Finset.sum_singleton]
  simp only [Nat.one_ne_zero, ite_false, ite_true]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : Fin n => a.val = n - 1)]
  have hms : (((Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
      fun a : Fin n => ¬a.val = 1).filter fun a : Fin n => a.val = n - 1) =
      {⟨n - 1, by omega⟩} := by
    ext a; simp [Fin.ext_iff]; omega
  rw [hms, Finset.sum_singleton]
  have hmax0 : n - 1 ≠ 0 := by omega
  have hmax1 : n - 1 ≠ 1 := by omega
  have hmaxm : ¬ n - 1 ≤ m := by omega
  simp only [hmax0, hmax1, hmaxm, ite_false, ite_true]
  have hrest :
      (∑ x ∈ ((Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
          fun a : Fin n => ¬a.val = 1).filter (fun a : Fin n => ¬a.val = n - 1),
        if x.val = 0 then c else if x.val = 1 then T - lexRank r else
          if x.val ≤ m then T else if x.val = n - 1 then lexRank zMid else 0) =
      (m - 1) * T := by
    have hcongr :
        (∑ x ∈ ((Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
            fun a : Fin n => ¬a.val = 1).filter (fun a : Fin n => ¬a.val = n - 1),
          if x.val = 0 then c else if x.val = 1 then T - lexRank r else
            if x.val ≤ m then T else if x.val = n - 1 then lexRank zMid else 0) =
        ∑ x ∈ ((Finset.univ.filter fun a : Fin n => ¬a.val = 0).filter
            fun a : Fin n => ¬a.val = 1).filter (fun a : Fin n => ¬a.val = n - 1),
          if x.val ≤ m then T else 0 :=
      Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx.1.1, hx.1.2, hx.2]
    rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    refine (Finset.card_bij (fun (x : Fin n) _ => x.val - 2)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega))
      (fun x hx y hy hxy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.ext (by omega))
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine ⟨⟨j + 2, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)).trans (Finset.card_range _)
  rw [hrest]
  dsimp only [zMid]
  omega

/-- Exact semantics of `countGt k φ`: holds of `(v, r)` iff strictly more than `lexRank r` tuples
satisfy `φ(v, ·)`. -/
theorem realize_countGt {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (k : ℕ)
    (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) (r : Fin k → Fin n) :
    (countGt k φ).Realize (Sum.elim v r) ↔
      letI := Classical.decPred fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)
      lexRank r < (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card := by
  classical
  unfold countGt
  simp only [realize_or, realize_and, realize_not, realize_isSingleton hn]
  by_cases h1 : n = 1
  · subst h1
    simp only [true_and, not_true_eq_false, false_and, or_false, realize_exs, realize_relabel]
    have hr0 : lexRank r = 0 := Nat.lt_one_iff.mp (by simpa using lexRank_lt r)
    rw [hr0]
    simp only [Nat.pos_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_forall, not_not]
    exact exists_congr fun z => by
      have : Sum.elim (Sum.elim v r) z ∘ Sum.map Sum.inl id = Sum.elim v z := by
        funext x; cases x <;> rfl
      rw [this]
  · have hn2 : 2 ≤ n := by omega
    simp only [h1, false_and, not_false_eq_true, true_and, false_or]
    set c := (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card
    set T := n ^ k
    have hRlt : lexRank r < T := lexRank_lt r
    unfold countGtGeTwo
    simp only [realize_or]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hodd_false :
          ¬ (ex (and (ex (and (isMax none) (addEqFOM (L := L) (some none) (some none) none)))
              (maj (k + 1) (countGtOddBody k φ)))).Realize (Sum.elim v r) := by
        simp only [realize_ex, realize_and, realize_isMax, realize_addEqFOM hn,
          Option.elim_none, Option.elim_some]
        rintro ⟨x, ⟨y, hy, hadd⟩, -⟩
        omega
      rw [or_iff_left hodd_false]
      simp only [realize_ex, realize_and, realize_isMax, realize_addEqFOM hn, realize_isSucc,
        Option.elim_none, Option.elim_some]
      have hmul : m * T = (m - 1) * T + T := by
        cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
      have hN : n ^ (k + 1) = 2 * ((m - 1) * T + T) := by
        calc n ^ (k + 1) = n * T := pow_succ' n k
          _ = 2 * (m * T) := by rw [hm]; ring
          _ = 2 * ((m - 1) * T + T) := by rw [hmul]
      constructor
      · rintro ⟨m', ⟨y, hy, s, hadd, hsucc⟩, hmaj⟩
        rw [realize_maj, card_countGtEvenBody hn hm hm1 φ v r m' (by omega), hN] at hmaj
        change 2 * ((m - 1) * T + T) < 2 * (c + (T - lexRank r) + (m - 1) * T) at hmaj
        omega
      · intro hlt
        refine ⟨⟨m - 1, by omega⟩,
          ⟨⟨n - 1, by omega⟩, rfl, ⟨2 * (m - 1), by omega⟩, by dsimp; omega, by dsimp; omega⟩, ?_⟩
        rw [realize_maj, card_countGtEvenBody hn hm hm1 φ v r ⟨m - 1, by omega⟩ rfl, hN]
        change 2 * ((m - 1) * T + T) < 2 * (c + (T - lexRank r) + (m - 1) * T)
        omega
    · have hm1 : 1 ≤ m := by omega
      have heven_false :
          ¬ (ex (and (ex (and (isMax none)
              (ex (and (addEqFOM (L := L) (some (some none)) (some (some none)) none)
                (isSucc none (some none))))))
            (maj (k + 1) (countGtEvenBody k φ)))).Realize (Sum.elim v r) := by
        simp only [realize_ex, realize_and, realize_isMax, realize_addEqFOM hn, realize_isSucc,
          Option.elim_none, Option.elim_some]
        rintro ⟨x, ⟨y, hy, s, hadd, hsucc⟩, -⟩
        omega
      rw [or_iff_right heven_false]
      simp only [realize_ex, realize_and, realize_isMax, realize_addEqFOM hn,
        Option.elim_none, Option.elim_some]
      have hmid_lt : m < n := by omega
      have hmid_rank : 2 * lexRank (fun _ : Fin k => (⟨m, hmid_lt⟩ : Fin n)) + 1 = T :=
        two_mul_lexRank_const_add_one hm hmid_lt
      have hmul : m * T = (m - 1) * T + T := by
        cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
      have hN : n ^ (k + 1) = 2 * ((m - 1) * T + T) + T := by
        calc n ^ (k + 1) = n * T := pow_succ' n k
          _ = 2 * (m * T) + T := by rw [hm]; ring
          _ = 2 * ((m - 1) * T + T) + T := by rw [hmul]
      constructor
      · rintro ⟨mf, ⟨y, hy, hadd⟩, hmaj⟩
        have hmf : mf = ⟨m, hmid_lt⟩ := Fin.ext (by dsimp; omega)
        subst hmf
        rw [realize_maj, card_countGtOddBody hn hm hm1 φ v r ⟨m, hmid_lt⟩ rfl, hN] at hmaj
        change 2 * ((m - 1) * T + T) + T <
          2 * (c + (T - lexRank r) + (m - 1) * T +
            lexRank (fun _ : Fin k => (⟨m, hmid_lt⟩ : Fin n))) at hmaj
        omega
      · intro hlt
        refine ⟨⟨m, hmid_lt⟩, ⟨⟨n - 1, by omega⟩, rfl, by dsimp; omega⟩, ?_⟩
        rw [realize_maj, card_countGtOddBody hn hm hm1 φ v r ⟨m, hmid_lt⟩ rfl, hN]
        change 2 * ((m - 1) * T + T) + T <
          2 * (c + (T - lexRank r) + (m - 1) * T +
            lexRank (fun _ : Fin k => (⟨m, hmid_lt⟩ : Fin n)))
        omega

/-- `countGe k φ`: holds of `(v, r)` iff at least `lexRank r` tuples satisfy `φ(v, ·)`. -/
noncomputable def countGe (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) : FOMFormula L (α ⊕ Fin k) :=
  or (iAnd fun i : Fin k => isZero (.inr i))
    (exs k (and (and (tupleLt (fun i : Fin k => .inr i) (fun i => .inl (.inr i)))
        (alls k (imp (tupleLt (fun i : Fin k => .inl (.inr i)) (fun i => .inr i))
          (tupleLe (fun i : Fin k => .inl (.inl (.inr i))) (fun i => .inr i)))))
      ((countGt k φ).relabel (Sum.elim (fun a => .inl (.inl a)) (fun i => .inr i)))))

/-- Exact `k`-tuple count `countEq k φ`: holds of `(v, r)` iff
`|{z : Fin k → Fin n | φ(v, z)}| = lexRank r`. -/
noncomputable def countEq (k : ℕ) (φ : FOMFormula L (α ⊕ Fin k)) : FOMFormula L (α ⊕ Fin k) :=
  and (countGe k φ) (not (countGt k φ))

/-- Exact `1`-variable count `countEq1 φ`: holds of `(v, c)` iff
`|{z : Fin n | φ(v, z)}| = (v c).val`. -/
noncomputable def countEq1 (φ : FOMFormula L (Option α)) (c : α) : FOMFormula L α :=
  (countEq 1 (φ.relabel (Option.elim · (Sum.inr (0 : Fin 1)) Sum.inl))).relabel
    (Sum.elim id (fun _ : Fin 1 => c))

theorem realize_countGe {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (k : ℕ)
    (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) (r : Fin k → Fin n) :
    (countGe k φ).Realize (Sum.elim v r) ↔
      letI := Classical.decPred fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)
      lexRank r ≤ (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card := by
  classical
  unfold countGe
  simp only [realize_or, realize_iAnd, realize_isZero, Sum.elim_inr, Sum.elim_inl, realize_exs,
    realize_and, realize_relabel, realize_tupleLt, realize_alls, realize_imp, realize_tupleLe]
  set c := (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card
  have hzero : (∀ i : Fin k, (r i).val = 0) ↔ lexRank r = 0 := by
    constructor
    · intro h
      have : r = fun _ => ⟨0, hn⟩ := funext fun i => Fin.ext (h i)
      rw [this, lexRank_apply]
      simp
    · intro h i
      rw [lexRank_apply] at h
      have hterm := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
      have hpow : n ^ i.rev.val ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt hn)
      exact (Nat.mul_eq_zero.mp hterm).resolve_right hpow
  rw [hzero]
  constructor
  · rintro (hr0 | ⟨r', ⟨hlt, hpred⟩, hgt⟩)
    · omega
    · have hgt' : lexRank r' < c := by
        have hcomp : Sum.elim (Sum.elim v r) r' ∘
            Sum.elim (fun a => Sum.inl (Sum.inl a)) Sum.inr = Sum.elim v r' := by
          funext x; cases x <;> rfl
        rw [hcomp, realize_countGt hn] at hgt
        exact hgt
      change lexRank r' < lexRank r at hlt
      have hpred' : lexRank r' + 1 = lexRank r := by
        have hle : lexRank r' + 1 ≤ lexRank r := hlt
        have hlt_pow : lexRank r' + 1 < n ^ k := lt_of_le_of_lt hle (lexRank_lt r)
        let s := lexEquiv.symm ⟨lexRank r' + 1, hlt_pow⟩
        have hs : lexRank s = lexRank r' + 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        have hle2 : lexRank r ≤ lexRank s := hpred s (by change lexRank r' < lexRank s; omega)
        omega
      omega
  · intro hle
    by_cases hr0 : lexRank r = 0
    · exact Or.inl hr0
    · right
      have hlt_pow : lexRank r - 1 < n ^ k := lt_of_le_of_lt (Nat.sub_le _ _) (lexRank_lt r)
      let r' := lexEquiv.symm ⟨lexRank r - 1, hlt_pow⟩
      have hr' : lexRank r' = lexRank r - 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
      refine ⟨r', ⟨by change lexRank r' < lexRank r; omega,
        fun s hs => by change lexRank r' < lexRank s at hs; change lexRank r ≤ lexRank s; omega⟩,
        ?_⟩
      have hcomp : Sum.elim (Sum.elim v r) r' ∘
          Sum.elim (fun a => Sum.inl (Sum.inl a)) Sum.inr = Sum.elim v r' := by
        funext x; cases x <;> rfl
      rw [hcomp, realize_countGt hn]
      omega

theorem realize_countEq {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)] (k : ℕ)
    (φ : FOMFormula L (α ⊕ Fin k)) (v : α → Fin n) (r : Fin k → Fin n) :
    (countEq k φ).Realize (Sum.elim v r) ↔
      letI := Classical.decPred fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)
      (Finset.univ.filter fun z : Fin k → Fin n => φ.Realize (Sum.elim v z)).card = lexRank r := by
  classical
  simp only [countEq, realize_and, realize_not, realize_countGe hn, realize_countGt hn]
  omega

theorem realize_countEq1 {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    (φ : FOMFormula L (Option α)) (c : α) (v : α → Fin n) :
    (countEq1 φ c).Realize v ↔
      letI := Classical.decPred fun z : Fin n => φ.Realize (Option.elim · z v)
      (Finset.univ.filter fun z : Fin n => φ.Realize (Option.elim · z v)).card = (v c).val := by
  classical
  unfold countEq1
  rw [realize_relabel]
  have hsub : v ∘ Sum.elim id (fun _ : Fin 1 => c) = Sum.elim v (fun _ : Fin 1 => v c) := by
    funext x; cases x <;> rfl
  rw [hsub, realize_countEq hn]
  have hr : lexRank (fun _ : Fin 1 => v c) = (v c).val := by
    simp [lexRank_apply]
  rw [hr]
  have hcard :
      (Finset.univ.filter fun z : Fin 1 → Fin n =>
        FOMFormula.Realize (φ.relabel (Option.elim · (Sum.inr (0 : Fin 1)) Sum.inl))
          (Sum.elim v z)).card =
      (Finset.univ.filter fun z : Fin n => φ.Realize (Option.elim · z v)).card := by
    refine Finset.card_bij (fun z _ => z 0) (fun z hz => ?_)
      (fun z₁ _ z₂ _ h => funext fun i => Subsingleton.elim i (0 : Fin 1) ▸ h)
      (fun z hz => ⟨fun _ => z, ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, realize_relabel] at hz ⊢
      have hcomp : Sum.elim v z ∘ (fun o => Option.elim o (Sum.inr (0 : Fin 1)) Sum.inl) =
          fun o => Option.elim o (z 0) v := by
        funext o; cases o <;> rfl
      rwa [hcomp] at hz
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, realize_relabel] at hz ⊢
      have hcomp : Sum.elim v (fun _ : Fin 1 => z) ∘
          (fun o => Option.elim o (Sum.inr (0 : Fin 1)) Sum.inl) =
          fun o => Option.elim o z v := by
        funext o; cases o <;> rfl
      rwa [hcomp]
  rw [hcard]

end ExactCounting

end FOMFormula

end CslibFrontier.Logics.FirstOrder.Operator.Majority
