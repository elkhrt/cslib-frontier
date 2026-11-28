module

public import CslibFrontier.Computability.Circuit.Boolean.ConstDepthReduction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Logic Over Words and `AC0` Compilation

First-order logic over finite words (`WordFOFormula`) with letter predicates, 1-indexed
addition (`FO[+]`), strict linear order (`FO[<]`), modular predicates (`MOD`), arbitrary
numerical predicates (`FO[arb]`), and an optional binary matching predicate (`FO_match[+]`).

## Main results

* Derived `FO[+]` arithmetic macros (`ltOfAdd`, `eqOfAdd`, `leOfAdd`, `firstOfAdd`,
  `lastOfAdd`, `succOfAdd`, `add0`, `addConst0`, `const0`, `mulAdd0`, `modOfAdd`, `lenEq`).
* `WordFOFormula.substMatch` and `WordFOFormula.inFOPlus_of_withMatch`: substituting an
  `FO[+]` binary formula for the matching predicate.
* `WordFOFormula.inAC0_of_isFOArb` and `WordFOFormula.InFOPlus.inAC0`: every sentence in
  `FO[arb]` (and in particular `FO[+]`) defines a language in `InAC0 E` for every alphabet
  encoding `E`.
-/

public section

namespace CslibFrontier.Logics.FirstOrder
open CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Syntax and semantics of `WordFOFormula` -/

/-- First-order formulas over finite words `w : List α` with `m` free position variables
(0-indexed in `Fin w.length`, corresponding 1-to-1 to 1-indexed positions `i + 1 ∈ [1, |w|]`). -/
inductive WordFOFormula (α : Type*) : ℕ → Type _
  /-- Letter predicate: position `x` carries letter `a`. -/
  | letter {m : ℕ} (a : α) (x : Fin m) : WordFOFormula α m
  /-- Strict linear order: `x < y`. -/
  | lt {m : ℕ} (x y : Fin m) : WordFOFormula α m
  /-- 1-indexed addition: `(v x + 1) + (v y + 1) = v z + 1`, i.e., `v x + v y + 1 = v z`. -/
  | add {m : ℕ} (x y z : Fin m) : WordFOFormula α m
  /-- Modular predicate: `v x % d = r`. -/
  | modPred {m : ℕ} (d r : ℕ) (x : Fin m) : WordFOFormula α m
  /-- Binary matching predicate `match(x, y)` (for $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$). -/
  | matchRel {m : ℕ} (x y : Fin m) : WordFOFormula α m
  /-- Arbitrary numerical predicate of arity `k` on 1-indexed positions. -/
  | numPred {m k : ℕ} (P : (Fin k → ℕ) → Prop) (xs : Fin k → Fin m) : WordFOFormula α m
  /-- Logical falsehood `⊥`. -/
  | falsum {m : ℕ} : WordFOFormula α m
  /-- Logical implication `φ → ψ`. -/
  | imp {m : ℕ} (φ ψ : WordFOFormula α m) : WordFOFormula α m
  /-- Existential quantification over positions `∃ x, φ`. -/
  | ex {m : ℕ} (φ : WordFOFormula α (m + 1)) : WordFOFormula α m

namespace WordFOFormula

/-- Satisfaction of `φ : WordFOFormula α m` on a word `w : Fin ℓ → α`, a binary relation
`M : Fin ℓ → Fin ℓ → Prop` interpreting `matchRel`, and an assignment `v : Fin m → Fin ℓ`. -/
@[expose] def Realize {α : Type*} {ℓ : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop) :
    {m : ℕ} → WordFOFormula α m → (Fin m → Fin ℓ) → Prop
  | _, .letter a x, v => w (v x) = a
  | _, .lt x y, v => (v x).val < (v y).val
  | _, .add x y z, v => (v x).val + (v y).val + 1 = (v z).val
  | _, .modPred d r x, v => (v x).val % d = r
  | _, .matchRel x y, v => M (v x) (v y)
  | _, .numPred P xs, v => P fun j => (v (xs j)).val + 1
  | _, .falsum, _ => False
  | _, .imp φ ψ, v => φ.Realize w M v → ψ.Realize w M v
  | _, .ex φ, v => ∃ i : Fin ℓ, φ.Realize w M (Fin.snoc v i)

/-- A formula lies in $\mathrm{FO}_\Sigma[+]$ if it uses only letter predicates, 1-indexed `+`,
and Boolean/first-order connectives. -/
@[expose] def IsFOPlus {α : Type*} : {m : ℕ} → WordFOFormula α m → Prop
  | _, .letter _ _ => True
  | _, .add _ _ _ => True
  | _, .falsum => True
  | _, .imp φ ψ => φ.IsFOPlus ∧ ψ.IsFOPlus
  | _, .ex φ => φ.IsFOPlus
  | _, _ => False

/-- A formula lies in $\mathrm{FO}_{\Sigma, \mathrm{match}}[+]$ if it uses only letter predicates,
1-indexed `+`, `matchRel`, and Boolean/first-order connectives. -/
@[expose] def IsFOWithMatchPlus {α : Type*} : {m : ℕ} → WordFOFormula α m → Prop
  | _, .letter _ _ => True
  | _, .add _ _ _ => True
  | _, .matchRel _ _ => True
  | _, .falsum => True
  | _, .imp φ ψ => φ.IsFOWithMatchPlus ∧ ψ.IsFOWithMatchPlus
  | _, .ex φ => φ.IsFOWithMatchPlus
  | _, _ => False

/-- A formula lies in $\mathrm{FO}_\Sigma[\mathsf{arb}]$ if it does not use `matchRel`. -/
@[expose] def IsFOArb {α : Type*} : {m : ℕ} → WordFOFormula α m → Prop
  | _, .matchRel _ _ => False
  | _, .imp φ ψ => φ.IsFOArb ∧ ψ.IsFOArb
  | _, .ex φ => φ.IsFOArb
  | _, _ => True

theorem IsFOPlus.isFOWithMatchPlus {α : Type*} {m : ℕ} {φ : WordFOFormula α m}
    (h : φ.IsFOPlus) : φ.IsFOWithMatchPlus := by
  induction φ with
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => exact ih h
  | letter _ _ | add _ _ _ | falsum => trivial
  | lt _ _ | modPred _ _ _ | matchRel _ _ | numPred _ _ => exact False.elim h

theorem IsFOPlus.isFOArb {α : Type*} {m : ℕ} {φ : WordFOFormula α m}
    (h : φ.IsFOPlus) : φ.IsFOArb := by
  induction φ with
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => exact ih h
  | matchRel _ _ => exact False.elim h
  | _ => trivial

/-- For `IsFOArb` formulas, realization is independent of the matching relation `M`. -/
theorem realize_indep_match {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α}
    {M₁ M₂ : Fin ℓ → Fin ℓ → Prop} {φ : WordFOFormula α m} (h : φ.IsFOArb)
    (v : Fin m → Fin ℓ) :
    φ.Realize w M₁ v ↔ φ.Realize w M₂ v := by
  induction φ with
  | matchRel _ _ => exact False.elim h
  | imp _ _ ih1 ih2 => simp only [Realize, ih1 h.1, ih2 h.2]
  | ex _ ih =>
    simp only [Realize]
    exact exists_congr fun i => ih h (Fin.snoc v i)
  | _ => rfl

/-- The language defined by a sentence `φ : WordFOFormula α 0` (ignoring `matchRel`). -/
@[expose] def language {α : Type*} (φ : WordFOFormula α 0) : _root_.Language α :=
  ({ w : List α | φ.Realize (fun i : Fin w.length => w[i]) (fun _ _ => False) Fin.elim0 } :
    Set (List α))

/-- The language defined by a sentence `φ : WordFOFormula α 0` with a word-dependent matching
relation `M : (w : List α) → Fin w.length → Fin w.length → Prop`. -/
@[expose] def languageWithMatch {α : Type*}
    (M : (w : List α) → Fin w.length → Fin w.length → Prop)
    (φ : WordFOFormula α 0) : _root_.Language α :=
  ({ w : List α | φ.Realize (fun i : Fin w.length => w[i]) (M w) Fin.elim0 } : Set (List α))

/-- A language is in $\mathrm{FO}[+]$ if it is defined by an `IsFOPlus` sentence. -/
@[expose] def InFOPlus {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ φ : WordFOFormula α 0, φ.IsFOPlus ∧ φ.language = L

/-- A language is in $\mathrm{FO}[\mathsf{arb}]$ if it is defined by an `IsFOArb` sentence. -/
@[expose] def InFOArb {α : Type*} (L : _root_.Language α) : Prop :=
  ∃ φ : WordFOFormula α 0, φ.IsFOArb ∧ φ.language = L

/-! ### Variable renaming and derived connectives -/

/-- Rename free variables along `ρ : Fin m → Fin n`. -/
def rename {α : Type*} : {m n : ℕ} → (Fin m → Fin n) → WordFOFormula α m → WordFOFormula α n
  | _, _, ρ, .letter a x => .letter a (ρ x)
  | _, _, ρ, .lt x y => .lt (ρ x) (ρ y)
  | _, _, ρ, .add x y z => .add (ρ x) (ρ y) (ρ z)
  | _, _, ρ, .modPred d r x => .modPred d r (ρ x)
  | _, _, ρ, .matchRel x y => .matchRel (ρ x) (ρ y)
  | _, _, ρ, .numPred P xs => .numPred P (ρ ∘ xs)
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | _, _, ρ, .ex φ => .ex (φ.rename (Fin.snoc (Fin.castSucc ∘ ρ) (Fin.last _)))

theorem realize_rename {α : Type*} {ℓ m n : ℕ} (w : Fin ℓ → α) (M : Fin ℓ → Fin ℓ → Prop)
    (ρ : Fin m → Fin n) (φ : WordFOFormula α m) (v : Fin n → Fin ℓ) :
    (φ.rename ρ).Realize w M v ↔ φ.Realize w M (v ∘ ρ) := by
  induction φ generalizing n with
  | imp _ _ ih1 ih2 => simp only [rename, Realize, ih1, ih2]
  | ex φ ih =>
    simp only [rename, Realize]
    refine exists_congr fun i => ?_
    rw [ih]
    have hcomp : (Fin.snoc v i) ∘ (Fin.snoc (Fin.castSucc ∘ ρ) (Fin.last n)) =
        Fin.snoc (v ∘ ρ) i := by
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro j; simp [Function.comp_apply]
    rw [hcomp]
  | _ => rfl

theorem IsFOPlus.rename {α : Type*} {m n : ℕ} {φ : WordFOFormula α m} (h : φ.IsFOPlus)
    (ρ : Fin m → Fin n) : (φ.rename ρ).IsFOPlus := by
  induction φ generalizing n with
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1 ρ, ih2 h.2 ρ⟩
  | ex _ ih => exact ih h _
  | letter _ _ | add _ _ _ | falsum => trivial
  | lt _ _ | modPred _ _ _ | matchRel _ _ | numPred _ _ => exact False.elim h

theorem IsFOWithMatchPlus.rename {α : Type*} {m n : ℕ} {φ : WordFOFormula α m}
    (h : φ.IsFOWithMatchPlus) (ρ : Fin m → Fin n) : (φ.rename ρ).IsFOWithMatchPlus := by
  induction φ generalizing n with
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1 ρ, ih2 h.2 ρ⟩
  | ex _ ih => exact ih h _
  | letter _ _ | add _ _ _ | matchRel _ _ | falsum => trivial
  | lt _ _ | modPred _ _ _ | numPred _ _ => exact False.elim h

/-- Negation `¬ φ`. -/
def not {α : Type*} {m : ℕ} (φ : WordFOFormula α m) : WordFOFormula α m := .imp φ .falsum

/-- Truth `⊤`. -/
def top {α : Type*} {m : ℕ} : WordFOFormula α m := not .falsum

/-- Conjunction `φ ∧ ψ`. -/
def and {α : Type*} {m : ℕ} (φ ψ : WordFOFormula α m) : WordFOFormula α m :=
  not (.imp φ (not ψ))

/-- Disjunction `φ ∨ ψ`. -/
def or {α : Type*} {m : ℕ} (φ ψ : WordFOFormula α m) : WordFOFormula α m :=
  .imp (not φ) ψ

/-- Biconditional `φ ↔ ψ`. -/
def iff {α : Type*} {m : ℕ} (φ ψ : WordFOFormula α m) : WordFOFormula α m :=
  and (.imp φ ψ) (.imp ψ φ)

/-- Universal quantification `∀ x, φ`. -/
def all {α : Type*} {m : ℕ} (φ : WordFOFormula α (m + 1)) : WordFOFormula α m :=
  not (.ex (not φ))

/-- Finite disjunction over a list of formulas. -/
def listOr {α : Type*} {m : ℕ} : List (WordFOFormula α m) → WordFOFormula α m
  | [] => .falsum
  | φ :: φs => or φ (listOr φs)

/-- Finite conjunction over a list of formulas. -/
def listAnd {α : Type*} {m : ℕ} : List (WordFOFormula α m) → WordFOFormula α m
  | [] => top
  | φ :: φs => and φ (listAnd φs)

@[simp]
theorem realize_not {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (not φ).Realize w M v ↔ ¬ φ.Realize w M v := by rfl

@[simp]
theorem realize_top {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {v : Fin m → Fin ℓ} :
    (top : WordFOFormula α m).Realize w M v := by intro h; exact h

@[simp]
theorem realize_and {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ ψ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (and φ ψ).Realize w M v ↔ φ.Realize w M v ∧ ψ.Realize w M v := by
  simp only [and, Realize, not]; tauto

@[simp]
theorem realize_or {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ ψ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (or φ ψ).Realize w M v ↔ φ.Realize w M v ∨ ψ.Realize w M v := by
  simp only [or, Realize, not]; tauto

@[simp]
theorem realize_iff {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ ψ : WordFOFormula α m} {v : Fin m → Fin ℓ} :
    (iff φ ψ).Realize w M v ↔ (φ.Realize w M v ↔ ψ.Realize w M v) := by
  simp only [iff, realize_and, Realize]; tauto

@[simp]
theorem realize_all {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {φ : WordFOFormula α (m + 1)} {v : Fin m → Fin ℓ} :
    (all φ).Realize w M v ↔ ∀ i : Fin ℓ, φ.Realize w M (Fin.snoc v i) := by
  simp only [all, realize_not, Realize, not_exists, Classical.not_not]

theorem realize_listOr {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (l : List (WordFOFormula α m)) (v : Fin m → Fin ℓ) :
    (listOr l).Realize w M v ↔ ∃ φ ∈ l, φ.Realize w M v := by
  induction l with
  | nil => simp [listOr, Realize]
  | cons φ φs ih => simp [listOr, ih]

theorem realize_listAnd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (l : List (WordFOFormula α m)) (v : Fin m → Fin ℓ) :
    (listAnd l).Realize w M v ↔ ∀ φ ∈ l, φ.Realize w M v := by
  induction l with
  | nil => simp [listAnd]
  | cons φ φs ih => simp [listAnd, ih]

theorem isFOPlus_not {α : Type*} {m : ℕ} {φ : WordFOFormula α m} (h : φ.IsFOPlus) :
    (not φ).IsFOPlus := ⟨h, trivial⟩

theorem isFOPlus_top {α : Type*} {m : ℕ} : (top : WordFOFormula α m).IsFOPlus :=
  ⟨trivial, trivial⟩

theorem isFOPlus_and {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOPlus) (h2 : ψ.IsFOPlus) : (and φ ψ).IsFOPlus :=
  ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩

theorem isFOPlus_or {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOPlus) (h2 : ψ.IsFOPlus) : (or φ ψ).IsFOPlus :=
  ⟨⟨h1, trivial⟩, h2⟩

theorem isFOPlus_iff {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOPlus) (h2 : ψ.IsFOPlus) : (iff φ ψ).IsFOPlus :=
  isFOPlus_and ⟨h1, h2⟩ ⟨h2, h1⟩

theorem isFOPlus_all {α : Type*} {m : ℕ} {φ : WordFOFormula α (m + 1)} (h : φ.IsFOPlus) :
    (all φ).IsFOPlus := ⟨⟨h, trivial⟩, trivial⟩

theorem isFOPlus_listOr {α : Type*} {m : ℕ} {l : List (WordFOFormula α m)}
    (hl : ∀ φ ∈ l, φ.IsFOPlus) : (listOr l).IsFOPlus := by
  induction l with
  | nil => exact trivial
  | cons φ φs ih =>
    exact isFOPlus_or (hl φ List.mem_cons_self) (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem isFOPlus_listAnd {α : Type*} {m : ℕ} {l : List (WordFOFormula α m)}
    (hl : ∀ φ ∈ l, φ.IsFOPlus) : (listAnd l).IsFOPlus := by
  induction l with
  | nil => exact isFOPlus_top
  | cons φ φs ih =>
    exact isFOPlus_and (hl φ List.mem_cons_self) (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem isFOWithMatchPlus_not {α : Type*} {m : ℕ} {φ : WordFOFormula α m}
    (h : φ.IsFOWithMatchPlus) : (not φ).IsFOWithMatchPlus := ⟨h, trivial⟩

theorem isFOWithMatchPlus_top {α : Type*} {m : ℕ} :
    (top : WordFOFormula α m).IsFOWithMatchPlus := ⟨trivial, trivial⟩

theorem isFOWithMatchPlus_and {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOWithMatchPlus) (h2 : ψ.IsFOWithMatchPlus) : (and φ ψ).IsFOWithMatchPlus :=
  ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩

theorem isFOWithMatchPlus_or {α : Type*} {m : ℕ} {φ ψ : WordFOFormula α m}
    (h1 : φ.IsFOWithMatchPlus) (h2 : ψ.IsFOWithMatchPlus) : (or φ ψ).IsFOWithMatchPlus :=
  ⟨⟨h1, trivial⟩, h2⟩

theorem isFOWithMatchPlus_all {α : Type*} {m : ℕ} {φ : WordFOFormula α (m + 1)}
    (h : φ.IsFOWithMatchPlus) : (all φ).IsFOWithMatchPlus := ⟨⟨h, trivial⟩, trivial⟩

theorem isFOWithMatchPlus_listOr {α : Type*} {m : ℕ} {l : List (WordFOFormula α m)}
    (hl : ∀ φ ∈ l, φ.IsFOWithMatchPlus) : (listOr l).IsFOWithMatchPlus := by
  induction l with
  | nil => exact trivial
  | cons φ φs ih =>
    exact isFOWithMatchPlus_or (hl φ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem isFOWithMatchPlus_listAnd {α : Type*} {m : ℕ} {l : List (WordFOFormula α m)}
    (hl : ∀ φ ∈ l, φ.IsFOWithMatchPlus) : (listAnd l).IsFOWithMatchPlus := by
  induction l with
  | nil => exact isFOWithMatchPlus_top
  | cons φ φs ih =>
    exact isFOWithMatchPlus_and (hl φ List.mem_cons_self)
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

/-! ### Arithmetic macros in $\mathrm{FO}_\Sigma[+]$ -/

/-- `x < y` defined from 1-indexed `+`: `∃ d, add x d y`. -/
def ltOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : WordFOFormula α m :=
  .ex (.add x.castSucc (Fin.last m) y.castSucc)

theorem isFOPlus_ltOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : (ltOfAdd (α := α) x y).IsFOPlus :=
  trivial

@[simp]
theorem realize_ltOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y : Fin m} {v : Fin m → Fin ℓ} :
    (ltOfAdd (α := α) x y).Realize w M v ↔ (v x).val < (v y).val := by
  simp only [ltOfAdd, Realize, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨d, hd⟩; omega
  · intro hlt
    exact ⟨⟨(v y).val - (v x).val - 1, by omega⟩, by dsimp only; omega⟩

/-- `x = y` in `FO[+]`. -/
def eqOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : WordFOFormula α m :=
  and (not (ltOfAdd x y)) (not (ltOfAdd y x))

theorem isFOPlus_eqOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : (eqOfAdd (α := α) x y).IsFOPlus :=
  isFOPlus_and (isFOPlus_not (isFOPlus_ltOfAdd x y)) (isFOPlus_not (isFOPlus_ltOfAdd y x))

@[simp]
theorem realize_eqOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y : Fin m} {v : Fin m → Fin ℓ} :
    (eqOfAdd (α := α) x y).Realize w M v ↔ v x = v y := by
  simp only [eqOfAdd, realize_and, realize_not, realize_ltOfAdd, Fin.ext_iff]
  omega

/-- `x ≤ y` in `FO[+]`. -/
def leOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : WordFOFormula α m :=
  not (ltOfAdd y x)

theorem isFOPlus_leOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : (leOfAdd (α := α) x y).IsFOPlus :=
  isFOPlus_not (isFOPlus_ltOfAdd y x)

@[simp]
theorem realize_leOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y : Fin m} {v : Fin m → Fin ℓ} :
    (leOfAdd (α := α) x y).Realize w M v ↔ (v x).val ≤ (v y).val := by
  simp only [leOfAdd, realize_not, realize_ltOfAdd]; omega

/-- First position (`v x = 0`) in `FO[+]`. -/
def firstOfAdd {α : Type*} {m : ℕ} (x : Fin m) : WordFOFormula α m :=
  not (.ex (ltOfAdd (Fin.last m) x.castSucc))

theorem isFOPlus_firstOfAdd {α : Type*} {m : ℕ} (x : Fin m) :
    (firstOfAdd (α := α) x).IsFOPlus :=
  isFOPlus_not (isFOPlus_ltOfAdd _ _)

@[simp]
theorem realize_firstOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x : Fin m} {v : Fin m → Fin ℓ} :
    (firstOfAdd (α := α) x).Realize w M v ↔ (v x).val = 0 := by
  simp only [firstOfAdd, realize_not, Realize, realize_ltOfAdd, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    exact h ⟨⟨0, by omega⟩, by dsimp only; omega⟩
  · rintro h0 ⟨i, hi⟩; omega

/-- Last position (`v x + 1 = ℓ`) in `FO[+]`. -/
def lastOfAdd {α : Type*} {m : ℕ} (x : Fin m) : WordFOFormula α m :=
  not (.ex (ltOfAdd x.castSucc (Fin.last m)))

theorem isFOPlus_lastOfAdd {α : Type*} {m : ℕ} (x : Fin m) :
    (lastOfAdd (α := α) x).IsFOPlus :=
  isFOPlus_not (isFOPlus_ltOfAdd _ _)

@[simp]
theorem realize_lastOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x : Fin m} {v : Fin m → Fin ℓ} :
    (lastOfAdd (α := α) x).Realize w M v ↔ (v x).val + 1 = ℓ := by
  simp only [lastOfAdd, realize_not, Realize, realize_ltOfAdd, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    by_contra hne
    exact h ⟨⟨(v x).val + 1, by omega⟩, by dsimp only; omega⟩
  · rintro hlast ⟨i, hi⟩; omega

/-- Immediate successor (`v y = v x + 1`) in `FO[+]`. -/
def succOfAdd {α : Type*} {m : ℕ} (x y : Fin m) : WordFOFormula α m :=
  .ex (and (firstOfAdd (Fin.last m)) (.add x.castSucc (Fin.last m) y.castSucc))

theorem isFOPlus_succOfAdd {α : Type*} {m : ℕ} (x y : Fin m) :
    (succOfAdd (α := α) x y).IsFOPlus :=
  isFOPlus_and (isFOPlus_firstOfAdd _) trivial

@[simp]
theorem realize_succOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y : Fin m} {v : Fin m → Fin ℓ} :
    (succOfAdd (α := α) x y).Realize w M v ↔ (v y).val = (v x).val + 1 := by
  simp only [succOfAdd, Realize, realize_and, realize_firstOfAdd, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨i, hi0, hadd⟩; omega
  · intro h
    exact ⟨⟨0, by omega⟩, rfl, by dsimp only; omega⟩

/-- 0-indexed addition (`v x + v y = v z`) in `FO[+]`. -/
def add0 {α : Type*} {m : ℕ} (x y z : Fin m) : WordFOFormula α m :=
  or (and (firstOfAdd x) (eqOfAdd y z))
    (.ex (and (succOfAdd (Fin.last m) x.castSucc) (.add (Fin.last m) y.castSucc z.castSucc)))

theorem isFOPlus_add0 {α : Type*} {m : ℕ} (x y z : Fin m) :
    (add0 (α := α) x y z).IsFOPlus :=
  isFOPlus_or (isFOPlus_and (isFOPlus_firstOfAdd x) (isFOPlus_eqOfAdd y z))
    (isFOPlus_and (isFOPlus_succOfAdd _ _) trivial)

@[simp]
theorem realize_add0 {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {x y z : Fin m} {v : Fin m → Fin ℓ} :
    (add0 (α := α) x y z).Realize w M v ↔ (v x).val + (v y).val = (v z).val := by
  simp only [add0, realize_or, realize_and, realize_firstOfAdd, realize_eqOfAdd, Realize,
    realize_succOfAdd, Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff]
  constructor
  · rintro (⟨h0, heq⟩ | ⟨i, hsucc, hadd⟩) <;> omega
  · intro h
    by_cases hx0 : (v x).val = 0
    · exact .inl ⟨hx0, by omega⟩
    · refine .inr ⟨⟨(v x).val - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩

/-- Fixed shift (`v y = v x + c`) in `FO[+]`. -/
def addConst0 {α : Type*} {m : ℕ} : ℕ → Fin m → Fin m → WordFOFormula α m
  | 0, x, y => eqOfAdd x y
  | c + 1, x, y =>
    .ex (and (addConst0 c x.castSucc (Fin.last m)) (succOfAdd (Fin.last m) y.castSucc))

theorem isFOPlus_addConst0 {α : Type*} {m : ℕ} (c : ℕ) (x y : Fin m) :
    (addConst0 (α := α) c x y).IsFOPlus := by
  induction c generalizing m with
  | zero => exact isFOPlus_eqOfAdd x y
  | succ c ih => exact isFOPlus_and (ih _ _) (isFOPlus_succOfAdd _ _)

@[simp]
theorem realize_addConst0 {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (c : ℕ) {x y : Fin m} {v : Fin m → Fin ℓ} :
    (addConst0 (α := α) c x y).Realize w M v ↔ (v y).val = (v x).val + c := by
  induction c generalizing m with
  | zero => simp [addConst0, Fin.ext_iff, eq_comm]
  | succ c ih =>
    simp only [addConst0, Realize, realize_and, ih, realize_succOfAdd, Fin.snoc_last,
      Fin.snoc_castSucc]
    constructor
    · rintro ⟨i, hi, hsucc⟩; omega
    · intro h
      exact ⟨⟨(v x).val + c, by omega⟩, by dsimp only, by dsimp only; omega⟩

/-- Constant 0-indexed position (`v x = c`) in `FO[+]`. -/
def const0 {α : Type*} {m : ℕ} (c : ℕ) (x : Fin m) : WordFOFormula α m :=
  .ex (and (firstOfAdd (Fin.last m)) (addConst0 c (Fin.last m) x.castSucc))

theorem isFOPlus_const0 {α : Type*} {m : ℕ} (c : ℕ) (x : Fin m) :
    (const0 (α := α) c x).IsFOPlus :=
  isFOPlus_and (isFOPlus_firstOfAdd _) (isFOPlus_addConst0 c _ _)

@[simp]
theorem realize_const0 {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (c : ℕ) {x : Fin m} {v : Fin m → Fin ℓ} :
    (const0 (α := α) c x).Realize w M v ↔ (v x).val = c := by
  simp only [const0, Realize, realize_and, realize_firstOfAdd, realize_addConst0, Fin.snoc_last,
    Fin.snoc_castSucc]
  constructor
  · rintro ⟨i, hi0, h⟩; omega
  · intro h
    exact ⟨⟨0, by omega⟩, rfl, by dsimp only; omega⟩

/-- Linear multiplication + constant (`d * v q + r = v x`) in `FO[+]`. -/
def mulAdd0 {α : Type*} {m : ℕ} : ℕ → ℕ → Fin m → Fin m → WordFOFormula α m
  | 0, r, _, x => const0 r x
  | 1, r, q, x => addConst0 r q x
  | d + 2, r, q, x =>
    .ex (and (mulAdd0 (d + 1) r q.castSucc (Fin.last m)) (add0 q.castSucc (Fin.last m) x.castSucc))

theorem isFOPlus_mulAdd0 {α : Type*} {m : ℕ} (d r : ℕ) (q x : Fin m) :
    (mulAdd0 (α := α) d r q x).IsFOPlus := by
  induction d generalizing m with
  | zero => exact isFOPlus_const0 r x
  | succ d ih =>
    cases d with
    | zero => exact isFOPlus_addConst0 r q x
    | succ d => exact isFOPlus_and (ih _ _) (isFOPlus_add0 _ _ _)

@[simp]
theorem realize_mulAdd0 {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    (d r : ℕ) {q x : Fin m} {v : Fin m → Fin ℓ} :
    (mulAdd0 (α := α) d r q x).Realize w M v ↔ d * (v q).val + r = (v x).val := by
  induction d generalizing m with
  | zero => simp [mulAdd0, eq_comm]
  | succ d ih =>
    cases d with
    | zero => simp [mulAdd0, eq_comm]
    | succ d =>
      simp only [mulAdd0, Realize, realize_and, ih, realize_add0, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨i, hi, hadd⟩; linarith
      · intro h
        have hlt : (d + 1) * (v q).val + r < ℓ := by
          have : (d + 1) * (v q).val + r ≤ (d + 2) * (v q).val + r := by nlinarith
          linarith [(v x).isLt]
        refine ⟨⟨(d + 1) * (v q).val + r, hlt⟩, rfl, ?_⟩
        dsimp only; linarith

/-- Modular predicate `v x % d = r` (for `r < d`) expressed in `FO[+]`. -/
def modOfAdd {α : Type*} {m : ℕ} (d r : ℕ) (x : Fin m) : WordFOFormula α m :=
  .ex (mulAdd0 d r (Fin.last m) x.castSucc)

theorem isFOPlus_modOfAdd {α : Type*} {m : ℕ} (d r : ℕ) (x : Fin m) :
    (modOfAdd (α := α) d r x).IsFOPlus :=
  isFOPlus_mulAdd0 d r _ _

theorem realize_modOfAdd {α : Type*} {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {d r : ℕ} (hr : r < d) {x : Fin m} {v : Fin m → Fin ℓ} :
    (modOfAdd (α := α) d r x).Realize w M v ↔ (v x).val % d = r := by
  simp only [modOfAdd, Realize, realize_mulAdd0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · intro hmod
    have hq_lt : (v x).val / d < ℓ := lt_of_le_of_lt (Nat.div_le_self _ _) (v x).isLt
    refine ⟨⟨(v x).val / d, hq_lt⟩, ?_⟩
    dsimp only
    rw [← hmod]
    exact Nat.div_add_mod (v x).val d

/-- Exact word-length predicate `ℓ = k` as a closed `FO[+]` sentence. -/
def lenEq {α : Type*} : ℕ → WordFOFormula α 0
  | 0 => not (.ex top)
  | k + 1 => .ex (and (const0 k (Fin.last 0)) (lastOfAdd (Fin.last 0)))

theorem isFOPlus_lenEq {α : Type*} (k : ℕ) : (lenEq (α := α) k).IsFOPlus := by
  cases k with
  | zero => exact isFOPlus_not isFOPlus_top
  | succ k => exact isFOPlus_and (isFOPlus_const0 k _) (isFOPlus_lastOfAdd _)

@[simp]
theorem realize_lenEq {α : Type*} {ℓ : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop} (k : ℕ) :
    (lenEq (α := α) k).Realize w M Fin.elim0 ↔ ℓ = k := by
  cases k with
  | zero =>
    simp only [lenEq, realize_not, Realize, realize_top, exists_const_iff, and_true,
      not_nonempty_iff, Fin.isEmpty_iff]
  | succ k =>
    simp only [lenEq, Realize, realize_and, realize_const0, realize_lastOfAdd, Fin.snoc_last]
    constructor
    · rintro ⟨i, h1, h2⟩; omega
    · rintro rfl; exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl, rfl⟩

/-! ### Substituting an $\mathrm{FO}_\Sigma[+]$ formula for `matchRel` -/

/-- Substitute a 2-variable formula `μ` for every occurrence of `matchRel x y` in `φ`. -/
def substMatch {α : Type*} :
    {m : ℕ} → WordFOFormula α m → WordFOFormula α 2 → WordFOFormula α m
  | _, .letter a x, _ => .letter a x
  | _, .lt x y, _ => .lt x y
  | _, .add x y z, _ => .add x y z
  | _, .modPred d r x, _ => .modPred d r x
  | _, .matchRel x y, μ => μ.rename ![x, y]
  | _, .numPred P xs, _ => .numPred P xs
  | _, .falsum, _ => .falsum
  | _, .imp φ ψ, μ => .imp (φ.substMatch μ) (ψ.substMatch μ)
  | _, .ex φ, μ => .ex (φ.substMatch μ)

theorem IsFOWithMatchPlus.substMatch_isFOPlus {α : Type*} {μ : WordFOFormula α 2}
    (hμ : μ.IsFOPlus) {m : ℕ} {φ : WordFOFormula α m} (hφ : φ.IsFOWithMatchPlus) :
    (φ.substMatch μ).IsFOPlus := by
  induction φ with
  | matchRel x y => exact hμ.rename ![x, y]
  | imp _ _ ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩
  | ex _ ih => exact ih hφ
  | letter _ _ | add _ _ _ | falsum => trivial
  | lt _ _ | modPred _ _ _ | numPred _ _ => exact False.elim hφ

theorem realize_substMatch {α : Type*} {ℓ m : ℕ} (w : Fin ℓ → α) (μ : WordFOFormula α 2)
    (hμ : μ.IsFOArb) (M0 : Fin ℓ → Fin ℓ → Prop) (φ : WordFOFormula α m) (v : Fin m → Fin ℓ) :
    (φ.substMatch μ).Realize w M0 v ↔
      φ.Realize w (fun i j => μ.Realize w (fun _ _ => False) ![i, j]) v := by
  induction φ with
  | matchRel x y =>
    simp only [substMatch, realize_rename, Realize]
    rw [realize_indep_match hμ (M₂ := fun _ _ => False)]
    have hcomp : v ∘ ![x, y] = ![v x, v y] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp]
  | imp _ _ ih1 ih2 => simp only [substMatch, Realize, ih1, ih2]
  | ex _ ih =>
    simp only [substMatch, Realize]
    exact exists_congr fun i => ih (Fin.snoc v i)
  | _ => rfl

/-- If a sentence `φ ∈ FO_{Σ, match}[+]` defines `L` with a matching relation `M` that is itself
defined by a 2-variable `FO_Σ[+]` formula `μ`, then `L ∈ FO_Σ[+]`. -/
theorem inFOPlus_of_withMatch {α : Type*} {L : _root_.Language α}
    (M : (w : List α) → Fin w.length → Fin w.length → Prop)
    (μ : WordFOFormula α 2) (hμ : μ.IsFOPlus)
    (hM : ∀ (w : List α) (i j : Fin w.length),
      M w i j ↔ μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, j])
    (φ : WordFOFormula α 0) (hφ : φ.IsFOWithMatchPlus)
    (hL : φ.languageWithMatch M = L) : InFOPlus L := by
  refine ⟨φ.substMatch μ, hφ.substMatch_isFOPlus hμ, ?_⟩
  rw [← hL]
  apply Set.ext; intro w
  change (φ.substMatch μ).Realize (fun i : Fin w.length => w[i]) (fun _ _ => False) Fin.elim0 ↔
    φ.Realize (fun i : Fin w.length => w[i]) (M w) Fin.elim0
  rw [realize_substMatch _ μ hμ.isFOArb]
  have hMeq : (fun i j : Fin w.length =>
      μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, j]) = M w := by
    funext i j; exact propext (hM w i j).symm
  rw [hMeq]

/-! ### Compilation of $\mathrm{FO}_\Sigma[\mathsf{arb}]$ into $\mathsf{AC}^0$ -/

private def constUnboundedFormula {n : ℕ} (b : Bool) : Formula Unbounded.signature n :=
  if b then Formula.gate (Unbounded.Op.and 0) Fin.elim0
  else Formula.gate (Unbounded.Op.or 0) Fin.elim0

private theorem eval_constUnboundedFormula {n : ℕ} (b : Bool) (x : BitString n) :
    (constUnboundedFormula b).eval Unbounded.interpretation x = b := by
  cases b <;> simp [constUnboundedFormula, Unbounded.interpretation]

private theorem depth_constUnboundedFormula {n : ℕ} (b : Bool) :
    (constUnboundedFormula (n := n) b).depth = 1 := by
  cases b <;> simp [constUnboundedFormula]

private theorem size_constUnboundedFormula {n : ℕ} (b : Bool) :
    (constUnboundedFormula (n := n) b).size = 1 := by
  cases b <;> simp [constUnboundedFormula]

private def compileDepthBound {α : Type*} : {m : ℕ} → WordFOFormula α m → ℕ
  | _, .letter _ _ => 3
  | _, .imp φ ψ => max (compileDepthBound φ) (compileDepthBound ψ) + 2
  | _, .ex φ => compileDepthBound φ + 1
  | _, _ => 1

private def quantDepth {α : Type*} : {m : ℕ} → WordFOFormula α m → ℕ
  | _, .imp φ ψ => max (quantDepth φ) (quantDepth ψ)
  | _, .ex φ => quantDepth φ + 1
  | _, _ => 0

private def compileSizeConst {α : Type*} (k : ℕ) : {m : ℕ} → WordFOFormula α m → ℕ
  | _, .letter _ _ => 2 ^ k * (k + 1) + 1
  | _, .imp φ ψ => compileSizeConst k φ + compileSizeConst k ψ + 2
  | _, .ex φ => compileSizeConst k φ + 1
  | _, _ => 1

private noncomputable def compileFO {α : Type*} (E : AlphabetEncoding α) (ℓ : ℕ) :
    {m : ℕ} → WordFOFormula α m → (Fin m → Fin ℓ) → Formula Unbounded.signature (ℓ * E.width)
  | _, .letter a x, v =>
    let wires : Fin E.width → Fin (ℓ * E.width) := fun t =>
      ⟨(v x).val * E.width + t.val, by
        calc (v x).val * E.width + t.val < (v x).val * E.width + E.width :=
              Nat.add_lt_add_left t.isLt _
          _ = ((v x).val + 1) * E.width := by ring
          _ ≤ ℓ * E.width := Nat.mul_le_mul_right _ (v x).isLt⟩
    unboundedDNF (fun bs => decide (bs = E.encode a)) wires
  | _, .lt x y, v => constUnboundedFormula (decide ((v x).val < (v y).val))
  | _, .add x y z, v => constUnboundedFormula (decide ((v x).val + (v y).val + 1 = (v z).val))
  | _, .modPred d r x, v => constUnboundedFormula (decide ((v x).val % d = r))
  | _, .matchRel _ _, _ => constUnboundedFormula false
  | _, .numPred P xs, v =>
    constUnboundedFormula (by classical exact decide (P fun j => (v (xs j)).val + 1))
  | _, .falsum, _ => constUnboundedFormula false
  | _, .imp φ ψ, v =>
    Formula.gate (Unbounded.Op.or 2) ![
      Formula.gate Unbounded.Op.not ![compileFO E ℓ φ v],
      compileFO E ℓ ψ v]
  | _, .ex φ, v =>
    Formula.gate (Unbounded.Op.or ℓ) fun i : Fin ℓ => compileFO E ℓ φ (Fin.snoc v i)

private theorem eval_compileFO {α : Type*} (E : AlphabetEncoding α) {ℓ m : ℕ}
    (φ : WordFOFormula α m) (hφ : φ.IsFOArb) (v : Fin m → Fin ℓ)
    (u : Fin ℓ → α) (x : BitString (ℓ * E.width))
    (hx : encodeWord E (List.ofFn u) = List.ofFn x) :
    (compileFO E ℓ φ v).eval Unbounded.interpretation x = true ↔
      φ.Realize u (fun _ _ => False) v := by
  classical
  induction φ with
  | letter a y =>
    simp only [compileFO, eval_unboundedDNF, decide_eq_true_eq, Realize]
    have hlt_x : ∀ t : Fin E.width, (v y).val * E.width + t.val < ℓ * E.width := fun t => by
      calc (v y).val * E.width + t.val < (v y).val * E.width + E.width :=
            Nat.add_lt_add_left t.isLt _
        _ = ((v y).val + 1) * E.width := by ring
        _ ≤ ℓ * E.width := Nat.mul_le_mul_right _ (v y).isLt
    have hfun : (fun t : Fin E.width => x ⟨(v y).val * E.width + t.val, hlt_x t⟩) =
        E.encode (u (v y)) := by
      funext t
      have hidx : (v y).val * E.width + t.val < (encodeWord E (List.ofFn u)).length := by
        rw [hx, List.length_ofFn]; exact hlt_x t
      have h1 := encodeWord_ofFn_getElem E u (v y) t hidx
      have h2 : (encodeWord E (List.ofFn u))[(v y).val * E.width + t.val]'hidx =
          x ⟨(v y).val * E.width + t.val, hlt_x t⟩ := by
        simp only [hx, List.getElem_ofFn]
      exact h2.symm.trans h1
    rw [hfun]
    exact ⟨fun h => E.injective h, fun h => by rw [h]⟩
  | lt _ _ => simp [compileFO, eval_constUnboundedFormula, Realize]
  | add _ _ _ => simp [compileFO, eval_constUnboundedFormula, Realize]
  | modPred _ _ _ => simp [compileFO, eval_constUnboundedFormula, Realize]
  | matchRel _ _ => exact False.elim hφ
  | numPred _ _ => simp [compileFO, eval_constUnboundedFormula, Realize]
  | falsum => simp [compileFO, eval_constUnboundedFormula, Realize]
  | imp φ ψ ih1 ih2 =>
    simp only [compileFO, Formula.eval_gate, Unbounded.interpretation, decide_eq_true_eq,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Bool.not_eq_true', Bool.eq_false_iff, ih2 hφ.2, Realize]
    rw [ne_eq, ih1 hφ.1 v]
    tauto
  | ex φ ih =>
    simp only [compileFO, Formula.eval_gate, Unbounded.interpretation, decide_eq_true_eq, Realize]
    exact exists_congr fun i => ih hφ (Fin.snoc v i)

private theorem depth_compileFO_le {α : Type*} (E : AlphabetEncoding α) {ℓ m : ℕ}
    (φ : WordFOFormula α m) (v : Fin m → Fin ℓ) :
    (compileFO E ℓ φ v).depth ≤ compileDepthBound φ := by
  induction φ with
  | letter _ _ => exact depth_unboundedDNF_le _ _
  | imp φ ψ ih1 ih2 =>
    simp only [compileFO, compileDepthBound, Formula.depth]
    have hsup : Finset.univ.sup (fun i : Fin 2 =>
        (![Formula.gate Unbounded.Op.not ![compileFO E ℓ φ v], compileFO E ℓ ψ v] i).depth) ≤
        max (compileDepthBound φ) (compileDepthBound ψ) + 1 := by
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · change (Formula.gate (σ := Unbounded.signature) Unbounded.Op.not
          ![compileFO E ℓ φ v]).depth ≤ _
        rw [Formula.depth]
        have h1 : (Finset.univ.sup fun j : Fin 1 => (![compileFO E ℓ φ v] j).depth) ≤
            compileDepthBound φ := by
          refine Finset.sup_le fun j _ => ?_
          fin_cases j; exact ih1 v
        exact Nat.add_le_add_right (h1.trans (le_max_left _ _)) 1
      · exact (ih2 v).trans ((le_max_right _ _).trans (Nat.le_succ _))
    exact Nat.add_le_add_right hsup 1
  | ex φ ih =>
    simp only [compileFO, compileDepthBound, Formula.depth]
    exact Nat.add_le_add_right (Finset.sup_le fun i _ => ih (Fin.snoc v i)) 1
  | _ => simp [compileFO, compileDepthBound, depth_constUnboundedFormula]

private theorem size_compileFO_le {α : Type*} (E : AlphabetEncoding α) {ℓ m : ℕ}
    (φ : WordFOFormula α m) (v : Fin m → Fin ℓ) :
    (compileFO E ℓ φ v).size ≤ (ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ := by
  induction φ with
  | letter _ _ =>
    simpa [compileFO, quantDepth, compileSizeConst] using size_unboundedDNF_le _ _
  | imp φ ψ ih1 ih2 =>
    simp only [compileFO, Formula.size, quantDepth, compileSizeConst, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_one]
    have h1 : (compileFO E ℓ φ v).size ≤
        (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) * compileSizeConst E.width φ :=
      (ih1 v).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.succ_pos ℓ) (le_max_left _ _)))
    have h2 : (compileFO E ℓ ψ v).size ≤
        (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) * compileSizeConst E.width ψ :=
      (ih2 v).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.succ_pos ℓ) (le_max_right _ _)))
    have hpow : 1 ≤ (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) :=
      Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
    calc ((compileFO E ℓ φ v).size + 1) + (compileFO E ℓ ψ v).size + 1
        = (compileFO E ℓ φ v).size + (compileFO E ℓ ψ v).size + 2 := by ring
      _ ≤ (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) * compileSizeConst E.width φ +
          (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) * compileSizeConst E.width ψ +
          (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) * 2 := by nlinarith
      _ = (ℓ + 1) ^ max (quantDepth φ) (quantDepth ψ) *
          (compileSizeConst E.width φ + compileSizeConst E.width ψ + 2) := by ring
  | ex φ ih =>
    simp only [compileFO, Formula.size, quantDepth, compileSizeConst]
    have hsum : ∑ i : Fin ℓ, (compileFO E ℓ φ (Fin.snoc v i)).size ≤
        ℓ * ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) := by
      calc ∑ i : Fin ℓ, (compileFO E ℓ φ (Fin.snoc v i)).size
          ≤ ∑ _i : Fin ℓ, ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) :=
            Finset.sum_le_sum fun i _ => ih (Fin.snoc v i)
        _ = ℓ * ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) := by simp
    have hle : ℓ * ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) ≤
        (ℓ + 1) * ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) :=
      Nat.mul_le_mul_right _ (Nat.le_succ ℓ)
    have h1 : 1 ≤ (ℓ + 1) ^ (quantDepth φ + 1) := Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
    calc (∑ i : Fin ℓ, (compileFO E ℓ φ (Fin.snoc v i)).size) + 1
        ≤ (ℓ + 1) * ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) +
          (ℓ + 1) ^ (quantDepth φ + 1) := by linarith
      _ = (ℓ + 1) ^ (quantDepth φ + 1) * (compileSizeConst E.width φ + 1) := by
          rw [pow_succ]; ring
  | _ => simp [compileFO, size_constUnboundedFormula, quantDepth, compileSizeConst]

private theorem realize_congr_length {α : Type*} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    (w₁ : Fin ℓ₁ → α) (w₂ : Fin ℓ₂ → α) (hw : ∀ i : Fin ℓ₁, w₁ i = w₂ (Fin.cast h i))
    (φ : WordFOFormula α 0) :
    φ.Realize w₁ (fun _ _ => False) Fin.elim0 ↔ φ.Realize w₂ (fun _ _ => False) Fin.elim0 := by
  subst h
  have hfun : w₁ = w₂ := funext fun i => hw i
  rw [hfun]

/-- **$\mathrm{FO}[\mathsf{arb}] \subseteq \mathsf{AC}^0$**: every sentence without `matchRel`
defines a language in `InAC0 E` for every alphabet encoding `E`. -/
theorem inAC0_of_isFOArb {α : Type*} (E : AlphabetEncoding α) (φ : WordFOFormula α 0)
    (hφ : φ.IsFOArb) : InAC0 E φ.language := by
  classical
  let K : ℕ := 2 ^ E.width * (E.width + 1) + 1
  let D : ℕ := max (compileDepthBound φ) 4 + 1
  let e : ℕ := max (quantDepth φ) 1
  let C : ℕ := compileSizeConst E.width φ + K + 2
  refine ⟨D, fun n => C * (n + 1) ^ e + 4, by fun_prop, fun n => ?_⟩
  by_cases hdiv : E.width ∣ n
  · obtain ⟨ℓ, hℓ⟩ := hdiv
    have hmul : ℓ * E.width = n := by rw [Nat.mul_comm, ← hℓ]
    let wmap := Circuit.wiring Unbounded.signature (fun t : Fin (ℓ * E.width) => Fin.cast hmul t)
    let validC : Circuit Unbounded.signature n 1 := (validEncodingCircuit E ℓ).comp wmap
    let phiC : Circuit Unbounded.signature n 1 := (compileFO E ℓ φ Fin.elim0).toCircuit.comp wmap
    let fullC : Circuit Unbounded.signature n 1 :=
      Unbounded.binCircuit (Signature.Hom.id _) (.and 2) rfl validC phiC
    refine ⟨fullC, fun x => ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply]
      apply Bool.eq_iff_iff.mpr
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, validC, phiC, wmap,
        Circuit.eval_comp, Circuit.eval_wiring, Formula.eval_toCircuit, eval_validEncodingCircuit]
      constructor
      · rintro ⟨⟨u, hu⟩, hphi⟩
        refine ⟨List.ofFn u, ?_, ?_⟩
        · have hev := (eval_compileFO E φ hφ Fin.elim0 u (x ∘ Fin.cast hmul) hu.symm).mp hphi
          exact (realize_congr_length List.length_ofFn _ u
            (fun i => by simp [Fin.cast]) φ).mpr hev
        · rw [← hu]
          refine List.ext_getElem (by simp [hmul]) fun i hi₁ hi₂ => by simp
      · rintro ⟨w, hw, henc⟩
        have hwlen : w.length = ℓ := by
          have := congrArg List.length henc
          rw [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right E.pos this
        let u : Fin ℓ → α := fun i => w[i.val]'(by omega)
        have hwu : List.ofFn u = w := by
          refine List.ext_getElem (by simp [hwlen]) fun i hi₁ hi₂ => by simp [u]
        have hu : List.ofFn (x ∘ Fin.cast hmul) = encodeWord E (List.ofFn u) := by
          rw [hwu, henc]
          refine List.ext_getElem (by simp [hmul]) fun i hi₁ hi₂ => by simp
        refine ⟨⟨u, hu⟩, (eval_compileFO E φ hφ Fin.elim0 u (x ∘ Fin.cast hmul) hu.symm).mpr ?_⟩
        have hreal : φ.Realize (fun i : Fin w.length => w[i]) (fun _ _ => False) Fin.elim0 := hw
        exact (realize_congr_length hwlen _ u (fun i => rfl) φ).mp hreal
    · refine (Unbounded.depth_binCircuit_le _ rfl validC phiC).trans ?_
      have hv : validC.depth ≤ 4 :=
        (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le E ℓ)
      have hp : phiC.depth ≤ compileDepthBound φ :=
        (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]
              exact (Formula.depth_toCircuit_le _).trans (depth_compileFO_le E φ Fin.elim0))
      dsimp only [D]; omega
    · rw [Unbounded.size_binCircuit]
      have hℓ_le : ℓ ≤ n := by rw [← hmul]; exact Nat.le_mul_of_pos_right ℓ E.pos
      have hv : validC.size ≤ ℓ * K + 1 := by
        simp only [validC, wmap, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le E ℓ
      have hp : phiC.size ≤ (ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ := by
        simp only [phiC, wmap, Circuit.size_comp, Circuit.size_wiring, zero_add,
          Formula.size_toCircuit]
        exact size_compileFO_le E φ Fin.elim0
      have hpow1 : ℓ + 1 ≤ (n + 1) ^ e := by
        calc ℓ + 1 ≤ n + 1 := by omega
          _ = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      have hpow2 : (ℓ + 1) ^ quantDepth φ ≤ (n + 1) ^ e := by
        calc (ℓ + 1) ^ quantDepth φ ≤ (n + 1) ^ quantDepth φ :=
              Nat.pow_le_pow_left (by omega) _
          _ ≤ (n + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have hK1 : ℓ * K ≤ (n + 1) ^ e * K :=
        Nat.mul_le_mul_right K ((Nat.le_succ ℓ).trans hpow1)
      have hC2 : (ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ ≤
          (n + 1) ^ e * compileSizeConst E.width φ :=
        Nat.mul_le_mul_right _ hpow2
      have htot : (ℓ * K + 1) + ((ℓ + 1) ^ quantDepth φ * compileSizeConst E.width φ) + 1 ≤
          C * (n + 1) ^ e + 4 := by
        dsimp only [C]; nlinarith [Nat.one_le_pow e (n + 1) (Nat.succ_pos n)]
      dsimp only; omega
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun x => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by dsimp only [D]; omega),
      by rw [Unbounded.size_constCircuit]; dsimp only; omega⟩
    funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
    obtain ⟨w, _, henc⟩ := hmem
    have hlen := congrArg List.length henc
    rw [encodeWord_length, List.length_ofFn] at hlen
    exact hdiv ⟨w.length, by rw [Nat.mul_comm]; exact hlen.symm⟩

/-- Every $\mathrm{FO}_\Sigma[+]$ language lies in `InAC0 E`. -/
theorem InFOPlus.inAC0 {α : Type*} (E : AlphabetEncoding α) {L : _root_.Language α}
    (hL : InFOPlus L) : InAC0 E L := by
  obtain ⟨φ, hφ, rfl⟩ := hL
  exact inAC0_of_isFOArb E φ hφ.isFOArb

/-! ### Closure of `InFOPlus` under Boolean operations -/

theorem InFOPlus.compl {α : Type*} {L : _root_.Language α} (hL : InFOPlus L) : InFOPlus Lᶜ := by
  obtain ⟨φ, hφ, rfl⟩ := hL
  exact ⟨not φ, isFOPlus_not hφ, rfl⟩

theorem InFOPlus.union {α : Type*} {L₁ L₂ : _root_.Language α}
    (h1 : InFOPlus L₁) (h2 : InFOPlus L₂) : InFOPlus (L₁ + L₂) := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h1
  obtain ⟨φ₂, hφ₂, rfl⟩ := h2
  refine ⟨or φ₁ φ₂, isFOPlus_or hφ₁ hφ₂, ?_⟩
  apply Set.ext; intro w
  change (or φ₁ φ₂).Realize _ _ _ ↔ φ₁.Realize _ _ _ ∨ φ₂.Realize _ _ _
  exact realize_or

theorem InFOPlus.inter {α : Type*} {L₁ L₂ : _root_.Language α}
    (h1 : InFOPlus L₁) (h2 : InFOPlus L₂) : InFOPlus (L₁ ⊓ L₂) := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h1
  obtain ⟨φ₂, hφ₂, rfl⟩ := h2
  refine ⟨and φ₁ φ₂, isFOPlus_and hφ₁ hφ₂, ?_⟩
  apply Set.ext; intro w
  change (and φ₁ φ₂).Realize _ _ _ ↔ φ₁.Realize _ _ _ ∧ φ₂.Realize _ _ _
  exact realize_and

theorem InFOPlus.iSup {α ι : Type*} [Finite ι] {L : ι → _root_.Language α}
    (hL : ∀ i, InFOPlus (L i)) : InFOPlus (⨆ i, L i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose φ hφ hlang using hL
  refine ⟨listOr (Finset.univ.toList.map φ), isFOPlus_listOr ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
    exact hφ i
  · apply Set.ext; intro w
    change (listOr (Finset.univ.toList.map φ)).Realize _ _ _ ↔ w ∈ ⨆ i, L i
    rw [realize_listOr, Language.mem_iSup]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, by rw [← hlang i]; exact hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨φ i, ⟨i, rfl⟩, by change w ∈ (φ i).language; rw [hlang i]; exact hi⟩

end WordFOFormula

end CslibFrontier.Logics.FirstOrder
