module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Defs
import Mathlib.Tactic.Ring

/-!
# Parse Trees, Reduced Parse Trees, and Unambiguous Arithmetic Circuits

This module formalizes product depth, syntactic parse trees, reduced parse trees (valued in the
free commutative magma of unordered full binary trees), and unambiguous arithmetic circuits over
`Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature F) n m`.

An arithmetic circuit is *unambiguous* if every commutative associative monomial generated at any
wire of the circuit arises from a unique reduced parse tree across all wires of the circuit.
Unambiguous circuits naturally generalize read-once oblivious algebraic branching programs and
unique-parse-tree circuits, while allowing different monomials to have different parse-tree
shapes.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.CommEquiv`,
  `CslibFrontier.Computability.Circuit.Arithmetic.CommMagma`: free commutative magma on
  a type of variables, modeling unordered full binary trees up to commutativity at internal nodes.
* `CslibFrontier.Computability.Circuit.Arithmetic.lineProdDepth`,
  `CslibFrontier.Computability.Circuit.Arithmetic.progWireProdDepths`,
  `CslibFrontier.Computability.Circuit.Arithmetic.circuitProdDepth`: multiplicative
  (product) depth of arithmetic gates, programs, and circuits.
* `CslibFrontier.Computability.Circuit.Arithmetic.progMvPolyTrace`,
  `CslibFrontier.Computability.Circuit.Arithmetic.circuitMvPoly`: wire-by-wire and
  output evaluation of arithmetic circuits in `MvPolynomial (Fin n) F`.
* `CslibFrontier.Computability.Circuit.Arithmetic.ParseTree`,
  `CslibFrontier.Computability.Circuit.Arithmetic.HasParseTree`: syntactic parse trees
  rooted at wires of an arithmetic program.
* `CslibFrontier.Computability.Circuit.Arithmetic.reduceParseTree`,
  `CslibFrontier.Computability.Circuit.Arithmetic.HasReducedParseTree`: reduction of a
  parse tree by short-circuiting addition gates and eliding constant leaves.
* `CslibFrontier.Computability.Circuit.Arithmetic.ProgramIsUnambiguous`,
  `CslibFrontier.Computability.Circuit.Arithmetic.CircuitIsUnambiguous`: unambiguity
  of arithmetic programs and circuits.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.prodDepth_le_of_hasReducedParseTree`:
  every reduced parse tree at wire `w` has product depth bounded by `progWireProdDepths p w`.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_const_parseTree_of_coeff_zero_ne_zero`:
  any nonzero constant term at wire `w` is witnessed by a parse tree reducing to `none`.
* `CslibFrontier.Computability.Circuit.Arithmetic.exists_reducedParseTree_of_coeff_ne_zero`:
  any nonzero non-constant monomial coefficient at wire `w` is witnessed by a reduced parse tree
  at `w` evaluating to that monomial.
* `CslibFrontier.Computability.Circuit.Arithmetic.unambiguous_mul_coeff_eq`:
  characteristic-independent product-gate coefficient decomposition in an unambiguous arithmetic
  program, handling both equal and distinct reduced parse-tree factors without double-counting.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Finset MvPolynomial

/-! ### Free Commutative Magma of Unordered Full Binary Trees -/

section FreeCommMagma

variable {X : Type*}

/-- Product depth of a nonassociative monomial tree (`0` at leaves, `max + 1` at products). -/
def magmaProdDepth : FreeMagma X → ℕ
  | .of _ => 0
  | .mul a b => max (magmaProdDepth a) (magmaProdDepth b) + 1

@[simp] theorem magmaProdDepth_of (x : X) : magmaProdDepth (FreeMagma.of x) = 0 := by rfl

@[simp] theorem magmaProdDepth_mul (a b : FreeMagma X) :
    magmaProdDepth (a * b) = max (magmaProdDepth a) (magmaProdDepth b) + 1 := by rfl

/-- Commutative associative exponent vector (`X →₀ ℕ`) of a `FreeMagma X` tree. -/
noncomputable def magmaToFinsupp : FreeMagma X → (X →₀ ℕ)
  | .of x => Finsupp.single x 1
  | .mul a b => magmaToFinsupp a + magmaToFinsupp b

@[simp] theorem magmaToFinsupp_of (x : X) :
    magmaToFinsupp (FreeMagma.of x) = Finsupp.single x 1 := by rfl

@[simp] theorem magmaToFinsupp_mul (a b : FreeMagma X) :
    magmaToFinsupp (a * b) = magmaToFinsupp a + magmaToFinsupp b := by rfl

/-- Structural equivalence up to commutativity at every internal node of a `FreeMagma X` tree. -/
@[expose] def CommEquiv : FreeMagma X → FreeMagma X → Prop
  | .of x, .of y => x = y
  | .mul a b, .mul c d => (CommEquiv a c ∧ CommEquiv b d) ∨ (CommEquiv a d ∧ CommEquiv b c)
  | _, _ => False

theorem CommEquiv.refl (m : FreeMagma X) : CommEquiv m m := by
  induction m with
  | ih1 _ => rfl
  | ih2 _ _ iha ihb => exact Or.inl ⟨iha, ihb⟩

theorem CommEquiv.symm {m₁ m₂ : FreeMagma X} (h : CommEquiv m₁ m₂) : CommEquiv m₂ m₁ := by
  induction m₁ generalizing m₂ with
  | ih1 _ =>
    cases m₂ with
    | of _ => exact Eq.symm h
    | mul _ _ => exact h.elim
  | ih2 _ _ iha ihb =>
    cases m₂ with
    | of _ => exact h.elim
    | mul _ _ =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨iha h1, ihb h2⟩
      · exact Or.inr ⟨ihb h2, iha h1⟩

theorem CommEquiv.trans {m₁ m₂ m₃ : FreeMagma X} (h₁₂ : CommEquiv m₁ m₂)
    (h₂₃ : CommEquiv m₂ m₃) : CommEquiv m₁ m₃ := by
  induction m₁ generalizing m₂ m₃ with
  | ih1 _ =>
    cases m₂ with
    | of _ =>
      cases m₃ with
      | of _ => exact Eq.trans h₁₂ h₂₃
      | mul _ _ => exact h₂₃.elim
    | mul _ _ => exact h₁₂.elim
  | ih2 _ _ iha ihb =>
    cases m₂ with
    | of _ => exact h₁₂.elim
    | mul _ _ =>
      cases m₃ with
      | of _ => exact h₂₃.elim
      | mul _ _ =>
        rcases h₁₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h₂₃ with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨iha h1 h3, ihb h2 h4⟩
        · exact Or.inr ⟨iha h1 h3, ihb h2 h4⟩
        · exact Or.inr ⟨iha h1 h4, ihb h2 h3⟩
        · exact Or.inl ⟨iha h1 h4, ihb h2 h3⟩

/-- `CommEquiv` is the congruence-and-commutativity equivalence relation on `FreeMagma X`. -/
@[expose] def commSetoid (X : Type*) : Setoid (FreeMagma X) where
  r := CommEquiv
  iseqv := ⟨CommEquiv.refl, CommEquiv.symm, CommEquiv.trans⟩

theorem CommEquiv.mul_congr {a b c d : FreeMagma X}
    (hac : CommEquiv a c) (hbd : CommEquiv b d) : CommEquiv (a * b) (c * d) :=
  Or.inl ⟨hac, hbd⟩

theorem CommEquiv.mul_comm (a b : FreeMagma X) : CommEquiv (a * b) (b * a) :=
  Or.inr ⟨CommEquiv.refl a, CommEquiv.refl b⟩

theorem CommEquiv.length_eq {a b : FreeMagma X} (h : CommEquiv a b) : a.length = b.length := by
  induction a generalizing b with
  | ih1 _ =>
    cases b with
    | of _ => rfl
    | mul _ _ => exact h.elim
  | ih2 _ _ ih₁ ih₂ =>
    cases b with
    | of _ => exact h.elim
    | mul _ _ =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [ih₁ h1, ih₂ h2]
      · simp [ih₁ h1, ih₂ h2, add_comm]

theorem CommEquiv.prodDepth_eq {a b : FreeMagma X} (h : CommEquiv a b) :
    magmaProdDepth a = magmaProdDepth b := by
  induction a generalizing b with
  | ih1 _ =>
    cases b with
    | of _ => rfl
    | mul _ _ => exact h.elim
  | ih2 _ _ ih₁ ih₂ =>
    cases b with
    | of _ => exact h.elim
    | mul _ _ =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [ih₁ h1, ih₂ h2]
      · simp [ih₁ h1, ih₂ h2, max_comm]

theorem CommEquiv.toFinsupp_eq {a b : FreeMagma X} (h : CommEquiv a b) :
    magmaToFinsupp a = magmaToFinsupp b := by
  induction a generalizing b with
  | ih1 _ =>
    cases b with
    | of _ => rw [show _ = _ from h]
    | mul _ _ => exact h.elim
  | ih2 _ _ ih₁ ih₂ =>
    cases b with
    | of _ => exact h.elim
    | mul _ _ =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [ih₁ h1, ih₂ h2]
      · simp [ih₁ h1, ih₂ h2, add_comm]

/-- Free commutative magma on `X`: unordered full binary trees with leaves labeled by `X`. -/
@[expose] def CommMagma (X : Type*) : Type _ := Quotient (commSetoid X)

namespace CommMagma

/-- Quotient map from `FreeMagma X` to `CommMagma X`. -/
@[expose] def mk (m : FreeMagma X) : CommMagma X := Quotient.mk (commSetoid X) m

/-- Variable embedding into `CommMagma X`. -/
@[expose] def of (x : X) : CommMagma X := mk (FreeMagma.of x)

instance instMul : Mul (CommMagma X) where
  mul := Quotient.lift₂ (fun a b => mk (a * b)) fun _ _ _ _ h1 h2 =>
    Quotient.sound (CommEquiv.mul_congr h1 h2)

instance instCommMagma : _root_.CommMagma (CommMagma X) where
  mul_comm a b := Quotient.inductionOn₂ a b fun m₁ m₂ =>
    Quotient.sound (CommEquiv.mul_comm m₁ m₂)

@[simp] theorem mk_mul (a b : FreeMagma X) : mk (a * b) = mk a * mk b := rfl

theorem mk_eq_mk_iff {a b : FreeMagma X} : mk a = mk b ↔ CommEquiv a b := Quotient.eq

/-- Induction principle on `CommMagma X`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : CommMagma X → Prop} (hof : ∀ x, P (of x))
    (hmul : ∀ a b, P a → P b → P (a * b)) (m : CommMagma X) : P m :=
  Quotient.inductionOn m fun t => by
    induction t with
    | ih1 x => exact hof x
    | ih2 a b iha ihb => exact hmul (mk a) (mk b) iha ihb

/-- Number of leaves (degree) of a commutative nonassociative monomial tree. -/
def length : CommMagma X → ℕ :=
  Quotient.lift FreeMagma.length fun _ _ h => h.length_eq

@[simp] theorem length_of (x : X) : (of x).length = 1 := by rfl

@[simp] theorem length_mul (a b : CommMagma X) : (a * b).length = a.length + b.length :=
  Quotient.inductionOn₂ a b fun _ _ => by rfl

/-- Product depth of a commutative nonassociative monomial tree (`0` at leaves). -/
def prodDepth : CommMagma X → ℕ :=
  Quotient.lift magmaProdDepth fun _ _ h => h.prodDepth_eq

@[simp] theorem prodDepth_of (x : X) : (of x).prodDepth = 0 := by rfl

@[simp] theorem prodDepth_mul (a b : CommMagma X) :
    (a * b).prodDepth = max a.prodDepth b.prodDepth + 1 :=
  Quotient.inductionOn₂ a b fun _ _ => by rfl

/-- Underlying commutative associative monomial (`X →₀ ℕ`). -/
noncomputable def toFinsupp : CommMagma X → (X →₀ ℕ) :=
  Quotient.lift magmaToFinsupp fun _ _ h => h.toFinsupp_eq

@[simp] theorem toFinsupp_of (x : X) : (of x).toFinsupp = Finsupp.single x 1 := by rfl

@[simp] theorem toFinsupp_mul (a b : CommMagma X) :
    (a * b).toFinsupp = a.toFinsupp + b.toFinsupp :=
  Quotient.inductionOn₂ a b fun _ _ => by rfl

/-- Unique factorization up to commutativity in `CommMagma X`. -/
theorem mul_eq_mul_iff {a b c d : CommMagma X} :
    a * b = c * d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Quotient.inductionOn₂ a b fun m₁ m₂ =>
    Quotient.inductionOn₂ c d fun m₃ m₄ => by
      change mk (m₁ * m₂) = mk (m₃ * m₄) ↔
        (mk m₁ = mk m₃ ∧ mk m₂ = mk m₄) ∨ (mk m₁ = mk m₄ ∧ mk m₂ = mk m₃)
      simp only [mk_eq_mk_iff, CommEquiv]

/-- Every element of `CommMagma X` has nonzero exponent vector. -/
theorem toFinsupp_ne_zero (r : CommMagma X) : r.toFinsupp ≠ 0 := by
  induction r using CommMagma.ind with
  | hof i => simp
  | hmul a b iha _ =>
    rw [CommMagma.toFinsupp_mul]
    intro h0
    apply iha
    ext i
    have h1 := congrFun (congrArg DFunLike.coe h0) i
    simp only [Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply] at h1
    exact (Nat.add_eq_zero_iff.mp h1).1

end CommMagma

end FreeCommMagma

/-! ### Product Depth, Parse Trees, and Unambiguous Arithmetic Circuits -/

section ArithmeticParseTrees

variable {F : Type*}

/-- Product depth of a single arithmetic gate given the product depths of earlier wires. -/
@[expose] def lineProdDepth {n k : ℕ} (line : Line (arithSignature F) n k)
    (wirePD : Wire n k → ℕ) : ℕ :=
  match line with
  | ⟨.const _, _⟩ => 0
  | ⟨.add, ws⟩ => max (wirePD (ws 0)) (wirePD (ws 1))
  | ⟨.mul, ws⟩ => max (wirePD (ws 0)) (wirePD (ws 1)) + 1

/-- Wire-by-wire product depth of an arithmetic program `p`. -/
def progWireProdDepths {n : ℕ} :
    ∀ {s : ℕ}, Program (arithSignature F) n s → Wire n s → ℕ
  | _, .empty => fun _ => 0
  | _, .gate q line =>
    let prev := progWireProdDepths q
    Wire.lastCases (lineProdDepth line prev) prev

@[simp] theorem progWireProdDepths_empty {n : ℕ} (w : Wire n 0) :
    progWireProdDepths (F := F) (.empty : Program (arithSignature F) n 0) w = 0 := by rfl

@[simp] theorem progWireProdDepths_gate_last {n s : ℕ} (q : Program (arithSignature F) n s)
    (line : Line (arithSignature F) n s) :
    progWireProdDepths (q.gate line) (.gate (Fin.last s)) =
      lineProdDepth line (progWireProdDepths q) := by
  simp [progWireProdDepths, Wire.lastCases]

@[simp] theorem progWireProdDepths_gate_castSucc {n s : ℕ} (q : Program (arithSignature F) n s)
    (line : Line (arithSignature F) n s) (w : Wire n s) :
    progWireProdDepths (q.gate line) w.castSucc = progWireProdDepths q w := by
  cases w <;> simp [progWireProdDepths, Wire.lastCases]

/-- Product depth of an arithmetic circuit: maximum product depth over its outputs. -/
def circuitProdDepth {n m : ℕ} (c : Circuit (arithSignature F) n m) : ℕ :=
  Fin.foldl m (fun acc k => max acc (progWireProdDepths c.program (c.outputs k))) 0

theorem circuitProdDepth_single {n : ℕ} (c : Circuit (arithSignature F) n 1) :
    circuitProdDepth c = progWireProdDepths c.program (c.outputs 0) := by
  simp [circuitProdDepth, Fin.foldl_succ]

/-- Wire trace of an arithmetic program evaluated in `MvPolynomial (Fin n) F`. -/
noncomputable def progMvPolyTrace [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) : Wire n s → MvPolynomial (Fin n) F :=
  p.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X

/-- Multivariate polynomial computed at output `j` of an arithmetic circuit. -/
noncomputable def circuitMvPoly [CommSemiring F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (j : Fin m) : MvPolynomial (Fin n) F :=
  c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X j

@[simp] theorem progMvPolyTrace_empty_input [CommSemiring F] {n : ℕ} (i : Fin n) :
    progMvPolyTrace (F := F) (.empty : Program (arithSignature F) n 0) (.input i) =
      MvPolynomial.X i := by rfl

@[simp] theorem progMvPolyTrace_gate_castSucc [CommSemiring F] {n s : ℕ}
    (q : Program (arithSignature F) n s) (line : Line (arithSignature F) n s) (w : Wire n s) :
    progMvPolyTrace (q.gate line) w.castSucc = progMvPolyTrace q w := by
  simp [progMvPolyTrace]

theorem progMvPolyTrace_gate_last [CommSemiring F] {n s : ℕ}
    (q : Program (arithSignature F) n s) (line : Line (arithSignature F) n s) :
    progMvPolyTrace (q.gate line) (.gate (Fin.last s)) =
      match line with
      | ⟨.const c, _⟩ => MvPolynomial.C c
      | ⟨.add, ws⟩ => progMvPolyTrace q (ws 0) + progMvPolyTrace q (ws 1)
      | ⟨.mul, ws⟩ => progMvPolyTrace q (ws 0) * progMvPolyTrace q (ws 1) := by
  rcases line with ⟨op, ws⟩
  cases op <;> simp [progMvPolyTrace, Program.trace, Program.eval_gate_last, Line.eval,
    arithInterpretationWith]

/-- Syntactic parse tree of an arithmetic circuit. -/
inductive ParseTree (F : Type*) (n : ℕ) where
  /-- Leaf labeled by input variable `i`. -/
  | var (i : Fin n) : ParseTree F n
  /-- Leaf labeled by scalar constant `c`. -/
  | const (c : F) : ParseTree F n
  /-- Sum gate selecting branch `side : Fin 2` with subtree `child`. -/
  | addChild (side : Fin 2) (child : ParseTree F n) : ParseTree F n
  /-- Product gate combining subtrees `left` and `right`. -/
  | mul (left right : ParseTree F n) : ParseTree F n
  deriving DecidableEq

/-- `HasParseTree p w t` holds when `t` is a valid parse tree rooted at wire `w` of `p`. -/
def HasParseTree {n : ℕ} :
    ∀ {s : ℕ}, Program (arithSignature F) n s → Wire n s → ParseTree F n → Prop
  | _, .empty, .input i, t => t = .var i
  | _, .empty, .gate g, _ => Fin.elim0 g
  | _, .gate q line, w, t =>
    Wire.lastCases
      (match line with
       | ⟨.const c, _⟩ => t = .const c
       | ⟨.add, ws⟩ => ∃ (b : Fin 2) (t' : ParseTree F n),
           t = .addChild b t' ∧ HasParseTree q (ws b) t'
       | ⟨.mul, ws⟩ => ∃ (t₁ t₂ : ParseTree F n),
           t = .mul t₁ t₂ ∧ HasParseTree q (ws 0) t₁ ∧ HasParseTree q (ws 1) t₂)
      (fun w' => HasParseTree q w' t)
      w

@[simp] theorem hasParseTree_gate_castSucc {n s : ℕ} (q : Program (arithSignature F) n s)
    (line : Line (arithSignature F) n s) (w : Wire n s) (t : ParseTree F n) :
    HasParseTree (q.gate line) w.castSucc t ↔ HasParseTree q w t := by
  cases w <;> simp [HasParseTree, Wire.lastCases]

theorem hasParseTree_gate_last {n s : ℕ} (q : Program (arithSignature F) n s)
    (line : Line (arithSignature F) n s) (t : ParseTree F n) :
    HasParseTree (q.gate line) (.gate (Fin.last s)) t ↔
      match line with
      | ⟨.const c, _⟩ => t = .const c
      | ⟨.add, ws⟩ => ∃ (b : Fin 2) (t' : ParseTree F n),
          t = .addChild b t' ∧ HasParseTree q (ws b) t'
      | ⟨.mul, ws⟩ => ∃ (t₁ t₂ : ParseTree F n),
          t = .mul t₁ t₂ ∧ HasParseTree q (ws 0) t₁ ∧ HasParseTree q (ws 1) t₂ := by
  simp [HasParseTree, Wire.lastCases]

/-- Reduced parse tree obtained by short-circuiting addition gates and eliding constant leaves;
returns `none` for purely constant parse trees and `some r` (`r : CommMagma (Fin n)`) otherwise. -/
@[expose] def reduceParseTree {n : ℕ} : ParseTree F n → Option (CommMagma (Fin n))
  | .var i => some (CommMagma.of i)
  | .const _ => none
  | .addChild _ t => reduceParseTree t
  | .mul t₁ t₂ =>
    match reduceParseTree t₁, reduceParseTree t₂ with
    | none, none => none
    | some r₁, none => some r₁
    | none, some r₂ => some r₂
    | some r₁, some r₂ => some (r₁ * r₂)

/-- `HasReducedParseTree p w r` holds when `r` is the reduction of some parse tree at wire `w`. -/
@[expose] def HasReducedParseTree {n s : ℕ} (p : Program (arithSignature F) n s)
    (w : Wire n s) (r : CommMagma (Fin n)) : Prop :=
  ∃ t : ParseTree F n, HasParseTree p w t ∧ reduceParseTree t = some r

theorem hasReducedParseTree_gate_castSucc {n s : ℕ} (q : Program (arithSignature F) n s)
    (line : Line (arithSignature F) n s) (w : Wire n s) (r : CommMagma (Fin n)) :
    HasReducedParseTree (q.gate line) w.castSucc r ↔ HasReducedParseTree q w r := by
  simp [HasReducedParseTree]

/-- Every reduced parse tree at wire `w` has product depth at most `progWireProdDepths p w`. -/
theorem prodDepth_le_of_hasReducedParseTree {n s : ℕ} {p : Program (arithSignature F) n s}
    {w : Wire n s} {r : CommMagma (Fin n)} (h : HasReducedParseTree p w r) :
    r.prodDepth ≤ progWireProdDepths p w := by
  rcases h with ⟨t, ht, hred⟩
  induction p generalizing t r with
  | empty =>
    cases w with
    | input i =>
      have ht' : t = .var i := ht
      subst ht'
      simp only [reduceParseTree, Option.some.injEq] at hred
      subst hred; simp
    | gate g => exact Fin.elim0 g
  | @gate k q line ih =>
    induction w using Wire.lastCases with
    | castSucc w' =>
      rw [progWireProdDepths_gate_castSucc]
      exact ih t ((hasParseTree_gate_castSucc q line w' t).mp ht) hred
    | last =>
      rw [progWireProdDepths_gate_last]
      rw [hasParseTree_gate_last] at ht
      rcases line with ⟨op, ws⟩
      cases op with
      | const c =>
        have ht' : t = .const c := ht
        subst ht'; simp [reduceParseTree] at hred
      | add =>
        rcases ht with ⟨b, t', rfl, ht'⟩
        have h1 := ih t' ht' hred
        fin_cases b
        · exact h1.trans (le_max_left _ _)
        · exact h1.trans (le_max_right _ _)
      | mul =>
        rcases ht with ⟨t₁, t₂, rfl, ht₁, ht₂⟩
        dsimp only [reduceParseTree] at hred
        dsimp only [lineProdDepth]
        cases hr₁ : reduceParseTree t₁ <;> cases hr₂ : reduceParseTree t₂ <;>
          simp only [hr₁, hr₂, Option.some.injEq, reduceCtorEq] at hred
        · subst hred
          exact (ih t₂ ht₂ hr₂).trans ((le_max_right _ _).trans (Nat.le_succ _))
        · subst hred
          exact (ih t₁ ht₁ hr₁).trans ((le_max_left _ _).trans (Nat.le_succ _))
        · subst hred
          rw [CommMagma.prodDepth_mul]
          exact Nat.succ_le_succ (max_le_max (ih t₁ ht₁ hr₁) (ih t₂ ht₂ hr₂))

/-- A nonzero constant term at wire `w` is witnessed by a parse tree reducing to `none`. -/
theorem exists_const_parseTree_of_coeff_zero_ne_zero [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (w : Wire n s)
    (h : (progMvPolyTrace p w).coeff 0 ≠ 0) :
    ∃ t : ParseTree F n, HasParseTree p w t ∧ reduceParseTree t = none := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      rw [progMvPolyTrace_empty_input, MvPolynomial.coeff_X] at h
      have hne : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      simp [hne] at h
    | gate g => exact Fin.elim0 g
  | @gate k q line ih =>
    induction w using Wire.lastCases with
    | castSucc w' =>
      rw [progMvPolyTrace_gate_castSucc] at h
      obtain ⟨t, ht, hred⟩ := ih w' h
      exact ⟨t, (hasParseTree_gate_castSucc q line w' t).mpr ht, hred⟩
    | last =>
      rw [progMvPolyTrace_gate_last] at h
      rcases line with ⟨op, ws⟩
      cases op with
      | const c =>
        exact ⟨.const c, (hasParseTree_gate_last q ⟨.const c, ws⟩ _).mpr rfl, rfl⟩
      | add =>
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
        by_cases h0 : (progMvPolyTrace q (ws 0)).coeff 0 ≠ 0
        · obtain ⟨t, ht, hred⟩ := ih (ws 0) h0
          exact ⟨.addChild 0 t, (hasParseTree_gate_last q ⟨.add, ws⟩ _).mpr ⟨0, t, rfl, ht⟩, hred⟩
        · push Not at h0
          rw [h0, zero_add] at h
          obtain ⟨t, ht, hred⟩ := ih (ws 1) h
          exact ⟨.addChild 1 t, (hasParseTree_gate_last q ⟨.add, ws⟩ _).mpr ⟨1, t, rfl, ht⟩, hred⟩
      | mul =>
        have hanti0 : Finset.antidiagonal (0 : Fin n →₀ ℕ) = {(0, 0)} := by
          ext ⟨a, b⟩; simp
        rw [MvPolynomial.coeff_mul, hanti0, Finset.sum_singleton] at h
        obtain ⟨t₁, ht₁, hred₁⟩ := ih (ws 0) (left_ne_zero_of_mul h)
        obtain ⟨t₂, ht₂, hred₂⟩ := ih (ws 1) (right_ne_zero_of_mul h)
        exact ⟨.mul t₁ t₂, (hasParseTree_gate_last q ⟨.mul, ws⟩ _).mpr ⟨t₁, t₂, rfl, ht₁, ht₂⟩,
          by simp [reduceParseTree, hred₁, hred₂]⟩

/-- Any nonzero non-constant monomial coefficient at wire `w` is generated by a reduced parse
tree at `w`. -/
theorem exists_reducedParseTree_of_coeff_ne_zero [CommSemiring F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (w : Wire n s) {m : Fin n →₀ ℕ} (hm : m ≠ 0)
    (h : (progMvPolyTrace p w).coeff m ≠ 0) :
    ∃ r : CommMagma (Fin n), HasReducedParseTree p w r ∧ r.toFinsupp = m := by
  induction p generalizing m with
  | empty =>
    cases w with
    | input i =>
      rw [progMvPolyTrace_empty_input, MvPolynomial.coeff_X] at h
      have heq : Finsupp.single i 1 = m := by by_contra hne; simp [hne] at h
      exact ⟨CommMagma.of i, ⟨.var i, rfl, rfl⟩, by simpa using heq⟩
    | gate g => exact Fin.elim0 g
  | @gate k q line ih =>
    induction w using Wire.lastCases with
    | castSucc w' =>
      rw [progMvPolyTrace_gate_castSucc] at h
      obtain ⟨r, hr, hfin⟩ := ih w' hm h
      exact ⟨r, (hasReducedParseTree_gate_castSucc q line w' r).mpr hr, hfin⟩
    | last =>
      rw [progMvPolyTrace_gate_last] at h
      rcases line with ⟨op, ws⟩
      cases op with
      | const c =>
        rw [MvPolynomial.coeff_C] at h
        simp [hm.symm] at h
      | add =>
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
        by_cases h0 : (progMvPolyTrace q (ws 0)).coeff m ≠ 0
        · obtain ⟨r, ⟨t, ht, hred⟩, hfin⟩ := ih (ws 0) hm h0
          exact ⟨r, ⟨.addChild 0 t, (hasParseTree_gate_last q ⟨.add, ws⟩ _).mpr ⟨0, t, rfl, ht⟩,
            hred⟩, hfin⟩
        · push Not at h0
          rw [h0, zero_add] at h
          obtain ⟨r, ⟨t, ht, hred⟩, hfin⟩ := ih (ws 1) hm h
          exact ⟨r, ⟨.addChild 1 t, (hasParseTree_gate_last q ⟨.add, ws⟩ _).mpr ⟨1, t, rfl, ht⟩,
            hred⟩, hfin⟩
      | mul =>
        rw [MvPolynomial.coeff_mul] at h
        have hex : ∃ ab ∈ Finset.antidiagonal m,
            (progMvPolyTrace q (ws 0)).coeff ab.1 * (progMvPolyTrace q (ws 1)).coeff ab.2 ≠ 0 := by
          by_contra hall; push Not at hall; exact h (Finset.sum_eq_zero hall)
        obtain ⟨⟨a, b⟩, hab, hprod⟩ := hex
        have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
        have ha_ne : (progMvPolyTrace q (ws 0)).coeff a ≠ 0 := left_ne_zero_of_mul hprod
        have hb_ne : (progMvPolyTrace q (ws 1)).coeff b ≠ 0 := right_ne_zero_of_mul hprod
        by_cases ha0 : a = 0
        · subst ha0
          have hbm : b = m := by simpa using hab_eq
          subst hbm
          obtain ⟨t₁, ht₁, hred₁⟩ := exists_const_parseTree_of_coeff_zero_ne_zero q (ws 0) ha_ne
          obtain ⟨r₂, ⟨t₂, ht₂, hred₂⟩, hfin₂⟩ := ih (ws 1) hm hb_ne
          exact ⟨r₂, ⟨.mul t₁ t₂, (hasParseTree_gate_last q ⟨.mul, ws⟩ _).mpr
            ⟨t₁, t₂, rfl, ht₁, ht₂⟩, by simp [reduceParseTree, hred₁, hred₂]⟩, hfin₂⟩
        · by_cases hb0 : b = 0
          · subst hb0
            have ham : a = m := by simpa using hab_eq
            subst ham
            obtain ⟨r₁, ⟨t₁, ht₁, hred₁⟩, hfin₁⟩ := ih (ws 0) hm ha_ne
            obtain ⟨t₂, ht₂, hred₂⟩ := exists_const_parseTree_of_coeff_zero_ne_zero q (ws 1) hb_ne
            exact ⟨r₁, ⟨.mul t₁ t₂, (hasParseTree_gate_last q ⟨.mul, ws⟩ _).mpr
              ⟨t₁, t₂, rfl, ht₁, ht₂⟩, by simp [reduceParseTree, hred₁, hred₂]⟩, hfin₁⟩
          · obtain ⟨r₁, ⟨t₁, ht₁, hred₁⟩, hfin₁⟩ := ih (ws 0) ha0 ha_ne
            obtain ⟨r₂, ⟨t₂, ht₂, hred₂⟩, hfin₂⟩ := ih (ws 1) hb0 hb_ne
            refine ⟨r₁ * r₂, ⟨.mul t₁ t₂, (hasParseTree_gate_last q ⟨.mul, ws⟩ _).mpr
              ⟨t₁, t₂, rfl, ht₁, ht₂⟩, by simp [reduceParseTree, hred₁, hred₂]⟩, ?_⟩
            rw [CommMagma.toFinsupp_mul, hfin₁, hfin₂, hab_eq]

/-- An arithmetic program `p` is *unambiguous* if any two reduced parse trees appearing at wires
of `p` that yield the same commutative associative monomial are equal as unordered labeled binary
trees. -/
@[expose] def ProgramIsUnambiguous {n s : ℕ} (p : Program (arithSignature F) n s) : Prop :=
  ∀ (w₁ w₂ : Wire n s) (r₁ r₂ : CommMagma (Fin n)),
    HasReducedParseTree p w₁ r₁ → HasReducedParseTree p w₂ r₂ →
      r₁.toFinsupp = r₂.toFinsupp → r₁ = r₂

/-- An arithmetic circuit is *unambiguous* if its underlying program is unambiguous. -/
@[expose] def CircuitIsUnambiguous {n m : ℕ} (c : Circuit (arithSignature F) n m) : Prop :=
  ProgramIsUnambiguous c.program

/-- Unambiguity is inherited by prefixes of a program. -/
theorem programIsUnambiguous_prefix {n s : ℕ} {q : Program (arithSignature F) n s}
    {line : Line (arithSignature F) n s} (hu : ProgramIsUnambiguous (q.gate line)) :
    ProgramIsUnambiguous q := by
  intro w₁ w₂ r₁ r₂ h₁ h₂ heq
  exact hu w₁.castSucc w₂.castSucc r₁ r₂
    ((hasReducedParseTree_gate_castSucc q line w₁ r₁).mpr h₁)
    ((hasReducedParseTree_gate_castSucc q line w₂ r₂).mpr h₂) heq

/-- Characteristic-independent product-gate coefficient recurrence in an unambiguous arithmetic
program: if `r₁ * r₂` occurs as a reduced parse tree anywhere in `q.gate ⟨.mul, ws⟩`, then the
coefficient of `(r₁ * r₂).toFinsupp` at the product gate decomposes into the `r₁, r₂` cross
term(s) (with a single diagonal term when `r₁.toFinsupp = r₂.toFinsupp`) plus constant-term
contributions. -/
theorem unambiguous_mul_coeff_eq [CommSemiring F] {n s : ℕ}
    {q : Program (arithSignature F) n s} {ws : Fin 2 → Wire n s}
    (hu : ProgramIsUnambiguous (q.gate ⟨.mul, ws⟩))
    {w₀ : Wire n (s + 1)} {r₁ r₂ : CommMagma (Fin n)}
    (hr : HasReducedParseTree (q.gate ⟨.mul, ws⟩) w₀ (r₁ * r₂)) :
    let m₁ := r₁.toFinsupp
    let m₂ := r₂.toFinsupp
    let m := m₁ + m₂
    (progMvPolyTrace (q.gate ⟨.mul, ws⟩) (.gate (Fin.last s))).coeff m =
      (if m₁ = m₂ then
        (progMvPolyTrace q (ws 0)).coeff m₁ * (progMvPolyTrace q (ws 1)).coeff m₁
      else
        (progMvPolyTrace q (ws 0)).coeff m₁ * (progMvPolyTrace q (ws 1)).coeff m₂ +
        (progMvPolyTrace q (ws 0)).coeff m₂ * (progMvPolyTrace q (ws 1)).coeff m₁) +
      (progMvPolyTrace q (ws 0)).coeff 0 * (progMvPolyTrace q (ws 1)).coeff m +
      (progMvPolyTrace q (ws 0)).coeff m * (progMvPolyTrace q (ws 1)).coeff 0 := by
  classical
  set m₁ := r₁.toFinsupp
  set m₂ := r₂.toFinsupp
  set m := m₁ + m₂
  have hm₁ : m₁ ≠ 0 := r₁.toFinsupp_ne_zero
  have hm₂ : m₂ ≠ 0 := r₂.toFinsupp_ne_zero
  have hm : m ≠ 0 := by
    intro h0
    apply hm₁
    ext i
    have h1 := congrFun (congrArg DFunLike.coe h0) i
    simp only [m, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply] at h1
    exact (Nat.add_eq_zero_iff.mp h1).1
  rw [progMvPolyTrace_gate_last]
  dsimp only
  rw [MvPolynomial.coeff_mul]
  let f := progMvPolyTrace q (ws 0)
  let g := progMvPolyTrace q (ws 1)
  change ∑ x ∈ Finset.antidiagonal m, f.coeff x.1 * g.coeff x.2 = _
  have hmem_four : ∀ x ∈ Finset.antidiagonal m, f.coeff x.1 * g.coeff x.2 ≠ 0 →
      x ∈ ({(0, m), (m, 0), (m₁, m₂), (m₂, m₁)} : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) := by
    rintro ⟨a, b⟩ hab hne
    have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    by_cases ha0 : a = 0
    · left; exact ⟨ha0, by simpa [ha0] using hab_eq⟩
    · by_cases hb0 : b = 0
      · right; left; exact ⟨by simpa [hb0] using hab_eq, hb0⟩
      · obtain ⟨ra, ⟨ta, hta, hreda⟩, hfina⟩ :=
          exists_reducedParseTree_of_coeff_ne_zero q (ws 0) ha0 (left_ne_zero_of_mul hne)
        obtain ⟨rb, ⟨tb, htb, hredb⟩, hfinb⟩ :=
          exists_reducedParseTree_of_coeff_ne_zero q (ws 1) hb0 (right_ne_zero_of_mul hne)
        have htree : HasReducedParseTree (q.gate ⟨.mul, ws⟩) (.gate (Fin.last s)) (ra * rb) :=
          ⟨.mul ta tb, (hasParseTree_gate_last q ⟨.mul, ws⟩ _).mpr ⟨ta, tb, rfl, hta, htb⟩,
            by simp [reduceParseTree, hreda, hredb]⟩
        have hfin_eq : (ra * rb).toFinsupp = (r₁ * r₂).toFinsupp := by
          rw [CommMagma.toFinsupp_mul, CommMagma.toFinsupp_mul, hfina, hfinb, hab_eq]
        have heq_tree := hu (.gate (Fin.last s)) w₀ (ra * rb) (r₁ * r₂) htree hr hfin_eq
        rcases CommMagma.mul_eq_mul_iff.mp heq_tree with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; left; exact ⟨hfina.symm, hfinb.symm⟩
        · right; right; right; exact ⟨hfina.symm, hfinb.symm⟩
  have hsub : ({(0, m), (m, 0), (m₁, m₂), (m₂, m₁)} : Finset _) ⊆ Finset.antidiagonal m := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Finset.mem_antidiagonal, m, add_comm]
  rw [← Finset.sum_subset hsub (fun x hx hnot => by
    by_contra hne; exact hnot (hmem_four x hx hne))]
  have h0m : (0, m) ≠ (m, 0) := fun h => hm (Prod.mk.inj h).1.symm
  have h01 : (0, m) ≠ (m₁, m₂) := fun h => hm₁ (Prod.mk.inj h).1.symm
  have h02 : (0, m) ≠ (m₂, m₁) := fun h => hm₂ (Prod.mk.inj h).1.symm
  have hm01 : (m, 0) ≠ (m₁, m₂) := fun h => hm₂ (Prod.mk.inj h).2.symm
  have hm02 : (m, 0) ≠ (m₂, m₁) := fun h => hm₁ (Prod.mk.inj h).2.symm
  by_cases hmeq : m₁ = m₂
  · simp only [hmeq, ↓reduceIte]
    have hset : ({(0, m), (m, 0), (m₂, m₂), (m₂, m₂)} : Finset _) =
        {(0, m), (m, 0), (m₂, m₂)} := by ext x; simp
    rw [hset, Finset.sum_insert (by simp [h0m, hm₂.symm]),
      Finset.sum_insert (by simp [hm₂.symm]), Finset.sum_singleton]
    simp only [f, g, m, hmeq]
    ring
  · simp only [hmeq, ↓reduceIte]
    have h12 : (m₁, m₂) ≠ (m₂, m₁) := fun h => hmeq (Prod.mk.inj h).1
    rw [Finset.sum_insert (by simp [h0m, h01, h02]),
      Finset.sum_insert (by simp [hm01, hm02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [f, g, m]
    ring

end ArithmeticParseTrees

end CslibFrontier.Computability.Circuit.Arithmetic
