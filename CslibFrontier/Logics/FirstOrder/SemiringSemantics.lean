module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Semiring Semantics for First-Order Logic with Relational Comparisons

This module formalizes semiring-valued first-order logic over finite relational structures:
positive semirings, the Boolean semiring `BoolSemiring`, the canonical support homomorphism
`xiHom : K →+* BoolSemiring`, `K`-interpretations and model-defining interpretations, syntax and
semantics of first-order logic extended with relational comparisons (`=`, `≠`, `≤`, `≰`),
homomorphism functoriality for comparison-free formulas, correspondence with classical first-order
satisfaction, support equivalence over positive semirings, and Boolean comparison elimination over
model-defining interpretations (together with a counterexample showing model-definingness is
necessary).

## Main definitions

* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.IsPositiveSemiring`, `BoolSemiring`, `xiHom`:
  positive semirings, the Boolean semiring, and its canonical support homomorphism.
* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.RelVocab`, `Literal`, `KInterp`,
  `IsModelDefining`: finite relational vocabularies and semiring interpretations.
* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.FOFormula`, `FOFormula.eval`,
  `FOFormula.elimCmpBool`: first-order logic with relational comparisons and Boolean elimination.

## Main results

* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.FOFormula.eval_map_ringHom`: comparison-free
  semiring evaluation commutes with arbitrary semiring homomorphisms.
* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.eval_canonicalTruthInterp_eq_one_iff`:
  Boolean semiring semantics agrees with classical `FirstOrder.Language.Formula.Realize`.
* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.eval_eq_zero_iff_xiHom`: support equivalence
  between positive-semiring evaluation and Boolean evaluation along `xiHom`.
* `CslibFrontier.Logics.FirstOrder.SemiringSemantics.fo_equiv_fo_full_bool_of_modelDefining` and
  `not_fo_equiv_fo_full_bool_unrestricted`: comparison elimination holds on all model-defining
  Boolean interpretations and fails without model-definingness.
-/

public section

namespace CslibFrontier.Logics.FirstOrder.SemiringSemantics

universe u

/-- A positive semiring: no zero divisors and zero-sum-free (`Subsingleton (AddUnits K)`). -/
class IsPositiveSemiring (K : Type u) [Semiring K] : Prop extends
    NoZeroDivisors K, Subsingleton (AddUnits K)

theorem add_eq_zero_iff_of_positive {K : Type u} [Semiring K] [IsPositiveSemiring K] {a b : K} :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hba : b + a = 0 := by rw [add_comm, h]
    let u : AddUnits K := ⟨a, b, h, hba⟩
    have hu : u = 0 := Subsingleton.elim u 0
    exact ⟨congrArg AddUnits.val hu, congrArg AddUnits.neg hu⟩
  · rintro ⟨rfl, rfl⟩; exact add_zero 0

theorem finset_sum_eq_zero_iff_of_positive {K : Type u} {ι : Type*} [Semiring K]
    [IsPositiveSemiring K] (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_eq_zero_iff_of_positive, ih]; simp

theorem finset_prod_eq_zero_iff_of_positive {K : Type u} {ι : Type*} [CommSemiring K]
    [Nontrivial K] [IsPositiveSemiring K] (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, f i) = 0 ↔ ∃ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_eq_zero, ih]; simp

/-- The Boolean semiring `({false, true}, ||, &&, false, true)` ordered by `false < true`. -/
@[ext]
structure BoolSemiring : Type where
  /-- Underlying truth value (`false = 0`, `true = 1`). -/
  val : Bool
  deriving DecidableEq

namespace BoolSemiring

instance instZero : Zero BoolSemiring := ⟨⟨false⟩⟩
instance instOne : One BoolSemiring := ⟨⟨true⟩⟩
instance instAdd : Add BoolSemiring := ⟨fun a b => ⟨a.val || b.val⟩⟩
instance instMul : Mul BoolSemiring := ⟨fun a b => ⟨a.val && b.val⟩⟩

instance instLinearOrder : LinearOrder BoolSemiring :=
  LinearOrder.lift' BoolSemiring.val fun _ _ h => BoolSemiring.ext h

instance instFintype : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool ⟨BoolSemiring.mk, BoolSemiring.val, fun _ => rfl, fun _ => rfl⟩

instance instCommSemiring : CommSemiring BoolSemiring where
  add_assoc a b c := by cases a; cases b; cases c; simp [HAdd.hAdd, Add.add, Bool.or_assoc]
  zero_add a := by cases a; simp [OfNat.ofNat, Zero.zero, HAdd.hAdd, Add.add]
  add_zero a := by cases a; simp [OfNat.ofNat, Zero.zero, HAdd.hAdd, Add.add]
  nsmul := nsmulRec
  add_comm a b := by cases a; cases b; simp [HAdd.hAdd, Add.add, Bool.or_comm]
  left_distrib a b c := by
    cases a; cases b; cases c
    simp [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, Bool.and_or_distrib_left]
  right_distrib a b c := by
    cases a; cases b; cases c
    simp [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, Bool.and_or_distrib_right]
  zero_mul a := by cases a; simp [OfNat.ofNat, Zero.zero, HMul.hMul, Mul.mul]
  mul_zero a := by cases a; simp [OfNat.ofNat, Zero.zero, HMul.hMul, Mul.mul]
  mul_assoc a b c := by cases a; cases b; cases c; simp [HMul.hMul, Mul.mul, Bool.and_assoc]
  one_mul a := by cases a; simp [OfNat.ofNat, One.one, HMul.hMul, Mul.mul]
  mul_one a := by cases a; simp [OfNat.ofNat, One.one, HMul.hMul, Mul.mul]
  mul_comm a b := by cases a; cases b; simp [HMul.hMul, Mul.mul, Bool.and_comm]

instance instNontrivial : Nontrivial BoolSemiring := ⟨⟨0, 1, by decide⟩⟩

instance instIsPositiveSemiring : IsPositiveSemiring BoolSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      simp_all [OfNat.ofNat, Zero.zero, HMul.hMul, Mul.mul]
  allEq u v := by
    have h0 : ∀ a b : Bool, (⟨a⟩ : BoolSemiring) + ⟨b⟩ = 0 → a = false ∧ b = false := by decide
    rcases u with ⟨⟨ua⟩, ⟨ub⟩, h1, _⟩
    rcases v with ⟨⟨va⟩, ⟨vb⟩, h2, _⟩
    obtain ⟨rfl, rfl⟩ := h0 ua ub h1
    obtain ⟨rfl, rfl⟩ := h0 va vb h2
    rfl

instance instIsOrderedRing : IsOrderedRing BoolSemiring where
  add_le_add_left := by
    rintro ⟨a⟩ ⟨b⟩ hab ⟨c⟩; cases a <;> cases b <;> cases c <;> simp_all [LE.le, HAdd.hAdd, Add.add]
  zero_le_one := by decide
  mul_le_mul_of_nonneg_left := by
    rintro ⟨a⟩ _ ⟨b⟩ ⟨c⟩ hbc
    cases a <;> cases b <;> cases c <;> simp_all [LE.le, HMul.hMul, Mul.mul]
  mul_le_mul_of_nonneg_right := by
    rintro ⟨a⟩ _ ⟨b⟩ ⟨c⟩ hbc
    cases a <;> cases b <;> cases c <;> simp_all [LE.le, HMul.hMul, Mul.mul]

/-- Boolean complement on `BoolSemiring`. -/
def compl (b : BoolSemiring) : BoolSemiring := ⟨!b.val⟩

@[simp] theorem compl_zero : (0 : BoolSemiring).compl = 1 := by rfl
@[simp] theorem compl_one : (1 : BoolSemiring).compl = 0 := by rfl
@[simp] theorem one_add_one : (1 : BoolSemiring) + 1 = 1 := by rfl
@[simp] theorem zero_le (a : BoolSemiring) : 0 ≤ a := Bool.false_le a.val

theorem eq_zero_or_eq_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ne_zero_iff_eq_one {a : BoolSemiring} : a ≠ 0 ↔ a = 1 := by
  rcases a with ⟨_ | _⟩ <;> decide

theorem compl_eq_one_iff {a : BoolSemiring} : a.compl = 1 ↔ a = 0 := by
  rcases a with ⟨_ | _⟩ <;> decide

theorem compl_eq_zero_iff {a : BoolSemiring} : a.compl = 0 ↔ a = 1 := by
  rcases a with ⟨_ | _⟩ <;> decide

theorem finset_sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  rw [← ne_zero_iff_eq_one, ne_eq, finset_sum_eq_zero_iff_of_positive]
  push Not; simp only [ne_zero_iff_eq_one]

theorem finset_prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  rw [← ne_zero_iff_eq_one, ne_eq, finset_prod_eq_zero_iff_of_positive]
  push Not; simp only [ne_zero_iff_eq_one]

/-- Construct a `BoolSemiring` element from a decidable proposition. -/
def ofProp (P : Prop) [Decidable P] : BoolSemiring := if P then 1 else 0

@[simp] theorem ofProp_eq_one_iff (P : Prop) [Decidable P] : ofProp P = 1 ↔ P := by
  unfold ofProp; split_ifs with h <;> simp [h]

@[simp] theorem ofProp_eq_zero_iff (P : Prop) [Decidable P] : ofProp P = 0 ↔ ¬P := by
  unfold ofProp; split_ifs with h <;> simp [h]

end BoolSemiring

/-- Canonical support homomorphism `K →+* BoolSemiring` sending `0 ↦ 0` and nonzero elements to `1`.
-/
noncomputable def xiHom (K : Type u) [Semiring K] [Nontrivial K] [IsPositiveSemiring K] :
    K →+* BoolSemiring where
  toFun a := by classical exact if a = 0 then 0 else 1
  map_zero' := by classical simp
  map_one' := by classical simp
  map_add' a b := by
    classical
    change (if a + b = 0 then (0 : BoolSemiring) else 1) =
      (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hab : a + b ≠ 0 := fun h => ha (add_eq_zero_iff_of_positive.mp h).1
      simp only [ha, hb, hab, ↓reduceIte]; rfl
  map_mul' a b := by
    classical
    change (if a * b = 0 then (0 : BoolSemiring) else 1) =
      (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1)
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp [ha, hb, hab]

@[simp]
theorem xiHom_eq_zero_iff {K : Type u} [Semiring K] [Nontrivial K] [IsPositiveSemiring K]
    (a : K) : xiHom K a = 0 ↔ a = 0 := by
  classical
  change (if a = 0 then (0 : BoolSemiring) else 1) = 0 ↔ a = 0
  split_ifs with h <;> simp [h]

/-- Binary comparison operators `{=, ≠, ≤, ≰}`. -/
inductive RelOp : Type
  /-- Equality `=`. -/
  | eq
  /-- Disequality `≠`. -/
  | neq
  /-- Order `≤`. -/
  | le
  /-- Negated order `≰`. -/
  | nle
  deriving DecidableEq

/-- Branching/comparison mode of a semiring `K`. -/
inductive BranchOrder (K : Type u) : Type u
  /-- Unordered semiring mode. -/
  | unordered
  /-- Ordered semiring mode with a `PartialOrder K`. -/
  | ordered [PartialOrder K]

/-- Characteristic value in `{0, 1} ⊆ K` of the binary comparison `op` under `bo`. -/
noncomputable def BranchOrder.relChar {K : Type u} [Semiring K] (bo : BranchOrder K) (op : RelOp)
    (a b : K) : K := by
  classical
  exact match bo, op with
  | _, .eq => if a = b then 1 else 0
  | _, .neq => if a ≠ b then 1 else 0
  | @ordered _ inst, .le => if @LE.le K inst.toLE a b then 1 else 0
  | @ordered _ inst, .nle => if ¬ @LE.le K inst.toLE a b then 1 else 0
  | .unordered, .le => 0
  | .unordered, .nle => 0

/-- A finite relational vocabulary: `numRels` relation symbols with specified arities. -/
structure RelVocab : Type where
  /-- Number of relation symbols. -/
  numRels : ℕ
  /-- Arity of each relation symbol. -/
  arity : Fin numRels → ℕ

/-- Associated Mathlib purely relational `FirstOrder.Language`. -/
@[expose]
def RelVocab.toLanguage (τ : RelVocab) : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations n := { R : Fin τ.numRels // τ.arity R = n }

/-- Canonical relation symbol in `τ.toLanguage`. -/
def RelVocab.relSym (τ : RelVocab) (R : Fin τ.numRels) : τ.toLanguage.Relations (τ.arity R) :=
  ⟨R, rfl⟩

/-- A ground relational literal over vocabulary `τ` and domain `A`. -/
structure Literal (τ : RelVocab) (A : Type*) where
  /-- Relation symbol index. -/
  rel : Fin τ.numRels
  /-- Polarity (`true` for positive `R(ā)`, `false` for negated `¬R(ā)`). -/
  pos : Bool
  /-- Argument tuple in `A`. -/
  args : Fin (τ.arity rel) → A

/-- A `K`-interpretation assigning a semiring value to every ground relational literal. -/
abbrev KInterp (τ : RelVocab) (A : Type*) (K : Type u) := Literal τ A → K

/-- Model-definingness: every positive literal vanishes iff its negated counterpart is nonzero. -/
def IsModelDefining {τ : RelVocab} {A : Type*} {K : Type u} [Zero K] (π : KInterp τ A K) : Prop :=
  ∀ (R : Fin τ.numRels) (args : Fin (τ.arity R) → A),
    π ⟨R, true, args⟩ = 0 ↔ π ⟨R, false, args⟩ ≠ 0

/-- First-order formulas in negation normal form extended by semiring comparison atoms in `O`. -/
inductive FOFormula (τ : RelVocab) (O : Set RelOp) : Type
  /-- Variable equality `x = y`. -/
  | eqVar (x y : ℕ)
  /-- Variable disequality `x ≠ y`. -/
  | neqVar (x y : ℕ)
  /-- Positive relational atom `R(x̄)`. -/
  | relAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ)
  /-- Negated relational atom `¬R(x̄)`. -/
  | negRelAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FOFormula τ O)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FOFormula τ O)
  /-- Existential quantifier `∃ x φ`. -/
  | exists_ (x : ℕ) (φ : FOFormula τ O)
  /-- Universal quantifier `∀ x φ`. -/
  | forall_ (x : ℕ) (φ : FOFormula τ O)
  /-- Semiring comparison atom `φ op ψ` for `op ∈ O`. -/
  | cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOFormula τ O)

namespace FOFormula

variable {τ : RelVocab} {O : Set RelOp}

/-- Set of free variable indices of a formula. -/
def freeVars : FOFormula τ O → Finset ℕ
  | .eqVar x y => {x, y}
  | .neqVar x y => {x, y}
  | .relAtom _ vs => Finset.univ.image vs
  | .negRelAtom _ vs => Finset.univ.image vs
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists_ x φ => φ.freeVars.erase x
  | .forall_ x φ => φ.freeVars.erase x
  | .cmp _ _ φ ψ => φ.freeVars ∪ ψ.freeVars

/-- Negation normal form `nnf(¬α)` of a comparison-free formula. -/
def nnfNeg : FOFormula τ ∅ → FOFormula τ ∅
  | .eqVar x y => .neqVar x y
  | .neqVar x y => .eqVar x y
  | .relAtom R vs => .negRelAtom R vs
  | .negRelAtom R vs => .relAtom R vs
  | .and φ ψ => .or φ.nnfNeg ψ.nnfNeg
  | .or φ ψ => .and φ.nnfNeg ψ.nnfNeg
  | .exists_ x φ => .forall_ x φ.nnfNeg
  | .forall_ x φ => .exists_ x φ.nnfNeg
  | .cmp _ hop _ _ => False.elim hop

@[simp]
theorem freeVars_nnfNeg (α : FOFormula τ ∅) : α.nnfNeg.freeVars = α.freeVars := by
  induction α with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [nnfNeg, freeVars, ih1, ih2]
  | or _ _ ih1 ih2 => simp [nnfNeg, freeVars, ih1, ih2]
  | exists_ _ _ ih => simp [nnfNeg, freeVars, ih]
  | forall_ _ _ ih => simp [nnfNeg, freeVars, ih]
  | cmp _ hop _ _ => exact False.elim hop

/-- Semiring evaluation of a first-order formula with comparison atoms. -/
noncomputable def eval {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A) :
    FOFormula τ O → K
  | .eqVar x y => if s x = s y then 1 else 0
  | .neqVar x y => if s x ≠ s y then 1 else 0
  | .relAtom R vs => π ⟨R, true, fun i => s (vs i)⟩
  | .negRelAtom R vs => π ⟨R, false, fun i => s (vs i)⟩
  | .and φ ψ => φ.eval bo π s * ψ.eval bo π s
  | .or φ ψ => φ.eval bo π s + ψ.eval bo π s
  | .exists_ x φ => ∑ a : A, φ.eval bo π (Function.update s x a)
  | .forall_ x φ => ∏ a : A, φ.eval bo π (Function.update s x a)
  | .cmp op _ φ ψ => bo.relChar op (φ.eval bo π s) (ψ.eval bo π s)

/-- Evaluation depends only on the assignment values at free variables. -/
theorem eval_congr_freeVars {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) {s₁ s₂ : ℕ → A}
    (φ : FOFormula τ O) (h : ∀ x ∈ φ.freeVars, s₁ x = s₂ x) :
    φ.eval bo π s₁ = φ.eval bo π s₂ := by
  induction φ generalizing s₁ s₂ with
  | eqVar x y =>
    have hx : s₁ x = s₂ x := h x (by simp [freeVars])
    have hy : s₁ y = s₂ y := h y (by simp [freeVars])
    simp [eval, hx, hy]
  | neqVar x y =>
    have hx : s₁ x = s₂ x := h x (by simp [freeVars])
    have hy : s₁ y = s₂ y := h y (by simp [freeVars])
    simp [eval, hx, hy]
  | relAtom R vs =>
    simp only [eval]; congr 2; funext i; exact h (vs i) (by simp [freeVars])
  | negRelAtom R vs =>
    simp only [eval]; congr 2; funext i; exact h (vs i) (by simp [freeVars])
  | and _ _ ih1 ih2 =>
    simp only [eval]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]
  | or _ _ ih1 ih2 =>
    simp only [eval]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]
  | exists_ x _ ih =>
    simp only [eval]
    refine Finset.sum_congr rfl fun a _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]; exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | forall_ x _ ih =>
    simp only [eval]
    refine Finset.prod_congr rfl fun a _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]; exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | cmp _ _ _ _ ih1 ih2 =>
    simp only [eval]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]

/-- Comparison-free semiring evaluation commutes with arbitrary semiring homomorphisms. -/
theorem eval_map_ringHom {K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    (bo₁ : BranchOrder K₁) (bo₂ : BranchOrder K₂)
    {A : Type*} [Fintype A] [DecidableEq A] (h : K₁ →+* K₂)
    (π : KInterp τ A K₁) (s : ℕ → A) (α : FOFormula τ ∅) :
    h (α.eval bo₁ π s) = α.eval bo₂ (fun l => h (π l)) s := by
  induction α generalizing s with
  | eqVar _ _ => simp only [eval]; split_ifs <;> simp
  | neqVar _ _ => simp only [eval]; split_ifs <;> simp
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp only [eval, map_mul, ih1, ih2]
  | or _ _ ih1 ih2 => simp only [eval, map_add, ih1, ih2]
  | exists_ _ _ ih => simp only [eval, map_sum]; exact Finset.sum_congr rfl fun _ _ => ih _
  | forall_ _ _ ih => simp only [eval, map_prod]; exact Finset.prod_congr rfl fun _ _ => ih _
  | cmp _ hop _ _ => exact False.elim hop

/-- Comparison-free evaluation on `BoolSemiring` is monotone in the interpretation `π`. -/
theorem eval_mono_bool {A : Type*} [Fintype A] [DecidableEq A]
    {π₁ π₂ : KInterp τ A BoolSemiring} (hle : ∀ l, π₁ l ≤ π₂ l) (s : ℕ → A)
    (α : FOFormula τ ∅) :
    α.eval .ordered π₁ s ≤ α.eval .ordered π₂ s := by
  induction α generalizing s with
  | eqVar _ _ => exact le_rfl
  | neqVar _ _ => exact le_rfl
  | relAtom _ _ => exact hle _
  | negRelAtom _ _ => exact hle _
  | and _ _ ih1 ih2 =>
    exact mul_le_mul (ih1 s) (ih2 s) (BoolSemiring.zero_le _) (BoolSemiring.zero_le _)
  | or _ _ ih1 ih2 => exact add_le_add (ih1 s) (ih2 s)
  | exists_ _ _ ih => exact Finset.sum_le_sum fun _ _ => ih _
  | forall_ x φ ih =>
    simp only [eval]
    have hprod : ∀ (S : Finset A),
        (∏ a ∈ S, φ.eval .ordered π₁ (Function.update s x a)) ≤
          ∏ a ∈ S, φ.eval .ordered π₂ (Function.update s x a) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact le_rfl
      | insert a S ha ihS =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (ih _) ihS (BoolSemiring.zero_le _) (BoolSemiring.zero_le _)
    exact hprod Finset.univ
  | cmp _ hop _ _ => exact False.elim hop

/-- Translate a comparison-free formula into Mathlib's `FirstOrder.Language.Formula ℕ`. -/
noncomputable def toMathlibFormula : FOFormula τ ∅ → τ.toLanguage.Formula ℕ
  | .eqVar x y =>
    FirstOrder.Language.BoundedFormula.equal (.var (Sum.inl x)) (.var (Sum.inl y))
  | .neqVar x y =>
    (FirstOrder.Language.BoundedFormula.equal (.var (Sum.inl x)) (.var (Sum.inl y))).not
  | .relAtom R vs =>
    FirstOrder.Language.BoundedFormula.rel (τ.relSym R) (fun i => .var (Sum.inl (vs i)))
  | .negRelAtom R vs =>
    (FirstOrder.Language.BoundedFormula.rel (τ.relSym R) (fun i => .var (Sum.inl (vs i)))).not
  | .and φ ψ => φ.toMathlibFormula ⊓ ψ.toMathlibFormula
  | .or φ ψ => φ.toMathlibFormula ⊔ ψ.toMathlibFormula
  | .exists_ x φ =>
    FirstOrder.Language.BoundedFormula.ex
      (FirstOrder.Language.BoundedFormula.relabel
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ.toMathlibFormula)
  | .forall_ x φ =>
    FirstOrder.Language.BoundedFormula.all
      (FirstOrder.Language.BoundedFormula.relabel
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ.toMathlibFormula)
  | .cmp _ hop _ _ => False.elim hop

/-- Eliminate comparison operators over `BoolSemiring` via negation normal form. -/
def elimCmpBool : FOFormula τ O → FOFormula τ ∅
  | .eqVar x y => .eqVar x y
  | .neqVar x y => .neqVar x y
  | .relAtom R vs => .relAtom R vs
  | .negRelAtom R vs => .negRelAtom R vs
  | .and φ ψ => .and φ.elimCmpBool ψ.elimCmpBool
  | .or φ ψ => .or φ.elimCmpBool ψ.elimCmpBool
  | .exists_ x φ => .exists_ x φ.elimCmpBool
  | .forall_ x φ => .forall_ x φ.elimCmpBool
  | .cmp op _ φ ψ =>
    let a := φ.elimCmpBool
    let b := ψ.elimCmpBool
    match op with
    | .le => .or a.nnfNeg b
    | .nle => .and a b.nnfNeg
    | .eq => .or (.and a b) (.and a.nnfNeg b.nnfNeg)
    | .neq => .or (.and a.nnfNeg b) (.and a b.nnfNeg)

theorem freeVars_elimCmpBool (φ : FOFormula τ O) : φ.elimCmpBool.freeVars = φ.freeVars := by
  induction φ with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [elimCmpBool, freeVars, ih1, ih2]
  | or _ _ ih1 ih2 => simp [elimCmpBool, freeVars, ih1, ih2]
  | exists_ _ _ ih => simp [elimCmpBool, freeVars, ih]
  | forall_ _ _ ih => simp [elimCmpBool, freeVars, ih]
  | cmp op _ _ _ ih1 ih2 => cases op <;> simp [elimCmpBool, freeVars, ih1, ih2]

end FOFormula

/-- Canonical Boolean truth interpretation associated to a Mathlib relational structure. -/
noncomputable def canonicalTruthInterp (τ : RelVocab) (A : Type*) [τ.toLanguage.Structure A] :
    KInterp τ A BoolSemiring := fun l => by
  classical
  exact if l.pos then
    BoolSemiring.ofProp
      (FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) (M := A) (τ.relSym l.rel) l.args)
  else
    (BoolSemiring.ofProp
      (FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) (M := A) (τ.relSym l.rel)
        l.args)).compl

/-- Boolean semiring semantics on `canonicalTruthInterp` agrees with classical first-order
satisfaction (`FirstOrder.Language.Formula.Realize`). -/
theorem eval_canonicalTruthInterp_eq_one_iff {τ : RelVocab} {A : Type*}
    [Fintype A] [DecidableEq A] [τ.toLanguage.Structure A] (s : ℕ → A) (α : FOFormula τ ∅) :
    α.eval .ordered (canonicalTruthInterp τ A) s = 1 ↔ α.toMathlibFormula.Realize s := by
  induction α generalizing s with
  | eqVar x y =>
    by_cases h : s x = s y <;>
      simp [FOFormula.eval, FOFormula.toMathlibFormula, FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.Realize, h]
  | neqVar x y =>
    by_cases h : s x = s y <;>
      simp [FOFormula.eval, FOFormula.toMathlibFormula, FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.Realize, h]
  | relAtom R vs =>
    classical
    simp [FOFormula.eval, FOFormula.toMathlibFormula, canonicalTruthInterp,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize]
  | negRelAtom R vs =>
    classical
    simp [FOFormula.eval, FOFormula.toMathlibFormula, canonicalTruthInterp,
      BoolSemiring.compl_eq_one_iff, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize]
  | and φ ψ ih1 ih2 =>
    rw [FOFormula.eval, FOFormula.toMathlibFormula, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_inf]
    simp only [FirstOrder.Language.Formula.Realize] at ih1 ih2
    rw [← ih1 s, ← ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one (φ.eval .ordered (canonicalTruthInterp τ A) s) with
      h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (ψ.eval .ordered (canonicalTruthInterp τ A) s) with
      h2 | h2 <;> simp [h1, h2]
  | or φ ψ ih1 ih2 =>
    rw [FOFormula.eval, FOFormula.toMathlibFormula, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_sup]
    simp only [FirstOrder.Language.Formula.Realize] at ih1 ih2
    rw [← ih1 s, ← ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one (φ.eval .ordered (canonicalTruthInterp τ A) s) with
      h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (ψ.eval .ordered (canonicalTruthInterp τ A) s) with
      h2 | h2 <;> simp [h1, h2]
  | exists_ x φ ih =>
    simp only [FOFormula.eval, FOFormula.toMathlibFormula, BoolSemiring.finset_sum_eq_one_iff,
      Finset.mem_univ, true_and, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_relabel]
    refine exists_congr fun a => (ih (Function.update s x a)).trans ?_
    have hcomp : (Sum.elim s (Fin.snoc (α := fun _ => A) ![] a) ∘
        fun y : ℕ => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) = Function.update s x a := by
      funext y; by_cases hy : y = x <;> simp [hy]
    exact iff_of_eq (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize φ.toMathlibFormula)
      hcomp.symm (Subsingleton.elim _ _))
  | forall_ x φ ih =>
    simp only [FOFormula.eval, FOFormula.toMathlibFormula, BoolSemiring.finset_prod_eq_one_iff,
      Finset.mem_univ, forall_true_left, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_relabel]
    refine forall_congr' fun a => (ih (Function.update s x a)).trans ?_
    have hcomp : (Sum.elim s (Fin.snoc (α := fun _ => A) ![] a) ∘
        fun y : ℕ => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) = Function.update s x a := by
      funext y; by_cases hy : y = x <;> simp [hy]
    exact iff_of_eq (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize φ.toMathlibFormula)
      hcomp.symm (Subsingleton.elim _ _))
  | cmp _ hop _ _ => exact False.elim hop

/-- Over a nontrivial positive commutative semiring `K`, comparison-free evaluation vanishes iff the
Boolean evaluation under `xiHom K ∘ π` vanishes. -/
theorem eval_eq_zero_iff_xiHom {K : Type u} [CommSemiring K] [Nontrivial K] [IsPositiveSemiring K]
    (bo : BranchOrder K) {τ : RelVocab} {A : Type*} [Fintype A] [DecidableEq A]
    (π : KInterp τ A K) (s : ℕ → A) (α : FOFormula τ ∅) :
    α.eval bo π s = 0 ↔ α.eval .ordered (fun l => xiHom K (π l)) s = 0 := by
  rw [← FOFormula.eval_map_ringHom bo .ordered (xiHom K) π s α, xiHom_eq_zero_iff]

/-- Equivalence of formulas over all finite `K`-interpretations. -/
def KEquiv {K : Type u} [CommSemiring K] (bo : BranchOrder K) {τ : RelVocab} {O₁ O₂ : Set RelOp}
    (φ : FOFormula τ O₁) (ψ : FOFormula τ O₂) : Prop :=
  ∀ (n : ℕ) (π : KInterp τ (Fin n) K) (s : ℕ → Fin n), φ.eval bo π s = ψ.eval bo π s

/-- Equivalence of formulas over all finite model-defining `K`-interpretations. -/
def KEquivMD {K : Type u} [CommSemiring K] (bo : BranchOrder K) {τ : RelVocab} {O₁ O₂ : Set RelOp}
    (φ : FOFormula τ O₁) (ψ : FOFormula τ O₂) : Prop :=
  ∀ (n : ℕ) (π : KInterp τ (Fin n) K) (s : ℕ → Fin n),
    IsModelDefining π → φ.eval bo π s = ψ.eval bo π s

private theorem eval_nnfNeg_bool_of_modelDefining {τ : RelVocab} {A : Type*}
    [Fintype A] [DecidableEq A] {π : KInterp τ A BoolSemiring} (hmd : IsModelDefining π)
    (s : ℕ → A) (α : FOFormula τ ∅) :
    α.nnfNeg.eval .ordered π s = (α.eval .ordered π s).compl := by
  induction α generalizing s with
  | eqVar x y => by_cases h : s x = s y <;> simp [FOFormula.nnfNeg, FOFormula.eval, h]
  | neqVar x y => by_cases h : s x = s y <;> simp [FOFormula.nnfNeg, FOFormula.eval, h]
  | relAtom R vs =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    have hm := hmd R (fun i => s (vs i))
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, true, fun i => s (vs i)⟩) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, false, fun i => s (vs i)⟩) with h2 | h2 <;>
      simp_all
  | negRelAtom R vs =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    have hm := hmd R (fun i => s (vs i))
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, true, fun i => s (vs i)⟩) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, false, fun i => s (vs i)⟩) with h2 | h2 <;>
      simp_all
  | and φ ψ ih1 ih2 =>
    simp only [FOFormula.nnfNeg, FOFormula.eval, ih1 s, ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one (φ.eval .ordered π s) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (ψ.eval .ordered π s) with h2 | h2 <;> simp [h1, h2]
  | or φ ψ ih1 ih2 =>
    simp only [FOFormula.nnfNeg, FOFormula.eval, ih1 s, ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one (φ.eval .ordered π s) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (ψ.eval .ordered π s) with h2 | h2 <;> simp [h1, h2]
  | exists_ x φ ih =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    rcases BoolSemiring.eq_zero_or_eq_one
        (∏ a : A, φ.nnfNeg.eval .ordered π (Function.update s x a)) with hp | hp
    · rw [hp]; symm
      rw [BoolSemiring.compl_eq_zero_iff, BoolSemiring.finset_sum_eq_one_iff]
      rw [finset_prod_eq_zero_iff_of_positive] at hp
      rcases hp with ⟨a, ha, hfa⟩
      rw [ih, BoolSemiring.compl_eq_zero_iff] at hfa
      exact ⟨a, ha, hfa⟩
    · rw [hp]; symm
      rw [BoolSemiring.compl_eq_one_iff, finset_sum_eq_zero_iff_of_positive]
      rw [BoolSemiring.finset_prod_eq_one_iff] at hp
      intro a ha; have hfa := hp a ha; rw [ih, BoolSemiring.compl_eq_one_iff] at hfa; exact hfa
  | forall_ x φ ih =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    rcases BoolSemiring.eq_zero_or_eq_one
        (∑ a : A, φ.nnfNeg.eval .ordered π (Function.update s x a)) with hs | hs
    · rw [hs]; symm
      rw [BoolSemiring.compl_eq_zero_iff, BoolSemiring.finset_prod_eq_one_iff]
      rw [finset_sum_eq_zero_iff_of_positive] at hs
      intro a ha; have hfa := hs a ha; rw [ih, BoolSemiring.compl_eq_zero_iff] at hfa; exact hfa
    · rw [hs]; symm
      rw [BoolSemiring.compl_eq_one_iff, finset_prod_eq_zero_iff_of_positive]
      rw [BoolSemiring.finset_sum_eq_one_iff] at hs
      rcases hs with ⟨a, ha, hfa⟩
      rw [ih, BoolSemiring.compl_eq_one_iff] at hfa
      exact ⟨a, ha, hfa⟩
  | cmp _ hop _ _ => exact False.elim hop

/-- Over model-defining `BoolSemiring`-interpretations, comparison operators can be eliminated
without changing semantics or free variables. -/
theorem fo_equiv_fo_full_bool_of_modelDefining {τ : RelVocab} {O : Set RelOp}
    (φ : FOFormula τ O) :
    KEquivMD (K := BoolSemiring) .ordered φ φ.elimCmpBool ∧
    φ.elimCmpBool.freeVars = φ.freeVars := by
  refine ⟨fun n π s hmd => ?_, φ.freeVars_elimCmpBool⟩
  induction φ generalizing s with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [FOFormula.elimCmpBool, FOFormula.eval, ih1 s, ih2 s]
  | or _ _ ih1 ih2 => simp [FOFormula.elimCmpBool, FOFormula.eval, ih1 s, ih2 s]
  | exists_ _ _ ih =>
    simp only [FOFormula.elimCmpBool, FOFormula.eval]
    exact Finset.sum_congr rfl fun _ _ => ih _
  | forall_ _ _ ih =>
    simp only [FOFormula.elimCmpBool, FOFormula.eval]
    exact Finset.prod_congr rfl fun _ _ => ih _
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [FOFormula.elimCmpBool, FOFormula.eval]
    rw [ih1 s, ih2 s]
    cases op <;>
      simp only [FOFormula.eval, eval_nnfNeg_bool_of_modelDefining hmd, BranchOrder.relChar] <;>
      rcases BoolSemiring.eq_zero_or_eq_one (φ.elimCmpBool.eval .ordered π s) with h1 | h1 <;>
      rcases BoolSemiring.eq_zero_or_eq_one (ψ.elimCmpBool.eval .ordered π s) with h2 | h2 <;>
      simp [h1, h2]

/-- Without the model-defining hypothesis, equality comparison adds genuine expressive power over
`BoolSemiring`: `(∀ x P(x)) = (∀ x (x ≠ x))` is not equivalent to any comparison-free formula. -/
theorem not_fo_equiv_fo_full_bool_unrestricted :
    let τ : RelVocab := ⟨1, fun _ => 1⟩
    let φ : FOFormula τ Set.univ :=
      .cmp .eq trivial (.forall_ 0 (.relAtom 0 fun _ => 0)) (.forall_ 0 (.neqVar 0 0))
    ¬ ∃ α : FOFormula τ ∅, KEquiv (K := BoolSemiring) .ordered φ α := by
  intro τ φ
  rintro ⟨α, hα⟩
  let π₀ : KInterp τ (Fin 1) BoolSemiring := fun _ => 0
  let π₁ : KInterp τ (Fin 1) BoolSemiring := fun l => if l.pos then 1 else 0
  have hle : ∀ l, π₀ l ≤ π₁ l := fun l => by simp only [π₀, π₁]; split_ifs <;> decide
  have hmono := α.eval_mono_bool hle (fun _ => (0 : Fin 1))
  have h0 : φ.eval .ordered π₀ (fun _ => (0 : Fin 1)) = 1 := by
    simp [φ, FOFormula.eval, BranchOrder.relChar, π₀]
  have h1 : φ.eval .ordered π₁ (fun _ => (0 : Fin 1)) = 0 := by
    simp [φ, FOFormula.eval, BranchOrder.relChar, π₁]
  rw [← hα 1 π₀ (fun _ => 0), ← hα 1 π₁ (fun _ => 0), h0, h1] at hmono
  exact absurd hmono (by decide)

end CslibFrontier.Logics.FirstOrder.SemiringSemantics
