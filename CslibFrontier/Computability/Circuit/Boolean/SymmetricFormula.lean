module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Multiset.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Sum
import Mathlib.Tactic.Linarith

/-!
# Unordered AC and TC Formulas and Group-Invariant Formula Complexity

This module formalizes unordered Boolean formulas up to tree isomorphism over arbitrary variable
index types `ι` in both the alternating-circuit basis (`ACFormula`, unbounded fan-in AND/OR gates)
and the threshold-circuit basis (`TCFormula`, unbounded fan-in non-strict MAJ gates), together with
negations on literals and constants (`Leaf`).

It develops:
* The coordinate-permutation action `permActInput` of `Equiv.Perm ι` on Boolean assignments,
  invariant domains (`IsDomainInvariant`), function stabilizers (`funcStab`), and syntactic formula
  actions (`Leaf.act`, `TCFormula.act`, `ACFormula.act`).
* The equivariant padding simulation `ACFormula.toTCFormula` of AC formulas by TC formulas
  preserving depth, leaf size, evaluation, and subgroup invariance.
* Equivariant leaf substitution (`TCFormula.substLeaf`) between variable index types.
* Group-invariant formula size complexity measures `tcFormulaSizeBounded`, `tcFormulaSize`,
  `acFormulaSizeBounded`, and `acFormulaSize`, with monotonicity and simulation comparisons.
-/

namespace CslibFrontier.Computability.Circuit.Boolean

public section

/-! ### Coordinate-permutation action on Boolean assignments and functions -/

/-- Left action of `Equiv.Perm ι` on Boolean inputs `ι → Bool` by `(π • x) i = x (π⁻¹ i)`. -/
@[expose] def permActInput {ι : Type*} (π : Equiv.Perm ι) (x : ι → Bool) : ι → Bool :=
  fun i => x (π⁻¹ i)

@[simp] theorem permActInput_one {ι : Type*} (x : ι → Bool) :
    permActInput (1 : Equiv.Perm ι) x = x := rfl

theorem permActInput_mul {ι : Type*} (π σ : Equiv.Perm ι) (x : ι → Bool) :
    permActInput (π * σ) x = permActInput π (permActInput σ x) := by
  funext i
  simp [permActInput, Equiv.Perm.mul_apply]

theorem permActInput_inv_cancel {ι : Type*} (π : Equiv.Perm ι) (x : ι → Bool) :
    permActInput π⁻¹ (permActInput π x) = x := by
  rw [← permActInput_mul, inv_mul_cancel, permActInput_one]

theorem permActInput_cancel_inv {ι : Type*} (π : Equiv.Perm ι) (x : ι → Bool) :
    permActInput π (permActInput π⁻¹ x) = x := by
  rw [← permActInput_mul, mul_inv_cancel, permActInput_one]

/-- A subset `Ω ⊆ (ι → Bool)` is `Q`-invariant if `permActInput π x ∈ Ω` for all `π ∈ Q`,
`x ∈ Ω`. -/
@[expose] def IsDomainInvariant {ι : Type*} (Q : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) : Prop :=
  ∀ π ∈ Q, ∀ x ∈ Ω, permActInput π x ∈ Ω

/-- The `Q`-stabilizer of a function `f : (ι → Bool) → α` on a `Q`-invariant domain `Ω`. -/
def funcStab {ι α : Type*} (Q : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInvariant Q Ω) (f : (ι → Bool) → α) : Subgroup Q where
  carrier := { q : Q | ∀ x ∈ Ω, f (permActInput q.1 x) = f x }
  mul_mem' := by
    intro q₁ q₂ hq₁ hq₂ x hx
    change f (permActInput (q₁.1 * q₂.1) x) = f x
    rw [permActInput_mul, hq₁ _ (hΩ q₂.1 q₂.2 x hx), hq₂ x hx]
  one_mem' := by
    intro x _
    simp
  inv_mem' := by
    intro q hq x hx
    have h1 := hq (permActInput q.1⁻¹ x) (hΩ q.1⁻¹ (Q.inv_mem q.2) x hx)
    rw [permActInput_cancel_inv] at h1
    exact h1.symm

@[simp] theorem mem_funcStab {ι α : Type*} {Q : Subgroup (Equiv.Perm ι)} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInvariant Q Ω} {f : (ι → Bool) → α} {q : Q} :
    q ∈ funcStab Q Ω hΩ f ↔ ∀ x ∈ Ω, f (permActInput q.1 x) = f x :=
  Iff.rfl

theorem mem_funcStab_inv_iff {ι α : Type*} {Q : Subgroup (Equiv.Perm ι)} {Ω : Set (ι → Bool)}
    {hΩ : IsDomainInvariant Q Ω} {f : (ι → Bool) → α} {q : Q} :
    q ∈ funcStab Q Ω hΩ f ↔ ∀ x ∈ Ω, f (permActInput q.1⁻¹ x) = f x := by
  constructor
  · intro h
    exact (funcStab Q Ω hΩ f).inv_mem h
  · intro h
    have h' : q⁻¹ ∈ funcStab Q Ω hΩ f := h
    simpa using (funcStab Q Ω hΩ f).inv_mem h'

/-! ### Formula leaves -/

/-- A leaf of an AC or TC formula: either a Boolean constant or a positive/negative literal over
variable index type `ι`. -/
inductive Leaf (ι : Type*) where
  | const (b : Bool)
  | lit (i : ι) (pos : Bool)
  deriving DecidableEq

namespace Leaf

variable {ι : Type*}

/-- Evaluate a leaf on a Boolean assignment `x : ι → Bool`. -/
@[expose] def eval : Leaf ι → (ι → Bool) → Bool
  | const b, _ => b
  | lit i pos, x => if pos then x i else !(x i)

/-- Leaf size: `0` for constants, `1` for literals. -/
@[expose] def size : Leaf ι → ℕ
  | const _ => 0
  | lit _ _ => 1

/-- Negate a leaf. -/
@[expose] def neg : Leaf ι → Leaf ι
  | const b => const (!b)
  | lit i pos => lit i (!pos)

/-- Relabel variable indices in a leaf by a permutation `π : Equiv.Perm ι`. -/
@[expose] def act (π : Equiv.Perm ι) : Leaf ι → Leaf ι
  | const b => const b
  | lit i pos => lit (π i) pos

@[simp] theorem eval_const (b : Bool) (x : ι → Bool) : (const b).eval x = b := rfl
@[simp] theorem eval_lit (i : ι) (pos : Bool) (x : ι → Bool) :
    (lit i pos).eval x = if pos then x i else !(x i) := rfl
@[simp] theorem size_const (b : Bool) : (const b : Leaf ι).size = 0 := rfl
@[simp] theorem size_lit (i : ι) (pos : Bool) : (lit i pos).size = 1 := rfl

@[simp] theorem eval_neg (l : Leaf ι) (x : ι → Bool) : l.neg.eval x = !(l.eval x) := by
  cases l with
  | const b => rfl
  | lit i pos => cases pos <;> simp [neg, eval]

@[simp] theorem size_neg (l : Leaf ι) : l.neg.size = l.size := by
  cases l <;> rfl

@[simp] theorem act_one (l : Leaf ι) : act (1 : Equiv.Perm ι) l = l := by
  cases l <;> rfl

theorem act_mul (π σ : Equiv.Perm ι) (l : Leaf ι) :
    act (π * σ) l = act π (act σ l) := by
  cases l <;> rfl

@[simp] theorem size_act (π : Equiv.Perm ι) (l : Leaf ι) : (act π l).size = l.size := by
  cases l <;> rfl

theorem eval_act (π : Equiv.Perm ι) (l : Leaf ι) (x : ι → Bool) :
    (act π l).eval x = l.eval (permActInput π⁻¹ x) := by
  cases l with
  | const b => rfl
  | lit i pos => simp [act, eval, permActInput]

@[simp] theorem act_const (π : Equiv.Perm ι) (b : Bool) :
    act π (const b) = const b := rfl

@[simp] theorem act_lit (π : Equiv.Perm ι) (i : ι) (pos : Bool) :
    act π (lit i pos) = lit (π i) pos := rfl

theorem act_neg (π : Equiv.Perm ι) (l : Leaf ι) : act π l.neg = (act π l).neg := by
  cases l <;> rfl

end Leaf

/-! ### Unordered TC formulas of depth at most `d` -/

/-- Unordered TC formulas of depth at most `d` over variable set `ι` (labeled rooted trees up to
isomorphism): depth `0` is a leaf, and depth `d + 1` is either a leaf or a MAJ gate whose
children form a multiset of depth-`≤ d` TC formulas. -/
abbrev TCFormula (ι : Type*) : ℕ → Type _
  | 0 => Leaf ι
  | d + 1 => Leaf ι ⊕ Multiset (TCFormula ι d)

namespace TCFormula

variable {ι : Type*}

/-- Embed a leaf into depth `d`. -/
@[expose] def ofLeaf : {d : ℕ} → Leaf ι → TCFormula ι d
  | 0, l => l
  | _ + 1, l => Sum.inl l

/-- Constant TC formula at depth `d`. -/
@[expose] def const {d : ℕ} (b : Bool) : TCFormula ι d := ofLeaf (.const b)

/-- Literal TC formula at depth `d`. -/
@[expose] def lit {d : ℕ} (i : ι) (pos : Bool) : TCFormula ι d := ofLeaf (.lit i pos)

/-- MAJ gate over a multiset of depth-`≤ d` TC formulas. -/
@[expose] def maj {d : ℕ} (s : Multiset (TCFormula ι d)) : TCFormula ι (d + 1) := Sum.inr s

/-- Leaf size (number of literal leaves) of a TC formula. -/
@[expose] def size : {d : ℕ} → TCFormula ι d → ℕ
  | 0, l => Leaf.size l
  | _ + 1, Sum.inl l => Leaf.size l
  | _ + 1, Sum.inr s => (s.map size).sum

/-- Evaluation of a TC formula under non-strict majority (`s.card ≤ 2 * trues`). -/
@[expose] def eval : {d : ℕ} → TCFormula ι d → (ι → Bool) → Bool
  | 0, l, x => Leaf.eval l x
  | _ + 1, Sum.inl l, x => Leaf.eval l x
  | _ + 1, Sum.inr s, x => decide (s.card ≤ 2 * (s.filter (fun ψ => eval ψ x)).card)

/-- Coordinate-permutation action on TC formulas of depth at most `d`. -/
@[expose] def act (π : Equiv.Perm ι) : {d : ℕ} → TCFormula ι d → TCFormula ι d
  | 0, l => Leaf.act π l
  | _ + 1, Sum.inl l => Sum.inl (Leaf.act π l)
  | _ + 1, Sum.inr s => Sum.inr (s.map (act π))

/-- Canonical embedding of depth-`≤ d` TC formulas into depth-`≤ d + 1`. -/
@[expose] def lift : {d : ℕ} → TCFormula ι d → TCFormula ι (d + 1)
  | 0, l => Sum.inl l
  | _ + 1, Sum.inl l => Sum.inl l
  | _ + 1, Sum.inr s => Sum.inr (s.map lift)

@[simp] theorem eval_zero (l : Leaf ι) (x : ι → Bool) :
    eval (d := 0) l x = Leaf.eval l x := rfl

@[simp] theorem act_zero (π : Equiv.Perm ι) (l : Leaf ι) :
    act (d := 0) π l = Leaf.act π l := rfl

@[simp] theorem eval_inl {d : ℕ} (l : Leaf ι) (x : ι → Bool) :
    eval (d := d + 1) (Sum.inl l) x = Leaf.eval l x := rfl

@[simp] theorem eval_inr {d : ℕ} (s : Multiset (TCFormula ι d)) (x : ι → Bool) :
    eval (d := d + 1) (Sum.inr s) x =
      decide (s.card ≤ 2 * (s.filter (fun ψ => eval ψ x)).card) := rfl

@[simp] theorem act_inl {d : ℕ} (π : Equiv.Perm ι) (l : Leaf ι) :
    act (d := d + 1) π (Sum.inl l) = Sum.inl (Leaf.act π l) := rfl

@[simp] theorem act_inr {d : ℕ} (π : Equiv.Perm ι) (s : Multiset (TCFormula ι d)) :
    act (d := d + 1) π (Sum.inr s) = Sum.inr (s.map (act π)) := rfl

@[simp] theorem act_one : {d : ℕ} → (φ : TCFormula ι d) → act (1 : Equiv.Perm ι) φ = φ
  | 0, l => Leaf.act_one l
  | _ + 1, Sum.inl l => congrArg Sum.inl (Leaf.act_one l)
  | _ + 1, Sum.inr s => by
    simp only [act, Sum.inr.injEq]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl (fun ψ _ => act_one ψ)

theorem act_mul (π σ : Equiv.Perm ι) :
    {d : ℕ} → (φ : TCFormula ι d) → act (π * σ) φ = act π (act σ φ)
  | 0, l => Leaf.act_mul π σ l
  | _ + 1, Sum.inl l => congrArg Sum.inl (Leaf.act_mul π σ l)
  | _ + 1, Sum.inr s => by
    simp only [act, Sum.inr.injEq, Multiset.map_map]
    exact Multiset.map_congr rfl (fun ψ _ => act_mul π σ ψ)

theorem act_inv_cancel {d : ℕ} (π : Equiv.Perm ι) (φ : TCFormula ι d) :
    act π⁻¹ (act π φ) = φ := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_cancel_inv {d : ℕ} (π : Equiv.Perm ι) (φ : TCFormula ι d) :
    act π (act π⁻¹ φ) = φ := by
  rw [← act_mul, mul_inv_cancel, act_one]

@[simp] theorem size_ofLeaf {d : ℕ} (l : Leaf ι) : size (ofLeaf (d := d) l) = l.size := by
  cases d <;> rfl

@[simp] theorem eval_ofLeaf {d : ℕ} (l : Leaf ι) (x : ι → Bool) :
    eval (ofLeaf (d := d) l) x = l.eval x := by
  cases d <;> rfl

@[simp] theorem act_ofLeaf {d : ℕ} (π : Equiv.Perm ι) (l : Leaf ι) :
    act π (ofLeaf (d := d) l) = ofLeaf (l.act π) := by
  cases d <;> rfl

@[simp] theorem size_const {d : ℕ} (b : Bool) : size (const (ι := ι) (d := d) b) = 0 :=
  size_ofLeaf (.const b)

@[simp] theorem eval_const {d : ℕ} (b : Bool) (x : ι → Bool) :
    eval (const (d := d) b) x = b :=
  eval_ofLeaf (.const b) x

@[simp] theorem act_const {d : ℕ} (π : Equiv.Perm ι) (b : Bool) :
    act π (const (d := d) b) = const b :=
  act_ofLeaf π (.const b)

@[simp] theorem size_lit {d : ℕ} (i : ι) (pos : Bool) : size (lit (d := d) i pos) = 1 :=
  size_ofLeaf (.lit i pos)

@[simp] theorem eval_lit {d : ℕ} (i : ι) (pos : Bool) (x : ι → Bool) :
    eval (lit (d := d) i pos) x = if pos then x i else !(x i) :=
  eval_ofLeaf (.lit i pos) x

@[simp] theorem act_lit {d : ℕ} (π : Equiv.Perm ι) (i : ι) (pos : Bool) :
    act π (lit (d := d) i pos) = lit (π i) pos :=
  act_ofLeaf π (.lit i pos)

@[simp] theorem size_maj {d : ℕ} (s : Multiset (TCFormula ι d)) :
    size (maj s) = (s.map size).sum := rfl

@[simp] theorem eval_maj {d : ℕ} (s : Multiset (TCFormula ι d)) (x : ι → Bool) :
    eval (maj s) x = decide (s.card ≤ 2 * (s.filter (fun ψ => eval ψ x)).card) := rfl

@[simp] theorem act_maj {d : ℕ} (π : Equiv.Perm ι) (s : Multiset (TCFormula ι d)) :
    act π (maj s) = maj (s.map (act π)) := rfl

@[simp] theorem size_act (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : TCFormula ι d) → size (act π φ) = size φ
  | 0, l => Leaf.size_act π l
  | _ + 1, Sum.inl l => Leaf.size_act π l
  | _ + 1, Sum.inr s => by
    simp only [act, size, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun ψ _ => size_act π ψ)

theorem eval_act (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : TCFormula ι d) → (x : ι → Bool) →
      eval (act π φ) x = eval φ (permActInput π⁻¹ x)
  | 0, l, x => Leaf.eval_act π l x
  | _ + 1, Sum.inl l, x => Leaf.eval_act π l x
  | _ + 1, Sum.inr s, x => by
    simp only [act, eval, Multiset.card_map]
    congr 2
    rw [Multiset.filter_map, Multiset.card_map]
    congr 2
    exact Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_act π ψ x])

theorem size_lift : {d : ℕ} → (φ : TCFormula ι d) → size (lift φ) = size φ
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | _ + 1, Sum.inr s => by
    simp only [lift, size, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun ψ _ => size_lift ψ)

theorem eval_lift : {d : ℕ} → (φ : TCFormula ι d) → (x : ι → Bool) →
    eval (lift φ) x = eval φ x
  | 0, _, _ => rfl
  | _ + 1, Sum.inl _, _ => rfl
  | _ + 1, Sum.inr s, x => by
    simp only [lift, eval, Multiset.card_map]
    congr 2
    rw [Multiset.filter_map, Multiset.card_map]
    congr 2
    exact Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_lift ψ x])

theorem lift_act (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : TCFormula ι d) → lift (act π φ) = act π (lift φ)
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | _ + 1, Sum.inr s => by
    simp only [act, lift, Sum.inr.injEq, Multiset.map_map]
    exact Multiset.map_congr rfl (fun ψ _ => lift_act π ψ)

/-- Substitute each variable `i : ι₁` by a leaf `α i : Leaf ι₂` inside a `TCFormula`. -/
@[expose] def substLeaf {ι₁ ι₂ : Type*} (α : ι₁ → Leaf ι₂) :
    ∀ {d : ℕ}, TCFormula ι₁ d → TCFormula ι₂ d
  | 0, Leaf.const b => Leaf.const b
  | 0, Leaf.lit i pos => if pos then α i else Leaf.neg (α i)
  | _ + 1, Sum.inl l => Sum.inl (substLeaf α (d := 0) l)
  | _ + 1, Sum.inr s => Sum.inr (s.map (substLeaf α))

theorem size_substLeaf {ι₁ ι₂ : Type*} (α : ι₁ → Leaf ι₂) :
    ∀ {d : ℕ} (φ : TCFormula ι₁ d), (substLeaf α φ).size ≤ φ.size
  | 0, Leaf.const _ => by simp only [substLeaf]; exact le_rfl
  | 0, Leaf.lit i pos => by
    simp only [substLeaf]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, size, Leaf.size_neg]
      cases α i <;> simp [Leaf.size]
    · simp only [↓reduceIte, size]
      cases α i <;> simp [Leaf.size]
  | _ + 1, Sum.inl l => by
    simp only [substLeaf, size]
    exact size_substLeaf α (d := 0) l
  | d + 1, Sum.inr s => by
    simp only [substLeaf, size, Multiset.map_map, Function.comp_def]
    refine Multiset.induction_on s (by simp) fun ψ t ih => ?_
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_le_add (size_substLeaf α ψ) ih

theorem eval_substLeaf {ι₁ ι₂ : Type*} (α : ι₁ → Leaf ι₂)
    (x : ι₁ → Bool) (y : ι₂ → Bool) (hxy : ∀ i : ι₁, (α i).eval y = x i) :
    ∀ {d : ℕ} (φ : TCFormula ι₁ d), (substLeaf α φ).eval y = φ.eval x
  | 0, Leaf.const _ => by simp [substLeaf, eval]
  | 0, Leaf.lit i pos => by
    simp only [substLeaf, eval]
    cases pos
    · simp [Leaf.eval_neg, hxy i]
    · simp [hxy i]
  | _ + 1, Sum.inl l => by
    simp only [substLeaf, eval]
    exact eval_substLeaf α x y hxy (d := 0) l
  | d + 1, Sum.inr s => by
    simp only [substLeaf, eval, Multiset.card_map]
    refine congrArg (fun n => decide (s.card ≤ 2 * n)) ?_
    rw [Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun ψ _ => by
        rw [Function.comp_apply, eval_substLeaf α x y hxy ψ])

theorem act_substLeaf {ι₁ ι₂ : Type*} (α : ι₁ → Leaf ι₂)
    (π₁ : Equiv.Perm ι₁) (π₂ : Equiv.Perm ι₂)
    (heq : ∀ i : ι₁, Leaf.act π₂ (α i) = α (π₁ i)) :
    ∀ {d : ℕ} (φ : TCFormula ι₁ d),
      act π₂ (substLeaf α φ) = substLeaf α (act π₁ φ)
  | 0, Leaf.const _ => by simp [substLeaf, act, Leaf.act]
  | 0, Leaf.lit i pos => by
    cases pos
    · rw [act]
      change Leaf.act π₂ (substLeaf α (d := 0) (Leaf.lit i false)) =
        substLeaf α (d := 0) (Leaf.lit (π₁ i) false)
      simp only [substLeaf, Bool.false_eq_true, ↓reduceIte, Leaf.act_neg, heq i]
    · rw [act]
      change Leaf.act π₂ (substLeaf α (d := 0) (Leaf.lit i true)) =
        substLeaf α (d := 0) (Leaf.lit (π₁ i) true)
      simp only [substLeaf, ↓reduceIte, heq i]
  | _ + 1, Sum.inl l => by
    simp only [substLeaf, act]
    exact congrArg Sum.inl (act_substLeaf α π₁ π₂ heq (d := 0) l)
  | d + 1, Sum.inr s => by
    simp only [substLeaf, act, Multiset.map_map, Function.comp_def, Sum.inr.injEq]
    refine Multiset.map_congr rfl fun ψ _ => act_substLeaf α π₁ π₂ heq ψ

/-- A TC formula `φ` is `P`-invariant if `act π φ = φ` for all `π ∈ P`. -/
@[expose] def IsInvariant {d : ℕ} (P : Subgroup (Equiv.Perm ι)) (φ : TCFormula ι d) : Prop :=
  ∀ π ∈ P, act π φ = φ

/-- The `Q`-stabilizer of a TC formula `φ`. -/
def stab {d : ℕ} (Q : Subgroup (Equiv.Perm ι)) (φ : TCFormula ι d) : Subgroup Q where
  carrier := { q : Q | act q.1 φ = φ }
  mul_mem' := by
    intro q₁ q₂ h₁ h₂
    change act (q₁.1 * q₂.1) φ = φ
    rw [act_mul, h₂, h₁]
  one_mem' := act_one φ
  inv_mem' := by
    intro q hq
    change act q.1⁻¹ φ = φ
    calc act q.1⁻¹ φ = act q.1⁻¹ (act q.1 φ) := by rw [hq]
      _ = φ := act_inv_cancel q.1 φ

@[simp] theorem mem_stab {d : ℕ} {Q : Subgroup (Equiv.Perm ι)} {φ : TCFormula ι d} {q : Q} :
    q ∈ stab Q φ ↔ act q.1 φ = φ := Iff.rfl

theorem stab_le_evalStab {d : ℕ} (Q : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool))
    (hΩ : IsDomainInvariant Q Ω) (φ : TCFormula ι d) :
    stab Q φ ≤ funcStab Q Ω hΩ (eval φ) := by
  intro q hq
  rw [mem_funcStab_inv_iff]
  intro x _
  rw [← eval_act, hq]

end TCFormula

/-! ### Unordered AC formulas of depth at most `d` -/

/-- Gate type for AC formulas: unbounded fan-in AND or OR. -/
inductive GateKind where
  | and
  | or
  deriving DecidableEq

namespace GateKind

/-- De Morgan dual gate type. -/
@[expose] def dual : GateKind → GateKind
  | and => or
  | or => and

@[simp] theorem dual_dual (g : GateKind) : g.dual.dual = g := by
  cases g <;> rfl

end GateKind

/-- Unordered AC formulas of depth at most `d` over variable set `ι`. -/
abbrev ACFormula (ι : Type*) : ℕ → Type _
  | 0 => Leaf ι
  | d + 1 => Leaf ι ⊕ (GateKind × Multiset (ACFormula ι d))

namespace ACFormula

variable {ι : Type*}

/-- Embed a leaf into depth `d`. -/
@[expose] def ofLeaf : {d : ℕ} → Leaf ι → ACFormula ι d
  | 0, l => l
  | _ + 1, l => Sum.inl l

/-- Constant AC formula at depth `d`. -/
@[expose] def const {d : ℕ} (b : Bool) : ACFormula ι d := ofLeaf (.const b)

/-- Literal AC formula at depth `d`. -/
@[expose] def lit {d : ℕ} (i : ι) (pos : Bool) : ACFormula ι d := ofLeaf (.lit i pos)

/-- Construct an AC gate of kind `g` over a multiset of depth-`≤ d` AC subformulas. -/
@[expose] def gate {d : ℕ} (g : GateKind) (s : Multiset (ACFormula ι d)) : ACFormula ι (d + 1) :=
  Sum.inr (g, s)

/-- Unbounded fan-in AND gate. -/
abbrev andGate {d : ℕ} (s : Multiset (ACFormula ι d)) : ACFormula ι (d + 1) := gate .and s

/-- Unbounded fan-in OR gate. -/
abbrev orGate {d : ℕ} (s : Multiset (ACFormula ι d)) : ACFormula ι (d + 1) := gate .or s

/-- Leaf size of an AC formula. -/
@[expose] def size : {d : ℕ} → ACFormula ι d → ℕ
  | 0, l => Leaf.size l
  | _ + 1, Sum.inl l => Leaf.size l
  | _ + 1, Sum.inr (_, s) => (s.map size).sum

/-- Evaluation of an AC formula (computable via `Multiset.filter`). -/
@[expose] def eval : {d : ℕ} → ACFormula ι d → (ι → Bool) → Bool
  | 0, l, x => Leaf.eval l x
  | _ + 1, Sum.inl l, x => Leaf.eval l x
  | _ + 1, Sum.inr (.and, s), x => decide ((s.filter (fun ψ => !(eval ψ x))).card = 0)
  | _ + 1, Sum.inr (.or, s), x => decide (0 < (s.filter (fun ψ => eval ψ x)).card)

/-- De Morgan negation of an AC formula. -/
@[expose] def neg : {d : ℕ} → ACFormula ι d → ACFormula ι d
  | 0, l => Leaf.neg l
  | _ + 1, Sum.inl l => Sum.inl (Leaf.neg l)
  | _ + 1, Sum.inr (g, s) => Sum.inr (g.dual, s.map neg)

/-- Coordinate-permutation action on AC formulas. -/
@[expose] def act (π : Equiv.Perm ι) : {d : ℕ} → ACFormula ι d → ACFormula ι d
  | 0, l => Leaf.act π l
  | _ + 1, Sum.inl l => Sum.inl (Leaf.act π l)
  | _ + 1, Sum.inr (g, s) => Sum.inr (g, s.map (act π))

/-- Canonical embedding of depth-`≤ d` AC formulas into depth-`≤ d + 1`. -/
@[expose] def lift : {d : ℕ} → ACFormula ι d → ACFormula ι (d + 1)
  | 0, l => Sum.inl l
  | _ + 1, Sum.inl l => Sum.inl l
  | _ + 1, Sum.inr (g, s) => Sum.inr (g, s.map lift)

@[simp] theorem act_one : {d : ℕ} → (φ : ACFormula ι d) → act (1 : Equiv.Perm ι) φ = φ
  | 0, l => Leaf.act_one l
  | _ + 1, Sum.inl l => congrArg Sum.inl (Leaf.act_one l)
  | _ + 1, Sum.inr (_, s) => by
    simp only [act, Sum.inr.injEq, Prod.mk.injEq, true_and]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl (fun ψ _ => act_one ψ)

theorem act_mul (π σ : Equiv.Perm ι) :
    {d : ℕ} → (φ : ACFormula ι d) → act (π * σ) φ = act π (act σ φ)
  | 0, l => Leaf.act_mul π σ l
  | _ + 1, Sum.inl l => congrArg Sum.inl (Leaf.act_mul π σ l)
  | _ + 1, Sum.inr (_, s) => by
    simp only [act, Sum.inr.injEq, Prod.mk.injEq, true_and, Multiset.map_map]
    exact Multiset.map_congr rfl (fun ψ _ => act_mul π σ ψ)

@[simp] theorem size_ofLeaf {d : ℕ} (l : Leaf ι) : size (ofLeaf (d := d) l) = l.size := by
  cases d <;> rfl
@[simp] theorem eval_ofLeaf {d : ℕ} (l : Leaf ι) (x : ι → Bool) :
    eval (ofLeaf (d := d) l) x = l.eval x := by
  cases d <;> rfl
@[simp] theorem act_ofLeaf {d : ℕ} (π : Equiv.Perm ι) (l : Leaf ι) :
    act π (ofLeaf (d := d) l) = ofLeaf (l.act π) := by
  cases d <;> rfl

@[simp] theorem size_const {d : ℕ} (b : Bool) : size (const (ι := ι) (d := d) b) = 0 :=
  size_ofLeaf (.const b)
@[simp] theorem eval_const {d : ℕ} (b : Bool) (x : ι → Bool) :
    eval (const (d := d) b) x = b := eval_ofLeaf (.const b) x
@[simp] theorem act_const {d : ℕ} (π : Equiv.Perm ι) (b : Bool) :
    act π (const (d := d) b) = const b := act_ofLeaf π (.const b)

@[simp] theorem size_lit {d : ℕ} (i : ι) (pos : Bool) : size (lit (d := d) i pos) = 1 :=
  size_ofLeaf (.lit i pos)
@[simp] theorem eval_lit {d : ℕ} (i : ι) (pos : Bool) (x : ι → Bool) :
    eval (lit (d := d) i pos) x = if pos then x i else !(x i) := eval_ofLeaf (.lit i pos) x
@[simp] theorem act_lit {d : ℕ} (π : Equiv.Perm ι) (i : ι) (pos : Bool) :
    act π (lit (d := d) i pos) = lit (π i) pos := act_ofLeaf π (.lit i pos)

@[simp] theorem size_gate {d : ℕ} (g : GateKind) (s : Multiset (ACFormula ι d)) :
    size (gate g s) = (s.map size).sum := rfl
@[simp] theorem act_gate {d : ℕ} (π : Equiv.Perm ι) (g : GateKind)
    (s : Multiset (ACFormula ι d)) : act π (gate g s) = gate g (s.map (act π)) := rfl
@[simp] theorem neg_gate {d : ℕ} (g : GateKind) (s : Multiset (ACFormula ι d)) :
    neg (gate g s) = gate g.dual (s.map neg) := rfl

theorem eval_andGate {d : ℕ} (s : Multiset (ACFormula ι d)) (x : ι → Bool) :
    eval (andGate s) x = true ↔ ∀ ψ ∈ s, eval ψ x = true := by
  simp only [andGate, gate, eval, decide_eq_true_eq, Multiset.card_eq_zero,
    Multiset.eq_zero_iff_forall_notMem, Multiset.mem_filter]
  constructor
  · intro h ψ hψ
    cases hval : eval ψ x with
    | true => rfl
    | false => exact False.elim (h ψ ⟨hψ, by rw [hval]; rfl⟩)
  · intro h ψ ⟨hψ, hneg⟩
    rw [h ψ hψ] at hneg
    exact Bool.noConfusion hneg

theorem eval_orGate {d : ℕ} (s : Multiset (ACFormula ι d)) (x : ι → Bool) :
    eval (orGate s) x = true ↔ ∃ ψ ∈ s, eval ψ x = true := by
  simp only [orGate, gate, eval, decide_eq_true_eq, Multiset.card_pos_iff_exists_mem,
    Multiset.mem_filter]

@[simp] theorem size_act (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : ACFormula ι d) → size (act π φ) = size φ
  | 0, l => Leaf.size_act π l
  | _ + 1, Sum.inl l => Leaf.size_act π l
  | _ + 1, Sum.inr (_, s) => by
    simp only [act, size, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun ψ _ => size_act π ψ)

@[simp] theorem size_neg : {d : ℕ} → (φ : ACFormula ι d) → size (neg φ) = size φ
  | 0, l => Leaf.size_neg l
  | _ + 1, Sum.inl l => Leaf.size_neg l
  | _ + 1, Sum.inr (_, s) => by
    simp only [neg, size, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun ψ _ => size_neg ψ)

theorem eval_neg : {d : ℕ} → (φ : ACFormula ι d) → (x : ι → Bool) → eval (neg φ) x = !(eval φ x)
  | 0, l, x => Leaf.eval_neg l x
  | _ + 1, Sum.inl l, x => Leaf.eval_neg l x
  | _ + 1, Sum.inr (.and, s), x => by
    simp only [neg, GateKind.dual, eval, Multiset.filter_map, Multiset.card_map]
    have hfilt : s.filter ((fun ψ => eval ψ x = true) ∘ neg) =
        s.filter (fun ψ => (!eval ψ x) = true) :=
      Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_neg ψ x])
    rw [hfilt]
    cases (s.filter (fun ψ => (!eval ψ x) = true)).card <;> rfl
  | _ + 1, Sum.inr (.or, s), x => by
    simp only [neg, GateKind.dual, eval, Multiset.filter_map, Multiset.card_map]
    have hfilt : s.filter ((fun ψ => (!eval ψ x) = true) ∘ neg) =
        s.filter (fun ψ => eval ψ x = true) :=
      Multiset.filter_congr (fun ψ _ => by
        simp only [Function.comp_def, eval_neg ψ x, Bool.not_not])
    rw [hfilt]
    cases (s.filter (fun ψ => eval ψ x = true)).card <;> rfl

theorem eval_act (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : ACFormula ι d) → (x : ι → Bool) →
      eval (act π φ) x = eval φ (permActInput π⁻¹ x)
  | 0, l, x => Leaf.eval_act π l x
  | _ + 1, Sum.inl l, x => Leaf.eval_act π l x
  | _ + 1, Sum.inr (.and, s), x => by
    simp only [act, eval, Multiset.filter_map, Multiset.card_map]
    congr 2
    exact congrArg Multiset.card <|
      Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_act π ψ x])
  | _ + 1, Sum.inr (.or, s), x => by
    simp only [act, eval, Multiset.filter_map, Multiset.card_map]
    congr 2
    exact congrArg Multiset.card <|
      Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_act π ψ x])

theorem act_neg (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : ACFormula ι d) → act π (neg φ) = neg (act π φ)
  | 0, l => Leaf.act_neg π l
  | _ + 1, Sum.inl l => congrArg Sum.inl (Leaf.act_neg π l)
  | _ + 1, Sum.inr (_, s) => by
    simp only [act, neg, Sum.inr.injEq, Prod.mk.injEq, true_and, Multiset.map_map]
    exact Multiset.map_congr rfl (fun ψ _ => act_neg π ψ)

/-- An AC formula of depth at most `d` is alternating with top gate `g` (`Σ_d` for `.or`,
`Π_d` for `.and`). -/
@[expose] def IsAlternating : {d : ℕ} → GateKind → ACFormula ι d → Prop
  | 0, _, _ => True
  | _ + 1, _, Sum.inl _ => True
  | _ + 1, g, Sum.inr (g', s) => g' = g ∧ ∀ ψ ∈ s, IsAlternating g.dual ψ

/-- `Σ_d` alternating AC formulas (top gate OR, depth at most `d`). -/
abbrev IsSigma {d : ℕ} (φ : ACFormula ι d) : Prop := IsAlternating .or φ

/-- `Π_d` alternating AC formulas (top gate AND, depth at most `d`). -/
abbrev IsPi {d : ℕ} (φ : ACFormula ι d) : Prop := IsAlternating .and φ

theorem IsAlternating.neg :
    {d : ℕ} → {g : GateKind} → {φ : ACFormula ι d} →
      IsAlternating g φ → IsAlternating g.dual (ACFormula.neg φ)
  | 0, _, _, _ => trivial
  | _ + 1, _, Sum.inl _, _ => trivial
  | _ + 1, g, Sum.inr (g', s), ⟨hg, hsub⟩ => by
    subst hg
    refine ⟨rfl, ?_⟩
    intro ψ hψ
    rcases Multiset.mem_map.mp hψ with ⟨ξ, hξ, rfl⟩
    have h := (hsub ξ hξ).neg
    simpa [GateKind.dual_dual] using h

/-- An AC formula `φ` is `P`-invariant if `act π φ = φ` for all `π ∈ P`. -/
@[expose] def IsInvariant {d : ℕ} (P : Subgroup (Equiv.Perm ι)) (φ : ACFormula ι d) : Prop :=
  ∀ π ∈ P, act π φ = φ

/-! ### Simulation of AC formulas by TC formulas -/

/-- Translate a depth-`≤ d` AC formula into an equivariant depth-`≤ d` TC formula with the exact
same leaf size and evaluation (padding AND gates with `const false` and OR gates with
`const true`). -/
@[expose] def toTCFormula : {d : ℕ} → ACFormula ι d → TCFormula ι d
  | 0, l => l
  | _ + 1, Sum.inl l => Sum.inl l
  | _ + 1, Sum.inr (.and, s) =>
    let ts := s.map toTCFormula
    TCFormula.maj (ts + Multiset.replicate ts.card (TCFormula.const false))
  | _ + 1, Sum.inr (.or, s) =>
    let ts := s.map toTCFormula
    if s.card = 0 then TCFormula.const false
    else TCFormula.maj (ts + Multiset.replicate (ts.card - 1) (TCFormula.const true))

@[simp] theorem size_toTCFormula :
    {d : ℕ} → (φ : ACFormula ι d) → TCFormula.size (toTCFormula φ) = size φ
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | _ + 1, Sum.inr (.and, s) => by
    simp only [toTCFormula, TCFormula.size_maj, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, TCFormula.size_const, Multiset.sum_replicate, nsmul_zero, add_zero,
      Multiset.map_map, Function.comp_def, size]
    congr 1
    exact Multiset.map_congr rfl (fun ψ _ => size_toTCFormula ψ)
  | _ + 1, Sum.inr (.or, s) => by
    simp only [toTCFormula]
    split_ifs with hs
    · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs
      subst hs0
      simp [size]
    · simp only [TCFormula.size_maj, Multiset.map_add, Multiset.sum_add,
        Multiset.map_replicate, TCFormula.size_const, Multiset.sum_replicate, nsmul_zero, add_zero,
        Multiset.map_map, Function.comp_def, size]
      congr 1
      exact Multiset.map_congr rfl (fun ψ _ => size_toTCFormula ψ)

@[simp] theorem eval_toTCFormula :
    {d : ℕ} → (φ : ACFormula ι d) → (x : ι → Bool) →
      TCFormula.eval (toTCFormula φ) x = eval φ x
  | 0, _, _ => rfl
  | _ + 1, Sum.inl _, _ => rfl
  | d + 1, Sum.inr (.and, s), x => by
    simp only [toTCFormula, TCFormula.eval_maj, Multiset.card_add,
      Multiset.card_replicate, Multiset.filter_add]
    have hrep : (Multiset.replicate (s.map toTCFormula).card
        (TCFormula.const (d := d) false)).filter (fun ψ => TCFormula.eval ψ x) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro ψ hψ
      rcases Multiset.mem_filter.mp hψ with ⟨hmem, hev⟩
      rw [(Multiset.mem_replicate.mp hmem).2, TCFormula.eval_const] at hev
      exact Bool.noConfusion hev
    rw [hrep, Multiset.card_zero, add_zero, Multiset.card_map, Multiset.filter_map,
      Multiset.card_map]
    apply Bool.eq_iff_iff.mpr
    rw [show Sum.inr (GateKind.and, s) = andGate s from rfl, eval_andGate]
    simp only [decide_eq_true_eq]
    have hfilt : s.filter ((fun ψ : TCFormula ι d => TCFormula.eval ψ x = true) ∘ toTCFormula) =
        s.filter (fun ψ => eval ψ x = true) :=
      Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_toTCFormula ψ x])
    rw [hfilt]
    have hle : (s.filter (fun ψ => eval ψ x = true)).card ≤ s.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    constructor
    · intro hcard ψ hψ
      have heq : (s.filter (fun ψ => eval ψ x = true)).card = s.card := by omega
      have hfs : s.filter (fun ξ => eval ξ x = true) = s :=
        Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (le_of_eq heq.symm)
      rw [← hfs] at hψ
      exact (Multiset.mem_filter.mp hψ).2
    · intro hall
      have hfs : s.filter (fun ψ => eval ψ x = true) = s :=
        Multiset.filter_eq_self.mpr (fun ψ hψ => hall ψ hψ)
      rw [hfs]
      omega
  | d + 1, Sum.inr (.or, s), x => by
    simp only [toTCFormula]
    split_ifs with hs
    · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs
      subst hs0
      simp [eval]
    · simp only [TCFormula.eval_maj, Multiset.card_add,
        Multiset.card_replicate, Multiset.filter_add, Multiset.card_map]
      have hrep : (Multiset.replicate (s.card - 1)
          (TCFormula.const (d := d) true)).filter (fun ψ => TCFormula.eval ψ x) =
          Multiset.replicate (s.card - 1) (TCFormula.const true) := by
        apply Multiset.filter_eq_self.mpr
        intro ψ hψ
        rw [(Multiset.mem_replicate.mp hψ).2]
        exact TCFormula.eval_const true x
      rw [hrep, Multiset.card_replicate, Multiset.filter_map, Multiset.card_map]
      apply Bool.eq_iff_iff.mpr
      rw [show Sum.inr (GateKind.or, s) = orGate s from rfl, eval_orGate]
      simp only [decide_eq_true_eq]
      have hfilt : s.filter ((fun ψ : TCFormula ι d => TCFormula.eval ψ x = true) ∘ toTCFormula) =
          s.filter (fun ψ => eval ψ x = true) :=
        Multiset.filter_congr (fun ψ _ => by simp only [Function.comp_def, eval_toTCFormula ψ x])
      rw [hfilt]
      have hpos : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr hs
      constructor
      · intro hcard
        have hpos' : 0 < (s.filter (fun ψ => eval ψ x = true)).card := by omega
        obtain ⟨ψ, hψ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos'
        exact ⟨ψ, (Multiset.mem_filter.mp hψ).1, (Multiset.mem_filter.mp hψ).2⟩
      · rintro ⟨ψ, hψ, hval⟩
        have hmem : ψ ∈ s.filter (fun ψ => eval ψ x = true) := Multiset.mem_filter.mpr ⟨hψ, hval⟩
        have hpos' : 1 ≤ (s.filter (fun ψ => eval ψ x = true)).card :=
          Nat.one_le_iff_ne_zero.mpr (Multiset.card_pos_iff_exists_mem.mpr ⟨ψ, hmem⟩).ne'
        omega

theorem toTCFormula_act (π : Equiv.Perm ι) :
    {d : ℕ} → (φ : ACFormula ι d) → toTCFormula (act π φ) = TCFormula.act π (toTCFormula φ)
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | _ + 1, Sum.inr (.and, s) => by
    simp only [act, toTCFormula, TCFormula.act_maj, Multiset.map_add,
      Multiset.map_replicate, TCFormula.act_const, Multiset.card_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun ψ _ => toTCFormula_act π ψ)
  | _ + 1, Sum.inr (.or, s) => by
    simp only [act, toTCFormula, Multiset.card_map]
    split_ifs
    · exact (TCFormula.act_const π false).symm
    · simp only [TCFormula.act_maj, Multiset.map_add, Multiset.map_replicate,
        TCFormula.act_const, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl (fun ψ _ => toTCFormula_act π ψ)

theorem IsInvariant.toTCFormula {d : ℕ} {P : Subgroup (Equiv.Perm ι)} {φ : ACFormula ι d}
    (hφ : IsInvariant P φ) : TCFormula.IsInvariant P (toTCFormula φ) := by
  intro π hπ
  rw [← toTCFormula_act, hφ π hπ]

end ACFormula

/-! ### `P`-invariant formula complexity measures -/

/-- Minimum size of a `P`-invariant TC formula of depth at most `d` computing `f` on `Ω`. -/
noncomputable def tcFormulaSizeBounded {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) : ENat :=
  sInf { n : ENat | ∃ φ : TCFormula ι d,
    TCFormula.IsInvariant P φ ∧ (∀ x ∈ Ω, TCFormula.eval φ x = f x) ∧
      (TCFormula.size φ : ENat) = n }

/-- Minimum size of an unrestricted-depth `P`-invariant TC formula computing `f` on `Ω`. -/
noncomputable def tcFormulaSize {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) : ENat :=
  sInf { n : ENat | ∃ d : ℕ, ∃ φ : TCFormula ι d,
    TCFormula.IsInvariant P φ ∧ (∀ x ∈ Ω, TCFormula.eval φ x = f x) ∧
      (TCFormula.size φ : ENat) = n }

/-- Minimum size of a `P`-invariant AC formula of depth at most `d` computing `f` on `Ω`. -/
noncomputable def acFormulaSizeBounded {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) : ENat :=
  sInf { n : ENat | ∃ φ : ACFormula ι d,
    ACFormula.IsInvariant P φ ∧ (∀ x ∈ Ω, ACFormula.eval φ x = f x) ∧
      (ACFormula.size φ : ENat) = n }

/-- Minimum size of an unrestricted-depth `P`-invariant AC formula computing `f` on `Ω`. -/
noncomputable def acFormulaSize {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) : ENat :=
  sInf { n : ENat | ∃ d : ℕ, ∃ φ : ACFormula ι d,
    ACFormula.IsInvariant P φ ∧ (∀ x ∈ Ω, ACFormula.eval φ x = f x) ∧
      (ACFormula.size φ : ENat) = n }

theorem tcFormulaSizeBounded_le_acFormulaSizeBounded {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) :
    tcFormulaSizeBounded P Ω f d ≤ acFormulaSizeBounded P Ω f d := by
  apply sInf_le_sInf
  rintro n ⟨φ, hinv, heval, hsize⟩
  exact ⟨ACFormula.toTCFormula φ, ACFormula.IsInvariant.toTCFormula hinv,
    fun x hx => by rw [ACFormula.eval_toTCFormula, heval x hx],
    by rw [ACFormula.size_toTCFormula, hsize]⟩

theorem tcFormulaSize_le_acFormulaSize {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) :
    tcFormulaSize P Ω f ≤ acFormulaSize P Ω f := by
  apply sInf_le_sInf
  rintro n ⟨d, φ, hinv, heval, hsize⟩
  exact ⟨d, ACFormula.toTCFormula φ, ACFormula.IsInvariant.toTCFormula hinv,
    fun x hx => by rw [ACFormula.eval_toTCFormula, heval x hx],
    by rw [ACFormula.size_toTCFormula, hsize]⟩

theorem tcFormulaSize_le_tcFormulaSizeBounded {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) :
    tcFormulaSize P Ω f ≤ tcFormulaSizeBounded P Ω f d := by
  apply sInf_le_sInf
  rintro n ⟨φ, hinv, heval, hsize⟩
  exact ⟨d, φ, hinv, heval, hsize⟩

theorem tcFormulaSizeBounded_antitone {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) {d : ℕ} :
    tcFormulaSizeBounded P Ω f (d + 1) ≤ tcFormulaSizeBounded P Ω f d := by
  apply sInf_le_sInf
  rintro n ⟨φ, hinv, heval, hsize⟩
  refine ⟨TCFormula.lift φ, fun π hπ => ?_, fun x hx => ?_,
    by rw [TCFormula.size_lift, hsize]⟩
  · rw [← TCFormula.lift_act, hinv π hπ]
  · rw [TCFormula.eval_lift, heval x hx]

theorem tcFormulaSizeBounded_mono {ι : Type*} {P₁ P₂ : Subgroup (Equiv.Perm ι)}
    {Ω₁ Ω₂ : Set (ι → Bool)} (hP : P₁ ≤ P₂) (hΩ : Ω₁ ⊆ Ω₂)
    (f : (ι → Bool) → Bool) (d : ℕ) :
    tcFormulaSizeBounded P₁ Ω₁ f d ≤ tcFormulaSizeBounded P₂ Ω₂ f d := by
  apply sInf_le_sInf
  rintro n ⟨φ, hinv, heval, hsize⟩
  exact ⟨φ, fun π hπ => hinv π (hP hπ), fun x hx => heval x (hΩ hx), hsize⟩

theorem tcFormulaSize_mono {ι : Type*} {P₁ P₂ : Subgroup (Equiv.Perm ι)}
    {Ω₁ Ω₂ : Set (ι → Bool)} (hP : P₁ ≤ P₂) (hΩ : Ω₁ ⊆ Ω₂)
    (f : (ι → Bool) → Bool) :
    tcFormulaSize P₁ Ω₁ f ≤ tcFormulaSize P₂ Ω₂ f := by
  apply sInf_le_sInf
  rintro n ⟨d, φ, hinv, heval, hsize⟩
  exact ⟨d, φ, fun π hπ => hinv π (hP hπ), fun x hx => heval x (hΩ hx), hsize⟩

theorem acFormulaSizeBounded_mono {ι : Type*} {P₁ P₂ : Subgroup (Equiv.Perm ι)}
    {Ω₁ Ω₂ : Set (ι → Bool)} (hP : P₁ ≤ P₂) (hΩ : Ω₁ ⊆ Ω₂)
    (f : (ι → Bool) → Bool) (d : ℕ) :
    acFormulaSizeBounded P₁ Ω₁ f d ≤ acFormulaSizeBounded P₂ Ω₂ f d := by
  apply sInf_le_sInf
  rintro n ⟨φ, hinv, heval, hsize⟩
  exact ⟨φ, fun π hπ => hinv π (hP hπ), fun x hx => heval x (hΩ hx), hsize⟩

theorem acFormulaSize_mono {ι : Type*} {P₁ P₂ : Subgroup (Equiv.Perm ι)}
    {Ω₁ Ω₂ : Set (ι → Bool)} (hP : P₁ ≤ P₂) (hΩ : Ω₁ ⊆ Ω₂)
    (f : (ι → Bool) → Bool) :
    acFormulaSize P₁ Ω₁ f ≤ acFormulaSize P₂ Ω₂ f := by
  apply sInf_le_sInf
  rintro n ⟨d, φ, hinv, heval, hsize⟩
  exact ⟨d, φ, fun π hπ => hinv π (hP hπ), fun x hx => heval x (hΩ hx), hsize⟩

theorem acFormulaSize_le_acFormulaSizeBounded {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) :
    acFormulaSize P Ω f ≤ acFormulaSizeBounded P Ω f d := by
  apply sInf_le_sInf
  rintro n ⟨φ, hinv, heval, hsize⟩
  exact ⟨d, φ, hinv, heval, hsize⟩

theorem tcFormulaSizeBounded_le_of_formula {ι : Type*} {P : Subgroup (Equiv.Perm ι)}
    {Ω : Set (ι → Bool)} {f : (ι → Bool) → Bool} {d : ℕ} (φ : TCFormula ι d)
    (hinv : TCFormula.IsInvariant P φ) (heval : ∀ x ∈ Ω, TCFormula.eval φ x = f x) :
    tcFormulaSizeBounded P Ω f d ≤ (TCFormula.size φ : ENat) :=
  sInf_le ⟨φ, hinv, heval, rfl⟩

theorem acFormulaSizeBounded_le_of_formula {ι : Type*} {P : Subgroup (Equiv.Perm ι)}
    {Ω : Set (ι → Bool)} {f : (ι → Bool) → Bool} {d : ℕ} (φ : ACFormula ι d)
    (hinv : ACFormula.IsInvariant P φ) (heval : ∀ x ∈ Ω, ACFormula.eval φ x = f x) :
    acFormulaSizeBounded P Ω f d ≤ (ACFormula.size φ : ENat) :=
  sInf_le ⟨φ, hinv, heval, rfl⟩

theorem le_tcFormulaSizeBounded {ι : Type*} {P : Subgroup (Equiv.Perm ι)}
    {Ω : Set (ι → Bool)} {f : (ι → Bool) → Bool} {d : ℕ} {m : ENat}
    (h : ∀ φ : TCFormula ι d, TCFormula.IsInvariant P φ →
      (∀ x ∈ Ω, TCFormula.eval φ x = f x) → m ≤ (TCFormula.size φ : ENat)) :
    m ≤ tcFormulaSizeBounded P Ω f d := by
  apply le_sInf
  rintro n ⟨φ, hinv, heval, rfl⟩
  exact h φ hinv heval

theorem le_tcFormulaSize {ι : Type*} {P : Subgroup (Equiv.Perm ι)}
    {Ω : Set (ι → Bool)} {f : (ι → Bool) → Bool} {m : ENat}
    (h : ∀ (d : ℕ) (φ : TCFormula ι d), TCFormula.IsInvariant P φ →
      (∀ x ∈ Ω, TCFormula.eval φ x = f x) → m ≤ (TCFormula.size φ : ENat)) :
    m ≤ tcFormulaSize P Ω f := by
  apply le_sInf
  rintro n ⟨d, φ, hinv, heval, rfl⟩
  exact h d φ hinv heval

end

end CslibFrontier.Computability.Circuit.Boolean
