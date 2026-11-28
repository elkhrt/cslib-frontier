module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Multiset.Count

/-!
# Symmetric Unbounded Fan-In Boolean Formulas

Unordered rooted `AC` (`{AND, OR, NOT}`) and `TC` (`{MAJ, NOT}`) Boolean formulas of bounded depth
up to labeled-tree isomorphism, equipped with variable-relabeling actions of the symmetric group
`Equiv.Perm ι` and subgroup-invariant formula size complexity measures.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.FormulaLeaf`: constant (`0`, `1`)
  or literal (`x_i`, `¬x_i`) leaves.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.ACOp`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.ACFormula`: unordered rooted
  `{AND, OR, NOT}` formulas of depth at most `d` with multiset children.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.TCFormula`: unordered rooted
  `{MAJ, NOT}` formulas of depth at most `d` with multiset children.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.ACFormula.toTCFormula`: exact
  depth-, size-, evaluation-, and permutation-action-preserving simulation of `AC` formulas by
  `TC` formulas via constant padding.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.permActInput`: left permutation
  action on Boolean input assignments.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.invACDepthComplexity`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.invACComplexity`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.invTCDepthComplexity`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.invTCComplexity`: subgroup-invariant
  bounded- and unrestricted-depth `AC`/`TC` formula complexity valued in `ℕ∞`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula

/-- A leaf of a Boolean formula over variable index type `ι`: a constant `0`/`1`, or a positive
or negated input literal `x_i` / `¬x_i`. -/
inductive FormulaLeaf (ι : Type*) where
  /-- A Boolean constant leaf (`0` or `1`). -/
  | const (b : Bool)
  /-- A literal leaf: `lit i true` is `x_i` and `lit i false` is `¬x_i`. -/
  | lit (i : ι) (pos : Bool)
  deriving DecidableEq

namespace FormulaLeaf

variable {ι : Type*}

/-- Evaluation of a leaf on a Boolean assignment `x : ι → Bool`. -/
def eval (x : ι → Bool) : FormulaLeaf ι → Bool
  | .const b => b
  | .lit i true => x i
  | .lit i false => !(x i)

/-- Leaf-size contribution: `0` for constants, `1` for literals. -/
def size : FormulaLeaf ι → ℕ
  | .const _ => 0
  | .lit _ _ => 1

/-- Boolean negation of a leaf. -/
def neg : FormulaLeaf ι → FormulaLeaf ι
  | .const b => .const (!b)
  | .lit i p => .lit i (!p)

/-- Variable relabeling on a leaf. -/
def map {κ : Type*} (f : ι → κ) : FormulaLeaf ι → FormulaLeaf κ
  | .const b => .const b
  | .lit i p => .lit (f i) p

@[simp]
theorem eval_const (x : ι → Bool) (b : Bool) : (const b).eval x = b := by rfl

@[simp]
theorem eval_lit_true (x : ι → Bool) (i : ι) : (lit i true).eval x = x i := by rfl

@[simp]
theorem eval_lit_false (x : ι → Bool) (i : ι) : (lit i false).eval x = !(x i) := by rfl

@[simp]
theorem size_const (b : Bool) : (const b : FormulaLeaf ι).size = 0 := by rfl

@[simp]
theorem size_lit (i : ι) (p : Bool) : (lit i p).size = 1 := by rfl

@[simp]
theorem eval_neg (x : ι → Bool) (l : FormulaLeaf ι) : l.neg.eval x = !(l.eval x) := by
  cases l with
  | const b => rfl
  | lit i p => cases p <;> simp [neg, eval]

@[simp]
theorem size_neg (l : FormulaLeaf ι) : l.neg.size = l.size := by
  cases l <;> rfl

@[simp]
theorem map_id (l : FormulaLeaf ι) : l.map id = l := by
  cases l <;> rfl

@[simp]
theorem map_comp {κ τ : Type*} (g : κ → τ) (f : ι → κ) (l : FormulaLeaf ι) :
    (l.map f).map g = l.map (g ∘ f) := by
  cases l <;> rfl

@[simp]
theorem size_map {κ : Type*} (f : ι → κ) (l : FormulaLeaf ι) : (l.map f).size = l.size := by
  cases l <;> rfl

@[simp]
theorem eval_map {κ : Type*} (f : ι → κ) (x : κ → Bool) (l : FormulaLeaf ι) :
    (l.map f).eval x = l.eval (x ∘ f) := by
  cases l with
  | const b => rfl
  | lit i p => cases p <;> rfl

theorem map_injective {κ : Type*} {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (FormulaLeaf.map f) := by
  intro l₁ l₂ h
  cases l₁ with
  | const b₁ =>
    cases l₂ with
    | const b₂ =>
      simp only [map, const.injEq] at h
      rw [h]
    | lit _ _ => cases h
  | lit i₁ p₁ =>
    cases l₂ with
    | const _ => cases h
    | lit i₂ p₂ =>
      simp only [map, lit.injEq] at h
      rw [hf h.1, h.2]

instance instMulActionPerm : MulAction (Equiv.Perm ι) (FormulaLeaf ι) where
  smul σ l := l.map σ
  one_smul l := l.map_id
  mul_smul σ τ l := by
    change l.map (⇑(σ * τ)) = (l.map τ).map σ
    rw [map_comp]
    rfl

@[simp]
theorem smul_const (σ : Equiv.Perm ι) (b : Bool) :
    σ • (const b : FormulaLeaf ι) = const b := by rfl

@[simp]
theorem smul_lit (σ : Equiv.Perm ι) (i : ι) (p : Bool) :
    σ • lit i p = lit (σ i) p := by rfl

@[simp]
theorem size_smul (σ : Equiv.Perm ι) (l : FormulaLeaf ι) : (σ • l).size = l.size :=
  size_map σ l

theorem eval_smul (σ : Equiv.Perm ι) (l : FormulaLeaf ι) (x : ι → Bool) :
    (σ • l).eval x = l.eval (fun i ↦ x (σ i)) :=
  eval_map σ x l

end FormulaLeaf

/-- Gate type in the unbounded fan-in `AC` basis (`AND` or `OR`). -/
inductive ACOp where
  /-- Unbounded fan-in conjunction. -/
  | and
  /-- Unbounded fan-in disjunction. -/
  | or
  deriving DecidableEq

/-- De Morgan dual of an `AC` gate type. -/
def ACOp.dual : ACOp → ACOp
  | .and => .or
  | .or => .and

@[simp]
theorem ACOp.dual_and : ACOp.dual .and = .or := by rfl

@[simp]
theorem ACOp.dual_or : ACOp.dual .or = .and := by rfl

@[simp]
theorem ACOp.dual_dual (op : ACOp) : op.dual.dual = op := by
  cases op <;> rfl

/-- Unordered rooted `AC` formulas of depth at most `d` over variable index type `ι`
(up to labeled-tree isomorphism), where each gate holds an unordered multiset of children. -/
@[expose] def ACFormula (ι : Type*) : ℕ → Type _
  | 0 => FormulaLeaf ι
  | d + 1 => FormulaLeaf ι ⊕ (ACOp × Multiset (ACFormula ι d))

namespace ACFormula

variable {ι : Type*}

/-- Embed a leaf into `ACFormula ι d`. -/
def ofLeaf : {d : ℕ} → FormulaLeaf ι → ACFormula ι d
  | 0, l => l
  | _ + 1, l => Sum.inl l

/-- Construct a gate formula of depth at most `d + 1`. -/
def gate {d : ℕ} (op : ACOp) (I : Multiset (ACFormula ι d)) : ACFormula ι (d + 1) :=
  Sum.inr (op, I)

/-- Embed an `AC` formula of depth at most `d` into depth at most `d + 1`. -/
def embed : {d : ℕ} → ACFormula ι d → ACFormula ι (d + 1)
  | 0, l => Sum.inl l
  | _ + 1, Sum.inl l => Sum.inl l
  | _ + 1, Sum.inr (op, I) => Sum.inr (op, I.map embed)

/-- Leaf-size (number of literal leaves; constants contribute `0`). -/
def size : {d : ℕ} → ACFormula ι d → ℕ
  | 0, l => FormulaLeaf.size l
  | _ + 1, Sum.inl l => FormulaLeaf.size l
  | _ + 1, Sum.inr (_, I) => (I.map size).sum

/-- Boolean evaluation of an `AC` formula on an input `x : ι → Bool`. -/
noncomputable def eval (x : ι → Bool) : {d : ℕ} → ACFormula ι d → Bool
  | 0, l => FormulaLeaf.eval x l
  | _ + 1, Sum.inl l => FormulaLeaf.eval x l
  | _ + 1, Sum.inr (.and, I) => by classical exact decide (∀ φ ∈ I, eval x φ = true)
  | _ + 1, Sum.inr (.or, I) => by classical exact decide (∃ φ ∈ I, eval x φ = true)

/-- De Morgan negation of an `AC` formula. -/
def neg : {d : ℕ} → ACFormula ι d → ACFormula ι d
  | 0, l => FormulaLeaf.neg l
  | _ + 1, Sum.inl l => Sum.inl (FormulaLeaf.neg l)
  | _ + 1, Sum.inr (op, I) => Sum.inr (op.dual, I.map neg)

/-- Variable relabeling on an `AC` formula. -/
def map {κ : Type*} (f : ι → κ) : {d : ℕ} → ACFormula ι d → ACFormula κ d
  | 0, l => FormulaLeaf.map f l
  | _ + 1, Sum.inl l => Sum.inl (FormulaLeaf.map f l)
  | _ + 1, Sum.inr (op, I) => Sum.inr (op, I.map (map f))

/-- Predicate that an `AC` formula has alternating layers starting with `op` at the root
(`op = .or` gives `Σ_d` formulas; `op = .and` gives `Π_d` formulas). -/
def IsAlternating : {d : ℕ} → ACOp → ACFormula ι d → Prop
  | 0, _, _ => True
  | _ + 1, _, Sum.inl _ => True
  | _ + 1, op, Sum.inr (op', I) => op' = op ∧ ∀ φ ∈ I, IsAlternating op.dual φ

@[simp]
theorem size_ofLeaf {d : ℕ} (l : FormulaLeaf ι) : (ofLeaf (d := d) l).size = l.size := by
  cases d <;> rfl

@[simp]
theorem eval_ofLeaf {d : ℕ} (x : ι → Bool) (l : FormulaLeaf ι) :
    (ofLeaf (d := d) l).eval x = l.eval x := by
  cases d <;> rfl

@[simp]
theorem size_gate {d : ℕ} (op : ACOp) (I : Multiset (ACFormula ι d)) :
    (gate op I).size = (I.map size).sum := by rfl

theorem eval_gate_and_eq_true {d : ℕ} (x : ι → Bool) (I : Multiset (ACFormula ι d)) :
    (gate .and I).eval x = true ↔ ∀ φ ∈ I, φ.eval x = true := by
  simp [gate, eval]

theorem eval_gate_or_eq_true {d : ℕ} (x : ι → Bool) (I : Multiset (ACFormula ι d)) :
    (gate .or I).eval x = true ↔ ∃ φ ∈ I, φ.eval x = true := by
  simp [gate, eval]

theorem ofLeaf_zero (l : FormulaLeaf ι) : ofLeaf (d := 0) l = l := by rfl

theorem ofLeaf_inj {d : ℕ} {l₁ l₂ : FormulaLeaf ι}
    (h : ofLeaf (d := d) l₁ = ofLeaf (d := d) l₂) : l₁ = l₂ := by
  cases d with
  | zero => exact h
  | succ _ => exact Sum.inl.inj h

theorem gate_inj {d : ℕ} {op₁ op₂ : ACOp} {I₁ I₂ : Multiset (ACFormula ι d)}
    (h : gate op₁ I₁ = gate op₂ I₂) : op₁ = op₂ ∧ I₁ = I₂ :=
  Prod.mk.inj (Sum.inr.inj h)

theorem eq_ofLeaf_or_gate {d : ℕ} (φ : ACFormula ι (d + 1)) :
    (∃ l : FormulaLeaf ι, φ = ofLeaf l) ∨
      (∃ (op : ACOp) (I : Multiset (ACFormula ι d)), φ = gate op I) := by
  cases φ with
  | inl l => exact Or.inl ⟨l, rfl⟩
  | inr p => exact Or.inr ⟨p.1, p.2, rfl⟩

theorem isAlternating_ofLeaf {d : ℕ} (op : ACOp) (l : FormulaLeaf ι) :
    IsAlternating op (ofLeaf (d := d) l) := by
  cases d <;> trivial

theorem isAlternating_gate {d : ℕ} (op op' : ACOp) (I : Multiset (ACFormula ι d)) :
    IsAlternating op (gate op' I) ↔ op' = op ∧ ∀ φ ∈ I, IsAlternating op.dual φ :=
  Iff.rfl

theorem isAlternating_map {κ : Type*} {d : ℕ} (f : ι → κ) (op : ACOp) (φ : ACFormula ι d)
    (h : IsAlternating op φ) : IsAlternating op (φ.map f) := by
  induction d generalizing op with
  | zero => trivial
  | succ d ih =>
    cases φ with
    | inl _ => trivial
    | inr p =>
      rcases p with ⟨op', I⟩
      rcases h with ⟨rfl, hI⟩
      refine ⟨rfl, fun ψ hψ ↦ ?_⟩
      rcases Multiset.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      exact ih op'.dual χ (hI χ hχ)

@[simp]
theorem size_embed {d : ℕ} (φ : ACFormula ι d) : φ.embed.size = φ.size := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl l => rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [embed, size, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem eval_embed {d : ℕ} (x : ι → Bool) (φ : ACFormula ι d) : φ.embed.eval x = φ.eval x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl l => rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      cases op <;> simp [embed, eval, ih]

theorem embed_injective {d : ℕ} : Function.Injective (embed (ι := ι) (d := d)) := by
  induction d with
  | zero =>
    intro a b h
    exact Sum.inl.inj h
  | succ d ih =>
    intro a b h
    cases a with
    | inl la =>
      cases b with
      | inl lb => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr pb => cases h
    | inr pa =>
      cases b with
      | inl lb => cases h
      | inr pb =>
        rcases pa with ⟨opa, Ia⟩
        rcases pb with ⟨opb, Ib⟩
        have h' := Prod.mk.inj (Sum.inr.inj h)
        rw [h'.1]
        exact congrArg (fun M ↦ Sum.inr (opb, M)) (Multiset.map_injective ih h'.2)

@[simp]
theorem size_neg {d : ℕ} (φ : ACFormula ι d) : φ.neg.size = φ.size := by
  induction d with
  | zero => exact FormulaLeaf.size_neg φ
  | succ d ih =>
    cases φ with
    | inl l => exact FormulaLeaf.size_neg l
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [neg, size, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem eval_neg {d : ℕ} (x : ι → Bool) (φ : ACFormula ι d) : φ.neg.eval x = !(φ.eval x) := by
  classical
  have hbool : ∀ b : Bool, ((!b) = true) ↔ b ≠ true := by decide
  induction d with
  | zero => exact FormulaLeaf.eval_neg x φ
  | succ d ih =>
    cases φ with
    | inl l => exact FormulaLeaf.eval_neg x l
    | inr p =>
      rcases p with ⟨op, I⟩
      cases op
      · simp only [neg, ACOp.dual_and, eval]
        have hiff : (∃ φ ∈ I.map neg, φ.eval x = true) ↔ ¬∀ ψ ∈ I, ψ.eval x = true := by
          simp only [Multiset.mem_map, exists_exists_and_eq_and, ih, hbool]
          push Not
          rfl
        rw [decide_eq_decide.mpr hiff, decide_not]
      · simp only [neg, ACOp.dual_or, eval]
        have hiff : (∀ φ ∈ I.map neg, φ.eval x = true) ↔ ¬∃ ψ ∈ I, ψ.eval x = true := by
          simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            ih, hbool]
          push Not
          rfl
        rw [decide_eq_decide.mpr hiff, decide_not]

@[simp]
theorem neg_gate {d : ℕ} (op : ACOp) (I : Multiset (ACFormula ι d)) :
    (gate op I).neg = gate op.dual (I.map neg) := by rfl

theorem isAlternating_neg {d : ℕ} {op : ACOp} {φ : ACFormula ι d}
    (h : IsAlternating op φ) : IsAlternating op.dual φ.neg := by
  induction d generalizing op with
  | zero => trivial
  | succ d ih =>
    cases φ with
    | inl _ => trivial
    | inr p =>
      rcases p with ⟨op', I⟩
      rcases h with ⟨rfl, hI⟩
      refine ⟨rfl, ?_⟩
      intro ψ hψ
      rcases Multiset.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      simpa [ACOp.dual_dual] using ih (hI χ hχ)

@[simp]
theorem map_id {d : ℕ} (φ : ACFormula ι d) : φ.map id = φ := by
  induction d with
  | zero => exact FormulaLeaf.map_id φ
  | succ d ih =>
    cases φ with
    | inl l => exact congrArg Sum.inl (FormulaLeaf.map_id l)
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [map]
      congr 2
      simpa using Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem map_comp {κ τ : Type*} {d : ℕ} (g : κ → τ) (f : ι → κ) (φ : ACFormula ι d) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  induction d with
  | zero => exact FormulaLeaf.map_comp g f φ
  | succ d ih =>
    cases φ with
    | inl l => exact congrArg Sum.inl (FormulaLeaf.map_comp g f l)
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [map, Multiset.map_map, Function.comp_def]
      congr 2
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem size_map {κ : Type*} {d : ℕ} (f : ι → κ) (φ : ACFormula ι d) :
    (φ.map f).size = φ.size := by
  induction d with
  | zero => exact FormulaLeaf.size_map f φ
  | succ d ih =>
    cases φ with
    | inl l => exact FormulaLeaf.size_map f l
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [map, size, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem eval_map {κ : Type*} {d : ℕ} (f : ι → κ) (x : κ → Bool) (φ : ACFormula ι d) :
    (φ.map f).eval x = φ.eval (x ∘ f) := by
  induction d with
  | zero => exact FormulaLeaf.eval_map f x φ
  | succ d ih =>
    cases φ with
    | inl l => exact FormulaLeaf.eval_map f x l
    | inr p =>
      rcases p with ⟨op, I⟩
      cases op <;> simp [map, eval, ih]

theorem map_neg {κ : Type*} {d : ℕ} (f : ι → κ) (φ : ACFormula ι d) :
    (φ.map f).neg = φ.neg.map f := by
  induction d with
  | zero =>
    cases φ <;> rfl
  | succ d ih =>
    cases φ with
    | inl l => cases l <;> rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [map, neg, Multiset.map_map, Function.comp_def]
      congr 2
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

theorem map_embed {κ : Type*} {d : ℕ} (f : ι → κ) (φ : ACFormula ι d) :
    (φ.map f).embed = φ.embed.map f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      simp only [map, embed, Multiset.map_map, Function.comp_def]
      congr 2
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

instance instMulActionPerm {d : ℕ} : MulAction (Equiv.Perm ι) (ACFormula ι d) where
  smul σ φ := φ.map σ
  one_smul φ := φ.map_id
  mul_smul σ τ φ := by
    change φ.map (⇑(σ * τ)) = (φ.map τ).map σ
    rw [map_comp]
    rfl

@[simp]
theorem smul_ofLeaf {d : ℕ} (σ : Equiv.Perm ι) (l : FormulaLeaf ι) :
    σ • ofLeaf (d := d) l = ofLeaf (σ • l) := by
  cases d <;> rfl

@[simp]
theorem smul_gate {d : ℕ} (σ : Equiv.Perm ι) (op : ACOp) (I : Multiset (ACFormula ι d)) :
    σ • gate op I = gate op (I.map (σ • ·)) := by rfl

@[simp]
theorem size_smul {d : ℕ} (σ : Equiv.Perm ι) (φ : ACFormula ι d) : (σ • φ).size = φ.size :=
  size_map σ φ

theorem eval_smul {d : ℕ} (σ : Equiv.Perm ι) (φ : ACFormula ι d) (x : ι → Bool) :
    (σ • φ).eval x = φ.eval (fun i ↦ x (σ i)) :=
  eval_map σ x φ

theorem smul_neg {d : ℕ} (σ : Equiv.Perm ι) (φ : ACFormula ι d) :
    σ • φ.neg = (σ • φ).neg :=
  (map_neg σ φ).symm

theorem smul_embed {d : ℕ} (σ : Equiv.Perm ι) (φ : ACFormula ι d) :
    σ • φ.embed = (σ • φ).embed :=
  (map_embed σ φ).symm

end ACFormula

/-- Unordered rooted `TC` formulas of depth at most `d` over variable index type `ι`
(up to labeled-tree isomorphism), where each internal gate is an unbounded fan-in `MAJ` gate
holding an unordered multiset of children. -/
@[expose] def TCFormula (ι : Type*) : ℕ → Type _
  | 0 => FormulaLeaf ι
  | d + 1 => FormulaLeaf ι ⊕ Multiset (TCFormula ι d)

namespace TCFormula

variable {ι : Type*}

/-- Embed a leaf into `TCFormula ι d`. -/
def ofLeaf : {d : ℕ} → FormulaLeaf ι → TCFormula ι d
  | 0, l => l
  | _ + 1, l => Sum.inl l

/-- Construct a `MAJ` gate formula of depth at most `d + 1`. -/
def maj {d : ℕ} (I : Multiset (TCFormula ι d)) : TCFormula ι (d + 1) :=
  Sum.inr I

/-- Embed a `TC` formula of depth at most `d` into depth at most `d + 1`. -/
def embed : {d : ℕ} → TCFormula ι d → TCFormula ι (d + 1)
  | 0, l => Sum.inl l
  | _ + 1, Sum.inl l => Sum.inl l
  | _ + 1, Sum.inr I => Sum.inr (I.map embed)

/-- Leaf-size (number of literal leaves; constants contribute `0`). -/
def size : {d : ℕ} → TCFormula ι d → ℕ
  | 0, l => FormulaLeaf.size l
  | _ + 1, Sum.inl l => FormulaLeaf.size l
  | _ + 1, Sum.inr I => (I.map size).sum

/-- Boolean evaluation of a `TC` formula on an input `x : ι → Bool`.
A `MAJ` gate evaluates to `true` iff strictly more than half of its children evaluate to `true`. -/
noncomputable def eval (x : ι → Bool) : {d : ℕ} → TCFormula ι d → Bool
  | 0, l => FormulaLeaf.eval x l
  | _ + 1, Sum.inl l => FormulaLeaf.eval x l
  | _ + 1, Sum.inr I => decide (Multiset.card I < 2 * (I.map (eval x)).count true)

/-- Variable relabeling on a `TC` formula. -/
def map {κ : Type*} (f : ι → κ) : {d : ℕ} → TCFormula ι d → TCFormula κ d
  | 0, l => FormulaLeaf.map f l
  | _ + 1, Sum.inl l => Sum.inl (FormulaLeaf.map f l)
  | _ + 1, Sum.inr I => Sum.inr (I.map (map f))

@[simp]
theorem size_ofLeaf {d : ℕ} (l : FormulaLeaf ι) : (ofLeaf (d := d) l).size = l.size := by
  cases d <;> rfl

@[simp]
theorem eval_ofLeaf {d : ℕ} (x : ι → Bool) (l : FormulaLeaf ι) :
    (ofLeaf (d := d) l).eval x = l.eval x := by
  cases d <;> rfl

@[simp]
theorem size_maj {d : ℕ} (I : Multiset (TCFormula ι d)) :
    (maj I).size = (I.map size).sum := by rfl

theorem eval_maj {d : ℕ} (x : ι → Bool) (I : Multiset (TCFormula ι d)) :
    (maj I).eval x = decide (Multiset.card I < 2 * (I.map (eval x)).count true) := by rfl

theorem ofLeaf_zero (l : FormulaLeaf ι) : ofLeaf (d := 0) l = l := by rfl

theorem ofLeaf_inj {d : ℕ} {l₁ l₂ : FormulaLeaf ι}
    (h : ofLeaf (d := d) l₁ = ofLeaf (d := d) l₂) : l₁ = l₂ := by
  cases d with
  | zero => exact h
  | succ _ => exact Sum.inl.inj h

theorem maj_inj {d : ℕ} {I₁ I₂ : Multiset (TCFormula ι d)}
    (h : maj I₁ = maj I₂) : I₁ = I₂ :=
  Sum.inr.inj h

theorem eq_ofLeaf_or_maj {d : ℕ} (φ : TCFormula ι (d + 1)) :
    (∃ l : FormulaLeaf ι, φ = ofLeaf l) ∨ (∃ I : Multiset (TCFormula ι d), φ = maj I) := by
  cases φ with
  | inl l => exact Or.inl ⟨l, rfl⟩
  | inr I => exact Or.inr ⟨I, rfl⟩

@[simp]
theorem size_embed {d : ℕ} (φ : TCFormula ι d) : φ.embed.size = φ.size := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl l => rfl
    | inr I =>
      simp only [embed, size, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem eval_embed {d : ℕ} (x : ι → Bool) (φ : TCFormula ι d) : φ.embed.eval x = φ.eval x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl l => rfl
    | inr I =>
      simp only [embed, eval, Multiset.card_map, Multiset.map_map, Function.comp_def]
      have hmap : I.map (fun ψ ↦ ψ.embed.eval x) = I.map (eval x) :=
        Multiset.map_congr rfl fun ψ _ ↦ ih ψ
      rw [hmap]

@[simp]
theorem map_id {d : ℕ} (φ : TCFormula ι d) : φ.map id = φ := by
  induction d with
  | zero => exact FormulaLeaf.map_id φ
  | succ d ih =>
    cases φ with
    | inl l => exact congrArg Sum.inl (FormulaLeaf.map_id l)
    | inr I =>
      simp only [map]
      congr 1
      simpa using Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem map_comp {κ τ : Type*} {d : ℕ} (g : κ → τ) (f : ι → κ) (φ : TCFormula ι d) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  induction d with
  | zero => exact FormulaLeaf.map_comp g f φ
  | succ d ih =>
    cases φ with
    | inl l => exact congrArg Sum.inl (FormulaLeaf.map_comp g f l)
    | inr I =>
      simp only [map, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem size_map {κ : Type*} {d : ℕ} (f : ι → κ) (φ : TCFormula ι d) :
    (φ.map f).size = φ.size := by
  induction d with
  | zero => exact FormulaLeaf.size_map f φ
  | succ d ih =>
    cases φ with
    | inl l => exact FormulaLeaf.size_map f l
    | inr I =>
      simp only [map, size, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

@[simp]
theorem eval_map {κ : Type*} {d : ℕ} (f : ι → κ) (x : κ → Bool) (φ : TCFormula ι d) :
    (φ.map f).eval x = φ.eval (x ∘ f) := by
  induction d with
  | zero => exact FormulaLeaf.eval_map f x φ
  | succ d ih =>
    cases φ with
    | inl l => exact FormulaLeaf.eval_map f x l
    | inr I =>
      simp only [map, eval, Multiset.card_map, Multiset.map_map, Function.comp_def]
      have hmap : I.map (fun ψ ↦ (ψ.map f).eval x) = I.map (eval (x ∘ f)) :=
        Multiset.map_congr rfl fun ψ _ ↦ ih ψ
      rw [hmap]
      rfl

instance instMulActionPerm {d : ℕ} : MulAction (Equiv.Perm ι) (TCFormula ι d) where
  smul σ φ := φ.map σ
  one_smul φ := φ.map_id
  mul_smul σ τ φ := by
    change φ.map (⇑(σ * τ)) = (φ.map τ).map σ
    rw [map_comp]
    rfl

@[simp]
theorem smul_ofLeaf {d : ℕ} (σ : Equiv.Perm ι) (l : FormulaLeaf ι) :
    σ • ofLeaf (d := d) l = ofLeaf (σ • l) := by
  cases d <;> rfl

@[simp]
theorem smul_maj {d : ℕ} (σ : Equiv.Perm ι) (I : Multiset (TCFormula ι d)) :
    σ • maj I = maj (I.map (σ • ·)) := by rfl

@[simp]
theorem size_smul {d : ℕ} (σ : Equiv.Perm ι) (φ : TCFormula ι d) : (σ • φ).size = φ.size :=
  size_map σ φ

theorem eval_smul {d : ℕ} (σ : Equiv.Perm ι) (φ : TCFormula ι d) (x : ι → Bool) :
    (σ • φ).eval x = φ.eval (fun i ↦ x (σ i)) :=
  eval_map σ x φ

end TCFormula

/-- Simulate an `AC` formula by a `TC` formula of the exact same depth, literal-leaf size,
semantics, and variable-permutation action, by padding `AND` gates with `const false` and `OR`
gates with `const true`. -/
def ACFormula.toTCFormula {ι : Type*} : {d : ℕ} → ACFormula ι d → TCFormula ι d
  | 0, l => l
  | _ + 1, Sum.inl l => TCFormula.ofLeaf l
  | d + 1, Sum.inr (.and, I) =>
    if Multiset.card I = 0 then
      TCFormula.maj {TCFormula.ofLeaf (d := d) (.const true)}
    else
      TCFormula.maj (I.map ACFormula.toTCFormula +
        Multiset.replicate (Multiset.card I - 1) (TCFormula.ofLeaf (d := d) (.const false)))
  | d + 1, Sum.inr (.or, I) =>
    if Multiset.card I = 0 then
      TCFormula.maj 0
    else
      TCFormula.maj (I.map ACFormula.toTCFormula +
        Multiset.replicate (Multiset.card I - 1) (TCFormula.ofLeaf (d := d) (.const true)))

theorem ACFormula.size_toTCFormula {ι : Type*} {d : ℕ} (φ : ACFormula ι d) :
    φ.toTCFormula.size = φ.size := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      cases op <;> simp only [toTCFormula] <;> split_ifs with h0
      · have hI : I = 0 := Multiset.card_eq_zero.mp h0
        simp [hI, TCFormula.size_maj, ACFormula.size]
      · simp only [TCFormula.size_maj, ACFormula.size, Multiset.map_add, Multiset.sum_add,
          Multiset.map_replicate, TCFormula.size_ofLeaf, FormulaLeaf.size_const,
          Multiset.sum_replicate, smul_zero, add_zero, Multiset.map_map, Function.comp_def]
        congr 1
        exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ
      · have hI : I = 0 := Multiset.card_eq_zero.mp h0
        simp [hI, TCFormula.size_maj, ACFormula.size]
      · simp only [TCFormula.size_maj, ACFormula.size, Multiset.map_add, Multiset.sum_add,
          Multiset.map_replicate, TCFormula.size_ofLeaf, FormulaLeaf.size_const,
          Multiset.sum_replicate, smul_zero, add_zero, Multiset.map_map, Function.comp_def]
        congr 1
        exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

theorem ACFormula.eval_toTCFormula {ι : Type*} {d : ℕ} (x : ι → Bool) (φ : ACFormula ι d) :
    φ.toTCFormula.eval x = φ.eval x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      cases op
      · simp only [toTCFormula]
        split_ifs with h0
        · have hI : I = 0 := Multiset.card_eq_zero.mp h0
          simp [hI, TCFormula.eval_maj, ACFormula.eval]
        · have hpos : 0 < Multiset.card I := Nat.pos_of_ne_zero h0
          simp only [TCFormula.eval_maj, ACFormula.eval, Multiset.card_add, Multiset.card_map,
            Multiset.card_replicate, Multiset.map_add, Multiset.count_add, Multiset.map_replicate,
            TCFormula.eval_ofLeaf, FormulaLeaf.eval_const, Multiset.count_replicate,
            reduceCtorEq, ↓reduceIte, add_zero, Multiset.map_map, Function.comp_def]
          have hmap : I.map (fun ψ ↦ ψ.toTCFormula.eval x) = I.map (ACFormula.eval x) :=
            Multiset.map_congr rfl fun ψ _ ↦ ih ψ
          rw [hmap]
          have hle : (I.map (ACFormula.eval x)).count true ≤ Multiset.card I := by
            simpa using Multiset.count_le_card true (I.map (ACFormula.eval x))
          have hiff :
              Multiset.card I + (Multiset.card I - 1) < 2 * (I.map (ACFormula.eval x)).count true ↔
                ∀ ψ ∈ I, ψ.eval x = true := by
            constructor
            · intro hlt ψ hψ
              have heq : (I.map (ACFormula.eval x)).count true = Multiset.card I := by omega
              have hle' : Multiset.card (I.map (ACFormula.eval x)) ≤
                  (I.map (ACFormula.eval x)).count true := by
                simpa using heq.ge
              have hmem : ψ.eval x ∈ I.map (ACFormula.eval x) :=
                Multiset.mem_map_of_mem _ hψ
              exact ((Multiset.count_eq_card.mp (le_antisymm (Multiset.count_le_card _ _) hle'))
                _ hmem).symm
            · intro hall
              have heq : (I.map (ACFormula.eval x)).count true = Multiset.card I := by
                rw [← Multiset.card_map (ACFormula.eval x) I]
                exact Multiset.count_eq_card.mpr fun b hb ↦ by
                  rcases Multiset.mem_map.mp hb with ⟨ψ, hψ, rfl⟩
                  exact (hall ψ hψ).symm
              omega
          exact decide_eq_decide.mpr hiff
      · simp only [toTCFormula]
        split_ifs with h0
        · have hI : I = 0 := Multiset.card_eq_zero.mp h0
          simp [hI, TCFormula.eval_maj, ACFormula.eval]
        · have hpos : 0 < Multiset.card I := Nat.pos_of_ne_zero h0
          simp only [TCFormula.eval_maj, ACFormula.eval, Multiset.card_add, Multiset.card_map,
            Multiset.card_replicate, Multiset.map_add, Multiset.count_add, Multiset.map_replicate,
            TCFormula.eval_ofLeaf, FormulaLeaf.eval_const, Multiset.count_replicate_self,
            Multiset.map_map, Function.comp_def]
          have hmap : I.map (fun ψ ↦ ψ.toTCFormula.eval x) = I.map (ACFormula.eval x) :=
            Multiset.map_congr rfl fun ψ _ ↦ ih ψ
          rw [hmap]
          have hiff :
              Multiset.card I + (Multiset.card I - 1) <
                  2 * ((I.map (ACFormula.eval x)).count true + (Multiset.card I - 1)) ↔
                ∃ ψ ∈ I, ψ.eval x = true := by
            constructor
            · intro hlt
              have hc : 0 < (I.map (ACFormula.eval x)).count true := by omega
              have hmem : true ∈ I.map (ACFormula.eval x) := Multiset.count_pos.mp hc
              rcases Multiset.mem_map.mp hmem with ⟨ψ, hψ, hev⟩
              exact ⟨ψ, hψ, hev⟩
            · rintro ⟨ψ, hψ, hev⟩
              have hmem : true ∈ I.map (ACFormula.eval x) :=
                hev ▸ Multiset.mem_map_of_mem _ hψ
              have hc : 0 < (I.map (ACFormula.eval x)).count true :=
                Multiset.count_pos.mpr hmem
              omega
          exact decide_eq_decide.mpr hiff

theorem ACFormula.smul_toTCFormula {ι : Type*} {d : ℕ} (σ : Equiv.Perm ι) (φ : ACFormula ι d) :
    σ • φ.toTCFormula = (σ • φ).toTCFormula := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases φ with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨op, I⟩
      have hcard : Multiset.card (I.map (σ • ·)) = Multiset.card I := Multiset.card_map _ _
      change σ • (ACFormula.gate op I).toTCFormula = (σ • ACFormula.gate op I).toTCFormula
      rw [ACFormula.smul_gate]
      cases op <;> simp only [ACFormula.gate, toTCFormula, hcard] <;> split_ifs with h0
      · simp [TCFormula.smul_maj, TCFormula.smul_ofLeaf]
      · simp only [TCFormula.smul_maj, Multiset.map_add, Multiset.map_replicate,
          TCFormula.smul_ofLeaf, FormulaLeaf.smul_const, Multiset.map_map, Function.comp_def]
        congr 2
        exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ
      · simp [TCFormula.smul_maj]
      · simp only [TCFormula.smul_maj, Multiset.map_add, Multiset.map_replicate,
          TCFormula.smul_ofLeaf, FormulaLeaf.smul_const, Multiset.map_map, Function.comp_def]
        congr 2
        exact Multiset.map_congr rfl fun ψ _ ↦ ih ψ

/-- Left action of `Equiv.Perm ι` on inputs `ι → Bool` defined by `(σ • x) i = x (σ⁻¹ i)`. -/
def permActInput {ι : Type*} (σ : Equiv.Perm ι) (x : ι → Bool) : ι → Bool :=
  fun i ↦ x (σ⁻¹ i)

theorem permActInput_apply {ι : Type*} (σ : Equiv.Perm ι) (x : ι → Bool) (i : ι) :
    permActInput σ x i = x (σ⁻¹ i) := by rfl

@[simp]
theorem permActInput_one {ι : Type*} (x : ι → Bool) :
    permActInput (1 : Equiv.Perm ι) x = x := by rfl

theorem permActInput_mul {ι : Type*} (σ τ : Equiv.Perm ι) (x : ι → Bool) :
    permActInput (σ * τ) x = permActInput σ (permActInput τ x) := by
  funext i
  simp [permActInput, mul_inv_rev]

theorem eval_smul_eq_eval_permActInput_inv {ι : Type*} {d : ℕ} (σ : Equiv.Perm ι)
    (φ : TCFormula ι d) (x : ι → Bool) :
    (σ • φ).eval x = φ.eval (permActInput σ⁻¹ x) := by
  rw [TCFormula.eval_smul]
  rfl

theorem acFormula_eval_smul_eq_eval_permActInput_inv {ι : Type*} {d : ℕ} (σ : Equiv.Perm ι)
    (φ : ACFormula ι d) (x : ι → Bool) :
    (σ • φ).eval x = φ.eval (permActInput σ⁻¹ x) := by
  rw [ACFormula.eval_smul]
  rfl

/-- Minimum literal-leaf size of a `P`-invariant depth-`d` `AC` formula computing `f` on `Ω`. -/
noncomputable def invACDepthComplexity {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) : ℕ∞ :=
  ⨅ (φ : ACFormula ι d) (_ : ∀ σ ∈ P, σ • φ = φ) (_ : ∀ x ∈ Ω, φ.eval x = f x),
    (φ.size : ℕ∞)

/-- Minimum literal-leaf size of a `P`-invariant `AC` formula of unrestricted depth computing `f`
on `Ω`. -/
noncomputable def invACComplexity {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) : ℕ∞ :=
  ⨅ d : ℕ, invACDepthComplexity P Ω f d

/-- Minimum literal-leaf size of a `P`-invariant depth-`d` `TC` formula computing `f` on `Ω`. -/
noncomputable def invTCDepthComplexity {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) : ℕ∞ :=
  ⨅ (φ : TCFormula ι d) (_ : ∀ σ ∈ P, σ • φ = φ) (_ : ∀ x ∈ Ω, φ.eval x = f x),
    (φ.size : ℕ∞)

/-- Minimum literal-leaf size of a `P`-invariant `TC` formula of unrestricted depth computing `f`
on `Ω`. -/
noncomputable def invTCComplexity {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) : ℕ∞ :=
  ⨅ d : ℕ, invTCDepthComplexity P Ω f d

theorem invTCDepthComplexity_le_invACDepthComplexity {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) (d : ℕ) :
    invTCDepthComplexity P Ω f d ≤ invACDepthComplexity P Ω f d := by
  simp only [invACDepthComplexity, le_iInf_iff]
  intro φ hinv hcomp
  refine (iInf_le _ φ.toTCFormula).trans ?_
  refine (iInf_le _ fun σ hσ ↦ by rw [ACFormula.smul_toTCFormula, hinv σ hσ]).trans ?_
  refine (iInf_le _ fun x hx ↦ by rw [ACFormula.eval_toTCFormula, hcomp x hx]).trans ?_
  rw [ACFormula.size_toTCFormula]

theorem invTCComplexity_le_invACComplexity {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (Ω : Set (ι → Bool)) (f : (ι → Bool) → Bool) :
    invTCComplexity P Ω f ≤ invACComplexity P Ω f :=
  iInf_mono fun d ↦ invTCDepthComplexity_le_invACDepthComplexity P Ω f d

theorem invTCDepthComplexity_mono_subgroup_domain {ι : Type*}
    {P₁ P₂ : Subgroup (Equiv.Perm ι)} (hP : P₁ ≤ P₂)
    {Ω₁ Ω₂ : Set (ι → Bool)} (hΩ : Ω₁ ⊆ Ω₂)
    (f : (ι → Bool) → Bool) (d : ℕ) :
    invTCDepthComplexity P₁ Ω₁ f d ≤ invTCDepthComplexity P₂ Ω₂ f d := by
  simp only [invTCDepthComplexity, le_iInf_iff]
  intro φ hinv hcomp
  exact (iInf_le _ φ).trans ((iInf_le _ fun σ hσ ↦ hinv σ (hP hσ)).trans
    (iInf_le _ fun x hx ↦ hcomp x (hΩ hx)))

theorem invACDepthComplexity_mono_subgroup_domain {ι : Type*}
    {P₁ P₂ : Subgroup (Equiv.Perm ι)} (hP : P₁ ≤ P₂)
    {Ω₁ Ω₂ : Set (ι → Bool)} (hΩ : Ω₁ ⊆ Ω₂)
    (f : (ι → Bool) → Bool) (d : ℕ) :
    invACDepthComplexity P₁ Ω₁ f d ≤ invACDepthComplexity P₂ Ω₂ f d := by
  simp only [invACDepthComplexity, le_iInf_iff]
  intro φ hinv hcomp
  exact (iInf_le _ φ).trans ((iInf_le _ fun σ hσ ↦ hinv σ (hP hσ)).trans
    (iInf_le _ fun x hx ↦ hcomp x (hΩ hx)))

end CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula

end
