module

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Logics.BooleanClone.Classification
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Conservative Polymorphism Clones and Compatible Weak Near-Unanimity Operations

Develops the algebraic theory of conservative polymorphism clones on finite relational structures:
semilattice, majority, and affine edge types on two-element subsets; the edge trichotomy induced
by a conservative Siggers polymorphism via Post's lattice of Boolean clones; uniform conservative
binary and ternary operations realizing every edge type simultaneously; and the construction of
compatible 3-ary and 4-ary weak near-unanimity polymorphisms on finite conservative structures
without affine edges.

## Main definitions

* `CslibFrontier.Logics.Polymorphism.RelStruct`: relational structures, homomorphisms, and
  polymorphisms.
* `CslibFrontier.Logics.Polymorphism.IsConservative`, `IsMajority`, `IsMinority`, `IsWNU`,
  `IsSiggers`: universal-algebraic polymorphism identities.
* `CslibFrontier.Logics.Polymorphism.IsSemilatticeEdge`, `HasSemilatticeEdge`, `IsMajorityEdge`,
  `IsAffineEdge`: two-element edge classification for conservative clones.

## Main results

* `CslibFrontier.Logics.Polymorphism.edge_classification_conservative`: every two-element subset
  of a finite conservative structure either admits a semilattice, majority, or affine edge, or
  restricts every polymorphism to a projection.
* `CslibFrontier.Logics.Polymorphism.edge_trichotomy_of_siggers`: every two-element subset of a
  finite conservative structure with a Siggers polymorphism is a semilattice, majority, or affine
  edge.
* `CslibFrontier.Logics.Polymorphism.exists_bulatov_ops`: simultaneous conservative binary and
  ternary polymorphisms realizing every edge type uniformly across all two-element subsets.
* `CslibFrontier.Logics.Polymorphism.exists_wnu3_wnu4_of_no_affine_edges`: every finite
  conservative structure with a Siggers polymorphism and no affine edges admits compatible 3-ary
  and 4-ary weak near-unanimity polymorphisms.
-/

public section

universe u v w

namespace CslibFrontier.Logics.Polymorphism

open Cslib.Logic


/-- A relational structure over signature `σ` with arity function `arity : σ → ℕ` on domain `D`. -/
structure RelStruct (σ : Type u) (arity : σ → ℕ) (D : Type v) where
  /-- Interpretation of each relation symbol `r : σ`. -/
  rel (r : σ) : Set (Fin (arity r) → D)

namespace RelStruct

variable {σ : Type u} {arity : σ → ℕ}

/-- A homomorphism between two relational structures of the same signature. -/
def Hom {C : Type v} {D : Type w} (X : RelStruct σ arity C) (Y : RelStruct σ arity D) : Prop :=
  ∃ h : C → D, ∀ r t, t ∈ X.rel r → h ∘ t ∈ Y.rel r

/-- The constraint satisfaction problem `CSP(B)` on finite `σ`-structures over `V`. -/
def CSP {D : Type v} (B : RelStruct σ arity D) (V : Type w) : Set (RelStruct σ arity V) :=
  {X | X.Hom B}

/-- An `n`-ary operation `f : (Fin n → D) → D` is a polymorphism of `B` if it preserves every
relation of `B` (reusing `Cslib.Logic.IsPolymorphism`). -/
def IsPolymorphism {D : Type v} (B : RelStruct σ arity D) {n : ℕ}
    (f : (Fin n → D) → D) : Prop :=
  ∀ r : σ, Cslib.Logic.IsPolymorphism f (B.rel r)

/-- A relational structure `B` is conservative if every positive-arity polymorphism of `B` is
conservative. -/
def IsConservativeStruct {D : Type v} (B : RelStruct σ arity D) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → D) → D), B.IsPolymorphism f → ∀ a, ∃ i, f a = a i

/-- Binary polymorphism predicate in curried form `D → D → D`. -/
def IsPol2 {D : Type v} (B : RelStruct σ arity D) (f : D → D → D) : Prop :=
  B.IsPolymorphism (fun a : Fin 2 → D => f (a 0) (a 1))

/-- Ternary polymorphism predicate in curried form `D → D → D → D`. -/
def IsPol3 {D : Type v} (B : RelStruct σ arity D) (f : D → D → D → D) : Prop :=
  B.IsPolymorphism (fun a : Fin 3 → D => f (a 0) (a 1) (a 2))

/-- Characterization of relational structure homomorphisms. -/
theorem hom_iff {C : Type v} {D : Type w} {X : RelStruct σ arity C} {Y : RelStruct σ arity D} :
    X.Hom Y ↔ ∃ h : C → D, ∀ r t, t ∈ X.rel r → h ∘ t ∈ Y.rel r :=
  Iff.rfl

/-- Characterization of polymorphisms of a relational structure. -/
theorem isPolymorphism_iff {D : Type v} {B : RelStruct σ arity D} {n : ℕ}
    {f : (Fin n → D) → D} :
    B.IsPolymorphism f ↔ ∀ r : σ, Cslib.Logic.IsPolymorphism f (B.rel r) :=
  Iff.rfl

/-- Characterization of conservative relational structures. -/
theorem isConservativeStruct_iff {D : Type v} {B : RelStruct σ arity D} :
    B.IsConservativeStruct ↔
      ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → D) → D), B.IsPolymorphism f → ∀ a, ∃ i, f a = a i :=
  Iff.rfl

/-- Characterization of `IsPol3` as a 3-ary `IsPolymorphism`. -/
theorem isPol3_iff_isPolymorphism {D : Type v} {B : RelStruct σ arity D} {f : D → D → D → D} :
    B.IsPol3 f ↔ B.IsPolymorphism (fun a : Fin 3 → D => f (a 0) (a 1) (a 2)) :=
  Iff.rfl

/-- Every coordinate projection is a polymorphism of `B`. -/
theorem isPolymorphism_proj {D : Type v} (B : RelStruct σ arity D) {n : ℕ} (i : Fin n) :
    B.IsPolymorphism (fun a : Fin n → D => a i) :=
  fun r => isPolymorphism_projection i (B.rel r)

/-- Polymorphisms of `B` are closed under superposition. -/
theorem IsPolymorphism.comp {D : Type v} {B : RelStruct σ arity D} {m n : ℕ}
    {f : (Fin m → D) → D} {g : Fin m → (Fin n → D) → D}
    (hf : B.IsPolymorphism f) (hg : ∀ i, B.IsPolymorphism (g i)) :
    B.IsPolymorphism (fun a => f (fun i => g i a)) :=
  fun r => (hf r).comp (fun i => hg i r)

/-- Identifying or permuting coordinates preserves polymorphisms. -/
theorem IsPolymorphism.minor {D : Type v} {B : RelStruct σ arity D} {m n : ℕ}
    {f : (Fin m → D) → D} (hf : B.IsPolymorphism f) (p : Fin m → Fin n) :
    B.IsPolymorphism (fun a => f (a ∘ p)) :=
  hf.comp (fun i => B.isPolymorphism_proj (p i))

/-- Uncurried preservation check for `IsPol2`. -/
theorem IsPol2.apply {D : Type v} {B : RelStruct σ arity D} {f : D → D → D}
    (hf : B.IsPol2 f) (r : σ) {t₁ t₂ : Fin (arity r) → D}
    (h1 : t₁ ∈ B.rel r) (h2 : t₂ ∈ B.rel r) :
    (fun i => f (t₁ i) (t₂ i)) ∈ B.rel r := by
  have := hf r ![t₁, t₂] (fun j => by fin_cases j <;> assumption)
  simpa using this

/-- Construct `IsPol2` from coordinatewise preservation. -/
theorem isPol2_iff {D : Type v} {B : RelStruct σ arity D} {f : D → D → D} :
    B.IsPol2 f ↔ ∀ r t₁ t₂, t₁ ∈ B.rel r → t₂ ∈ B.rel r →
      (fun i => f (t₁ i) (t₂ i)) ∈ B.rel r := by
  constructor
  · intro hf r t₁ t₂ h1 h2; exact hf.apply r h1 h2
  · intro h r a ha
    exact h r (a 0) (a 1) (ha 0) (ha 1)

/-- Uncurried preservation check for `IsPol3`. -/
theorem IsPol3.apply {D : Type v} {B : RelStruct σ arity D} {f : D → D → D → D}
    (hf : B.IsPol3 f) (r : σ) {t₁ t₂ t₃ : Fin (arity r) → D}
    (h1 : t₁ ∈ B.rel r) (h2 : t₂ ∈ B.rel r) (h3 : t₃ ∈ B.rel r) :
    (fun i => f (t₁ i) (t₂ i) (t₃ i)) ∈ B.rel r := by
  have := hf r ![t₁, t₂, t₃] (fun j => by fin_cases j <;> assumption)
  simpa using this

/-- Construct `IsPol3` from coordinatewise preservation. -/
theorem isPol3_iff {D : Type v} {B : RelStruct σ arity D} {f : D → D → D → D} :
    B.IsPol3 f ↔ ∀ r t₁ t₂ t₃, t₁ ∈ B.rel r → t₂ ∈ B.rel r → t₃ ∈ B.rel r →
      (fun i => f (t₁ i) (t₂ i) (t₃ i)) ∈ B.rel r := by
  constructor
  · intro hf r t₁ t₂ t₃ h1 h2 h3; exact hf.apply r h1 h2 h3
  · intro h r a ha
    exact h r (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)

/-- Conservativity of a binary polymorphism on a conservative structure. -/
theorem IsConservativeStruct.pol2 {D : Type v} {B : RelStruct σ arity D}
    (hB : B.IsConservativeStruct) {f : D → D → D} (hf : B.IsPol2 f) (x y : D) :
    f x y = x ∨ f x y = y := by
  obtain ⟨i, hi⟩ := hB 2 (by decide) _ hf ![x, y]
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- Conservativity of a ternary polymorphism on a conservative structure. -/
theorem IsConservativeStruct.pol3 {D : Type v} {B : RelStruct σ arity D}
    (hB : B.IsConservativeStruct) {f : D → D → D → D} (hf : B.IsPol3 f) (x y z : D) :
    f x y z = x ∨ f x y z = y ∨ f x y z = z := by
  obtain ⟨i, hi⟩ := hB 3 (by decide) _ hf ![x, y, z]
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

/-- Idempotence of a binary polymorphism on a conservative structure. -/
theorem IsConservativeStruct.pol2_self {D : Type v} {B : RelStruct σ arity D}
    (hB : B.IsConservativeStruct) {f : D → D → D} (hf : B.IsPol2 f) (x : D) :
    f x x = x := by
  rcases hB.pol2 hf x x with h | h <;> exact h

/-- Idempotence of a ternary polymorphism on a conservative structure. -/
theorem IsConservativeStruct.pol3_self {D : Type v} {B : RelStruct σ arity D}
    (hB : B.IsConservativeStruct) {f : D → D → D → D} (hf : B.IsPol3 f) (x : D) :
    f x x x = x := by
  rcases hB.pol3 hf x x x with h | h | h <;> exact h

end RelStruct


/-- A conservative operation of arity `n`. -/
def IsConservative {D : Type*} {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  ∀ a : Fin n → D, ∃ i : Fin n, f a = a i

/-- Characterization of conservative operations. -/
theorem isConservative_iff {D : Type*} {n : ℕ} {f : (Fin n → D) → D} :
    IsConservative f ↔ ∀ a : Fin n → D, ∃ i : Fin n, f a = a i :=
  Iff.rfl

/-- A ternary majority operation. -/
def IsMajority {D : Type*} (f : D → D → D → D) : Prop :=
  ∀ x y : D, f x x y = x ∧ f x y x = x ∧ f y x x = x

/-- Characterization of majority operations. -/
theorem isMajority_iff {D : Type*} {f : D → D → D → D} :
    IsMajority f ↔ ∀ x y : D, f x x y = x ∧ f x y x = x ∧ f y x x = x :=
  Iff.rfl

/-- A ternary minority operation. -/
def IsMinority {D : Type*} (f : D → D → D → D) : Prop :=
  ∀ x y : D, f x x y = y ∧ f x y x = y ∧ f y x x = y

/-- Characterization of minority operations. -/
theorem isMinority_iff {D : Type*} {f : D → D → D → D} :
    IsMinority f ↔ ∀ x y : D, f x x y = y ∧ f x y x = y ∧ f y x x = y :=
  Iff.rfl

/-- A cyclic operation of arity `n`. -/
def IsCyclic {D : Type*} {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  ∀ a : Fin n → D,
    f a = f (fun i => a ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩)

/-- A weak near-unanimity (WNU) operation of arity `n`: idempotent and all
single-outlier evaluations coincide. -/
def IsWNU {D : Type*} {n : ℕ} (f : (Fin n → D) → D) : Prop :=
  (∀ x : D, f (fun _ => x) = x) ∧
  ∀ (x y : D) (i j : Fin n),
    f (Function.update (fun _ => x) i y) = f (Function.update (fun _ => x) j y)

/-- A 6-ary Siggers operation: `f(x,x,y,y,z,z) = f(y,z,x,z,x,y)`. -/
def IsSiggers {D : Type*} (f : (Fin 6 → D) → D) : Prop :=
  ∀ x y z : D, f ![x, x, y, y, z, z] = f ![y, z, x, z, x, y]

/-- `f : D → D → D` acts as a directed semilattice operation `(a, b)` with absorbing element `b`. -/
def IsSemilatticeOn {D : Type*} (f : D → D → D) (a b : D) : Prop :=
  f a a = a ∧ f a b = b ∧ f b a = b ∧ f b b = b

/-- `f : D → D → D → D` acts as a majority operation on `{a, b}`. -/
def IsMajorityOn {D : Type*} (f : D → D → D → D) (a b : D) : Prop :=
  ∀ x y : D, (x = a ∨ x = b) → (y = a ∨ y = b) →
    f x x y = x ∧ f x y x = x ∧ f y x x = x

/-- `f : D → D → D → D` acts as a minority operation on `{a, b}`. -/
def IsMinorityOn {D : Type*} (f : D → D → D → D) (a b : D) : Prop :=
  ∀ x y : D, (x = a ∨ x = b) → (y = a ∨ y = b) →
    f x x y = y ∧ f x y x = y ∧ f y x x = y

/-- **edge types**: Directed semilattice edge `(a, b)` (with `a ≠ b` and absorbing `b`). -/
def IsSemilatticeEdge {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (a b : D) : Prop :=
  a ≠ b ∧ ∃ f : D → D → D, B.IsPol2 f ∧ IsSemilatticeOn f a b

/-- **edge types**: `{a, b}` has a semilattice edge (in either direction). -/
def HasSemilatticeEdge {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (a b : D) : Prop :=
  IsSemilatticeEdge B a b ∨ IsSemilatticeEdge B b a

/-- **edge types**: `{a, b}` is a majority edge. -/
def IsMajorityEdge {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (a b : D) : Prop :=
  a ≠ b ∧ ¬HasSemilatticeEdge B a b ∧ ∃ f : D → D → D → D, B.IsPol3 f ∧ IsMajorityOn f a b

/-- **edge types**: `{a, b}` is an affine edge. -/
def IsAffineEdge {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (a b : D) : Prop :=
  a ≠ b ∧ ¬HasSemilatticeEdge B a b ∧ ¬IsMajorityEdge B a b ∧
    ∃ f : D → D → D → D, B.IsPol3 f ∧ IsMinorityOn f a b

/-- Characterization of weak near-unanimity operations. -/
theorem isWNU_iff {D : Type*} {n : ℕ} {f : (Fin n → D) → D} :
    IsWNU f ↔ (∀ x : D, f (fun _ => x) = x) ∧
      ∀ (x y : D) (i j : Fin n),
        f (Function.update (fun _ => x) i y) = f (Function.update (fun _ => x) j y) :=
  Iff.rfl

/-- Characterization of Siggers operations. -/
theorem isSiggers_iff {D : Type*} {f : (Fin 6 → D) → D} :
    IsSiggers f ↔ ∀ x y z : D, f ![x, x, y, y, z, z] = f ![y, z, x, z, x, y] :=
  Iff.rfl

/-- Characterization of directed semilattice action on `(a, b)`. -/
theorem isSemilatticeOn_iff {D : Type*} {f : D → D → D} {a b : D} :
    IsSemilatticeOn f a b ↔ f a a = a ∧ f a b = b ∧ f b a = b ∧ f b b = b :=
  Iff.rfl

/-- Characterization of majority action on `{a, b}`. -/
theorem isMajorityOn_iff {D : Type*} {f : D → D → D → D} {a b : D} :
    IsMajorityOn f a b ↔ ∀ x y : D, (x = a ∨ x = b) → (y = a ∨ y = b) →
      f x x y = x ∧ f x y x = x ∧ f y x x = x :=
  Iff.rfl

/-- Characterization of minority action on `{a, b}`. -/
theorem isMinorityOn_iff {D : Type*} {f : D → D → D → D} {a b : D} :
    IsMinorityOn f a b ↔ ∀ x y : D, (x = a ∨ x = b) → (y = a ∨ y = b) →
      f x x y = y ∧ f x y x = y ∧ f y x x = y :=
  Iff.rfl

/-- Characterization of directed semilattice edges. -/
theorem isSemilatticeEdge_iff {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} :
    IsSemilatticeEdge B a b ↔ a ≠ b ∧ ∃ f : D → D → D, B.IsPol2 f ∧ IsSemilatticeOn f a b :=
  Iff.rfl

/-- Characterization of undirected semilattice edges. -/
theorem hasSemilatticeEdge_iff {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} :
    HasSemilatticeEdge B a b ↔ IsSemilatticeEdge B a b ∨ IsSemilatticeEdge B b a :=
  Iff.rfl

/-- Characterization of majority edges. -/
theorem isMajorityEdge_iff {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} :
    IsMajorityEdge B a b ↔ a ≠ b ∧ ¬HasSemilatticeEdge B a b ∧
      ∃ f : D → D → D → D, B.IsPol3 f ∧ IsMajorityOn f a b :=
  Iff.rfl

/-- Characterization of affine edges. -/
theorem isAffineEdge_iff {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} :
    IsAffineEdge B a b ↔ a ≠ b ∧ ¬HasSemilatticeEdge B a b ∧ ¬IsMajorityEdge B a b ∧
      ∃ f : D → D → D → D, B.IsPol3 f ∧ IsMinorityOn f a b :=
  Iff.rfl

/-- Symmetry of `HasSemilatticeEdge`. -/
theorem HasSemilatticeEdge.symm {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} (h : HasSemilatticeEdge B a b) :
    HasSemilatticeEdge B b a :=
  h.elim Or.inr Or.inl

/-- Symmetry of `IsMajorityEdge`. -/
theorem IsMajorityEdge.symm {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} (h : IsMajorityEdge B a b) :
    IsMajorityEdge B b a :=
  ⟨h.1.symm, fun hsl => h.2.1 hsl.symm,
    let ⟨f, hf, hmaj⟩ := h.2.2
    ⟨f, hf, fun x y hx hy => hmaj x y hx.symm hy.symm⟩⟩

/-- Symmetry of `IsAffineEdge`. -/
theorem IsAffineEdge.symm {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {a b : D} (h : IsAffineEdge B a b) :
    IsAffineEdge B b a :=
  ⟨h.1.symm, fun hsl => h.2.1 hsl.symm, fun hmaj => h.2.2.1 hmaj.symm,
    let ⟨f, hf, hmin⟩ := h.2.2.2
    ⟨f, hf, fun x y hx hy => hmin x y hx.symm hy.symm⟩⟩

/-! ### Edge Trichotomy from a Siggers Polymorphism (edge classification, Algebraic Core) -/

/-- Encoding `Bool` into a 2-element subset `{a, b}` (`false ↦ a`, `true ↦ b`). -/
private def pairEnc {D : Type*} (a b : D) : Bool → D
  | false => a
  | true => b

/-- The positive-arity Boolean clone induced by restricting `Pol(B)` to `{a, b}`. -/
private def edgeClone {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (a b : D) :
    BooleanClone where
  operations n :=
    if 0 < n then
      {g : (Fin n → Bool) → Bool |
        ∃ f : (Fin n → D) → D, B.IsPolymorphism f ∧
          ∀ u : Fin n → Bool, f (pairEnc a b ∘ u) = pairEnc a b (g u)}
    else ∅
  nullary := by simp
  projection {n} i := by
    have hn : 0 < n := Fin.pos i
    simp only [hn, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨fun v => v i, B.isPolymorphism_proj i, fun _ => rfl⟩
  comp {m n} hm hn {f g} hf hg := by
    simp only [hm, hn, ↓reduceIte, Set.mem_ofPred_eq] at hf hg ⊢
    obtain ⟨F, hF, hFeq⟩ := hf
    choose G hG hGeq using hg
    refine ⟨fun v => F (fun i => G i v), hF.comp hG, fun u => ?_⟩
    have hcomp : (fun i => G i (pairEnc a b ∘ u)) = pairEnc a b ∘ (fun i => g i u) :=
      funext fun i => hGeq i u
    dsimp only
    rw [hcomp, hFeq]

/-- **edge classification (algebraic trichotomy)**: On a conservative structure `B`, every 2-element
subset `{a, b}` (`a ≠ b`) either has all polymorphisms of `B` acting as projections on `{a, b}`,
or is a semilattice edge, majority edge, or affine edge. -/
theorem edge_classification_conservative {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (hB : B.IsConservativeStruct) {a b : D} (hab : a ≠ b) :
    (∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → D) → D), B.IsPolymorphism f →
      ∃ i : Fin n, ∀ u : Fin n → D, (∀ j, u j = a ∨ u j = b) → f u = u i) ∨
    HasSemilatticeEdge B a b ∨ IsMajorityEdge B a b ∨ IsAffineEdge B a b := by
  classical
  let C := edgeClone B a b
  rcases C.classification with hall | hand | hor | hmaj | hmin
  · left
    intro n hn f hf
    let g : (Fin n → Bool) → Bool := fun u =>
      decide (f (pairEnc a b ∘ u) = b)
    have hfg : ∀ u : Fin n → Bool, f (pairEnc a b ∘ u) = pairEnc a b (g u) := by
      intro u
      obtain ⟨j, hj⟩ := hB n hn f hf (pairEnc a b ∘ u)
      cases hju : u j with
      | false =>
        have hfa : f (pairEnc a b ∘ u) = a := by simpa [Function.comp, pairEnc, hju] using hj
        simp [g, pairEnc, hfa, hab]
      | true =>
        have hfb : f (pairEnc a b ∘ u) = b := by simpa [Function.comp, pairEnc, hju] using hj
        simp [g, pairEnc, hfb]
    have hg_mem : g ∈ C.operations n := by
      simp only [C, edgeClone, hn, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨f, hf, hfg⟩
    have hg_id : ∀ c : Bool, g (fun _ => c) = c := by
      intro c
      have h1 := hfg (fun _ => c)
      obtain ⟨j, hj⟩ := hB n hn f hf (pairEnc a b ∘ fun _ => c)
      have h2 : f (pairEnc a b ∘ fun _ => c) = pairEnc a b c := hj
      rw [h2] at h1
      cases c <;> cases hgc : g (fun _ => _) <;> simp_all [pairEnc, hab.symm]
    obtain ⟨i, hi⟩ := (hall n hn g hg_mem).exists_projection hg_id
    refine ⟨i, fun u hu => ?_⟩
    let ub : Fin n → Bool := fun j => decide (u j = b)
    have hub : pairEnc a b ∘ ub = u := by
      funext j
      rcases hu j with hja | hjb
      · simp [ub, pairEnc, hja, hab]
      · simp [ub, pairEnc, hjb]
    rw [← hub, hfg ub, hi ub]
    rfl
  · right; left; right
    simp only [C, edgeClone, Nat.zero_lt_two, ↓reduceIte, Set.mem_ofPred_eq] at hand
    obtain ⟨f, hf, hfeq⟩ := hand
    refine ⟨hab.symm, fun x y => f ![x, y], ?_, ?_⟩
    · intro r u hu
      have h1 := hf r u hu
      convert h1 using 1
      funext i; dsimp only; congr 1; funext j; fin_cases j <;> rfl
    · have eval2 (c1 c2 : Bool) :
          f ![pairEnc a b c1, pairEnc a b c2] = pairEnc a b (c1 && c2) := by
        rw [show ![pairEnc a b c1, pairEnc a b c2] = pairEnc a b ∘ ![c1, c2] by
          funext j; fin_cases j <;> rfl]
        exact hfeq ![c1, c2]
      exact ⟨by simpa [pairEnc] using eval2 true true, by simpa [pairEnc] using eval2 true false,
        by simpa [pairEnc] using eval2 false true, by simpa [pairEnc] using eval2 false false⟩
  · right; left; left
    simp only [C, edgeClone, Nat.zero_lt_two, ↓reduceIte, Set.mem_ofPred_eq] at hor
    obtain ⟨f, hf, hfeq⟩ := hor
    refine ⟨hab, fun x y => f ![x, y], ?_, ?_⟩
    · intro r u hu
      have h1 := hf r u hu
      convert h1 using 1
      funext i; dsimp only; congr 1; funext j; fin_cases j <;> rfl
    · have eval2 (c1 c2 : Bool) :
          f ![pairEnc a b c1, pairEnc a b c2] = pairEnc a b (c1 || c2) := by
        rw [show ![pairEnc a b c1, pairEnc a b c2] = pairEnc a b ∘ ![c1, c2] by
          funext j; fin_cases j <;> rfl]
        exact hfeq ![c1, c2]
      exact ⟨by simpa [pairEnc] using eval2 false false, by simpa [pairEnc] using eval2 false true,
        by simpa [pairEnc] using eval2 true false, by simpa [pairEnc] using eval2 true true⟩
  · by_cases hsl : HasSemilatticeEdge B a b
    · exact Or.inr (Or.inl hsl)
    · right; right; left
      simp only [C, edgeClone, Nat.zero_lt_succ, ↓reduceIte, Set.mem_ofPred_eq] at hmaj
      obtain ⟨f, hf, hfeq⟩ := hmaj
      refine ⟨hab, hsl, fun x y z => f ![x, y, z], ?_, ?_⟩
      · intro r u hu
        have h1 := hf r u hu
        convert h1 using 1
        funext i; dsimp only; congr 1; funext j; fin_cases j <;> rfl
      · intro x y hx hy
        have hmaj_eq : ∀ c1 c2 c3 : Bool,
            Cslib.majority 3 ![c1, c2, c3] = ((c1 && c2) || (c1 && c3) || (c2 && c3)) := by decide
        have eval_eq (c1 c2 c3 : Bool) :
            f ![pairEnc a b c1, pairEnc a b c2, pairEnc a b c3] =
            pairEnc a b ((c1 && c2) || (c1 && c3) || (c2 && c3)) := by
          rw [← hmaj_eq c1 c2 c3,
            show ![pairEnc a b c1, pairEnc a b c2, pairEnc a b c3] =
              pairEnc a b ∘ ![c1, c2, c3] by funext j; fin_cases j <;> rfl]
          exact hfeq ![c1, c2, c3]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨by simpa [pairEnc] using eval_eq false false false,
            by simpa [pairEnc] using eval_eq false false false,
            by simpa [pairEnc] using eval_eq false false false⟩
        · exact ⟨by simpa [pairEnc] using eval_eq false false true,
            by simpa [pairEnc] using eval_eq false true false,
            by simpa [pairEnc] using eval_eq true false false⟩
        · exact ⟨by simpa [pairEnc] using eval_eq true true false,
            by simpa [pairEnc] using eval_eq true false true,
            by simpa [pairEnc] using eval_eq false true true⟩
        · exact ⟨by simpa [pairEnc] using eval_eq true true true,
            by simpa [pairEnc] using eval_eq true true true,
            by simpa [pairEnc] using eval_eq true true true⟩
  · by_cases hsl : HasSemilatticeEdge B a b
    · exact Or.inr (Or.inl hsl)
    · by_cases hm : IsMajorityEdge B a b
      · exact Or.inr (Or.inr (Or.inl hm))
      · right; right; right
        simp only [C, edgeClone, Nat.zero_lt_succ, ↓reduceIte, Set.mem_ofPred_eq] at hmin
        obtain ⟨f, hf, hfeq⟩ := hmin
        refine ⟨hab, hsl, hm, fun x y z => f ![x, y, z], ?_, ?_⟩
        · intro r u hu
          have h1 := hf r u hu
          convert h1 using 1
          funext i; dsimp only; congr 1; funext j; fin_cases j <;> rfl
        · intro x y hx hy
          have hpar_eq : ∀ c1 c2 c3 : Bool,
              Cslib.parity 3 ![c1, c2, c3] = (c1 ^^ c2 ^^ c3) := by decide
          have eval_eq (c1 c2 c3 : Bool) :
              f ![pairEnc a b c1, pairEnc a b c2, pairEnc a b c3] =
              pairEnc a b (c1 ^^ c2 ^^ c3) := by
            rw [← hpar_eq c1 c2 c3,
              show ![pairEnc a b c1, pairEnc a b c2, pairEnc a b c3] =
                pairEnc a b ∘ ![c1, c2, c3] by funext j; fin_cases j <;> rfl]
            exact hfeq ![c1, c2, c3]
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact ⟨by simpa [pairEnc] using eval_eq false false false,
              by simpa [pairEnc] using eval_eq false false false,
              by simpa [pairEnc] using eval_eq false false false⟩
          · exact ⟨by simpa [pairEnc] using eval_eq false false true,
              by simpa [pairEnc] using eval_eq false true false,
              by simpa [pairEnc] using eval_eq true false false⟩
          · exact ⟨by simpa [pairEnc] using eval_eq true true false,
              by simpa [pairEnc] using eval_eq true false true,
              by simpa [pairEnc] using eval_eq false true true⟩
          · exact ⟨by simpa [pairEnc] using eval_eq true true true,
              by simpa [pairEnc] using eval_eq true true true,
              by simpa [pairEnc] using eval_eq true true true⟩

/-- If a conservative relational structure `B` admits a Siggers polymorphism, then every 2-element
subset `{a, b}` is a semilattice, majority, or affine edge. -/
theorem edge_trichotomy_of_siggers {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) (hB : B.IsConservativeStruct)
    {s : (Fin 6 → D) → D} (hs_pol : B.IsPolymorphism s) (hs_sig : IsSiggers s)
    {a b : D} (hab : a ≠ b) :
    HasSemilatticeEdge B a b ∨ IsMajorityEdge B a b ∨ IsAffineEdge B a b := by
  rcases edge_classification_conservative B hB hab with hproj | hrest
  · exfalso
    obtain ⟨i, hi⟩ := hproj 6 (by decide) s hs_pol
    have hmem (x y z : D) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
        (∀ j : Fin 6, (![x, x, y, y, z, z] : Fin 6 → D) j = a ∨
          (![x, x, y, y, z, z] : Fin 6 → D) j = b) ∧
        (∀ j : Fin 6, (![y, z, x, z, x, y] : Fin 6 → D) j = a ∨
          (![y, z, x, z, x, y] : Fin 6 → D) j = b) :=
      ⟨fun j => by fin_cases j <;> assumption, fun j => by fin_cases j <;> assumption⟩
    fin_cases i
    · have h1 := hs_sig a b a
      obtain ⟨hm1, hm2⟩ := hmem a b a (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      rw [hi _ hm1, hi _ hm2] at h1
      exact hab h1
    · have h1 := hs_sig a a b
      obtain ⟨hm1, hm2⟩ := hmem a a b (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      rw [hi _ hm1, hi _ hm2] at h1
      exact hab h1
    · have h1 := hs_sig a b a
      obtain ⟨hm1, hm2⟩ := hmem a b a (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      rw [hi _ hm1, hi _ hm2] at h1
      exact hab.symm h1
    · have h1 := hs_sig a a b
      obtain ⟨hm1, hm2⟩ := hmem a a b (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      rw [hi _ hm1, hi _ hm2] at h1
      exact hab h1
    · have h1 := hs_sig a a b
      obtain ⟨hm1, hm2⟩ := hmem a a b (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      rw [hi _ hm1, hi _ hm2] at h1
      exact hab.symm h1
    · have h1 := hs_sig a a b
      obtain ⟨hm1, hm2⟩ := hmem a a b (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      rw [hi _ hm1, hi _ hm2] at h1
      exact hab.symm h1
  · exact hrest



/-! ### Bulatov's Uniform Conservative Operations `(f, g, h)` -/

/-- A binary polymorphism on a conservative structure is `π₁` or `π₂` on any non-semilattice
edge. -/
private theorem pol2_proj_of_not_sl {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} (hB : B.IsConservativeStruct) {p : D → D → D} (hp : B.IsPol2 p)
    {a b : D} (hab : a ≠ b) (hnsl : ¬HasSemilatticeEdge B a b) :
    (p a b = a ∧ p b a = b) ∨ (p a b = b ∧ p b a = a) := by
  rcases hB.pol2 hp a b with h1 | h1 <;> rcases hB.pol2 hp b a with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exfalso
    exact hnsl (hasSemilatticeEdge_iff.mpr (Or.inr (isSemilatticeEdge_iff.mpr
      ⟨hab.symm, p, hp, isSemilatticeOn_iff.mpr
        ⟨hB.pol2_self hp b, h2, h1, hB.pol2_self hp a⟩⟩)))
  · exfalso
    exact hnsl (hasSemilatticeEdge_iff.mpr (Or.inl (isSemilatticeEdge_iff.mpr
      ⟨hab, p, hp, isSemilatticeOn_iff.mpr
        ⟨hB.pol2_self hp a, h1, h2, hB.pol2_self hp b⟩⟩)))
  · exact Or.inr ⟨h1, h2⟩

/-- Binary composition helper preserving `IsPol2`. -/
private theorem isPol2_comp2 {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {f g₁ g₂ : D → D → D}
    (hf : B.IsPol2 f) (hg₁ : B.IsPol2 g₁) (hg₂ : B.IsPol2 g₂) :
    B.IsPol2 (fun x y => f (g₁ x y) (g₂ x y)) := by
  rw [RelStruct.isPol2_iff] at hf hg₁ hg₂ ⊢
  intro r t₁ t₂ h1 h2
  exact hf r _ _ (hg₁ r t₁ t₂ h1 h2) (hg₂ r t₁ t₂ h1 h2)

/-- Ternary composition helper preserving `IsPol3`. -/
private theorem isPol3_comp3 {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {f g₁ g₂ g₃ : D → D → D → D}
    (hf : B.IsPol3 f) (hg₁ : B.IsPol3 g₁) (hg₂ : B.IsPol3 g₂) (hg₃ : B.IsPol3 g₃) :
    B.IsPol3 (fun x y z => f (g₁ x y z) (g₂ x y z) (g₃ x y z)) := by
  rw [RelStruct.isPol3_iff] at hf hg₁ hg₂ hg₃ ⊢
  intro r t₁ t₂ t₃ h1 h2 h3
  exact hf r _ _ _ (hg₁ r t₁ t₂ t₃ h1 h2 h3) (hg₂ r t₁ t₂ t₃ h1 h2 h3) (hg₃ r t₁ t₂ t₃ h1 h2 h3)

private theorem isPol2_fst {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) : B.IsPol2 (fun x _ => x) :=
  RelStruct.isPol2_iff.mpr fun _ _ _ h1 _ => h1

private theorem isPol2_snd {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) : B.IsPol2 (fun _ y => y) :=
  RelStruct.isPol2_iff.mpr fun _ _ _ _ h2 => h2

private theorem isPol3_proj1 {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) : B.IsPol3 (fun x _ _ => x) :=
  RelStruct.isPol3_iff.mpr fun _ _ _ _ h1 _ _ => h1

private theorem isPol3_proj2 {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) : B.IsPol3 (fun _ y _ => y) :=
  RelStruct.isPol3_iff.mpr fun _ _ _ _ _ h2 _ => h2

private theorem isPol3_proj3 {σ : Type u} {arity : σ → ℕ} {D : Type v}
    (B : RelStruct σ arity D) : B.IsPol3 (fun _ _ z => z) :=
  RelStruct.isPol3_iff.mpr fun _ _ _ _ _ _ h3 => h3

private theorem isPol3_of_pol2 {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} {f : D → D → D} (hf : B.IsPol2 f) :
    B.IsPol3 (fun x y z => f (f x y) z) := by
  rw [RelStruct.isPol2_iff] at hf
  rw [RelStruct.isPol3_iff]
  intro r t₁ t₂ t₃ h1 h2 h3
  exact hf r _ _ (hf r t₁ t₂ h1 h2) h3

/-- Classification of any ternary conservative polymorphism on a non-semilattice edge `{a, b}`:
its 3 binary minors are each projections, giving the 8 self-dual idempotent tables on `{a, b}`. -/
private theorem pol3_selfDual_on_not_sl {σ : Type u} {arity : σ → ℕ} {D : Type v}
    {B : RelStruct σ arity D} (hB : B.IsConservativeStruct) {t : D → D → D → D}
    (ht : B.IsPol3 t) {a b : D} (hab : a ≠ b) (hnsl : ¬HasSemilatticeEdge B a b) :
    ((t a a b = a ∧ t b b a = b) ∨ (t a a b = b ∧ t b b a = a)) ∧
    ((t a b a = a ∧ t b a b = b) ∨ (t a b a = b ∧ t b a b = a)) ∧
    ((t b a a = a ∧ t a b b = b) ∨ (t b a a = b ∧ t a b b = a)) := by
  have hp1 : B.IsPol2 (fun x y => t x x y) :=
    RelStruct.isPol2_iff.mpr fun r t₁ t₂ h1 h2 => ht.apply r h1 h1 h2
  have hp2 : B.IsPol2 (fun x y => t x y x) :=
    RelStruct.isPol2_iff.mpr fun r t₁ t₂ h1 h2 => ht.apply r h1 h2 h1
  have hp3 : B.IsPol2 (fun x y => t y x x) :=
    RelStruct.isPol2_iff.mpr fun r t₁ t₂ h1 h2 => ht.apply r h2 h1 h1
  exact ⟨pol2_proj_of_not_sl hB hp1 hab hnsl, pol2_proj_of_not_sl hB hp2 hab hnsl,
    pol2_proj_of_not_sl hB hp3 hab hnsl⟩

/-- For any finite conservative structure `B` where every 2-element subset is a semilattice,
majority, or affine edge, there exist uniform polymorphisms `f : D → D → D` and
`g, h : D → D → D → D` such that on every 2-element subset `{a, b}`:
1. If `{a, b}` has a semilattice edge, `f` is a semilattice operation on `{a, b}` and both `g` and
   `h` agree with `(x, y, z) ↦ f (f x y) z` on `{a, b}`;
2. If `{a, b}` is a majority edge, `f` acts as `π₁`, `g` acts as majority, and `h` acts as `π₁`;
3. If `{a, b}` is an affine edge, `f` acts as `π₁`, `g` acts as `π₁`, and `h` acts as minority. -/
theorem exists_bulatov_ops {σ : Type u} {arity : σ → ℕ} {D : Type v} [Finite D]
    (B : RelStruct σ arity D) (hB : B.IsConservativeStruct) :
    ∃ (f : D → D → D) (g h : D → D → D → D),
      B.IsPol2 f ∧ B.IsPol3 g ∧ B.IsPol3 h ∧
      (∀ a b : D, HasSemilatticeEdge B a b →
        (IsSemilatticeOn f a b ∨ IsSemilatticeOn f b a) ∧
        (∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          g x y z = f (f x y) z ∧ h x y z = f (f x y) z)) ∧
      (∀ a b : D, IsMajorityEdge B a b →
        (f a b = a ∧ f b a = b) ∧ IsMajorityOn g a b ∧
        (∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → h x y z = x)) ∧
      (∀ a b : D, IsAffineEdge B a b →
        (f a b = a ∧ f b a = b) ∧
        (∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → g x y z = x) ∧
        IsMinorityOn h a b) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  -- Step 1: Construct uniform binary `f`.
  let norm2 (p : D → D → D) : D → D → D := fun x y => p x (p y x)
  have hnorm2_pol : ∀ p, B.IsPol2 p → B.IsPol2 (norm2 p) := fun p hp =>
    isPol2_comp2 hp (isPol2_fst B) (isPol2_comp2 hp (isPol2_snd B) (isPol2_fst B))
  have hnorm2_sl : ∀ p a b, IsSemilatticeOn p a b → IsSemilatticeOn (norm2 p) a b := by
    intro p a b h
    obtain ⟨haa, hab, hba, hbb⟩ := isSemilatticeOn_iff.mp h
    rw [isSemilatticeOn_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [norm2, haa, hab, hba, hbb]
  have hnorm2_nsl : ∀ p, B.IsPol2 p → ∀ a b, a ≠ b → ¬HasSemilatticeEdge B a b →
      norm2 p a b = a ∧ norm2 p b a = b := by
    intro p hp a b hab hnsl
    rcases pol2_proj_of_not_sl hB hp hab hnsl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [norm2, h1, h2, hB.pol2_self hp]
  have hf_rec : ∀ S : Finset (D × D),
      ∃ f : D → D → D, B.IsPol2 f ∧
        (∀ p ∈ S, HasSemilatticeEdge B p.1 p.2 →
          IsSemilatticeOn f p.1 p.2 ∨ IsSemilatticeOn f p.2 p.1) ∧
        (∀ a b, a ≠ b → ¬HasSemilatticeEdge B a b → f a b = a ∧ f b a = b) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun x _ => x, isPol2_fst B, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    | @insert p S _ ih =>
      obtain ⟨f₀, hf₀_pol, hf₀_sl, hf₀_nsl⟩ := ih
      by_cases hp : HasSemilatticeEdge B p.1 p.2
      · have hq : ∃ q : D → D → D, B.IsPol2 q ∧
            (IsSemilatticeOn q p.1 p.2 ∨ IsSemilatticeOn q p.2 p.1) := by
          rcases hasSemilatticeEdge_iff.mp hp with h1 | h2
          · obtain ⟨_, q, hq, hqsl⟩ := isSemilatticeEdge_iff.mp h1
            exact ⟨q, hq, Or.inl hqsl⟩
          · obtain ⟨_, q, hq, hqsl⟩ := isSemilatticeEdge_iff.mp h2
            exact ⟨q, hq, Or.inr hqsl⟩
        obtain ⟨q, hq_pol, hq_sl⟩ := hq
        let f₁ : D → D → D := norm2 (fun x y => q (f₀ x y) (f₀ y x))
        have hf₁_pol : B.IsPol2 f₁ :=
          hnorm2_pol _ (isPol2_comp2 hq_pol hf₀_pol
            (isPol2_comp2 hf₀_pol (isPol2_snd B) (isPol2_fst B)))
        have hf₁_keep : ∀ a b, (IsSemilatticeOn f₀ a b ∨ IsSemilatticeOn f₀ b a) →
            IsSemilatticeOn f₁ a b ∨ IsSemilatticeOn f₁ b a := by
          intro a b hf0
          rcases hf0 with h1 | h2
          · obtain ⟨h11, h12, h21, h22⟩ := isSemilatticeOn_iff.mp h1
            exact Or.inl (hnorm2_sl (fun x y => q (f₀ x y) (f₀ y x)) a b (isSemilatticeOn_iff.mpr
              ⟨by simp [h11, hB.pol2_self hq_pol], by simp [h12, h21, hB.pol2_self hq_pol],
               by simp [h12, h21, hB.pol2_self hq_pol], by simp [h22, hB.pol2_self hq_pol]⟩))
          · obtain ⟨h22, h21, h12, h11⟩ := isSemilatticeOn_iff.mp h2
            exact Or.inr (hnorm2_sl (fun x y => q (f₀ x y) (f₀ y x)) b a (isSemilatticeOn_iff.mpr
              ⟨by simp [h22, hB.pol2_self hq_pol], by simp [h12, h21, hB.pol2_self hq_pol],
               by simp [h12, h21, hB.pol2_self hq_pol], by simp [h11, hB.pol2_self hq_pol]⟩))
        refine ⟨f₁, hf₁_pol, ?_, ?_⟩
        · intro r hr hr_sl
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · by_cases hf0r : IsSemilatticeOn f₀ r.1 r.2 ∨ IsSemilatticeOn f₀ r.2 r.1
            · exact hf₁_keep r.1 r.2 hf0r
            · rcases hB.pol2 hf₀_pol r.1 r.2 with h12 | h12 <;>
                rcases hB.pol2 hf₀_pol r.2 r.1 with h21 | h21
              · rcases hq_sl with hq1 | hq2
                · obtain ⟨q11, q12, q21, q22⟩ := isSemilatticeOn_iff.mp hq1
                  exact Or.inl (hnorm2_sl (fun x y => q (f₀ x y) (f₀ y x)) r.1 r.2
                    (isSemilatticeOn_iff.mpr
                      ⟨by simp [q11, hB.pol2_self hf₀_pol], by simp [h12, h21, q12],
                       by simp [h12, h21, q21], by simp [q22, hB.pol2_self hf₀_pol]⟩))
                · obtain ⟨q22, q21, q12, q11⟩ := isSemilatticeOn_iff.mp hq2
                  exact Or.inr (hnorm2_sl (fun x y => q (f₀ x y) (f₀ y x)) r.2 r.1
                    (isSemilatticeOn_iff.mpr
                      ⟨by simp [q22, hB.pol2_self hf₀_pol], by simp [h12, h21, q21],
                       by simp [h12, h21, q12], by simp [q11, hB.pol2_self hf₀_pol]⟩))
              · exact (hf0r (Or.inr (isSemilatticeOn_iff.mpr
                  ⟨hB.pol2_self hf₀_pol r.2, h21, h12, hB.pol2_self hf₀_pol r.1⟩))).elim
              · exact (hf0r (Or.inl (isSemilatticeOn_iff.mpr
                  ⟨hB.pol2_self hf₀_pol r.1, h12, h21, hB.pol2_self hf₀_pol r.2⟩))).elim
              · rcases hq_sl with hq1 | hq2
                · obtain ⟨q11, q12, q21, q22⟩ := isSemilatticeOn_iff.mp hq1
                  exact Or.inl (hnorm2_sl (fun x y => q (f₀ x y) (f₀ y x)) r.1 r.2
                    (isSemilatticeOn_iff.mpr
                      ⟨by simp [q11, hB.pol2_self hf₀_pol], by simp [h12, h21, q21],
                       by simp [h12, h21, q12], by simp [q22, hB.pol2_self hf₀_pol]⟩))
                · obtain ⟨q22, q21, q12, q11⟩ := isSemilatticeOn_iff.mp hq2
                  exact Or.inr (hnorm2_sl (fun x y => q (f₀ x y) (f₀ y x)) r.2 r.1
                    (isSemilatticeOn_iff.mpr
                      ⟨by simp [q22, hB.pol2_self hf₀_pol], by simp [h12, h21, q12],
                       by simp [h12, h21, q21], by simp [q11, hB.pol2_self hf₀_pol]⟩))
          · exact hf₁_keep r.1 r.2 (hf₀_sl r hrS hr_sl)
        · intro a b hab hnsl
          exact hnorm2_nsl _ (isPol2_comp2 hq_pol hf₀_pol
            (isPol2_comp2 hf₀_pol (isPol2_snd B) (isPol2_fst B))) a b hab hnsl
      · refine ⟨f₀, hf₀_pol, fun r hr hr_sl => ?_, hf₀_nsl⟩
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact (hp hr_sl).elim
        · exact hf₀_sl r hrS hr_sl
  obtain ⟨f, hf_pol, hf_sl_all, hf_nsl⟩ := hf_rec Finset.univ
  have hf_sl : ∀ a b, HasSemilatticeEdge B a b →
      IsSemilatticeOn f a b ∨ IsSemilatticeOn f b a :=
    fun a b h => hf_sl_all (a, b) (Finset.mem_univ _) h
  let f₃ : D → D → D → D := fun x y z => f (f x y) z
  have hf₃_pol : B.IsPol3 f₃ := isPol3_of_pol2 hf_pol
  have hf₃_perm_sl : ∀ a b, (IsSemilatticeOn f a b ∨ IsSemilatticeOn f b a) →
      ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
        f₃ y z x = f₃ x y z ∧ f₃ z x y = f₃ x y z ∧ f₃ x y (f₃ x y z) = f₃ x y z ∧
        f₃ x (f₃ x y z) z = f₃ x y z ∧ f₃ (f₃ x y z) y z = f₃ x y z := by
    intro a b hsl x y z hx hy hz
    rcases hsl with h1 | h2
    · obtain ⟨haa, hab, hba, hbb⟩ := isSemilatticeOn_iff.mp h1
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [f₃, haa, hab, hba, hbb]
    · obtain ⟨hbb, hba, hab, haa⟩ := isSemilatticeOn_iff.mp h2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [f₃, haa, hab, hba, hbb]
  -- Step 2: Construct uniform ternary `g` (`f₃` on SL, `maj` on maj, `π₁` on aff).
  let liftSL (t : D → D → D → D) : D → D → D → D :=
    fun x y z => t (f₃ x y z) (f₃ y z x) (f₃ z x y)
  let cleanG1 (t : D → D → D → D) : D → D → D → D := fun x y z => t (t x y z) y z
  let cleanG2 (t : D → D → D → D) : D → D → D → D := fun x y z => t x (t x y z) z
  let cleanG3 (t : D → D → D → D) : D → D → D → D := fun x y z => t x y (t x y z)
  let cleanG4 (t : D → D → D → D) : D → D → D → D := fun x y z => t x (t z x y) (t y z x)
  let normG (t : D → D → D → D) : D → D → D → D :=
    cleanG4 (cleanG3 (cleanG2 (cleanG1 (liftSL t))))
  have hnormG_pol : ∀ t, B.IsPol3 t → B.IsPol3 (normG t) := by
    intro t ht
    have h0 : B.IsPol3 (liftSL t) :=
      isPol3_comp3 ht hf₃_pol
        (isPol3_comp3 hf₃_pol (isPol3_proj2 B) (isPol3_proj3 B) (isPol3_proj1 B))
        (isPol3_comp3 hf₃_pol (isPol3_proj3 B) (isPol3_proj1 B) (isPol3_proj2 B))
    have h1 : B.IsPol3 (cleanG1 (liftSL t)) :=
      isPol3_comp3 h0 h0 (isPol3_proj2 B) (isPol3_proj3 B)
    have h2 : B.IsPol3 (cleanG2 (cleanG1 (liftSL t))) :=
      isPol3_comp3 h1 (isPol3_proj1 B) h1 (isPol3_proj3 B)
    have h3 : B.IsPol3 (cleanG3 (cleanG2 (cleanG1 (liftSL t)))) :=
      isPol3_comp3 h2 (isPol3_proj1 B) (isPol3_proj2 B) h2
    exact isPol3_comp3 h3 (isPol3_proj1 B)
      (isPol3_comp3 h3 (isPol3_proj3 B) (isPol3_proj1 B) (isPol3_proj2 B))
      (isPol3_comp3 h3 (isPol3_proj2 B) (isPol3_proj3 B) (isPol3_proj1 B))
  have hnormG_sl : ∀ t, B.IsPol3 t → ∀ a b, HasSemilatticeEdge B a b →
      ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
        normG t x y z = f₃ x y z := by
    intro t ht a b hsl x y z hx hy hz
    have hlift : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        liftSL t u v w = f₃ u v w := by
      intro u v w hu hv hw
      obtain ⟨h1, h2, _⟩ := hf₃_perm_sl a b (hf_sl a b hsl) u v w hu hv hw
      simp [liftSL, h1, h2, hB.pol3_self ht]
    have hmem : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        f₃ u v w = a ∨ f₃ u v w = b := fun u v w hu hv hw => by
      rcases hB.pol3 hf₃_pol u v w with h | h | h <;> simp [h, hu, hv, hw]
    have hc1 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanG1 (liftSL t) u v w = f₃ u v w := by
      intro u v w hu hv hw
      simp only [cleanG1, hlift u v w hu hv hw, hlift _ v w (hmem u v w hu hv hw) hv hw]
      exact (hf₃_perm_sl a b (hf_sl a b hsl) u v w hu hv hw).2.2.2.2
    have hc2 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanG2 (cleanG1 (liftSL t)) u v w = f₃ u v w := by
      intro u v w hu hv hw
      simp only [cleanG2, hc1 u v w hu hv hw, hc1 u _ w hu (hmem u v w hu hv hw) hw]
      exact (hf₃_perm_sl a b (hf_sl a b hsl) u v w hu hv hw).2.2.2.1
    have hc3 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanG3 (cleanG2 (cleanG1 (liftSL t))) u v w = f₃ u v w := by
      intro u v w hu hv hw
      simp only [cleanG3, hc2 u v w hu hv hw, hc2 u v _ hu hv (hmem u v w hu hv hw)]
      exact (hf₃_perm_sl a b (hf_sl a b hsl) u v w hu hv hw).2.2.1
    simp only [normG, cleanG4, hc3 z x y hz hx hy, hc3 y z x hy hz hx,
      hc3 x _ _ hx (hmem z x y hz hx hy) (hmem y z x hy hz hx)]
    obtain ⟨h1, h2, _⟩ := hf₃_perm_sl a b (hf_sl a b hsl) x y z hx hy hz
    rw [h1, h2]
    rcases hf_sl a b hsl with h1' | h2'
    · obtain ⟨haa, hab, hba, hbb⟩ := isSemilatticeOn_iff.mp h1'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [f₃, haa, hab, hba, hbb]
    · obtain ⟨hbb, hba, hab, haa⟩ := isSemilatticeOn_iff.mp h2'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [f₃, haa, hab, hba, hbb]
  have hnormG_nsl : ∀ t, B.IsPol3 t → ∀ a b, a ≠ b → ¬HasSemilatticeEdge B a b →
      (IsMajorityOn (normG t) a b ∨
        ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → normG t x y z = x) ∧
      (IsMajorityOn t a b → IsMajorityOn (normG t) a b) := by
    intro t ht a b hab hnsl
    have hf_pi1 := hf_nsl a b hab hnsl
    have hlift_eq : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
        liftSL t x y z = t x y z := by
      intro x y z hx hy hz
      have hf3_eq : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
          f₃ u v w = u := fun u v w hu hv hw => by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp [f₃, hf_pi1.1, hf_pi1.2, hB.pol2_self hf_pol]
      simp [liftSL, hf3_eq x y z hx hy hz, hf3_eq y z x hy hz hx, hf3_eq z x y hz hx hy]
    have hself := hB.pol3_self ht
    obtain ⟨h1, h2, h3⟩ := pol3_selfDual_on_not_sl hB ht hab hnsl
    have hc_eval : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
        normG t x y z =
          let u1 (p q r : D) := t (t p q r) q r
          let u2 (p q r : D) := u1 p (u1 p q r) r
          let u3 (p q r : D) := u2 p q (u2 p q r)
          u3 x (u3 z x y) (u3 y z x) := by
      intro x y z hx hy hz
      have mem_t : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          t p q r = a ∨ t p q r = b := fun p q r hp hq hr => by
        rcases hB.pol3 ht p q r with h | h | h <;> simp [h, hp, hq, hr]
      have h1' : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          cleanG1 (liftSL t) p q r = t (t p q r) q r := fun p q r hp hq hr => by
        simp [cleanG1, hlift_eq p q r hp hq hr, hlift_eq _ q r (mem_t p q r hp hq hr) hq hr]
      have mem1 : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          t (t p q r) q r = a ∨ t (t p q r) q r = b :=
        fun p q r hp hq hr => mem_t _ q r (mem_t p q r hp hq hr) hq hr
      have h2' : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          cleanG2 (cleanG1 (liftSL t)) p q r =
            let u1 (p q r : D) := t (t p q r) q r
            u1 p (u1 p q r) r := fun p q r hp hq hr => by
        simp [cleanG2, h1' p q r hp hq hr, h1' p _ r hp (mem1 p q r hp hq hr) hr]
      have mem2 : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          (let u1 (p q r : D) := t (t p q r) q r; u1 p (u1 p q r) r) = a ∨
          (let u1 (p q r : D) := t (t p q r) q r; u1 p (u1 p q r) r) = b :=
        fun p q r hp hq hr => mem1 p _ r hp (mem1 p q r hp hq hr) hr
      have h3' : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          cleanG3 (cleanG2 (cleanG1 (liftSL t))) p q r =
            let u1 (p q r : D) := t (t p q r) q r
            let u2 (p q r : D) := u1 p (u1 p q r) r
            u2 p q (u2 p q r) := fun p q r hp hq hr => by
        simp [cleanG3, h2' p q r hp hq hr, h2' p q _ hp hq (mem2 p q r hp hq hr)]
      have mem3 : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          (let u1 (p q r : D) := t (t p q r) q r
           let u2 (p q r : D) := u1 p (u1 p q r) r
           u2 p q (u2 p q r)) = a ∨
          (let u1 (p q r : D) := t (t p q r) q r
           let u2 (p q r : D) := u1 p (u1 p q r) r
           u2 p q (u2 p q r)) = b :=
        fun p q r hp hq hr => mem2 p q _ hp hq (mem2 p q r hp hq hr)
      simp only [normG, cleanG4, h3' z x y hz hx hy, h3' y z x hy hz hx,
        h3' x _ _ hx (mem3 z x y hz hx hy) (mem3 y z x hy hz hx)]
    rcases h1 with ⟨haab, hbba⟩ | ⟨haab, hbba⟩ <;>
      rcases h2 with ⟨haba, hbab⟩ | ⟨haba, hbab⟩ <;>
      rcases h3 with ⟨hbaa, habb⟩ | ⟨hbaa, habb⟩
    · have hm : IsMajorityOn (normG t) a b := isMajorityOn_iff.mpr fun x y hx hy => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inl hm, fun _ => hm⟩
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normG t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := ((isMajorityOn_iff.mp hm) a b (Or.inl rfl) (Or.inr rfl)).2.2
        exact (hab (this.symm.trans hbaa)).elim⟩
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normG t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := ((isMajorityOn_iff.mp hm) a b (Or.inl rfl) (Or.inr rfl)).2.1
        exact (hab (this.symm.trans haba)).elim⟩
    · have hm : IsMajorityOn (normG t) a b := isMajorityOn_iff.mpr fun x y hx hy => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inl hm, fun _ => hm⟩
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normG t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := ((isMajorityOn_iff.mp hm) a b (Or.inl rfl) (Or.inr rfl)).1
        exact (hab (this.symm.trans haab)).elim⟩
    · have hm : IsMajorityOn (normG t) a b := isMajorityOn_iff.mpr fun x y hx hy => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inl hm, fun _ => hm⟩
    · have hm : IsMajorityOn (normG t) a b := isMajorityOn_iff.mpr fun x y hx hy => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inl hm, fun _ => hm⟩
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normG t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := ((isMajorityOn_iff.mp hm) a b (Or.inl rfl) (Or.inr rfl)).1
        exact (hab (this.symm.trans haab)).elim⟩
  have hg_rec : ∀ S : Finset (D × D),
      ∃ g : D → D → D → D, B.IsPol3 g ∧
        (∀ a b, HasSemilatticeEdge B a b →
          ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → g x y z = f₃ x y z) ∧
        (∀ a b, a ≠ b → ¬HasSemilatticeEdge B a b →
          IsMajorityOn g a b ∨
            ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → g x y z = x) ∧
        (∀ p ∈ S, IsMajorityEdge B p.1 p.2 → IsMajorityOn g p.1 p.2) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨normG (fun x _ _ => x), hnormG_pol _ (isPol3_proj1 B),
        hnormG_sl _ (isPol3_proj1 B),
        fun a b hab hnsl => (hnormG_nsl _ (isPol3_proj1 B) a b hab hnsl).1,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert p S _ ih =>
      obtain ⟨g₀, hg₀_pol, hg₀_sl, hg₀_inv, hg₀_maj⟩ := ih
      by_cases hp : IsMajorityEdge B p.1 p.2
      · obtain ⟨hp_ne, hp_nsl, q, hq_pol, hq_maj⟩ := isMajorityEdge_iff.mp hp
        let q' := normG q
        have hq'_pol : B.IsPol3 q' := hnormG_pol q hq_pol
        have hq'_maj : IsMajorityOn q' p.1 p.2 :=
          (hnormG_nsl q hq_pol p.1 p.2 hp_ne hp_nsl).2 hq_maj
        let g₁ : D → D → D → D := fun x y z => q' (g₀ x y z) (g₀ y z x) (g₀ z x y)
        have hg₁_pol : B.IsPol3 g₁ :=
          isPol3_comp3 hq'_pol hg₀_pol
            (isPol3_comp3 hg₀_pol (isPol3_proj2 B) (isPol3_proj3 B) (isPol3_proj1 B))
            (isPol3_comp3 hg₀_pol (isPol3_proj3 B) (isPol3_proj1 B) (isPol3_proj2 B))
        have hg₁_keep_maj : ∀ a b, IsMajorityOn g₀ a b → IsMajorityOn g₁ a b := by
          intro a b hm
          rw [isMajorityOn_iff] at hm ⊢
          intro x y hx hy
          have hxy := hm x y hx hy
          refine ⟨?_, ?_, ?_⟩ <;>
            simp [g₁, hxy.1, hxy.2.1, hxy.2.2, hB.pol3_self hq'_pol]
        refine ⟨g₁, hg₁_pol, ?_, ?_, ?_⟩
        · intro a b hsl x y z hx hy hz
          rw [show g₁ x y z = q' (g₀ x y z) (g₀ y z x) (g₀ z x y) from rfl,
            hg₀_sl a b hsl x y z hx hy hz, hg₀_sl a b hsl y z x hy hz hx,
            hg₀_sl a b hsl z x y hz hx hy]
          obtain ⟨h1, h2, _⟩ := hf₃_perm_sl a b (hf_sl a b hsl) x y z hx hy hz
          rw [h1, h2, hB.pol3_self hq'_pol]
        · intro a b hab hnsl
          rcases hg₀_inv a b hab hnsl with hm | hpi
          · exact Or.inl (hg₁_keep_maj a b hm)
          · have hg₁_eq : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
                g₁ x y z = q' x y z := fun x y z hx hy hz => by
              simp [g₁, hpi x y z hx hy hz, hpi y z x hy hz hx, hpi z x y hz hx hy]
            rcases (hnormG_nsl q hq_pol a b hab hnsl).1 with hqm | hqpi
            · left
              rw [isMajorityOn_iff] at hqm ⊢
              intro x y hx hy
              rw [hg₁_eq x x y hx hx hy, hg₁_eq x y x hx hy hx, hg₁_eq y x x hy hx hx]
              exact hqm x y hx hy
            · right
              intro x y z hx hy hz
              rw [hg₁_eq x y z hx hy hz]
              exact hqpi x y z hx hy hz
        · intro r hr hr_maj
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · rcases hg₀_inv r.1 r.2 hp_ne hp_nsl with hm | hpi
            · exact hg₁_keep_maj r.1 r.2 hm
            · rw [isMajorityOn_iff]
              intro x y hx hy
              simp only [g₁, hpi x x y hx hx hy, hpi x y x hx hy hx, hpi y x x hy hx hx]
              exact isMajorityOn_iff.mp hq'_maj x y hx hy
          · exact hg₁_keep_maj r.1 r.2 (hg₀_maj r hrS hr_maj)
      · refine ⟨g₀, hg₀_pol, hg₀_sl, hg₀_inv, fun r hr hr_maj => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact (hp hr_maj).elim
        · exact hg₀_maj r hrS hr_maj
  obtain ⟨g, hg_pol, hg_sl, hg_inv, hg_maj_all⟩ := hg_rec Finset.univ
  have hg_maj : ∀ a b, IsMajorityEdge B a b → IsMajorityOn g a b :=
    fun a b h => hg_maj_all (a, b) (Finset.mem_univ _) h
  have hg_aff : ∀ a b, IsAffineEdge B a b →
      ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → g x y z = x := by
    intro a b haff
    obtain ⟨hne, hnsl, hnmaj, _⟩ := isAffineEdge_iff.mp haff
    rcases hg_inv a b hne hnsl with hm | hpi
    · exact (hnmaj (isMajorityEdge_iff.mpr ⟨hne, hnsl, g, hg_pol, hm⟩)).elim
    · exact hpi
  -- Step 3: Construct uniform ternary `h` (`f₃` on SL, `π₁` on maj, `min` on aff).
  let cleanH1 (t : D → D → D → D) : D → D → D → D := fun x y z => g (t x y z) x x
  let cleanH2 (t : D → D → D → D) : D → D → D → D := fun x y z => t x x (t x y z)
  let cleanH3 (t : D → D → D → D) : D → D → D → D := fun x y z => t x (t x y z) x
  let normH (t : D → D → D → D) : D → D → D → D := cleanH3 (cleanH2 (cleanH1 (liftSL t)))
  have hnormH_pol : ∀ t, B.IsPol3 t → B.IsPol3 (normH t) := by
    intro t ht
    have h0 : B.IsPol3 (liftSL t) :=
      isPol3_comp3 ht hf₃_pol
        (isPol3_comp3 hf₃_pol (isPol3_proj2 B) (isPol3_proj3 B) (isPol3_proj1 B))
        (isPol3_comp3 hf₃_pol (isPol3_proj3 B) (isPol3_proj1 B) (isPol3_proj2 B))
    have h1 : B.IsPol3 (cleanH1 (liftSL t)) :=
      isPol3_comp3 hg_pol h0 (isPol3_proj1 B) (isPol3_proj1 B)
    have h2 : B.IsPol3 (cleanH2 (cleanH1 (liftSL t))) :=
      isPol3_comp3 h1 (isPol3_proj1 B) (isPol3_proj1 B) h1
    exact isPol3_comp3 h2 (isPol3_proj1 B) h2 (isPol3_proj1 B)
  have hnormH_sl : ∀ t, B.IsPol3 t → ∀ a b, HasSemilatticeEdge B a b →
      ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
        normH t x y z = f₃ x y z := by
    intro t ht a b hsl x y z hx hy hz
    have hmem : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        f₃ u v w = a ∨ f₃ u v w = b := fun u v w hu hv hw => by
      rcases hB.pol3 hf₃_pol u v w with h | h | h <;> simp [h, hu, hv, hw]
    have h1 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanH1 (liftSL t) u v w = f₃ u v w := by
      intro u v w hu hv hw
      obtain ⟨p1, p2, _⟩ := hf₃_perm_sl a b (hf_sl a b hsl) u v w hu hv hw
      have hlift : liftSL t u v w = f₃ u v w := by simp [liftSL, p1, p2, hB.pol3_self ht]
      simp only [cleanH1, hlift, hg_sl a b hsl _ u u (hmem u v w hu hv hw) hu hu]
      rcases hf_sl a b hsl with h1' | h2'
      · obtain ⟨haa, hab, hba, hbb⟩ := isSemilatticeOn_iff.mp h1'
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp [f₃, haa, hab, hba, hbb]
      · obtain ⟨hbb, hba, hab, haa⟩ := isSemilatticeOn_iff.mp h2'
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp [f₃, haa, hab, hba, hbb]
    have h2 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanH2 (cleanH1 (liftSL t)) u v w = f₃ u v w := by
      intro u v w hu hv hw
      simp only [cleanH2, h1 u v w hu hv hw, h1 u u _ hu hu (hmem u v w hu hv hw)]
      rcases hf_sl a b hsl with h1' | h2'
      · obtain ⟨haa, hab, hba, hbb⟩ := isSemilatticeOn_iff.mp h1'
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp [f₃, haa, hab, hba, hbb]
      · obtain ⟨hbb, hba, hab, haa⟩ := isSemilatticeOn_iff.mp h2'
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
          simp [f₃, haa, hab, hba, hbb]
    simp only [normH, cleanH3, h2 x y z hx hy hz, h2 x _ x hx (hmem x y z hx hy hz) hx]
    rcases hf_sl a b hsl with h1' | h2'
    · obtain ⟨haa, hab, hba, hbb⟩ := isSemilatticeOn_iff.mp h1'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [f₃, haa, hab, hba, hbb]
    · obtain ⟨hbb, hba, hab, haa⟩ := isSemilatticeOn_iff.mp h2'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [f₃, haa, hab, hba, hbb]
  have hnormH_maj : ∀ t, B.IsPol3 t → ∀ a b, IsMajorityEdge B a b →
      ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → normH t x y z = x := by
    intro t ht a b hmaj x y z hx hy hz
    have h1 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanH1 (liftSL t) u v w = u := by
      intro u v w hu hv hw
      have h0 : liftSL t u v w = a ∨ liftSL t u v w = b := by
        have hpol0 : B.IsPol3 (liftSL t) :=
          isPol3_comp3 ht hf₃_pol
            (isPol3_comp3 hf₃_pol (isPol3_proj2 B) (isPol3_proj3 B) (isPol3_proj1 B))
            (isPol3_comp3 hf₃_pol (isPol3_proj3 B) (isPol3_proj1 B) (isPol3_proj2 B))
        rcases hB.pol3 hpol0 u v w with h | h | h <;> simp [h, hu, hv, hw]
      exact (isMajorityOn_iff.mp (hg_maj a b hmaj) u (liftSL t u v w) hu h0).2.2
    have h2 : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanH2 (cleanH1 (liftSL t)) u v w = u := fun u v w hu hv hw => by
      simp [cleanH2, h1 u v w hu hv hw, h1 u u u hu hu hu]
    simp [normH, cleanH3, h2 x y z hx hy hz, h2 x x x hx hx hx]
  have hnormH_aff : ∀ t, B.IsPol3 t → ∀ a b, IsAffineEdge B a b →
      (IsMinorityOn (normH t) a b ∨
        ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → normH t x y z = x) ∧
      (IsMinorityOn t a b → IsMinorityOn (normH t) a b) := by
    intro t ht a b haff
    obtain ⟨hne, hnsl, hnmaj, _⟩ := isAffineEdge_iff.mp haff
    have hf_pi1 := hf_nsl a b hne hnsl
    have hself := hB.pol3_self ht
    have h1_eq : ∀ u v w, (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        cleanH1 (liftSL t) u v w = t u v w := by
      intro u v w hu hv hw
      have hf3_eq : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          f₃ p q r = p := fun p q r hp hq hr => by
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
          simp [f₃, hf_pi1.1, hf_pi1.2, hB.pol2_self hf_pol]
      have hlift : liftSL t u v w = t u v w := by
        simp [liftSL, hf3_eq u v w hu hv hw, hf3_eq v w u hv hw hu, hf3_eq w u v hw hu hv]
      have htmem : t u v w = a ∨ t u v w = b := by
        rcases hB.pol3 ht u v w with h | h | h <;> simp [h, hu, hv, hw]
      simp [cleanH1, hlift, hg_aff a b haff _ u u htmem hu hu]
    have hc_eval : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
        normH t x y z =
          let u2 (p q r : D) := t p p (t p q r)
          u2 x (u2 x y z) x := by
      intro x y z hx hy hz
      have mem_t : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          t p q r = a ∨ t p q r = b := fun p q r hp hq hr => by
        rcases hB.pol3 ht p q r with h | h | h <;> simp [h, hp, hq, hr]
      have h2' : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          cleanH2 (cleanH1 (liftSL t)) p q r = t p p (t p q r) := fun p q r hp hq hr => by
        simp [cleanH2, h1_eq p q r hp hq hr, h1_eq p p _ hp hp (mem_t p q r hp hq hr)]
      have mem2 : ∀ p q r, (p = a ∨ p = b) → (q = a ∨ q = b) → (r = a ∨ r = b) →
          t p p (t p q r) = a ∨ t p p (t p q r) = b :=
        fun p q r hp hq hr => mem_t p p _ hp hp (mem_t p q r hp hq hr)
      simp only [normH, cleanH3, h2' x y z hx hy hz, h2' x _ x hx (mem2 x y z hx hy hz) hx]
    obtain ⟨h1, h2, h3⟩ := pol3_selfDual_on_not_sl hB ht hne hnsl
    have hno_skew1 : ¬(t a a b = a ∧ t b b a = b ∧ t a b a = a ∧ t b a b = b ∧
        t b a a = a ∧ t a b b = b) := fun ⟨k1, k2, k3, k4, k5, k6⟩ =>
      hnmaj (isMajorityEdge_iff.mpr ⟨hne, hnsl, t, ht, isMajorityOn_iff.mpr fun x y hx hy => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [k1, k2, k3, k4, k5, k6, hself]⟩)
    have hno_skew2 : ¬(t a a b = a ∧ t b b a = b ∧ t a b a = b ∧ t b a b = a ∧
        t b a a = b ∧ t a b b = a) := fun ⟨k1, k2, k3, k4, k5, k6⟩ => by
      have hm : IsMajorityOn (fun x y z => t x y (t x y z)) a b :=
        isMajorityOn_iff.mpr fun x y hx hy => by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [k1, k2, k3, k4, k5, k6, hself]
      exact hnmaj (isMajorityEdge_iff.mpr
        ⟨hne, hnsl, _, isPol3_comp3 ht (isPol3_proj1 B) (isPol3_proj2 B) ht, hm⟩)
    have hno_skew3 : ¬(t a a b = b ∧ t b b a = a ∧ t a b a = a ∧ t b a b = b ∧
        t b a a = b ∧ t a b b = a) := fun ⟨k1, k2, k3, k4, k5, k6⟩ => by
      have hm : IsMajorityOn (fun x y z => t x (t x y z) z) a b :=
        isMajorityOn_iff.mpr fun x y hx hy => by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [k1, k2, k3, k4, k5, k6, hself]
      exact hnmaj (isMajorityEdge_iff.mpr
        ⟨hne, hnsl, _, isPol3_comp3 ht (isPol3_proj1 B) ht (isPol3_proj3 B), hm⟩)
    have hno_skew4 : ¬(t a a b = b ∧ t b b a = a ∧ t a b a = b ∧ t b a b = a ∧
        t b a a = a ∧ t a b b = b) := fun ⟨k1, k2, k3, k4, k5, k6⟩ => by
      have hm : IsMajorityOn (fun x y z => t (t x y z) y z) a b :=
        isMajorityOn_iff.mpr fun x y hx hy => by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [k1, k2, k3, k4, k5, k6, hself]
      exact hnmaj (isMajorityEdge_iff.mpr
        ⟨hne, hnsl, _, isPol3_comp3 ht ht (isPol3_proj2 B) (isPol3_proj3 B), hm⟩)
    rcases h1 with ⟨haab, hbba⟩ | ⟨haab, hbba⟩ <;>
      rcases h2 with ⟨haba, hbab⟩ | ⟨haba, hbab⟩ <;>
      rcases h3 with ⟨hbaa, habb⟩ | ⟨hbaa, habb⟩
    · exact (hno_skew1 ⟨haab, hbba, haba, hbab, hbaa, habb⟩).elim
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normH t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := (isMinorityOn_iff.mp hm a b (Or.inl rfl) (Or.inr rfl)).1
        exact (hne (haab.symm.trans this)).elim⟩
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normH t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := (isMinorityOn_iff.mp hm a b (Or.inl rfl) (Or.inr rfl)).1
        exact (hne (haab.symm.trans this)).elim⟩
    · exact (hno_skew2 ⟨haab, hbba, haba, hbab, hbaa, habb⟩).elim
    · have hpi : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
          normH t x y z = x := fun x y z hx hy hz => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inr hpi, fun hm => by
        have := (isMinorityOn_iff.mp hm a b (Or.inl rfl) (Or.inr rfl)).2.1
        exact (hne (haba.symm.trans this)).elim⟩
    · exact (hno_skew3 ⟨haab, hbba, haba, hbab, hbaa, habb⟩).elim
    · exact (hno_skew4 ⟨haab, hbba, haba, hbab, hbaa, habb⟩).elim
    · have hm : IsMinorityOn (normH t) a b := isMinorityOn_iff.mpr fun x y hx hy => by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc_eval, haab, hbba, haba, hbab, hbaa, habb, hself]
      exact ⟨Or.inl hm, fun _ => hm⟩
  have hh_rec : ∀ S : Finset (D × D),
      ∃ h : D → D → D → D, B.IsPol3 h ∧
        (∀ a b, HasSemilatticeEdge B a b →
          ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → h x y z = f₃ x y z) ∧
        (∀ a b, IsMajorityEdge B a b →
          ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → h x y z = x) ∧
        (∀ a b, IsAffineEdge B a b →
          IsMinorityOn h a b ∨
            ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → h x y z = x) ∧
        (∀ p ∈ S, IsAffineEdge B p.1 p.2 → IsMinorityOn h p.1 p.2) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨normH (fun x _ _ => x), hnormH_pol _ (isPol3_proj1 B),
        hnormH_sl _ (isPol3_proj1 B), hnormH_maj _ (isPol3_proj1 B),
        fun a b haff => (hnormH_aff _ (isPol3_proj1 B) a b haff).1,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert p S _ ih =>
      obtain ⟨h₀, hh₀_pol, hh₀_sl, hh₀_maj, hh₀_inv, hh₀_aff⟩ := ih
      by_cases hp : IsAffineEdge B p.1 p.2
      · obtain ⟨_, _, _, q, hq_pol, hq_min⟩ := isAffineEdge_iff.mp hp
        let q' := normH q
        have hq'_pol : B.IsPol3 q' := hnormH_pol q hq_pol
        have hq'_maj := hnormH_maj q hq_pol
        have hq'_min : IsMinorityOn q' p.1 p.2 := (hnormH_aff q hq_pol p.1 p.2 hp).2 hq_min
        let h₁ : D → D → D → D := fun x y z => q' (h₀ x y z) (h₀ y z x) (h₀ z x y)
        have hh₁_pol : B.IsPol3 h₁ :=
          isPol3_comp3 hq'_pol hh₀_pol
            (isPol3_comp3 hh₀_pol (isPol3_proj2 B) (isPol3_proj3 B) (isPol3_proj1 B))
            (isPol3_comp3 hh₀_pol (isPol3_proj3 B) (isPol3_proj1 B) (isPol3_proj2 B))
        have hh₁_keep_min : ∀ a b, IsMinorityOn h₀ a b → IsMinorityOn h₁ a b := by
          intro a b hm
          rw [isMinorityOn_iff] at hm ⊢
          intro x y hx hy
          have hxy := hm x y hx hy
          refine ⟨?_, ?_, ?_⟩ <;>
            simp [h₁, hxy.1, hxy.2.1, hxy.2.2, hB.pol3_self hq'_pol]
        refine ⟨h₁, hh₁_pol, ?_, ?_, ?_, ?_⟩
        · intro a b hsl x y z hx hy hz
          rw [show h₁ x y z = q' (h₀ x y z) (h₀ y z x) (h₀ z x y) from rfl,
            hh₀_sl a b hsl x y z hx hy hz, hh₀_sl a b hsl y z x hy hz hx,
            hh₀_sl a b hsl z x y hz hx hy]
          obtain ⟨p1, p2, _⟩ := hf₃_perm_sl a b (hf_sl a b hsl) x y z hx hy hz
          rw [p1, p2, hB.pol3_self hq'_pol]
        · intro a b hmaj x y z hx hy hz
          simp [h₁, q', hh₀_maj a b hmaj x y z hx hy hz, hh₀_maj a b hmaj y z x hy hz hx,
            hh₀_maj a b hmaj z x y hz hx hy, hq'_maj a b hmaj x y z hx hy hz]
        · intro a b haff
          rcases hh₀_inv a b haff with hm | hpi
          · exact Or.inl (hh₁_keep_min a b hm)
          · have hh₁_eq : ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
                h₁ x y z = q' x y z := fun x y z hx hy hz => by
              simp [h₁, hpi x y z hx hy hz, hpi y z x hy hz hx, hpi z x y hz hx hy]
            rcases (hnormH_aff q hq_pol a b haff).1 with hqm | hqpi
            · left
              rw [isMinorityOn_iff] at hqm ⊢
              intro x y hx hy
              rw [hh₁_eq x x y hx hx hy, hh₁_eq x y x hx hy hx, hh₁_eq y x x hy hx hx]
              exact hqm x y hx hy
            · right
              intro x y z hx hy hz
              rw [hh₁_eq x y z hx hy hz]
              exact hqpi x y z hx hy hz
        · intro r hr hr_aff
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · rcases hh₀_inv r.1 r.2 hp with hm | hpi
            · exact hh₁_keep_min r.1 r.2 hm
            · rw [isMinorityOn_iff]
              intro x y hx hy
              simp only [h₁, hpi x x y hx hx hy, hpi x y x hx hy hx, hpi y x x hy hx hx]
              exact isMinorityOn_iff.mp hq'_min x y hx hy
          · exact hh₁_keep_min r.1 r.2 (hh₀_aff r hrS hr_aff)
      · refine ⟨h₀, hh₀_pol, hh₀_sl, hh₀_maj, hh₀_inv, fun r hr hr_aff => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact (hp hr_aff).elim
        · exact hh₀_aff r hrS hr_aff
  obtain ⟨h, hh_pol, hh_sl, hh_maj, _, hh_aff_all⟩ := hh_rec Finset.univ
  have hh_aff : ∀ a b, IsAffineEdge B a b → IsMinorityOn h a b :=
    fun a b haff => hh_aff_all (a, b) (Finset.mem_univ _) haff
  refine ⟨f, g, h, hf_pol, hg_pol, hh_pol, ?_, ?_, ?_⟩
  · intro a b hsl
    exact ⟨hf_sl a b hsl, fun x y z hx hy hz =>
      ⟨hg_sl a b hsl x y z hx hy hz, hh_sl a b hsl x y z hx hy hz⟩⟩
  · intro a b hmaj
    obtain ⟨hne, hnsl, _⟩ := isMajorityEdge_iff.mp hmaj
    exact ⟨hf_nsl a b hne hnsl, hg_maj a b hmaj, hh_maj a b hmaj⟩
  · intro a b haff
    obtain ⟨hne, hnsl, _⟩ := isAffineEdge_iff.mp haff
    exact ⟨hf_nsl a b hne hnsl, hg_aff a b haff, hh_aff a b haff⟩

/-! ### Compatible Weak Near-Unanimity Polymorphisms Without Affine Edges -/

/-- Every finite conservative relational structure with a Siggers polymorphism and no affine edge
admits a 3-ary weak near-unanimity polymorphism `f₃` and a 4-ary weak near-unanimity polymorphism
`f₄` satisfying `∀ x y, f₃ ![y, x, x] = f₄ ![y, x, x, x]`. -/
theorem exists_wnu3_wnu4_of_no_affine_edges {σ : Type u} {arity : σ → ℕ} {D : Type v} [Finite D]
    (B : RelStruct σ arity D) (hB : B.IsConservativeStruct)
    {s : (Fin 6 → D) → D} (hs_pol : B.IsPolymorphism s) (hs_sig : IsSiggers s)
    (hno_aff : ∀ a b : D, ¬IsAffineEdge B a b) :
    ∃ (f₃ : (Fin 3 → D) → D) (f₄ : (Fin 4 → D) → D),
      B.IsPolymorphism f₃ ∧ B.IsPolymorphism f₄ ∧
      IsWNU f₃ ∧ IsWNU f₄ ∧
      ∀ x y : D, f₃ ![y, x, x] = f₄ ![y, x, x, x] := by
  have htri : ∀ a b : D, a ≠ b →
      HasSemilatticeEdge B a b ∨ IsMajorityEdge B a b ∨ IsAffineEdge B a b :=
    fun a b hab => edge_trichotomy_of_siggers B hB hs_pol hs_sig hab
  obtain ⟨f, g, _, _, hg_pol, _, h_sl, h_maj, _⟩ := exists_bulatov_ops B hB
  let f₃ : (Fin 3 → D) → D := fun a => g (a 0) (a 1) (a 2)
  let f₄ : (Fin 4 → D) → D := fun a =>
    g (g (a 0) (a 1) (a 2)) (g (a 1) (a 2) (a 3)) (g (a 2) (a 3) (a 0))
  have hf₃_pol : B.IsPolymorphism f₃ := RelStruct.isPol3_iff_isPolymorphism.mp hg_pol
  have hf₄_pol : B.IsPolymorphism f₄ := by
    have h1 : B.IsPolymorphism (fun a : Fin 4 → D => g (a 0) (a 1) (a 2)) :=
      hf₃_pol.minor ![0, 1, 2]
    have h2 : B.IsPolymorphism (fun a : Fin 4 → D => g (a 1) (a 2) (a 3)) :=
      hf₃_pol.minor ![1, 2, 3]
    have h3 : B.IsPolymorphism (fun a : Fin 4 → D => g (a 2) (a 3) (a 0)) :=
      hf₃_pol.minor ![2, 3, 0]
    exact hf₃_pol.comp (g := ![fun a : Fin 4 → D => g (a 0) (a 1) (a 2),
      fun a : Fin 4 → D => g (a 1) (a 2) (a 3),
      fun a : Fin 4 → D => g (a 2) (a 3) (a 0)])
      (fun i => by fin_cases i <;> assumption)
  have hg_pair : ∀ x y : D,
      (g y x x = y ∧ g x y x = y ∧ g x x y = y ∧ g y y x = y ∧ g y x y = y ∧ g x y y = y) ∨
      (g y x x = x ∧ g x y x = x ∧ g x x y = x) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; right; simp [hB.pol3_self hg_pol]
    · rcases htri x y hxy with hsl | hmaj | haff
      · obtain ⟨hfsl, hgsl⟩ := h_sl x y hsl
        have heval (u v w : D) (hu : u = x ∨ u = y) (hv : v = x ∨ v = y) (hw : w = x ∨ w = y) :=
          (hgsl u v w hu hv hw).1
        rcases hfsl with h1 | h2
        · obtain ⟨hxx, hxy', hyx', hyy⟩ := isSemilatticeOn_iff.mp h1
          left
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [heval y x x (Or.inr rfl) (Or.inl rfl) (Or.inl rfl), hyx', hyx']
          · rw [heval x y x (Or.inl rfl) (Or.inr rfl) (Or.inl rfl), hxy', hyx']
          · rw [heval x x y (Or.inl rfl) (Or.inl rfl) (Or.inr rfl), hxx, hxy']
          · rw [heval y y x (Or.inr rfl) (Or.inr rfl) (Or.inl rfl), hyy, hyx']
          · rw [heval y x y (Or.inr rfl) (Or.inl rfl) (Or.inr rfl), hyx', hyy]
          · rw [heval x y y (Or.inl rfl) (Or.inr rfl) (Or.inr rfl), hxy', hyy]
        · obtain ⟨hyy, hyx', hxy', hxx⟩ := isSemilatticeOn_iff.mp h2
          right
          refine ⟨?_, ?_, ?_⟩
          · rw [heval y x x (Or.inr rfl) (Or.inl rfl) (Or.inl rfl), hyx', hxx]
          · rw [heval x y x (Or.inl rfl) (Or.inr rfl) (Or.inl rfl), hxy', hxx]
          · rw [heval x x y (Or.inl rfl) (Or.inl rfl) (Or.inr rfl), hxx, hxy']
      · right
        have hm := isMajorityOn_iff.mp (h_maj x y hmaj).2.1 x y (Or.inl rfl) (Or.inr rfl)
        exact ⟨hm.2.2, hm.2.1, hm.1⟩
      · exact (hno_aff x y haff).elim
  have hwnu3 : IsWNU f₃ := isWNU_iff.mpr <| by
    refine ⟨fun x => hB.pol3_self hg_pol x, fun x y i j => ?_⟩
    rcases hg_pair x y with ⟨h1, h2, h3, _, _, _⟩ | ⟨h1, h2, h3⟩ <;>
      fin_cases i <;> fin_cases j <;> simp [f₃, Function.update, h1, h2, h3]
  have hf4_val : ∀ x y : D, ∀ i : Fin 4,
      f₄ (Function.update (fun _ => x) i y) = g y x x := by
    intro x y i
    rcases hg_pair x y with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
    · fin_cases i <;> simp [f₄, Function.update, h1, h2, h3, h4, h5, h6, hB.pol3_self hg_pol]
    · fin_cases i <;> simp [f₄, Function.update, h1, h2, h3, hB.pol3_self hg_pol]
  have hwnu4 : IsWNU f₄ := isWNU_iff.mpr <| by
    refine ⟨fun x => by simp [f₄, hB.pol3_self hg_pol], fun x y i j => ?_⟩
    rw [hf4_val x y i, hf4_val x y j]
  refine ⟨f₃, f₄, hf₃_pol, hf₄_pol, hwnu3, hwnu4, fun x y => ?_⟩
  have hupd : (![y, x, x, x] : Fin 4 → D) = Function.update (fun _ => x) 0 y := by
    ext i; fin_cases i <;> rfl
  rw [hupd, hf4_val x y 0]
  rfl

end CslibFrontier.Logics.Polymorphism
