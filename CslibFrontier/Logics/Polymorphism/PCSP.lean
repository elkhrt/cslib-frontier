module

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Promise Constraint Satisfaction, Minions, Free Structures, and Local Consistency

Foundational algebraic and local-consistency definitions and theorems for promise constraint
satisfaction problems (PCSPs) over finite relational signatures:

* **Relational structures and homomorphisms**: finite relational signatures (`RelSignature`),
  relational structures (`RelStructure`), homomorphisms (`Hom`, `HasHom`), finite powers
  (`RelStructure.pow`), and reflexivity (`RelStructure.IsReflexive`).
* **Minors, minions, and polymorphisms**: function minors (`minor`), minions (`Minion`), minion
  homomorphisms (`MinionHom`), PCSP polymorphisms (`IsPCSPPolymorphism`, linked to
  `Cslib.Logic.IsPolymorphism` on single-template CSPs via `isPCSPPolymorphism_self_iff`),
  polymorphism minions (`polMinion`), weak near-unanimity (`IsWNU`), majority operations
  (`IsMajority`), and free structures (`freeStructure`).
* **Free-structure universal properties**: every finite nonempty structure maps homomorphically
  into its free structure over any minion (`hom_to_freeStructure`), every minion maps into the
  polymorphism minion of `(A, F(A; M))` (`exists_minionHom_to_pol_freeStructure`), and minion
  homomorphisms induce homomorphisms out of free structures (`freeStructure_hasHom_of_minionHom`).
* **Local `k`-consistency and width**: partial homomorphisms (`IsPartialHom`), `k`-strategies
  (`IsKStrategy`), `k`-consistency (`KConsistent`), width (`HasWidth`), bounded width
  (`HasBoundedWidth`), sublinear width (`HasSublinearWidth`), and the Baker–Pixley width-3
  theorem for binary relational structures admitting a majority polymorphism
  (`hasWidth_three_of_majority`).
-/

public section

namespace CslibFrontier.Logics.Polymorphism

open Filter Topology

/-! ### Relational Signatures, Structures, and Homomorphisms -/

/-- A finite relational signature: a finite type of relation symbols with non-negative arities. -/
structure RelSignature where
  /-- The type of relation symbols. -/
  Sym : Type
  /-- Finiteness of the set of relation symbols. -/
  fintypeSym : Fintype Sym
  /-- The arity of each relation symbol. -/
  arity : Sym → ℕ

attribute [instance] RelSignature.fintypeSym

/-- A relational structure over signature `σ` with domain `A`. -/
@[ext]
structure RelStructure (σ : RelSignature) (A : Type*) where
  /-- The interpretation of each relation symbol as a set of tuples. -/
  rel : ∀ R : σ.Sym, Set (Fin (σ.arity R) → A)

/-- A homomorphism between `σ`-structures. -/
@[ext]
structure Hom {σ : RelSignature} {A B : Type*}
    (SA : RelStructure σ A) (SB : RelStructure σ B) where
  /-- Underlying function between domains. -/
  toFun : A → B
  /-- Preservation of every relation in the signature. -/
  map_rel : ∀ (R : σ.Sym) (t : Fin (σ.arity R) → A), t ∈ SA.rel R → (toFun ∘ t) ∈ SB.rel R

instance {σ : RelSignature} {A B : Type*} {SA : RelStructure σ A} {SB : RelStructure σ B} :
    FunLike (Hom SA SB) A B where
  coe := Hom.toFun
  coe_injective := fun _ _ h ↦ Hom.ext h

/-- The identity homomorphism on a relational structure. -/
@[expose, simps]
def Hom.id {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) : Hom SA SA where
  toFun := _root_.id
  map_rel := fun _ _ ht ↦ ht

/-- Composition of relational structure homomorphisms. -/
@[expose, simps]
def Hom.comp {σ : RelSignature} {A B C : Type*}
    {SA : RelStructure σ A} {SB : RelStructure σ B} {SC : RelStructure σ C}
    (g : Hom SB SC) (f : Hom SA SB) : Hom SA SC where
  toFun := g.toFun ∘ f.toFun
  map_rel := fun R t ht ↦ g.map_rel R (f.toFun ∘ t) (f.map_rel R t ht)

/-- Existence of a homomorphism `SA → SB`. -/
@[expose] def HasHom {σ : RelSignature} {A B : Type*}
    (SA : RelStructure σ A) (SB : RelStructure σ B) : Prop :=
  Nonempty (Hom SA SB)

/-- Reflexivity of homomorphism existence. -/
theorem HasHom.refl {σ : RelSignature} {A : Type*} (SA : RelStructure σ A) : HasHom SA SA :=
  ⟨Hom.id SA⟩

/-- Transitivity of homomorphism existence. -/
theorem HasHom.trans {σ : RelSignature} {A B C : Type*}
    {SA : RelStructure σ A} {SB : RelStructure σ B} {SC : RelStructure σ C}
    (h₁ : HasHom SA SB) (h₂ : HasHom SB SC) : HasHom SA SC :=
  let ⟨f⟩ := h₁
  let ⟨g⟩ := h₂
  ⟨g.comp f⟩

/-- The `m`-th power structure `SA^m` on domain `Fin m → A`. -/
@[expose, simps]
def RelStructure.pow {σ : RelSignature} {A : Type*}
    (SA : RelStructure σ A) (m : ℕ) : RelStructure σ (Fin m → A) where
  rel := fun R ↦ {t : Fin (σ.arity R) → Fin m → A | ∀ j : Fin m, (fun i ↦ t i j) ∈ SA.rel R}

/-- A relational structure is reflexive if some element forms a constant tuple in every relation. -/
@[expose] def RelStructure.IsReflexive {σ : RelSignature} {B : Type*}
    (SB : RelStructure σ B) : Prop :=
  ∃ b : B, ∀ R : σ.Sym, (fun _ : Fin (σ.arity R) ↦ b) ∈ SB.rel R

/-! ### Minors, Minions, Polymorphisms, and Free Structures -/

/-- The `n`-ary minor `g_π` of an `m`-ary operation `g : (Fin m → A) → B` along
`π : Fin m → Fin n`. -/
@[expose] def minor {m n : ℕ} {A B : Type*} (g : (Fin m → A) → B) (π : Fin m → Fin n) :
    (Fin n → A) → B :=
  fun x ↦ g (x ∘ π)

/-- Evaluating a minor on an input tuple. -/
@[simp]
theorem minor_apply {m n : ℕ} {A B : Type*} (g : (Fin m → A) → B) (π : Fin m → Fin n)
    (x : Fin n → A) : minor g π x = g (x ∘ π) :=
  rfl

/-- Composition of minors corresponds to composition of coordinate maps. -/
theorem minor_comp {m n k : ℕ} {A B : Type*} (g : (Fin m → A) → B)
    (π : Fin m → Fin n) (τ : Fin n → Fin k) :
    minor (minor g π) τ = minor g (τ ∘ π) :=
  rfl

/-- Taking the minor along the identity map leaves an operation unchanged. -/
@[simp]
theorem minor_id {m : ℕ} {A B : Type*} (g : (Fin m → A) → B) :
    minor g _root_.id = g :=
  rfl

/-- A minion on `(A, B)`: a nonempty collection of positive-arity operations `A^n → B` closed
under taking minors. -/
@[ext]
structure Minion (A B : Type*) where
  /-- The set of `n`-ary operations in the minion, for each `n > 0`. -/
  ops : ∀ n : ℕ, 0 < n → Set ((Fin n → A) → B)
  /-- Nonemptiness of the minion. -/
  nonempty : ∃ (n : ℕ) (hn : 0 < n), (ops n hn).Nonempty
  /-- Closure under taking minors. -/
  minor_mem : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {g : (Fin m → A) → B},
    g ∈ ops m hm → ∀ (π : Fin m → Fin n), minor g π ∈ ops n hn

/-- A minion homomorphism preserving arities and taking minors. -/
@[ext]
structure MinionHom {A₁ B₁ A₂ B₂ : Type*} (M : Minion A₁ B₁) (N : Minion A₂ B₂) where
  /-- Action on `n`-ary operations for each `n > 0`. -/
  toFun : ∀ {n : ℕ} (hn : 0 < n), M.ops n hn → N.ops n hn
  /-- Compatibility with taking minors. -/
  map_minor : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (g : M.ops m hm) (π : Fin m → Fin n),
    (toFun hn ⟨minor g.1 π, M.minor_mem hm hn g.2 π⟩).1 = minor (toFun hm g).1 π

/-- An `n`-ary operation `f : (Fin n → D₁) → D₂` is a polymorphism of the PCSP template `(S, T)`
if it preserves every relation coordinatewise from `S` to `T`. -/
@[expose] def IsPCSPPolymorphism {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) {n : ℕ} (f : (Fin n → D₁) → D₂) : Prop :=
  ∀ (R : σ.Sym) (a : Fin n → Fin (σ.arity R) → D₁),
    (∀ j : Fin n, a j ∈ S.rel R) → (fun i ↦ f (fun j ↦ a j i)) ∈ T.rel R

/-- For a single-template CSP `(S, S)`, PCSP polymorphisms coincide with
`Cslib.Logic.IsPolymorphism` across all relations of `S`. -/
theorem isPCSPPolymorphism_self_iff {σ : RelSignature} {D : Type*}
    (S : RelStructure σ D) {n : ℕ} (f : (Fin n → D) → D) :
    IsPCSPPolymorphism S S f ↔ ∀ R : σ.Sym, Cslib.Logic.IsPolymorphism f (S.rel R) :=
  Iff.rfl

/-- An `n`-ary polymorphism of `(S, T)` is equivalent to a homomorphism `S^n → T`. -/
theorem isPCSPPolymorphism_iff_hom_pow {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) {n : ℕ} (f : (Fin n → D₁) → D₂) :
    IsPCSPPolymorphism S T f ↔ ∃ h : Hom (S.pow n) T, h.toFun = f := by
  constructor
  · intro hf
    exact ⟨⟨f, fun R t ht ↦ hf R (fun j i ↦ t i j) ht⟩, rfl⟩
  · rintro ⟨h, rfl⟩ R a ha
    exact h.map_rel R (fun i j ↦ a j i) ha

/-- The polymorphism minion `Pol(S, T)` of a PCSP template `(S, T)` with `S → T`. -/
@[expose, simps]
def polMinion {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) (hST : HasHom S T) : Minion D₁ D₂ where
  ops := fun n _ ↦ {f : (Fin n → D₁) → D₂ | IsPCSPPolymorphism S T f}
  nonempty := by
    obtain ⟨h⟩ := hST
    refine ⟨1, Nat.one_pos, fun x ↦ h (x 0), fun R a ha ↦ ?_⟩
    exact h.map_rel R (a 0) (ha 0)
  minor_mem := fun _ _ g hg π R a ha ↦ by
    exact hg R (fun j ↦ a (π j)) (fun j ↦ ha (π j))

/-- An `m`-ary weak near-unanimity (WNU) operation satisfies
`f(y, x, …, x) = f(x, y, …, x) = ⋯ = f(x, …, x, y)` for all `x, y`. -/
@[expose] def IsWNU {m : ℕ} {A B : Type*} (f : (Fin m → A) → B) : Prop :=
  ∀ (x y : A) (i j : Fin m),
    f (Function.update (fun _ ↦ x) i y) = f (Function.update (fun _ ↦ x) j y)

/-- A ternary majority operation satisfies `f(y, x, x) = f(x, y, x) = f(x, x, y) = x`. -/
@[expose] def IsMajority {A : Type*} (f : (Fin 3 → A) → A) : Prop :=
  ∀ x y : A, f ![y, x, x] = x ∧ f ![x, y, x] = x ∧ f ![x, x, y] = x

/-- The free structure `F(SA; M)` of a finite nonempty `σ`-structure `SA` generated by a minion
`M`, whose domain consists of the `|D|`-ary operations in `M`. -/
@[expose] noncomputable def freeStructure {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B') :
    RelStructure σ (M.ops (Fintype.card D) Fintype.card_pos) where
  rel := fun R ↦ by
    classical
    let m := Fintype.card (SA.rel R)
    let eD := Fintype.equivFin D
    let eR := Fintype.equivFin (SA.rel R)
    exact {t | ∃ (hm : 0 < m) (g : M.ops m hm),
      ∀ i : Fin (σ.arity R), (t i).1 = minor g.1 (fun j ↦ eD ((eR.symm j).1 i))}

/-- Every finite nonempty `σ`-structure admits a homomorphism into its free structure over any
minion `M`. -/
theorem hom_to_freeStructure {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B') :
    HasHom SA (freeStructure SA M) := by
  classical
  rcases M.nonempty with ⟨k, hk, g0, hg0⟩
  let g1 : M.ops 1 Nat.one_pos :=
    ⟨minor g0 (fun _ ↦ (0 : Fin 1)), M.minor_mem hk Nat.one_pos hg0 _⟩
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let φ : D → M.ops (Fintype.card D) Fintype.card_pos :=
    fun d ↦ ⟨minor g1.1 (fun _ ↦ eD d), M.minor_mem Nat.one_pos Fintype.card_pos g1.2 _⟩
  refine ⟨⟨φ, fun R t ht ↦ ?_⟩⟩
  simp only [freeStructure, Set.mem_ofPred_eq]
  let eR := Fintype.equivFin (SA.rel R)
  have hm : 0 < Fintype.card (SA.rel R) := by
    have : Nonempty (SA.rel R) := ⟨⟨t, ht⟩⟩
    exact Fintype.card_pos
  let idx : Fin (Fintype.card (SA.rel R)) := eR ⟨t, ht⟩
  let gm : M.ops (Fintype.card (SA.rel R)) hm :=
    ⟨minor g1.1 (fun _ ↦ idx), M.minor_mem Nat.one_pos hm g1.2 _⟩
  refine ⟨hm, gm, fun i ↦ ?_⟩
  ext x
  change g1.1 (fun _ ↦ x (eD (t i))) = g1.1 (fun _ ↦ x (eD ((eR.symm (eR ⟨t, ht⟩)).1 i)))
  refine congrArg g1.1 (funext fun _ ↦ ?_)
  rw [eR.symm_apply_apply]

/-- Every minion `M` admits a minion homomorphism into `Pol(SA, F(SA; M))`. -/
theorem exists_minionHom_to_pol_freeStructure {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B') :
    Nonempty (MinionHom M (polMinion SA (freeStructure SA M) (hom_to_freeStructure SA M))) := by
  classical
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let ξFun : ∀ {m : ℕ} (hm : 0 < m),
      M.ops m hm → (polMinion SA (freeStructure SA M) (hom_to_freeStructure SA M)).ops m hm :=
    fun {m} hm g ↦
      ⟨fun a : Fin m → D ↦
          ⟨minor g.1 (eD ∘ a), M.minor_mem hm Fintype.card_pos g.2 (eD ∘ a)⟩,
        fun R a ha ↦ by
          simp only [freeStructure, Set.mem_ofPred_eq]
          let eR := Fintype.equivFin (SA.rel R)
          have hcardR : 0 < Fintype.card (SA.rel R) := by
            have : Nonempty (SA.rel R) := ⟨⟨a ⟨0, hm⟩, ha ⟨0, hm⟩⟩⟩
            exact Fintype.card_pos
          let ρ : Fin m → Fin (Fintype.card (SA.rel R)) := fun j ↦ eR ⟨a j, ha j⟩
          let g' : M.ops (Fintype.card (SA.rel R)) hcardR :=
            ⟨minor g.1 ρ, M.minor_mem hm hcardR g.2 ρ⟩
          refine ⟨hcardR, g', fun i ↦ ?_⟩
          ext x
          change g.1 (fun j ↦ x (eD (a j i))) =
            g.1 (fun j ↦ x (eD ((eR.symm (eR ⟨a j, ha j⟩)).1 i)))
          refine congrArg g.1 (funext fun j ↦ ?_)
          rw [eR.symm_apply_apply]⟩
  refine ⟨⟨ξFun, fun hm hn g π ↦ ?_⟩⟩
  ext a x
  rfl

/-- A minion homomorphism `Pol(S₁, T₁) → Pol(S₂, T₂)` induces a homomorphism
`F(S₂; Pol(S₁, T₁)) → T₂`. -/
theorem freeStructure_hasHom_of_minionHom {σ₁ σ₂ : RelSignature} {D₁ E₁ D₂ E₂ : Type*}
    [Fintype D₂] [Nonempty D₂]
    {S₁ : RelStructure σ₁ D₁} {T₁ : RelStructure σ₁ E₁} (hST₁ : HasHom S₁ T₁)
    {S₂ : RelStructure σ₂ D₂} {T₂ : RelStructure σ₂ E₂} (hST₂ : HasHom S₂ T₂)
    (ξ : MinionHom (polMinion S₁ T₁ hST₁) (polMinion S₂ T₂ hST₂)) :
    HasHom (freeStructure S₂ (polMinion S₁ T₁ hST₁)) T₂ := by
  classical
  let eD₂ : D₂ ≃ Fin (Fintype.card D₂) := Fintype.equivFin D₂
  let ψ : (polMinion S₁ T₁ hST₁).ops (Fintype.card D₂) Fintype.card_pos → E₂ :=
    fun f ↦ (ξ.toFun Fintype.card_pos f).1 eD₂.symm
  refine ⟨⟨ψ, fun R t ht ↦ ?_⟩⟩
  simp only [freeStructure, Set.mem_ofPred_eq] at ht
  rcases ht with ⟨hm, g, hg⟩
  let eR := Fintype.equivFin (S₂.rel R)
  have hpol : IsPCSPPolymorphism S₂ T₂ (ξ.toFun hm g).1 := (ξ.toFun hm g).2
  have hmem := hpol R (fun j ↦ (eR.symm j).1) (fun j ↦ (eR.symm j).2)
  convert hmem using 1
  ext i
  let πi : Fin (Fintype.card (S₂.rel R)) → Fin (Fintype.card D₂) :=
    fun j ↦ eD₂ ((eR.symm j).1 i)
  have hti : t i = ⟨minor g.1 πi, (polMinion S₁ T₁ hST₁).minor_mem hm Fintype.card_pos g.2 πi⟩ :=
    Subtype.ext (hg i)
  change (ξ.toFun Fintype.card_pos (t i)).1 eD₂.symm = (ξ.toFun hm g).1 (fun j ↦ (eR.symm j).1 i)
  rw [hti, ξ.map_minor hm Fintype.card_pos g πi]
  simp only [minor_apply]
  exact congrArg (ξ.toFun hm g).1 (funext fun j ↦ by simp [πi])

/-! ### Local `k`-Consistency, Width, and Majority Polymorphism Width-3 -/

/-- The domain of a partial map `f : V → Option D` as a `Finset V`. -/
noncomputable def partialDom {V D : Type*} [Fintype V] (f : V → Option D) : Finset V :=
  by classical exact Finset.univ.filter fun x ↦ (f x).isSome

/-- Membership in `partialDom f` characterizes elements where `f` is defined. -/
theorem mem_partialDom {V D : Type*} [Fintype V] {f : V → Option D} {x : V} :
    x ∈ partialDom f ↔ (f x).isSome := by
  classical
  simp [partialDom]

/-- The everywhere-undefined partial map has empty domain. -/
@[simp]
theorem partialDom_none {V D : Type*} [Fintype V] :
    partialDom (fun _ : V ↦ (none : Option D)) = ∅ := by
  ext x
  simp [mem_partialDom]

/-- Restriction of a partial map `f : V → Option D` to a subset `X ⊆ V`. -/
@[expose] noncomputable def restrictPartial {V D : Type*} (f : V → Option D) (X : Set V) :
    V → Option D :=
  by classical exact fun x ↦ if x ∈ X then f x else none

/-- Update a partial map `f : V → Option D` by assigning `x ↦ some a`. -/
noncomputable def updatePartial {V D : Type*} (f : V → Option D) (x : V) (a : D) : V → Option D :=
  by classical exact Function.update f x (some a)

/-- Evaluating an updated partial map at the updated point. -/
@[simp]
theorem updatePartial_self {V D : Type*} (f : V → Option D) (x : V) (a : D) :
    updatePartial f x a x = some a := by
  classical
  simp [updatePartial]

/-- Evaluating an updated partial map away from the updated point. -/
theorem updatePartial_of_ne {V D : Type*} (f : V → Option D) {x y : V} (hyx : y ≠ x) (a : D) :
    updatePartial f x a y = f y := by
  classical
  simp [updatePartial, Function.update_of_ne hyx]

/-- Partial map extension: `g` agrees with `f` wherever `f` is defined. -/
@[expose] def ExtendsPartial {V D : Type*} (f g : V → Option D) : Prop :=
  ∀ x a, f x = some a → g x = some a

/-- A partial map `f : V → Option D` is a partial homomorphism from `I` to `S` if it preserves
every tuple whose entries all lie in its domain. -/
@[expose] def IsPartialHom {σ : RelSignature} {V D : Type*}
    (I : RelStructure σ V) (S : RelStructure σ D) (f : V → Option D) : Prop :=
  ∀ (R : σ.Sym) (t : Fin (σ.arity R) → V) (s : Fin (σ.arity R) → D),
    t ∈ I.rel R → (∀ i, f (t i) = some (s i)) → s ∈ S.rel R

/-- A `k`-strategy on `I` and `S` is a nonempty collection `H` of partial homomorphisms from `I`
to `S` that is closed under restrictions and satisfies the extension property up to `k`. -/
structure IsKStrategy {σ : RelSignature} {V D : Type*} [Fintype V]
    (I : RelStructure σ V) (S : RelStructure σ D) (k : ℕ)
    (H : Set (V → Option D)) : Prop where
  /-- The strategy is nonempty. -/
  nonempty : H.Nonempty
  /-- Every member is a partial homomorphism. -/
  isPartialHom : ∀ h ∈ H, IsPartialHom I S h
  /-- Closure under restricting to arbitrary subsets of the domain. -/
  restrict_mem : ∀ h ∈ H, ∀ X : Set V, restrictPartial h X ∈ H
  /-- Extension property up to `k`: any map of domain size `< k` extends to any new element. -/
  extend_mem : ∀ h ∈ H, (partialDom h).card < k → ∀ x : V, h x = none →
    ∃ a : D, updatePartial h x a ∈ H

/-- `KConsistent I S k` means there exists a `k`-strategy on `I` and `S`. -/
@[expose] def KConsistent {σ : RelSignature} {V D : Type*} [Fintype V]
    (I : RelStructure σ V) (S : RelStructure σ D) (k : ℕ) : Prop :=
  ∃ H, IsKStrategy I S k H

/-- Monotonicity of `k`-consistency in the width parameter. -/
theorem KConsistent.mono {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k₁ k₂ : ℕ}
    (hle : k₂ ≤ k₁) (h : KConsistent I S k₁) : KConsistent I S k₂ := by
  rcases h with ⟨H, hH⟩
  exact ⟨H, hH.nonempty, hH.isPartialHom, hH.restrict_mem,
    fun f hf hcard x hx ↦ hH.extend_mem f hf (lt_of_lt_of_le hcard hle) x hx⟩

/-- Transport a `k`-strategy across an isomorphism of finite instances. -/
theorem KConsistent.of_equiv {σ : RelSignature} {V W D : Type*} [Fintype V] [Fintype W]
    {I : RelStructure σ V} {I' : RelStructure σ W} {S : RelStructure σ D} {k : ℕ}
    (e : V ≃ W)
    (hrel : ∀ R t, t ∈ I.rel R ↔ (e ∘ t) ∈ I'.rel R)
    (h : KConsistent I S k) : KConsistent I' S k := by
  classical
  rcases h with ⟨H, hH⟩
  refine ⟨{g | (g ∘ e) ∈ H}, ?_, ?_, ?_, ?_⟩
  · rcases hH.nonempty with ⟨f, hf⟩
    refine ⟨f ∘ e.symm, ?_⟩
    have hcomp : (f ∘ e.symm) ∘ e = f := by ext x; simp
    simpa [hcomp] using hf
  · intro g hg R t s ht hts
    have ht' : (e.symm ∘ t) ∈ I.rel R := by
      rw [hrel R (e.symm ∘ t)]
      have hcomp : e ∘ (e.symm ∘ t) = t := by ext i; simp
      simpa [hcomp] using ht
    exact hH.isPartialHom (g ∘ e) hg R (e.symm ∘ t) s ht' fun i ↦ by
      simpa [Function.comp_apply] using hts i
  · intro g hg X
    have hEq : restrictPartial g X ∘ e = restrictPartial (g ∘ e) (e ⁻¹' X) := by
      ext x
      simp [restrictPartial]
    rw [Set.mem_ofPred_eq, hEq]
    exact hH.restrict_mem (g ∘ e) hg (e ⁻¹' X)
  · intro g hg hcard x hx
    have hcard' : (partialDom (g ∘ e)).card < k := by
      have hcard_eq : (partialDom (g ∘ e)).card = (partialDom g).card := by
        refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
        · intro v hv
          rw [mem_partialDom] at hv ⊢
          exact hv
        · intro _ _ _ _ h; exact e.injective h
        · intro w hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          rw [mem_partialDom] at hw ⊢
          simpa using hw
      omega
    have hx' : (g ∘ e) (e.symm x) = none := by simpa using hx
    rcases hH.extend_mem (g ∘ e) hg hcard' (e.symm x) hx' with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hupd : updatePartial g x a ∘ e = updatePartial (g ∘ e) (e.symm x) a := by
      ext v
      by_cases hv : v = e.symm x
      · subst hv; simp
      · have hne : e v ≠ x := fun h ↦ hv (e.injective (by simpa using h))
        simp [updatePartial_of_ne _ hv, updatePartial_of_ne _ hne]
    simpa [Set.mem_ofPred_eq, hupd] using ha

/-- A homomorphism `I → S` implies `k`-consistency for every width `k`. -/
theorem HasHom.kConsistent {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} (h : HasHom I S) (k : ℕ) :
    KConsistent I S k := by
  classical
  rcases h with ⟨f⟩
  let H : Set (V → Option D) :=
    {g | (partialDom g).card ≤ k ∧ ∀ x a, g x = some a → f x = a}
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ none, ?_, ?_⟩
    · simp
    · intro _ _ h; cases h
  · rintro g ⟨_, hg⟩ R t s ht hts
    have hft : f.toFun ∘ t = s := by
      ext i
      exact hg (t i) (s i) (hts i)
    rw [← hft]
    exact f.map_rel R t ht
  · rintro g ⟨hcard, hg⟩ X
    refine ⟨?_, ?_⟩
    · refine le_trans (Finset.card_le_card ?_) hcard
      intro x hx
      rw [mem_partialDom] at hx ⊢
      simp only [restrictPartial] at hx
      split_ifs at hx with hX
      · exact hx
      · simp at hx
    · intro x a hxa
      simp only [restrictPartial] at hxa
      split_ifs at hxa with hX
      · exact hg x a hxa
  · rintro g ⟨_, hg⟩ hcard x hx
    refine ⟨f x, ?_, ?_⟩
    · have hdom : partialDom (updatePartial g x (f x)) = insert x (partialDom g) := by
        ext y
        simp only [mem_partialDom, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [updatePartial_of_ne g hyx, hyx]
      rw [hdom, Finset.card_insert_of_notMem]
      · omega
      · rw [mem_partialDom, hx]; simp
    · intro y a hya
      by_cases hyx : y = x
      · subst hyx
        simp only [updatePartial_self, Option.some.injEq] at hya
        exact hya
      · rw [updatePartial_of_ne g hyx] at hya
        exact hg y a hya

/-- The empty partial map belongs to every `k`-strategy. -/
theorem IsKStrategy.empty_mem {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ} {H : Set (V → Option D)}
    (hH : IsKStrategy I S k H) : (fun _ : V ↦ (none : Option D)) ∈ H := by
  classical
  rcases hH.nonempty with ⟨h, hh⟩
  have heq : restrictPartial h ∅ = (fun _ : V ↦ (none : Option D)) := by
    ext x; simp [restrictPartial]
  rw [← heq]
  exact hH.restrict_mem h hh ∅

/-- Extending a partial map in a `k`-strategy over any finite set `X` with `|dom(h) ∪ X| ≤ k`. -/
theorem IsKStrategy.extend_finset {σ : RelSignature} {V D : Type*} [Fintype V] [DecidableEq V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ} {H : Set (V → Option D)}
    (hH : IsKStrategy I S k H) {h : V → Option D} (hh : h ∈ H)
    (X : Finset V) (hcard : (partialDom h ∪ X).card ≤ k) :
    ∃ h' ∈ H, ExtendsPartial h h' ∧ partialDom h' = partialDom h ∪ X := by
  classical
  induction X using Finset.induction_on generalizing h with
  | empty =>
    exact ⟨h, hh, fun _ _ hx ↦ hx, by simp⟩
  | @insert x s hxs ih =>
    have hsub : partialDom h ∪ s ⊆ partialDom h ∪ insert x s :=
      Finset.union_subset_union_right (Finset.subset_insert x s)
    obtain ⟨h1, hh1, hext1, hdom1⟩ := ih hh ((Finset.card_le_card hsub).trans hcard)
    by_cases hx : x ∈ partialDom h1
    · refine ⟨h1, hh1, hext1, ?_⟩
      rw [hdom1] at hx ⊢
      ext y
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro (h1 | rfl | h2)
        · exact Or.inl h1
        · exact hx
        · exact Or.inr h2
    · have hxnone : h1 x = none := by
        rw [mem_partialDom] at hx
        cases h1x : h1 x with
        | none => rfl
        | some a => simp [h1x] at hx
      have hlt : (partialDom h1).card < k := by
        have hss : partialDom h1 ⊂ partialDom h ∪ insert x s := by
          rw [hdom1]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
          intro heq
          have : x ∈ partialDom h ∪ s :=
            heq ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          exact hx (hdom1 ▸ this)
        exact lt_of_lt_of_le (Finset.card_lt_card hss) hcard
      obtain ⟨a, ha⟩ := hH.extend_mem h1 hh1 hlt x hxnone
      refine ⟨updatePartial h1 x a, ha, ?_, ?_⟩
      · intro y b hyb
        have h1y := hext1 y b hyb
        by_cases hyx : y = x
        · subst hyx; rw [hxnone] at h1y; cases h1y
        · rw [updatePartial_of_ne h1 hyx]; exact h1y
      · ext y
        simp only [mem_partialDom, Finset.mem_union, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [updatePartial_of_ne h1 hyx]
          have h1y : (h1 y).isSome ↔ y ∈ partialDom h ∪ s := by
            rw [← mem_partialDom, hdom1]
          rw [h1y, Finset.mem_union]
          simp [hyx, mem_partialDom]

/-- If `I` is `k`-consistent with `S` and `|V| ≤ k`, then `I → S`. -/
theorem KConsistent.hasHom_of_card_le {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ}
    (hcons : KConsistent I S k) (hcard : Fintype.card V ≤ k) : HasHom I S := by
  classical
  rcases hcons with ⟨H, hH⟩
  have hemp := hH.empty_mem
  obtain ⟨h, hh, _, hdom⟩ := hH.extend_finset hemp Finset.univ (by simpa using hcard)
  have htot : ∀ x : V, ∃ a : D, h x = some a := fun x ↦ by
    have hx : x ∈ partialDom h := by rw [hdom]; simp
    rw [mem_partialDom] at hx
    exact Option.isSome_iff_exists.mp hx
  choose f hf using htot
  refine ⟨⟨f, fun R t ht ↦ ?_⟩⟩
  exact hH.isPartialHom h hh R t (f ∘ t) ht (fun i ↦ hf (t i))

/-- A PCSP template `(S, T)` has width `k(n)` if every `n`-element instance `I` that is
`k(n)`-consistent with `S` admits a homomorphism to `T`. -/
@[expose] def HasWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) (k : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (I : RelStructure σ (Fin n)), KConsistent I S (k n) → HasHom I T

/-- `HasWidth` transfers to arbitrary finite-domain instances. -/
theorem HasWidth.hasHom_of_fintype {σ : RelSignature} {V D₁ D₂ : Type*} [Fintype V]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂} {k : ℕ → ℕ}
    (hw : HasWidth S T k) (I : RelStructure σ V)
    (hcons : KConsistent I S (k (Fintype.card V))) : HasHom I T := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let I' : RelStructure σ (Fin (Fintype.card V)) :=
    { rel := fun R ↦ {t | (e.symm ∘ t) ∈ I.rel R} }
  have hrel : ∀ R t, t ∈ I.rel R ↔ (e ∘ t) ∈ I'.rel R := fun R t ↦ by
    have hcomp : e.symm ∘ (e ∘ t) = t := by ext i; simp
    simp [I', hcomp]
  have hcons' : KConsistent I' S (k (Fintype.card V)) := hcons.of_equiv e hrel
  obtain ⟨h⟩ := hw (Fintype.card V) I' hcons'
  refine ⟨⟨h.toFun ∘ e, fun R t ht ↦ ?_⟩⟩
  have ht' : (e ∘ t) ∈ I'.rel R := (hrel R t).mp ht
  simpa [Function.comp_assoc] using h.map_rel R (e ∘ t) ht'

/-- A PCSP template `(S, T)` has bounded width if it is solvable in constant width. -/
@[expose] def HasBoundedWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) : Prop :=
  ∃ k : ℕ, HasWidth S T (fun _ ↦ k)

/-- A PCSP template `(S, T)` has sublinear width if it is solvable in width `k(n) = o(n)`. -/
@[expose] def HasSublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    (S : RelStructure σ D₁) (T : RelStructure σ D₂) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧ HasWidth S T k

/-- Bounded width implies sublinear width. -/
theorem HasBoundedWidth.hasSublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hb : HasBoundedWidth S T) : HasSublinearWidth S T := by
  rcases hb with ⟨k, hk⟩
  refine ⟨fun _ ↦ k, ?_, hk⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
  have hlt : (k : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hmul : (k : ℝ) < (n : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  exact (div_lt_iff₀ hn_pos).mpr (by linarith)

/-- Every PCSP template `(S, T)` with `S → T` is solvable in linear width `k(n) = n`. -/
theorem hasWidth_id {σ : RelSignature} {D₁ D₂ : Type*}
    {S : RelStructure σ D₁} {T : RelStructure σ D₂} (hST : HasHom S T) :
    HasWidth S T _root_.id := by
  intro n I hcons
  exact (hcons.hasHom_of_card_le (by simp)).trans hST

private def majorityPartial {V D : Type*} (φ : (Fin 3 → D) → D)
    (h₁ h₂ h₃ : V → Option D) : V → Option D :=
  fun x ↦
    match h₁ x, h₂ x, h₃ x with
    | some a₁, some a₂, some a₃ => some (φ ![a₁, a₂, a₃])
    | _, _, _ => none

private theorem partialDom_majorityPartial {V D : Type*} [Fintype V]
    (φ : (Fin 3 → D) → D) {h₁ h₂ h₃ : V → Option D}
    (h12 : partialDom h₁ = partialDom h₂) (h23 : partialDom h₂ = partialDom h₃) :
    partialDom (majorityPartial φ h₁ h₂ h₃) = partialDom h₁ := by
  ext x
  simp only [mem_partialDom, majorityPartial]
  have hx2 : (h₁ x).isSome ↔ (h₂ x).isSome := by
    rw [← mem_partialDom, h12, mem_partialDom]
  have hx3 : (h₂ x).isSome ↔ (h₃ x).isSome := by
    rw [← mem_partialDom, h23, mem_partialDom]
  cases ha₁ : h₁ x <;> cases ha₂ : h₂ x <;> cases ha₃ : h₃ x <;>
    simp_all

/-- Baker–Pixley width-3 theorem: every relational structure with relations of arity at most `2`
admitting a majority polymorphism has width `3`. -/
theorem hasWidth_three_of_majority {σ : RelSignature} {D : Type*}
    (S : RelStructure σ D) (harity : ∀ R : σ.Sym, σ.arity R ≤ 2)
    (φ : (Fin 3 → D) → D) (hmaj : IsMajority φ) (hpol : IsPCSPPolymorphism S S φ) :
    HasWidth S S (fun _ ↦ 3) := by
  classical
  intro n I hcons
  let Hstar : Set (Fin n → Option D) := {h | ∃ H, IsKStrategy I S 3 H ∧ h ∈ H}
  have hStar : IsKStrategy I S 3 Hstar := by
    rcases hcons with ⟨H0, hH0⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hH0.nonempty with ⟨h, hh⟩
      exact ⟨h, H0, hH0, hh⟩
    · rintro h ⟨H, hH, hh⟩
      exact hH.isPartialHom h hh
    · rintro h ⟨H, hH, hh⟩ X
      exact ⟨H, hH, hH.restrict_mem h hh X⟩
    · rintro h ⟨H, hH, hh⟩ hcard x hx
      obtain ⟨a, ha⟩ := hH.extend_mem h hh hcard x hx
      exact ⟨a, H, hH, ha⟩
  have hStar_maj : ∀ {h₁ h₂ h₃ : Fin n → Option D},
      h₁ ∈ Hstar → h₂ ∈ Hstar → h₃ ∈ Hstar →
      partialDom h₁ = partialDom h₂ → partialDom h₂ = partialDom h₃ →
      majorityPartial φ h₁ h₂ h₃ ∈ Hstar := by
    let H' : Set (Fin n → Option D) :=
      {h | ∃ h₁ h₂ h₃, h₁ ∈ Hstar ∧ h₂ ∈ Hstar ∧ h₃ ∈ Hstar ∧
        partialDom h₁ = partialDom h₂ ∧ partialDom h₂ = partialDom h₃ ∧
        h = majorityPartial φ h₁ h₂ h₃}
    have hH' : IsKStrategy I S 3 H' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hStar.nonempty with ⟨h, hh⟩
        exact ⟨majorityPartial φ h h h, h, h, h, hh, hh, hh, rfl, rfl, rfl⟩
      · rintro _ ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩ R t s ht hts
        have hget : ∀ i : Fin (σ.arity R), ∃ a₁ a₂ a₃ : D,
            h₁ (t i) = some a₁ ∧ h₂ (t i) = some a₂ ∧ h₃ (t i) = some a₃ ∧
            φ ![a₁, a₂, a₃] = s i := by
          intro i
          have hi := hts i
          simp only [majorityPartial] at hi
          cases ha₁ : h₁ (t i) with
          | none => simp [ha₁] at hi
          | some a₁ =>
            cases ha₂ : h₂ (t i) with
            | none => simp [ha₁, ha₂] at hi
            | some a₂ =>
              cases ha₃ : h₃ (t i) with
              | none => simp [ha₁, ha₂, ha₃] at hi
              | some a₃ =>
                simp only [ha₁, ha₂, ha₃, Option.some.injEq] at hi
                exact ⟨a₁, a₂, a₃, rfl, rfl, rfl, hi⟩
        choose a₁ a₂ a₃ ha₁ ha₂ ha₃ hφs using hget
        have h1R : a₁ ∈ S.rel R := hStar.isPartialHom h₁ hh₁ R t a₁ ht ha₁
        have h2R : a₂ ∈ S.rel R := hStar.isPartialHom h₂ hh₂ R t a₂ ht ha₂
        have h3R : a₃ ∈ S.rel R := hStar.isPartialHom h₃ hh₃ R t a₃ ht ha₃
        have hp := hpol R ![a₁, a₂, a₃] (fun j ↦ by fin_cases j <;> assumption)
        convert hp using 1
        ext i
        rw [← hφs i]
        congr 1
        ext j
        fin_cases j <;> rfl
      · rintro _ ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩ X
        refine ⟨restrictPartial h₁ X, restrictPartial h₂ X, restrictPartial h₃ X,
          hStar.restrict_mem h₁ hh₁ X, hStar.restrict_mem h₂ hh₂ X,
          hStar.restrict_mem h₃ hh₃ X, ?_, ?_, ?_⟩
        · ext x
          simp only [mem_partialDom, restrictPartial]
          split_ifs with hx
          · rw [← mem_partialDom, h12, mem_partialDom]
          · simp
        · ext x
          simp only [mem_partialDom, restrictPartial]
          split_ifs with hx
          · rw [← mem_partialDom, h23, mem_partialDom]
          · simp
        · ext x
          simp only [restrictPartial, majorityPartial]
          split_ifs <;> rfl
      · rintro _ ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩ hcard x hx
        have hdom : partialDom (majorityPartial φ h₁ h₂ h₃) = partialDom h₁ :=
          partialDom_majorityPartial φ h12 h23
        rw [hdom] at hcard
        have hx1 : h₁ x = none := by
          have : x ∉ partialDom h₁ := by
            rw [← hdom, mem_partialDom, hx]; simp
          rw [mem_partialDom] at this
          cases h1x : h₁ x with
          | none => rfl
          | some a => simp [h1x] at this
        have hx2 : h₂ x = none := by
          have : x ∉ partialDom h₂ := by
            rw [← h12, mem_partialDom, hx1]; simp
          rw [mem_partialDom] at this
          cases h2x : h₂ x with
          | none => rfl
          | some a => simp [h2x] at this
        have hx3 : h₃ x = none := by
          have : x ∉ partialDom h₃ := by
            rw [← h23, ← h12, mem_partialDom, hx1]; simp
          rw [mem_partialDom] at this
          cases h3x : h₃ x with
          | none => rfl
          | some a => simp [h3x] at this
        obtain ⟨a₁, ha₁⟩ := hStar.extend_mem h₁ hh₁ hcard x hx1
        obtain ⟨a₂, ha₂⟩ := hStar.extend_mem h₂ hh₂ (h12 ▸ hcard) x hx2
        obtain ⟨a₃, ha₃⟩ := hStar.extend_mem h₃ hh₃ (h23 ▸ h12 ▸ hcard) x hx3
        refine ⟨φ ![a₁, a₂, a₃],
          updatePartial h₁ x a₁, updatePartial h₂ x a₂, updatePartial h₃ x a₃,
          ha₁, ha₂, ha₃, ?_, ?_, ?_⟩
        · ext y
          by_cases hyx : y = x
          · subst hyx; simp [mem_partialDom]
          · rw [mem_partialDom, mem_partialDom, updatePartial_of_ne _ hyx,
              updatePartial_of_ne _ hyx, ← mem_partialDom, ← mem_partialDom, h12]
        · ext y
          by_cases hyx : y = x
          · subst hyx; simp [mem_partialDom]
          · rw [mem_partialDom, mem_partialDom, updatePartial_of_ne _ hyx,
              updatePartial_of_ne _ hyx, ← mem_partialDom, ← mem_partialDom, h23]
        · ext y
          by_cases hyx : y = x
          · subst hyx; simp [majorityPartial]
          · simp [majorityPartial, updatePartial_of_ne _ hyx]
    intro h₁ h₂ h₃ hh₁ hh₂ hh₃ h12 h23
    exact ⟨H', hH', h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩
  let singMap (u : Fin n) (a : D) : Fin n → Option D :=
    updatePartial (fun _ ↦ none) u a
  let pairMap (u : Fin n) (a : D) (v : Fin n) (b : D) : Fin n → Option D :=
    updatePartial (singMap u a) v b
  have hsing_dom : ∀ u a, partialDom (singMap u a) = {u} := fun u a ↦ by
    ext x
    simp only [mem_partialDom, singMap, Finset.mem_singleton]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [updatePartial_of_ne _ hxu, hxu]
  have hpair_dom : ∀ {u v : Fin n} (_ : u ≠ v) (a b : D),
      partialDom (pairMap u a v b) = {u, v} := fun {u v} _ a b ↦ by
    ext x
    simp only [mem_partialDom, pairMap, singMap, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; simp
    · rw [updatePartial_of_ne _ hxv]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [updatePartial_of_ne _ hxu, hxu, hxv]
  have hpair_symm : ∀ {u v : Fin n} (huv : u ≠ v) (a b : D),
      pairMap u a v b = pairMap v b u a := fun {u v} huv a b ↦ by
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [pairMap, singMap, updatePartial_of_ne _ huv]
    · by_cases hxv : x = v
      · subst hxv; simp [pairMap, singMap, updatePartial_of_ne _ huv.symm]
      · simp [pairMap, singMap, updatePartial_of_ne _ hxu, updatePartial_of_ne _ hxv]
  have hextend : ∀ (Y : Finset (Fin n)) (w : Fin n), w ∉ Y →
      ∀ (g : Fin n → D),
        (∀ y ∈ Y, singMap y (g y) ∈ Hstar) →
        (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → pairMap y₁ (g y₁) y₂ (g y₂) ∈ Hstar) →
        ∃ c : D, singMap w c ∈ Hstar ∧ ∀ y ∈ Y, pairMap y (g y) w c ∈ Hstar := by
    intro Y
    induction Y using Finset.strongInduction with
    | H Y ih =>
      intro w hw g hsing hpair
      by_cases hle2 : Y.card ≤ 2
      · have hY : ∃ h ∈ Hstar, partialDom h = Y ∧ ∀ y ∈ Y, h y = some (g y) := by
          rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
          · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
            · have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
              subst hY0
              exact ⟨fun _ ↦ none, hStar.empty_mem, by simp, by simp⟩
            · rcases Finset.card_eq_one.mp h1 with ⟨y₁, rfl⟩
              refine ⟨singMap y₁ (g y₁), hsing y₁ (Finset.mem_singleton_self _), hsing_dom _ _, ?_⟩
              intro y hy
              rw [Finset.mem_singleton.mp hy]
              simp [singMap]
          · rcases Finset.card_eq_two.mp h2 with ⟨y₁, y₂, h12, rfl⟩
            refine ⟨pairMap y₁ (g y₁) y₂ (g y₂),
              hpair y₁ (by simp) y₂ (by simp) h12, hpair_dom h12 _ _, ?_⟩
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy2
            · simp [pairMap, singMap, updatePartial_of_ne _ h12]
            · rw [Finset.mem_singleton.mp hy2]; simp [pairMap]
        obtain ⟨h, hh, hdomh, hvalh⟩ := hY
        have hlt3 : (partialDom h).card < 3 := by rw [hdomh]; omega
        have hwnone : h w = none := by
          have : w ∉ partialDom h := by rw [hdomh]; exact hw
          rw [mem_partialDom] at this
          cases hwx : h w with
          | none => rfl
          | some a => simp [hwx] at this
        obtain ⟨c, hc⟩ := hStar.extend_mem h hh hlt3 w hwnone
        refine ⟨c, ?_, ?_⟩
        · have hres := hStar.restrict_mem (updatePartial h w c) hc {w}
          convert hres using 1
          ext x
          by_cases hxw : x = w
          · subst hxw; simp [singMap, restrictPartial]
          · simp [singMap, restrictPartial, updatePartial_of_ne _ hxw, hxw]
        · intro y hy
          have hyw : y ≠ w := fun h ↦ hw (h ▸ hy)
          have hres := hStar.restrict_mem (updatePartial h w c) hc {y, w}
          convert hres using 1
          ext x
          by_cases hxw : x = w
          · subst hxw; simp [pairMap, restrictPartial]
          · by_cases hxy : x = y
            · subst hxy
              simp [pairMap, singMap, restrictPartial, updatePartial_of_ne _ hyw, hvalh x hy]
            · simp [pairMap, singMap, restrictPartial, updatePartial_of_ne _ hxw,
                updatePartial_of_ne _ hxy, hxy, hxw]
      · obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hy₁]; omega : 0 < (Y.erase y₁).card)
        obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hy₂, Finset.card_erase_of_mem hy₁]; omega :
            0 < ((Y.erase y₁).erase y₂).card)
        have h12 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
        have hy₂Y : y₂ ∈ Y := (Finset.mem_erase.mp hy₂).2
        have h32 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃).1
        have h31 : y₃ ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃).2).1
        have hy₃Y : y₃ ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃).2).2
        have sub_call : ∀ y₀ ∈ Y,
            ∃ c : D, singMap w c ∈ Hstar ∧ ∀ y ∈ Y.erase y₀, pairMap y (g y) w c ∈ Hstar := by
          intro y₀ hy₀
          exact ih (Y.erase y₀) (Finset.erase_ssubset hy₀) w
            (fun h ↦ hw (Finset.mem_of_mem_erase h)) g
            (fun y hy ↦ hsing y (Finset.mem_of_mem_erase hy))
            (fun u hu v hv huv ↦ hpair u (Finset.mem_of_mem_erase hu) v
              (Finset.mem_of_mem_erase hv) huv)
        obtain ⟨c₁, hc₁s, hc₁⟩ := sub_call y₁ hy₁
        obtain ⟨c₂, hc₂s, hc₂⟩ := sub_call y₂ hy₂Y
        obtain ⟨c₃, hc₃s, hc₃⟩ := sub_call y₃ hy₃Y
        refine ⟨φ ![c₁, c₂, c₃], ?_, ?_⟩
        · have hmajS := hStar_maj hc₁s hc₂s hc₃s
            (by rw [hsing_dom, hsing_dom]) (by rw [hsing_dom, hsing_dom])
          convert hmajS using 1
          ext x
          by_cases hxw : x = w
          · subst hxw; simp [singMap, majorityPartial]
          · simp [singMap, majorityPartial, updatePartial_of_ne _ hxw]
        · intro y hy
          have hyw : y ≠ w := fun h ↦ hw (h ▸ hy)
          have hpair_of_three : ∀ (a₁ a₂ a₃ : D),
              pairMap y a₁ w c₁ ∈ Hstar → pairMap y a₂ w c₂ ∈ Hstar →
              pairMap y a₃ w c₃ ∈ Hstar → φ ![a₁, a₂, a₃] = g y →
              pairMap y (g y) w (φ ![c₁, c₂, c₃]) ∈ Hstar := by
            intro a₁ a₂ a₃ hp₁ hp₂ hp₃ hφa
            have hm := hStar_maj hp₁ hp₂ hp₃
              (by rw [hpair_dom hyw, hpair_dom hyw]) (by rw [hpair_dom hyw, hpair_dom hyw])
            convert hm using 1
            ext x
            by_cases hxw : x = w
            · subst hxw; simp [pairMap, majorityPartial]
            · by_cases hxy : x = y
              · subst hxy
                simp [pairMap, singMap, majorityPartial, updatePartial_of_ne _ hyw, hφa]
              · simp [pairMap, singMap, majorityPartial, updatePartial_of_ne _ hxw,
                  updatePartial_of_ne _ hxy]
          have hext_sing : ∀ {c : D}, singMap w c ∈ Hstar → ∃ b : D, pairMap y b w c ∈ Hstar := by
            intro c hc
            have hlt : (partialDom (singMap w c)).card < 3 := by rw [hsing_dom]; simp
            have hnone : singMap w c y = none := by simp [singMap, updatePartial_of_ne _ hyw]
            obtain ⟨b, hb⟩ := hStar.extend_mem (singMap w c) hc hlt y hnone
            refine ⟨b, ?_⟩
            convert hb using 1
            ext x
            by_cases hxw : x = w
            · subst hxw; simp [pairMap, singMap, updatePartial_of_ne _ hyw.symm]
            · by_cases hxy : x = y
              · subst hxy; simp [pairMap, singMap, updatePartial_of_ne _ hyw]
              · simp [pairMap, singMap, updatePartial_of_ne _ hxw, updatePartial_of_ne _ hxy]
          by_cases hyeq1 : y = y₁
          · subst hyeq1
            obtain ⟨b₁, hb₁⟩ := hext_sing hc₁s
            exact hpair_of_three b₁ (g y) (g y) hb₁
              (hc₂ y (Finset.mem_erase.mpr ⟨h12.symm, hy₁⟩))
              (hc₃ y (Finset.mem_erase.mpr ⟨h31.symm, hy₁⟩))
              (hmaj (g y) b₁).1
          · by_cases hyeq2 : y = y₂
            · subst hyeq2
              obtain ⟨b₂, hb₂⟩ := hext_sing hc₂s
              exact hpair_of_three (g y) b₂ (g y)
                (hc₁ y (Finset.mem_erase.mpr ⟨h12, hy₂Y⟩))
                hb₂
                (hc₃ y (Finset.mem_erase.mpr ⟨h32.symm, hy₂Y⟩))
                (hmaj (g y) b₂).2.1
            · by_cases hyeq3 : y = y₃
              · subst hyeq3
                obtain ⟨b₃, hb₃⟩ := hext_sing hc₃s
                exact hpair_of_three (g y) (g y) b₃
                  (hc₁ y (Finset.mem_erase.mpr ⟨h31, hy₃Y⟩))
                  (hc₂ y (Finset.mem_erase.mpr ⟨h32, hy₃Y⟩))
                  hb₃
                  (hmaj (g y) b₃).2.2
              · exact hpair_of_three (g y) (g y) (g y)
                  (hc₁ y (Finset.mem_erase.mpr ⟨hyeq1, hy⟩))
                  (hc₂ y (Finset.mem_erase.mpr ⟨hyeq2, hy⟩))
                  (hc₃ y (Finset.mem_erase.mpr ⟨hyeq3, hy⟩))
                  (hmaj (g y) (g y)).1
  have hbuild : ∀ X : Finset (Fin n),
      ∃ g : Fin n → D,
        (∀ y ∈ X, singMap y (g y) ∈ Hstar) ∧
        (∀ y₁ ∈ X, ∀ y₂ ∈ X, y₁ ≠ y₂ → pairMap y₁ (g y₁) y₂ (g y₂) ∈ Hstar) := by
    intro X
    induction X using Finset.induction_on with
    | empty =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨fun x ↦ Fin.elim0 x, by simp, by simp⟩
      · have hemp := hStar.empty_mem
        have hlt : (partialDom (fun _ : Fin n ↦ (none : Option D))).card < 3 := by
          simp
        obtain ⟨d0, _⟩ := hStar.extend_mem _ hemp hlt ⟨0, Nat.pos_of_ne_zero hn0⟩ rfl
        exact ⟨fun _ ↦ d0, by simp, by simp⟩
    | @insert w Y hw ih =>
      obtain ⟨g, hsing, hpair⟩ := ih
      obtain ⟨c, hcw, hcY⟩ := hextend Y w hw g hsing hpair
      refine ⟨Function.update g w c, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyY
        · simpa using hcw
        · have hyw : y ≠ w := fun h ↦ hw (h ▸ hyY)
          simpa [Function.update_of_ne hyw] using hsing y hyY
      · intro y₁ hy₁ y₂ hy₂ hne
        rcases Finset.mem_insert.mp hy₁ with rfl | hy₁Y <;>
          rcases Finset.mem_insert.mp hy₂ with rfl | hy₂Y
        · exact False.elim (hne rfl)
        · have h2w : y₂ ≠ y₁ := hne.symm
          rw [Function.update_self, Function.update_of_ne h2w, hpair_symm hne]
          exact hcY y₂ hy₂Y
        · have h1w : y₁ ≠ y₂ := hne
          rw [Function.update_of_ne h1w, Function.update_self]
          exact hcY y₁ hy₁Y
        · have h1w : y₁ ≠ w := fun h ↦ hw (h ▸ hy₁Y)
          have h2w : y₂ ≠ w := fun h ↦ hw (h ▸ hy₂Y)
          rw [Function.update_of_ne h1w, Function.update_of_ne h2w]
          exact hpair y₁ hy₁Y y₂ hy₂Y hne
  obtain ⟨g, hsing, hpair⟩ := hbuild Finset.univ
  refine ⟨⟨g, fun R t ht ↦ ?_⟩⟩
  have hr := harity R
  rcases (show σ.arity R = 0 ∨ σ.arity R = 1 ∨ σ.arity R = 2 by omega) with hR | hR | hR
  · have h0 := hStar.isPartialHom (fun _ ↦ none) hStar.empty_mem R t (g ∘ t) ht
    exact h0 fun i ↦ Fin.elim0 (hR ▸ i)
  · let i0 : Fin (σ.arity R) := ⟨0, by omega⟩
    have h1 := hStar.isPartialHom (singMap (t i0) (g (t i0))) (hsing (t i0) (Finset.mem_univ _))
      R t (g ∘ t) ht
    refine h1 fun i ↦ ?_
    have hi : i = i0 := Fin.ext (by omega)
    subst hi
    simp [singMap]
  · let i0 : Fin (σ.arity R) := ⟨0, by omega⟩
    let i1 : Fin (σ.arity R) := ⟨1, by omega⟩
    by_cases heq : t i0 = t i1
    · refine hStar.isPartialHom (singMap (t i0) (g (t i0))) (hsing (t i0) (Finset.mem_univ _))
        R t (g ∘ t) ht fun i ↦ ?_
      have hi : i = i0 ∨ i = i1 := by
        have hlt := i.2
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi with rfl | rfl
      · simp [singMap]
      · rw [heq]; simp [singMap]
    · refine hStar.isPartialHom (pairMap (t i0) (g (t i0)) (t i1) (g (t i1)))
        (hpair (t i0) (Finset.mem_univ _) (t i1) (Finset.mem_univ _) heq)
        R t (g ∘ t) ht fun i ↦ ?_
      have hi : i = i0 ∨ i = i1 := by
        have hlt := i.2
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi with rfl | rfl
      · simp [pairMap, singMap, updatePartial_of_ne _ heq]
      · simp [pairMap]

end CslibFrontier.Logics.Polymorphism
