module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card

/-!
# Promise Constraint Satisfaction Problems, Polymorphisms, and Function Minions

Basic algebraic and complexity-theoretic foundations for Promise Constraint Satisfaction Problems
(PCSPs):

## Main definitions

* `CslibFrontier.Complexity.PCSP.RelStruct`: relational structures with typed relation symbols and
  arities.
* `CslibFrontier.Complexity.PCSP.RelStruct.Hom`, `CslibFrontier.Complexity.PCSP.RelStruct.HasHom`:
  homomorphisms between similar relational structures and homomorphism existence.
* `CslibFrontier.Complexity.PCSP.PCSPTemplate`: a pair of similar relational structures `(left,
  right)` linked by a homomorphism `left → right`.
* `CslibFrontier.Complexity.PCSP.pcspProblem`: the decision promise problem `PCSP(A, B)` as a
  `Cslib.Complexity.PromiseProblem` over `Cslib.Logic.PL.CSP`.
* `CslibFrontier.Complexity.PCSP.Polymorphism`, `CslibFrontier.Complexity.PCSP.Polymorphism.minor`:
  finitary polymorphisms of a PCSP template and minor formation.
* `CslibFrontier.Complexity.PCSP.IsMinion`, `CslibFrontier.Complexity.PCSP.MinorChain`: function
  minions and chains of minors with composed minor maps.

## Main results

* `CslibFrontier.Complexity.PCSP.hasHom_cspToRelStruct_iff`: equivalence between homomorphisms from
  a well-formed `CSP` instance and satisfying variable assignments.
* `CslibFrontier.Complexity.PCSP.isMinion_pol`: the polymorphism family of any PCSP template forms
  a function minion.
* `CslibFrontier.Complexity.PCSP.MinorChain.compMap_trans`,
  `CslibFrontier.Complexity.PCSP.MinorChain.pol_minor_compMap`: functoriality of composed minor
  maps along a chain of minors.
-/

public section

namespace CslibFrontier.Complexity.PCSP

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Relational Structures and Homomorphisms -/

/-- A relational structure with relation symbols `Rel`, arities `arity : Rel → ℕ`, and domain `A`.
Each relation symbol `r` is interpreted as a subset of `Fin (arity r) → A`. -/
@[ext]
structure RelStruct (Rel : Type*) (arity : Rel → ℕ) (A : Type*) where
  /-- The interpretation of each relation symbol as a set of `arity r`-tuples over `A`. -/
  rel : ∀ r : Rel, Set (Fin (arity r) → A)

namespace RelStruct

variable {Rel : Type*} {arity : Rel → ℕ} {A B C : Type*}

/-- A homomorphism between similar relational structures `𝒜` and `ℬ` is a map `A → B` preserving
every relation component-wise. -/
@[ext]
structure Hom (𝒜 : RelStruct Rel arity A) (ℬ : RelStruct Rel arity B) where
  /-- The underlying function on domains. -/
  toFun : A → B
  /-- Preservation of every relation component-wise. -/
  map_rel' : ∀ (r : Rel) (x : Fin (arity r) → A), x ∈ 𝒜.rel r → (toFun ∘ x) ∈ ℬ.rel r

instance {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B} :
    FunLike (Hom 𝒜 ℬ) A B where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Homomorphisms preserve every relation component-wise. -/
theorem Hom.map_rel {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    (f : Hom 𝒜 ℬ) (r : Rel) {x : Fin (arity r) → A} (hx : x ∈ 𝒜.rel r) :
    (f ∘ x) ∈ ℬ.rel r :=
  f.map_rel' r x hx

/-- The identity homomorphism on a relational structure. -/
def Hom.id (𝒜 : RelStruct Rel arity A) : Hom 𝒜 𝒜 where
  toFun := _root_.id
  map_rel' _ _ hx := hx

/-- Evaluation of the identity homomorphism. -/
@[simp]
theorem Hom.id_apply (𝒜 : RelStruct Rel arity A) (a : A) : Hom.id 𝒜 a = a := by
  exact rfl

/-- Composition of homomorphisms between similar relational structures. -/
def Hom.comp {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    {𝒞 : RelStruct Rel arity C} (g : Hom ℬ 𝒞) (f : Hom 𝒜 ℬ) : Hom 𝒜 𝒞 where
  toFun := g ∘ f
  map_rel' r _ hx := g.map_rel r (f.map_rel r hx)

/-- Evaluation of composed homomorphisms. -/
@[simp]
theorem Hom.comp_apply {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    {𝒞 : RelStruct Rel arity C} (g : Hom ℬ 𝒞) (f : Hom 𝒜 ℬ) (a : A) :
    (g.comp f) a = g (f a) := by
  exact rfl

/-- `HasHom 𝒜 ℬ` expresses the existence of a homomorphism `𝒜 → ℬ`. -/
@[expose]
def HasHom (𝒜 : RelStruct Rel arity A) (ℬ : RelStruct Rel arity B) : Prop :=
  Nonempty (Hom 𝒜 ℬ)

/-- Reflexivity of homomorphism existence. -/
theorem HasHom.refl (𝒜 : RelStruct Rel arity A) : HasHom 𝒜 𝒜 :=
  ⟨Hom.id 𝒜⟩

/-- Transitivity of homomorphism existence. -/
theorem HasHom.trans {𝒜 : RelStruct Rel arity A} {ℬ : RelStruct Rel arity B}
    {𝒞 : RelStruct Rel arity C} (h₁ : HasHom 𝒜 ℬ) (h₂ : HasHom ℬ 𝒞) : HasHom 𝒜 𝒞 :=
  let ⟨f⟩ := h₁
  let ⟨g⟩ := h₂
  ⟨g.comp f⟩

end RelStruct

/-! ### PCSP Templates and Decision Promise Problems -/

/-- A PCSP template is a pair `(left, right)` of similar relational structures with a homomorphism
`left → right`. -/
@[ext]
structure PCSPTemplate (Rel : Type*) (arity : Rel → ℕ) (A B : Type*) where
  /-- The promise (stronger) structure `A`. -/
  left : RelStruct Rel arity A
  /-- The target (weaker) structure `B`. -/
  right : RelStruct Rel arity B
  /-- Existence of a homomorphism `left → right`. -/
  hom : RelStruct.HasHom left right

/-- The relational structure on `ℕ` induced by a finite `CSP Rel ℕ` constraint list. -/
@[expose]
def cspToRelStruct {Rel : Type*} (arity : Rel → ℕ) (F : CSP Rel ℕ) :
    RelStruct Rel arity ℕ where
  rel r := {t | ∃ c ∈ F, ∃ (_ : c.rel = r) (hl : c.scope.length = arity r),
    ∀ i : Fin (arity r), t i = c.scope[i.1]'(hl.symm ▸ i.2)}

/-- Characterization of homomorphisms from a well-formed `CSP Rel ℕ` instance to a relational
structure `𝒜`. -/
theorem hasHom_cspToRelStruct_iff {Rel A : Type*} {arity : Rel → ℕ} {F : CSP Rel ℕ}
    (hF : F.WellFormed arity) {𝒜 : RelStruct Rel arity A} :
    RelStruct.HasHom (cspToRelStruct arity F) 𝒜 ↔
      ∃ h : ℕ → A, ∀ c (hc : c ∈ F),
        (fun i : Fin (arity c.rel) ↦ h (c.scope[i.1]'((hF c hc).symm ▸ i.2))) ∈ 𝒜.rel c.rel := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f, fun c hc ↦ ?_⟩
    have hl : c.scope.length = arity c.rel := hF c hc
    have hmem : (fun i : Fin (arity c.rel) ↦ c.scope[i.1]'(hl.symm ▸ i.2)) ∈
        (cspToRelStruct arity F).rel c.rel :=
      ⟨c, hc, rfl, hl, fun _ ↦ rfl⟩
    exact f.map_rel c.rel hmem
  · rintro ⟨h, hh⟩
    refine ⟨⟨h, fun r x hx ↦ ?_⟩⟩
    rcases hx with ⟨c, hc, rfl, hl, hxt⟩
    have heq : (h ∘ x) = fun i : Fin (arity c.rel) ↦ h (c.scope[i.1]'((hF c hc).symm ▸ i.2)) := by
      funext i
      simp only [Function.comp_apply, hxt i]
    rw [heq]
    exact hh c hc

/-- The decision version of `PCSP(A, B)` as a `Cslib.Complexity.PromiseProblem` over `CSP Rel ℕ`:
yes-instances are well-formed instances admitting a homomorphism to `T.left`, and no-instances are
well-formed instances admitting no homomorphism to `T.right`. -/
@[expose]
def pcspProblem {Rel A B : Type*} {arity : Rel → ℕ} (T : PCSPTemplate Rel arity A B) :
    PromiseProblem (CSP Rel ℕ) where
  yes := {F | F.WellFormed arity ∧ RelStruct.HasHom (cspToRelStruct arity F) T.left}
  no := {F | F.WellFormed arity ∧ ¬ RelStruct.HasHom (cspToRelStruct arity F) T.right}
  disjoint := Set.disjoint_left.2 fun _ hyes hno ↦ hno.2 (hyes.2.trans T.hom)

/-- Membership characterization for yes-instances of `pcspProblem`. -/
theorem mem_yes_pcspProblem_iff {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {F : CSP Rel ℕ} :
    F ∈ (pcspProblem T).yes ↔
      F.WellFormed arity ∧ RelStruct.HasHom (cspToRelStruct arity F) T.left :=
  Iff.rfl

/-- Membership characterization for no-instances of `pcspProblem`. -/
theorem mem_no_pcspProblem_iff {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {F : CSP Rel ℕ} :
    F ∈ (pcspProblem T).no ↔
      F.WellFormed arity ∧ ¬ RelStruct.HasHom (cspToRelStruct arity F) T.right :=
  Iff.rfl

/-! ### Polymorphisms, Minions, and Chains of Minors -/

/-- An `n`-ary polymorphism of a PCSP template `(A, B)` is a function `A^n → B` such that for
every relation symbol `r` and every `arity r × n` matrix whose columns lie in `A.rel r`, applying
`f` row-wise yields a tuple in `B.rel r`. -/
@[ext]
structure Polymorphism {Rel A B : Type*} {arity : Rel → ℕ}
    (T : PCSPTemplate Rel arity A B) (n : ℕ) where
  /-- The underlying `n`-ary operation `A^n → B`. -/
  toFun : (Fin n → A) → B
  /-- Preservation of every relation column-to-row. -/
  map_rel' : ∀ (r : Rel) (M : Fin (arity r) → Fin n → A),
    (∀ j : Fin n, (fun i ↦ M i j) ∈ T.left.rel r) →
    (fun i ↦ toFun (M i)) ∈ T.right.rel r

instance {Rel A B : Type*} {arity : Rel → ℕ} {T : PCSPTemplate Rel arity A B} {n : ℕ} :
    FunLike (Polymorphism T n) (Fin n → A) B where
  coe := Polymorphism.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Polymorphisms preserve every relation column-to-row. -/
theorem Polymorphism.map_rel {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n : ℕ} (f : Polymorphism T n)
    (r : Rel) (M : Fin (arity r) → Fin n → A)
    (hM : ∀ j : Fin n, (fun i ↦ M i j) ∈ T.left.rel r) :
    (fun i ↦ f (M i)) ∈ T.right.rel r :=
  f.map_rel' r M hM

/-- The `π`-minor `f^π` of a function `f : (Fin n → A) → B` along `π : Fin n → Fin m`. -/
@[expose]
def minorFn {A B : Type*} {n m : ℕ} (f : (Fin n → A) → B) (π : Fin n → Fin m) :
    (Fin m → A) → B :=
  fun a ↦ f (fun i ↦ a (π i))

/-- Taking a minor of a polymorphism yields a polymorphism. -/
def Polymorphism.minor {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n m : ℕ}
    (f : Polymorphism T n) (π : Fin n → Fin m) : Polymorphism T m where
  toFun := minorFn f π
  map_rel' r M hM := f.map_rel r (fun i j ↦ M i (π j)) (fun j ↦ hM (π j))

/-- Evaluation of a minor polymorphism. -/
@[simp]
theorem Polymorphism.minor_apply {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n m : ℕ}
    (f : Polymorphism T n) (π : Fin n → Fin m) (a : Fin m → A) :
    f.minor π a = f (fun i ↦ a (π i)) := by
  exact rfl

/-- Minor formation respects identity maps. -/
@[simp]
theorem Polymorphism.minor_id {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n : ℕ} (f : Polymorphism T n) :
    f.minor id = f := by
  ext a
  exact rfl

/-- Minor formation is functorial with respect to composition of minor maps. -/
@[simp]
theorem Polymorphism.minor_comp {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {n m p : ℕ}
    (f : Polymorphism T n) (π : Fin n → Fin m) (σ : Fin m → Fin p) :
    (f.minor π).minor σ = f.minor (σ ∘ π) := by
  ext a
  exact rfl

/-- A set of finitary functions from `A` to `B` is a function minion if it is closed under taking
minors. -/
@[expose]
def IsMinion {A B : Type*} (ℳ : ∀ n : ℕ, Set ((Fin n → A) → B)) : Prop :=
  ∀ {n m : ℕ} {f : (Fin n → A) → B}, f ∈ ℳ n → ∀ π : Fin n → Fin m, minorFn f π ∈ ℳ m

/-- The set of all polymorphisms of a PCSP template forms a function minion. -/
theorem isMinion_pol {Rel A B : Type*} {arity : Rel → ℕ} (T : PCSPTemplate Rel arity A B) :
    IsMinion (fun n ↦ {f : (Fin n → A) → B | ∃ p : Polymorphism T n, p.toFun = f}) := by
  rintro n m f ⟨p, rfl⟩ π
  exact ⟨p.minor π, rfl⟩

/-- Any homomorphism `φ : A → B` induces `n`-ary dictator polymorphisms `x ↦ φ (x i)`. -/
def Polymorphism.ofHom {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} (φ : RelStruct.Hom T.left T.right)
    {n : ℕ} (i : Fin n) : Polymorphism T n where
  toFun a := φ (a i)
  map_rel' r _ hM := φ.map_rel r (hM i)

/-- Evaluation of `Polymorphism.ofHom`. -/
@[simp]
theorem Polymorphism.ofHom_apply {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} (φ : RelStruct.Hom T.left T.right)
    {n : ℕ} (i : Fin n) (a : Fin n → A) :
    Polymorphism.ofHom φ i a = φ (a i) := by
  exact rfl

/-- A chain of minors of length `l` in `Pol(A, B)` is a sequence of `l` polymorphisms `f_0, ...,
f_{l-1}` together with minor maps `π_i : Fin (arity i) → Fin (arity (i + 1))` such that
`(f_i)^{π_i} = f_{i+1}`. -/
structure MinorChain {Rel A B : Type*} {arity : Rel → ℕ}
    (T : PCSPTemplate Rel arity A B) (l : ℕ) where
  /-- The arity of the `i`-th polymorphism in the chain. -/
  ar : Fin l → ℕ
  /-- The `i`-th polymorphism in the chain. -/
  pol : ∀ i : Fin l, Polymorphism T (ar i)
  /-- The minor map from step `i` to step `i + 1`. -/
  map : ∀ (i : ℕ) (hi : i + 1 < l), Fin (ar ⟨i, Nat.lt_of_succ_lt hi⟩) → Fin (ar ⟨i + 1, hi⟩)
  /-- Each step is the minor of the previous polymorphism along `map`. -/
  isMinor : ∀ (i : ℕ) (hi : i + 1 < l),
    (pol ⟨i, Nat.lt_of_succ_lt hi⟩).minor (map i hi) = pol ⟨i + 1, hi⟩

/-- Composed minor map `π_{i, j} : Fin (ar i) → Fin (ar j)` along a `MinorChain` for `i ≤ j`. -/
def MinorChain.compMap {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l) :
    ∀ {i j : Fin l}, i ≤ j → Fin (c.ar i) → Fin (c.ar j)
  | ⟨i, hi⟩, ⟨j, hj⟩, hij =>
    if h : i = j then
      fun x ↦ x.cast (by subst h; rfl)
    else
      have hlt : i < j := lt_of_le_of_ne hij h
      have hsucc : i + 1 < l := lt_of_le_of_lt hlt hj
      c.compMap (i := ⟨i + 1, hsucc⟩) (j := ⟨j, hj⟩) hlt ∘ c.map i hsucc
termination_by i j _ => j.1 - i.1

/-- `compMap` on equal indices is the identity. -/
@[simp]
theorem MinorChain.compMap_refl {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l) (i : Fin l) :
    c.compMap (le_refl i) = id := by
  funext x
  cases i with
  | mk i hi =>
    rw [MinorChain.compMap]
    simp

/-- `compMap` unfolds one step from the left when `i < j`. -/
theorem MinorChain.compMap_step {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l)
    {i j : Fin l} (hij : i < j) :
    c.compMap hij.le =
      c.compMap (i := ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩) (j := j) hij ∘
        c.map i.1 (lt_of_le_of_lt hij j.2) := by
  cases i with
  | mk i hi =>
    cases j with
    | mk j hj =>
      have hne : i ≠ j := ne_of_lt hij
      conv_lhs => rw [MinorChain.compMap]
      simp [hne]

/-- `compMap` satisfies transitivity `π_{j, k} ∘ π_{i, j} = π_{i, k}`. -/
theorem MinorChain.compMap_trans {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l)
    {i j k : Fin l} (hij : i ≤ j) (hjk : j ≤ k) :
    c.compMap hjk ∘ c.compMap hij = c.compMap (hij.trans hjk) := by
  obtain ⟨d, hd⟩ : ∃ d, j.1 - i.1 = d := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    have hlt' : i < k := lt_of_lt_of_le hlt hjk
    rw [c.compMap_step hlt, c.compMap_step hlt', ← Function.comp_assoc]
    congr 1
    exact ih (i := ⟨i.1 + 1, lt_of_le_of_lt hlt j.2⟩) hlt (by simp; omega)

/-- The `j`-th polymorphism in a chain is the `compMap`-minor of the `i`-th polymorphism. -/
theorem MinorChain.pol_minor_compMap {Rel A B : Type*} {arity : Rel → ℕ}
    {T : PCSPTemplate Rel arity A B} {l : ℕ} (c : MinorChain T l)
    {i j : Fin l} (hij : i ≤ j) :
    (c.pol i).minor (c.compMap hij) = c.pol j := by
  obtain ⟨d, hd⟩ : ∃ d, j.1 - i.1 = d := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    have hsucc : i.1 + 1 < l := lt_of_le_of_lt hlt j.2
    rw [c.compMap_step hlt, ← Polymorphism.minor_comp, c.isMinor i.1 hsucc]
    exact ih (i := ⟨i.1 + 1, hsucc⟩) hlt (by simp; omega)

end CslibFrontier.Complexity.PCSP
