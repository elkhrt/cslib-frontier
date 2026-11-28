module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CSP
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Finitary relational constraint languages and co-clones

Finitary relations of explicit arity over an arbitrary domain `D`, constraint satisfaction
instances linked to `Cslib.Logic.PL.CSP`, primitive positive (pp) definitions, co-clones `⟨Γ⟩`,
and closure properties of co-clones under inclusion, equality, reindexing, projections, and
idempotence.

## Main definitions

* `CslibFrontier.Logics.Propositional.CSP.FinRel`: finitary relations of declared arity `arity`
  over a domain `D`, with list evaluation `FinRel.evalList` matching `Cslib.Logic.PL.CSP`.
* `CslibFrontier.Logics.Propositional.CSP.ConstraintLanguage`, `IsInstanceOf`, `cspSol`,
  `formulaSize`: constraint languages, well-formed instances, solution sets, and formula sizes.
* `CslibFrontier.Logics.Propositional.CSP.PPFormula`, `IsPPDefinable`, `coClone`, `pi2Set`:
  primitive positive formulas with existential quantifiers and equalities, pp-definability,
  co-clones, and at-most-binary co-clone fragments.
* `CslibFrontier.Logics.Propositional.CSP.mapCSP`: variable relabeling of CSP instances.

## Main results

* `CslibFrontier.Logics.Propositional.CSP.mem_coClone_of_mem`, `eqRel_mem_coClone`,
  `coClone_mono`: extensivity, binary equality membership, and monotonicity of co-clones.
* `CslibFrontier.Logics.Propositional.CSP.cspSol_rel_mem_coClone`, `reindex_mem_coClone`,
  `binaryProj_mem_pi2Set`, `unaryProj_mem_pi2Set`: closure of co-clones under CSP solution sets,
  coordinate reindexing, and binary/unary projections.
* `CslibFrontier.Logics.Propositional.CSP.coClone_idem`: idempotence
  `coClone (coClone Γ) = coClone Γ`.
-/

public section

namespace CslibFrontier.Logics.Propositional.CSP

open Finset Cslib.Logic.PL

/-! ### Finitary relations and CSP instances -/

/-- A finitary relation of declared arity `arity` over a domain `D`, stored as a finite set of
tuples `Fin arity → D`. -/
structure FinRel (D : Type*) where
  /-- The arity of the relation. -/
  arity : ℕ
  /-- The finite set of satisfying tuples. -/
  tuples : Finset (Fin arity → D)

namespace FinRel

variable {D : Type*}

/-- Extensionality for `FinRel`: two relations are equal iff their arities agree and their
tuple sets coincide up to the arity cast. -/
theorem ext_iff {R₁ R₂ : FinRel D} :
    R₁ = R₂ ↔ ∃ h : R₁.arity = R₂.arity, h ▸ R₁.tuples = R₂.tuples := by
  rcases R₁ with ⟨a₁, t₁⟩
  rcases R₂ with ⟨a₂, t₂⟩
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, ht⟩
    dsimp only at h ht
    subst h
    subst ht
    rfl

/-- Decidable equality on `FinRel D` when `D` has decidable equality. -/
instance instDecidableEq [DecidableEq D] : DecidableEq (FinRel D) := fun R₁ R₂ =>
  if h : R₁.arity = R₂.arity then
    if ht : h ▸ R₁.tuples = R₂.tuples then
      isTrue (ext_iff.mpr ⟨h, ht⟩)
    else
      isFalse fun heq => ht (by rcases ext_iff.mp heq with ⟨_, h'⟩; exact h')
  else
    isFalse fun heq => h (congrArg FinRel.arity heq)

/-- The tuple set of a relation viewed as a `Set (Fin R.arity → D)`. -/
@[expose] def toSet (R : FinRel D) : Set (Fin R.arity → D) :=
  (R.tuples : Set (Fin R.arity → D))

/-- Membership in `R.toSet` is membership in `R.tuples`. -/
@[simp] theorem mem_toSet {R : FinRel D} {t : Fin R.arity → D} :
    t ∈ R.toSet ↔ t ∈ R.tuples := Iff.rfl

/-- Evaluate a `FinRel D` on a list of domain values, matching `Cslib.Logic.PL.CSP` semantics. -/
@[expose] def evalList [DecidableEq D] (R : FinRel D) (xs : List D) : Bool :=
  if h : xs.length = R.arity then
    decide ((fun i : Fin R.arity => xs[i.1]'(by omega)) ∈ R.tuples)
  else
    false

/-- List evaluation agrees with tuple membership whenever the list length matches `R.arity`. -/
theorem evalList_eq_true_iff [DecidableEq D] {R : FinRel D} {xs : List D} :
    R.evalList xs = true ↔
      ∃ h : xs.length = R.arity, (fun i : Fin R.arity => xs[i.1]'(by omega)) ∈ R.tuples := by
  unfold evalList
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Evaluating `R.evalList` on `List.ofFn t` tests `t ∈ R.tuples`. -/
@[simp] theorem evalList_ofFn [DecidableEq D] (R : FinRel D) (t : Fin R.arity → D) :
    R.evalList (List.ofFn t) = decide (t ∈ R.tuples) := by
  unfold evalList
  rw [dite_eq_left (List.length_ofFn (f := t))]
  congr 2
  funext i
  simp

/-- Construct a unary `FinRel D` from a `Finset D`. -/
@[expose] def ofUnary [DecidableEq D] (S : Finset D) : FinRel D where
  arity := 1
  tuples := S.image (fun a _ => a)

/-- Membership in a unary relation constructed by `ofUnary`. -/
@[simp] theorem mem_ofUnary [DecidableEq D] {S : Finset D} {t : Fin 1 → D} :
    t ∈ (ofUnary S).tuples ↔ t 0 ∈ S := by
  change t ∈ S.image (fun a _ => a) ↔ t 0 ∈ S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro ht; exact ⟨t 0, ht, funext fun i => by rw [Fin.eq_zero i]⟩

/-- Construct a binary `FinRel D` from a `Finset (D × D)`. -/
@[expose] def ofBinary [DecidableEq D] (B : Finset (D × D)) : FinRel D where
  arity := 2
  tuples := B.image (fun p i => if i.1 = 0 then p.1 else p.2)

/-- The arity of `ofBinary B` is `2`. -/
@[simp] theorem ofBinary_arity [DecidableEq D] (B : Finset (D × D)) :
    (ofBinary B).arity = 2 := rfl

/-- Membership in a binary relation constructed by `ofBinary`. -/
@[simp] theorem mem_ofBinary [DecidableEq D] {B : Finset (D × D)} {t : Fin 2 → D} :
    t ∈ (ofBinary B).tuples ↔ (t 0, t 1) ∈ B := by
  change t ∈ B.image (fun p i => if i.1 = 0 then p.1 else p.2) ↔ (t 0, t 1) ∈ B
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact hab
  · intro ht
    refine ⟨(t 0, t 1), ht, funext fun i => ?_⟩
    fin_cases i <;> rfl

/-- The binary equality relation `{(a, a) | a ∈ D}` over a finite domain `D`. -/
@[expose] def eqRel [Fintype D] [DecidableEq D] : FinRel D :=
  ofBinary (Finset.univ.image fun a : D => (a, a))

/-- Membership in the binary equality relation. -/
@[simp] theorem mem_eqRel [Fintype D] [DecidableEq D] {t : Fin 2 → D} :
    t ∈ (eqRel (D := D)).tuples ↔ t 0 = t 1 := by
  unfold eqRel
  rw [mem_ofBinary, Finset.mem_image]
  constructor
  · rintro ⟨a, -, heq⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj heq
    exact h0.symm.trans h1
  · intro h
    exact ⟨t 0, Finset.mem_univ _, Prod.ext rfl h⟩

/-- The binary trivial relation `D × D` over a finite domain `D`. -/
@[expose] def trivBinary [Fintype D] [DecidableEq D] : FinRel D :=
  ofBinary (Finset.univ ×ˢ Finset.univ)

/-- Every binary tuple belongs to `trivBinary`. -/
@[simp] theorem mem_trivBinary [Fintype D] [DecidableEq D] (t : Fin 2 → D) :
    t ∈ (trivBinary (D := D)).tuples := by
  unfold trivBinary
  rw [mem_ofBinary]
  simp

/-- The binary relation `B` viewed as a `Finset (D × D)` when `R.arity = 2`. -/
@[expose] def toBinaryPairs [DecidableEq D] (R : FinRel D) (h : R.arity = 2) : Finset (D × D) :=
  R.tuples.image fun t => (t ⟨0, by omega⟩, t ⟨1, by omega⟩)

/-- Membership in `R.toBinaryPairs h`. -/
theorem mem_toBinaryPairs [DecidableEq D] {R : FinRel D} (h : R.arity = 2) {a b : D} :
    (a, b) ∈ R.toBinaryPairs h ↔
      (fun i : Fin R.arity => if i.1 = 0 then a else b) ∈ R.tuples := by
  simp only [toBinaryPairs, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, hpair⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
    have heq : (fun i : Fin R.arity => if i.1 = 0 then a else b) = t := by
      funext i
      rcases i with ⟨i, hi⟩
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · simpa using ha.symm
      · simpa using hb.symm
    exact heq ▸ ht
  · intro ht
    refine ⟨_, ht, ?_⟩
    simp

/-- Membership in `eqRel.toBinaryPairs` characterizes equality `a = b`. -/
theorem mem_toBinaryPairs_eqRel [Fintype D] [DecidableEq D]
    {h : (eqRel (D := D)).arity = 2} {a b : D} :
    (a, b) ∈ (eqRel (D := D)).toBinaryPairs h ↔ a = b := by
  rw [mem_toBinaryPairs h]
  exact mem_eqRel

/-- Every pair `(a, b)` belongs to `trivBinary.toBinaryPairs`. -/
@[simp] theorem mem_toBinaryPairs_trivBinary [Fintype D] [DecidableEq D]
    {h : (trivBinary (D := D)).arity = 2} (a b : D) :
    (a, b) ∈ (trivBinary (D := D)).toBinaryPairs h := by
  rw [mem_toBinaryPairs h]
  exact mem_trivBinary _

end FinRel

/-- A finite constraint language over domain `D` is a finite set of finitary relations over `D`. -/
abbrev ConstraintLanguage (D : Type*) := Finset (FinRel D)

/-- A `CSP (FinRel D) V` formula is a `CSP(Γ)`-instance if every constraint uses a relation in `Γ`
with scope length equal to its declared arity. -/
@[expose] def IsInstanceOf {D V : Type*} (Γ : Set (FinRel D)) (F : CSP (FinRel D) V) : Prop :=
  ∀ c ∈ F, c.rel ∈ Γ ∧ c.scope.length = c.rel.arity

/-- The solution set of a `CSP (FinRel D) V` formula on assignments `V → D`. -/
@[expose] def cspSol {D V : Type*} [DecidableEq D] (F : CSP (FinRel D) V) : Set (V → D) :=
  { σ | F.eval FinRel.evalList σ = true }

/-- Characterization of membership in `cspSol F`. -/
theorem mem_cspSol_iff {D V : Type*} [DecidableEq D] {F : CSP (FinRel D) V} {σ : V → D} :
    σ ∈ cspSol F ↔
      ∀ c ∈ F, ∃ h : c.scope.length = c.rel.arity,
        (fun i : Fin c.rel.arity => σ (c.scope[i.1]'(by omega))) ∈ c.rel.tuples := by
  simp only [cspSol, Set.mem_ofPred_eq, CSP.eval, List.all_eq_true, Constraint.eval,
    FinRel.evalList_eq_true_iff, List.length_map, List.getElem_map]

/-- The solution set of a `CSP (FinRel D) V` formula restricted to a well-formed instance. -/
theorem mem_cspSol_of_wellFormed {D V : Type*} [DecidableEq D] {Γ : Set (FinRel D)}
    {F : CSP (FinRel D) V} (hF : IsInstanceOf Γ F) {σ : V → D} :
    σ ∈ cspSol F ↔
      ∀ c, (hc : c ∈ F) →
        (fun i : Fin c.rel.arity => σ (c.scope[i.1]'(by rw [(hF c hc).2]; exact i.2))) ∈
          c.rel.tuples := by
  rw [mem_cspSol_iff]
  constructor
  · intro h c hc
    obtain ⟨_, ht⟩ := h c hc
    exact ht
  · intro h c hc
    exact ⟨(hF c hc).2, h c hc⟩

/-- The size `‖F‖` of a CSP formula, measured as the sum of constraint scope lengths plus the
number of constraints (ensuring every constraint contributes at least `1`). -/
def formulaSize {Rel V : Type*} (F : CSP Rel V) : ℕ :=
  F.foldl (fun acc c => acc + c.scope.length + 1) 0

/-- Formula size of the empty formula is zero. -/
@[simp] theorem formulaSize_nil {Rel V : Type*} : formulaSize ([] : CSP Rel V) = 0 := by
  rfl

/-- Formula size of a cons formula. -/
theorem formulaSize_cons {Rel V : Type*} (c : Constraint Rel V) (F : CSP Rel V) :
    formulaSize (c :: F) = c.scope.length + 1 + formulaSize F := by
  have hgen : ∀ (L : CSP Rel V) (a : ℕ),
      L.foldl (fun acc d => acc + d.scope.length + 1) a =
        a + L.foldl (fun acc d => acc + d.scope.length + 1) 0 := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons d L ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + d.scope.length + 1), ih (d.scope.length + 1)]
      omega
  unfold formulaSize
  simp only [List.foldl_cons, Nat.zero_add]
  exact hgen F (c.scope.length + 1)

/-- Formula size is additive under list concatenation. -/
theorem formulaSize_append {Rel V : Type*} (F₁ F₂ : CSP Rel V) :
    formulaSize (F₁ ++ F₂) = formulaSize F₁ + formulaSize F₂ := by
  induction F₁ with
  | nil => simp
  | cons c F₁ ih => simp [formulaSize_cons, ih, Nat.add_assoc]

/-- Each constraint contributes at least `1` to `formulaSize`, so `F.length ≤ formulaSize F`. -/
theorem length_le_formulaSize {Rel V : Type*} (F : CSP Rel V) :
    F.length ≤ formulaSize F := by
  induction F with
  | nil => simp
  | cons c F ih => simp [formulaSize_cons]; omega

/-- If every constraint in `F` has scope length at most `k`, then
`formulaSize F ≤ (k + 1) * F.length`. -/
theorem formulaSize_le_of_scope_le {Rel V : Type*} {F : CSP Rel V} {k : ℕ}
    (hk : ∀ c ∈ F, c.scope.length ≤ k) : formulaSize F ≤ (k + 1) * F.length := by
  induction F with
  | nil => simp
  | cons c F ih =>
    have hc : c.scope.length ≤ k := hk c (List.mem_cons_self ..)
    have hF : formulaSize F ≤ (k + 1) * F.length :=
      ih fun d hd => hk d (List.mem_cons_of_mem _ hd)
    rw [formulaSize_cons, List.length_cons, Nat.mul_succ]
    omega

/-! ### Primitive positive definability and co-clones -/

section CoClones

variable {D : Type*}

/-- A primitive positive (pp) definition of a `k`-ary relation over a constraint language `Γ`:
a number `numAux` of existentially quantified auxiliary variables, a well-formed `Γ`-formula on
`Fin k ⊕ Fin numAux`, and a finite list of equality constraints between variables. -/
structure PPFormula (D : Type*) (k : ℕ) where
  /-- Number of existentially quantified auxiliary variables. -/
  numAux : ℕ
  /-- The conjunction of constraints from `Γ`. -/
  constraints : CSP (FinRel D) (Fin k ⊕ Fin numAux)
  /-- The equality constraints `x = y`. -/
  equalities : List ((Fin k ⊕ Fin numAux) × (Fin k ⊕ Fin numAux))

/-- A `PPFormula` is valid over `Γ` if all its constraints belong to `Γ` and match their arities. -/
@[expose] def PPFormula.IsOver {k : ℕ} (Φ : PPFormula D k) (Γ : Set (FinRel D)) : Prop :=
  IsInstanceOf Γ Φ.constraints

/-- The relation defined by a primitive positive formula `Φ`. -/
@[expose] def PPFormula.definedSet [DecidableEq D] {k : ℕ} (Φ : PPFormula D k) : Set (Fin k → D) :=
  { t | ∃ aux : Fin Φ.numAux → D,
      Sum.elim t aux ∈ cspSol Φ.constraints ∧
      ∀ p ∈ Φ.equalities, Sum.elim t aux p.1 = Sum.elim t aux p.2 }

/-- Membership in `Φ.definedSet`. -/
theorem PPFormula.mem_definedSet_iff [DecidableEq D] {k : ℕ} {Φ : PPFormula D k} {t : Fin k → D} :
    t ∈ Φ.definedSet ↔
      ∃ aux : Fin Φ.numAux → D,
        Sum.elim t aux ∈ cspSol Φ.constraints ∧
        ∀ p ∈ Φ.equalities, Sum.elim t aux p.1 = Sum.elim t aux p.2 := Iff.rfl

/-- A relation `R : FinRel D` is *primitive positive (pp) definable* over `Γ` if its tuple set is
defined by some `PPFormula` over `Γ`. -/
@[expose] def IsPPDefinable [DecidableEq D] (Γ : Set (FinRel D)) (R : FinRel D) : Prop :=
  ∃ Φ : PPFormula D R.arity, Φ.IsOver Γ ∧ Φ.definedSet = R.toSet

/-- The co-clone `⟨Γ⟩` of a set of relations `Γ`: all finitary relations pp-definable over `Γ`. -/
@[expose] def coClone [DecidableEq D] (Γ : Set (FinRel D)) : Set (FinRel D) :=
  { R | IsPPDefinable Γ R }

/-- Membership in `coClone Γ` is `IsPPDefinable Γ`. -/
theorem mem_coClone_iff [DecidableEq D] {Γ : Set (FinRel D)} {R : FinRel D} :
    R ∈ coClone Γ ↔ IsPPDefinable Γ R := Iff.rfl

/-- The set `Π₂(Γ)` of all relations of arity at most `2` in `⟨Γ⟩`. -/
@[expose] def pi2Set [DecidableEq D] (Γ : Set (FinRel D)) : Set (FinRel D) :=
  { R ∈ coClone Γ | R.arity ≤ 2 }

/-- Membership in `pi2Set Γ`. -/
theorem mem_pi2Set_iff [DecidableEq D] {Γ : Set (FinRel D)} {R : FinRel D} :
    R ∈ pi2Set Γ ↔ R ∈ coClone Γ ∧ R.arity ≤ 2 := Iff.rfl

end CoClones

/-! ### Co-clone closure properties -/

section CoCloneClosure

variable {D : Type*} [DecidableEq D]

/-- Every relation in `Γ` belongs to `coClone Γ`. -/
theorem mem_coClone_of_mem {Γ : Set (FinRel D)} {R : FinRel D} (hR : R ∈ Γ) :
    R ∈ coClone Γ := by
  refine ⟨{ numAux := 0
            constraints := [⟨R, (List.finRange R.arity).map Sum.inl⟩]
            equalities := [] }, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨hR, by simp⟩
  · ext t
    simp only [PPFormula.mem_definedSet_iff, mem_cspSol_iff, List.mem_singleton,
      forall_eq, List.not_mem_nil, false_implies, implies_true, and_true, FinRel.mem_toSet]
    constructor
    · rintro ⟨_, _, ht⟩
      convert ht using 1
      funext i; simp
    · intro ht
      refine ⟨Fin.elim0, by simp, ?_⟩
      convert ht using 1
      funext i; simp

/-- Binary equality `eqRel` belongs to every co-clone `coClone Γ`. -/
theorem eqRel_mem_coClone [Fintype D] (Γ : Set (FinRel D)) :
    FinRel.eqRel (D := D) ∈ coClone Γ := by
  refine ⟨({ numAux := 0
             constraints := []
             equalities := [(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2))] } : PPFormula D 2),
    (fun _ hc => nomatch hc), ?_⟩
  ext (t : Fin 2 → D)
  change (∃ aux : Fin 0 → D, Sum.elim t aux ∈ cspSol ([] : CSP (FinRel D) _) ∧
      ∀ p ∈ [(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2))], Sum.elim t aux p.1 = Sum.elim t aux p.2) ↔
    t ∈ (FinRel.eqRel (D := D)).tuples
  simp only [mem_cspSol_iff, List.not_mem_nil, false_implies, implies_true, true_and,
    List.mem_singleton, forall_eq, Sum.elim_inl, FinRel.mem_eqRel]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

/-- Monotonicity of `coClone`. -/
theorem coClone_mono {Γ₁ Γ₂ : Set (FinRel D)} (h : Γ₁ ⊆ Γ₂) :
    coClone Γ₁ ⊆ coClone Γ₂ := by
  rintro R ⟨Φ, hΦ, hdef⟩
  exact ⟨Φ, fun c hc => ⟨h (hΦ c hc).1, (hΦ c hc).2⟩, hdef⟩

/-- Helper: map variables in a `CSP` along `f : V → W`. -/
def mapCSP {Rel V W : Type*} (f : V → W) (F : CSP Rel V) : CSP Rel W :=
  F.map fun c => ⟨c.rel, c.scope.map f⟩

omit [DecidableEq D] in
theorem isInstanceOf_mapCSP {V W : Type*} {Γ : Set (FinRel D)} {F : CSP (FinRel D) V}
    (hF : IsInstanceOf Γ F) (f : V → W) : IsInstanceOf Γ (mapCSP f F) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact ⟨(hF c₀ hc₀).1, by simp [(hF c₀ hc₀).2]⟩

theorem mem_cspSol_mapCSP {V W : Type*} {F : CSP (FinRel D) V} {f : V → W} {σ : W → D} :
    σ ∈ cspSol (mapCSP f F) ↔ (σ ∘ f) ∈ cspSol F := by
  simp only [mem_cspSol_iff, mapCSP, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.length_map, List.getElem_map, Function.comp_apply]

/-- Solution set of `F₁ ++ F₂` is the intersection of solution sets. -/
theorem mem_cspSol_append {V : Type*} {F₁ F₂ : CSP (FinRel D) V} {σ : V → D} :
    σ ∈ cspSol (F₁ ++ F₂) ↔ σ ∈ cspSol F₁ ∧ σ ∈ cspSol F₂ := by
  simp only [mem_cspSol_iff, List.mem_append, or_imp, forall_and]

/-- Solution set of a finite CSP `F` on `Fin R.arity` defines a relation in `coClone Γ`. -/
theorem cspSol_rel_mem_coClone {Γ : Set (FinRel D)} {R : FinRel D}
    (F : CSP (FinRel D) (Fin R.arity)) (hF : IsInstanceOf Γ F) (hR : R.toSet = cspSol F) :
    R ∈ coClone Γ := by
  refine ⟨{ numAux := 0
            constraints := mapCSP Sum.inl F
            equalities := [] }, isInstanceOf_mapCSP hF Sum.inl, ?_⟩
  rw [hR]
  ext t
  simp only [PPFormula.mem_definedSet_iff, mem_cspSol_mapCSP, List.not_mem_nil,
    false_implies, implies_true, and_true]
  have hcomp : ∀ aux : Fin 0 → D, Sum.elim t aux ∘ Sum.inl = t := fun _ => funext fun _ => rfl
  simp [hcomp]

/-- Reindexing/projecting a relation in `coClone Γ` along `f : Fin m → Fin R.arity` stays in
`coClone Γ`: `{ t : Fin m → D | ∃ s ∈ R, ∀ j, t j = s (f j) }`. -/
theorem reindex_mem_coClone [Fintype D] {Γ : Set (FinRel D)} {R : FinRel D} (hR : R ∈ coClone Γ)
    {m : ℕ} (f : Fin m → Fin R.arity) :
    (⟨m, univ.filter fun t : Fin m → D => ∃ s ∈ R.tuples, ∀ j, t j = s (f j)⟩ : FinRel D) ∈
      coClone Γ := by
  obtain ⟨Φ, hΦ, hdef⟩ := hR
  let mapVar : Fin R.arity ⊕ Fin Φ.numAux → Fin m ⊕ Fin (R.arity + Φ.numAux)
    | .inl i => .inr (Fin.castAdd Φ.numAux i)
    | .inr j => .inr (Fin.natAdd R.arity j)
  let Φ' : PPFormula D m :=
    { numAux := R.arity + Φ.numAux
      constraints := mapCSP mapVar Φ.constraints
      equalities := Φ.equalities.map (fun p => (mapVar p.1, mapVar p.2)) ++
        (List.finRange m).map (fun j => (.inl j, .inr (Fin.castAdd Φ.numAux (f j)))) }
  refine ⟨Φ', isInstanceOf_mapCSP hΦ mapVar, ?_⟩
  ext t
  rw [FinRel.mem_toSet]
  simp only [PPFormula.mem_definedSet_iff, mem_filter, mem_univ,
    true_and, Φ', mem_cspSol_mapCSP, List.mem_append, List.mem_map, List.mem_finRange]
  constructor
  · rintro ⟨aux, hsol, heqs⟩
    let s : Fin R.arity → D := fun i => aux (Fin.castAdd Φ.numAux i)
    let aux0 : Fin Φ.numAux → D := fun j => aux (Fin.natAdd R.arity j)
    have hcomp : Sum.elim t aux ∘ mapVar = Sum.elim s aux0 := by
      funext v; cases v <;> rfl
    have hs : s ∈ R.tuples := by
      rw [← FinRel.mem_toSet, ← hdef]
      refine ⟨aux0, hcomp ▸ hsol, fun p hp => ?_⟩
      have := heqs (mapVar p.1, mapVar p.2) (Or.inl ⟨p, hp, rfl⟩)
      simpa only [← Function.comp_apply (f := Sum.elim t aux) (g := mapVar), hcomp] using this
    refine ⟨s, hs, fun j => ?_⟩
    exact heqs (.inl j, .inr (Fin.castAdd Φ.numAux (f j))) (Or.inr ⟨j, rfl⟩)
  · rintro ⟨s, hs, htf⟩
    have hsdef : s ∈ Φ.definedSet := by rwa [hdef, FinRel.mem_toSet]
    obtain ⟨aux0, hsol, heqs⟩ := hsdef
    let aux : Fin (R.arity + Φ.numAux) → D := Fin.addCases s aux0
    have hcomp : Sum.elim t aux ∘ mapVar = Sum.elim s aux0 := by
      funext v
      cases v with
      | inl i => simp [mapVar, aux]
      | inr j => simp [mapVar, aux]
    refine ⟨aux, hcomp.symm ▸ hsol, fun p hp => ?_⟩
    rcases hp with ⟨q, hq, rfl⟩ | ⟨j, rfl⟩
    · have := heqs q hq
      simpa only [← Function.comp_apply (f := Sum.elim t aux) (g := mapVar), hcomp] using this
    · simp only [Sum.elim_inl, Sum.elim_inr, aux, Fin.addCases_left]
      exact htf j

/-- Binary projection of `R ∈ coClone Γ` onto coordinates `(i, j)` lies in `pi2Set Γ`. -/
theorem binaryProj_mem_pi2Set [Fintype D] {Γ : Set (FinRel D)} {R : FinRel D} (hR : R ∈ coClone Γ)
    (i j : Fin R.arity) :
    (⟨2, univ.filter fun t : Fin 2 → D => ∃ s ∈ R.tuples, t 0 = s i ∧ t 1 = s j⟩ : FinRel D) ∈
      pi2Set Γ := by
  let f : Fin 2 → Fin R.arity := fun r => if r.1 = 0 then i else j
  have hmem := reindex_mem_coClone hR f
  have heq : (⟨2, univ.filter fun t : Fin 2 → D => ∃ s ∈ R.tuples, t 0 = s i ∧ t 1 = s j⟩ :
      FinRel D) =
      ⟨2, univ.filter fun t : Fin 2 → D => ∃ s ∈ R.tuples, ∀ r : Fin 2, t r = s (f r)⟩ := by
    congr 1; ext t; simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_two, f]; rfl
  exact ⟨heq ▸ hmem, le_rfl⟩

/-- Unary projection of `R ∈ coClone Γ` onto coordinate `i` lies in `pi2Set Γ`. -/
theorem unaryProj_mem_pi2Set [Fintype D] {Γ : Set (FinRel D)} {R : FinRel D} (hR : R ∈ coClone Γ)
    (i : Fin R.arity) :
    (⟨1, univ.filter fun t : Fin 1 → D => ∃ s ∈ R.tuples, t 0 = s i⟩ : FinRel D) ∈
      pi2Set Γ := by
  let f : Fin 1 → Fin R.arity := fun _ => i
  have hmem := reindex_mem_coClone hR f
  have heq : (⟨1, univ.filter fun t : Fin 1 → D => ∃ s ∈ R.tuples, t 0 = s i⟩ : FinRel D) =
      ⟨1, univ.filter fun t : Fin 1 → D => ∃ s ∈ R.tuples, ∀ r : Fin 1, t r = s (f r)⟩ := by
    congr 1; ext t; simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_one, f]
  exact ⟨heq ▸ hmem, by dsimp only; omega⟩

/-- Helper: substituting `PPFormula` definitions into a list of constraints from `coClone Γ`. -/
private theorem subst_constraints_coClone {Γ : Set (FinRel D)} {V : Type*}
    (F : CSP (FinRel D) V) (hF : IsInstanceOf (coClone Γ) F) :
    ∃ (m : ℕ) (G : CSP (FinRel D) (V ⊕ Fin m))
      (eqs : List ((V ⊕ Fin m) × (V ⊕ Fin m))),
      IsInstanceOf Γ G ∧
      ∀ σ : V → D, σ ∈ cspSol F ↔
        ∃ aux : Fin m → D, Sum.elim σ aux ∈ cspSol G ∧
          ∀ p ∈ eqs, Sum.elim σ aux p.1 = Sum.elim σ aux p.2 := by
  induction F with
  | nil =>
    refine ⟨0, [], [], fun _ hc => by simp at hc, fun σ => ?_⟩
    simp [mem_cspSol_iff]
  | cons c F ih =>
    have hc : c.rel ∈ coClone Γ ∧ c.scope.length = c.rel.arity := hF c (List.mem_cons_self ..)
    obtain ⟨Φ, hΦ, hdef⟩ := hc.1
    obtain ⟨m, G, eqs, hG, hF_iff⟩ := ih fun d hd => hF d (List.mem_cons_of_mem _ hd)
    let emb1 : Fin c.rel.arity ⊕ Fin Φ.numAux → V ⊕ Fin (Φ.numAux + m)
      | .inl i => .inl (c.scope[i.1]'(by rw [hc.2]; exact i.2))
      | .inr j => .inr (Fin.castAdd m j)
    let emb2 : V ⊕ Fin m → V ⊕ Fin (Φ.numAux + m)
      | .inl v => .inl v
      | .inr j => .inr (Fin.natAdd Φ.numAux j)
    refine ⟨Φ.numAux + m, mapCSP emb1 Φ.constraints ++ mapCSP emb2 G,
      Φ.equalities.map (fun p => (emb1 p.1, emb1 p.2)) ++
        eqs.map (fun p => (emb2 p.1, emb2 p.2)), ?_, fun σ => ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with h1 | h2
      · exact isInstanceOf_mapCSP hΦ emb1 d h1
      · exact isInstanceOf_mapCSP hG emb2 d h2
    · rw [show c :: F = [c] ++ F from rfl, mem_cspSol_append, hF_iff σ]
      have hc_iff : σ ∈ cspSol [c] ↔
          ∃ aux₁ : Fin Φ.numAux → D,
            Sum.elim (fun i : Fin c.rel.arity => σ (c.scope[i.1]'(by rw [hc.2]; exact i.2))) aux₁ ∈
              cspSol Φ.constraints ∧
            ∀ p ∈ Φ.equalities,
              Sum.elim (fun i : Fin c.rel.arity => σ (c.scope[i.1]'(by rw [hc.2]; exact i.2)))
                aux₁ p.1 =
              Sum.elim (fun i : Fin c.rel.arity => σ (c.scope[i.1]'(by rw [hc.2]; exact i.2)))
                aux₁ p.2 := by
        rw [mem_cspSol_iff]
        simp only [List.mem_singleton, forall_eq]
        constructor
        · rintro ⟨_, ht⟩
          rw [← FinRel.mem_toSet, ← hdef] at ht
          exact ht
        · intro h
          refine ⟨hc.2, ?_⟩
          rw [← FinRel.mem_toSet, ← hdef]
          exact h
      rw [hc_iff]
      constructor
      · rintro ⟨⟨aux₁, hsol₁, heqs₁⟩, ⟨aux₂, hsol₂, heqs₂⟩⟩
        let aux : Fin (Φ.numAux + m) → D := Fin.addCases aux₁ aux₂
        have h1 : Sum.elim σ aux ∘ emb1 =
            Sum.elim (fun i : Fin c.rel.arity =>
              σ (c.scope[i.1]'(by rw [hc.2]; exact i.2))) aux₁ := by
          funext u; cases u <;> simp [emb1, aux]
        have h2 : Sum.elim σ aux ∘ emb2 = Sum.elim σ aux₂ := by
          funext u; cases u <;> simp [emb2, aux]
        refine ⟨aux, mem_cspSol_append.mpr ⟨mem_cspSol_mapCSP.mpr (h1.symm ▸ hsol₁),
          mem_cspSol_mapCSP.mpr (h2.symm ▸ hsol₂)⟩, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp₁ | hp₂
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp₁
          simpa only [← Function.comp_apply (f := Sum.elim σ aux) (g := emb1), h1] using heqs₁ q hq
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp₂
          simpa only [← Function.comp_apply (f := Sum.elim σ aux) (g := emb2), h2] using heqs₂ q hq
      · rintro ⟨aux, hsol, heqs⟩
        obtain ⟨hsol₁, hsol₂⟩ := mem_cspSol_append.mp hsol
        let aux₁ : Fin Φ.numAux → D := fun j => aux (Fin.castAdd m j)
        let aux₂ : Fin m → D := fun j => aux (Fin.natAdd Φ.numAux j)
        have h1 : Sum.elim σ aux ∘ emb1 =
            Sum.elim (fun i : Fin c.rel.arity =>
              σ (c.scope[i.1]'(by rw [hc.2]; exact i.2))) aux₁ := by
          funext u; cases u <;> rfl
        have h2 : Sum.elim σ aux ∘ emb2 = Sum.elim σ aux₂ := by
          funext u; cases u <;> rfl
        refine ⟨⟨aux₁, h1 ▸ mem_cspSol_mapCSP.mp hsol₁, fun q hq => ?_⟩,
          ⟨aux₂, h2 ▸ mem_cspSol_mapCSP.mp hsol₂, fun q hq => ?_⟩⟩
        · have := heqs (emb1 q.1, emb1 q.2) (List.mem_append_left _ (List.mem_map_of_mem hq))
          simpa only [← Function.comp_apply (f := Sum.elim σ aux) (g := emb1), h1] using this
        · have := heqs (emb2 q.1, emb2 q.2) (List.mem_append_right _ (List.mem_map_of_mem hq))
          simpa only [← Function.comp_apply (f := Sum.elim σ aux) (g := emb2), h2] using this

/-- Idempotence of co-clones: `coClone (coClone Γ) = coClone Γ`. -/
theorem coClone_idem (Γ : Set (FinRel D)) : coClone (coClone Γ) = coClone Γ := by
  refine Set.Subset.antisymm ?_ (coClone_mono fun _ h => mem_coClone_of_mem h)
  rintro R ⟨Φ, hΦ, hdef⟩
  obtain ⟨m, G, eqs, hG, hiff⟩ := subst_constraints_coClone Φ.constraints hΦ
  let emb : (Fin R.arity ⊕ Fin Φ.numAux) ⊕ Fin m → Fin R.arity ⊕ Fin (Φ.numAux + m)
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (Fin.castAdd m j)
    | .inr j => .inr (Fin.natAdd Φ.numAux j)
  let emb0 : Fin R.arity ⊕ Fin Φ.numAux → Fin R.arity ⊕ Fin (Φ.numAux + m) := emb ∘ Sum.inl
  refine ⟨{ numAux := Φ.numAux + m
            constraints := mapCSP emb G
            equalities := Φ.equalities.map (fun p => (emb0 p.1, emb0 p.2)) ++
              eqs.map (fun p => (emb p.1, emb p.2)) },
    isInstanceOf_mapCSP hG emb, ?_⟩
  rw [← hdef]
  ext t
  simp only [PPFormula.mem_definedSet_iff, mem_cspSol_mapCSP]
  constructor
  · rintro ⟨aux, hsol, heqs⟩
    let aux₁ : Fin Φ.numAux → D := fun j => aux (Fin.castAdd m j)
    let aux₂ : Fin m → D := fun j => aux (Fin.natAdd Φ.numAux j)
    have hcomp : Sum.elim t aux ∘ emb = Sum.elim (Sum.elim t aux₁) aux₂ := by
      funext u; rcases u with (i | j) | j <;> rfl
    refine ⟨aux₁, (hiff _).mpr ⟨aux₂, hcomp ▸ hsol, fun q hq => ?_⟩, fun q hq => ?_⟩
    · have := heqs (emb q.1, emb q.2) (List.mem_append_right _ (List.mem_map_of_mem hq))
      simpa only [← Function.comp_apply (f := Sum.elim t aux) (g := emb), hcomp] using this
    · have := heqs (emb0 q.1, emb0 q.2) (List.mem_append_left _ (List.mem_map_of_mem hq))
      have hcomp0 : Sum.elim t aux ∘ emb0 = Sum.elim t aux₁ := by
        funext u; cases u <;> rfl
      simpa only [← Function.comp_apply (f := Sum.elim t aux) (g := emb0), hcomp0] using this
  · rintro ⟨aux₁, hsol, heqs₁⟩
    obtain ⟨aux₂, hsol₂, heqs₂⟩ := (hiff _).mp hsol
    let aux : Fin (Φ.numAux + m) → D := Fin.addCases aux₁ aux₂
    have hcomp : Sum.elim t aux ∘ emb = Sum.elim (Sum.elim t aux₁) aux₂ := by
      funext u; rcases u with (i | j) | j <;> simp [emb, aux]
    have hcomp0 : Sum.elim t aux ∘ emb0 = Sum.elim t aux₁ := by
      funext u; cases u <;> simp [emb0, emb, aux]
    refine ⟨aux, hcomp.symm ▸ hsol₂, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp₁
      simpa only [← Function.comp_apply (f := Sum.elim t aux) (g := emb0), hcomp0] using heqs₁ q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp₂
      simpa only [← Function.comp_apply (f := Sum.elim t aux) (g := emb), hcomp] using heqs₂ q hq

end CoCloneClosure

end CslibFrontier.Logics.Propositional.CSP
