/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reachability
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.Reachability
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import CslibFrontier.Logics.FirstOrder.Ordered.Reduction
public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reduction
import CslibFrontier.Computability.Complexity.Problems.UDistance.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Foundations.Relation.Transport
import CslibFrontier.Tactic.FinIndex
import Mathlib.Data.Fin.VecNotation

/-!
# Linear and Symmetric Datalog Semantics and Logarithmic-Space Complexity

This module formalizes finite relational structures, Datalog, linear Datalog, and symmetric
Datalog programs with least fixed-point semantics, together with their descriptive-complexity
upper bounds via ordered first-order reductions:

1. **Relational structures and Datalog semantics**: finite relational signatures (`RelSig`),
   structures (`RelStruct`), homomorphisms (`RelStruct.Hom`), constraint satisfaction problems
   (`RelStruct.CSP`), Datalog programs (`DatalogProgram`), least fixed-point evaluation
   (`DatalogProgram.eval`), homomorphism monotonicity (`DatalogProgram.eval_map_hom`),
   reachability characterization of linear Datalog (`DatalogProgram.eval_iff_linearReach`),
   and reversibility of symmetric Datalog (`DatalogProgram.linearStep_symm`,
   `DatalogProgram.eval_symm_iff`).
2. **Undirected ordered reachability**: canonical `0`-to-`max` undirected reachability on ordered
   graph structures (`UReach`) and deterministic logarithmic-space membership
   (`UReach_encodedLanguage_mem_L`), derived from `USTCON_mem_L`.
3. **Logarithmic-space membership**:
   - Every linear Datalog program ordered-FO-reduces to directed reachability `Reach`
     (`linearDatalog_reduces_Reach`) and belongs to `NL` (`linearDatalog_mem_NL`).
   - Every symmetric Datalog program ordered-FO-reduces to undirected reachability `UReach`
     (`symmetricDatalog_reduces_UReach`) and belongs to `L` (`symmetricDatalog_mem_L`), implying
     that every finite-template CSP whose complement is definable in symmetric Datalog belongs to
     deterministic logarithmic space `L` (`cspEncodedLanguage_mem_L_of_symmetricDatalog`).
-/

public section

namespace CslibFrontier.Logics.Datalog

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Cslib.Complexity
open _root_.Turing.MultiTapeTM

/-! ### 1. Finite relational signatures, structures, and CSP -/

/-- A finite relational signature assigning a natural-number arity to each relation symbol. -/
structure RelSig where
  /-- Relation symbols of the signature. -/
  Sym : Type
  /-- Finiteness of the set of relation symbols. -/
  [finSym : Fintype Sym]
  /-- Arity of each relation symbol. -/
  arity : Sym → ℕ

attribute [instance] RelSig.finSym

/-- A relational structure over a finite relational signature `τ`. -/
@[ext]
structure RelStruct (τ : RelSig) where
  /-- Underlying domain of the structure. -/
  Carrier : Type
  /-- Interpretation of each relation symbol as a set of tuples of the corresponding arity. -/
  rel : ∀ r : τ.Sym, Set (Fin (τ.arity r) → Carrier)

namespace RelStruct

variable {τ : RelSig}

/-- A homomorphism between `τ`-structures preserving every relation symbol. -/
@[ext]
structure Hom (S T : RelStruct τ) where
  /-- Underlying function on carriers. -/
  toFun : S.Carrier → T.Carrier
  /-- Preservation of all interpreted relations. -/
  map_rel : ∀ (r : τ.Sym) (x : Fin (τ.arity r) → S.Carrier),
    x ∈ S.rel r → (toFun ∘ x) ∈ T.rel r

/-- The constraint satisfaction problem `CSP(T)`: the class of `τ`-structures admitting a
homomorphism into the template `T`. -/
@[expose] def CSP (T : RelStruct τ) : Set (RelStruct τ) :=
  {S | Nonempty (Hom S T)}

end RelStruct

/-- Convert a finite relational signature `τ` into a Mathlib `FirstOrder.Language`. -/
@[expose] def RelSig.toLanguage (τ : RelSig) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := {r : τ.Sym // τ.arity r = n}

/-- Every relational signature yields a relational first-order language. -/
instance RelSig.instIsRelational (τ : RelSig) : τ.toLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Canonical `Cslib.Logic.Vocabulary` enumerating all relation symbols of `τ.toLanguage`. -/
noncomputable def RelSig.toVocabulary (τ : RelSig) :
    Cslib.Logic.Vocabulary τ.toLanguage where
  count := Fintype.card τ.Sym
  symbol := (Fintype.equivFin τ.Sym).symm.trans
    { toFun := fun r => ⟨τ.arity r, ⟨r, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, hr⟩⟩ => by subst hr; rfl }

/-- View a `τ.toLanguage.Structure M` as a `RelStruct τ`. -/
@[expose] def RelStruct.ofLanguageStructure {τ : RelSig} (M : Type)
    [τ.toLanguage.Structure M] : RelStruct τ where
  Carrier := M
  rel r := {x | FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) ⟨r, rfl⟩ x}

/-- The ordered query `CSP(T)` on `Cslib.Logic.FO.Ordered.Structure τ.toLanguage`. -/
@[expose] def RelStruct.cspQuery {τ : RelSig} (T : RelStruct τ) :
    Cslib.Logic.FO.Ordered.Query τ.toLanguage :=
  {M | RelStruct.ofLanguageStructure (Fin M.size) ∈ T.CSP}

/-- The encoded decision language of `CSP(T)` for logarithmic-space and polynomial-time
complexity classes over `encStructure`. -/
@[expose] noncomputable def RelStruct.cspEncodedLanguage {τ : RelSig} (T : RelStruct τ) :
    Set Cslib.Logic.EncodedStructure :=
  T.cspQuery.encodedLanguage τ.toVocabulary

/-! ### 2. Datalog, linear Datalog, and symmetric Datalog -/

/-- An intensional (IDB) atomic formula `P(v₁, …, vₖ)` over `vars` rule variables. -/
@[ext]
structure IDBAtom {IDB : Type} (idbArity : IDB → ℕ) (vars : ℕ) where
  /-- Intensional predicate symbol. -/
  pred : IDB
  /-- Variable indices passed to the predicate. -/
  args : Fin (idbArity pred) → Fin vars

/-- An extensional (EDB) atomic formula `R(v₁, …, vₖ)` over `vars` rule variables. -/
@[ext]
structure EDBAtom (τ : RelSig) (vars : ℕ) where
  /-- Extensional relation symbol from the input signature. -/
  sym : τ.Sym
  /-- Variable indices passed to the relation symbol. -/
  args : Fin (τ.arity sym) → Fin vars

/-- A single Datalog rule `head ← bodyIDB ∧ bodyEDB`. -/
structure DatalogRule (τ : RelSig) {IDB : Type} (idbArity : IDB → ℕ) where
  /-- Number of variables occurring in the rule. -/
  vars : ℕ
  /-- Head IDB atom derived by the rule. -/
  head : IDBAtom idbArity vars
  /-- Body IDB atoms required by the rule. -/
  bodyIDB : List (IDBAtom idbArity vars)
  /-- Body EDB atoms required by the rule. -/
  bodyEDB : List (EDBAtom τ vars)

/-- A Datalog program over a finite relational signature `τ`. -/
structure DatalogProgram (τ : RelSig) where
  /-- Intensional database (IDB) predicate symbols. -/
  IDB : Type
  /-- Finiteness of the set of IDB symbols. -/
  [finIDB : Fintype IDB]
  /-- Arity of each IDB symbol. -/
  idbArity : IDB → ℕ
  /-- Distinguished goal IDB predicate. -/
  goal : IDB
  /-- Finite list of Horn rules. -/
  rules : List (DatalogRule τ idbArity)

attribute [instance] DatalogProgram.finIDB

namespace DatalogProgram

variable {τ : RelSig}

/-- A Datalog program is non-recursive if no rule has an IDB atom in its body. -/
@[expose] def IsNonRecursive (D : DatalogProgram τ) : Prop :=
  ∀ r ∈ D.rules, r.bodyIDB = []

/-- A Datalog program is linear if every rule has at most one IDB atom in its body. -/
@[expose] def IsLinear (D : DatalogProgram τ) : Prop :=
  ∀ r ∈ D.rules, r.bodyIDB.length ≤ 1

/-- A Datalog program is symmetric if it is linear and closed under swapping the head and single
body IDB atom of every recursive rule. -/
@[expose] def IsSymmetric (D : DatalogProgram τ) : Prop :=
  D.IsLinear ∧
  ∀ (vars : ℕ) (hd bd : IDBAtom D.idbArity vars) (edbs : List (EDBAtom τ vars)),
    ⟨vars, hd, [bd], edbs⟩ ∈ D.rules →
    ⟨vars, bd, [hd], edbs⟩ ∈ D.rules

/-- Immediate consequence operator of a Datalog program on a `τ`-structure `A`. -/
@[expose] def stepFun (D : DatalogProgram τ) (A : RelStruct τ)
    (I : ∀ p : D.IDB, Set (Fin (D.idbArity p) → A.Carrier)) (p : D.IDB) :
    Set (Fin (D.idbArity p) → A.Carrier) :=
  {t | ∃ r ∈ D.rules, ∃ (assign : Fin r.vars → A.Carrier) (hp : r.head.pred = p),
    (t = fun j => assign (r.head.args (Fin.cast (congrArg D.idbArity hp.symm) j))) ∧
    (∀ b ∈ r.bodyIDB, (assign ∘ b.args) ∈ I b.pred) ∧
    (∀ e ∈ r.bodyEDB, (assign ∘ e.args) ∈ A.rel e.sym)}

/-- Monotone immediate consequence operator as an order homomorphism. -/
@[expose] def step (D : DatalogProgram τ) (A : RelStruct τ) :
    (∀ p : D.IDB, Set (Fin (D.idbArity p) → A.Carrier)) →o
    (∀ p : D.IDB, Set (Fin (D.idbArity p) → A.Carrier)) where
  toFun := D.stepFun A
  monotone' := by
    intro I J hIJ p t ht
    obtain ⟨r, hr, assign, hp, ht_eq, hidb, hedb⟩ := Set.mem_ofPred_eq.mp ht
    exact Set.mem_ofPred_eq.mpr ⟨r, hr, assign, hp, ht_eq,
      fun b hb => hIJ b.pred (hidb b hb), hedb⟩

/-- Least fixed-point semantics of a Datalog program on a structure `A`. -/
@[expose] def eval (D : DatalogProgram τ) (A : RelStruct τ) :
    ∀ p : D.IDB, Set (Fin (D.idbArity p) → A.Carrier) :=
  OrderHom.lfp (D.step A)

/-- `A` is accepted by `D` when the distinguished goal predicate is nonempty in `D.eval A`. -/
@[expose] def Accepts (D : DatalogProgram τ) (A : RelStruct τ) : Prop :=
  (D.eval A D.goal).Nonempty

/-- `D.eval A` is a fixed point of `D.step A`. -/
theorem eval_eq_step (D : DatalogProgram τ) (A : RelStruct τ) :
    D.step A (D.eval A) = D.eval A :=
  OrderHom.map_lfp (D.step A)

/-- Least-fixed-point induction: any post-closed interpretation `I` contains `D.eval A`. -/
theorem eval_le_of_step_le (D : DatalogProgram τ) (A : RelStruct τ)
    (I : ∀ p : D.IDB, Set (Fin (D.idbArity p) → A.Carrier))
    (hI : ∀ p t, t ∈ D.stepFun A I p → t ∈ I p) :
    ∀ p t, t ∈ D.eval A p → t ∈ I p :=
  OrderHom.lfp_le (D.step A) hI

/-- Every firing rule derives its head tuple in `D.eval A`. -/
theorem eval_of_rule (D : DatalogProgram τ) (A : RelStruct τ)
    {r : DatalogRule τ D.idbArity} (hr : r ∈ D.rules) (assign : Fin r.vars → A.Carrier)
    (hidb : ∀ b ∈ r.bodyIDB, (assign ∘ b.args) ∈ D.eval A b.pred)
    (hedb : ∀ e ∈ r.bodyEDB, (assign ∘ e.args) ∈ A.rel e.sym) :
    (assign ∘ r.head.args) ∈ D.eval A r.head.pred := by
  rw [← D.eval_eq_step A]
  exact Set.mem_ofPred_eq.mpr ⟨r, hr, assign, rfl, rfl, hidb, hedb⟩

/-- Inversion of `t ∈ D.eval A p`: some rule derives `t` from already-derived body IDB facts. -/
theorem eval_iff_stepFun (D : DatalogProgram τ) (A : RelStruct τ) (p : D.IDB)
    (t : Fin (D.idbArity p) → A.Carrier) :
    t ∈ D.eval A p ↔ t ∈ D.stepFun A (D.eval A) p := by
  conv_lhs => rw [← D.eval_eq_step A]
  rfl

/-- Homomorphisms preserve all Datalog-derived tuples. -/
theorem eval_map_hom (D : DatalogProgram τ) {A B : RelStruct τ} (φ : RelStruct.Hom A B) :
    ∀ p t, t ∈ D.eval A p → (φ.toFun ∘ t) ∈ D.eval B p := by
  apply D.eval_le_of_step_le A (fun p => {t | (φ.toFun ∘ t) ∈ D.eval B p})
  intro p t ht
  obtain ⟨r, hr, assign, hp, rfl, hidb, hedb⟩ := Set.mem_ofPred_eq.mp ht
  subst hp
  exact D.eval_of_rule B hr (φ.toFun ∘ assign) (fun b hb => hidb b hb)
    (fun e he => φ.map_rel e.sym (assign ∘ e.args) (hedb e he))

/-- Homomorphisms preserve Datalog acceptance. -/
theorem Accepts.of_hom {D : DatalogProgram τ} {A B : RelStruct τ}
    (φ : RelStruct.Hom A B) (hA : D.Accepts A) : D.Accepts B :=
  let ⟨t, ht⟩ := hA
  ⟨φ.toFun ∘ t, D.eval_map_hom φ D.goal t ht⟩

/-- One-step linear transition between ground IDB facts `(p, t)` and `(q, u)`. -/
@[expose] def LinearStep (D : DatalogProgram τ) (A : RelStruct τ)
    (x y : Σ p : D.IDB, Fin (D.idbArity p) → A.Carrier) : Prop :=
  ∃ (vars : ℕ) (hd : IDBAtom D.idbArity vars) (bd : IDBAtom D.idbArity vars)
    (edbs : List (EDBAtom τ vars)) (assign : Fin vars → A.Carrier),
    ⟨vars, hd, [bd], edbs⟩ ∈ D.rules ∧
    (∀ e ∈ edbs, (assign ∘ e.args) ∈ A.rel e.sym) ∧
    x = ⟨bd.pred, assign ∘ bd.args⟩ ∧
    y = ⟨hd.pred, assign ∘ hd.args⟩

/-- Non-recursive base facts of `D` on `A`. -/
@[expose] def InitFact (D : DatalogProgram τ) (A : RelStruct τ)
    (x : Σ p : D.IDB, Fin (D.idbArity p) → A.Carrier) : Prop :=
  ∃ r ∈ D.rules, ∃ assign : Fin r.vars → A.Carrier,
    r.bodyIDB = [] ∧
    (∀ e ∈ r.bodyEDB, (assign ∘ e.args) ∈ A.rel e.sym) ∧
    x = ⟨r.head.pred, assign ∘ r.head.args⟩

/-- In a linear Datalog program, a ground fact belongs to `D.eval A` iff it is reachable from an
`InitFact` by zero or more `LinearStep` transitions. -/
theorem eval_iff_linearReach {D : DatalogProgram τ} (hlin : D.IsLinear) (A : RelStruct τ)
    (p : D.IDB) (t : Fin (D.idbArity p) → A.Carrier) :
    t ∈ D.eval A p ↔
      ∃ x₀, D.InitFact A x₀ ∧ Relation.ReflTransGen (D.LinearStep A) x₀ ⟨p, t⟩ := by
  constructor
  · intro ht
    let I : ∀ q : D.IDB, Set (Fin (D.idbArity q) → A.Carrier) := fun q =>
      {u | ∃ x₀, D.InitFact A x₀ ∧ Relation.ReflTransGen (D.LinearStep A) x₀ ⟨q, u⟩}
    refine D.eval_le_of_step_le A I (fun q u hu => ?_) p t ht
    obtain ⟨r, hr, assign, hq, rfl, hidb, hedb⟩ := Set.mem_ofPred_eq.mp hu
    subst hq
    have hlen := hlin r hr
    cases hb : r.bodyIDB with
    | nil =>
      refine ⟨⟨r.head.pred, assign ∘ r.head.args⟩, ⟨r, hr, assign, hb, hedb, rfl⟩, .refl⟩
    | cons bd rest =>
      cases rest with
      | nil =>
        obtain ⟨x₀, hx₀, hreach⟩ := hidb bd (by simp [hb])
        refine ⟨x₀, hx₀, hreach.tail ?_⟩
        refine ⟨r.vars, r.head, bd, r.bodyEDB, assign, ?_, hedb, rfl, rfl⟩
        cases r; simp_all
      | cons _ _ =>
        simp [hb] at hlen
  · rintro ⟨x₀, ⟨r, hr, assign, hb, hedb, rfl⟩, hreach⟩
    have hinit : (assign ∘ r.head.args) ∈ D.eval A r.head.pred :=
      D.eval_of_rule A hr assign (fun b hmem => by simp [hb] at hmem) hedb
    have hgen : ∀ y, Relation.ReflTransGen (D.LinearStep A)
        ⟨r.head.pred, assign ∘ r.head.args⟩ y → y.2 ∈ D.eval A y.1 := by
      intro y hy
      induction hy with
      | refl => exact hinit
      | @tail y z _ hyz ih =>
        obtain ⟨vars, hd, bd, edbs, α, hrule, he, rfl, rfl⟩ := hyz
        refine D.eval_of_rule A hrule α (fun b hmem => ?_) he
        have hb : b = bd := List.mem_singleton.mp hmem
        subst b
        exact ih
    exact hgen ⟨p, t⟩ hreach

/-- In a symmetric Datalog program, `LinearStep` is a symmetric relation. -/
theorem linearStep_symm {D : DatalogProgram τ} (hsym : D.IsSymmetric) (A : RelStruct τ)
    {x y : Σ p : D.IDB, Fin (D.idbArity p) → A.Carrier} (h : D.LinearStep A x y) :
    D.LinearStep A y x := by
  obtain ⟨vars, hd, bd, edbs, assign, hrule, hedb, rfl, rfl⟩ := h
  exact ⟨vars, bd, hd, edbs, assign, hsym.2 vars hd bd edbs hrule, hedb, rfl, rfl⟩

/-- In a symmetric Datalog program, every firing recursive rule equates membership of its body and
head tuples in `D.eval A`. -/
theorem eval_symm_iff {D : DatalogProgram τ} (hsym : D.IsSymmetric) (A : RelStruct τ)
    {vars : ℕ} {hd bd : IDBAtom D.idbArity vars} {edbs : List (EDBAtom τ vars)}
    (hrule : ⟨vars, hd, [bd], edbs⟩ ∈ D.rules) (assign : Fin vars → A.Carrier)
    (hedb : ∀ e ∈ edbs, (assign ∘ e.args) ∈ A.rel e.sym) :
    (assign ∘ bd.args) ∈ D.eval A bd.pred ↔ (assign ∘ hd.args) ∈ D.eval A hd.pred := by
  constructor
  · intro h
    refine D.eval_of_rule A hrule assign (fun b hb => ?_) hedb
    have hbe : b = bd := List.mem_singleton.mp hb
    subst b
    exact h
  · intro h
    refine D.eval_of_rule A (hsym.2 vars hd bd edbs hrule) assign (fun b hb => ?_) hedb
    have hbe : b = hd := List.mem_singleton.mp hb
    subst b
    exact h

/-- The ordered query defined by a Datalog program `D`. -/
@[expose] def orderedQuery (D : DatalogProgram τ) : Ordered.Query τ.toLanguage :=
  {M | D.Accepts (RelStruct.ofLanguageStructure (Fin M.size))}

end DatalogProgram

/-- A class of `τ`-structures is definable in Datalog over finite structures. -/
@[expose] def DatalogDefinable {τ : RelSig} (K : Set (RelStruct τ)) : Prop :=
  ∃ D : DatalogProgram τ, ∀ A : RelStruct τ, Finite A.Carrier → (A ∈ K ↔ D.Accepts A)

/-- A class of `τ`-structures is definable in linear Datalog over finite structures. -/
@[expose] def LinearDatalogDefinable {τ : RelSig} (K : Set (RelStruct τ)) : Prop :=
  ∃ D : DatalogProgram τ, D.IsLinear ∧
    ∀ A : RelStruct τ, Finite A.Carrier → (A ∈ K ↔ D.Accepts A)

/-- A class of `τ`-structures is definable in symmetric Datalog over finite structures. -/
@[expose] def SymmetricDatalogDefinable {τ : RelSig} (K : Set (RelStruct τ)) : Prop :=
  ∃ D : DatalogProgram τ, D.IsSymmetric ∧
    ∀ A : RelStruct τ, Finite A.Carrier → (A ∈ K ↔ D.Accepts A)

/-! ### 3. Undirected ordered reachability `UReach` and `UReach ∈ L` -/

/-- Canonical ordered undirected reachability on `FirstOrder.Language.graph`: `M.maxElem` is
reachable from `0` using `graphAdj M` edges in either direction. -/
@[expose] def UReach : Ordered.Query Language.graph :=
  {M | Relation.ReflTransGen (fun x y => graphAdj M x y ∨ graphAdj M y x) 0 M.maxElem}

private theorem reflTransGen_undir_iff_simpleGraph {I : STCONInstance} {x y : Fin I.n} :
    Relation.ReflTransGen (fun a b => I.Adj a b ∨ I.Adj b a) x y ↔
      I.undirected.graph.Reachable x y := by
  constructor
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl x
    | @tail u v _ huv ih =>
      by_cases heq : u = v
      · subst heq; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ((I.undirected_adj_iff u v).mpr ⟨heq, huv⟩))
  · rintro ⟨w⟩
    induction w with
    | nil => exact .refl
    | @cons u v z huv _ ih =>
      exact Relation.ReflTransGen.head ((I.undirected_adj_iff u v).mp huv).2 ih

private def encodedGraphToSTCON (a : EncodedStructure) : STCONInstance :=
  if h : graphVocabulary.WellFormed a ∧ 2 ≤ a.1 then
    { n := a.1
      adj := fun x y => (a.2.headD []).getD (x.1 * a.1 + y.1) false
      s := ⟨0, by omega⟩
      t := ⟨a.1 - 1, by omega⟩ }
  else
    USTCONInstance.emptyTwo.toSTCONInstance

private theorem encodedGraphToSTCON_eq_of_valid {a : EncodedStructure}
    (ha : graphVocabulary.WellFormed a) (hn : 2 ≤ a.1) :
    encodedGraphToSTCON a =
      { n := a.1
        adj := fun x y => (a.2.headD []).getD (x.1 * a.1 + y.1) false
        s := ⟨0, by omega⟩
        t := ⟨a.1 - 1, by omega⟩ } := by
  simp [encodedGraphToSTCON, ha, hn]

private theorem encodedGraphToSTCON_matrix_eq {a : EncodedStructure}
    (ha : graphVocabulary.WellFormed a) (hn : 2 ≤ a.1) :
    (encodedGraphToSTCON a).matrix = a.2.headD [] := by
  have hlen : (a.2.headD []).length = a.1 * a.1 := by
    have h0 := ha.2 ⟨0, by simp [graphVocabulary]⟩
    have hget : a.2.getD 0 [] = a.2.headD [] := by
      cases a.2 <;> rfl
    have har : graphVocabulary.arity ⟨0, by simp [graphVocabulary]⟩ = 2 := rfl
    rw [hget, har, pow_two] at h0
    exact h0
  rw [encodedGraphToSTCON_eq_of_valid ha hn]
  let J : STCONInstance :=
    { n := a.1
      adj := fun x y => (a.2.headD []).getD (x.1 * a.1 + y.1) false
      s := ⟨0, by omega⟩
      t := ⟨a.1 - 1, by omega⟩ }
  change J.matrix = a.2.headD []
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · exact J.length_matrix.trans hlen.symm
  · have hmul : i < a.1 * a.1 := hlen ▸ hi₂
    let q : Fin J.n := ⟨i / a.1, Nat.div_lt_of_lt_mul hmul⟩
    let r : Fin J.n := ⟨i % a.1, Nat.mod_lt i (by omega)⟩
    have hi_eq : q.1 * a.1 + r.1 = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i a.1
    have h1 : J.matrix.getD (q.1 * a.1 + r.1) false = J.adj q r := J.getD_matrix q r
    rw [hi_eq, List.getD_eq_getElem _ _ hi₁] at h1
    change J.matrix[i] = (a.2.headD [])[i]
    rw [h1]
    change (a.2.headD []).getD (q.1 * a.1 + r.1) false = (a.2.headD [])[i]
    rw [hi_eq, List.getD_eq_getElem _ _ hi₂]

private theorem encodedGraphToSTCON_encode_of_valid {a : EncodedStructure}
    (ha : graphVocabulary.WellFormed a) (hn : 2 ≤ a.1) :
    encSTCON (encodedGraphToSTCON a) =
      List.replicate a.1 true ++ [false, false] ++
        List.replicate (a.1 - 1) true ++ [false] ++ a.2.headD [] := by
  have hmat := encodedGraphToSTCON_matrix_eq ha hn
  change (encodedGraphToSTCON a).encode = _
  unfold STCONInstance.encode
  rw [hmat, encodedGraphToSTCON_eq_of_valid ha hn]
  simp [List.append_assoc]

private theorem encodedGraphToSTCON_undirected_mem_iff (a : EncodedStructure) :
    (encodedGraphToSTCON a).undirected ∈ USTCON ↔
      a ∈ UReach.encodedLanguage graphVocabulary := by
  by_cases h : graphVocabulary.WellFormed a ∧ 2 ≤ a.1
  · obtain ⟨ha, hn⟩ := h
    change (encodedGraphToSTCON a).undirected ∈ USTCON ↔
      graphVocabulary.WellFormed a ∧ ∃ hn' : 2 ≤ a.1, decoded graphVocabulary a hn' ∈ UReach
    simp only [ha, true_and]
    have hex : (∃ hn' : 2 ≤ a.1, decoded graphVocabulary a hn' ∈ UReach) ↔
        decoded graphVocabulary a hn ∈ UReach :=
      ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hn, hm⟩⟩
    rw [hex, encodedGraphToSTCON_eq_of_valid ha hn]
    let J : STCONInstance :=
      { n := a.1
        adj := fun x y => (a.2.headD []).getD (x.1 * a.1 + y.1) false
        s := ⟨0, by omega⟩
        t := ⟨a.1 - 1, by omega⟩ }
    change J.undirected.graph.Reachable J.s J.t ↔
      Relation.ReflTransGen (fun x y =>
        graphAdj (decoded graphVocabulary a hn) x y ∨
        graphAdj (decoded graphVocabulary a hn) y x) 0 (decoded graphVocabulary a hn).maxElem
    rw [← reflTransGen_undir_iff_simpleGraph]
    have hget : graphVocabulary.table a ⟨2, .adj⟩ = a.2.headD [] := by
      change a.2.getD 0 [] = a.2.headD []
      cases a.2 <;> rfl
    have htuple : ∀ x y : Fin a.1, tupleIndex ![x, y] = y.1 * a.1 + x.1 := fun x y => by
      simp [tupleIndex_apply, Fin.sum_univ_two, Nat.add_comm]
    have hedge : ∀ u v : Fin a.1,
        (J.Adj u v ∨ J.Adj v u) ↔
        (graphAdj (decoded graphVocabulary a hn) u v ∨
         graphAdj (decoded graphVocabulary a hn) v u) := by
      intro u v
      have h1 : J.Adj u v ↔ graphAdj (decoded graphVocabulary a hn) v u := by
        change (a.2.headD []).getD (u.1 * a.1 + v.1) false = true ↔
          (graphVocabulary.table a ⟨2, .adj⟩).getD (tupleIndex ![v, u]) false = true
        rw [hget, htuple]
      have h2 : J.Adj v u ↔ graphAdj (decoded graphVocabulary a hn) u v := by
        change (a.2.headD []).getD (v.1 * a.1 + u.1) false = true ↔
          (graphVocabulary.table a ⟨2, .adj⟩).getD (tupleIndex ![u, v]) false = true
        rw [hget, htuple]
      rw [h1, h2, or_comm]
    have hrel : (fun u v : Fin a.1 => J.Adj u v ∨ J.Adj v u) =
        (fun x y : Fin a.1 => graphAdj (decoded graphVocabulary a hn) x y ∨
          graphAdj (decoded graphVocabulary a hn) y x) :=
      funext₂ fun u v => propext (hedge u v)
    change Relation.ReflTransGen (fun u v : Fin a.1 => J.Adj u v ∨ J.Adj v u)
      (0 : Fin (decoded graphVocabulary a hn).size) (decoded graphVocabulary a hn).maxElem ↔ _
    rw [hrel]
    exact Iff.rfl
  · have hnot : a ∉ UReach.encodedLanguage graphVocabulary := by
      rintro ⟨ha, hn, _⟩; exact h ⟨ha, hn⟩
    have hnotU : (encodedGraphToSTCON a).undirected ∉ USTCON := by
      have hraw : encodedGraphToSTCON a = USTCONInstance.emptyTwo.toSTCONInstance := by
        simp [encodedGraphToSTCON, h]
      rw [hraw]
      rintro ⟨w⟩
      cases w with
      | cons hadj _ =>
        have h' := (USTCONInstance.emptyTwo.toSTCONInstance.undirected_adj_iff _ _).mp hadj
        rcases h'.2 with h1 | h1 <;>
          simp [STCONInstance.Adj, USTCONInstance.toSTCONInstance,
            USTCONInstance.emptyTwo] at h1
    exact iff_of_false hnotU hnot

private theorem computableInLogSpace_encodedGraphToSTCON :
    ComputableInLogSpace encodedGraphToSTCON encStructure encSTCON := by
  obtain ⟨validF, hvalid_log, hvalid_iff⟩ :=
    Ordered.queryLanguage_mem_L graphVocabulary (⊤ : (Ordered.language Language.graph).Sentence)
  have hvalid_eq : ∀ a : EncodedStructure,
      decide (graphVocabulary.WellFormed a ∧ 2 ≤ a.1) = validF a := by
    intro a
    apply Bool.eq_iff_iff.mpr
    rw [← hvalid_iff a, decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hn⟩
      refine ⟨ha, hn, ?_⟩
      let _ : Fact (2 ≤ a.1) := ⟨hn⟩
      let _ := graphVocabulary.decode a
      exact Formula.realize_top.mpr trivial
    · rintro ⟨ha, hn, _⟩; exact ⟨ha, hn⟩
  have hdec_log :
      ComputableInLogSpace (fun a : EncodedStructure =>
        decide (graphVocabulary.WellFormed a ∧ 2 ≤ a.1)) encStructure encBool :=
    hvalid_log.congr_fun hvalid_eq
  have hfst : ComputableInLogSpace (fun a : EncodedStructure => a.1) encStructure encUnary :=
    ComputableInLogSpace.fst encUnary (encList encBits)
  have hsnd : ComputableInLogSpace (fun a : EncodedStructure => a.2)
      encStructure (encList encBits) :=
    ComputableInLogSpace.snd encUnary (encList encBits)
  have hmat : ComputableInLogSpace (fun a : EncodedStructure => a.2.headD [])
      encStructure encBits := by
    fun_prop
  have hrep_n : ComputableInLogSpace (fun a : EncodedStructure => List.replicate a.1 true)
      encStructure encBits :=
    hfst.congr (fun _ => rfl)
  have hrep_pred :
      ComputableInLogSpace (fun a : EncodedStructure => List.replicate (a.1 - 1) true)
        encStructure encBits := by
    have htail : ComputableInLogSpace List.tail encBits encBits :=
      ComputableInLogSpace.of_tail (fun _ => rfl)
    refine (htail.comp hrep_n).congr_fun fun a => ?_
    cases hn : a.1 with
    | zero => simp [hn]
    | succ k => simp [hn]
  have hraw : ComputableInLogSpace
      (fun a : EncodedStructure =>
        if decide (graphVocabulary.WellFormed a ∧ 2 ≤ a.1) then
          List.replicate a.1 true ++ [false, false] ++
            List.replicate (a.1 - 1) true ++ [false] ++ a.2.headD []
        else encSTCON USTCONInstance.emptyTwo.toSTCONInstance)
      encStructure encBits := by
    fun_prop
  refine hraw.congr fun a => ?_
  by_cases h : graphVocabulary.WellFormed a ∧ 2 ≤ a.1
  · simp only [h, encBits_apply]
    exact encodedGraphToSTCON_encode_of_valid h.1 h.2
  · simp [encodedGraphToSTCON, h]

/-- Undirected ordered reachability `UReach` belongs to deterministic logarithmic space `L`,
proved via `USTCON_mem_L` and `STCONInstance.computableInLogSpace_undirected`. -/
theorem UReach_encodedLanguage_mem_L :
    UReach.encodedLanguage graphVocabulary ∈ Cslib.Complexity.L encStructure := by
  have hred : LogSpaceReducible encStructure encUSTCON
      (UReach.encodedLanguage graphVocabulary) USTCON :=
    ⟨fun a => (encodedGraphToSTCON a).undirected,
     STCONInstance.computableInLogSpace_undirected.comp computableInLogSpace_encodedGraphToSTCON,
     fun a => (encodedGraphToSTCON_undirected_mem_iff a).symm⟩
  exact hred.mem_L USTCON_mem_L

/-! ### 4. Symmetric reachability interpretation and `LinearDatalog ⊆ NL`, `SymmetricDatalog ⊆ L` -/

private noncomputable def symBoundedReachInterpretation {L : Language} {d : ℕ}
    (src : (Ordered.language L).Formula (Fin d))
    (step : (Ordered.language L).Formula (Fin d ⊕ Fin d))
    (tgt : (Ordered.language L).Formula (Fin d)) :
    FullTupleInterpretation L Language.graph (d + 2) where
  rel
    | .adj =>
      let allZero (b : Fin 2) : (Ordered.language L).Formula (Fin 2 × Fin (d + 2)) :=
        Formula.iInf fun j => Term.equal (.var (b, j)) (Ordered.zero L)
      let allMax (b : Fin 2) : (Ordered.language L).Formula (Fin 2 × Fin (d + 2)) :=
        Formula.iInf fun j => Term.equal (.var (b, j)) (Ordered.max L)
      let isMid (b : Fin 2) : (Ordered.language L).Formula (Fin 2 × Fin (d + 2)) :=
        Term.equal (.var (b, ⟨0, by omega⟩)) (Ordered.zero L) ⊓
          Term.equal (.var (b, ⟨1, by omega⟩)) (Ordered.max L)
      ((allZero 0 ⊓ isMid 1) ⊓ src.relabel (fun i => (1, ⟨i.1 + 2, by omega⟩))) ⊔
        ((isMid 0 ⊓ isMid 1) ⊓
          step.relabel (Sum.elim (fun i => (0, ⟨i.1 + 2, by omega⟩))
            (fun i => (1, ⟨i.1 + 2, by omega⟩)))) ⊔
        ((isMid 0 ⊓ allMax 1) ⊓ tgt.relabel (fun i => (0, ⟨i.1 + 2, by omega⟩)))

private theorem mem_UReach_symBoundedReachInterpretation_of_symm {L : Language} {d : ℕ}
    (src : (Ordered.language L).Formula (Fin d))
    (step : (Ordered.language L).Formula (Fin d ⊕ Fin d))
    (tgt : (Ordered.language L).Formula (Fin d))
    {hI : (symBoundedReachInterpretation src step tgt).toDomainInterpretation.Admissible}
    (M : Ordered.Structure L)
    (hsym : ∀ a b : Fin d → Fin M.size,
      step.Realize (Sum.elim a b) → step.Realize (Sum.elim b a)) :
    (symBoundedReachInterpretation src step tgt).toDomainInterpretation.map hI M ∈ UReach ↔
      ∃ x y : Fin d → Fin M.size, src.Realize x ∧
        Relation.ReflTransGen (fun a b => step.Realize (Sum.elim a b)) x y ∧ tgt.Realize y := by
  let I := symBoundedReachInterpretation src step tgt
  let maxElem : Fin M.size := M.maxElem
  have h0_ne_max : (0 : Fin M.size) ≠ maxElem := by
    have hge := M.size_ge_two
    fin_index [maxElem]
  let Z : Fin (d + 2) → Fin M.size := constantTuple (n := M.size) (k := d + 1) .zero
  let T : Fin (d + 2) → Fin M.size := constantTuple (n := M.size) (k := d + 1) .max
  let hc : (I.toDomainInterpretation.map hI M).size = M.size ^ (d + 2) :=
    I.card_toDomainInterpretation M
  let e : (Fin (d + 2) → Fin M.size) ≃ Fin (I.toDomainInterpretation.map hI M).size :=
    lexEquiv.trans (finCongr hc.symm)
  have heZ : e Z = 0 := Fin.ext (Ordered.lexRank_constantTuple .zero)
  have heT : e T = (I.toDomainInterpretation.map hI M).maxElem := Fin.ext <| by
    change lexRank T = (I.toDomainInterpretation.map hI M).size - 1
    rw [hc]; exact Ordered.lexRank_constantTuple .max
  let IsMid (u : Fin (d + 2) → Fin M.size) : Prop :=
    u ⟨0, by omega⟩ = 0 ∧ u ⟨1, by omega⟩ = maxElem
  let payload (u : Fin (d + 2) → Fin M.size) : Fin d → Fin M.size :=
    fun i => u ⟨i.1 + 2, by omega⟩
  let Edge (u w : Fin (d + 2) → Fin M.size) : Prop :=
    ((u = Z ∧ IsMid w) ∧ src.Realize (payload w)) ∨
      ((IsMid u ∧ IsMid w) ∧ step.Realize (Sum.elim (payload u) (payload w))) ∨
      ((IsMid u ∧ w = T) ∧ tgt.Realize (payload u))
  have hedge (u w : Fin (d + 2) → Fin M.size) :
      Edge u w ↔ graphAdj (I.toDomainInterpretation.map hI M) (e u) (e w) := by
    rw [graphAdj, I.relMap_map_toDomainInterpretation (Nat.zero_lt_succ (d + 1))]
    change Edge u w ↔ (I.rel Language.adj).Realize
      (fun p => lexEquiv.symm ((Fin.cast hc ∘ ![e u, e w]) p.1) p.2)
    have hsymm : (fun p : Fin 2 × Fin (d + 2) =>
          lexEquiv.symm ((Fin.cast hc ∘ ![e u, e w]) p.1) p.2) =
        fun p => ![u, w] p.1 p.2 := by
      funext ⟨b, j⟩
      fin_cases b
      exacts [congrFun (lexEquiv.symm_apply_apply u) j, congrFun (lexEquiv.symm_apply_apply w) j]
    rw [hsymm]
    have hzero_eq (a : Fin (d + 2) → Fin M.size) : (∀ j, a j = 0) ↔ a = Z := funext_iff.symm
    have hmax_eq (a : Fin (d + 2) → Fin M.size) : (∀ j, a j = maxElem) ↔ a = T := funext_iff.symm
    have hsum : ((fun p : Fin 2 × Fin (d + 2) => ![u, w] p.1 p.2) ∘
          Sum.elim (fun i : Fin d => ((0 : Fin 2), (⟨i.1 + 2, by omega⟩ : Fin (d + 2))))
            (fun i : Fin d => ((1 : Fin 2), (⟨i.1 + 2, by omega⟩ : Fin (d + 2))))) =
        Sum.elim (payload u) (payload w) :=
      funext fun x => by cases x <;> rfl
    have hrz : ∀ {α : Type} (v : α → Fin M.size), (Ordered.zero L).realize v = 0 := fun _ => rfl
    have hrm : ∀ {α : Type} (v : α → Fin M.size), (Ordered.max L).realize v = maxElem :=
      fun _ => rfl
    simp only [I, symBoundedReachInterpretation, Formula.realize_sup, Formula.realize_inf,
      Formula.realize_iInf, Formula.realize_relabel, Formula.realize_equal,
      Term.realize_var, hrz, hrm, maxElem, hsum, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hzero_eq, hmax_eq, Edge, IsMid, payload, or_assoc]
  have hUedge (u w : Fin (d + 2) → Fin M.size) :
      (Edge u w ∨ Edge w u) ↔
        (graphAdj (I.toDomainInterpretation.map hI M) (e u) (e w) ∨
         graphAdj (I.toDomainInterpretation.map hI M) (e w) (e u)) :=
    or_congr (hedge u w) (hedge w u)
  change Relation.ReflTransGen (fun a b =>
    graphAdj (I.toDomainInterpretation.map hI M) a b ∨
    graphAdj (I.toDomainInterpretation.map hI M) b a)
    0 (I.toDomainInterpretation.map hI M).maxElem ↔ _
  rw [← heZ, ← heT, ← Relation.reflTransGen_equiv_iff e hUedge Z T]
  have hZ_not_mid : ¬ IsMid Z := fun h => h0_ne_max h.2
  have hT_not_mid : ¬ IsMid T := fun h => h0_ne_max h.1.symm
  have hZ_ne_T : Z ≠ T := fun h => h0_ne_max (congrFun h ⟨0, by omega⟩)
  constructor
  · intro hpath
    let Goal := ∃ x y : Fin d → Fin M.size, src.Realize x ∧
      Relation.ReflTransGen (fun a b => step.Realize (Sum.elim a b)) x y ∧ tgt.Realize y
    let Inv (w : Fin (d + 2) → Fin M.size) : Prop :=
      Goal ∨ w = Z ∨
        (IsMid w ∧ ∃ x : Fin d → Fin M.size, src.Realize x ∧
          Relation.ReflTransGen (fun a b => step.Realize (Sum.elim a b)) x (payload w))
    have hinv : ∀ {w}, Relation.ReflTransGen (fun u v => Edge u v ∨ Edge v u) Z w → Inv w := by
      intro w hw
      induction hw with
      | refl => exact .inr (.inl rfl)
      | @tail u w _ huw ih =>
        rcases ih with hg | rfl | ⟨hu_mid, x, hx, hxu⟩
        · exact .inl hg
        · rcases huw with
            (⟨⟨_, hw_mid⟩, hsrc⟩ | ⟨⟨hZ, _⟩, _⟩ | ⟨⟨hZ, _⟩, _⟩) |
            (⟨⟨_, hZ⟩, _⟩ | ⟨⟨_, hZ⟩, _⟩ | ⟨⟨_, hZT⟩, _⟩)
          · exact .inr (.inr ⟨hw_mid, payload w, hsrc, .refl⟩)
          · exact (hZ_not_mid hZ).elim
          · exact (hZ_not_mid hZ).elim
          · exact (hZ_not_mid hZ).elim
          · exact (hZ_not_mid hZ).elim
          · exact (hZ_ne_T hZT).elim
        · rcases huw with
            (⟨⟨rfl, _⟩, _⟩ | ⟨⟨_, hw_mid⟩, hstep⟩ | ⟨⟨_, _⟩, htgt⟩) |
            (⟨⟨rfl, _⟩, _⟩ | ⟨⟨hw_mid, _⟩, hstep⟩ | ⟨⟨_, hT⟩, _⟩)
          · exact (hZ_not_mid hu_mid).elim
          · exact .inr (.inr ⟨hw_mid, x, hx, hxu.tail hstep⟩)
          · exact .inl ⟨x, payload u, hx, hxu, htgt⟩
          · exact .inr (.inl rfl)
          · exact .inr (.inr ⟨hw_mid, x, hx, hxu.tail (hsym _ _ hstep)⟩)
          · exact (hT_not_mid (hT ▸ hu_mid)).elim
    rcases hinv hpath with hg | hTZ | ⟨hT, _⟩
    · exact hg
    · exact (hZ_ne_T hTZ.symm).elim
    · exact (hT_not_mid hT).elim
  · rintro ⟨x, y, hx, hxy, hy⟩
    let mid (a : Fin d → Fin M.size) : Fin (d + 2) → Fin M.size := fun j =>
      if h0 : j.1 = 0 then 0
      else if h1 : j.1 = 1 then maxElem
      else a ⟨j.1 - 2, by have := j.2; omega⟩
    have hmid (a : Fin d → Fin M.size) : IsMid (mid a) := ⟨rfl, rfl⟩
    have hpay (a : Fin d → Fin M.size) : payload (mid a) = a := by
      funext i; simp [payload, mid]
    have hstep1 : Relation.ReflTransGen (fun u v => Edge u v ∨ Edge v u) Z (mid x) :=
      Relation.ReflTransGen.single
        (Or.inl (Or.inl ⟨⟨rfl, hmid x⟩, by simpa [hpay] using hx⟩))
    have hstep2 : Relation.ReflTransGen (fun u v => Edge u v ∨ Edge v u) (mid x) (mid y) :=
      Relation.ReflTransGen.lift mid
        (fun a b hab => Or.inl (Or.inr (Or.inl ⟨⟨hmid a, hmid b⟩, by simpa [hpay] using hab⟩)))
        x y hxy
    have hstep3 : Relation.ReflTransGen (fun u v => Edge u v ∨ Edge v u) (mid y) T :=
      Relation.ReflTransGen.single
        (Or.inl (Or.inr (Or.inr ⟨⟨hmid y, rfl⟩, by simpa [hpay] using hy⟩)))
    exact (hstep1.trans hstep2).trans hstep3

section DatalogFOEncoding

variable {τ : RelSig} (D : DatalogProgram τ)

private noncomputable def factDim : ℕ :=
  Fintype.card D.IDB + Finset.univ.sup D.idbArity

private noncomputable def idbIdx (p : D.IDB) : Fin (factDim D) :=
  ⟨(Fintype.equivFin D.IDB p).1, by
    have := (Fintype.equivFin D.IDB p).2; dsimp [factDim]; omega⟩

private noncomputable def argIdx {p : D.IDB} (j : Fin (D.idbArity p)) : Fin (factDim D) :=
  ⟨Fintype.card D.IDB + j.1, by
    have hle : D.idbArity p ≤ Finset.univ.sup D.idbArity :=
      Finset.le_sup (f := D.idbArity) (Finset.mem_univ p)
    dsimp [factDim]; omega⟩

open Classical in
private noncomputable def atomEncFormula {α : Type} {vars : ℕ}
    (fx : Fin (factDim D) → α) (fv : Fin vars → α) (atom : IDBAtom D.idbArity vars) :
    (Ordered.language τ.toLanguage).Formula α :=
  (Formula.iInf fun q : D.IDB =>
    if q = atom.pred then Term.equal (.var (fx (idbIdx D q))) (Ordered.max τ.toLanguage)
    else Term.equal (.var (fx (idbIdx D q))) (Ordered.zero τ.toLanguage)) ⊓
  (Formula.iInf fun j : Fin (Finset.univ.sup D.idbArity) =>
    if hj : j.1 < D.idbArity atom.pred then
      Term.equal (.var (fx ⟨Fintype.card D.IDB + j.1, by dsimp [factDim]; omega⟩))
        (.var (fv (atom.args ⟨j.1, hj⟩)))
    else
      Term.equal (.var (fx ⟨Fintype.card D.IDB + j.1, by dsimp [factDim]; omega⟩))
        (Ordered.zero τ.toLanguage))

private noncomputable def edbsFormula {α : Type} {vars : ℕ}
    (fv : Fin vars → α) (edbs : List (EDBAtom τ vars)) :
    (Ordered.language τ.toLanguage).Formula α :=
  edbs.foldr
    (fun e acc =>
      (LHom.sumInl : τ.toLanguage →ᴸ Ordered.language τ.toLanguage).onFormula
        (Relations.formula (⟨e.sym, rfl⟩ : τ.toLanguage.Relations (τ.arity e.sym))
          fun j => .var (fv (e.args j))) ⊓ acc)
    ⊤

open Classical in
private noncomputable def encodeFact {n : ℕ} [Fact (2 ≤ n)]
    (p : D.IDB) (t : Fin (D.idbArity p) → Fin n) : Fin (factDim D) → Fin n :=
  fun i =>
    if h1 : i.1 < Fintype.card D.IDB then
      if (Fintype.equivFin D.IDB).symm ⟨i.1, h1⟩ = p then
        ⟨n - 1, by have := Fact.out (p := 2 ≤ n); omega⟩
      else ⟨0, by have := Fact.out (p := 2 ≤ n); omega⟩
    else if h2 : i.1 - Fintype.card D.IDB < D.idbArity p then
      t ⟨i.1 - Fintype.card D.IDB, h2⟩
    else ⟨0, by have := Fact.out (p := 2 ≤ n); omega⟩

private theorem encodeFact_injective {n : ℕ} [Fact (2 ≤ n)]
    {p₁ p₂ : D.IDB} {t₁ : Fin (D.idbArity p₁) → Fin n} {t₂ : Fin (D.idbArity p₂) → Fin n}
    (h : encodeFact D p₁ t₁ = encodeFact D p₂ t₂) :
    (⟨p₁, t₁⟩ : Σ p : D.IDB, Fin (D.idbArity p) → Fin n) = ⟨p₂, t₂⟩ := by
  classical
  have hn : 2 ≤ n := Fact.out
  have hp : p₁ = p₂ := by
    have hval := congrFun h (idbIdx D p₁)
    have hlt : (idbIdx D p₁).1 < Fintype.card D.IDB := (Fintype.equivFin D.IDB p₁).2
    have hsymm : (Fintype.equivFin D.IDB).symm ⟨(idbIdx D p₁).1, hlt⟩ = p₁ := by
      simp [idbIdx]
    simp only [encodeFact, hlt, ↓reduceDIte, hsymm, ↓reduceIte] at hval
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hval
    have h0 := congrArg Fin.val hval
    dsimp only at h0
    omega
  subst hp
  congr 1
  funext j
  have hval := congrFun h (argIdx D j)
  have hge : ¬ (argIdx D j).1 < Fintype.card D.IDB := by dsimp [argIdx]; omega
  have hsub : (argIdx D j).1 - Fintype.card D.IDB = j.1 := by dsimp [argIdx]; omega
  simp only [encodeFact, hge, ↓reduceDIte, hsub, j.isLt] at hval
  exact hval

private theorem realize_atomEncFormula {M : Ordered.Structure τ.toLanguage} {α : Type} {vars : ℕ}
    (fx : Fin (factDim D) → α) (fv : Fin vars → α) (atom : IDBAtom D.idbArity vars)
    (val : α → Fin M.size) :
    (atomEncFormula D fx fv atom).Realize val ↔
      (fun i => val (fx i)) = encodeFact D atom.pred (fun j => val (fv (atom.args j))) := by
  classical
  have hrz : (Ordered.zero τ.toLanguage).realize val = 0 := rfl
  have hrm : (Ordered.max τ.toLanguage).realize val = M.maxElem := rfl
  simp only [atomEncFormula, Formula.realize_inf, Formula.realize_iInf]
  constructor
  · rintro ⟨htag, harg⟩
    funext i
    by_cases h1 : i.1 < Fintype.card D.IDB
    · let q := (Fintype.equivFin D.IDB).symm ⟨i.1, h1⟩
      have hq_idx : idbIdx D q = i := by ext; simp [idbIdx, q]
      have hq := htag q
      rw [hq_idx] at hq
      by_cases hqp : q = atom.pred
      · simp only [hqp, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrm] at hq
        simpa [encodeFact, h1, q, hqp, Structure.maxElem] using hq
      · simp only [hqp, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrz] at hq
        simpa [encodeFact, h1, q, hqp] using hq
    · let j : Fin (Finset.univ.sup D.idbArity) := ⟨i.1 - Fintype.card D.IDB, by
        have := i.2; dsimp [factDim] at this; omega⟩
      have hj_idx : (⟨Fintype.card D.IDB + j.1, by dsimp [factDim]; omega⟩ : Fin (factDim D)) =
          i := by ext; dsimp [j]; omega
      have hj := harg j
      rw [hj_idx] at hj
      by_cases hlt : j.1 < D.idbArity atom.pred
      · simp only [hlt, ↓reduceDIte, Formula.realize_equal, Term.realize_var] at hj
        simpa [encodeFact, h1, j, hlt] using hj
      · simp only [hlt, ↓reduceDIte, Formula.realize_equal, Term.realize_var, hrz] at hj
        simpa [encodeFact, h1, j, hlt] using hj
  · intro heq
    constructor
    · intro q
      have hi := congrFun heq (idbIdx D q)
      have h1 : (idbIdx D q).1 < Fintype.card D.IDB := (Fintype.equivFin D.IDB q).2
      by_cases hqp : q = atom.pred
      · simp only [hqp, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrm]
        simpa [encodeFact, h1, idbIdx, hqp, Structure.maxElem] using hi
      · simp only [hqp, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrz]
        simpa [encodeFact, h1, idbIdx, hqp] using hi
    · intro j
      have hi := congrFun heq ⟨Fintype.card D.IDB + j.1, by dsimp [factDim]; omega⟩
      have h1 : ¬ (Fintype.card D.IDB + j.1) < Fintype.card D.IDB := by omega
      have hsub : Fintype.card D.IDB + j.1 - Fintype.card D.IDB = j.1 := by omega
      by_cases hlt : j.1 < D.idbArity atom.pred
      · simp only [hlt, ↓reduceDIte, Formula.realize_equal, Term.realize_var]
        simpa [encodeFact, h1, hsub, hlt] using hi
      · simp only [hlt, ↓reduceDIte, Formula.realize_equal, Term.realize_var, hrz]
        simpa [encodeFact, h1, hsub, hlt] using hi

private theorem realize_edbsFormula {M : Ordered.Structure τ.toLanguage} {α : Type} {vars : ℕ}
    (fv : Fin vars → α) (edbs : List (EDBAtom τ vars)) (val : α → Fin M.size) :
    (edbsFormula fv edbs).Realize val ↔
      ∀ e ∈ edbs, (fun j => val (fv (e.args j))) ∈
        (RelStruct.ofLanguageStructure (τ := τ) (Fin M.size)).rel e.sym := by
  induction edbs with
  | nil => simp [edbsFormula]
  | cons e es ih =>
    simp only [edbsFormula, List.foldr_cons, Formula.realize_inf, Ordered.realize_inputFormula,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl ih

private noncomputable def srcFormula :
    (Ordered.language τ.toLanguage).Formula (Fin (factDim D)) :=
  D.rules.foldr
    (fun (r : DatalogRule τ D.idbArity) acc =>
      (if r.bodyIDB.isEmpty then
        Formula.iExs (Fin r.vars)
          (atomEncFormula D Sum.inl Sum.inr r.head ⊓ edbsFormula Sum.inr r.bodyEDB)
       else ⊥) ⊔ acc)
    ⊥

private noncomputable def stepFormula :
    (Ordered.language τ.toLanguage).Formula (Fin (factDim D) ⊕ Fin (factDim D)) :=
  D.rules.foldr
    (fun (r : DatalogRule τ D.idbArity) acc =>
      (match r.bodyIDB with
       | [bd] =>
         Formula.iExs (Fin r.vars)
           (atomEncFormula D (Sum.inl ∘ Sum.inl) Sum.inr bd ⊓
            atomEncFormula D (Sum.inl ∘ Sum.inr) Sum.inr r.head ⊓
            edbsFormula Sum.inr r.bodyEDB)
       | _ => ⊥) ⊔ acc)
    ⊥

open Classical in
private noncomputable def tgtFormula :
    (Ordered.language τ.toLanguage).Formula (Fin (factDim D)) :=
  (Formula.iInf fun q : D.IDB =>
    if q = D.goal then Term.equal (.var (idbIdx D q)) (Ordered.max τ.toLanguage)
    else Term.equal (.var (idbIdx D q)) (Ordered.zero τ.toLanguage)) ⊓
  (Formula.iInf fun j : Fin (Finset.univ.sup D.idbArity) =>
    if j.1 < D.idbArity D.goal then ⊤
    else Term.equal (.var ⟨Fintype.card D.IDB + j.1, by dsimp [factDim]; omega⟩)
      (Ordered.zero τ.toLanguage))

private theorem realize_srcFormula (M : Ordered.Structure τ.toLanguage)
    (x : Fin (factDim D) → Fin M.size) :
    (srcFormula D).Realize x ↔
      ∃ f, D.InitFact (RelStruct.ofLanguageStructure (τ := τ) (Fin M.size)) f ∧
        x = encodeFact D f.1 f.2 := by
  have hfold : ∀ rs : List (DatalogRule τ D.idbArity),
      (rs.foldr (fun (r : DatalogRule τ D.idbArity) acc =>
        (if r.bodyIDB.isEmpty then
          Formula.iExs (Fin r.vars)
            (atomEncFormula D Sum.inl Sum.inr r.head ⊓ edbsFormula Sum.inr r.bodyEDB)
         else ⊥) ⊔ acc) ⊥).Realize x ↔
      ∃ r ∈ rs, r.bodyIDB = [] ∧ ∃ assign : Fin r.vars → Fin M.size,
        x = encodeFact D r.head.pred (assign ∘ r.head.args) ∧
        ∀ e ∈ r.bodyEDB, (assign ∘ e.args) ∈
          (RelStruct.ofLanguageStructure (τ := τ) (Fin M.size)).rel e.sym := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons]
      cases hb : r.bodyIDB with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, Formula.realize_iExs, Formula.realize_inf,
          realize_atomEncFormula, realize_edbsFormula, Sum.elim_inl, Sum.elim_inr]
        constructor
        · rintro (⟨assign, hx, he⟩ | ⟨r', hr', hb', assign, hx, he⟩)
          · exact ⟨r, .inl rfl, hb, assign, hx, he⟩
          · exact ⟨r', .inr hr', hb', assign, hx, he⟩
        · rintro ⟨r', rfl | hr', hb', assign, hx, he⟩
          · exact .inl ⟨assign, hx, he⟩
          · exact .inr ⟨r', hr', hb', assign, hx, he⟩
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Formula.realize_bot,
          false_or]
        constructor
        · rintro ⟨r', hr', hb', assign, hx, he⟩; exact ⟨r', .inr hr', hb', assign, hx, he⟩
        · rintro ⟨r', rfl | hr', hb', assign, hx, he⟩
          · rw [hb] at hb'; cases hb'
          · exact ⟨r', hr', hb', assign, hx, he⟩
  rw [srcFormula, hfold]
  constructor
  · rintro ⟨r, hr, hb, assign, hx, he⟩
    exact ⟨⟨r.head.pred, assign ∘ r.head.args⟩, ⟨r, hr, assign, hb, he, rfl⟩, hx⟩
  · rintro ⟨f, ⟨r, hr, assign, hb, he, rfl⟩, hx⟩
    exact ⟨r, hr, hb, assign, hx, he⟩

private theorem realize_stepFormula (M : Ordered.Structure τ.toLanguage)
    (x y : Fin (factDim D) → Fin M.size) :
    (stepFormula D).Realize (Sum.elim x y) ↔
      ∃ f₁ f₂, D.LinearStep (RelStruct.ofLanguageStructure (τ := τ) (Fin M.size)) f₁ f₂ ∧
        x = encodeFact D f₁.1 f₁.2 ∧ y = encodeFact D f₂.1 f₂.2 := by
  have hfold : ∀ rs : List (DatalogRule τ D.idbArity),
      (rs.foldr (fun (r : DatalogRule τ D.idbArity) acc =>
        (match r.bodyIDB with
         | [bd] =>
           Formula.iExs (Fin r.vars)
             (atomEncFormula D (Sum.inl ∘ Sum.inl) Sum.inr bd ⊓
              atomEncFormula D (Sum.inl ∘ Sum.inr) Sum.inr r.head ⊓
              edbsFormula Sum.inr r.bodyEDB)
         | _ => ⊥) ⊔ acc) ⊥).Realize (Sum.elim x y) ↔
      ∃ (vars : ℕ) (hd bd : IDBAtom D.idbArity vars) (edbs : List (EDBAtom τ vars)),
        ⟨vars, hd, [bd], edbs⟩ ∈ rs ∧ ∃ assign : Fin vars → Fin M.size,
          x = encodeFact D bd.pred (assign ∘ bd.args) ∧
          y = encodeFact D hd.pred (assign ∘ hd.args) ∧
          ∀ e ∈ edbs, (assign ∘ e.args) ∈
            (RelStruct.ofLanguageStructure (τ := τ) (Fin M.size)).rel e.sym := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons]
      rcases r with ⟨vars, hd, bodyIDB, edbs⟩
      cases bodyIDB with
      | nil =>
        simp only [Formula.realize_bot, false_or]
        constructor
        · rintro ⟨v, h, b, e, hm, rest⟩; exact ⟨v, h, b, e, .inr hm, rest⟩
        · rintro ⟨v, h, b, e, heq | hm, rest⟩
          · cases heq
          · exact ⟨v, h, b, e, hm, rest⟩
      | cons bd rest =>
        cases rest with
        | nil =>
          simp only [Formula.realize_iExs, Formula.realize_inf, realize_atomEncFormula,
            realize_edbsFormula, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
          constructor
          · rintro (⟨assign, ⟨hx, hy⟩, he⟩ | ⟨v, h, b, e, hm, rest'⟩)
            · exact ⟨vars, hd, bd, edbs, .inl rfl, assign, hx, hy, he⟩
            · exact ⟨v, h, b, e, .inr hm, rest'⟩
          · rintro ⟨v, h, b, e, heq | hm, assign, hx, hy, he⟩
            · cases heq; exact .inl ⟨assign, ⟨hx, hy⟩, he⟩
            · exact .inr ⟨v, h, b, e, hm, assign, hx, hy, he⟩
        | cons _ _ =>
          simp only [Formula.realize_bot, false_or]
          constructor
          · rintro ⟨v, h, b, e, hm, rest'⟩; exact ⟨v, h, b, e, .inr hm, rest'⟩
          · rintro ⟨v, h, b, e, heq | hm, rest'⟩
            · cases heq
            · exact ⟨v, h, b, e, hm, rest'⟩
  rw [stepFormula, hfold]
  constructor
  · rintro ⟨vars, hd, bd, edbs, hr, assign, hx, hy, he⟩
    exact ⟨⟨bd.pred, assign ∘ bd.args⟩, ⟨hd.pred, assign ∘ hd.args⟩,
      ⟨vars, hd, bd, edbs, assign, hr, he, rfl, rfl⟩, hx, hy⟩
  · rintro ⟨f₁, f₂, ⟨vars, hd, bd, edbs, assign, hr, he, rfl, rfl⟩, hx, hy⟩
    exact ⟨vars, hd, bd, edbs, hr, assign, hx, hy, he⟩

private theorem realize_tgtFormula (M : Ordered.Structure τ.toLanguage)
    (y : Fin (factDim D) → Fin M.size) :
    (tgtFormula D).Realize y ↔
      ∃ t : Fin (D.idbArity D.goal) → Fin M.size, y = encodeFact D D.goal t := by
  classical
  have hrz : (Ordered.zero τ.toLanguage).realize y = 0 := rfl
  have hrm : (Ordered.max τ.toLanguage).realize y = M.maxElem := rfl
  simp only [tgtFormula, Formula.realize_inf, Formula.realize_iInf]
  constructor
  · rintro ⟨htag, hpad⟩
    refine ⟨fun j => y (argIdx D j), ?_⟩
    funext i
    by_cases h1 : i.1 < Fintype.card D.IDB
    · let q := (Fintype.equivFin D.IDB).symm ⟨i.1, h1⟩
      have hq_idx : idbIdx D q = i := by ext; simp [idbIdx, q]
      have hq := htag q
      rw [hq_idx] at hq
      by_cases hqg : q = D.goal
      · simp only [hqg, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrm] at hq
        simpa [encodeFact, h1, q, hqg, Structure.maxElem] using hq
      · simp only [hqg, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrz] at hq
        simpa [encodeFact, h1, q, hqg] using hq
    · let j : Fin (Finset.univ.sup D.idbArity) := ⟨i.1 - Fintype.card D.IDB, by
        have := i.2; dsimp [factDim] at this; omega⟩
      have hj_idx : (⟨Fintype.card D.IDB + j.1, by dsimp [factDim]; omega⟩ : Fin (factDim D)) =
          i := by ext; dsimp [j]; omega
      by_cases hlt : j.1 < D.idbArity D.goal
      · simp only [encodeFact, h1, ↓reduceDIte, show i.1 - Fintype.card D.IDB < D.idbArity D.goal
          from hlt, argIdx]
        congr 1; ext; dsimp [j]; omega
      · have hj := hpad j
        rw [hj_idx] at hj
        simp only [hlt, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrz] at hj
        simpa [encodeFact, h1, j, hlt] using hj
  · rintro ⟨t, rfl⟩
    constructor
    · intro q
      by_cases hqg : q = D.goal
      · simp only [hqg, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrm]
        simp [encodeFact, idbIdx, Structure.maxElem]
      · simp only [hqg, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrz]
        simp [encodeFact, idbIdx, hqg]
    · intro j
      by_cases hlt : j.1 < D.idbArity D.goal
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, Formula.realize_equal, Term.realize_var, hrz]
        have h1 : ¬ Fintype.card D.IDB + j.1 < Fintype.card D.IDB := by omega
        have hsub : Fintype.card D.IDB + j.1 - Fintype.card D.IDB = j.1 := by omega
        simp [encodeFact, h1, hsub, hlt]

private theorem datalog_reach_iff_encoded (hlin : D.IsLinear) (M : Ordered.Structure τ.toLanguage) :
    M ∈ D.orderedQuery ↔
      ∃ x y : Fin (factDim D) → Fin M.size, (srcFormula D).Realize x ∧
        Relation.ReflTransGen (fun a b => (stepFormula D).Realize (Sum.elim a b)) x y ∧
        (tgtFormula D).Realize y := by
  let A : RelStruct τ := RelStruct.ofLanguageStructure (Fin M.size)
  let enc : (Σ p : D.IDB, Fin (D.idbArity p) → Fin M.size) → (Fin (factDim D) → Fin M.size) :=
    fun f => encodeFact D f.1 f.2
  have henc_inj : Function.Injective enc := fun f₁ f₂ h => encodeFact_injective D h
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨f₀, hf₀, hreach⟩ := (D.eval_iff_linearReach hlin A D.goal t).mp ht
    refine ⟨enc f₀, enc ⟨D.goal, t⟩, (realize_srcFormula D M _).mpr ⟨f₀, hf₀, rfl⟩, ?_,
      (realize_tgtFormula D M _).mpr ⟨t, rfl⟩⟩
    exact Relation.ReflTransGen.lift enc
      (fun u v huv => (realize_stepFormula D M _ _).mpr ⟨u, v, huv, rfl, rfl⟩)
      f₀ ⟨D.goal, t⟩ hreach
  · rintro ⟨x, y, hx, hxy, hy⟩
    obtain ⟨f₀, hf₀, rfl⟩ := (realize_srcFormula D M x).mp hx
    obtain ⟨t, rfl⟩ := (realize_tgtFormula D M y).mp hy
    have hstep_lift : ∀ z, Relation.ReflTransGen
        (fun a b => (stepFormula D).Realize (Sum.elim a b)) (enc f₀) z →
        ∃ f, z = enc f ∧ Relation.ReflTransGen (D.LinearStep A) f₀ f := by
      intro z hz
      induction hz with
      | refl => exact ⟨f₀, rfl, .refl⟩
      | @tail u v _ huv ih =>
        obtain ⟨f₁, rfl, h1⟩ := ih
        obtain ⟨g₁, g₂, hg, heq1, rfl⟩ := (realize_stepFormula D M _ _).mp huv
        have hfg : f₁ = g₁ := henc_inj heq1
        subst hfg
        exact ⟨g₂, rfl, h1.tail hg⟩
    obtain ⟨f_end, heq, hreach⟩ := hstep_lift (enc ⟨D.goal, t⟩) hxy
    have hend : (⟨D.goal, t⟩ : Σ p : D.IDB, Fin (D.idbArity p) → Fin M.size) = f_end :=
      henc_inj heq
    subst hend
    exact ⟨t, (D.eval_iff_linearReach hlin A D.goal t).mpr ⟨f₀, hf₀, hreach⟩⟩

end DatalogFOEncoding

/-- Every linear Datalog program ordered-FO-reduces to directed reachability `Reach`. -/
theorem linearDatalog_reduces_Reach {τ : RelSig} {D : DatalogProgram τ} (hlin : D.IsLinear) :
    Ordered.Reduces D.orderedQuery Reach := by
  let I := boundedReachInterpretation (srcFormula D) (stepFormula D) (tgtFormula D)
  refine I.reduces (Nat.zero_lt_succ _) fun M => ?_
  rw [datalog_reach_iff_encoded D hlin M, mem_Reach_boundedReachInterpretation]

/-- Every linear Datalog query belongs to nondeterministic logarithmic space `NL`. -/
theorem linearDatalog_mem_NL {τ : RelSig} {D : DatalogProgram τ} (hlin : D.IsLinear) :
    D.orderedQuery.encodedLanguage τ.toVocabulary ∈ Cslib.Complexity.NL encStructure :=
  encodedLanguage_mem_NL_of_reduces_Reach τ.toVocabulary (linearDatalog_reduces_Reach hlin)

/-- Every symmetric Datalog program ordered-FO-reduces to undirected reachability `UReach`. -/
theorem symmetricDatalog_reduces_UReach {τ : RelSig} {D : DatalogProgram τ}
    (hsym : D.IsSymmetric) :
    Ordered.Reduces D.orderedQuery UReach := by
  let I := symBoundedReachInterpretation (srcFormula D) (stepFormula D) (tgtFormula D)
  refine I.reduces (Nat.zero_lt_succ _) fun M => ?_
  rw [datalog_reach_iff_encoded D hsym.1 M]
  refine (mem_UReach_symBoundedReachInterpretation_of_symm _ _ _ M fun a b hab => ?_).symm
  obtain ⟨f₁, f₂, hstep, rfl, rfl⟩ := (realize_stepFormula D M a b).mp hab
  exact (realize_stepFormula D M _ _).mpr ⟨f₂, f₁, D.linearStep_symm hsym _ hstep, rfl, rfl⟩

/-- Every symmetric Datalog query belongs to deterministic logarithmic space `L`. -/
theorem symmetricDatalog_mem_L {τ : RelSig} {D : DatalogProgram τ} (hsym : D.IsSymmetric) :
    D.orderedQuery.encodedLanguage τ.toVocabulary ∈ Cslib.Complexity.L encStructure :=
  (symmetricDatalog_reduces_UReach hsym).encodedLanguage_mem_L
    τ.toVocabulary graphVocabulary UReach_encodedLanguage_mem_L

/-- If the complement `T.CSPᶜ` of a finite-template CSP is definable in symmetric Datalog, then
the encoded decision language `T.cspEncodedLanguage` belongs to deterministic logarithmic space
`L`. -/
theorem cspEncodedLanguage_mem_L_of_symmetricDatalog {τ : RelSig} {T : RelStruct τ}
    (h : SymmetricDatalogDefinable T.CSPᶜ) :
    T.cspEncodedLanguage ∈ Cslib.Complexity.L encStructure := by
  obtain ⟨D, hsym, hdef⟩ := h
  have hD_L : D.orderedQuery.encodedLanguage τ.toVocabulary ∈ Cslib.Complexity.L encStructure :=
    symmetricDatalog_mem_L hsym
  obtain ⟨fD, hfD_log, hfD_iff⟩ := hD_L
  obtain ⟨fV, hfV_log, hfV_iff⟩ :=
    Ordered.queryLanguage_mem_L τ.toVocabulary (⊤ : (Ordered.language τ.toLanguage).Sentence)
  refine ⟨fun a => fV a && !fD a, by fun_prop, fun a => ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← hfV_iff a]
  have hnotD : fD a = false ↔ a ∉ D.orderedQuery.encodedLanguage τ.toVocabulary := by
    rw [hfD_iff a]; cases fD a <;> simp
  rw [hnotD]
  simp only [RelStruct.cspEncodedLanguage, Ordered.Query.encodedLanguage, Ordered.queryLanguage,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwf, hn, hT⟩
    refine ⟨⟨hwf, hn, ?_⟩, ?_⟩
    · let _ : Fact (2 ≤ a.1) := ⟨hn⟩
      let _ := τ.toVocabulary.decode a
      exact Formula.realize_top.mpr trivial
    · rintro ⟨_, _, hD⟩
      have hfin : Finite (@RelStruct.ofLanguageStructure τ (Fin a.1)
        (τ.toVocabulary.decode a)).Carrier := inferInstanceAs (Finite (Fin a.1))
      exact ((hdef _ hfin).mpr hD) hT
  · rintro ⟨⟨hwf, hn, _⟩, hnot⟩
    refine ⟨hwf, hn, ?_⟩
    by_contra hnotT
    apply hnot
    have hfin : Finite (@RelStruct.ofLanguageStructure τ (Fin a.1)
      (τ.toVocabulary.decode a)).Carrier := inferInstanceAs (Finite (Fin a.1))
    exact ⟨hwf, hn, (hdef _ hfin).mp hnotT⟩

end CslibFrontier.Logics.Datalog
