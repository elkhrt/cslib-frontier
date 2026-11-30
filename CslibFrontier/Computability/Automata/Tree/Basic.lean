/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Bottom-up finite tree automata and regular tree languages

This module defines finite ranked alphabets, ranked trees, single-hole tree contexts,
bottom-up deterministic finite tree automata, and regular tree languages.

## Main definitions

* `CslibFrontier.Automata.Tree.RankedAlphabet`: a finite set of symbols with a rank (arity) map.
* `CslibFrontier.Automata.Tree.RTree`: ranked trees over a ranked alphabet.
* `CslibFrontier.Automata.Tree.Context`: single-hole contexts over a ranked alphabet, with
  substitution (`Context.subst`), composition (`Context.comp`), and iteration (`Context.iter`).
* `CslibFrontier.Automata.Tree.TreeAutomaton`: bottom-up deterministic finite tree automata,
  evaluation (`TreeAutomaton.eval`, `TreeAutomaton.evalCtx`), and accepted language
  (`TreeAutomaton.language`).
* `CslibFrontier.Automata.Tree.IsRegular`: regularity of a tree language.

## Main results

* `Context.size_subst`, `Context.countSym_subst`, `Context.countSym_iter`: additivity of node
  counts and symbol-predicate counts under context substitution and iteration.
* `TreeAutomaton.eval_subst`, `TreeAutomaton.evalCtx_comp`, `TreeAutomaton.eval_iter_eq`,
  `TreeAutomaton.eval_iterList_eq`: compositional semantics of tree automaton evaluation.
* `TreeAutomaton.eval_eq_imp_mem_language_subst_iff`: trees evaluating to the same state are
  indistinguishable in all contexts.
* `IsRegular.empty`, `IsRegular.univ`, `IsRegular.compl`, `IsRegular.inter`, `IsRegular.union`,
  `IsRegular.sdiff`: Boolean closure properties of regular tree languages.
-/

public section

universe u

namespace CslibFrontier.Automata.Tree

/-- A finite ranked alphabet: a finite type of symbols equipped with an arity (`rank`) function. -/
structure RankedAlphabet : Type (u + 1) where
  /-- The underlying type of symbols. -/
  Symbol : Type u
  [fintypeSymbol : Fintype Symbol]
  [decEqSymbol : DecidableEq Symbol]
  /-- The rank (number of children) of each symbol. -/
  rank : Symbol → ℕ

attribute [instance] RankedAlphabet.fintypeSymbol RankedAlphabet.decEqSymbol

/-- The maximal rank of any symbol in a ranked alphabet `A`, or `0` if `A` has no symbols. -/
@[expose] def RankedAlphabet.maxRank (A : RankedAlphabet.{u}) : ℕ :=
  Finset.univ.sup A.rank

/-- Every symbol's rank is at most the alphabet's maximal rank. -/
theorem RankedAlphabet.rank_le_maxRank (A : RankedAlphabet.{u}) (f : A.Symbol) :
    A.rank f ≤ A.maxRank :=
  Finset.le_sup (Finset.mem_univ f)

/-- A ranked tree over a ranked alphabet `A`. -/
inductive RTree (A : RankedAlphabet.{u}) : Type u
  /-- An internal node or leaf labeled by `f` with `A.rank f` ordered children. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) : RTree A

namespace RTree

variable {A : RankedAlphabet.{u}}

/-- The size of a ranked tree, defined as its total number of nodes. -/
@[expose] def size : RTree A → ℕ
  | .node _ children => 1 + ∑ i, (children i).size

/-- Every ranked tree has at least one node. -/
theorem size_pos (t : RTree A) : 1 ≤ t.size := by
  cases t
  simp [size]

/-- The number of nodes in a tree whose symbol satisfies a Boolean predicate `p`. -/
@[expose] def countSym (p : A.Symbol → Bool) : RTree A → ℕ
  | .node f children => (if p f then 1 else 0) + ∑ i, (children i).countSym p

/-- Counting with the constantly true predicate yields the tree size. -/
theorem countSym_true (t : RTree A) : t.countSym (fun _ => true) = t.size := by
  induction t with
  | node f children ih =>
    simp [countSym, size, ih]

/-- The number of nodes satisfying `p` is at most the total tree size. -/
theorem countSym_le_size (p : A.Symbol → Bool) (t : RTree A) :
    t.countSym p ≤ t.size := by
  induction t with
  | node f children ih =>
    simp only [countSym, size]
    have hroot : (if p f then 1 else 0) ≤ 1 := by
      cases p f <;> simp
    have hsum : ∑ i, (children i).countSym p ≤ ∑ i, (children i).size :=
      Finset.sum_le_sum fun i _ => ih i
    omega

end RTree

/-- A single-hole context over `A`: a ranked tree with a unique distinguished hole position. -/
inductive Context (A : RankedAlphabet.{u}) : Type u
  /-- The empty context consisting solely of the hole. -/
  | hole : Context A
  /-- A node labeled by `f`, with the hole occurring in child `holeIdx`. -/
  | node (f : A.Symbol) (holeIdx : Fin (A.rank f))
      (holeChild : Context A)
      (otherChildren : (i : Fin (A.rank f)) → i ≠ holeIdx → RTree A) :
      Context A

namespace Context

variable {A : RankedAlphabet.{u}}

/-- The number of non-hole nodes in a context. -/
@[expose] def size : Context A → ℕ
  | .hole => 0
  | .node f idx hc oc =>
      1 + hc.size + ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).size

/-- The number of non-hole nodes in a context whose symbol satisfies `p`. -/
@[expose] def countSym (p : A.Symbol → Bool) : Context A → ℕ
  | .hole => 0
  | .node f idx hc oc =>
      (if p f then 1 else 0) + hc.countSym p +
        ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).countSym p

/-- Substitution `c.subst t` of a tree `t` into the hole of a context `c`. -/
@[expose] def subst : Context A → RTree A → RTree A
  | .hole, t => t
  | .node f idx hc oc, t =>
      .node f (fun i => if h : i = idx then hc.subst t else oc i h)

/-- Composition `c₁.comp c₂` of two contexts, substituting `c₂` into the hole of `c₁`. -/
@[expose] def comp : Context A → Context A → Context A
  | .hole, c₂ => c₂
  | .node f idx hc oc, c₂ => .node f idx (hc.comp c₂) oc

/-- Iterated substitution `c.iter n t` applying context `c` `n` times to `t`. -/
@[expose] def iter (c : Context A) : ℕ → RTree A → RTree A
  | 0, t => t
  | n + 1, t => c.subst (c.iter n t)

/-- Sequential substitution of a list of contexts into a tree, right-to-left. -/
@[expose] def substList : List (Context A) → RTree A → RTree A
  | [], t => t
  | c :: cs, t => c.subst (substList cs t)

/-- Sequential composition of a list of contexts. -/
@[expose] def compList : List (Context A) → Context A
  | [] => .hole
  | c :: cs => c.comp (compList cs)

/-- Iterated substitution of a list of contexts, applying each context `n` times. -/
@[expose] def iterList (cs : List (Context A)) (n : ℕ) (t : RTree A) : RTree A :=
  cs.foldr (fun c acc => c.iter n acc) t

@[simp]
theorem subst_hole (t : RTree A) : (Context.hole : Context A).subst t = t := rfl

@[simp]
theorem hole_comp (c : Context A) : Context.hole.comp c = c := rfl

@[simp]
theorem comp_hole (c : Context A) : c.comp .hole = c := by
  induction c with
  | hole => rfl
  | node f idx hc oc ih => simp [comp, ih]

theorem comp_assoc (c₁ c₂ c₃ : Context A) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₁ with
  | hole => rfl
  | node f idx hc oc ih => simp [comp, ih]

/-- Substituting into a composed context equals nested substitution. -/
theorem comp_subst (c₁ c₂ : Context A) (t : RTree A) :
    (c₁.comp c₂).subst t = c₁.subst (c₂.subst t) := by
  induction c₁ with
  | hole => rfl
  | node f idx hc oc ih =>
    simp only [comp, subst]
    congr 1
    ext i
    split_ifs with h
    · exact ih
    · rfl

/-- Substituting into a composed list of contexts equals sequential substitution. -/
theorem compList_subst (cs : List (Context A)) (t : RTree A) :
    (compList cs).subst t = substList cs t := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [compList, substList, comp_subst, ih]

/-- Counting with the constantly true predicate yields the context size. -/
theorem countSym_true (c : Context A) : c.countSym (fun _ => true) = c.size := by
  induction c with
  | hole => rfl
  | node f idx hc oc ih =>
    simp only [countSym, size, ↓reduceIte, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact (oc i h).countSym_true

/-- The number of non-hole nodes satisfying `p` in a context is at most its size. -/
theorem countSym_le_size (p : A.Symbol → Bool) (c : Context A) :
    c.countSym p ≤ c.size := by
  induction c with
  | hole => exact le_rfl
  | node f idx hc oc ih =>
    simp only [countSym, size]
    have hroot : (if p f then 1 else 0) ≤ 1 := by
      cases p f <;> simp
    have hsum :
        (∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).countSym p) ≤
        ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).size := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact le_rfl
      · exact (oc i h).countSym_le_size p
    omega

/-- Symbol-predicate counts are additive under context substitution. -/
theorem countSym_subst (p : A.Symbol → Bool) (c : Context A) (t : RTree A) :
    (c.subst t).countSym p = c.countSym p + t.countSym p := by
  induction c with
  | hole => simp [subst, countSym]
  | node f idx hc oc ih =>
    simp only [subst, RTree.countSym, countSym]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    rw [← Finset.add_sum_erase
      (f := fun i => if h : i = idx then 0 else (oc i h).countSym p)
      Finset.univ (Finset.mem_univ idx)]
    simp only [↓dite_eq_left, ih]
    have hsum :
        ∑ x ∈ Finset.univ.erase idx, (if h : x = idx then hc.subst t else oc x h).countSym p =
        ∑ x ∈ Finset.univ.erase idx, if h : x = idx then 0 else (oc x h).countSym p := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ idx := (Finset.mem_erase.mp hx).1
      simp [hne]
    rw [hsum]
    omega

/-- Symbol-predicate counts are additive under context composition. -/
theorem countSym_comp (p : A.Symbol → Bool) (c₁ c₂ : Context A) :
    (c₁.comp c₂).countSym p = c₁.countSym p + c₂.countSym p := by
  induction c₁ with
  | hole => simp [comp, countSym]
  | node f idx hc oc ih =>
    simp only [comp, countSym, ih]
    omega

/-- Symbol-predicate counts scale linearly under iterated context substitution. -/
theorem countSym_iter (p : A.Symbol → Bool) (c : Context A) (n : ℕ) (t : RTree A) :
    (c.iter n t).countSym p = n * c.countSym p + t.countSym p := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter, countSym_subst, ih]
    ring

/-- Tree sizes are additive under context substitution. -/
theorem size_subst (c : Context A) (t : RTree A) :
    (c.subst t).size = c.size + t.size := by
  simpa [RTree.countSym_true, countSym_true] using countSym_subst (fun _ => true) c t

/-- Context sizes are additive under context composition. -/
theorem size_comp (c₁ c₂ : Context A) :
    (c₁.comp c₂).size = c₁.size + c₂.size := by
  simpa [countSym_true] using countSym_comp (fun _ => true) c₁ c₂

/-- Tree sizes scale linearly under iterated context substitution. -/
theorem size_iter (c : Context A) (n : ℕ) (t : RTree A) :
    (c.iter n t).size = n * c.size + t.size := by
  simpa [RTree.countSym_true, countSym_true] using countSym_iter (fun _ => true) c n t

@[simp]
theorem iter_zero (c : Context A) (t : RTree A) : c.iter 0 t = t := rfl

@[simp]
theorem iter_succ (c : Context A) (n : ℕ) (t : RTree A) :
    c.iter (n + 1) t = c.subst (c.iter n t) := rfl

theorem iter_add (c : Context A) (m n : ℕ) (t : RTree A) :
    c.iter (m + n) t = c.iter m (c.iter n t) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

/-- Iterating each context in a list once equals sequential substitution. -/
theorem iterList_one (cs : List (Context A)) (t : RTree A) :
    iterList cs 1 t = substList cs t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [iterList, List.foldr_cons, iter, substList] at ih ⊢
    rw [ih]

end Context

/-- A bottom-up deterministic finite-state tree automaton over a ranked alphabet `A`. -/
structure TreeAutomaton (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- Bottom-up transition function assigning a state to each symbol and tuple of child states. -/
  delta : (f : A.Symbol) → (Fin (A.rank f) → State) → State
  /-- The set of accepting states. -/
  accept : Finset State

attribute [instance] TreeAutomaton.fintypeState TreeAutomaton.decEqState

namespace TreeAutomaton

variable {A : RankedAlphabet.{u}}

/-- Bottom-up evaluation of a ranked tree by a tree automaton `M`. -/
@[expose] def eval (M : TreeAutomaton A) : RTree A → M.State
  | .node f children => M.delta f (fun i => M.eval (children i))

/-- Bottom-up evaluation of a context `c` given a state `q` at its hole. -/
@[expose] def evalCtx (M : TreeAutomaton A) : Context A → M.State → M.State
  | .hole, q => q
  | .node f idx hc oc, q =>
      M.delta f (fun i => if h : i = idx then M.evalCtx hc q else M.eval (oc i h))

/-- The tree language accepted by a tree automaton `M`. -/
@[expose] def language (M : TreeAutomaton A) : Set (RTree A) :=
  { t | M.eval t ∈ M.accept }

@[simp]
theorem mem_language_iff (M : TreeAutomaton A) (t : RTree A) :
    t ∈ M.language ↔ M.eval t ∈ M.accept := Iff.rfl

/-- Evaluating a substituted tree factors through context evaluation. -/
theorem eval_subst (M : TreeAutomaton A) (c : Context A) (t : RTree A) :
    M.eval (c.subst t) = M.evalCtx c (M.eval t) := by
  induction c with
  | hole => rfl
  | node f idx hc oc ih =>
    simp only [Context.subst, eval, evalCtx]
    congr 1
    ext i
    split_ifs with h
    · exact ih
    · rfl

/-- Evaluating a composed context equals composing context evaluations. -/
theorem evalCtx_comp (M : TreeAutomaton A) (c₁ c₂ : Context A) (q : M.State) :
    M.evalCtx (c₁.comp c₂) q = M.evalCtx c₁ (M.evalCtx c₂ q) := by
  induction c₁ with
  | hole => rfl
  | node f idx hc oc ih =>
    simp only [Context.comp, evalCtx]
    congr 1
    ext i
    split_ifs with h
    · exact ih
    · rfl

/-- Iterating a context that fixes the state of `t` preserves the evaluated state of `t`. -/
theorem eval_iter_eq (M : TreeAutomaton A) (c : Context A) (t : RTree A)
    (hfix : M.evalCtx c (M.eval t) = M.eval t) (n : ℕ) :
    M.eval (c.iter n t) = M.eval t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Context.iter, eval_subst, ih, hfix]

/-- Iterating a list of contexts that each fix the state of `t` preserves the state of `t`. -/
theorem eval_iterList_eq (M : TreeAutomaton A) (cs : List (Context A)) (t : RTree A)
    (hfix : ∀ c ∈ cs, M.evalCtx c (M.eval t) = M.eval t) (n : ℕ) :
    M.eval (Context.iterList cs n t) = M.eval t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Context.iterList, List.foldr_cons] at ih ⊢
    have hcs : M.eval (cs.foldr (fun c acc => c.iter n acc) t) = M.eval t :=
      ih fun c' hc' => hfix c' (List.mem_cons_of_mem c hc')
    rw [eval_iter_eq]
    · exact hcs
    · rw [hcs]
      exact hfix c List.mem_cons_self

/-- Trees evaluating to the same state are indistinguishable in all contexts. -/
theorem eval_eq_imp_mem_language_subst_iff (M : TreeAutomaton A) {t₁ t₂ : RTree A}
    (h : M.eval t₁ = M.eval t₂) (c : Context A) :
    c.subst t₁ ∈ M.language ↔ c.subst t₂ ∈ M.language := by
  simp only [mem_language_iff, eval_subst, h]

/-- The complement of a deterministic bottom-up tree automaton. -/
@[expose] def compl (M : TreeAutomaton A) : TreeAutomaton A where
  State := M.State
  delta := M.delta
  accept := M.acceptᶜ

theorem eval_compl (M : TreeAutomaton A) (t : RTree A) :
    M.compl.eval t = M.eval t := by
  induction t with
  | node f children ih =>
    simp only [eval, ih]
    rfl

/-- The complement automaton recognizes the complementary tree language. -/
theorem language_compl (M : TreeAutomaton A) : M.compl.language = M.languageᶜ := by
  ext t
  simp only [Set.mem_compl_iff, mem_language_iff, eval_compl]
  exact Finset.mem_compl

/-- Product of two tree automata with a custom accepting state set. -/
@[expose] def prod (M₁ M₂ : TreeAutomaton A) (acc : Finset (M₁.State × M₂.State)) :
    TreeAutomaton A where
  State := M₁.State × M₂.State
  delta f q := (M₁.delta f (fun i => (q i).1), M₂.delta f (fun i => (q i).2))
  accept := acc

theorem eval_prod (M₁ M₂ : TreeAutomaton A) (acc : Finset (M₁.State × M₂.State))
    (t : RTree A) :
    (M₁.prod M₂ acc).eval t = (M₁.eval t, M₂.eval t) := by
  induction t with
  | node f children ih =>
    simp only [eval, ih]
    rfl

/-- Product automaton accepting the intersection of two tree languages. -/
@[expose] def inter (M₁ M₂ : TreeAutomaton A) : TreeAutomaton A :=
  M₁.prod M₂ (M₁.accept ×ˢ M₂.accept)

/-- The intersection automaton recognizes `M₁.language ∩ M₂.language`. -/
theorem language_inter (M₁ M₂ : TreeAutomaton A) :
    (M₁.inter M₂).language = M₁.language ∩ M₂.language := by
  ext t
  simp only [inter, Set.mem_inter_iff, mem_language_iff, eval_prod]
  exact Finset.mem_product

/-- Product automaton accepting the union of two tree languages. -/
@[expose] def union (M₁ M₂ : TreeAutomaton A) : TreeAutomaton A :=
  M₁.prod M₂ (Finset.univ.filter fun p => p.1 ∈ M₁.accept ∨ p.2 ∈ M₂.accept)

/-- The union automaton recognizes `M₁.language ∪ M₂.language`. -/
theorem language_union (M₁ M₂ : TreeAutomaton A) :
    (M₁.union M₂).language = M₁.language ∪ M₂.language := by
  ext t
  simp only [union, Set.mem_union, mem_language_iff, eval_prod]
  change (M₁.eval t, M₂.eval t) ∈
      Finset.univ.filter (fun p : M₁.State × M₂.State => p.1 ∈ M₁.accept ∨ p.2 ∈ M₂.accept) ↔ _
  simp

end TreeAutomaton

/-- A tree language `L` over `A` is regular if it is recognized by some bottom-up finite
tree automaton. -/
@[expose] def IsRegular {A : RankedAlphabet.{u}} (L : Set (RTree A)) : Prop :=
  ∃ M : TreeAutomaton A, M.language = L

namespace IsRegular

variable {A : RankedAlphabet.{u}}

/-- The empty tree language is regular. -/
theorem empty : IsRegular (∅ : Set (RTree A)) := by
  refine ⟨{ State := Unit, delta := fun _ _ => (), accept := ∅ }, ?_⟩
  ext t
  simp [TreeAutomaton.language]

/-- The universal tree language is regular. -/
theorem univ : IsRegular (Set.univ : Set (RTree A)) := by
  refine ⟨{ State := Unit, delta := fun _ _ => (), accept := Finset.univ }, ?_⟩
  ext t
  simp [TreeAutomaton.language]

/-- Regular tree languages are closed under complement. -/
theorem compl {L : Set (RTree A)} (hL : IsRegular L) : IsRegular Lᶜ := by
  rcases hL with ⟨M, rfl⟩
  exact ⟨M.compl, M.language_compl⟩

/-- Regular tree languages are closed under intersection. -/
theorem inter {L₁ L₂ : Set (RTree A)} (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) :
    IsRegular (L₁ ∩ L₂) := by
  rcases h₁ with ⟨M₁, rfl⟩
  rcases h₂ with ⟨M₂, rfl⟩
  exact ⟨M₁.inter M₂, M₁.language_inter M₂⟩

/-- Regular tree languages are closed under union. -/
theorem union {L₁ L₂ : Set (RTree A)} (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) :
    IsRegular (L₁ ∪ L₂) := by
  rcases h₁ with ⟨M₁, rfl⟩
  rcases h₂ with ⟨M₂, rfl⟩
  exact ⟨M₁.union M₂, M₁.language_union M₂⟩

/-- Regular tree languages are closed under set difference. -/
theorem sdiff {L₁ L₂ : Set (RTree A)} (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) :
    IsRegular (L₁ \ L₂) :=
  h₁.inter h₂.compl

end IsRegular

end CslibFrontier.Automata.Tree
