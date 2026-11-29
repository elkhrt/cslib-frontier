/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Reductions
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.PolyTime.CSP.Boolean
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Native Polynomial-Time Solvers for Constant and Semilattice Polymorphism Classes

This module proves unconditional membership in native polynomial time
`Cslib.Complexity.P (encCSP encRel encNat)` for two fundamental classes of finite-domain
constraint languages over any finite domain `D` and finite relation alphabet `Rel`:

1. **Constant polymorphisms** (`FiniteCSPSAT.mem_P_of_const_polymorphism`): languages admitting
   a unary constant polymorphism are decided by checking exact arity and nonemptiness of every
   occurring constraint relation.
2. **Semilattice polymorphisms** (`FiniteCSPSAT.mem_P_of_semilattice`): languages admitting an
   associative, commutative, idempotent binary polymorphism (a 2-ary WNU) are decided by
   certified polynomial-time **arc consistency** (1-consistency).

All solvers run on the library's native multi-tape Turing machine model with framed CSP
encodings and binary variable indices, using `ComputableInPolyTime.foldlWith` on fixed-length
Boolean bit-table states.

## Main definitions

* `Cslib.Complexity.CSP.arcConsistencyStep`: one synchronous arc-consistency (1-consistency)
  pruning sweep on a flattened `N * q` Boolean variable-domain table.
* `Cslib.Complexity.CSP.arcConsistencyFixedPoint`: iterated `N * q`-step arc-consistency closure.
* `Cslib.Complexity.CSP.arcConsistencyDecide`: complete arc-consistency decision procedure for a
  finite-domain CSP given its relation tuple tables.

## Main results

* `Cslib.Complexity.CSP.arcConsistencyStep_length`: table-length preservation of arc-consistency
  sweeps.
* `Cslib.Complexity.CSP.arcConsistencyFixedPoint_isFixedPoint`: convergence of iterated arc
  consistency to a fixed point within `N * q` sweeps.
* `Cslib.Complexity.CSP.computableInPolyTime_arcConsistencyDecide`: native polynomial-time
  computability certificate for `arcConsistencyDecide`.
* `Cslib.Complexity.CSP.FiniteCSPSAT.mem_P_of_const_polymorphism`: native `P` membership from
  a unary constant polymorphism on any finite domain.
* `Cslib.Complexity.CSP.FiniteCSPSAT.mem_P_of_semilattice` and
  `Cslib.Complexity.CSP.FiniteCSPSAT.mem_P_of_hasSemilattice`: native `P` membership from a
  semilattice (2-ary WNU) polymorphism via certified arc consistency.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Generic fixed-point lemma for monotone Boolean bit-table iterations -/

/-- A monotone (downward) length-preserving operator `step` on Boolean tables of length `L`
reaches a fixed point within `L` iterations. -/
private theorem foldl_monotone_bitTable_fixedPoint (L : ℕ) (step : List Bool → List Bool)
    (hlen : ∀ t, t.length = L → (step t).length = L)
    (hmono : ∀ t, t.length = L → ∀ i < L, (step t).getD i false = true → t.getD i false = true)
    (init : List Bool) (hinit : init.length = L) :
    let final := (List.range L).foldl (fun t _ => step t) init
    final.length = L ∧ step final = final := by
  have hfold_eq : ∀ k : ℕ, (List.range k).foldl (fun t _ => step t) init = step^[k] init := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Function.iterate_succ_apply']
  have hlen_iter : ∀ k : ℕ, (step^[k] init).length = L := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih => rw [Function.iterate_succ_apply']; exact hlen _ ih
  have hcount_eq (l : List Bool) (hl : l.length = L) :
      l.count true = (Finset.univ.filter fun i : Fin L => l.getD i.val false = true).card := by
    have h1 : l.count true = l.countP (fun b => b == true) := by simp [List.count]
    rw [h1]
    have h2 : l = List.ofFn (fun i : Fin L => l.getD i.val false) := by
      refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi1]
    conv_lhs => rw [h2]
    rw [List.countP_ofFn]
    congr 1
  have hcount_lt_of_ne (t : List Bool) (ht : t.length = L) (hne : step t ≠ t) :
      (step t).count true < t.count true := by
    rw [hcount_eq (step t) (hlen t ht), hcount_eq t ht]
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => hne ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hmono t ht i.val i.isLt hi
    · refine List.ext_getElem ((hlen t ht).trans ht.symm) fun i hi1 hi2 => ?_
      have hiL : i < L := ht ▸ hi2
      have hiff : (step t).getD i false = true ↔ t.getD i false = true := by
        have hmem := Finset.ext_iff.mp heq ⟨i, hiL⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
      rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hiff
      cases h1 : (step t)[i] <;> cases h2 : t[i] <;> simp_all
  have hfix_from : ∀ k m, k ≤ m → step (step^[k] init) = step^[k] init →
      step (step^[m] init) = step^[m] init := by
    intro k m hkm hfix
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => simpa using hfix
    | succ d ih =>
      have hstep : step^[k + (d + 1)] init = step^[k + d] init := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      rw [hstep, ih]
  rw [hfold_eq]
  refine ⟨hlen_iter L, ?_⟩
  by_contra hnotfix
  have hne_all : ∀ k ≤ L, step (step^[k] init) ≠ step^[k] init :=
    fun k hk heq => hnotfix (hfix_from k L hk heq)
  have hdrop : ∀ k ≤ L, (step^[k] init).count true + k ≤ init.count true := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt := hcount_lt_of_ne (step^[k] init) (hlen_iter k) (hne_all k (by omega))
      rw [Function.iterate_succ_apply']
      omega
  have hfinal := hdrop L le_rfl
  have hinit_le : init.count true ≤ L := hinit ▸ List.count_le_length
  have hzero : (step^[L] init).count true = 0 := by omega
  have hall_false : ∀ i < L, (step^[L] init).getD i false = false := by
    intro i hi
    have hi' : i < (step^[L] init).length := (hlen_iter L).symm ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    by_contra hne
    have htrue : (step^[L] init)[i] = true := by cases h : (step^[L] init)[i] <;> simp_all
    have hmem : true ∈ step^[L] init := htrue ▸ List.getElem_mem hi'
    have hpos : 0 < (step^[L] init).count true := List.count_pos_iff.mpr hmem
    omega
  apply hnotfix
  refine List.ext_getElem ((hlen _ (hlen_iter L)).trans (hlen_iter L).symm) fun i hi1 hi2 => ?_
  have hiL : i < L := (hlen_iter L) ▸ hi2
  have hf2 : (step^[L] init)[i] = false := by
    have h := hall_false i hiL
    rwa [List.getD_eq_getElem _ _ hi2] at h
  have hf1 : (step (step^[L] init))[i] = false := by
    by_contra hne
    have ht1 : (step (step^[L] init))[i] = true := by
      cases h : (step (step^[L] init))[i] <;> simp_all
    have ht2 := hmono _ (hlen_iter L) i hiL (by rwa [List.getD_eq_getElem _ _ hi1])
    rw [List.getD_eq_getElem _ _ hi2, hf2] at ht2
    exact Bool.false_ne_true ht2
  exact hf1.trans hf2.symm

/-! ### Shared polynomial-time helpers for Boolean gates and flat block tables -/

private theorem cp_boolNot {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !(f x)) enc encBool :=
  (of_finite Bool.not).comp hf

private theorem cp_boolAnd {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (of_finite fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)

private theorem cp_boolOr {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool :=
  (of_finite fun p : Bool × Bool => p.1 || p.2).comp (hf.prod hg)

private theorem flatMap_range_length {α : Type*} (n m : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = m) :
    ((List.range n).flatMap f).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n), Nat.succ_mul]

private theorem flatMap_range_getD {α : Type*} (n m : ℕ) (f : ℕ → List α) (d : α)
    (hf : ∀ i < n, (f i).length = m) {i j : ℕ} (hi : i < n) (hj : j < m) :
    ((List.range n).flatMap f).getD (i * m + j) d = (f i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range n).flatMap f).length = n * m :=
      flatMap_range_length n m f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hidx : i * m + j < ((List.range n).flatMap f).length := by
        rw [hlen]
        exact (Nat.add_lt_add_left hj _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hlt)
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
      exact ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)) hlt
    · have hge : ((List.range i).flatMap f).length ≤ i * m + j := by omega
      have htot : i * m + j < (((List.range i).flatMap f) ++ f i).length := by
        rw [List.length_append, hlen, hf i (Nat.lt_succ_self i)]; omega
      rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right hge]
      have hsub : i * m + j - ((List.range i).flatMap f).length = j := by omega
      simp only [hsub]
      rw [← List.getD_eq_getElem _ _ (by rw [hf i (Nat.lt_succ_self i)]; exact hj)]

/-! ### Constant polymorphism tractability -/

/-- **Native `P` tractability from a unary constant polymorphism:** over any finite domain `D`
and finite relation alphabet `Rel`, if every nonempty relation contains `(d, …, d)`, then
`FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)`. -/
theorem FiniteCSPSAT.mem_P_of_const_polymorphism {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (d : D) (hconst : (fun _ : Fin 1 → D => d) ∈ Pol (langRelFamily arity sem) 1) :
    FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat) := by
  classical
  let nonemp : Rel → Bool := fun r => decide ((langRelation arity sem r).Nonempty)
  let dec : PL.CSP Rel ℕ → Bool := fun F =>
    PL.CSP.validArity arity F && F.all fun c => nonemp c.rel
  have hdec : ComputableInPolyTime dec (encCSP encRel encNat) encBool := by
    have hne : ComputableInPolyTime nonemp encRel encBool := of_finite nonemp
    have hall : ComputableInPolyTime (fun F : PL.CSP Rel ℕ => F.all fun c => nonemp c.rel)
        (encCSP encRel encNat) encBool := by
      refine allWithInput (encA := encConstraint encRel encNat) id' ?_
      exact hne.comp (by fun_prop)
    exact cp_boolAnd (computableInPolyTime_validArity encRel arity) hall
  refine ⟨dec, hdec, fun F => ?_⟩
  change (F.WellFormed arity ∧ F.Satisfiable sem) ↔ dec F = true
  simp only [dec, Bool.and_eq_true, PL.CSP.validArity_eq_true_iff, List.all_eq_true, nonemp,
    decide_eq_true_eq]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨σ, hσ⟩ c hc
    have hcσ := (List.all_eq_true.mp hσ) c hc
    let scopeFn : Fin (arity c.rel) → ℕ := fun i => c.scope[i.val]'(by have := hw c hc; omega)
    have hsc : List.ofFn scopeFn = c.scope :=
      List.ext_getElem (by simp [hw c hc]) fun _ _ _ => by simp [scopeFn]
    refine ⟨σ ∘ scopeFn, ?_⟩
    change sem c.rel (List.ofFn (σ ∘ scopeFn)) = true
    rw [← List.map_ofFn, hsc]
    exact hcσ
  · intro hne
    refine ⟨fun _ => d, ?_⟩
    rw [PL.CSP.eval, List.all_eq_true]
    intro c hc
    obtain ⟨a, ha⟩ := hne c hc
    have hd := (mem_Pol_langRelFamily_iff arity sem _).mp hconst c.rel (fun _ => a) (fun _ => ha)
    have hsc : c.scope.map (fun _ => d) = List.ofFn (fun _ : Fin (arity c.rel) => d) := by
      refine List.ext_getElem (by simp [hw c hc]) fun _ _ _ => by simp
    change sem c.rel (c.scope.map fun _ => d) = true
    rw [hsc]
    exact hd

/-! ### Shared polynomial-time helpers for dense unary CSP representations -/

private theorem foldl_range_const_eq_iterate {α : Type*} (step : α → α) (init : α) (k : ℕ) :
    (List.range k).foldl (fun t _ => step t) init = step^[k] init := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply']

private theorem computableInPolyTime_denseRelabel_unary {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (PL.CSP.denseRelabel (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encCSP encRel encUnary) := by
  unfold PL.CSP.denseRelabel PL.CSP.relabel Constraint.relabel
  refine mapWithInput (encA := encConstraint encRel encNat) id' ?_
  refine encConstraint_mk_polyTime (encRel := encRel) (encV := encUnary) (by fun_prop) ?_
  refine mapWithInput (encA := encNat) (by fun_prop) ?_
  exact idxOfWithInput ((computableInPolyTime_distinctVars encRel encNat).comp
    (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _)))
    (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_numVars_unary {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (PL.CSP.numVars (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) encUnary := by
  have heq : (PL.CSP.numVars (Rel := Rel) (V := ℕ)) = fun F => F.distinctVars.length :=
    funext fun F => (PL.CSP.length_distinctVars F).symm
  rw [heq]
  exact (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_distinctVars encRel encNat)

/-! ### Semilattice (2-ary WNU) tractability via certified polynomial-time arc consistency -/

/-- Helper: fold a binary operation `op` across a nonempty list of values. -/
private def slFold {α : Type*} (op : α → α → α) (a₀ : α) (l : List α) : α :=
  l.foldl op a₀

private theorem slFold_mem_of_closed {α : Type*} {op : α → α → α} {S : Set α}
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, op x y ∈ S) {a₀ : α} (ha₀ : a₀ ∈ S) {l : List α}
    (hl : ∀ x ∈ l, x ∈ S) : slFold op a₀ l ∈ S := by
  induction l generalizing a₀ with
  | nil => exact ha₀
  | cons x xs ih =>
    exact ih (hclosed a₀ ha₀ x (hl x (List.mem_cons_self ..)))
      (fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem slFold_absorb {α : Type*} {op : α → α → α}
    (hid : ∀ x, op x x = x) (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (a₀ : α) (l : List α) (x : α) (hx : x = a₀ ∨ x ∈ l) :
    op (slFold op a₀ l) x = slFold op a₀ l := by
  have hshift : ∀ (init : α) (xs : List α) (y : α),
      op (xs.foldl op init) y = xs.foldl op (op init y) := by
    intro init xs
    induction xs generalizing init with
    | nil => intro _; rfl
    | cons z zs ih =>
      intro y
      simp only [List.foldl_cons]
      rw [ih (op init z) y, hassoc, hcomm z y, ← hassoc]
  induction l generalizing a₀ with
  | nil =>
    rcases hx with rfl | h
    · exact hid x
    · exact absurd h List.not_mem_nil
  | cons z zs ih =>
    simp only [slFold, List.foldl_cons]
    rcases hx with rfl | hz
    · rw [hshift, hassoc, hcomm z x, ← hassoc, hid]
    · rcases List.mem_cons.mp hz with rfl | hzs
      · rw [hshift, hassoc, hid]
      · exact ih (op a₀ z) (Or.inr hzs)

private theorem slFold_eq_of_same_elems {α : Type*} {op : α → α → α}
    (hid : ∀ x, op x x = x) (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    {a₁ a₂ : α} {l₁ l₂ : List α}
    (h12 : a₁ = a₂ ∨ a₁ ∈ l₂) (hl12 : ∀ x ∈ l₁, x = a₂ ∨ x ∈ l₂)
    (h21 : a₂ = a₁ ∨ a₂ ∈ l₁) (hl21 : ∀ x ∈ l₂, x = a₁ ∨ x ∈ l₁) :
    slFold op a₁ l₁ = slFold op a₂ l₂ := by
  have habs : ∀ (u v : α) (lu lv : List α),
      (u = v ∨ u ∈ lv) → (∀ x ∈ lu, x = v ∨ x ∈ lv) →
      op (slFold op v lv) (slFold op u lu) = slFold op v lv := by
    intro u v lu lv huv hlu
    induction lu generalizing u with
    | nil =>
      exact slFold_absorb hid hcomm hassoc v lv u huv
    | cons x xs ih =>
      have hcons : slFold op u (x :: xs) = op (slFold op u xs) x := by
        have hshift : ∀ (init : α) (ys : List α) (y : α),
            op (ys.foldl op init) y = ys.foldl op (op init y) := by
          intro init ys
          induction ys generalizing init with
          | nil => intro _; rfl
          | cons z zs ih' =>
            intro y; simp only [List.foldl_cons]; rw [ih', hassoc, hcomm z y, ← hassoc]
        simp only [slFold, List.foldl_cons]
        rw [hshift]
      rw [hcons, ← hassoc, ih u huv (fun y hy => hlu y (List.mem_cons_of_mem x hy)),
        slFold_absorb hid hcomm hassoc v lv x (hlu x (List.mem_cons_self ..))]
  have h1 := habs a₁ a₂ l₁ l₂ h12 hl12
  have h2 := habs a₂ a₁ l₂ l₁ h21 hl21
  rw [← h2, hcomm, h1]

/-- One synchronous arc-consistency (1-consistency) sweep over `N` variables with domain size `q`,
represented as a flattened `N * q` Boolean domain table. -/
@[expose] def arcConsistencyStep {Rel : Type} (tuples : Rel → List (List ℕ)) (q : ℕ)
    (Fd : PL.CSP Rel ℕ) (N : ℕ) (dom : List Bool) : List Bool :=
  (List.range N).flatMap fun u =>
    (List.range q).map fun a =>
      dom.getD (u * q + a) false &&
      Fd.all fun c =>
        (List.range c.scope.length).all fun i =>
          !(c.scope.getD i 0 == u) ||
          (tuples c.rel).any fun t =>
            (t.getD i 0 == a) &&
            (List.range c.scope.length).all fun j =>
              dom.getD (c.scope.getD j 0 * q + t.getD j 0) false

/-- Iterated `N * q`-step arc-consistency closure starting from the full `N * q` domain table. -/
@[expose] def arcConsistencyFixedPoint {Rel : Type} (tuples : Rel → List (List ℕ)) (q : ℕ)
    (Fd : PL.CSP Rel ℕ) (N : ℕ) : List Bool :=
  (List.range (N * q)).foldl (fun dom _ => arcConsistencyStep tuples q Fd N dom)
    (List.replicate (N * q) true)

/-- Complete arc-consistency decision procedure on binary-labeled instances `F : CSP Rel ℕ`:
checks exact arity, relation nonemptiness, and nonemptiness of every surviving variable domain. -/
@[expose] def arcConsistencyDecide {Rel : Type} (arity : Rel → ℕ)
    (tuples : Rel → List (List ℕ)) (q : ℕ) (F : PL.CSP Rel ℕ) : Bool :=
  let Fd := F.denseRelabel
  let N := F.numVars
  let domStar := arcConsistencyFixedPoint tuples q Fd N
  PL.CSP.validArity arity F &&
  Fd.all (fun c => (tuples c.rel).length != 0) &&
  (List.range N).all fun u => (List.range q).any fun a => domStar.getD (u * q + a) false

/-- Every synchronous arc-consistency sweep preserves the `N * q` table length. -/
theorem arcConsistencyStep_length {Rel : Type} (tuples : Rel → List (List ℕ)) (q : ℕ)
    (Fd : PL.CSP Rel ℕ) (N : ℕ) (dom : List Bool) :
    (arcConsistencyStep tuples q Fd N dom).length = N * q :=
  flatMap_range_length N q _ fun _ _ => by simp

/-- Iterating `arcConsistencyStep` `N * q` times from the all-`true` table reaches a length-`N * q`
fixed point whenever `0 < q`. -/
theorem arcConsistencyFixedPoint_isFixedPoint {Rel : Type} (tuples : Rel → List (List ℕ))
    {q : ℕ} (hq : 0 < q) (Fd : PL.CSP Rel ℕ) (N : ℕ) :
    let domStar := arcConsistencyFixedPoint tuples q Fd N
    domStar.length = N * q ∧ arcConsistencyStep tuples q Fd N domStar = domStar := by
  refine foldl_monotone_bitTable_fixedPoint (N * q) (arcConsistencyStep tuples q Fd N)
    (fun t _ => arcConsistencyStep_length tuples q Fd N t) (fun t _ idx hidx h => ?_)
    (List.replicate (N * q) true) (List.length_replicate ..)
  have hu : idx / q < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ha : idx % q < q := Nat.mod_lt idx hq
  have hdecomp : idx / q * q + idx % q = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx q
  rw [← hdecomp] at h ⊢
  unfold arcConsistencyStep at h
  rw [flatMap_range_getD N q _ false (fun _ _ => by simp) hu ha,
    List.getD_eq_getElem _ _ (by simp [ha])] at h
  simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true] at h
  exact h.1

/-- **Polynomial-time certificate for arc consistency:** for any fixed finite relation alphabet
`Rel`, tuple table `tuples`, and domain size `q`, `arcConsistencyDecide arity tuples q` is
computable in native polynomial time. -/
theorem computableInPolyTime_arcConsistencyDecide {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (tuples : Rel → List (List ℕ)) (q : ℕ) :
    ComputableInPolyTime (arcConsistencyDecide arity tuples q)
      (encCSP encRel encNat) encBool := by
  unfold arcConsistencyDecide arcConsistencyFixedPoint
  have hFdU := computableInPolyTime_denseRelabel_unary encRel
  have hNU := computableInPolyTime_numVars_unary encRel
  have htups : ComputableInPolyTime tuples encRel (encList (encList encUnary)) :=
    of_finite tuples
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have hNq : ComputableInPolyTime (fun F : PL.CSP Rel ℕ => F.numVars * q)
      (encCSP encRel encNat) encUnary :=
    hNU.unary_mul' (const q)
  let encState := encPair (encCSP encRel encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun p : (PL.CSP Rel ℕ × ℕ) × List Bool => arcConsistencyStep tuples q p.1.1 p.1.2 p.2)
      (encPair encState encBits) encBits := by
    unfold arcConsistencyStep
    have hN_p : ComputableInPolyTime
        (fun p : (PL.CSP Rel ℕ × ℕ) × List Bool => List.range p.1.2)
        (encPair encState encBits) (encList encUnary) := by fun_prop
    refine flatMapToBitsWithInput (enc := encUnary) hN_p ?_
    let encU := encPair (encPair encState encBits) encUnary
    refine mapToBitsWithInput (enc := encUnary) (const (List.range q)) ?_
    let encA := encPair encU encUnary
    have hdomA : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ => x.1.1.2)
        encA encBits := by fun_prop
    have huA : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ => x.1.2)
        encA encUnary := by fun_prop
    have haA : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ => x.2)
        encA encUnary := ComputableInPolyTime.snd _ _
    have hbit : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
          x.1.1.2.getD (x.1.2 * q + x.2) false) encA encBool :=
      bitsGetDWithInput hdomA ((huA.unary_mul' (const q)).unary_add' haA) false
    have hFdA : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ => x.1.1.1.1)
        encA (encCSP encRel encUnary) := by fun_prop
    have hallC : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
          x.1.1.1.1.all fun c =>
            (List.range c.scope.length).all fun i =>
              !(c.scope.getD i 0 == x.1.2) ||
              (tuples c.rel).any fun t =>
                (t.getD i 0 == x.2) &&
                (List.range c.scope.length).all fun j =>
                  x.1.1.2.getD (c.scope.getD j 0 * q + t.getD j 0) false)
        encA encBool := by
      refine allWithInput (encA := encConstraint encRel encUnary) hFdA ?_
      let encC := encPair encA (encConstraint encRel encUnary)
      have hrLen : ComputableInPolyTime
          (fun y : _ × Constraint Rel ℕ => List.range y.2.scope.length)
          encC (encList encUnary) := by fun_prop
      refine allWithInput (encA := encUnary) hrLen ?_
      let encI := encPair encC encUnary
      have hscI : ComputableInPolyTime
          (fun z : _ × ℕ => z.1.2.scope) encI (encList encUnary) := by fun_prop
      have hci : ComputableInPolyTime
          (fun z : (((((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ) × Constraint Rel ℕ) × ℕ =>
            !(z.1.2.scope.getD z.2 0 == z.1.1.1.2)) encI encBool := by
        have hget := listGetDWithInput (encA := encUnary) (fallback := 0) hscI
          (ComputableInPolyTime.snd _ _)
        have huI : ComputableInPolyTime (fun z : _ => z.1.1.1.2) encI encUnary := by fun_prop
        exact cp_boolNot (ComputableInPolyTime.beq hget huI)
      have hanyT : ComputableInPolyTime
          (fun z : (((((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ) × Constraint Rel ℕ) × ℕ =>
            (tuples z.1.2.rel).any fun t =>
              (t.getD z.2 0 == z.1.1.2) &&
              (List.range z.1.2.scope.length).all fun j =>
                z.1.1.1.1.2.getD (z.1.2.scope.getD j 0 * q + t.getD j 0) false)
          encI encBool := by
        have htl : ComputableInPolyTime (fun z : _ => tuples z.1.2.rel)
            encI (encList (encList encUnary)) := htups.comp (by fun_prop)
        refine anyWithInput (encA := encList encUnary) htl ?_
        let encT := encPair encI (encList encUnary)
        have hiT : ComputableInPolyTime (fun w : _ × List ℕ => w.1.2) encT encUnary := by
          fun_prop
        have haT : ComputableInPolyTime (fun w : _ × List ℕ => w.1.1.1.2) encT encUnary := by
          fun_prop
        have hti : ComputableInPolyTime
            (fun w : _ × List ℕ => w.2.getD w.1.2 0 == w.1.1.1.2) encT encBool := by
          have hget := listGetDWithInput (encA := encUnary) (fallback := 0)
            (ComputableInPolyTime.snd _ _) hiT
          exact ComputableInPolyTime.beq hget haT
        have hrLenT : ComputableInPolyTime
            (fun w : _ × List ℕ => List.range w.1.1.2.scope.length)
            encT (encList encUnary) := by fun_prop
        have hallJ : ComputableInPolyTime
            (fun w : ((((((PL.CSP Rel ℕ × ℕ) × List Bool) × ℕ) × ℕ) × Constraint Rel ℕ) × ℕ) ×
                List ℕ =>
              (List.range w.1.1.2.scope.length).all fun j =>
                w.1.1.1.1.1.2.getD (w.1.1.2.scope.getD j 0 * q + w.2.getD j 0) false)
            encT encBool := by
          refine allWithInput (encA := encUnary) hrLenT ?_
          let encJ := encPair encT encUnary
          have hdomJ : ComputableInPolyTime (fun x : _ => x.1.1.1.1.1.1.2)
              encJ encBits := by fun_prop
          have hscJ := listGetDWithInput (encA := encUnary) (fallback := 0)
            (by fun_prop : ComputableInPolyTime (fun x : _ => x.1.1.1.2.scope) encJ
              (encList encUnary))
            (ComputableInPolyTime.snd _ _)
          have htJ := listGetDWithInput (encA := encUnary) (fallback := 0)
            (by fun_prop : ComputableInPolyTime (fun x : _ => x.1.2) encJ (encList encUnary))
            (ComputableInPolyTime.snd _ _)
          have hidx : ComputableInPolyTime
              (fun x : _ => x.1.1.1.2.scope.getD x.2 0 * q + x.1.2.getD x.2 0)
              encJ encUnary :=
            (hscJ.unary_mul' (const q)).unary_add' htJ
          exact bitsGetDWithInput hdomJ hidx false
        exact cp_boolAnd hti hallJ
      exact cp_boolOr hci hanyT
    exact cp_boolAnd hbit hallC
  have hN_pb : PolyBounded (fun F : PL.CSP Rel ℕ => (encCSP encRel encNat F).length)
      (fun F => F.numVars) := by
    simpa only [encUnary_apply, List.length_replicate] using hNU.polyBounded_length
  have hdomStar : ComputableInPolyTime
      (fun F : PL.CSP Rel ℕ =>
        (List.range (F.numVars * q)).foldl
          (fun dom _ => arcConsistencyStep tuples q F.denseRelabel F.numVars dom)
          (List.replicate (F.numVars * q) true))
      (encCSP encRel encNat) encBits := by
    refine foldlWith (encP := encState) (encA := encUnary) (encL := encList encUnary)
      (encB := encBits)
      (par := fun F : PL.CSP Rel ℕ => (F.denseRelabel, F.numVars))
      (list := fun F : PL.CSP Rel ℕ => List.range (F.numVars * q))
      (init := fun F : PL.CSP Rel ℕ => List.replicate (F.numVars * q) true)
      (step := fun par dom _ => arcConsistencyStep tuples q par.1 par.2 dom)
      (hFdU.prod hNU) (hrange.comp hNq) ((bitsReplicate true).comp hNq)
      (hstep.comp (by fun_prop))
      (B := fun F : PL.CSP Rel ℕ => F.numVars * q)
      (hN_pb.mul (PolyBounded.const q)) fun F i _ => ?_
    have hlen_fold : ∀ l : List ℕ, ∀ init : List Bool, init.length = F.numVars * q →
        (l.foldl (fun dom _ => arcConsistencyStep tuples q F.denseRelabel F.numVars dom)
          init).length = F.numVars * q := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons _ tl ih => intro init _; exact ih _ (arcConsistencyStep_length tuples q _ _ _)
    simp only [encBits_apply]
    exact (hlen_fold _ _ (List.length_replicate ..)).le
  have hnonemp : ComputableInPolyTime
      (fun F : PL.CSP Rel ℕ => F.denseRelabel.all fun c => (tuples c.rel).length != 0)
      (encCSP encRel encNat) encBool := by
    refine allWithInput (encA := encConstraint encRel encUnary) hFdU ?_
    have hlenT : ComputableInPolyTime
        (fun p : PL.CSP Rel ℕ × Constraint Rel ℕ => (tuples p.2.rel).length)
        (encPair (encCSP encRel encNat) (encConstraint encRel encUnary)) encUnary :=
      (ComputableInPolyTime.length_list (encList encUnary)).comp (htups.comp (by fun_prop))
    exact cp_boolNot (ComputableInPolyTime.beq hlenT (const 0))
  have hcheck : ComputableInPolyTime
      (fun F : PL.CSP Rel ℕ =>
        (List.range F.numVars).all fun u =>
          (List.range q).any fun a =>
            ((List.range (F.numVars * q)).foldl
              (fun dom _ => arcConsistencyStep tuples q F.denseRelabel F.numVars dom)
              (List.replicate (F.numVars * q) true)).getD (u * q + a) false)
      (encCSP encRel encNat) encBool := by
    refine allWithInput (encA := encUnary) (hrange.comp hNU) ?_
    refine anyWithInput (encA := encUnary) (const (List.range q)) ?_
    have hFproj : ComputableInPolyTime (fun w : (PL.CSP Rel ℕ × ℕ) × ℕ => w.1.1)
        (encPair (encPair (encCSP encRel encNat) encUnary) encUnary) (encCSP encRel encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hidx : ComputableInPolyTime
        (fun w : (PL.CSP Rel ℕ × ℕ) × ℕ => w.1.2 * q + w.2)
        (encPair (encPair (encCSP encRel encNat) encUnary) encUnary) encUnary := by fun_prop
    exact bitsGetDWithInput (hdomStar.comp hFproj) hidx false
  exact cp_boolAnd
    (cp_boolAnd (computableInPolyTime_validArity encRel arity) hnonemp) hcheck

/-- **Native `P` tractability from a semilattice (2-ary WNU) polymorphism:** over any finite
domain `D` and finite relation alphabet `Rel`, if `Pol(Γ)` contains a semilattice operation,
then certified arc consistency decides `FiniteCSPSAT arity sem` in native polynomial time. -/
theorem FiniteCSPSAT.mem_P_of_semilattice {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {f : (Fin 2 → D) → D} (hfPol : f ∈ Pol (langRelFamily arity sem) 2)
    (hfSemi : IsSemilattice f) :
    FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat) := by
  classical
  by_cases hneD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let q := Fintype.card D
    have hq : 0 < q := Fintype.card_pos
    let e : D ≃ Fin q := Fintype.equivFin D
    let semFin : Rel → List (Fin q) → Bool := fun r l => sem r (l.map e.symm)
    let op : Fin q → Fin q → Fin q := fun x y => e (f ![e.symm x, e.symm y])
    have hop_id : ∀ x : Fin q, op x x = x := fun x => by
      have hconst : (![e.symm x, e.symm x] : Fin 2 → D) = fun _ => e.symm x := by
        funext i; fin_cases i <;> rfl
      dsimp only [op]
      rw [hconst, hfSemi.1 (e.symm x), Equiv.apply_symm_apply]
    have hop_comm : ∀ x y : Fin q, op x y = op y x := fun x y => by
      simp [op, hfSemi.2.1]
    have hop_assoc : ∀ x y z : Fin q, op (op x y) z = op x (op y z) := fun x y z => by
      simp [op, hfSemi.2.2]
    have hop_pol (r : Rel) (t₁ t₂ : Fin (arity r) → Fin q)
        (h₁ : semFin r (List.ofFn t₁) = true) (h₂ : semFin r (List.ofFn t₂) = true) :
        semFin r (List.ofFn fun i => op (t₁ i) (t₂ i)) = true := by
      have hpol_r := (mem_Pol_langRelFamily_iff arity sem f).mp hfPol r
      have ht₁ : (e.symm ∘ t₁) ∈ langRelation arity sem r := by
        change sem r (List.ofFn (e.symm ∘ t₁)) = true
        rw [← List.map_ofFn]
        exact h₁
      have ht₂ : (e.symm ∘ t₂) ∈ langRelation arity sem r := by
        change sem r (List.ofFn (e.symm ∘ t₂)) = true
        rw [← List.map_ofFn]
        exact h₂
      have hres := hpol_r ![e.symm ∘ t₁, e.symm ∘ t₂] (fun j => by fin_cases j <;> assumption)
      change sem r ((List.ofFn fun i => op (t₁ i) (t₂ i)).map e.symm) = true
      rw [List.map_ofFn]
      have heq : (e.symm ∘ fun i => op (t₁ i) (t₂ i)) =
          fun i => f (fun j => (![e.symm ∘ t₁, e.symm ∘ t₂] : Fin 2 → Fin (arity r) → D) j i) := by
        funext i
        simp only [Function.comp_apply, op, Equiv.symm_apply_apply]
        congr 1; funext j; fin_cases j <;> rfl
      rw [heq]
      exact hres
    -- Fixed finite list of satisfying tuples for each symbol `r : Rel`.
    let tuples : Rel → List (List ℕ) := fun r =>
      ((Finset.univ : Finset (Fin (arity r) → Fin q)).filter
        fun t => semFin r (List.ofFn t) = true).toList.map
        fun t => List.ofFn fun i => (t i).val
    have hmem_tuples (r : Rel) (l : List ℕ) :
        l ∈ tuples r ↔ ∃ t : Fin (arity r) → Fin q,
          semFin r (List.ofFn t) = true ∧ l = List.ofFn fun i => (t i).val := by
      simp only [tuples, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨t, ht, hl⟩ => ⟨t, ht, hl.symm⟩, fun ⟨t, ht, hl⟩ => ⟨t, ht, hl.symm⟩⟩
    -- Arc consistency decision procedure on raw `F : CSP Rel ℕ`.
    have hpoly : ComputableInPolyTime (arcConsistencyDecide arity tuples q)
        (encCSP encRel encNat) encBool :=
      computableInPolyTime_arcConsistencyDecide encRel arity tuples q
    -- Soundness and completeness of `arcConsistencyDecide`.
    refine ⟨arcConsistencyDecide arity tuples q, hpoly, fun F => ?_⟩
    change (F.WellFormed arity ∧ F.Satisfiable sem) ↔ arcConsistencyDecide arity tuples q F = true
    let Fd := F.denseRelabel
    let N := F.numVars
    let domStar := arcConsistencyFixedPoint tuples q Fd N
    have hget_step (t : List Bool) (u : ℕ) (hu : u < N) (a : Fin q) :
        (arcConsistencyStep tuples q Fd N t).getD (u * q + a.val) false = true ↔
        t.getD (u * q + a.val) false = true ∧
        ∀ c ∈ Fd, ∀ i : ℕ, i < c.scope.length → c.scope[i]? = some u →
          ∃ r_t : Fin (arity c.rel) → Fin q,
            semFin c.rel (List.ofFn r_t) = true ∧
            (List.ofFn fun k => (r_t k).val).getD i 0 = a.val ∧
            ∀ j : ℕ, j < c.scope.length →
              t.getD (c.scope.getD j 0 * q + (List.ofFn fun k => (r_t k).val).getD j 0) false =
                true := by
      unfold arcConsistencyStep
      rw [flatMap_range_getD N q _ false (fun _ _ => by simp) hu a.isLt,
        List.getD_eq_getElem _ _ (by simp [a.isLt])]
      simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true,
        List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        List.any_eq_true, beq_iff_eq]
      refine and_congr_right fun _ => forall₂_congr fun c _ => forall₂_congr fun i hi => ?_
      have hget_i : c.scope.getD i 0 = u ↔ c.scope[i]? = some u := by
        rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi, Option.some.injEq]
      rw [← hget_i, or_iff_not_imp_left, not_ne_iff]
      refine imp_congr_right fun _ => ?_
      constructor
      · rintro ⟨l, hl, hli, hlj⟩
        obtain ⟨r_t, hrt, rfl⟩ := (hmem_tuples c.rel l).mp hl
        exact ⟨r_t, hrt, hli, hlj⟩
      · rintro ⟨r_t, hrt, hli, hlj⟩
        exact ⟨List.ofFn fun k => (r_t k).val, (hmem_tuples c.rel _).mpr ⟨r_t, hrt, rfl⟩, hli, hlj⟩
    obtain ⟨hstar_len, hstar_fix⟩ := arcConsistencyFixedPoint_isFixedPoint tuples hq Fd N
    have hfold_eq :
        domStar = (arcConsistencyStep tuples q Fd N)^[N * q] (List.replicate (N * q) true) :=
      foldl_range_const_eq_iterate _ _ _
    simp only [arcConsistencyDecide, Bool.and_eq_true, PL.CSP.validArity_eq_true_iff,
      List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne, ne_eq,
      List.length_eq_zero_iff]
    constructor
    · -- Soundness: a satisfying assignment `σ` stays in `dom` at every iteration.
      rintro ⟨hw, hsat⟩
      have hsat_d : Fd.Satisfiable sem := (satisfiable_denseRelabel_iff sem F).mpr hsat
      obtain ⟨σ, hσ⟩ := hsat_d
      have hFd_w : Fd.WellFormed arity := (wellFormed_denseRelabel_iff arity F).mpr hw
      have hσFin (c : Constraint Rel ℕ) (hc : c ∈ Fd) :
          semFin c.rel (List.ofFn fun i : Fin (arity c.rel) =>
            e (σ (c.scope[i.val]'(by have := hFd_w c hc; omega)))) = true := by
        have hlen := hFd_w c hc
        have hcσ := (List.all_eq_true.mp hσ) c hc
        change sem c.rel ((List.ofFn fun i : Fin (arity c.rel) =>
          e (σ (c.scope[i.val]'(by omega)))).map e.symm) = true
        rw [List.map_ofFn]
        have hsc : List.ofFn (e.symm ∘ fun i : Fin (arity c.rel) =>
            e (σ (c.scope[i.val]'(by omega)))) = c.scope.map σ := by
          refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp
        rw [hsc]
        exact hcσ
      have hkeep : ∀ k : ℕ, ∀ u < N,
          ((arcConsistencyStep tuples q Fd N)^[k] (List.replicate (N * q) true)).getD
            (u * q + (e (σ u)).val) false = true := by
        intro k
        induction k with
        | zero =>
          intro u hu
          have hidx : u * q + (e (σ u)).val < N * q :=
            (Nat.add_lt_add_left (e (σ u)).isLt _).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hu)
          rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ (by simp [hidx])]
          simp
        | succ k ih =>
          intro u hu
          rw [Function.iterate_succ_apply', hget_step _ u hu (e (σ u))]
          refine ⟨ih u hu, fun c hc i hi hiu => ?_⟩
          have hlen := hFd_w c hc
          let r_t : Fin (arity c.rel) → Fin q :=
            fun j => e (σ (c.scope[j.val]'(by omega)))
          have hci : c.scope[i]'hi = u := by
            rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hiu
            exact hiu
          refine ⟨r_t, hσFin c hc, ?_, fun j hj => ?_⟩
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn, ← hlen]; exact hi)]
            simp [r_t, hci]
          · have hv_lt : c.scope[j]'hj < N := by
              have hmem : c.scope[j]'hj ∈ Fd.vars.toFinset :=
                List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hj⟩)
              rw [PL.CSP.vars_denseRelabel_toFinset] at hmem
              exact Finset.mem_range.mp hmem
            have hsc_j : c.scope.getD j 0 = c.scope[j]'hj := List.getD_eq_getElem c.scope 0 hj
            have hof_j : (List.ofFn fun k => (r_t k).val).getD j 0 =
                (r_t ⟨j, by omega⟩).val := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn, ← hlen]; exact hj),
                List.getElem_ofFn]
            rw [hsc_j, hof_j]
            simpa [r_t] using ih (c.scope[j]'hj) hv_lt
      refine ⟨⟨hw, fun c hc hnil => ?_⟩, fun u hu => ⟨(e (σ u)).val, (e (σ u)).isLt, ?_⟩⟩
      · have hmem : (List.ofFn fun i : Fin (arity c.rel) =>
            (e (σ (c.scope[i.val]'(by have := hFd_w c hc; omega)))).val) ∈ tuples c.rel :=
          (hmem_tuples c.rel _).mpr ⟨_, hσFin c hc, rfl⟩
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      · change domStar.getD (u * q + (e (σ u)).val) false = true
        rw [hfold_eq]
        exact hkeep (N * q) u hu
    · -- Completeness: every domain `S_u` at `domStar` is nonempty and closed under `op`;
      -- assigning each `u` to the semilattice minimum of `S_u` satisfies `Fd`.
      rintro ⟨⟨hw, hnonemp⟩, hallNonemp⟩
      have hFd_w : Fd.WellFormed arity := (wellFormed_denseRelabel_iff arity F).mpr hw
      have hFd_vars : ∀ c ∈ Fd, ∀ v ∈ c.scope, v < N := fun c hc v hv => by
        have hmem : v ∈ Fd.vars.toFinset :=
          List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
        rw [PL.CSP.vars_denseRelabel_toFinset] at hmem
        exact Finset.mem_range.mp hmem
      -- Define `S u = {a : Fin q | domStar[u * q + a] = true}` and its semilattice minimum.
      let S (u : ℕ) : List (Fin q) :=
        (Finset.univ.filter fun a : Fin q => domStar.getD (u * q + a.val) false = true).toList
      have hmemS (u : ℕ) (a : Fin q) :
          a ∈ S u ↔ domStar.getD (u * q + a.val) false = true := by
        simp [S]
      have hSne (u : ℕ) (hu : u < N) : ∃ a : Fin q, a ∈ S u := by
        obtain ⟨a, haq, ha⟩ := hallNonemp u hu
        exact ⟨⟨a, haq⟩, (hmemS u ⟨a, haq⟩).mpr ha⟩
      let a₀ : Fin q := ⟨0, hq⟩
      let headS (u : ℕ) : Fin q := (S u).headD a₀
      have hheadS_mem (u : ℕ) (hu : u < N) : headS u ∈ S u := by
        cases hS : S u with
        | nil =>
          obtain ⟨x, hx⟩ := hSne u hu
          rw [hS] at hx
          exact absurd hx List.not_mem_nil
        | cons x xs =>
          simp [headS, hS]
      let minS (u : ℕ) : Fin q := slFold op (headS u) (S u)
      refine ⟨hw, (satisfiable_denseRelabel_iff sem F).mp ?_⟩
      refine ⟨fun u => e.symm (minS u), ?_⟩
      rw [PL.CSP.eval, List.all_eq_true]
      intro c hc
      have hlen := hFd_w c hc
      by_cases har0 : arity c.rel = 0
      · -- Nullary constraint: `tuples c.rel ≠ []` directly witnesses `sem c.rel [] = true`.
        have hne_t : tuples c.rel ≠ [] := hnonemp c hc
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne_t
        obtain ⟨t, ht, _⟩ := (hmem_tuples c.rel l).mp hl
        have hsc0 : c.scope = [] := List.eq_nil_of_length_eq_zero (hlen.trans har0)
        have hof0 : List.ofFn t = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [har0]
        rw [hof0] at ht
        simpa [Constraint.eval, hsc0, semFin] using ht
      · -- Positive-arity constraint: combine arc-consistency witness tuples via `op`.
        have har_pos : 0 < arity c.rel := Nat.pos_of_ne_zero har0
        let scVar (i : Fin (arity c.rel)) : ℕ := c.scope[i.val]'(by omega)
        have hscVar_lt (i : Fin (arity c.rel)) : scVar i < N :=
          hFd_vars c hc _ (List.getElem_mem (by omega))
        have hwit (i : Fin (arity c.rel)) (a : Fin q) (ha : a ∈ S (scVar i)) :
            ∃ t : Fin (arity c.rel) → Fin q,
              semFin c.rel (List.ofFn t) = true ∧ t i = a ∧
              ∀ j : Fin (arity c.rel), t j ∈ S (scVar j) := by
          have hi_sc : i.val < c.scope.length := by omega
          have hdom_a : (arcConsistencyStep tuples q Fd N domStar).getD
              (scVar i * q + a.val) false = true := by
            rw [hstar_fix]
            exact (hmemS _ a).mp ha
          have hstep_a := (hget_step domStar _ (hscVar_lt i) a).mp hdom_a
          obtain ⟨t, ht, hti, htj⟩ :=
            hstep_a.2 c hc i.val hi_sc (List.getElem?_eq_getElem hi_sc)
          refine ⟨t, ht, ?_, fun j => ?_⟩
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt)] at hti
            simp only [List.getElem_ofFn] at hti
            exact Fin.ext hti
          · have hj_sc : j.val < c.scope.length := by omega
            have h := htj j.val hj_sc
            have hsc_j : c.scope.getD j.val 0 = scVar j := List.getD_eq_getElem c.scope 0 hj_sc
            have hof_j : (List.ofFn fun k => (t k).val).getD j.val 0 = (t j).val := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
                List.getElem_ofFn]
            rw [hsc_j, hof_j] at h
            exact (hmemS (scVar j) (t j)).mpr h
        let i0 : Fin (arity c.rel) := ⟨0, har_pos⟩
        let t0 : Fin (arity c.rel) → Fin q :=
          (hwit i0 (headS (scVar i0)) (hheadS_mem _ (hscVar_lt i0))).choose
        have ht0_spec := (hwit i0 (headS (scVar i0)) (hheadS_mem _ (hscVar_lt i0))).choose_spec
        let pairs : List (Fin (arity c.rel) × Fin q) :=
          (List.finRange (arity c.rel)).flatMap fun i => (S (scVar i)).map fun a => (i, a)
        let getTup (p : Fin (arity c.rel) × Fin q) : Fin (arity c.rel) → Fin q :=
          if h : p.2 ∈ S (scVar p.1) then (hwit p.1 p.2 h).choose else t0
        have hgetTup_sat (p : Fin (arity c.rel) × Fin q) :
            semFin c.rel (List.ofFn (getTup p)) = true := by
          dsimp only [getTup]
          split_ifs with h
          · exact (hwit p.1 p.2 h).choose_spec.1
          · exact ht0_spec.1
        have hgetTup_mem (p : Fin (arity c.rel) × Fin q) (j : Fin (arity c.rel)) :
            getTup p j ∈ S (scVar j) := by
          dsimp only [getTup]
          split_ifs with h
          · exact (hwit p.1 p.2 h).choose_spec.2.2 j
          · exact ht0_spec.2.2 j
        have hgetTup_eq (i : Fin (arity c.rel)) (a : Fin q) (ha : a ∈ S (scVar i)) :
            getTup (i, a) i = a := by
          dsimp only [getTup]
          rw [dite_eq_left ha]
          exact (hwit i a ha).choose_spec.2.1
        let tupOp (t₁ t₂ : Fin (arity c.rel) → Fin q) : Fin (arity c.rel) → Fin q :=
          fun j => op (t₁ j) (t₂ j)
        let tStar : Fin (arity c.rel) → Fin q := slFold tupOp t0 (pairs.map getTup)
        have htStar_sat : semFin c.rel (List.ofFn tStar) = true :=
          slFold_mem_of_closed (S := {t | semFin c.rel (List.ofFn t) = true})
            (fun t₁ h₁ t₂ h₂ => hop_pol c.rel t₁ t₂ h₁ h₂) ht0_spec.1
            (fun t ht => by
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
              exact hgetTup_sat p)
        have htStar_coord (j : Fin (arity c.rel)) : tStar j = minS (scVar j) := by
          have hcoord_fold : ∀ (init : Fin (arity c.rel) → Fin q)
              (ls : List (Fin (arity c.rel) → Fin q)),
              (slFold tupOp init ls) j = slFold op (init j) (ls.map fun t => t j) := by
            intro init ls
            induction ls generalizing init with
            | nil => rfl
            | cons x xs ih => exact ih (tupOp init x)
          rw [show tStar j = slFold op (t0 j) ((pairs.map getTup).map fun t => t j) from
            hcoord_fold _ _]
          refine slFold_eq_of_same_elems hop_id hop_comm hop_assoc ?_ ?_ ?_ ?_
          · exact Or.inr (ht0_spec.2.2 j)
          · intro x hx
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
            exact Or.inr (hgetTup_mem p j)
          · refine Or.inr ?_
            have hHead := hheadS_mem _ (hscVar_lt j)
            have hpMem : (j, headS (scVar j)) ∈ pairs :=
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨_, hHead, rfl⟩⟩
            exact List.mem_map.mpr ⟨getTup (j, headS (scVar j)),
              List.mem_map.mpr ⟨_, hpMem, rfl⟩, hgetTup_eq j _ hHead⟩
          · intro x hx
            refine Or.inr ?_
            have hpMem : (j, x) ∈ pairs :=
              List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨_, hx, rfl⟩⟩
            exact List.mem_map.mpr ⟨getTup (j, x),
              List.mem_map.mpr ⟨_, hpMem, rfl⟩, hgetTup_eq j x hx⟩
        have hsc : c.scope.map (fun u => e.symm (minS u)) = (List.ofFn tStar).map e.symm := by
          rw [List.map_ofFn]
          refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
          rw [List.length_map] at hi1
          simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
          exact congrArg e.symm (htStar_coord ⟨i, by omega⟩).symm
        change sem c.rel (c.scope.map fun u => e.symm (minS u)) = true
        rw [hsc]
        exact htStar_sat
  · -- Empty domain `D`: `FiniteCSPSAT = ∅ ∈ P`.
    refine ⟨fun _ => false, const false, fun F => ?_⟩
    simp only [FiniteCSPSAT, Set.mem_ofPred_eq, Bool.false_eq_true, iff_false, not_and]
    rintro _ ⟨σ, _⟩
    exact hneD ⟨σ 0⟩

/-- Clone-level corollary: if `PolClone (langRelFamily arity sem)` contains a semilattice
polymorphism, then `FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)`. -/
theorem FiniteCSPSAT.mem_P_of_hasSemilattice {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (h : (PolClone (langRelFamily arity sem)).HasSemilattice) :
    FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat) := by
  obtain ⟨_, hfPol, hfSemi⟩ := h
  exact FiniteCSPSAT.mem_P_of_semilattice encRel arity sem hfPol hfSemi

end Cslib.Complexity.CSP
