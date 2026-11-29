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
# Native Polynomial-Time 3-Consistency Solver for Majority Polymorphisms

This module proves unconditional membership in native polynomial time
`Cslib.Complexity.P (encCSP encRel encNat)` for every finite-domain constraint language
`(arity, sem)` over any finite domain `D` and finite relation alphabet `Rel` that admits a ternary
majority polymorphism (equivalently, a 3-ary near-unanimity operation).

The solver constructs a flat `N * (N * (q * q))` Boolean table of allowed value pairs across the `N`
variables of the densely relabeled instance (`q = |D|`), initializes it with diagonal identity and
all binary projections of the instance constraints, and iterates synchronous 3-consistency
(path-consistency) sweeps `N * (N * (q * q))` times using `ComputableInPolyTime.foldlWith`.
Completeness is proved by combining majority-closure preservation of the binary table, the
majority 3-consistency extension theorem (`IsMajority.exists_common_extension`), and the
Baker–Pixley theorem (`IsMajority.bakerPixley`).

## Main definitions

* `Cslib.Complexity.CSP.pairTableIndex`: flat index into an `N × N × q × q` binary consistency
  table.
* `Cslib.Complexity.CSP.pathConsistencyInit`: initial binary projection table enforcing diagonal
  identity and binary projections of every constraint.
* `Cslib.Complexity.CSP.pathConsistencyStep`: one synchronous 3-consistency (path-consistency)
  pruning sweep on the binary table.
* `Cslib.Complexity.CSP.pathConsistencyFixedPoint`: iterated `N * (N * (q * q))`-step
  3-consistency closure.
* `Cslib.Complexity.CSP.pathConsistencyDecide`: complete 3-consistency decision procedure for a
  finite-domain CSP given its relation tuple tables.

## Main results

* `Cslib.Complexity.CSP.pathConsistencyInit_length`,
  `Cslib.Complexity.CSP.pathConsistencyStep_length`: table-length invariants.
* `Cslib.Complexity.CSP.pathConsistencyFixedPoint_isFixedPoint`: convergence of iterated
  3-consistency to a fixed point within `N * (N * (q * q))` sweeps.
* `Cslib.Complexity.CSP.computableInPolyTime_pathConsistencyDecide`: native polynomial-time
  computability certificate for `pathConsistencyDecide`.
* `Cslib.Complexity.CSP.FiniteCSPSAT.mem_P_of_majority`,
  `Cslib.Complexity.CSP.FiniteCSPSAT.mem_P_of_hasMajority`, and
  `Cslib.Complexity.CSP.FiniteCSPSAT.mem_P_of_nearUnanimity_three`: native `P` membership from a
  ternary majority (3-ary near-unanimity) polymorphism on any finite domain.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Private fixed-point, flat-table, and Boolean-gate helpers -/

private theorem foldl_range_const_eq_iterate {α : Type*} (step : α → α) (init : α) (k : ℕ) :
    (List.range k).foldl (fun t _ => step t) init = step^[k] init := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply']

private theorem foldl_monotone_bitTable_fixedPoint (L : ℕ) (step : List Bool → List Bool)
    (hlen : ∀ t, t.length = L → (step t).length = L)
    (hmono : ∀ t, t.length = L → ∀ i < L, (step t).getD i false = true → t.getD i false = true)
    (init : List Bool) (hinit : init.length = L) :
    let final := (List.range L).foldl (fun t _ => step t) init
    final.length = L ∧ step final = final := by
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
  rw [foldl_range_const_eq_iterate]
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

/-! ### 3-Consistency (path-consistency) binary table and polytime certificate -/

/-- Flat index `u * (N * (q * q)) + (v * (q * q) + (a * q + b))` into the `N * (N * (q * q))`
binary constraint table. -/
@[expose] def pairTableIndex (N q u v a b : ℕ) : ℕ :=
  u * (N * (q * q)) + (v * (q * q) + (a * q + b))

/-- Initial binary projection table of length `N * (N * (q * q))` for a dense CSP instance `Fd`. -/
@[expose] def pathConsistencyInit {Rel : Type} (tuples : Rel → List (List ℕ)) (q : ℕ)
    (Fd : PL.CSP Rel ℕ) (N : ℕ) : List Bool :=
  (List.range N).flatMap fun u =>
    (List.range N).flatMap fun v =>
      (List.range q).flatMap fun a =>
        (List.range q).map fun b =>
          (!(u == v) || (a == b)) &&
          Fd.all fun c =>
            (List.range c.scope.length).all fun i =>
              (List.range c.scope.length).all fun j =>
                !((c.scope.getD i 0 == u) && (c.scope.getD j 0 == v)) ||
                (tuples c.rel).any fun t => (t.getD i 0 == a) && (t.getD j 0 == b)

/-- One synchronous 3-consistency (path-consistency) sweep on a binary table of length
`N * (N * (q * q))`. -/
@[expose] def pathConsistencyStep (q N : ℕ) (T : List Bool) : List Bool :=
  (List.range N).flatMap fun u =>
    (List.range N).flatMap fun v =>
      (List.range q).flatMap fun a =>
        (List.range q).map fun b =>
          T.getD (pairTableIndex N q u v a b) false &&
          (List.range N).all fun w =>
            (List.range q).any fun c =>
              T.getD (pairTableIndex N q u w a c) false &&
              T.getD (pairTableIndex N q w v c b) false

/-- Iterated `N * (N * (q * q))`-step 3-consistency closure starting from `pathConsistencyInit`. -/
@[expose] def pathConsistencyFixedPoint {Rel : Type} (tuples : Rel → List (List ℕ)) (q : ℕ)
    (Fd : PL.CSP Rel ℕ) (N : ℕ) : List Bool :=
  (List.range (N * (N * (q * q)))).foldl (fun T _ => pathConsistencyStep q N T)
    (pathConsistencyInit tuples q Fd N)

/-- Complete 3-consistency (path-consistency) decision procedure on binary-labeled instances
`F : CSP Rel ℕ`: checks exact arity, relation nonemptiness, and diagonal survival at every
variable in the 3-consistent binary table. -/
@[expose] def pathConsistencyDecide {Rel : Type} (arity : Rel → ℕ)
    (tuples : Rel → List (List ℕ)) (q : ℕ) (F : PL.CSP Rel ℕ) : Bool :=
  let Fd := F.denseRelabel
  let N := F.numVars
  let TStar := pathConsistencyFixedPoint tuples q Fd N
  PL.CSP.validArity arity F &&
  Fd.all (fun c => (tuples c.rel).length != 0) &&
  (List.range N).all fun u =>
    (List.range q).any fun a => TStar.getD (pairTableIndex N q u u a a) false

/-- The initial binary projection table has exact length `N * (N * (q * q))`. -/
theorem pathConsistencyInit_length {Rel : Type} (tuples : Rel → List (List ℕ)) (q : ℕ)
    (Fd : PL.CSP Rel ℕ) (N : ℕ) :
    (pathConsistencyInit tuples q Fd N).length = N * (N * (q * q)) := by
  unfold pathConsistencyInit
  refine flatMap_range_length N (N * (q * q)) _ fun _ _ => ?_
  refine flatMap_range_length N (q * q) _ fun _ _ => ?_
  exact flatMap_range_length q q _ fun _ _ => by simp

/-- Every synchronous 3-consistency sweep preserves the `N * (N * (q * q))` table length. -/
theorem pathConsistencyStep_length (q N : ℕ) (T : List Bool) :
    (pathConsistencyStep q N T).length = N * (N * (q * q)) := by
  unfold pathConsistencyStep
  refine flatMap_range_length N (N * (q * q)) _ fun _ _ => ?_
  refine flatMap_range_length N (q * q) _ fun _ _ => ?_
  exact flatMap_range_length q q _ fun _ _ => by simp

private theorem pairTableIndex_surj {N q idx : ℕ} (hq : 0 < q) (hidx : idx < N * (N * (q * q))) :
    ∃ u < N, ∃ v < N, ∃ a < q, ∃ b < q, idx = pairTableIndex N q u v a b := by
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, Nat.zero_mul] at hidx
    exact Nat.not_lt_zero _ hidx
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hNqq : 0 < N * (q * q) := Nat.mul_pos hN hqq
  let u := idx / (N * (q * q))
  let r1 := idx % (N * (q * q))
  let v := r1 / (q * q)
  let r2 := r1 % (q * q)
  let a := r2 / q
  let b := r2 % q
  have hu : u < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr1 : r1 < N * (q * q) := Nat.mod_lt idx hNqq
  have hv : v < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr2 : r2 < q * q := Nat.mod_lt r1 hqq
  have ha : a < q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hb : b < q := Nat.mod_lt r2 hq
  refine ⟨u, hu, v, hv, a, ha, b, hb, ?_⟩
  unfold pairTableIndex
  have h1 : u * (N * (q * q)) + r1 = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (N * (q * q))
  have h2 : v * (q * q) + r2 = r1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r1 (q * q)
  have h3 : a * q + b = r2 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r2 q
  omega

/-- Iterating `pathConsistencyStep` `N * (N * (q * q))` times from `pathConsistencyInit` reaches a
length-`N * (N * (q * q))` fixed point whenever `0 < q`. -/
theorem pathConsistencyFixedPoint_isFixedPoint {Rel : Type} (tuples : Rel → List (List ℕ))
    {q : ℕ} (hq : 0 < q) (Fd : PL.CSP Rel ℕ) (N : ℕ) :
    let TStar := pathConsistencyFixedPoint tuples q Fd N
    TStar.length = N * (N * (q * q)) ∧ pathConsistencyStep q N TStar = TStar := by
  refine foldl_monotone_bitTable_fixedPoint (N * (N * (q * q))) (pathConsistencyStep q N)
    (fun T _ => pathConsistencyStep_length q N T) (fun T _ idx hidx h => ?_)
    (pathConsistencyInit tuples q Fd N) (pathConsistencyInit_length tuples q Fd N)
  obtain ⟨u, hu, v, hv, a, ha, b, hb, rfl⟩ := pairTableIndex_surj hq hidx
  have hab_lt : a * q + b < q * q :=
    (Nat.add_lt_add_left hb _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q ha)
  have hvab_lt : v * (q * q) + (a * q + b) < N * (q * q) :=
    (Nat.add_lt_add_left hab_lt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (q * q) hv)
  unfold pathConsistencyStep at h
  rw [show pairTableIndex N q u v a b = u * (N * (q * q)) + (v * (q * q) + (a * q + b)) from rfl,
    flatMap_range_getD N (N * (q * q)) _ false (fun _ _ =>
      flatMap_range_length N (q * q) _ fun _ _ =>
        flatMap_range_length q q _ fun _ _ => by simp) hu hvab_lt,
    flatMap_range_getD N (q * q) _ false (fun _ _ =>
      flatMap_range_length q q _ fun _ _ => by simp) hv hab_lt,
    flatMap_range_getD q q _ false (fun _ _ => by simp) ha hb,
    List.getD_eq_getElem _ _ (by simp [hb])] at h
  simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true] at h
  exact h.1

private theorem cp_pairTableIndex {α : Type} {enc : α ↪ List Bool} (q : ℕ)
    {N u v a b : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => pairTableIndex (N x) q (u x) (v x) (a x) (b x))
      enc encUnary := by
  unfold pairTableIndex
  have hqq : ComputableInPolyTime (fun _ : α => q * q) enc encUnary := const (q * q)
  exact (hu.unary_mul' (hN.unary_mul' hqq)).unary_add'
    ((hv.unary_mul' hqq).unary_add' ((ha.unary_mul' (const q)).unary_add' hb))

/-- **Polynomial-time certificate for 3-consistency (path consistency):** for any fixed finite
relation alphabet `Rel`, tuple table `tuples`, and domain size `q`,
`pathConsistencyDecide arity tuples q` is computable in native polynomial time. -/
theorem computableInPolyTime_pathConsistencyDecide {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (tuples : Rel → List (List ℕ)) (q : ℕ) :
    ComputableInPolyTime (pathConsistencyDecide arity tuples q)
      (encCSP encRel encNat) encBool := by
  unfold pathConsistencyDecide pathConsistencyFixedPoint
  have hFdU := computableInPolyTime_denseRelabel_unary encRel
  have hNU := computableInPolyTime_numVars_unary encRel
  have htups : ComputableInPolyTime tuples encRel (encList (encList encUnary)) :=
    of_finite tuples
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
  have hNNqq : ComputableInPolyTime (fun F : PL.CSP Rel ℕ => F.numVars * (F.numVars * (q * q)))
      (encCSP encRel encNat) encUnary :=
    hNU.unary_mul' (hNU.unary_mul' (const (q * q)))
  have hT0 : ComputableInPolyTime
      (fun F : PL.CSP Rel ℕ => pathConsistencyInit tuples q F.denseRelabel F.numVars)
      (encCSP encRel encNat) encBits := by
    unfold pathConsistencyInit
    refine flatMapToBitsWithInput (enc := encUnary) (hrange.comp hNU) ?_
    let encU := encPair (encCSP encRel encNat) encUnary
    have hNU_u : ComputableInPolyTime (fun x : PL.CSP Rel ℕ × ℕ => List.range x.1.numVars)
        encU (encList encUnary) := (hrange.comp hNU).comp (ComputableInPolyTime.fst _ _)
    refine flatMapToBitsWithInput (enc := encUnary) hNU_u ?_
    let encV := encPair encU encUnary
    refine flatMapToBitsWithInput (enc := encUnary) (const (List.range q)) ?_
    let encA := encPair encV encUnary
    refine mapToBitsWithInput (enc := encUnary) (const (List.range q)) ?_
    let encB := encPair encA encUnary
    have hF_B : ComputableInPolyTime (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1)
        encB (encCSP encRel encNat) := by fun_prop
    have hu_B : ComputableInPolyTime (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2)
        encB encUnary := by fun_prop
    have hv_B : ComputableInPolyTime (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2)
        encB encUnary := by fun_prop
    have ha_B : ComputableInPolyTime (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.2)
        encB encUnary := by fun_prop
    have hb_B : ComputableInPolyTime (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.2)
        encB encUnary := ComputableInPolyTime.snd _ _
    have hdiag : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          !(x.1.1.1.2 == x.1.1.2) || (x.1.2 == x.2)) encB encBool :=
      cp_boolOr (cp_boolNot (ComputableInPolyTime.beq hu_B hv_B))
        (ComputableInPolyTime.beq ha_B hb_B)
    have hallC : ComputableInPolyTime
        (fun x : (((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          x.1.1.1.1.denseRelabel.all fun c =>
            (List.range c.scope.length).all fun i =>
              (List.range c.scope.length).all fun j =>
                !((c.scope.getD i 0 == x.1.1.1.2) && (c.scope.getD j 0 == x.1.1.2)) ||
                (tuples c.rel).any fun t => (t.getD i 0 == x.1.2) && (t.getD j 0 == x.2))
        encB encBool := by
      refine allWithInput (encA := encConstraint encRel encUnary) (hFdU.comp hF_B) ?_
      let encC := encPair encB (encConstraint encRel encUnary)
      have hrC : ComputableInPolyTime (fun y : _ × Constraint Rel ℕ => List.range y.2.scope.length)
          encC (encList encUnary) := by fun_prop
      refine allWithInput (encA := encUnary) hrC ?_
      let encI := encPair encC encUnary
      have hrI : ComputableInPolyTime (fun y : (_ × Constraint Rel ℕ) × ℕ =>
          List.range y.1.2.scope.length) encI (encList encUnary) := by fun_prop
      refine allWithInput (encA := encUnary) hrI ?_
      let encJ := encPair encI encUnary
      have hscJ_list : ComputableInPolyTime (fun z : _ => z.1.1.2.scope) encJ (encList encUnary) :=
        by fun_prop
      have hiJ : ComputableInPolyTime (fun z : _ => z.1.2) encJ encUnary := by fun_prop
      have hjJ : ComputableInPolyTime (fun z : _ => z.2) encJ encUnary :=
        ComputableInPolyTime.snd _ _
      have hscI := listGetDWithInput (encA := encUnary) (fallback := 0) hscJ_list hiJ
      have hscJ := listGetDWithInput (encA := encUnary) (fallback := 0) hscJ_list hjJ
      have hguard : ComputableInPolyTime
          (fun z : (((((((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Constraint Rel ℕ) × ℕ) × ℕ) =>
            !((z.1.1.2.scope.getD z.1.2 0 == z.1.1.1.1.1.1.2) &&
              (z.1.1.2.scope.getD z.2 0 == z.1.1.1.1.1.2)))
          encJ encBool :=
        cp_boolNot (cp_boolAnd
          (ComputableInPolyTime.beq hscI (hu_B.comp (by fun_prop)))
          (ComputableInPolyTime.beq hscJ (hv_B.comp (by fun_prop))))
      have hanyT : ComputableInPolyTime
          (fun z : (((((((PL.CSP Rel ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Constraint Rel ℕ) × ℕ) × ℕ) =>
            (tuples z.1.1.2.rel).any fun t =>
              (t.getD z.1.2 0 == z.1.1.1.1.2) && (t.getD z.2 0 == z.1.1.1.2))
          encJ encBool := by
        refine anyWithInput (encA := encList encUnary) (htups.comp (by fun_prop)) ?_
        let encT := encPair encJ (encList encUnary)
        have htI := listGetDWithInput (encA := encUnary) (fallback := 0)
          (ComputableInPolyTime.snd _ _) (hiJ.comp (ComputableInPolyTime.fst _ _))
        have htJ := listGetDWithInput (encA := encUnary) (fallback := 0)
          (ComputableInPolyTime.snd _ _) (hjJ.comp (ComputableInPolyTime.fst _ _))
        exact cp_boolAnd
          (ComputableInPolyTime.beq htI (ha_B.comp (by fun_prop)))
          (ComputableInPolyTime.beq htJ (hb_B.comp (by fun_prop)))
      exact cp_boolOr hguard hanyT
    exact cp_boolAnd hdiag hallC
  have hstep : ComputableInPolyTime
      (fun p : ℕ × List Bool => pathConsistencyStep q p.1 p.2)
      (encPair encUnary encBits) encBits := by
    unfold pathConsistencyStep
    have hrN : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
        (encPair encUnary encBits) (encList encUnary) := by fun_prop
    refine flatMapToBitsWithInput (enc := encUnary) hrN ?_
    let encU := encPair (encPair encUnary encBits) encUnary
    have hrN_u : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ => List.range x.1.1)
        encU (encList encUnary) := by fun_prop
    refine flatMapToBitsWithInput (enc := encUnary) hrN_u ?_
    let encV := encPair encU encUnary
    refine flatMapToBitsWithInput (enc := encUnary) (const (List.range q)) ?_
    let encA := encPair encV encUnary
    refine mapToBitsWithInput (enc := encUnary) (const (List.range q)) ?_
    let encB := encPair encA encUnary
    have hNB : ComputableInPolyTime (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1.1)
        encB encUnary := by fun_prop
    have hTB : ComputableInPolyTime (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1.2)
        encB encBits := by fun_prop
    have huB : ComputableInPolyTime (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2)
        encB encUnary := by fun_prop
    have hvB : ComputableInPolyTime (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2)
        encB encUnary := by fun_prop
    have haB : ComputableInPolyTime (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => x.1.2)
        encB encUnary := by fun_prop
    have hbB : ComputableInPolyTime (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => x.2)
        encB encUnary := ComputableInPolyTime.snd _ _
    have hbit : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
          x.1.1.1.1.2.getD
            (pairTableIndex x.1.1.1.1.1 q x.1.1.1.2 x.1.1.2 x.1.2 x.2) false)
        encB encBool :=
      bitsGetDWithInput hTB (cp_pairTableIndex q hNB huB hvB haB hbB) false
    have hallW : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range x.1.1.1.1.1).all fun w =>
            (List.range q).any fun c =>
              x.1.1.1.1.2.getD (pairTableIndex x.1.1.1.1.1 q x.1.1.1.2 w x.1.2 c) false &&
              x.1.1.1.1.2.getD (pairTableIndex x.1.1.1.1.1 q w x.1.1.2 c x.2) false)
        encB encBool := by
      refine allWithInput (encA := encUnary) (hrange.comp hNB) ?_
      refine anyWithInput (encA := encUnary) (const (List.range q)) ?_
      let encC := encPair (encPair encB encUnary) encUnary
      have hprojB : ComputableInPolyTime
          (fun z : ((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1)
          encC encB := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hwC : ComputableInPolyTime
          (fun z : ((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.2)
          encC encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hcC : ComputableInPolyTime
          (fun z : ((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
          encC encUnary := ComputableInPolyTime.snd _ _
      have hidx1 :=
        cp_pairTableIndex q (hNB.comp hprojB) (huB.comp hprojB) hwC (haB.comp hprojB) hcC
      have hidx2 :=
        cp_pairTableIndex q (hNB.comp hprojB) hwC (hvB.comp hprojB) hcC (hbB.comp hprojB)
      exact cp_boolAnd (bitsGetDWithInput (hTB.comp hprojB) hidx1 false)
        (bitsGetDWithInput (hTB.comp hprojB) hidx2 false)
    exact cp_boolAnd hbit hallW
  have hN_pb : PolyBounded (fun F : PL.CSP Rel ℕ => (encCSP encRel encNat F).length)
      (fun F => F.numVars) := by
    simpa only [encUnary_apply, List.length_replicate] using hNU.polyBounded_length
  have hTStar : ComputableInPolyTime
      (fun F : PL.CSP Rel ℕ =>
        (List.range (F.numVars * (F.numVars * (q * q)))).foldl
          (fun T _ => pathConsistencyStep q F.numVars T)
          (pathConsistencyInit tuples q F.denseRelabel F.numVars))
      (encCSP encRel encNat) encBits := by
    refine foldlWith (encP := encUnary) (encA := encUnary) (encL := encList encUnary)
      (encB := encBits)
      (par := fun F : PL.CSP Rel ℕ => F.numVars)
      (list := fun F : PL.CSP Rel ℕ => List.range (F.numVars * (F.numVars * (q * q))))
      (init := fun F : PL.CSP Rel ℕ => pathConsistencyInit tuples q F.denseRelabel F.numVars)
      (step := fun N T _ => pathConsistencyStep q N T)
      hNU (hrange.comp hNNqq) hT0
      (hstep.comp (by fun_prop))
      (B := fun F : PL.CSP Rel ℕ => F.numVars * (F.numVars * (q * q)))
      (hN_pb.mul (hN_pb.mul (PolyBounded.const (q * q)))) fun F i _ => ?_
    have hlen_fold : ∀ l : List ℕ, ∀ init : List Bool,
        init.length = F.numVars * (F.numVars * (q * q)) →
        (l.foldl (fun T _ => pathConsistencyStep q F.numVars T) init).length =
          F.numVars * (F.numVars * (q * q)) := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons _ tl ih =>
        intro init _
        exact ih _ (pathConsistencyStep_length q F.numVars init)
    simp only [encBits_apply]
    exact (hlen_fold _ _ (pathConsistencyInit_length tuples q F.denseRelabel F.numVars)).le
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
            ((List.range (F.numVars * (F.numVars * (q * q)))).foldl
              (fun T _ => pathConsistencyStep q F.numVars T)
              (pathConsistencyInit tuples q F.denseRelabel F.numVars)).getD
                (pairTableIndex F.numVars q u u a a) false)
      (encCSP encRel encNat) encBool := by
    refine allWithInput (encA := encUnary) (hrange.comp hNU) ?_
    refine anyWithInput (encA := encUnary) (const (List.range q)) ?_
    let encW := encPair (encPair (encCSP encRel encNat) encUnary) encUnary
    have hFproj : ComputableInPolyTime (fun w : (PL.CSP Rel ℕ × ℕ) × ℕ => w.1.1)
        encW (encCSP encRel encNat) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hNW : ComputableInPolyTime (fun w : (PL.CSP Rel ℕ × ℕ) × ℕ => w.1.1.numVars)
        encW encUnary := hNU.comp hFproj
    have huW : ComputableInPolyTime (fun w : (PL.CSP Rel ℕ × ℕ) × ℕ => w.1.2)
        encW encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have haW : ComputableInPolyTime (fun w : (PL.CSP Rel ℕ × ℕ) × ℕ => w.2)
        encW encUnary := ComputableInPolyTime.snd _ _
    exact bitsGetDWithInput (hTStar.comp hFproj)
      (cp_pairTableIndex q hNW huW huW haW haW) false
  exact cp_boolAnd
    (cp_boolAnd (computableInPolyTime_validArity encRel arity) hnonemp) hcheck

/-! ### Native `P` tractability theorem for majority polymorphisms -/

/-- **Native `P` tractability from a majority (3-ary NU) polymorphism:** over any finite domain
`D` and finite relation alphabet `Rel`, if `Pol(Γ)` contains a majority operation, then
certified 3-consistency (path consistency) decides `FiniteCSPSAT arity sem` in native
polynomial time. -/
theorem FiniteCSPSAT.mem_P_of_majority {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {f : (Fin 3 → D) → D} (hfPol : f ∈ Pol (langRelFamily arity sem) 3)
    (hfMaj : IsMajority f) :
    FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat) := by
  classical
  by_cases hneD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let q := Fintype.card D
    have hq : 0 < q := Fintype.card_pos
    let e : D ≃ Fin q := Fintype.equivFin D
    let semFin : Rel → List (Fin q) → Bool := fun r l => sem r (l.map e.symm)
    let maj : (Fin 3 → Fin q) → Fin q := fun a => e (f (e.symm ∘ a))
    have hmaj : IsMajority maj := fun x y => by
      have h1 : e.symm ∘ (![x, x, y] : Fin 3 → Fin q) = ![e.symm x, e.symm x, e.symm y] := by
        funext i; fin_cases i <;> rfl
      have h2 : e.symm ∘ (![x, y, x] : Fin 3 → Fin q) = ![e.symm x, e.symm y, e.symm x] := by
        funext i; fin_cases i <;> rfl
      have h3 : e.symm ∘ (![y, x, x] : Fin 3 → Fin q) = ![e.symm y, e.symm x, e.symm x] := by
        funext i; fin_cases i <;> rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [maj, h1, (hfMaj (e.symm x) (e.symm y)).1]
      · simp [maj, h2, (hfMaj (e.symm x) (e.symm y)).2.1]
      · simp [maj, h3, (hfMaj (e.symm x) (e.symm y)).2.2]
    have hmaj_pol (r : Rel) : IsPolymorphism maj (langRelation arity semFin r) := by
      intro a ha
      have hpol_r := (mem_Pol_langRelFamily_iff arity sem f).mp hfPol r
      have ha' : ∀ j : Fin 3, (e.symm ∘ a j) ∈ langRelation arity sem r := fun j => by
        change sem r (List.ofFn (e.symm ∘ a j)) = true
        rw [← List.map_ofFn]
        exact ha j
      have hres := hpol_r (fun j => e.symm ∘ a j) ha'
      change sem r ((List.ofFn fun i => maj (fun j => a j i)).map e.symm) = true
      rw [List.map_ofFn]
      have heq : (e.symm ∘ fun i => maj (fun j => a j i)) =
          fun i => f (fun j => e.symm (a j i)) := by
        funext i; simp [maj, Function.comp_def]
      rw [heq]
      exact hres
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
    have hpoly : ComputableInPolyTime (pathConsistencyDecide arity tuples q)
        (encCSP encRel encNat) encBool :=
      computableInPolyTime_pathConsistencyDecide encRel arity tuples q
    refine ⟨pathConsistencyDecide arity tuples q, hpoly, fun F => ?_⟩
    change (F.WellFormed arity ∧ F.Satisfiable sem) ↔ pathConsistencyDecide arity tuples q F = true
    let Fd := F.denseRelabel
    let N := F.numVars
    let L := N * (N * (q * q))
    let T0 := pathConsistencyInit tuples q Fd N
    let TStar := pathConsistencyFixedPoint tuples q Fd N
    have hget_init (u v : ℕ) (hu : u < N) (hv : v < N) (a b : Fin q) :
        T0.getD (pairTableIndex N q u v a.val b.val) false = true ↔
        (u = v → a = b) ∧
        ∀ c ∈ Fd, ∀ i : ℕ, i < c.scope.length → ∀ j : ℕ, j < c.scope.length →
          c.scope[i]? = some u → c.scope[j]? = some v →
          ∃ t : Fin (arity c.rel) → Fin q, semFin c.rel (List.ofFn t) = true ∧
            (List.ofFn fun k => (t k).val).getD i 0 = a.val ∧
            (List.ofFn fun k => (t k).val).getD j 0 = b.val := by
      have hab_lt : a.val * q + b.val < q * q :=
        (Nat.add_lt_add_left b.isLt _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q a.isLt)
      have hvab_lt : v * (q * q) + (a.val * q + b.val) < N * (q * q) :=
        (Nat.add_lt_add_left hab_lt _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (q * q) hv)
      dsimp only [T0]
      unfold pathConsistencyInit pairTableIndex
      rw [flatMap_range_getD N (N * (q * q)) _ false (fun _ _ =>
          flatMap_range_length N (q * q) _ fun _ _ =>
            flatMap_range_length q q _ fun _ _ => by simp) hu hvab_lt,
        flatMap_range_getD N (q * q) _ false (fun _ _ =>
          flatMap_range_length q q _ fun _ _ => by simp) hv hab_lt,
        flatMap_range_getD q q _ false (fun _ _ => by simp) a.isLt b.isLt,
        List.getD_eq_getElem _ _ (by simp [b.isLt])]
      simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_range,
        List.any_eq_true, Bool.and_eq_false_iff]
      refine and_congr ⟨fun h huv => Fin.ext (h.resolve_left (not_not.mpr huv)),
        fun h => if huv : u = v then Or.inr (congrArg Fin.val (h huv)) else Or.inl huv⟩
        (forall₂_congr fun c _ => forall₂_congr fun i hi => forall₂_congr fun j hj => ?_)
      have hgi : c.scope.getD i 0 = u ↔ c.scope[i]? = some u := by
        rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi, Option.some.injEq]
      have hgj : c.scope.getD j 0 = v ↔ c.scope[j]? = some v := by
        rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj, Option.some.injEq]
      rw [← hgi, ← hgj]
      constructor
      · intro h h1 h2
        rcases h with (h1' | h2') | ⟨l, hl, hli, hlj⟩
        · exact absurd h1 h1'
        · exact absurd h2 h2'
        · obtain ⟨t, ht, rfl⟩ := (hmem_tuples c.rel l).mp hl
          exact ⟨t, ht, hli, hlj⟩
      · intro h
        by_cases h1 : c.scope.getD i 0 = u
        · by_cases h2 : c.scope.getD j 0 = v
          · obtain ⟨t, ht, hti, htj⟩ := h h1 h2
            exact Or.inr ⟨List.ofFn fun k => (t k).val,
              (hmem_tuples c.rel _).mpr ⟨t, ht, rfl⟩, hti, htj⟩
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
    have hget_step (T : List Bool) (u v : ℕ) (hu : u < N) (hv : v < N) (a b : Fin q) :
        (pathConsistencyStep q N T).getD (pairTableIndex N q u v a.val b.val) false = true ↔
        T.getD (pairTableIndex N q u v a.val b.val) false = true ∧
        ∀ w < N, ∃ c : Fin q,
          T.getD (pairTableIndex N q u w a.val c.val) false = true ∧
          T.getD (pairTableIndex N q w v c.val b.val) false = true := by
      have hab_lt : a.val * q + b.val < q * q :=
        (Nat.add_lt_add_left b.isLt _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q a.isLt)
      have hvab_lt : v * (q * q) + (a.val * q + b.val) < N * (q * q) :=
        (Nat.add_lt_add_left hab_lt _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (q * q) hv)
      conv_lhs =>
        unfold pathConsistencyStep pairTableIndex
        rw [flatMap_range_getD N (N * (q * q)) _ false (fun _ _ =>
            flatMap_range_length N (q * q) _ fun _ _ =>
              flatMap_range_length q q _ fun _ _ => by simp) hu hvab_lt,
          flatMap_range_getD N (q * q) _ false (fun _ _ =>
            flatMap_range_length q q _ fun _ _ => by simp) hv hab_lt,
          flatMap_range_getD q q _ false (fun _ _ => by simp) a.isLt b.isLt,
          List.getD_eq_getElem _ _ (by simp [b.isLt])]
      simp only [List.getElem_map, List.getElem_range, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, List.any_eq_true]
      refine and_congr_right fun _ => forall₂_congr fun w _ => ?_
      exact ⟨fun ⟨c, hcq, hc⟩ => ⟨⟨c, hcq⟩, hc⟩, fun ⟨c, hc⟩ => ⟨c.val, c.isLt, hc⟩⟩
    obtain ⟨hstar_len, hstar_fix⟩ := pathConsistencyFixedPoint_isFixedPoint tuples hq Fd N
    have hfold_eq : TStar = (pathConsistencyStep q N)^[L] T0 := foldl_range_const_eq_iterate _ _ _
    simp only [pathConsistencyDecide, Bool.and_eq_true, PL.CSP.validArity_eq_true_iff,
      List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne, ne_eq,
      List.length_eq_zero_iff]
    constructor
    · -- Soundness: a satisfying assignment `σ` satisfies `(σ u, σ v) ∈ T` at every step.
      rintro ⟨hw, hsat⟩
      obtain ⟨σ, hσ⟩ := (satisfiable_denseRelabel_iff sem F).mpr hsat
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
      have hkeep : ∀ k : ℕ, ∀ u < N, ∀ v < N,
          ((pathConsistencyStep q N)^[k] T0).getD
            (pairTableIndex N q u v (e (σ u)).val (e (σ v)).val) false = true := by
        intro k
        induction k with
        | zero =>
          intro u hu v hv
          rw [Function.iterate_zero_apply, hget_init u v hu hv]
          refine ⟨fun huv => by rw [huv], fun c hc i hi j hj hiu hjv => ?_⟩
          have hlen := hFd_w c hc
          let t : Fin (arity c.rel) → Fin q := fun m => e (σ (c.scope[m.val]'(by omega)))
          have hci : c.scope[i]'hi = u := by
            rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hiu; exact hiu
          have hcj : c.scope[j]'hj = v := by
            rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hjv; exact hjv
          refine ⟨t, hσFin c hc, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn, ← hlen]; exact hi)]
            simp [t, hci]
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn, ← hlen]; exact hj)]
            simp [t, hcj]
        | succ k ih =>
          intro u hu v hv
          rw [Function.iterate_succ_apply', hget_step _ u v hu hv]
          exact ⟨ih u hu v hv, fun w hw => ⟨e (σ w), ih u hu w hw, ih w hw v hv⟩⟩
      refine ⟨⟨hw, fun c hc hnil => ?_⟩, fun u hu => ⟨(e (σ u)).val, (e (σ u)).isLt, ?_⟩⟩
      · have hmem : (List.ofFn fun i : Fin (arity c.rel) =>
            (e (σ (c.scope[i.val]'(by have := hFd_w c hc; omega)))).val) ∈ tuples c.rel :=
          (hmem_tuples c.rel _).mpr ⟨_, hσFin c hc, rfl⟩
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      · change TStar.getD (pairTableIndex N q u u (e (σ u)).val (e (σ u)).val) false = true
        rw [hfold_eq]
        exact hkeep L u hu u hu
    · -- Completeness: invariants of `TStar` + `IsMajority.exists_common_extension` + Baker–Pixley.
      rintro ⟨⟨hw, hnonemp⟩, hallDiag⟩
      have hFd_w : Fd.WellFormed arity := (wellFormed_denseRelabel_iff arity F).mpr hw
      have hFd_vars : ∀ c ∈ Fd, ∀ v ∈ c.scope, v < N := fun c hc v hv => by
        have hmem : v ∈ Fd.vars.toFinset :=
          List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
        rw [PL.CSP.vars_denseRelabel_toFinset] at hmem
        exact Finset.mem_range.mp hmem
      let P (k u v : ℕ) : Set (Fin 2 → Fin q) :=
        {p | ((pathConsistencyStep q N)^[k] T0).getD
          (pairTableIndex N q u v (p 0).val (p 1).val) false = true}
      have hP_sub : ∀ k u v, u < N → v < N → P k u v ⊆ P 0 u v := by
        intro k
        induction k with
        | zero => intro _ _ _ _; exact Set.Subset.rfl
        | succ k ih =>
          intro u v hu hv p hp
          refine ih u v hu hv ?_
          dsimp only [P] at hp ⊢
          rw [Set.mem_ofPred_eq, Function.iterate_succ_apply',
            hget_step _ u v hu hv (p 0) (p 1)] at hp
          exact hp.1
      have hP_symm : ∀ k u v, u < N → v < N → ∀ a b : Fin q,
          ![a, b] ∈ P k u v → ![b, a] ∈ P k v u := by
        intro k
        induction k with
        | zero =>
          intro u v hu hv a b hab
          change T0.getD (pairTableIndex N q u v a.val b.val) false = true at hab
          change T0.getD (pairTableIndex N q v u b.val a.val) false = true
          rw [hget_init u v hu hv a b] at hab
          rw [hget_init v u hv hu b a]
          refine ⟨fun hvu => (hab.1 hvu.symm).symm, fun c hc i hi j hj hiv hju => ?_⟩
          obtain ⟨t, ht, htj, hti⟩ := hab.2 c hc j hj i hi hju hiv
          exact ⟨t, ht, hti, htj⟩
        | succ k ih =>
          intro u v hu hv a b hab
          change ((pathConsistencyStep q N)^[k + 1] T0).getD
            (pairTableIndex N q u v a.val b.val) false = true at hab
          change ((pathConsistencyStep q N)^[k + 1] T0).getD
            (pairTableIndex N q v u b.val a.val) false = true
          rw [Function.iterate_succ_apply', hget_step _ u v hu hv a b] at hab
          rw [Function.iterate_succ_apply', hget_step _ v u hv hu b a]
          refine ⟨ih u v hu hv a b hab.1, fun w hw => ?_⟩
          obtain ⟨c, h1, h2⟩ := hab.2 w hw
          exact ⟨c, ih w v hw hv c b h2, ih u w hu hw a c h1⟩
      have hP_pol : ∀ k u v, u < N → v < N → IsPolymorphism maj (P k u v) := by
        intro k
        induction k with
        | zero =>
          intro u v hu hv rows hrows
          dsimp only [P] at hrows ⊢
          rw [Set.mem_ofPred_eq, Function.iterate_zero_apply, hget_init u v hu hv]
          have hr (t : Fin 3) := (hget_init u v hu hv (rows t 0) (rows t 1)).mp (hrows t)
          refine ⟨fun huv => congrArg maj (funext fun t => (hr t).1 huv),
            fun c hc i hi j hj hiu hjv => ?_⟩
          have hlen := hFd_w c hc
          choose tup htup hti htj using fun t : Fin 3 => (hr t).2 c hc i hi j hj hiu hjv
          refine ⟨fun m => maj (fun t => tup t m), hmaj_pol c.rel tup htup, ?_, ?_⟩
          · have hi_ar : i < arity c.rel := hlen ▸ hi
            rw [List.getD_eq_getElem _ _ (by simp [hi_ar])]
            simp only [List.getElem_ofFn]
            have hcol : (fun t : Fin 3 => tup t ⟨i, hi_ar⟩) = fun t => rows t 0 := by
              funext t
              have h := hti t
              rw [List.getD_eq_getElem _ _ (by simp [hi_ar])] at h
              simp only [List.getElem_ofFn] at h
              exact Fin.ext h
            rw [hcol]
          · have hj_ar : j < arity c.rel := hlen ▸ hj
            rw [List.getD_eq_getElem _ _ (by simp [hj_ar])]
            simp only [List.getElem_ofFn]
            have hcol : (fun t : Fin 3 => tup t ⟨j, hj_ar⟩) = fun t => rows t 1 := by
              funext t
              have h := htj t
              rw [List.getD_eq_getElem _ _ (by simp [hj_ar])] at h
              simp only [List.getElem_ofFn] at h
              exact Fin.ext h
            rw [hcol]
        | succ k ih =>
          intro u v hu hv rows hrows
          dsimp only [P] at hrows ⊢
          rw [Set.mem_ofPred_eq, Function.iterate_succ_apply', hget_step _ u v hu hv]
          have hr (t : Fin 3) :=
            (hget_step _ u v hu hv (rows t 0) (rows t 1)).mp
              (by simpa only [Set.mem_ofPred_eq, Function.iterate_succ_apply'] using hrows t)
          refine ⟨ih u v hu hv rows (fun t => (hr t).1), fun w hw => ?_⟩
          choose c hc1 hc2 using fun t : Fin 3 => (hr t).2 w hw
          refine ⟨maj c, ?_, ?_⟩
          · have h1 := ih u w hu hw (fun t => ![rows t 0, c t]) (fun t => hc1 t)
            have heq : (fun p : Fin 2 => maj (fun t => (![rows t 0, c t] : Fin 2 → Fin q) p)) =
                ![maj (fun t => rows t 0), maj c] := by funext p; fin_cases p <;> rfl
            rwa [heq] at h1
          · have h2 := ih w v hw hv (fun t => ![c t, rows t 1]) (fun t => hc2 t)
            have heq : (fun p : Fin 2 => maj (fun t => (![c t, rows t 1] : Fin 2 → Fin q) p)) =
                ![maj c, maj (fun t => rows t 1)] := by funext p; fin_cases p <;> rfl
            rwa [heq] at h2
      have hPL_3 (u v : ℕ) (hu : u < N) (hv : v < N) (a b : Fin q)
          (hab : ![a, b] ∈ P L u v) (w : ℕ) (hw : w < N) :
          ∃ c : Fin q, ![a, c] ∈ P L u w ∧ ![c, b] ∈ P L w v := by
        have hfix' : (pathConsistencyStep q N ((pathConsistencyStep q N)^[L] T0)).getD
            (pairTableIndex N q u v a.val b.val) false = true := by
          have hfx :
              pathConsistencyStep q N ((pathConsistencyStep q N)^[L] T0) =
                (pathConsistencyStep q N)^[L] T0 := by
            rw [← hfold_eq]
            exact hstar_fix
          rw [hfx]
          exact hab
        exact ((hget_step _ u v hu hv a b).mp hfix').2 w hw
      have hPL_diag (u : ℕ) (hu : u < N) (a b : Fin q) (hab : ![a, b] ∈ P L u u) : a = b :=
        ((hget_init u u hu hu a b).mp (hP_sub L u u hu hu hab)).1 rfl
      have hPL_right_diag (u v : ℕ) (hu : u < N) (hv : v < N) (a b : Fin q)
          (hab : ![a, b] ∈ P L u v) : ![b, b] ∈ P L v v := by
        obtain ⟨c, _, hcb⟩ := hPL_3 u v hu hv a b hab v hv
        have heq : c = b := hPL_diag v hv c b hcb
        rwa [heq] at hcb
      have hext : ∀ n ≤ N, ∃ σ : Fin n → Fin q,
          ∀ i j : Fin n, ![σ i, σ j] ∈ P L i.val j.val := by
        intro n
        induction n with
        | zero =>
          intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
        | succ n ih =>
          intro hn
          obtain ⟨σ, hσ⟩ := ih (by omega)
          have hnN : n < N := by omega
          obtain ⟨a₀, ha₀q, ha₀⟩ := hallDiag n hnN
          have hd₀ : ![⟨a₀, ha₀q⟩, ⟨a₀, ha₀q⟩] ∈ P L n n := by
            dsimp only [P]
            rw [Set.mem_ofPred_eq, ← hfold_eq]
            exact ha₀
          have h2 : ∃ d₀ : Fin q, ∀ i : Fin n, ∃ x : Fin q, ![x, d₀] ∈ P L i.val n := by
            refine ⟨⟨a₀, ha₀q⟩, fun i => ?_⟩
            obtain ⟨x, _, hxn⟩ := hPL_3 n n hnN hnN ⟨a₀, ha₀q⟩ ⟨a₀, ha₀q⟩ hd₀ i.val (by omega)
            exact ⟨x, hxn⟩
          have h3 : ∀ i j : Fin n, ∃ d : Fin q,
              ![σ i, d] ∈ P L i.val n ∧ ![σ j, d] ∈ P L j.val n ∧
              ∀ k : Fin n, ∃ x : Fin q, ![x, d] ∈ P L k.val n := by
            intro i j
            obtain ⟨d, hid, hdj⟩ := hPL_3 i.val j.val (by omega) (by omega) (σ i) (σ j)
              (hσ i j) n hnN
            have hjd : ![σ j, d] ∈ P L j.val n := hP_symm L n j.val hnN (by omega) d (σ j) hdj
            have hdd : ![d, d] ∈ P L n n := hPL_right_diag i.val n (by omega) hnN (σ i) d hid
            refine ⟨d, hid, hjd, fun k => ?_⟩
            obtain ⟨x, _, hxn⟩ := hPL_3 n n hnN hnN d d hdd k.val (by omega)
            exact ⟨x, hxn⟩
          obtain ⟨d, hd⟩ := hmaj.exists_common_extension
            (P := fun i : Fin n => P L i.val n)
            (fun i => hP_pol L i.val n (by omega) hnN) h2 σ h3
          let dFinal : Fin q := if n = 0 then ⟨a₀, ha₀q⟩ else d
          have hdFinal_diag : ![dFinal, dFinal] ∈ P L n n := by
            by_cases hn0 : n = 0
            · simpa [dFinal, hn0] using hd₀
            · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
              have h0 := hd ⟨0, hpos⟩
              simpa [dFinal, hn0] using hPL_right_diag 0 n (by omega) hnN (σ ⟨0, hpos⟩) d h0
          have hdFinal_prev (i : Fin n) : ![σ i, dFinal] ∈ P L i.val n := by
            have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
            simpa [dFinal, hn0] using hd i
          let σ' : Fin (n + 1) → Fin q := Fin.snoc σ dFinal
          refine ⟨σ', fun i j => ?_⟩
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · simpa [σ'] using hdFinal_diag
            · simpa [σ'] using hP_symm L j'.val n (by omega) hnN (σ j') dFinal (hdFinal_prev j')
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · simpa [σ'] using hdFinal_prev i'
            · simpa [σ'] using hσ i' j'
      obtain ⟨σ, hσ⟩ := hext N le_rfl
      refine ⟨hw, (satisfiable_denseRelabel_iff sem F).mp ?_⟩
      let assign : ℕ → D := fun u =>
        if hu : u < N then e.symm (σ ⟨u, hu⟩) else e.symm ⟨0, hq⟩
      refine ⟨assign, ?_⟩
      rw [PL.CSP.eval, List.all_eq_true]
      intro c hc
      have hlen := hFd_w c hc
      let scopeFin : Fin (arity c.rel) → Fin N :=
        fun i => ⟨c.scope[i.val]'(by omega),
          hFd_vars c hc _ (List.getElem_mem (by omega))⟩
      have hRne : (langRelation arity semFin c.rel).Nonempty := by
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hnonemp c hc)
        obtain ⟨t, ht, _⟩ := (hmem_tuples c.rel l).mp hl
        exact ⟨t, ht⟩
      have hmemR : (fun i : Fin (arity c.rel) => σ (scopeFin i)) ∈
          langRelation arity semFin c.rel := by
        refine (hmaj.bakerPixley (hmaj_pol c.rel) _).mpr ⟨hRne, fun i j => ?_⟩
        have hi_sc : i.val < c.scope.length := by omega
        have hj_sc : j.val < c.scope.length := by omega
        have hP0 := hP_sub L (scopeFin i).val (scopeFin j).val (scopeFin i).isLt
          (scopeFin j).isLt (hσ (scopeFin i) (scopeFin j))
        have hinit := (hget_init _ _ (scopeFin i).isLt (scopeFin j).isLt _ _).mp hP0
        obtain ⟨t, ht, hti, htj⟩ := hinit.2 c hc i.val hi_sc j.val hj_sc
          (List.getElem?_eq_getElem hi_sc) (List.getElem?_eq_getElem hj_sc)
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt])] at hti
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt])] at htj
        simp only [List.getElem_ofFn] at hti htj
        exact ⟨t, ht, Fin.ext hti, Fin.ext htj⟩
      have hsc : c.scope.map assign = (List.ofFn fun i : Fin (arity c.rel) => σ (scopeFin i)).map
          e.symm := by
        rw [List.map_ofFn]
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
        rw [List.length_map] at hi1
        have hv_lt : c.scope[i]'hi1 < N := hFd_vars c hc _ (List.getElem_mem hi1)
        simp [assign, hv_lt, scopeFin]
      change sem c.rel (c.scope.map assign) = true
      rw [hsc]
      exact hmemR
  · refine ⟨fun _ => false, const false, fun F => ?_⟩
    simp only [FiniteCSPSAT, Set.mem_ofPred_eq, Bool.false_eq_true, iff_false, not_and]
    rintro _ ⟨σ, _⟩
    exact hneD ⟨σ 0⟩

/-- Clone-level corollary: if `PolClone (langRelFamily arity sem)` contains a majority
polymorphism, then `FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat)`. -/
theorem FiniteCSPSAT.mem_P_of_hasMajority {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (h : (PolClone (langRelFamily arity sem)).HasMajority) :
    FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat) := by
  obtain ⟨_, hfPol, hfMaj⟩ := h
  exact FiniteCSPSAT.mem_P_of_majority encRel arity sem hfPol hfMaj

/-- Native `P` membership for languages admitting a 3-ary near-unanimity polymorphism (bridged to
majority via `isMajority_iff_isNearUnanimity_three`). -/
theorem FiniteCSPSAT.mem_P_of_nearUnanimity_three {D : Type*} [Finite D] {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {f : (Fin 3 → D) → D} (hfPol : f ∈ Pol (langRelFamily arity sem) 3)
    (hfNU : IsNearUnanimity f) :
    FiniteCSPSAT arity sem ∈ P (encCSP encRel encNat) :=
  FiniteCSPSAT.mem_P_of_majority encRel arity sem hfPol
    (isMajority_iff_isNearUnanimity_three.mpr hfNU)

end Cslib.Complexity.CSP
