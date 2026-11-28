/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.FourPartition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong NP-Completeness of Unary 3-Partition

Polynomial-time many-one reduction `fourToThreePartition` from `UnaryFourPartition` to
`UnaryThreePartition` via modular pair-sum splitting modulo $8$, proving
`UnaryThreePartition_npHard` and `UnaryThreePartition_npComplete`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ## Stage 2: `UnaryFourPartition` $\le_p$ `UnaryThreePartition` -/

private def upperPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => decide (i < j)).map fun j => (i, j)

private theorem mem_upperPairs (n i j : ℕ) :
    (i, j) ∈ upperPairs n ↔ i < j ∧ j < n := by
  simp only [upperPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab⟩, rfl, rfl⟩; exact ⟨hab, hb⟩
  · rintro ⟨hij, hj⟩; exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

private theorem nodup_upperPairs (n : ℕ) : (upperPairs n).Nodup := by
  unfold upperPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hne => ?_
  intro p h1 h2
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h1 h2
  obtain ⟨_, -, rfl⟩ := h1
  obtain ⟨_, -, heq⟩ := h2
  exact hne (Prod.mk.inj heq).1.symm

private theorem length_upperPairs_four (k : ℕ) :
    (upperPairs (4 * k)).length = 8 * k * k - 2 * k := by
  have len_gt : ∀ n i, i < n →
      ((List.range n).filter fun j => decide (i < j)).length = n - 1 - i := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro i hi
      rw [List.range_succ, List.filter_append, List.filter_singleton]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · have h0 : ((List.range i).filter fun j => decide (i < j)) = [] :=
          List.filter_eq_nil_iff.mpr fun j hj => by simp; have := List.mem_range.mp hj; omega
        simp [h0]
      · have hb : decide (i < n) = true := decide_eq_true hlt
        simp [ih i hlt, hb]; omega
  have sum_arith : ∀ m : ℕ, 2 * ((List.range m).map fun i => m - 1 - i).sum = m * (m - 1) := by
    intro m
    have rev : ∀ r, r ≤ m →
        2 * ((List.range r).map fun i => r - 1 - i).sum = r * (r - 1) := by
      intro r _; induction r with
      | zero => simp
      | succ r ih =>
        have hsh : ((List.range (r + 1)).map fun i => r - i).sum =
            r + ((List.range r).map fun i => r - 1 - i).sum := by
          have : List.range (r + 1) = 0 :: (List.range r).map (· + 1) := by
            apply List.ext_getElem (by simp)
            intro idx h1 h2
            cases idx with
            | zero => simp
            | succ idx => simp
          rw [this, List.map_cons, List.sum_cons, List.map_map]
          simp only [Nat.sub_zero, Function.comp_def]
          congr 2
          refine List.map_congr_left fun i _ => by omega
        simp only [Nat.add_sub_cancel] at hsh ⊢
        rw [hsh, Nat.mul_add, ih (by omega)]
        cases r with
        | zero => simp
        | succ r' =>
          simp only [Nat.add_sub_cancel]
          ring
    exact rev m le_rfl
  have h2 : 2 * (upperPairs (4 * k)).length = (4 * k) * (4 * k - 1) := by
    unfold upperPairs
    rw [List.length_flatMap]
    simp only [List.length_map]
    rw [List.map_congr_left (fun i hi => len_gt (4 * k) i (List.mem_range.mp hi))]
    exact sum_arith (4 * k)
  rcases k with _ | k
  · dsimp only [upperPairs]; rfl
  · have hrhs : (4 * (k + 1)) * (4 * (k + 1) - 1) = 2 * (8 * (k + 1) * (k + 1) - 2 * (k + 1)) := by
      have h1 : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
      have h2' : 8 * (k + 1) * (k + 1) = 8 * k * k + 16 * k + 8 := by ring
      have h3' : 8 * (k + 1) * (k + 1) - 2 * (k + 1) = 8 * k * k + 14 * k + 6 := by omega
      rw [h1, h3']; ring
    omega

private theorem sum_list_unary (l : List ℕ) :
    l.sum = (l.map fun x => List.range x).flatten.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Polynomial-time many-one reduction from `UnaryFourPartition` to `UnaryThreePartition`. -/
def fourToThreePartition (I : List ℕ × ℕ) : List ℕ × ℕ :=
  let W := I.1
  let B := I.2
  let n := W.length
  let k := n / 4
  let wsum := (W.map List.range).flatten.length
  if !(decide (1 ≤ k) && decide (n = 4 * k) && decide (wsum = k * B) && decide (4 ≤ B) &&
      W.all (fun w => decide (B < 5 * w) && decide (3 * w < B))) then
    noThreePartition
  else
    let ps := upperPairs n
    let alphas := (List.range n).map fun i => 40 * B + 32 * W.getD i 0 + 1
    let us := ps.map fun p => 80 * B - 32 * (W.getD p.1 0 + W.getD p.2 0) - 2
    let ubars := ps.map fun p => 32 * B + 32 * (W.getD p.1 0 + W.getD p.2 0) + 3
    let fs := (List.range (8 * k * k - 4 * k)).map fun _ => 48 * B - 1
    let gs := (List.range k).map fun _ => 64 * B - 6
    (alphas ++ us ++ ubars ++ fs ++ gs, 160 * B)

/-- `fourToThreePartition` is computable in polynomial time. -/
theorem computableInPolyTime_fourToThreePartition :
    ComputableInPolyTime fourToThreePartition encUnaryThreePartition encUnaryThreePartition := by
  have hup : ComputableInPolyTime upperPairs encUnary (encList (encPair encUnary encUnary)) := by
    unfold upperPairs
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop) (by fun_prop))
      (by fun_prop)
  have hguard : ComputableInPolyTime
      (fun I : List ℕ × ℕ =>
        let W := I.1; let B := I.2; let n := W.length; let k := n / 4
        let wsum := (W.map List.range).flatten.length
        !(decide (1 ≤ k) && decide (n = 4 * k) && decide (wsum = k * B) && decide (4 ≤ B) &&
          W.all (fun w => decide (B < 5 * w) && decide (3 * w < B))))
      encUnaryThreePartition encBool := by
    have hall : ComputableInPolyTime
        (fun I : List ℕ × ℕ => I.1.all fun w => decide (I.2 < 5 * w) && decide (3 * w < I.2))
        encUnaryThreePartition encBool :=
      ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop) (by fun_prop)
    have hws : ComputableInPolyTime
        (fun I : List ℕ × ℕ => (I.1.map List.range).flatten.length)
        encUnaryThreePartition encUnary := by fun_prop
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and' (by have _ := hws; fun_prop) hall)
  have hbody : ComputableInPolyTime
      (fun I : List ℕ × ℕ =>
        let W := I.1; let B := I.2; let n := W.length; let k := n / 4
        let ps := upperPairs n
        ((((((List.range n).map fun i => 40 * B + 32 * W.getD i 0 + 1) ++
          (ps.map fun p => 80 * B - 32 * (W.getD p.1 0 + W.getD p.2 0) - 2)) ++
          (ps.map fun p => 32 * B + 32 * (W.getD p.1 0 + W.getD p.2 0) + 3)) ++
          ((List.range (8 * k * k - 4 * k)).map fun _ => 48 * B - 1)) ++
          ((List.range k).map fun _ => 64 * B - 6), 160 * B))
      encUnaryThreePartition encUnaryThreePartition := by
    have hW : ComputableInPolyTime (fun I : List ℕ × ℕ => I.1)
        encUnaryThreePartition (encList encUnary) := ComputableInPolyTime.fst _ _
    have hB : ComputableInPolyTime (fun I : List ℕ × ℕ => I.2)
        encUnaryThreePartition encUnary := ComputableInPolyTime.snd _ _
    have hps : ComputableInPolyTime (fun I : List ℕ × ℕ => upperPairs I.1.length)
        encUnaryThreePartition (encList (encPair encUnary encUnary)) :=
      hup.comp (by fun_prop)
    have c1 : ComputableInPolyTime (fun I : List ℕ × ℕ =>
        (List.range I.1.length).map fun i => 40 * I.2 + 32 * I.1.getD i 0 + 1)
        encUnaryThreePartition (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
    have c2 : ComputableInPolyTime (fun I : List ℕ × ℕ =>
        (upperPairs I.1.length).map fun p => 80 * I.2 - 32 * (I.1.getD p.1 0 + I.1.getD p.2 0) - 2)
        encUnaryThreePartition (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hps (by fun_prop)
    have c3 : ComputableInPolyTime (fun I : List ℕ × ℕ =>
        (upperPairs I.1.length).map fun p => 32 * I.2 + 32 * (I.1.getD p.1 0 + I.1.getD p.2 0) + 3)
        encUnaryThreePartition (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hps (by fun_prop)
    have c4 : ComputableInPolyTime (fun I : List ℕ × ℕ =>
        (List.range (8 * (I.1.length / 4) * (I.1.length / 4) - 4 * (I.1.length / 4))).map
          fun _ => 48 * I.2 - 1)
        encUnaryThreePartition (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
    have c5 : ComputableInPolyTime (fun I : List ℕ × ℕ =>
        (List.range (I.1.length / 4)).map fun _ => 64 * I.2 - 6)
        encUnaryThreePartition (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
    have ct : ComputableInPolyTime (fun I : List ℕ × ℕ => 160 * I.2)
        encUnaryThreePartition encUnary := by have _ := hB; fun_prop
    have join : ∀ {f g : List ℕ × ℕ → List ℕ},
        ComputableInPolyTime f encUnaryThreePartition (encList encUnary) →
        ComputableInPolyTime g encUnaryThreePartition (encList encUnary) →
        ComputableInPolyTime (fun p => f p ++ g p) encUnaryThreePartition (encList encUnary) :=
      fun hf hg => by fun_prop
    exact (join (join (join (join c1 c2) c3) c4) c5).prod ct
  unfold fourToThreePartition
  exact ComputableInPolyTime.ite hguard (by fun_prop) hbody

private inductive Item3
  | alpha (i : ℕ)
  | itemU (p : ℕ × ℕ)
  | itemUbar (p : ℕ × ℕ)
  | itemF
  | itemG
  deriving DecidableEq

private theorem match_pairs_to_quads :
    ∀ (k B : ℕ) (W : List ℕ) (apairs : List (ℕ × ℕ)) (bsums : List (ℕ × ℕ)),
      apairs.length = 2 * k → bsums.length = k →
      (∀ s ∈ bsums, s.1 + s.2 = B) →
      (apairs.map fun p => W.getD p.1 0 + W.getD p.2 0).Perm
        (bsums.flatMap fun s => [s.1, s.2]) →
      ∃ quads : List (List ℕ),
        (∀ q ∈ quads, q.length = 4 ∧ q.sum = B) ∧
        quads.flatten.Perm ((apairs.flatMap fun p => [p.1, p.2]).map (W.getD · 0)) := by
  intro k
  induction k with
  | zero =>
    intro B W apairs bsums ha hb _ _
    have ha0 : apairs = [] := List.eq_nil_of_length_eq_zero ha
    subst ha0
    exact ⟨[], by simp, List.Perm.refl _⟩
  | succ k ih =>
    intro B W apairs bsums ha hb hsum hperm
    rcases bsums with _ | ⟨⟨s1, s2⟩, bs⟩; · simp at hb
    have hs12 : s1 + s2 = B := hsum (s1, s2) List.mem_cons_self
    have hs1_mem : s1 ∈ apairs.map (fun p => W.getD p.1 0 + W.getD p.2 0) :=
      hperm.mem_iff.mpr (by simp)
    obtain ⟨p1, hp1, heq1⟩ := List.mem_map.mp hs1_mem
    obtain ⟨l1, r1, rfl⟩ := List.append_of_mem hp1
    have hmid1 : (p1 :: (l1 ++ r1)).Perm (l1 ++ p1 :: r1) := List.perm_middle.symm
    have hperm1 : ((l1 ++ r1).map fun p => W.getD p.1 0 + W.getD p.2 0).Perm
        (s2 :: bs.flatMap fun s => [s.1, s.2]) := by
      refine List.Perm.cons_inv (a := s1) ?_
      have h0 := (hmid1.map (fun p => W.getD p.1 0 + W.getD p.2 0)).trans hperm
      rw [List.map_cons, heq1] at h0; exact h0
    have hs2_mem : s2 ∈ (l1 ++ r1).map (fun p => W.getD p.1 0 + W.getD p.2 0) :=
      hperm1.mem_iff.mpr List.mem_cons_self
    obtain ⟨p2, hp2, heq2⟩ := List.mem_map.mp hs2_mem
    obtain ⟨l2, r2, hlr⟩ := List.append_of_mem hp2
    have hmid2 : (p2 :: (l2 ++ r2)).Perm (l1 ++ r1) := hlr ▸ List.perm_middle.symm
    have hperm2 : ((l2 ++ r2).map fun p => W.getD p.1 0 + W.getD p.2 0).Perm
        (bs.flatMap fun s => [s.1, s.2]) := by
      refine List.Perm.cons_inv (a := s2) ?_
      have h0 := (hmid2.map (fun p => W.getD p.1 0 + W.getD p.2 0)).trans hperm1
      rw [List.map_cons, heq2] at h0; exact h0
    have hlen_rest : (l2 ++ r2).length = 2 * k := by
      have := hmid1.length_eq; have := hmid2.length_eq; simp at ha this ⊢; omega
    obtain ⟨qs, hqs, hqperm⟩ := ih B W (l2 ++ r2) bs hlen_rest (by simp at hb; omega)
      (fun s hs => hsum s (List.mem_cons_of_mem _ hs)) hperm2
    let q0 : List ℕ := [W.getD p1.1 0, W.getD p1.2 0, W.getD p2.1 0, W.getD p2.2 0]
    refine ⟨q0 :: qs, fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨rfl, ?_⟩
        simp only [q0, List.sum_cons, List.sum_nil]; omega
      · exact hqs q hq
    · have hap : (p1 :: p2 :: (l2 ++ r2)).Perm (l1 ++ p1 :: r1) :=
        (hmid2.cons p1).trans hmid1
      have hfl_perm : ∀ {xs ys : List (ℕ × ℕ)}, xs.Perm ys →
          (xs.flatMap fun p => [p.1, p.2]).Perm (ys.flatMap fun p => [p.1, p.2]) := by
        intro xs ys hp; induction hp with
        | nil => exact List.Perm.refl _
        | cons p _ ihp => exact ihp.append_left [p.1, p.2]
        | swap a b rest =>
          simp only [List.flatMap_cons]
          exact ((List.perm_append_comm (l₁ := [b.1, b.2]) (l₂ := [a.1, a.2])).append_right _)
            |> fun h => by simpa [List.append_assoc] using h
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      rw [List.flatten_cons]
      have hstep : (q0 ++ ((l2 ++ r2).flatMap fun p => [p.1, p.2]).map (W.getD · 0)) =
          ((p1 :: p2 :: (l2 ++ r2)).flatMap fun p => [p.1, p.2]).map (W.getD · 0) := by
        simp [q0]
      exact (hqperm.append_left q0).trans (hstep ▸ (hfl_perm hap).map (W.getD · 0))

/-- Correctness of `fourToThreePartition`. -/
theorem fourToThreePartition_mem_iff (I : List ℕ × ℕ) :
    fourToThreePartition I ∈ UnaryThreePartition ↔ I ∈ UnaryFourPartition := by
  rcases I with ⟨W, B⟩
  unfold fourToThreePartition
  dsimp only []
  set n := W.length
  set k := n / 4
  have hwsum : (W.map List.range).flatten.length = W.sum := (sum_list_unary W).symm
  by_cases hg : (decide (1 ≤ k) && decide (n = 4 * k) &&
      decide ((W.map List.range).flatten.length = k * B) && decide (4 ≤ B) &&
      W.all (fun w => decide (B < 5 * w) && decide (3 * w < B))) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hwsum, and_assoc] at hg
    obtain ⟨hk1, hn4, hsum, hB4, hbd⟩ := hg
    let ps := upperPairs n
    have hps_len : ps.length = 8 * k * k - 2 * k := by
      dsimp [ps]; rw [hn4]; exact length_upperPairs_four k
    let items : List Item3 :=
      (List.range n).map Item3.alpha ++
      ps.map Item3.itemU ++
      ps.map Item3.itemUbar ++
      List.replicate (8 * k * k - 4 * k) Item3.itemF ++
      List.replicate k Item3.itemG
    let psum (p : ℕ × ℕ) : ℕ := W.getD p.1 0 + W.getD p.2 0
    let xOf : Item3 → ℕ
      | .alpha i => 40 * B + 32 * W.getD i 0 + 1
      | .itemU p => 80 * B - 32 * psum p - 2
      | .itemUbar p => 32 * B + 32 * psum p + 3
      | .itemF => 48 * B - 1
      | .itemG => 64 * B - 6
    set T := 160 * B
    have hout_eq : (((List.range n).map fun i => 40 * B + 32 * W.getD i 0 + 1) ++
        (ps.map fun p => 80 * B - 32 * (W.getD p.1 0 + W.getD p.2 0) - 2) ++
        (ps.map fun p => 32 * B + 32 * (W.getD p.1 0 + W.getD p.2 0) + 3) ++
        ((List.range (8 * k * k - 4 * k)).map fun _ => 48 * B - 1) ++
        ((List.range k).map fun _ => 64 * B - 6), 160 * B) = (items.map xOf, T) := by
      refine Prod.ext ?_ rfl
      have rep_eq : ∀ (r : ℕ) (it : Item3),
          (List.range r).map (fun _ => xOf it) = (List.replicate r it).map xOf := by
        intro r it; apply List.ext_getElem (by simp); simp
      dsimp only [items]
      simp only [List.map_append, ← rep_eq, List.map_map, Function.comp_def]
      rfl
    rw [hout_eq]
    have hw_i : ∀ i < n, B < 5 * W.getD i 0 ∧ 3 * W.getD i 0 < B := by
      intro i hi
      have hm : W.getD i 0 ∈ W := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact hbd _ hm
    have hitem_valid : ∀ it ∈ items,
        match it with
        | .alpha i => i < n
        | .itemU p | .itemUbar p => p.1 < p.2 ∧ p.2 < n
        | .itemF | .itemG => True := by
      intro it hit
      simp only [items, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at hit
      rcases hit with ((((⟨i, hi, rfl⟩ | ⟨⟨a, b⟩, hp, rfl⟩) | ⟨⟨a, b⟩, hp, rfl⟩) |
        ⟨-, rfl⟩) | ⟨-, rfl⟩)
      · exact hi
      · exact (mem_upperPairs n a b).mp hp
      · exact (mem_upperPairs n a b).mp hp
      · trivial
      · trivial
    have hstrict : ∀ e ∈ items.map xOf, T < 4 * e ∧ 2 * e < T := by
      intro e he
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp he
      have hv := hitem_valid it hit
      cases it with
      | alpha i =>
        obtain ⟨h1, h2⟩ := hw_i i hv
        dsimp [xOf, T]; omega
      | itemU p =>
        obtain ⟨h1a, h2a⟩ := hw_i p.1 (by omega)
        obtain ⟨h1b, h2b⟩ := hw_i p.2 hv.2
        dsimp [xOf, psum, T]; omega
      | itemUbar p =>
        obtain ⟨h1a, h2a⟩ := hw_i p.1 (by omega)
        obtain ⟨h1b, h2b⟩ := hw_i p.2 hv.2
        dsimp [xOf, psum, T]; omega
      | itemF => dsimp [xOf, T]; omega
      | itemG => dsimp [xOf, T]; omega
    have hmod8 : ∀ it ∈ items, (xOf it) % 8 =
        match it with
        | .alpha _ => 1 | .itemU _ => 6 | .itemUbar _ => 3 | .itemF => 7 | .itemG => 2 := by
      intro it hit
      have hv := hitem_valid it hit
      cases it with
      | alpha i => dsimp [xOf]; omega
      | itemU p =>
        obtain ⟨_, h2a⟩ := hw_i p.1 (by omega)
        obtain ⟨_, h2b⟩ := hw_i p.2 hv.2
        dsimp [xOf, psum]; omega
      | itemUbar p => dsimp [xOf, psum]; omega
      | itemF => dsimp [xOf]; omega
      | itemG => dsimp [xOf]; omega
    have perm_lift : ∀ {α β : Type} (f : α → β) (xs : List α) (gss : List (List β)),
        gss.flatten.Perm (xs.map f) →
        ∃ hss : List (List α), hss.map (List.map f) = gss ∧ hss.flatten.Perm xs := by
      have sp : ∀ {α β : Type} (f : α → β) (xs : List α) (l1 l2 : List β),
          (l1 ++ l2).Perm (xs.map f) →
          ∃ x1 x2 : List α, x1.map f = l1 ∧ l2.Perm (x2.map f) ∧ (x1 ++ x2).Perm xs := by
        intro α β f xs l1; induction l1 generalizing xs with
        | nil => intro l2 hp; exact ⟨[], xs, rfl, hp, List.Perm.refl _⟩
        | cons b bs ih =>
          intro l2 hp
          have hmem : b ∈ xs.map f := hp.mem_iff.mp (by simp)
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨p1, p2, rfl⟩ := List.append_of_mem ha
          have hxsp : (a :: (p1 ++ p2)).Perm (p1 ++ a :: p2) := List.perm_middle.symm
          have hp' : (bs ++ l2).Perm ((p1 ++ p2).map f) :=
            List.Perm.cons_inv (a := f a) (by simpa using hp.trans (hxsp.symm.map f))
          obtain ⟨x1, x2, h1, h2, h3⟩ := ih (p1 ++ p2) l2 hp'
          exact ⟨a :: x1, x2, by simp [h1], h2, (h3.cons a).trans hxsp⟩
      intro α β f xs gss; induction gss generalizing xs with
      | nil =>
        intro hp
        have hlen := hp.length_eq
        simp only [List.flatten_nil, List.length_nil, List.length_map] at hlen
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
        subst hxs; exact ⟨[], rfl, List.Perm.refl _⟩
      | cons g gs ih =>
        intro hp; rw [List.flatten_cons] at hp
        obtain ⟨x1, x2, h1, h2, h3⟩ := sp f xs g gs.flatten hp
        obtain ⟨hs, hmap, hfl⟩ := ih x2 h2
        exact ⟨x1 :: hs, by simp [h1, hmap],
          by rw [List.flatten_cons]; exact (hfl.append_left x1).trans h3⟩
    constructor
    · -- Soundness: 3-partition → 4-partition
      rintro ⟨-, -, triples, htr, hperm⟩
      refine ⟨⟨k, hk1, hn4, hsum⟩, hB4, hbd, ?_⟩
      obtain ⟨itrs, rfl, hiperm⟩ := perm_lift xOf items triples hperm
      have hitr : ∀ tr ∈ itrs, tr.length = 3 ∧ (tr.map xOf).sum = T := fun tr h =>
        by simpa using htr (tr.map xOf) (List.mem_map_of_mem h)
      -- Classify every triple into one of the three valid shapes!
      have classify : ∀ tr ∈ itrs,
          (∃ a b p, tr.Perm [.alpha a, .alpha b, .itemU p] ∧
            W.getD a 0 + W.getD b 0 = psum p) ∨
          (∃ q1 q2, tr.Perm [.itemG, .itemUbar q1, .itemUbar q2] ∧
            psum q1 + psum q2 = B) ∨
          (∃ p q, tr.Perm [.itemF, .itemU p, .itemUbar q] ∧ psum p = psum q) := by
        intro tr htrm
        obtain ⟨hlen, htsum⟩ := hitr tr htrm
        have htr3 : ∃ x1 x2 x3, tr = [x1, x2, x3] := by
          rcases tr with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩
          exacts [absurd hlen (by simp), absurd hlen (by simp), absurd hlen (by simp),
            ⟨x1, x2, x3, rfl⟩, absurd hlen (by simp)]
        rcases htr3 with ⟨x1, x2, x3, rfl⟩
        clear hlen
        have m1 : x1 ∈ items := hiperm.mem_iff.mp (List.mem_flatten_of_mem htrm (by simp))
        have m2 : x2 ∈ items := hiperm.mem_iff.mp (List.mem_flatten_of_mem htrm (by simp))
        have m3 : x3 ∈ items := hiperm.mem_iff.mp (List.mem_flatten_of_mem htrm (by simp))
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at htsum
        have hm0 : (xOf x1 % 8 + xOf x2 % 8 + xOf x3 % 8) % 8 = 0 := by
          have : (xOf x1 + (xOf x2 + xOf x3)) % 8 = (160 * B) % 8 := congrArg (· % 8) htsum
          omega
        rw [hmod8 x1 m1, hmod8 x2 m2, hmod8 x3 m3] at hm0
        have u_pos : ∀ p, Item3.itemU p ∈ items → 32 * psum p + 2 < 80 * B := by
          intro p hp
          have hv := hitem_valid (.itemU p) hp
          obtain ⟨_, h2a⟩ := hw_i p.1 (by omega)
          obtain ⟨_, h2b⟩ := hw_i p.2 hv.2
          dsimp [psum]; omega
        have p132 : ∀ a b c : Item3, [a, b, c].Perm [a, c, b] :=
          fun a b c => List.Perm.cons a (List.Perm.swap _ _ _)
        have p213 : ∀ a b c : Item3, [a, b, c].Perm [b, a, c] :=
          fun a b c => List.Perm.swap _ _ _
        have p231 : ∀ a b c : Item3, [a, b, c].Perm [b, c, a] :=
          fun a b c => (List.Perm.swap _ _ _).trans (List.Perm.cons b (List.Perm.swap _ _ _))
        have p312 : ∀ a b c : Item3, [a, b, c].Perm [c, a, b] :=
          fun a b c => (List.Perm.cons a (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
        have p321 : ∀ a b c : Item3, [a, b, c].Perm [c, b, a] :=
          fun a b c => ((List.Perm.cons a (List.Perm.swap _ _ _)).trans
            (List.Perm.swap _ _ _)).trans (List.Perm.cons c (List.Perm.swap _ _ _))
        cases x1 <;> cases x2 <;> cases x3 <;> simp at hm0
        -- 3 permutations of `{alpha, alpha, itemU}`
        · left; refine ⟨_, _, _, List.Perm.refl _, ?_⟩
          have := u_pos _ m3; dsimp [xOf, T] at htsum; omega
        · left; refine ⟨_, _, _, p132 _ _ _, ?_⟩
          have := u_pos _ m2; dsimp [xOf, T] at htsum; omega
        · left; refine ⟨_, _, _, p231 _ _ _, ?_⟩
          have := u_pos _ m1; dsimp [xOf, T] at htsum; omega
        -- 6 permutations of `{itemF, itemU, itemUbar}`
        · right; right; refine ⟨_, _, p312 _ _ _, ?_⟩
          have := u_pos _ m1; dsimp [xOf, T] at htsum; omega
        · right; right; refine ⟨_, _, p213 _ _ _, ?_⟩
          have := u_pos _ m1; dsimp [xOf, T] at htsum; omega
        -- 3 permutations of `{itemG, itemUbar, itemUbar}` + remaining `{itemF, itemU, itemUbar}`
        · right; right; refine ⟨_, _, p321 _ _ _, ?_⟩
          have := u_pos _ m2; dsimp [xOf, T] at htsum; omega
        · right; left; refine ⟨_, _, p312 _ _ _, ?_⟩
          dsimp [xOf, T] at htsum; omega
        · right; right; refine ⟨_, _, p231 _ _ _, ?_⟩
          have := u_pos _ m3; dsimp [xOf, T] at htsum; omega
        · right; left; refine ⟨_, _, p213 _ _ _, ?_⟩
          dsimp [xOf, T] at htsum; omega
        · right; right; refine ⟨_, _, List.Perm.refl _, ?_⟩
          have := u_pos _ m2; dsimp [xOf, T] at htsum; omega
        · right; right; refine ⟨_, _, p132 _ _ _, ?_⟩
          have := u_pos _ m3; dsimp [xOf, T] at htsum; omega
        -- `{itemF, itemF, itemG}` (3 perms) — killed by `160 B - 8 ≠ 160 B`!
        · dsimp [xOf, T] at htsum; omega
        · dsimp [xOf, T] at htsum; omega
        · right; left; refine ⟨_, _, List.Perm.refl _, ?_⟩
          dsimp [xOf, T] at htsum; omega
        · dsimp [xOf, T] at htsum; omega
      -- Extract `apairs`, `bsums`, `u_sums1`, `u_sums3`, `ubar_sums3` by induction on `itrs`!
      have extract : ∀ l : List (List Item3),
          (∀ tr ∈ l,
            (∃ a b p, tr.Perm [.alpha a, .alpha b, .itemU p] ∧
              W.getD a 0 + W.getD b 0 = psum p) ∨
            (∃ q1 q2, tr.Perm [.itemG, .itemUbar q1, .itemUbar q2] ∧
              psum q1 + psum q2 = B) ∨
            (∃ p q, tr.Perm [.itemF, .itemU p, .itemUbar q] ∧ psum p = psum q)) →
          ∃ (apairs : List (ℕ × ℕ)) (bsums : List (ℕ × ℕ)) (c3 : List ℕ),
            (∀ s ∈ bsums, s.1 + s.2 = B) ∧
            bsums.length = l.flatten.count Item3.itemG ∧
            (apairs.flatMap fun p => [p.1, p.2]).Perm
              (l.flatten.filterMap fun it => match it with | .alpha i => some i | _ => none) ∧
            ((apairs.map fun p => W.getD p.1 0 + W.getD p.2 0) ++ c3).Perm
              (l.flatten.filterMap fun it =>
                match it with | .itemU p => some (psum p) | _ => none) ∧
            ((bsums.flatMap fun s => [s.1, s.2]) ++ c3).Perm
              (l.flatten.filterMap fun it =>
                match it with | .itemUbar q => some (psum q) | _ => none) := by
        intro l hl; induction l with
        | nil =>
          exact ⟨[], [], [], by simp, rfl, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _⟩
        | cons tr ls ih =>
          obtain ⟨ap, bs, c3, hbs, hbl, haP, huP, hubP⟩ :=
            ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          rw [List.flatten_cons, List.count_append, List.filterMap_append, List.filterMap_append,
            List.filterMap_append]
          let fA (it : Item3) : Option ℕ := match it with | .alpha i => some i | _ => none
          let fU (it : Item3) : Option ℕ := match it with | .itemU p => some (psum p) | _ => none
          let fUb (it : Item3) : Option ℕ :=
            match it with | .itemUbar q => some (psum q) | _ => none
          rcases hl tr List.mem_cons_self with
            ⟨a, b, p, hp, heq⟩ | ⟨q1, q2, hp, heq⟩ | ⟨p, q, hp, heq⟩
          · refine ⟨(a, b) :: ap, bs, c3, hbs, by rw [hbl, hp.count_eq]; simp, ?_, ?_, ?_⟩
            · have ht : [a, b].Perm (tr.filterMap fA) := hp.symm.filterMap fA
              exact ht.append haP
            · have ht : [psum p].Perm (tr.filterMap fU) := hp.symm.filterMap fU
              rw [List.map_cons, heq, List.cons_append]
              exact ht.append huP
            · have ht : ([] : List ℕ).Perm (tr.filterMap fUb) := hp.symm.filterMap fUb
              simpa only [List.nil_append] using ht.append hubP
          · refine ⟨ap, (psum q1, psum q2) :: bs, c3,
              fun s hs => by rcases List.mem_cons.mp hs with rfl | hs; exacts [heq, hbs s hs],
              by rw [List.length_cons, hbl, hp.count_eq]; simp [Nat.add_comm], ?_, ?_, ?_⟩
            · have ht : ([] : List ℕ).Perm (tr.filterMap fA) := hp.symm.filterMap fA
              simpa only [List.nil_append] using ht.append haP
            · have ht : ([] : List ℕ).Perm (tr.filterMap fU) := hp.symm.filterMap fU
              simpa only [List.nil_append] using ht.append huP
            · have ht : [psum q1, psum q2].Perm (tr.filterMap fUb) := hp.symm.filterMap fUb
              simpa only [List.flatMap_cons, List.append_assoc] using ht.append hubP
          · refine ⟨ap, bs, psum p :: c3, hbs, by rw [hbl, hp.count_eq]; simp, ?_, ?_, ?_⟩
            · have ht : ([] : List ℕ).Perm (tr.filterMap fA) := hp.symm.filterMap fA
              simpa only [List.nil_append] using ht.append haP
            · have h1 : ((ap.map fun r => W.getD r.1 0 + W.getD r.2 0) ++ psum p :: c3).Perm
                  (psum p :: ((ap.map fun r => W.getD r.1 0 + W.getD r.2 0) ++ c3)) :=
                List.perm_middle
              have ht : [psum p].Perm (tr.filterMap fU) := hp.symm.filterMap fU
              exact h1.trans (by simpa only [List.singleton_append] using ht.append huP)
            · have h1 : ((bs.flatMap fun s => [s.1, s.2]) ++ psum p :: c3).Perm
                  (psum q :: ((bs.flatMap fun s => [s.1, s.2]) ++ c3)) :=
                heq ▸ List.perm_middle
              have ht : [psum q].Perm (tr.filterMap fUb) := hp.symm.filterMap fUb
              exact h1.trans (by simpa only [List.singleton_append] using ht.append hubP)
      obtain ⟨apairs, bsums, c3, hbs, hbl, haP, huP, hubP⟩ := extract itrs classify
      have fm_zero : ∀ {α : Type} (l : List Item3) (f : Item3 → Option α),
          (∀ x ∈ l, f x = none) → l.filterMap f = [] := by
        intro α l f h; induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filterMap_cons, h x List.mem_cons_self]
          exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have fm_id : ∀ {α β : Type} (l : List α) (c : α → Item3) (f : Item3 → Option β)
          (g : α → β), (∀ a, f (c a) = some (g a)) → (l.map c).filterMap f = l.map g := by
        intro α β l c f g h; induction l with
        | nil => rfl
        | cons a as ih => rw [List.map_cons, List.filterMap_cons, h a, ih, List.map_cons]
      have hfm_alpha :
          (items.filterMap fun it => match it with | .alpha i => some i | _ => none) =
            List.range n := by
        dsimp only [items]
        simp only [List.filterMap_append]
        rw [fm_id (List.range n) Item3.alpha _ id (fun _ => rfl), List.map_id,
          fm_zero (ps.map Item3.itemU) _ (fun _ h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl),
          fm_zero (ps.map Item3.itemUbar) _ (fun _ h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl),
          fm_zero (List.replicate _ Item3.itemF) _ (fun x hx => by
            rw [List.eq_of_mem_replicate hx]),
          fm_zero (List.replicate _ Item3.itemG) _ (fun x hx => by
            rw [List.eq_of_mem_replicate hx])]
        simp only [List.append_nil]
      have hfm_u :
          (items.filterMap fun it => match it with | .itemU p => some (psum p) | _ => none) =
            ps.map psum := by
        dsimp only [items]
        simp only [List.filterMap_append]
        rw [fm_zero ((List.range n).map Item3.alpha) _ (fun _ h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl),
          fm_id ps Item3.itemU _ psum (fun _ => rfl),
          fm_zero (ps.map Item3.itemUbar) _ (fun _ h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl),
          fm_zero (List.replicate _ Item3.itemF) _ (fun x hx => by
            rw [List.eq_of_mem_replicate hx]),
          fm_zero (List.replicate _ Item3.itemG) _ (fun x hx => by
            rw [List.eq_of_mem_replicate hx])]
        simp only [List.nil_append, List.append_nil]
      have hfm_ub :
          (items.filterMap fun it => match it with | .itemUbar p => some (psum p) | _ => none) =
            ps.map psum := by
        dsimp only [items]
        simp only [List.filterMap_append]
        rw [fm_zero ((List.range n).map Item3.alpha) _ (fun _ h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl),
          fm_zero (ps.map Item3.itemU) _ (fun _ h => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl),
          fm_id ps Item3.itemUbar _ psum (fun _ => rfl),
          fm_zero (List.replicate _ Item3.itemF) _ (fun x hx => by
            rw [List.eq_of_mem_replicate hx]),
          fm_zero (List.replicate _ Item3.itemG) _ (fun x hx => by
            rw [List.eq_of_mem_replicate hx])]
        simp only [List.nil_append, List.append_nil]
      have hap_perm : (apairs.flatMap fun p => [p.1, p.2]).Perm (List.range n) :=
        haP.trans (hfm_alpha ▸ hiperm.filterMap _)
      have hap_len : apairs.length = 2 * k := by
        have h1 : (apairs.flatMap fun p => [p.1, p.2]).length = 2 * apairs.length := by
          rw [List.length_flatMap]; simp; ring
        have := hap_perm.length_eq
        rw [h1, List.length_range, hn4] at this; omega
      have hbs_len : bsums.length = k := by
        rw [hbl, hiperm.count_eq]
        dsimp only [items]
        simp only [List.count_append, List.count_replicate_self]
        rw [List.count_eq_zero_of_not_mem (show Item3.itemG ∉ (List.range n).map Item3.alpha
              by simp),
          List.count_eq_zero_of_not_mem (show Item3.itemG ∉ ps.map Item3.itemU by simp),
          List.count_eq_zero_of_not_mem (show Item3.itemG ∉ ps.map Item3.itemUbar by simp),
          List.count_eq_zero_of_not_mem (show Item3.itemG ∉ List.replicate _ Item3.itemF
              from fun h => by cases List.eq_of_mem_replicate h)]
        omega
      -- Multiset cancellation: `apairs_sums ++ c3 ~ ps.map psum ~ bsums_flat ++ c3`!
      have hsums_perm : (apairs.map fun p => W.getD p.1 0 + W.getD p.2 0).Perm
          (bsums.flatMap fun s => [s.1, s.2]) := by
        have h1 := huP.trans (hfm_u ▸ hiperm.filterMap _)
        have h2 := hubP.trans (hfm_ub ▸ hiperm.filterMap _)
        exact (List.perm_append_right_iff c3).mp (h1.trans h2.symm)
      obtain ⟨quads, hqs, hqp⟩ := match_pairs_to_quads k B W apairs bsums
        hap_len hbs_len hbs hsums_perm
      have hW_range : (List.range n).map (W.getD · 0) = W := by
        apply List.ext_getElem (by simp [n])
        intro i hi1 hi2; simp [List.getD_eq_getElem?_getD, hi2]
      have hap_w : ((apairs.flatMap fun p => [p.1, p.2]).map (W.getD · 0)).Perm W := by
        have := hap_perm.map (W.getD · 0)
        rwa [hW_range] at this
      exact ⟨quads, hqs, hqp.trans hap_w⟩
    · -- Completeness: 4-partition → 3-partition
      rintro ⟨-, -, -, quads, hqs, hqperm⟩
      have hW_range : W = (List.range n).map (W.getD · 0) := by
        apply List.ext_getElem (by simp [n])
        intro i hi1 hi2; simp [List.getD_eq_getElem?_getD, hi1]
      obtain ⟨iquads, rfl, hiqp⟩ := perm_lift (W.getD · 0) (List.range n) quads (hW_range ▸ hqperm)
      have hiq_spec : ∀ q ∈ iquads, q.length = 4 ∧ (q.map (W.getD · 0)).sum = B := fun q h =>
        by simpa using hqs (q.map (W.getD · 0)) (List.mem_map_of_mem h)
      have hiq_len : iquads.length = k := by
        have hfl : iquads.flatten.length = 4 * iquads.length := by
          rw [List.length_flatten, List.map_congr_left (fun q hq => (hiq_spec q hq).1),
            List.map_const', List.sum_replicate, smul_eq_mul]; ring
        have := hiqp.length_eq; rw [hfl, List.length_range, hn4] at this; omega
      have hnod_fl : iquads.flatten.Nodup := hiqp.nodup_iff.mpr List.nodup_range
      let ordPair (a b : ℕ) : ℕ × ℕ := if a < b then (a, b) else (b, a)
      let quadPairs (q : List ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
        (ordPair (q.getD 0 0) (q.getD 1 0), ordPair (q.getD 2 0) (q.getD 3 0))
      let usedPairs : List (ℕ × ℕ) := iquads.flatMap fun q => [(quadPairs q).1, (quadPairs q).2]
      let freePairs : List (ℕ × ℕ) := ps.filter (fun p => !decide (p ∈ usedPairs))
      have hused_sub : ∀ p ∈ usedPairs, p ∈ ps := by
        intro p hp
        obtain ⟨q, hqm, hpq⟩ := List.mem_flatMap.mp hp
        have hl := (hiq_spec q hqm).1
        have hqnod : q.Nodup := hnod_fl.sublist (by
          obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hqm
          simp only [List.flatten_append, List.flatten_cons]
          exact (List.sublist_append_left q l2.flatten).trans (List.sublist_append_right _ _))
        rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl
        have ha : a < n :=
          List.mem_range.mp (hiqp.mem_iff.mp (List.mem_flatten_of_mem hqm (by simp)))
        have hb : b < n :=
          List.mem_range.mp (hiqp.mem_iff.mp (List.mem_flatten_of_mem hqm (by simp)))
        have hc : c < n :=
          List.mem_range.mp (hiqp.mem_iff.mp (List.mem_flatten_of_mem hqm (by simp)))
        have hd : d < n :=
          List.mem_range.mp (hiqp.mem_iff.mp (List.mem_flatten_of_mem hqm (by simp)))
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hqnod).1 (by simp [h])
        have hcd : c ≠ d := fun h =>
          (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hqnod).2).2).1 (by simp [h])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl
        · simp only [quadPairs, ordPair, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]; split_ifs <;>
            exact (mem_upperPairs n _ _).mpr ⟨by omega, by omega⟩
        · simp only [quadPairs, ordPair, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]; split_ifs <;>
            exact (mem_upperPairs n _ _).mpr ⟨by omega, by omega⟩
      have hused_nodup : usedPairs.Nodup := by
        have hflat_nod : (usedPairs.flatMap fun p => [p.1, p.2]).Nodup := by
          have hp : (usedPairs.flatMap fun p => [p.1, p.2]).Perm iquads.flatten := by
            have aux : ∀ qs : List (List ℕ), (∀ q ∈ qs, q.length = 4) →
                ((qs.flatMap fun q => [(quadPairs q).1, (quadPairs q).2]).flatMap
                  fun p => [p.1, p.2]).Perm qs.flatten := by
              intro qs h4; induction qs with
              | nil => exact List.Perm.refl _
              | cons q qs ih =>
                have hl := h4 q List.mem_cons_self
                rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl
                have p_ord : ∀ u v, [(ordPair u v).1, (ordPair u v).2].Perm [u, v] := by
                  intro u v; dsimp [ordPair]; split_ifs
                  · exact List.Perm.refl _
                  · exact List.Perm.swap _ _ _
                simp only [List.flatMap_cons, List.flatMap_append, List.flatten_cons,
                  quadPairs, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD_some]
                exact ((p_ord a b).append (p_ord c d)).append
                  (ih (fun r hr => h4 r (List.mem_cons_of_mem _ hr)))
            exact aux iquads (fun q hq => (hiq_spec q hq).1)
          exact hp.nodup_iff.mpr hnod_fl
        rw [List.nodup_iff_injective_get]
        intro i j hij
        have hij' : usedPairs[i.val] = usedPairs[j.val] := by simpa using hij
        by_contra hne
        have hi2 : 2 * i.val < (usedPairs.flatMap fun p => [p.1, p.2]).length := by
          have : (usedPairs.flatMap fun p => [p.1, p.2]).length = 2 * usedPairs.length := by
            rw [List.length_flatMap]; simp; ring
          omega
        have hj2 : 2 * j.val < (usedPairs.flatMap fun p => [p.1, p.2]).length := by
          have : (usedPairs.flatMap fun p => [p.1, p.2]).length = 2 * usedPairs.length := by
            rw [List.length_flatMap]; simp; ring
          omega
        have hget : ∀ (l : List (ℕ × ℕ)) (r : ℕ) (hr : r < l.length)
            (hr2 : 2 * r < (l.flatMap fun p => [p.1, p.2]).length),
            (l.flatMap fun p => [p.1, p.2])[2 * r]'hr2 = (l[r]'hr).1 := by
          intro l; induction l with
          | nil => intro _ hr; exact absurd hr (by simp)
          | cons p ls ih =>
            intro r hr hr2
            cases r with
            | zero => simp
            | succ r =>
              simp only [List.flatMap_cons]
              rw [List.getElem_append_right (by simp)]
              simpa [show 2 * (r + 1) - 2 = 2 * r by omega] using
                ih r (by simp only [List.length_cons] at hr; omega)
                  (by rw [List.flatMap_cons, List.length_append] at hr2
                      change 2 * (r + 1) < 2 + _ at hr2; omega)
        have heq := (hget usedPairs i.val i.isLt hi2).trans
          ((congrArg Prod.fst hij').trans (hget usedPairs j.val j.isLt hj2).symm)
        have hfeq : (⟨2 * i.val, hi2⟩ : Fin (usedPairs.flatMap fun p => [p.1, p.2]).length) =
            ⟨2 * j.val, hj2⟩ :=
          (List.nodup_iff_injective_get.mp hflat_nod) (by simpa [List.get_eq_getElem] using heq)
        have hveq : 2 * i.val = 2 * j.val := congrArg Fin.val hfeq
        exact hne (Fin.ext (by omega))
      have hps_perm : (usedPairs ++ freePairs).Perm ps := by
        have h1 : ((ps.filter (fun p => decide (p ∈ usedPairs))) ++ freePairs).Perm ps :=
          List.filter_append_perm (fun p => decide (p ∈ usedPairs)) ps
        have h2 : usedPairs.Perm (ps.filter (fun p => decide (p ∈ usedPairs))) := by
          rw [List.perm_ext_iff_of_nodup hused_nodup ((nodup_upperPairs n).filter _)]
          intro p; simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => ⟨hused_sub p h, h⟩, fun h => h.2⟩
        exact (h2.append_right freePairs).trans h1
      have hused_len : usedPairs.length = 2 * k := by
        dsimp [usedPairs]; rw [List.length_flatMap]; simp [hiq_len]; ring
      have hfree_len : freePairs.length = 8 * k * k - 4 * k := by
        have := hps_perm.length_eq; rw [List.length_append, hused_len, hps_len] at this; omega
      let itrs : List (List Item3) :=
        (iquads.flatMap fun q =>
          let (p1, p2) := quadPairs q
          [[.alpha p1.1, .alpha p1.2, .itemU p1],
           [.alpha p2.1, .alpha p2.2, .itemU p2],
           [.itemG, .itemUbar p1, .itemUbar p2]]) ++
        (freePairs.map fun p => [.itemF, .itemU p, .itemUbar p])
      have hitrs_spec : ∀ tr ∈ itrs, tr.length = 3 ∧ (tr.map xOf).sum = T := by
        have u_pos : ∀ p ∈ ps, 32 * psum p + 2 < 80 * B := by
          intro p hp
          have hv := (mem_upperPairs n p.1 p.2).mp hp
          obtain ⟨_, h2a⟩ := hw_i p.1 (by omega)
          obtain ⟨_, h2b⟩ := hw_i p.2 hv.2
          dsimp [psum]; omega
        intro tr htrm
        simp only [itrs, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map] at htrm
        rcases htrm with ⟨q, hqm, rfl | rfl | rfl⟩ | ⟨p, hp, rfl⟩
        · have hp1 : (quadPairs q).1 ∈ ps :=
            hused_sub _ (List.mem_flatMap.mpr ⟨q, hqm, by simp⟩)
          have hu1 := u_pos _ hp1
          dsimp only [psum] at hu1
          refine ⟨rfl, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xOf, psum, T]
          omega
        · have hp2 : (quadPairs q).2 ∈ ps :=
            hused_sub _ (List.mem_flatMap.mpr ⟨q, hqm, by simp⟩)
          have hu2 := u_pos _ hp2
          dsimp only [psum] at hu2
          refine ⟨rfl, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xOf, psum, T]
          omega
        · obtain ⟨hl, hqB⟩ := hiq_spec q hqm
          rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl
          have hqB' : W.getD a 0 + W.getD b 0 + W.getD c 0 + W.getD d 0 = B := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero] at hqB
            omega
          have hpsB : psum (quadPairs [a, b, c, d]).1 + psum (quadPairs [a, b, c, d]).2 = B := by
            have h1 : psum (ordPair a b) = W.getD a 0 + W.getD b 0 := by
              by_cases h : a < b <;> simp only [ordPair, h, ↓reduceIte,
                psum]; exact Nat.add_comm _ _
            have h2 : psum (ordPair c d) = W.getD c 0 + W.getD d 0 := by
              by_cases h : c < d <;> simp only [ordPair, h, ↓reduceIte,
                psum]; exact Nat.add_comm _ _
            have hq1 : (quadPairs [a, b, c, d]).1 = ordPair a b := by
              simp [quadPairs, List.getD_eq_getElem?_getD]
            have hq2 : (quadPairs [a, b, c, d]).2 = ordPair c d := by
              simp [quadPairs, List.getD_eq_getElem?_getD]
            rw [hq1, hq2, h1, h2]; omega
          refine ⟨rfl, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xOf, T]
          omega
        · have hpp : p ∈ ps := (List.mem_filter.mp hp).1
          have := u_pos _ hpp
          refine ⟨rfl, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xOf, T]
          omega
      have hitrs_perm : itrs.flatten.Perm items := by
        rw [List.perm_iff_count]
        have halpha_perm : (usedPairs.flatMap fun p => [p.1, p.2]).Perm (List.range n) := by
          have aux : ∀ qs : List (List ℕ), (∀ q ∈ qs, q.length = 4) →
              ((qs.flatMap fun q => [(quadPairs q).1, (quadPairs q).2]).flatMap
                fun p => [p.1, p.2]).Perm qs.flatten := by
            intro qs h4; induction qs with
            | nil => exact List.Perm.refl _
            | cons q qs ih =>
              have hl := h4 q List.mem_cons_self
              rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl
              have p_ord : ∀ u v, [(ordPair u v).1, (ordPair u v).2].Perm [u, v] := by
                intro u v; dsimp [ordPair]; split_ifs
                · exact List.Perm.refl _
                · exact List.Perm.swap _ _ _
              simp only [List.flatMap_cons, List.flatMap_append, List.flatten_cons,
                quadPairs, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]
              exact ((p_ord a b).append (p_ord c d)).append
                (ih (fun r hr => h4 r (List.mem_cons_of_mem _ hr)))
          exact (aux iquads (fun q hq => (hiq_spec q hq).1)).trans hiqp
        have cz_map : ∀ {α : Type} (l : List α) (f : α → Item3) (y : Item3),
            (∀ a, f a ≠ y) → (l.map f).count y = 0 := fun l f y hf =>
          List.count_eq_zero_of_not_mem (by simp [hf])
        have cz_rep : ∀ (r : ℕ) (a y : Item3), a ≠ y → (List.replicate r a).count y = 0 :=
          fun r a y h => List.count_eq_zero_of_not_mem fun hm =>
            h (List.eq_of_mem_replicate hm).symm
        intro x
        dsimp only [itrs, items]
        simp only [List.flatten_append, List.count_append]
        cases x with
        | alpha i =>
          have h1 : ∀ qs : List (List ℕ),
              ((qs.flatMap fun q =>
                let p := quadPairs q
                [[Item3.alpha p.1.1, .alpha p.1.2, .itemU p.1],
                 [.alpha p.2.1, .alpha p.2.2, .itemU p.2],
                 [.itemG, .itemUbar p.1, .itemUbar p.2]]).flatten).count (.alpha i) =
              (((qs.flatMap fun q => [(quadPairs q).1, (quadPairs q).2]).flatMap
                fun p => [p.1, p.2]).map Item3.alpha).count (.alpha i) := by
            intro qs; induction qs with
            | nil => rfl
            | cons q qs ih =>
              rw [List.flatMap_cons, List.flatten_append, List.count_append, ih,
                List.flatMap_cons, List.flatMap_append, List.map_append, List.count_append]
              congr 1
          have h2 : ((freePairs.map fun r => [Item3.itemF, .itemU r, .itemUbar r]).flatten).count
              (.alpha i) = 0 :=
            List.count_eq_zero_of_not_mem (by simp)
          rw [h1, (halpha_perm.map Item3.alpha).count_eq, h2,
            cz_map ps Item3.itemU _ (by simp), cz_map ps Item3.itemUbar _ (by simp),
            cz_rep _ Item3.itemF _ (by simp), cz_rep _ Item3.itemG _ (by simp)]
        | itemU p =>
          have h1 : ∀ qs : List (List ℕ),
              ((qs.flatMap fun q =>
                let r := quadPairs q
                [[Item3.alpha r.1.1, .alpha r.1.2, .itemU r.1],
                 [.alpha r.2.1, .alpha r.2.2, .itemU r.2],
                 [.itemG, .itemUbar r.1, .itemUbar r.2]]).flatten).count (.itemU p) =
              ((qs.flatMap fun q => [(quadPairs q).1, (quadPairs q).2]).map
                Item3.itemU).count (.itemU p) := by
            intro qs; induction qs with
            | nil => rfl
            | cons q qs ih =>
              simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons,
                List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
                List.count_append, List.count_cons, List.count_nil, ih, beq_iff_eq,
                reduceCtorEq, ↓reduceIte]
              omega
          have h2 : ∀ fs : List (ℕ × ℕ),
              ((fs.map fun r => [Item3.itemF, .itemU r, .itemUbar r]).flatten).count (.itemU p) =
              (fs.map Item3.itemU).count (.itemU p) := by
            intro fs; induction fs with
            | nil => rfl
            | cons r fs ih =>
              simp only [List.map_cons, List.flatten_cons, List.count_append, ih,
                List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                Nat.zero_add, Nat.add_zero]
              omega
          rw [h1, h2, cz_map (List.range n) Item3.alpha _ (by simp),
            cz_map ps Item3.itemUbar _ (by simp),
            cz_rep _ Item3.itemF _ (by simp), cz_rep _ Item3.itemG _ (by simp)]
          have hp := (hps_perm.map Item3.itemU).count_eq (.itemU p)
          rw [List.map_append, List.count_append] at hp
          dsimp only [usedPairs] at hp
          omega
        | itemUbar p =>
          have h1 : ∀ qs : List (List ℕ),
              ((qs.flatMap fun q =>
                let r := quadPairs q
                [[Item3.alpha r.1.1, .alpha r.1.2, .itemU r.1],
                 [.alpha r.2.1, .alpha r.2.2, .itemU r.2],
                 [.itemG, .itemUbar r.1, .itemUbar r.2]]).flatten).count (.itemUbar p) =
              ((qs.flatMap fun q => [(quadPairs q).1, (quadPairs q).2]).map
                Item3.itemUbar).count (.itemUbar p) := by
            intro qs; induction qs with
            | nil => rfl
            | cons q qs ih =>
              simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons,
                List.flatten_nil, List.map_append, List.map_cons, List.map_nil,
                List.count_append, List.count_cons, List.count_nil, ih, beq_iff_eq,
                reduceCtorEq, ↓reduceIte]
              omega
          have h2 : ∀ fs : List (ℕ × ℕ),
              ((fs.map fun r => [Item3.itemF, .itemU r, .itemUbar r]).flatten).count
                (.itemUbar p) = (fs.map Item3.itemUbar).count (.itemUbar p) := by
            intro fs; induction fs with
            | nil => rfl
            | cons r fs ih =>
              simp only [List.map_cons, List.flatten_cons, List.count_append, ih,
                List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                Nat.zero_add, Nat.add_zero]
              omega
          rw [h1, h2, cz_map (List.range n) Item3.alpha _ (by simp),
            cz_map ps Item3.itemU _ (by simp),
            cz_rep _ Item3.itemF _ (by simp), cz_rep _ Item3.itemG _ (by simp)]
          have hp := (hps_perm.map Item3.itemUbar).count_eq (.itemUbar p)
          rw [List.map_append, List.count_append] at hp
          dsimp only [usedPairs] at hp
          omega
        | itemF =>
          have h1 : ∀ qs : List (List ℕ),
              ((qs.flatMap fun q =>
                let r := quadPairs q
                [[Item3.alpha r.1.1, .alpha r.1.2, .itemU r.1],
                 [.alpha r.2.1, .alpha r.2.2, .itemU r.2],
                 [.itemG, .itemUbar r.1, .itemUbar r.2]]).flatten).count .itemF = 0 := by
            intro qs
            refine List.count_eq_zero_of_not_mem ?_
            simp only [List.mem_flatten, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false]
            rintro ⟨_, ⟨_, -, rfl | rfl | rfl⟩, hm⟩ <;> exact absurd hm (by simp)
          have h2 : ∀ fs : List (ℕ × ℕ),
              ((fs.map fun r => [Item3.itemF, .itemU r, .itemUbar r]).flatten).count .itemF =
              fs.length := by
            intro fs; induction fs with
            | nil => rfl
            | cons r fs ih =>
              simp only [List.map_cons, List.flatten_cons, List.count_append, ih, List.count_cons,
                List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte, List.length_cons]
              omega
          rw [h1, h2, hfree_len, cz_map (List.range n) Item3.alpha _ (by simp),
            cz_map ps Item3.itemU _ (by simp), cz_map ps Item3.itemUbar _ (by simp),
            List.count_replicate_self, cz_rep _ Item3.itemG _ (by simp)]
          omega
        | itemG =>
          have h1 : ∀ qs : List (List ℕ),
              ((qs.flatMap fun q =>
                let r := quadPairs q
                [[Item3.alpha r.1.1, .alpha r.1.2, .itemU r.1],
                 [.alpha r.2.1, .alpha r.2.2, .itemU r.2],
                 [.itemG, .itemUbar r.1, .itemUbar r.2]]).flatten).count .itemG =
              qs.length := by
            intro qs; induction qs with
            | nil => rfl
            | cons q qs ih =>
              simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons,
                List.flatten_nil, List.count_append, List.count_cons, List.count_nil, ih,
                beq_iff_eq, reduceCtorEq, ↓reduceIte, List.length_cons]
              omega
          have h2 : ((freePairs.map fun r => [Item3.itemF, .itemU r, .itemUbar r]).flatten).count
              .itemG = 0 := List.count_eq_zero_of_not_mem (by simp)
          rw [h1, hiq_len, h2, cz_map (List.range n) Item3.alpha _ (by simp),
            cz_map ps Item3.itemU _ (by simp), cz_map ps Item3.itemUbar _ (by simp),
            cz_rep _ Item3.itemF _ (by simp), List.count_replicate_self]
          omega
      let triples := itrs.map (List.map xOf)
      have htr_perm : triples.flatten.Perm (items.map xOf) := by
        have hfl : ∀ ls : List (List Item3), (ls.map (List.map xOf)).flatten = ls.flatten.map xOf :=
          fun ls => by
            induction ls with
            | nil => rfl
            | cons l ls ih =>
              rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
        rw [hfl itrs]; exact hitrs_perm.map xOf
      have htr_len : triples.length = 8 * k * k - k := by
        simp only [triples, itrs, List.length_map, List.length_append, List.length_flatMap,
          List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul, hiq_len, hfree_len]
        have : 8 * k ≤ 8 * k * k := by nlinarith
        omega
      have htr_spec : ∀ tr ∈ triples, tr.length = 3 ∧ tr.sum = T := by
        intro tr htr
        obtain ⟨itr, hitr, rfl⟩ := List.mem_map.mp htr
        exact ⟨by rw [List.length_map, (hitrs_spec itr hitr).1], (hitrs_spec itr hitr).2⟩
      have htot_len : (items.map xOf).length = 3 * (8 * k * k - k) := by
        rw [← htr_perm.length_eq, List.length_flatten,
          List.map_congr_left (fun tr h => (htr_spec tr h).1),
          List.map_const', List.sum_replicate, smul_eq_mul, htr_len]; ring
      have htot_sum : (items.map xOf).sum = (8 * k * k - k) * T := by
        rw [← htr_perm.sum_eq, List.sum_flatten,
          List.map_congr_left (fun tr h => (htr_spec tr h).2),
          List.map_const', List.sum_replicate, smul_eq_mul, htr_len]
      have hm_pos : 1 ≤ 8 * k * k - k := by
        have : 8 * k ≤ 8 * k * k := by nlinarith
        omega
      exact ⟨⟨8 * k * k - k, hm_pos, htot_len, htot_sum⟩, hstrict, triples, htr_spec, htr_perm⟩
  · have hnot : (decide (1 ≤ k) && decide (n = 4 * k) &&
        decide ((W.map List.range).flatten.length = k * B) && decide (4 ≤ B) &&
        W.all (fun w => decide (B < 5 * w) && decide (3 * w < B))) = false :=
      Bool.eq_false_iff.mpr hg
    simp only [hnot, Bool.not_false, ↓reduceIte]
    refine ⟨fun h => False.elim (noThreePartition_not_mem h),
      fun ⟨⟨k', hk', hn', hs'⟩, hB', hbd', _⟩ => ?_⟩
    have hkeq : k = k' := by dsimp [k, n]; rw [hn']; omega
    subst hkeq
    refine False.elim (hg ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hwsum]
    exact ⟨⟨⟨⟨hk', hn'⟩, hs'⟩, hB'⟩, hbd'⟩

/-- **Polynomial-time reduction from Exact Cover by 3-Sets to Unary 3-Partition.** -/
theorem polyTimeReducible_ThreeExactCover_UnaryThreePartition :
    PolyTimeReducible encNatSetList encUnaryThreePartition ThreeExactCover UnaryThreePartition :=
  PolyTimeReducible.trans
    ⟨x3cToFourPartition, computableInPolyTime_x3cToFourPartition,
      fun C => (x3cToFourPartition_mem_iff C).symm⟩
    ⟨fourToThreePartition, computableInPolyTime_fourToThreePartition,
      fun I => (fourToThreePartition_mem_iff I).symm⟩

/-- **Strong NP-hardness of 3-Partition**: `UnaryThreePartition` is
$\mathrm{NP}$-hard even when all weights and the target sum are encoded in unary.
-/
theorem UnaryThreePartition_npHard : NPHard encUnaryThreePartition UnaryThreePartition :=
  ThreeExactCover_npHard.trans polyTimeReducible_ThreeExactCover_UnaryThreePartition

/-- **Strong NP-completeness of 3-Partition**: `UnaryThreePartition` is
$\mathrm{NP}$-complete when encoded in unary.
-/
theorem UnaryThreePartition_npComplete : NPComplete encUnaryThreePartition UnaryThreePartition :=
  ⟨UnaryThreePartition_mem_NP, UnaryThreePartition_npHard⟩

end Cslib.Complexity
