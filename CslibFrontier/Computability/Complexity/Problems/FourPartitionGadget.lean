/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Strong NP-Completeness of Unary 3-Partition and Unary 4-Partition

This module proves Garey and Johnson's strong $\mathrm{NP}$-completeness theorem for **3-Partition**
(and **4-Partition**) when all weights and the target bin sum are encoded in unary
(`UnaryThreePartition_npComplete`, `UnaryFourPartition_npComplete`), by a two-stage polynomial-time
many-one reduction from Exact Cover by 3-Sets (`Cslib.Complexity.ThreeExactCover`):

1. `ThreeExactCover` $\le_p$ `UnaryFourPartition`: mixed-radix encoding in seven digits combining
   element-index selection gadgets with degree-$3$ Newton power sums $\sigma_r(x, y, z) =
   \bar x^r + \bar y^r + \bar z^r$ ($r = 1, 2, 3$), producing $8t$ weights strictly in
   $(B_4 / 5, B_4 / 3)$ with $B_4 = O((N + t)^7)$.
2. `UnaryFourPartition` $\le_p$ `UnaryThreePartition`: modular pair-sum splitting modulo $8$ with
   target $T = 160 B_4$, producing $24 k^2 - 3 k$ weights strictly in $(T / 4, T / 2)$ summing to
   $(8 k^2 - k) T$.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ## Problem definitions and unary encodings -/

/-- Unary encoding of a 3-partition or 4-partition instance `(E, B)`: a list of natural numbers in
unary paired with the target sum `B` in unary. -/
abbrev encUnaryThreePartition : List ℕ × ℕ ↪ List Bool :=
  encPair (encList encUnary) encUnary

/-- **Unary 4-Partition**: pairs `(W, B)` of $4k$ integers ($k \ge 1$, $B \ge 4$) strictly between
$B / 5$ and $B / 3$ with total sum $k B$ that can be partitioned into $k$ quadruples each summing to
$B$. -/
@[expose]
def UnaryFourPartition : Set (List ℕ × ℕ) :=
  {I | (∃ k : ℕ, 1 ≤ k ∧ I.1.length = 4 * k ∧ I.1.sum = k * I.2) ∧
    4 ≤ I.2 ∧ (∀ w ∈ I.1, I.2 < 5 * w ∧ 3 * w < I.2) ∧
    ∃ quads : List (List ℕ), (∀ q ∈ quads, q.length = 4 ∧ q.sum = I.2) ∧
      quads.flatten.Perm I.1}

/-- **Unary 3-Partition**: pairs `(E, B)` of $3m$ positive integers
($m \ge 1$) strictly between $B / 4$ and $B / 2$ with total sum $m B$ that can be partitioned into
$m$ triples each summing to $B$.
-/
@[expose]
def UnaryThreePartition : Set (List ℕ × ℕ) :=
  {I | (∃ m : ℕ, 1 ≤ m ∧ I.1.length = 3 * m ∧ I.1.sum = m * I.2) ∧
    (∀ e ∈ I.1, I.2 < 4 * e ∧ 2 * e < I.2) ∧
    ∃ triples : List (List ℕ), (∀ t ∈ triples, t.length = 3 ∧ t.sum = I.2) ∧
      triples.flatten.Perm I.1}

/-- Fixed yes-instance `([1, 1, 1], 3)` of `UnaryThreePartition`. -/
@[expose]
def yesThreePartition : List ℕ × ℕ := ([1, 1, 1], 3)

/-- Fixed no-instance `([4, 4, 4, 4, 4, 6], 13)` of `UnaryThreePartition` (satisfies all strict
$(B/4, B/2)$ and sum constraints with $m = 2$, but no triple containing $6$ sums to $13$). -/
@[expose]
def noThreePartition : List ℕ × ℕ := ([4, 4, 4, 4, 4, 6], 13)

/-- `yesThreePartition` is a yes-instance of `UnaryThreePartition`. -/
theorem yesThreePartition_mem : yesThreePartition ∈ UnaryThreePartition := by
  refine ⟨⟨1, le_rfl, by decide, by decide⟩, by decide, ⟨[[1, 1, 1]], by decide, List.Perm.refl _⟩⟩

/-- `noThreePartition` is not in `UnaryThreePartition`. -/
theorem noThreePartition_not_mem : noThreePartition ∉ UnaryThreePartition := by
  rintro ⟨-, -, triples, htr, hperm⟩
  have hmem6 : (6 : ℕ) ∈ triples.flatten := hperm.mem_iff.mpr (by decide)
  obtain ⟨t, ht, h6t⟩ := List.mem_flatten.mp hmem6
  obtain ⟨hlen, hsum⟩ := htr t ht
  have hge4 : ∀ x ∈ t, 4 ≤ x := fun x hx => by
    have : x ∈ ([4, 4, 4, 4, 4, 6] : List ℕ) := hperm.mem_iff.mp (List.mem_flatten_of_mem ht hx)
    simp at this; omega
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have ha := hge4 a (by simp)
  have hb := hge4 b (by simp)
  have hc := hge4 c (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h6t
  simp only [noThreePartition, List.sum_cons, List.sum_nil] at hsum
  omega

/-- Fixed yes-instance `([2, 2, 2, 2], 8)` of `UnaryFourPartition`. -/
@[expose]
def yesFourPartition : List ℕ × ℕ := ([2, 2, 2, 2], 8)

/-- Fixed no-instance `([5, 5, 5, 5, 5, 5, 5, 7], 21)` of `UnaryFourPartition`. -/
@[expose]
def noFourPartition : List ℕ × ℕ := ([5, 5, 5, 5, 5, 5, 5, 7], 21)

/-- `yesFourPartition` is a yes-instance of `UnaryFourPartition`. -/
theorem yesFourPartition_mem : yesFourPartition ∈ UnaryFourPartition := by
  refine ⟨⟨1, le_rfl, by decide, by decide⟩, by decide, by decide,
    ⟨[[2, 2, 2, 2]], by decide, List.Perm.refl _⟩⟩

/-- `noFourPartition` is not in `UnaryFourPartition`. -/
theorem noFourPartition_not_mem : noFourPartition ∉ UnaryFourPartition := by
  rintro ⟨-, -, -, quads, hq, hperm⟩
  have hmem7 : (7 : ℕ) ∈ quads.flatten := hperm.mem_iff.mpr (by decide)
  obtain ⟨q, hqm, h7q⟩ := List.mem_flatten.mp hmem7
  obtain ⟨hlen, hsum⟩ := hq q hqm
  have hge5 : ∀ x ∈ q, 5 ≤ x := fun x hx => by
    have : x ∈ ([5, 5, 5, 5, 5, 5, 5, 7] : List ℕ) :=
      hperm.mem_iff.mp (List.mem_flatten_of_mem hqm hx)
    simp at this; omega
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have := hge5 a (by simp); have := hge5 b (by simp)
  have := hge5 c (by simp); have := hge5 d (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h7q
  simp only [noFourPartition, List.sum_cons, List.sum_nil] at hsum
  omega

/-! ## Unary witness decoding and membership in NP -/

/-- Total polynomial-time decoder for `encUnary`. -/
@[expose]
def decoderUnary : Decoder encUnary where
  decode w := w.length
  decode_enc n := by simp [encUnary_apply]
  computable := (by fun_prop : ComputableInPolyTime List.length encBits encUnary).exists_degree

/-- Unary-friendly sum of a list of natural numbers. -/
@[expose]
def unaryListSum (l : List ℕ) : ℕ :=
  (l.map List.range).flatten.length

/-- `unaryListSum l = l.sum`. -/
@[simp]
theorem unaryListSum_eq_sum (l : List ℕ) : unaryListSum l = l.sum := by
  unfold unaryListSum
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Boolean verifier check for fixed-size $k$-partition in unary. -/
@[expose]
def checkFixedPartition (k minB loMul hiMul : ℕ)
    (x : (List ℕ × ℕ) × List (List ℕ)) : Bool :=
  let E := x.1.1
  let B := x.1.2
  let gs := x.2
  let fl := gs.flatten
  decide (1 ≤ gs.length) && decide (minB ≤ B) &&
    E.all (fun e => decide (B < loMul * e) && decide (hiMul * e < B)) &&
    gs.all (fun g => decide (g.length = k) && decide (unaryListSum g = B)) &&
    (fl ++ E).all fun v =>
      decide ((fl.filter fun y => decide (y = v)).length =
        (E.filter fun y => decide (y = v)).length)

/-- `checkFixedPartition` is computable in polynomial time on unary encodings. -/
theorem computableInPolyTime_checkFixedPartition (k minB loMul hiMul : ℕ) :
    ComputableInPolyTime (checkFixedPartition k minB loMul hiMul)
      (encPair encUnaryThreePartition (encList (encList encUnary))) encBool := by
  unfold checkFixedPartition unaryListSum
  have hE : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) => x.1.1)
      (encPair encUnaryThreePartition (encList (encList encUnary))) (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) => x.1.2)
      (encPair encUnaryThreePartition (encList (encList encUnary))) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hgs : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) => x.2)
      (encPair encUnaryThreePartition (encList (encList encUnary)))
      (encList (encList encUnary)) :=
    ComputableInPolyTime.snd _ _
  have hfl : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) => x.2.flatten)
      (encPair encUnaryThreePartition (encList (encList encUnary))) (encList encUnary) := by
    have _ := hgs; fun_prop
  have h1 : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) =>
        decide (1 ≤ x.2.length) && decide (minB ≤ x.1.2))
      (encPair encUnaryThreePartition (encList (encList encUnary))) encBool := by
    have _ := hgs; have _ := hB; fun_prop
  have h2 : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) =>
        x.1.1.all fun e => decide (x.1.2 < loMul * e) && decide (hiMul * e < x.1.2))
      (encPair encUnaryThreePartition (encList (encList encUnary))) encBool :=
    ComputableInPolyTime.allWithInput hE (by
      have _ : ComputableInPolyTime (fun p : ((List ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1.2)
          (encPair (encPair encUnaryThreePartition (encList (encList encUnary))) encUnary)
          encUnary := hB.comp (ComputableInPolyTime.fst _ _)
      fun_prop)
  have h3 : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) =>
        x.2.all fun g =>
          decide (g.length = k) && decide ((g.map List.range).flatten.length = x.1.2))
      (encPair encUnaryThreePartition (encList (encList encUnary))) encBool :=
    ComputableInPolyTime.allWithInput hgs (by
      have _ : ComputableInPolyTime
          (fun p : ((List ℕ × ℕ) × List (List ℕ)) × List ℕ => p.1.1.2)
          (encPair (encPair encUnaryThreePartition (encList (encList encUnary)))
            (encList encUnary)) encUnary := hB.comp (ComputableInPolyTime.fst _ _)
      fun_prop)
  have h4 : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × List (List ℕ) =>
        (x.2.flatten ++ x.1.1).all fun v =>
          decide ((x.2.flatten.filter fun y => decide (y = v)).length =
            (x.1.1.filter fun y => decide (y = v)).length))
      (encPair encUnaryThreePartition (encList (encList encUnary))) encBool := by
    have hflE : ComputableInPolyTime
        (fun x : (List ℕ × ℕ) × List (List ℕ) => x.2.flatten ++ x.1.1)
        (encPair encUnaryThreePartition (encList (encList encUnary))) (encList encUnary) := by
      have _ := hfl; have _ := hE; fun_prop
    refine ComputableInPolyTime.allWithInput hflE ?_
    let EI := encPair encUnaryThreePartition (encList (encList encUnary))
    have hf1 : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ =>
          q.1.2.flatten.filter fun y => decide (y = q.2))
        (encPair EI encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWithInput
        (hfl.comp (ComputableInPolyTime.fst EI encUnary))
        (by dsimp [EI]; fun_prop)
    have hf2 : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ =>
          q.1.1.1.filter fun y => decide (y = q.2))
        (encPair EI encUnary) (encList encUnary) :=
      ComputableInPolyTime.filterWithInput
        (hE.comp (ComputableInPolyTime.fst EI encUnary))
        (by dsimp [EI]; fun_prop)
    dsimp [EI] at hf1 hf2; fun_prop
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

/-- Exact characterization of `checkFixedPartition`. -/
theorem checkFixedPartition_iff (k minB loMul hiMul : ℕ)
    (E : List ℕ) (B : ℕ) (gs : List (List ℕ)) :
    checkFixedPartition k minB loMul hiMul ((E, B), gs) = true ↔
      1 ≤ gs.length ∧ minB ≤ B ∧
      (∀ e ∈ E, B < loMul * e ∧ hiMul * e < B) ∧
      (∀ g ∈ gs, g.length = k ∧ g.sum = B) ∧
      gs.flatten.Perm E := by
  simp only [checkFixedPartition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_append, unaryListSum_eq_sum, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.perm_iff_count]
  have hcnt : ∀ (l : List ℕ) (v : ℕ),
      (l.filter fun y => decide (y = v)).length = l.count v := by
    intro l v
    rw [List.count_eq_length_filter]
    exact congrArg List.length (List.filter_congr fun y _ => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq])
  simp_rw [hcnt]
  constructor
  · intro h a
    by_cases ha : a ∈ gs.flatten ∨ a ∈ E
    · exact h a ha
    · rw [List.count_eq_zero_of_not_mem (fun h1 => ha (Or.inl h1)),
        List.count_eq_zero_of_not_mem (fun h2 => ha (Or.inr h2))]
  · intro h a _; exact h a

/-- Exact length bound on `encList (encList encUnary) gs` when `gs.flatten.Perm E`. -/
theorem length_encList_unary_groups_le {E : List ℕ} {B : ℕ} {gs : List (List ℕ)}
    (hgs : gs.length ≤ E.length) (hperm : gs.flatten.Perm E) :
    (encList (encList encUnary) gs).length ≤ 3 * (encUnaryThreePartition (E, B)).length := by
  have len1 : ∀ xs : List ℕ, (encList encUnary xs).length = 2 * xs.sum + xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih =>
      rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
        ih, List.sum_cons, List.length_cons]; omega
  have len2 : ∀ ys : List (List ℕ),
      (encList (encList encUnary) ys).length =
        4 * ys.flatten.sum + 2 * ys.flatten.length + ys.length := by
    intro ys; induction ys with
    | nil => simp
    | cons g ys ih =>
      rw [encList_cons, List.length_append, length_frame, len1 g, ih, List.flatten_cons,
        List.sum_append, List.length_append, List.length_cons]; omega
  have hEL : 2 * E.sum + E.length ≤ (encUnaryThreePartition (E, B)).length := by
    rw [← len1 E]
    simp only [encUnaryThreePartition, encPair_apply, List.length_append, length_frame]; omega
  rw [len2 gs, hperm.sum_eq, hperm.length_eq]; omega

/-- **Unary 3-Partition is in NP.** -/
theorem UnaryThreePartition_mem_NP : UnaryThreePartition ∈ NP encUnaryThreePartition := by
  let p : Polynomial ℕ := 3 * Polynomial.X
  refine mem_NP_of_check (p := p) (Decoder.list (Decoder.list decoderUnary))
    (computableInPolyTime_checkFixedPartition 3 0 4 2)
    (fun ⟨E, B⟩ gs hok => ?_) (fun ⟨E, B⟩ ⟨⟨m, hm, hlen, _⟩, hbd, gs, hgs, hperm⟩ => ?_)
  · obtain ⟨hpos, -, hbd, hgs, hperm⟩ := (checkFixedPartition_iff 3 0 4 2 E B gs).mp hok
    have hfl_len : gs.flatten.length = 3 * gs.length := by
      rw [List.length_flatten, List.map_congr_left (fun g hg => (hgs g hg).1),
        List.map_const', List.sum_replicate, smul_eq_mul]; ring
    have hfl_sum : gs.flatten.sum = gs.length * B := by
      rw [List.sum_flatten, List.map_congr_left (fun g hg => (hgs g hg).2),
        List.map_const', List.sum_replicate, smul_eq_mul]
    exact ⟨⟨gs.length, hpos, hperm.length_eq.symm.trans hfl_len,
      hperm.sum_eq.symm.trans hfl_sum⟩, hbd, gs, hgs, hperm⟩
  · have hfl_len : gs.flatten.length = 3 * gs.length := by
      rw [List.length_flatten, List.map_congr_left (fun g hg => (hgs g hg).1),
        List.map_const', List.sum_replicate, smul_eq_mul]; ring
    have hgs_eq : gs.length = m := by have := hperm.length_eq; omega
    refine ⟨gs, (checkFixedPartition_iff 3 0 4 2 E B gs).mpr
      ⟨by omega, Nat.zero_le _, hbd, hgs, hperm⟩, ?_⟩
    simpa [p] using length_encList_unary_groups_le (by omega) hperm

/-- **Unary 4-Partition is in NP.** -/
theorem UnaryFourPartition_mem_NP : UnaryFourPartition ∈ NP encUnaryThreePartition := by
  let p : Polynomial ℕ := 3 * Polynomial.X
  refine mem_NP_of_check (p := p) (Decoder.list (Decoder.list decoderUnary))
    (computableInPolyTime_checkFixedPartition 4 4 5 3)
    (fun ⟨E, B⟩ gs hok => ?_) (fun ⟨E, B⟩ ⟨⟨k, hk, hlen, _⟩, hB, hbd, gs, hgs, hperm⟩ => ?_)
  · obtain ⟨hpos, hB, hbd, hgs, hperm⟩ := (checkFixedPartition_iff 4 4 5 3 E B gs).mp hok
    have hfl_len : gs.flatten.length = 4 * gs.length := by
      rw [List.length_flatten, List.map_congr_left (fun g hg => (hgs g hg).1),
        List.map_const', List.sum_replicate, smul_eq_mul]; ring
    have hfl_sum : gs.flatten.sum = gs.length * B := by
      rw [List.sum_flatten, List.map_congr_left (fun g hg => (hgs g hg).2),
        List.map_const', List.sum_replicate, smul_eq_mul]
    exact ⟨⟨gs.length, hpos, hperm.length_eq.symm.trans hfl_len,
      hperm.sum_eq.symm.trans hfl_sum⟩, hB, hbd, gs, hgs, hperm⟩
  · have hfl_len : gs.flatten.length = 4 * gs.length := by
      rw [List.length_flatten, List.map_congr_left (fun g hg => (hgs g hg).1),
        List.map_const', List.sum_replicate, smul_eq_mul]; ring
    have hgs_eq : gs.length = k := by have := hperm.length_eq; omega
    refine ⟨gs, (checkFixedPartition_iff 4 4 5 3 E B gs).mpr ⟨by omega, hB, hbd, hgs, hperm⟩, ?_⟩
    simpa [p] using length_encList_unary_groups_le (by omega) hperm

/-! ## Newton's degree-3 power-sum identity and mixed-radix packing -/

private theorem newton_pair_perm {a₂ a₃ b₂ b₃ : ℕ}
    (h1 : a₂ + a₃ = b₂ + b₃) (h2 : a₂ ^ 2 + a₃ ^ 2 = b₂ ^ 2 + b₃ ^ 2) :
    [a₂, a₃].Perm [b₂, b₃] := by
  have hz1 : (a₂ : ℤ) + a₃ = (b₂ : ℤ) + b₃ := by exact_mod_cast h1
  have hz2 : (a₂ : ℤ) ^ 2 + (a₃ : ℤ) ^ 2 = (b₂ : ℤ) ^ 2 + (b₃ : ℤ) ^ 2 := by exact_mod_cast h2
  have hprod : 2 * ((b₂ : ℤ) - a₂) * ((b₂ : ℤ) - a₃) = 0 := by
    have hid : ∀ x u v : ℤ,
        2 * (x - u) * (x - v) = 2 * x ^ 2 - 2 * (u + v) * x + ((u + v) ^ 2 - (u ^ 2 + v ^ 2)) :=
      fun _ _ _ => by ring
    rw [hid, hz1, hz2, ← hid]; ring
  rcases mul_eq_zero.mp hprod with hab | hc
  · rcases mul_eq_zero.mp hab with h20 | ha
    · omega
    · have : b₂ = a₂ := by omega
      subst this
      have : b₃ = a₃ := by omega
      subst this; exact List.Perm.refl _
  · have : b₂ = a₃ := by omega
    subst this
    have : b₃ = a₂ := by omega
    subst this; exact List.Perm.swap _ _ _

/-- **Degree-3 Newton power-sum uniqueness**: two triples of natural numbers with the same sum,
sum of squares, and sum of cubes are permutations of one another. -/
theorem perm_triple_of_power_sums_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (h1 : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (h2 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2)
    (h3 : a₁ ^ 3 + a₂ ^ 3 + a₃ ^ 3 = b₁ ^ 3 + b₂ ^ 3 + b₃ ^ 3) :
    [a₁, a₂, a₃].Perm [b₁, b₂, b₃] := by
  have hz1 : (a₁ : ℤ) + a₂ + a₃ = (b₁ : ℤ) + b₂ + b₃ := by exact_mod_cast h1
  have hz2 : (a₁ : ℤ) ^ 2 + (a₂ : ℤ) ^ 2 + (a₃ : ℤ) ^ 2 =
      (b₁ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 + (b₃ : ℤ) ^ 2 := by exact_mod_cast h2
  have hz3 : (a₁ : ℤ) ^ 3 + (a₂ : ℤ) ^ 3 + (a₃ : ℤ) ^ 3 =
      (b₁ : ℤ) ^ 3 + (b₂ : ℤ) ^ 3 + (b₃ : ℤ) ^ 3 := by exact_mod_cast h3
  have hid : ∀ x u v w : ℤ,
      6 * (x - u) * (x - v) * (x - w) =
        6 * x ^ 3 - 6 * (u + v + w) * x ^ 2 +
          3 * ((u + v + w) ^ 2 - (u ^ 2 + v ^ 2 + w ^ 2)) * x -
          ((u + v + w) ^ 3 - 3 * (u + v + w) * (u ^ 2 + v ^ 2 + w ^ 2) +
            2 * (u ^ 3 + v ^ 3 + w ^ 3)) := fun _ _ _ => by intro; ring
  have hroot : 6 * ((b₁ : ℤ) - a₁) * ((b₁ : ℤ) - a₂) * ((b₁ : ℤ) - a₃) = 0 := by
    rw [hid, hz1, hz2, hz3, ← hid]; ring
  have hcases : b₁ = a₁ ∨ b₁ = a₂ ∨ b₁ = a₃ := by
    rcases mul_eq_zero.mp hroot with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · rcases mul_eq_zero.mp h1' with h6 | h1''
        · omega
        · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases hcases with rfl | rfl | rfl
  · exact (newton_pair_perm (by omega) (by omega)).cons b₁
  · have hp : [a₁, a₃].Perm [b₂, b₃] := newton_pair_perm (by omega) (by omega)
    exact (List.Perm.swap b₁ a₁ [a₃]).trans (hp.cons b₁)
  · have hp : [a₁, a₂].Perm [b₂, b₃] := newton_pair_perm (by omega) (by omega)
    have hrot : [a₁, a₂, b₁].Perm [b₁, a₁, a₂] :=
      (List.Perm.cons a₁ (List.Perm.swap b₁ a₂ [])).trans (List.Perm.swap b₁ a₁ [a₂])
    exact hrot.trans (hp.cons b₁)

/-- Seven-place mixed-radix digit tuple for the 4-Partition reduction. -/
structure Digit7 where
  /-- Digit 0 (linear power sum). -/
  d0 : ℕ
  /-- Digit 1 (quadratic power sum). -/
  d1 : ℕ
  /-- Digit 2 (cubic power sum). -/
  d2 : ℕ
  /-- Digit 3 (triple-pairing index). -/
  d3 : ℕ
  /-- Digit 4 (real/selected indicator). -/
  d4 : ℕ
  /-- Digit 5 (bin-type signature). -/
  d5 : ℕ
  /-- Digit 6 (cardinality guard). -/
  d6 : ℕ

/-- Componentwise addition of `Digit7`. -/
@[expose]
def Digit7.add (x y : Digit7) : Digit7 :=
  ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2, x.d3 + y.d3,
   x.d4 + y.d4, x.d5 + y.d5, x.d6 + y.d6⟩

/-- Mixed-radix evaluation of a `Digit7` tuple. -/
@[expose]
def pack7 (N t : ℕ) (x : Digit7) : ℕ :=
  let M0 := 12 * N + 8
  let M1 := 12 * N * N + 8
  let M2 := 12 * N * N * N + 8
  let M3 := 8 * t + 16
  let M4 := 16
  let M5 := 64
  x.d0 + M0 * (x.d1 + M1 * (x.d2 + M2 * (x.d3 + M3 * (x.d4 + M4 * (x.d5 + M5 * x.d6)))))

/-- Mixed-radix evaluation is additive. -/
theorem pack7_add (N t : ℕ) (x y : Digit7) :
    pack7 N t (x.add y) = pack7 N t x + pack7 N t y := by
  simp only [pack7, Digit7.add]; ring

/-- No-carry digit bounds for `pack7 N t`. -/
@[expose]
def Digit7.Bounded (N t : ℕ) (x : Digit7) : Prop :=
  x.d0 < 12 * N + 8 ∧ x.d1 < 12 * N * N + 8 ∧ x.d2 < 12 * N * N * N + 8 ∧
    x.d3 < 8 * t + 16 ∧ x.d4 < 16 ∧ x.d5 < 64

private theorem digit_step_inj {M a b p q : ℕ} (ha : a < M) (hb : b < M)
    (h : a + M * p = b + M * q) : a = b ∧ p = q := by
  have hmod : (a + M * p) % M = (b + M * q) % M := congrArg (· % M) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  subst hmod
  have hM : 0 < M := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)⟩

/-- Mixed-radix evaluation is injective on bounded digit tuples. -/
theorem pack7_injective {N t : ℕ} {x y : Digit7}
    (hx : x.Bounded N t) (hy : y.Bounded N t) (h : pack7 N t x = pack7 N t y) : x = y := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6⟩
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩ := hy
  obtain ⟨rfl, h⟩ := digit_step_inj hx0 hy0 h
  obtain ⟨rfl, h⟩ := digit_step_inj hx1 hy1 h
  obtain ⟨rfl, h⟩ := digit_step_inj hx2 hy2 h
  obtain ⟨rfl, h⟩ := digit_step_inj hx3 hy3 h
  obtain ⟨rfl, h⟩ := digit_step_inj hx4 hy4 h
  obtain ⟨rfl, rfl⟩ := digit_step_inj hx5 hy5 h
  rfl

/-- Leading-digit two-sided bounds on `pack7 N t`. -/
theorem pack7_bounds {N t : ℕ} {x : Digit7} (hx : x.Bounded N t) :
    let P6 := (12 * N + 8) * (12 * N * N + 8) * (12 * N * N * N + 8) * (8 * t + 16) * 16 * 64
    x.d6 * P6 ≤ pack7 N t x ∧ pack7 N t x < (x.d6 + 1) * P6 := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := hx
  set M0 := 12 * N + 8
  set M1 := 12 * N * N + 8
  set M2 := 12 * N * N * N + 8
  set M3 := 8 * t + 16
  have step_lt : ∀ {M d r k : ℕ}, d < M → r < k → d + M * r < M * k := by
    intro M d r k hd hr
    have h1 : r + 1 ≤ k := hr
    have h2 : M * (r + 1) ≤ M * k := Nat.mul_le_mul_left M h1
    linarith
  have h5 : x.d5 + 64 * x.d6 < 64 * (x.d6 + 1) := by omega
  have h4 := step_lt hx4 h5
  have h3 := step_lt hx3 h4
  have h2 := step_lt hx2 h3
  have h1 := step_lt hx1 h2
  have h0 := step_lt hx0 h1
  refine ⟨?_, ?_⟩
  · change x.d6 * (M0 * M1 * M2 * M3 * 16 * 64) ≤
      x.d0 + M0 * (x.d1 + M1 * (x.d2 + M2 * (x.d3 + M3 * (x.d4 + 16 * (x.d5 + 64 * x.d6)))))
    have heq : x.d6 * (M0 * M1 * M2 * M3 * 16 * 64) =
      0 + M0 * (0 + M1 * (0 + M2 * (0 + M3 * (0 + 16 * (0 + 64 * x.d6))))) := by ring
    rw [heq]
    gcongr <;> exact Nat.zero_le _
  · refine lt_of_lt_of_eq h0 ?_
    ring

/-! ## Stage 1: `ThreeExactCover` $\le_p$ `UnaryFourPartition` -/

/-- Boolean check that a list consists of three distinct natural numbers. -/
@[expose]
def isTriple3 (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

/-- Exact characterization of `isTriple3`. -/
theorem isTriple3_iff (S : List ℕ) : isTriple3 S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, r⟩⟩⟩⟩
  all_goals simp [isTriple3, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

/-- Order-preserving deduplication of a list of natural numbers. -/
@[expose]
def nubNat (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun i =>
    !((l.take i).any fun x => decide (x = l.getD i 0))).map (l.getD · 0)

/-- Membership in `nubNat l` agrees with membership in `l`. -/
theorem mem_nubNat (l : List ℕ) (x : ℕ) : x ∈ nubNat l ↔ x ∈ l := by
  simp only [nubNat, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.any_eq_false]
  constructor
  · rintro ⟨i, ⟨hi, -⟩, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  · intro hx
    let P (i : ℕ) : Prop := i < l.length ∧ l.getD i 0 = x
    have hP : ∃ i, P i := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi]⟩
    classical
    have hspec : P (Nat.find hP) := Nat.find_spec hP
    refine ⟨Nat.find hP, ⟨hspec.1, fun y hy hxy => ?_⟩, hspec.2⟩
    have hxy' : y = l.getD (Nat.find hP) 0 := of_decide_eq_true (by simpa using hxy)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_take] at hj
    have hjl : j < Nat.find hP := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hjl' : j < l.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    refine Nat.find_min hP hjl ⟨hjl', ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl', Option.getD_some]
    rw [List.getElem_take] at hxy'
    exact hxy'.trans hspec.2

/-- `nubNat l` is duplicate-free. -/
theorem nodup_nubNat (l : List ℕ) : (nubNat l).Nodup := by
  unfold nubNat
  rw [List.nodup_map_iff_inj_on ((List.nodup_range).filter _)]
  intro i hi j hj hij
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false] at hi hj
  have hgi : l.getD i 0 = l[i]'hi.1 := by simp [List.getD_eq_getElem?_getD, hi.1]
  have hgj : l.getD j 0 = l[j]'hj.1 := by simp [List.getD_eq_getElem?_getD, hj.1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj.2 (l[i]'hi.1)
      (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take, hlt, hi.1], by simp⟩)
      (decide_eq_true (hgi.symm.trans hij))
  · exact hi.2 (l[j]'hj.1)
      (List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take, hgt, hj.1], by simp⟩)
      (decide_eq_true (hgj.symm.trans hij.symm))

/-- Sorting three natural numbers into nondecreasing order. -/
@[expose]
def sort3 (a b c : ℕ) : List ℕ :=
  if a ≤ b then
    if b ≤ c then [a, b, c]
    else if a ≤ c then [a, c, b] else [c, a, b]
  else
    if a ≤ c then [b, a, c]
    else if b ≤ c then [b, c, a] else [c, b, a]

/-- `sort3 a b c` is a permutation of `[a, b, c]`. -/
theorem sort3_perm (a b c : ℕ) : (sort3 a b c).Perm [a, b, c] := by
  unfold sort3
  split_ifs
  · exact List.Perm.refl _
  · exact List.Perm.cons a (List.Perm.swap b c [])
  · exact (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
  · exact List.Perm.swap a b [c]
  · exact (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])
  · exact ((List.Perm.swap b c [a]).trans (List.Perm.cons b (List.Perm.swap a c []))).trans
      (List.Perm.swap a b [c])

/-- `sort3 a b c` is sorted in nondecreasing order. -/
theorem sort3_sorted (a b c : ℕ) : (sort3 a b c).Pairwise (· ≤ ·) := by
  unfold sort3
  split_ifs <;> simp <;> omega

private theorem sort3_eq_of_perm {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : [a₁, b₁, c₁].Perm [a₂, b₂, c₂]) : sort3 a₁ b₁ c₁ = sort3 a₂ b₂ c₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (sort3_sorted _ _ _) (sort3_sorted _ _ _)
    ((sort3_perm _ _ _).trans (h.trans (sort3_perm _ _ _).symm))

/-- Index of the first occurrence of `x` in `U`. -/
@[expose]
def idxIn (U : List ℕ) (x : ℕ) : ℕ :=
  ((List.range U.length).filter fun i =>
    !((U.take (i + 1)).any fun y => decide (y = x))).length

/-- `idxIn U x` locates `x` inside a duplicate-free list `U`. -/
theorem idxIn_spec {U : List ℕ} (hnod : U.Nodup) {x : ℕ} (hx : x ∈ U) :
    idxIn U x < U.length ∧ U.getD (idxIn U x) 0 = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have heq : ((List.range U.length).filter fun i =>
      !((U.take (i + 1)).any fun y => decide (y = U[k]))) = List.range k := by
    have hiff : ∀ i < U.length,
        (!((U.take (i + 1)).any fun y => decide (y = U[k]))) = true ↔ i < k := by
      intro i _
      simp only [Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro h
        by_contra hge
        exact h U[k] (List.mem_iff_getElem.mpr ⟨k, by simp [hk]; omega, by simp⟩)
          (decide_eq_true rfl)
      · intro hlt y hy hye
        have hye' : y = U[k] := of_decide_eq_true (by simpa using hye)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [List.getElem_take] at hye'
        rw [List.length_take] at hj
        have hji : j < i + 1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
        have hjk : (⟨j, by omega⟩ : Fin U.length) = ⟨k, hk⟩ :=
          (List.nodup_iff_injective_getElem.mp hnod) hye'
        simp at hjk; omega
    have aux : ∀ m ≤ U.length, ((List.range m).filter fun i =>
        !((U.take (i + 1)).any fun y => decide (y = U[k]))) = List.range (min m k) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, ih (by omega), List.filter_singleton]
        by_cases hmk : m < k
        · have hb : (!((U.take (m + 1)).any fun y => decide (y = U[k]))) = true :=
            (hiff m (by omega)).mpr hmk
          simp [hb, show min m k = m by omega, show min (m + 1) k = m + 1 by omega,
            List.range_succ]
        · have hb : (!((U.take (m + 1)).any fun y => decide (y = U[k]))) = false :=
            Bool.eq_false_iff.mpr fun h => hmk ((hiff m (by omega)).mp h)
          simp [hb, show min (m + 1) k = min m k by omega]
    rw [aux U.length le_rfl, Nat.min_eq_right (Nat.le_of_lt hk)]
  have hval : idxIn U U[k] = k := by simp [idxIn, heq]
  rw [hval]
  exact ⟨hk, by simp [List.getD_eq_getElem?_getD, hk]⟩

/-- `idxIn U` is injective on elements of a duplicate-free list `U`. -/
theorem idxIn_inj {U : List ℕ} (hnod : U.Nodup) {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U)
    (h : idxIn U x = idxIn U y) : x = y := by
  rw [← (idxIn_spec hnod hx).2, ← (idxIn_spec hnod hy).2, h]

/-- Componentwise equality test on 3-element lists. -/
@[expose]
def eqTriple (a b : List ℕ) : Bool :=
  decide (a.getD 0 0 = b.getD 0 0) && decide (a.getD 1 0 = b.getD 1 0) &&
    decide (a.getD 2 0 = b.getD 2 0)

/-- Exact characterization of `eqTriple`. -/
theorem eqTriple_iff {a b : List ℕ} (ha : a.length = 3) (hb : b.length = 3) :
    eqTriple a b = true ↔ a = b := by
  rcases a with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at ha
  rcases b with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hb
  simp [eqTriple, List.getD, and_assoc]

/-- Order-preserving deduplication of 3-element lists. -/
@[expose]
def nubTriples (ts : List (List ℕ)) : List (List ℕ) :=
  ((List.range ts.length).filter fun i =>
    !((ts.take i).any fun τ => eqTriple τ (ts.getD i []))).map (ts.getD · [])

/-- `nubTriples` preserves membership and eliminates duplicate triples. -/
theorem nubTriples_spec {ts : List (List ℕ)} (hts : ∀ τ ∈ ts, τ.length = 3) :
    (nubTriples ts).Nodup ∧ ∀ τ, (τ ∈ nubTriples ts ↔ τ ∈ ts) := by
  have hmem : ∀ τ, τ ∈ nubTriples ts ↔ τ ∈ ts := by
    intro τ
    simp only [nubTriples, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
      List.any_eq_false]
    constructor
    · rintro ⟨i, ⟨hi, -⟩, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    · intro hτ
      let P (i : ℕ) : Prop := i < ts.length ∧ ts.getD i [] = τ
      have hP : ∃ i, P i := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi]⟩
      classical
      have hspec : P (Nat.find hP) := Nat.find_spec hP
      refine ⟨Nat.find hP, ⟨hspec.1, fun σ hσ heq => ?_⟩, hspec.2⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
      rw [List.length_take] at hj
      have hjl : j < Nat.find hP := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hjl' : j < ts.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have heq' : eqTriple ts[j] τ = true := by
        rw [List.getElem_take, hspec.2] at heq; simpa using heq
      rw [eqTriple_iff (hts _ (List.getElem_mem hjl')) (hts τ hτ)] at heq'
      exact Nat.find_min hP hjl ⟨hjl', by simp [List.getD_eq_getElem?_getD, hjl', heq']⟩
  refine ⟨?_, hmem⟩
  unfold nubTriples
  rw [List.nodup_map_iff_inj_on ((List.nodup_range).filter _)]
  intro i hi j hj hij
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false] at hi hj
  have hli : (ts.getD i []).length = 3 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1, Option.getD_some]
    exact hts _ (List.getElem_mem hi.1)
  have hlj : (ts.getD j []).length = 3 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some]
    exact hts _ (List.getElem_mem hj.1)
  have hgi : ts.getD i [] = ts[i]'hi.1 := by simp [List.getD_eq_getElem?_getD, hi.1]
  have hgj : ts.getD j [] = ts[j]'hj.1 := by simp [List.getD_eq_getElem?_getD, hj.1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hj.2 (ts[i]'hi.1)
      (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take, hlt, hi.1], by simp⟩) ?_
    exact (eqTriple_iff (hts _ (List.getElem_mem hi.1)) hlj).mpr (hgi.symm.trans hij)
  · refine hi.2 (ts[j]'hj.1)
      (List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take, hgt, hj.1], by simp⟩) ?_
    exact (eqTriple_iff (hts _ (List.getElem_mem hj.1)) hli).mpr (hgj.symm.trans hij.symm)

/-- Degree-1 shifted power sum of a triple. -/
@[expose]
def sig1 (τ : List ℕ) : ℕ :=
  (τ.getD 0 0 + 1) + (τ.getD 1 0 + 1) + (τ.getD 2 0 + 1)

/-- Degree-2 shifted power sum of a triple. -/
@[expose]
def sig2 (τ : List ℕ) : ℕ :=
  let x := τ.getD 0 0 + 1
  let y := τ.getD 1 0 + 1
  let z := τ.getD 2 0 + 1
  x * x + y * y + z * z

/-- Degree-3 shifted power sum of a triple. -/
@[expose]
def sig3 (τ : List ℕ) : ℕ :=
  let x := τ.getD 0 0 + 1
  let y := τ.getD 1 0 + 1
  let z := τ.getD 2 0 + 1
  x * x * x + y * y * y + z * z * z

/-- Symbolic item kinds in the `ThreeExactCover` to `UnaryFourPartition` reduction. -/
inductive Item4
  | ts (j : ℕ)
  | tu (j : ℕ)
  | elem (u : ℕ) (isReal : Bool)
  | itemA (j : ℕ)
  | itemB (j : ℕ)
  | itemC (isThree : Bool)
  deriving DecidableEq

/-- Mixed-radix digit tuple assigned to an `Item4`. -/
@[expose]
def item4Digit (N t : ℕ) (T : List (List ℕ)) : Item4 → Digit7
  | .ts j =>
    let τ := T.getD j []
    ⟨3 * N + 1 - sig1 τ, 3 * N * N + 1 - sig2 τ, 3 * N * N * N + 1 - sig3 τ, 0, 0, 10, 5⟩
  | .tu j =>
    let τ := T.getD j []
    ⟨3 * N + 1 - sig1 τ, 3 * N * N + 1 - sig2 τ, 3 * N * N * N + 1 - sig3 τ, 0, 3, 10, 5⟩
  | .elem u isReal =>
    let ub := u + 1
    ⟨ub, ub * ub, ub * ub * ub, t + 1, if isReal then 1 else 0, 2, 5⟩
  | .itemA j =>
    let τ := T.getD j []
    ⟨sig1 τ, sig2 τ, sig3 τ, (t + 1) + (j + 1), 0, 1, 5⟩
  | .itemB j =>
    ⟨0, 0, 0, 2 * (t + 1) - (j + 1), 0, 4, 5⟩
  | .itemC isThree =>
    ⟨0, 0, 0, 0, if isThree then 3 else 0, 1, 5⟩

/-- Target mixed-radix bin digit tuple in the 4-Partition reduction. -/
@[expose]
def target4Digit (N t : ℕ) : Digit7 :=
  ⟨3 * N + 1, 3 * N * N + 1, 3 * N * N * N + 1, 3 * (t + 1), 3, 16, 20⟩

/-- Number of triples in `T` containing `u`. -/
@[expose]
def occIn (T : List (List ℕ)) (u : ℕ) : ℕ :=
  (T.filter fun τ =>
    decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) || decide (τ.getD 2 0 = u)).length

/-- Complete list of $8t$ symbolic items for the 4-Partition reduction. -/
@[expose]
def buildItems4 (N m : ℕ) (T : List (List ℕ)) : List Item4 :=
  let t := T.length
  (List.range t).map Item4.ts ++
  (List.range t).map Item4.tu ++
  (List.range N).map (fun u => Item4.elem u true) ++
  ((List.range N).flatMap fun u => List.replicate (occIn T u - 1) (Item4.elem u false)) ++
  (List.range t).map Item4.itemA ++
  (List.range t).map Item4.itemB ++
  List.replicate m (Item4.itemC false) ++
  List.replicate (t - m) (Item4.itemC true)

/-- Polynomial-time many-one reduction from `ThreeExactCover` to `UnaryFourPartition`. -/
@[expose]
def x3cToFourPartition (C : List (List ℕ)) : List ℕ × ℕ :=
  if !(C.all isTriple3) then noFourPartition
  else
    let U := nubNat C.flatten
    let N := U.length
    if N == 0 then yesFourPartition
    else if N % 3 != 0 then noFourPartition
    else
      let m := N / 3
      let rawT := C.map fun S => sort3 (idxIn U (S.getD 0 0))
        (idxIn U (S.getD 1 0)) (idxIn U (S.getD 2 0))
      let T := nubTriples rawT
      let t := T.length
      let p (d0 d1 d2 d3 d4 d5 d6 : ℕ) := pack7 N t ⟨d0, d1, d2, d3, d4, d5, d6⟩
      let ws :=
        ((List.range t).map fun j =>
          let τ := T.getD j []
          p (3 * N + 1 - sig1 τ) (3 * N * N + 1 - sig2 τ) (3 * N * N * N + 1 - sig3 τ) 0 0 10 5) ++
        ((List.range t).map fun j =>
          let τ := T.getD j []
          p (3 * N + 1 - sig1 τ) (3 * N * N + 1 - sig2 τ) (3 * N * N * N + 1 - sig3 τ) 0 3 10 5) ++
        ((List.range N).map fun u =>
          let ub := u + 1
          p ub (ub * ub) (ub * ub * ub) (t + 1) 1 2 5) ++
        ((List.range N).flatMap fun u =>
          let ub := u + 1
          (List.range (occIn T u - 1)).map fun _ =>
            p ub (ub * ub) (ub * ub * ub) (t + 1) 0 2 5) ++
        ((List.range t).map fun j =>
          let τ := T.getD j []
          p (sig1 τ) (sig2 τ) (sig3 τ) ((t + 1) + (j + 1)) 0 1 5) ++
        ((List.range t).map fun j =>
          p 0 0 0 (2 * (t + 1) - (j + 1)) 0 4 5) ++
        ((List.range m).map fun _ => p 0 0 0 0 0 1 5) ++
        ((List.range (t - m)).map fun _ => p 0 0 0 0 3 1 5)
      (ws, pack7 N t (target4Digit N t))

private theorem computableInPolyTime_nubNat :
    ComputableInPolyTime nubNat (encList encNat) (encList encNat) := by
  unfold nubNat
  have hflt : ComputableInPolyTime
      (fun l : List ℕ => (List.range l.length).filter fun i =>
        !((l.take i).any fun x => decide (x = l.getD i 0)))
      (encList encNat) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop)
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (encA := encNat) (by fun_prop) (by fun_prop)))
  exact ComputableInPolyTime.mapWithInput hflt (by fun_prop)

private theorem computableInPolyTime_idxIn :
    ComputableInPolyTime (fun p : List ℕ × ℕ => idxIn p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  unfold idxIn
  have hr : ComputableInPolyTime (fun p : List ℕ × ℕ => List.range p.1.length)
      (encPair (encList encNat) encNat) (encList encUnary) := by fun_prop
  have hflt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (List.range p.1.length).filter fun i =>
        !((p.1.take (i + 1)).any fun y => decide (y = p.2)))
      (encPair (encList encNat) encNat) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hr
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (encA := encNat) (by fun_prop) (by fun_prop)))
  have _ := hflt; fun_prop

private theorem computableInPolyTime_sort3 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sort3 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  unfold sort3
  fun_prop

private theorem computableInPolyTime_nubTriples :
    ComputableInPolyTime nubTriples (encList (encList encUnary)) (encList (encList encUnary)) := by
  unfold nubTriples eqTriple
  have hflt : ComputableInPolyTime
      (fun ts : List (List ℕ) => (List.range ts.length).filter fun i =>
        !((ts.take i).any fun τ =>
          decide (τ.getD 0 0 = (ts.getD i []).getD 0 0) &&
          decide (τ.getD 1 0 = (ts.getD i []).getD 1 0) &&
          decide (τ.getD 2 0 = (ts.getD i []).getD 2 0)))
      (encList (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop)
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (encA := encList encUnary) (by fun_prop) (by fun_prop)))
  exact ComputableInPolyTime.mapWithInput hflt (by fun_prop)

private theorem computableInPolyTime_occIn :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => occIn p.1 p.2)
      (encPair (encList (encList encUnary)) encUnary) encUnary := by
  unfold occIn
  have hflt : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => p.1.filter fun τ =>
        decide (τ.getD 0 0 = p.2) || decide (τ.getD 1 0 = p.2) || decide (τ.getD 2 0 = p.2))
      (encPair (encList (encList encUnary)) encUnary) (encList (encList encUnary)) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _) (by fun_prop)
  have _ := hflt; fun_prop

private theorem computableInPolyTime_sig1 :
    ComputableInPolyTime sig1 (encList encUnary) encUnary := by unfold sig1; fun_prop

private theorem computableInPolyTime_sig2 :
    ComputableInPolyTime sig2 (encList encUnary) encUnary := by unfold sig2; fun_prop

private theorem computableInPolyTime_sig3 :
    ComputableInPolyTime sig3 (encList encUnary) encUnary := by unfold sig3; fun_prop

attribute [local fun_prop] computableInPolyTime_nubNat computableInPolyTime_idxIn
  computableInPolyTime_sort3 computableInPolyTime_nubTriples computableInPolyTime_occIn
  computableInPolyTime_sig1 computableInPolyTime_sig2 computableInPolyTime_sig3

private theorem computableInPolyTime_pack7 {γ : Type} {encG : γ ↪ List Bool}
    {fN ft f0 f1 f2 f3 f4 f5 f6 : γ → ℕ}
    (hN : ComputableInPolyTime fN encG encUnary) (ht : ComputableInPolyTime ft encG encUnary)
    (h0 : ComputableInPolyTime f0 encG encUnary) (h1 : ComputableInPolyTime f1 encG encUnary)
    (h2 : ComputableInPolyTime f2 encG encUnary) (h3 : ComputableInPolyTime f3 encG encUnary)
    (h4 : ComputableInPolyTime f4 encG encUnary) (h5 : ComputableInPolyTime f5 encG encUnary)
    (h6 : ComputableInPolyTime f6 encG encUnary) :
    ComputableInPolyTime
      (fun x => pack7 (fN x) (ft x) ⟨f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x⟩)
      encG encUnary := by
  have step : ∀ {d m a : γ → ℕ},
      ComputableInPolyTime d encG encUnary → ComputableInPolyTime m encG encUnary →
      ComputableInPolyTime a encG encUnary →
      ComputableInPolyTime (fun x => d x + m x * a x) encG encUnary :=
    fun hd hm ha => by fun_prop
  have mul2 : ∀ {a b : γ → ℕ},
      ComputableInPolyTime a encG encUnary → ComputableInPolyTime b encG encUnary →
      ComputableInPolyTime (fun x => a x * b x) encG encUnary :=
    fun ha hb => by fun_prop
  have addC : ∀ (c : ℕ) {a : γ → ℕ},
      ComputableInPolyTime a encG encUnary →
      ComputableInPolyTime (fun x => a x + c) encG encUnary :=
    fun c ha => by fun_prop
  have h12N := mul2 (ComputableInPolyTime.const 12) hN
  have h12N2 := mul2 h12N hN
  have h12N3 := mul2 h12N2 hN
  have a5 := step h5 (ComputableInPolyTime.const 64) h6
  have a4 := step h4 (ComputableInPolyTime.const 16) a5
  have a3 := step h3 (addC 16 (mul2 (ComputableInPolyTime.const 8) ht)) a4
  have a2 := step h2 (addC 8 h12N3) a3
  have a1 := step h1 (addC 8 h12N2) a2
  exact step h0 (addC 8 h12N) a1

private abbrev CoreIn : Type := ℕ × List (List ℕ)

private abbrev coreInEnc : CoreIn ↪ List Bool :=
  encPair encUnary (encList (encList encUnary))

private theorem appendPoly {f g : CoreIn → List ℕ}
    (hf : ComputableInPolyTime f coreInEnc (encList encUnary))
    (hg : ComputableInPolyTime g coreInEnc (encList encUnary)) :
    ComputableInPolyTime (fun p => f p ++ g p) coreInEnc (encList encUnary) := by
  have h1 : ComputableInPolyTime (fun q : List ℕ × List ℕ => q.1 ++ q.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by fun_prop
  exact h1.comp (hf.prod hg)

private def x3cP1 (p : CoreIn) : List ℕ :=
  (List.range p.2.length).map fun j =>
    let τ := p.2.getD j []
    pack7 p.1 p.2.length ⟨3 * p.1 + 1 - sig1 τ, 3 * p.1 * p.1 + 1 - sig2 τ,
      3 * p.1 * p.1 * p.1 + 1 - sig3 τ, 0, 0, 10, 5⟩

private def x3cP2 (p : CoreIn) : List ℕ :=
  (List.range p.2.length).map fun j =>
    let τ := p.2.getD j []
    pack7 p.1 p.2.length ⟨3 * p.1 + 1 - sig1 τ, 3 * p.1 * p.1 + 1 - sig2 τ,
      3 * p.1 * p.1 * p.1 + 1 - sig3 τ, 0, 3, 10, 5⟩

private def x3cP3 (p : CoreIn) : List ℕ :=
  (List.range p.1).map fun u =>
    let ub := u + 1
    pack7 p.1 p.2.length ⟨ub, ub * ub, ub * ub * ub, p.2.length + 1, 1, 2, 5⟩

private def x3cP4 (p : CoreIn) : List ℕ :=
  (List.range p.1).flatMap fun u =>
    let ub := u + 1
    (List.range (occIn p.2 u - 1)).map fun _ =>
      pack7 p.1 p.2.length ⟨ub, ub * ub, ub * ub * ub, p.2.length + 1, 0, 2, 5⟩

private def x3cP5 (p : CoreIn) : List ℕ :=
  (List.range p.2.length).map fun j =>
    let τ := p.2.getD j []
    pack7 p.1 p.2.length ⟨sig1 τ, sig2 τ, sig3 τ, (p.2.length + 1) + (j + 1), 0, 1, 5⟩

private def x3cP6 (p : CoreIn) : List ℕ :=
  (List.range p.2.length).map fun j =>
    pack7 p.1 p.2.length ⟨0, 0, 0, 2 * (p.2.length + 1) - (j + 1), 0, 4, 5⟩

private def x3cP7 (p : CoreIn) : List ℕ :=
  (List.range (p.1 / 3)).map fun _ => pack7 p.1 p.2.length ⟨0, 0, 0, 0, 0, 1, 5⟩

private def x3cP8 (p : CoreIn) : List ℕ :=
  (List.range (p.2.length - p.1 / 3)).map fun _ => pack7 p.1 p.2.length ⟨0, 0, 0, 0, 3, 1, 5⟩

private theorem subPoly {γ : Type} {encG : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encG encUnary) (hb : ComputableInPolyTime b encG encUnary) :
    ComputableInPolyTime (fun x => a x - b x) encG encUnary := by fun_prop

private theorem addPoly {γ : Type} {encG : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encG encUnary) (hb : ComputableInPolyTime b encG encUnary) :
    ComputableInPolyTime (fun x => a x + b x) encG encUnary := by fun_prop

private theorem mulPoly {γ : Type} {encG : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encG encUnary) (hb : ComputableInPolyTime b encG encUnary) :
    ComputableInPolyTime (fun x => a x * b x) encG encUnary := by fun_prop

private theorem computableInPolyTime_x3cCore :
    ComputableInPolyTime (fun p : CoreIn =>
      (((((((x3cP1 p ++ x3cP2 p) ++ x3cP3 p) ++ x3cP4 p) ++ x3cP5 p) ++ x3cP6 p) ++
        x3cP7 p) ++ x3cP8 p, pack7 p.1 p.2.length (target4Digit p.1 p.2.length)))
      coreInEnc encUnaryThreePartition := by
  have eN : ComputableInPolyTime Prod.fst coreInEnc encUnary := ComputableInPolyTime.fst _ _
  have eT : ComputableInPolyTime Prod.snd coreInEnc (encList (encList encUnary)) :=
    ComputableInPolyTime.snd _ _
  have hlenL : ComputableInPolyTime List.length (encList (encList encUnary)) encUnary := by
    fun_prop
  have et : ComputableInPolyTime (fun p : CoreIn => p.2.length) coreInEnc encUnary :=
    hlenL.comp eT
  have hB0 := addPoly (mulPoly (.const 3) eN) (.const 1)
  have hB1 := addPoly (mulPoly (mulPoly (.const 3) eN) eN) (.const 1)
  have hB2 := addPoly (mulPoly (mulPoly (mulPoly (.const 3) eN) eN) eN) (.const 1)
  have qfst := ComputableInPolyTime.fst coreInEnc encUnary
  have qsnd := ComputableInPolyTime.snd coreInEnc encUnary
  have hgetL : ComputableInPolyTime (fun q : List (List ℕ) × ℕ => q.1.getD q.2 [])
      (encPair (encList (encList encUnary)) encUnary) (encList encUnary) := by fun_prop
  have htau : ComputableInPolyTime (fun q : CoreIn × ℕ => q.1.2.getD q.2 [])
      (encPair coreInEnc encUnary) (encList encUnary) :=
    hgetL.comp ((eT.comp qfst).prod qsnd)
  have sub1 := addPoly qsnd (.const 1)
  have sub2 := mulPoly sub1 sub1
  have sub3 := mulPoly sub2 sub1
  have d0c := subPoly (hB0.comp qfst) (computableInPolyTime_sig1.comp htau)
  have d1c := subPoly (hB1.comp qfst) (computableInPolyTime_sig2.comp htau)
  have d2c := subPoly (hB2.comp qfst) (computableInPolyTime_sig3.comp htau)
  have p1 : ComputableInPolyTime x3cP1 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp et)
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) d0c d1c d2c
        (.const 0) (.const 0) (.const 10) (.const 5))
  have p2 : ComputableInPolyTime x3cP2 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp et)
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) d0c d1c d2c
        (.const 0) (.const 3) (.const 10) (.const 5))
  have p3 : ComputableInPolyTime x3cP3 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp eN)
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) sub1 sub2 sub3
        (addPoly (et.comp qfst) (.const 1)) (.const 1) (.const 2) (.const 5))
  have p4 : ComputableInPolyTime x3cP4 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp eN)
      (ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp
          (subPoly (computableInPolyTime_occIn.comp ((eT.comp qfst).prod qsnd)) (.const 1)))
        ((computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) sub1 sub2 sub3
          (addPoly (et.comp qfst) (.const 1)) (.const 0) (.const 2) (.const 5)).comp
          (ComputableInPolyTime.fst (encPair coreInEnc encUnary) encUnary)))
  have p5 : ComputableInPolyTime x3cP5 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp et)
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst)
        (computableInPolyTime_sig1.comp htau) (computableInPolyTime_sig2.comp htau)
        (computableInPolyTime_sig3.comp htau)
        (addPoly (addPoly (et.comp qfst) (.const 1)) sub1) (.const 0) (.const 1) (.const 5))
  have p6 : ComputableInPolyTime x3cP6 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp et)
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) (.const 0) (.const 0) (.const 0)
        (subPoly (mulPoly (.const 2) (addPoly (et.comp qfst) (.const 1))) sub1)
        (.const 0) (.const 4) (.const 5))
  have hdiv3 : ComputableInPolyTime (fun n : ℕ => n / 3) encUnary encUnary := by fun_prop
  have hm_poly := hdiv3.comp eN
  have p7 : ComputableInPolyTime x3cP7 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm_poly)
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) (.const 0) (.const 0) (.const 0)
        (.const 0) (.const 0) (.const 1) (.const 5))
  have p8 : ComputableInPolyTime x3cP8 coreInEnc (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (subPoly et hm_poly))
      (computableInPolyTime_pack7 (eN.comp qfst) (et.comp qfst) (.const 0) (.const 0) (.const 0)
        (.const 0) (.const 3) (.const 1) (.const 5))
  have ptgt := computableInPolyTime_pack7 eN et hB0 hB1 hB2
    (mulPoly (.const 3) (addPoly et (.const 1))) (.const 3) (.const 16) (.const 20)
  exact (appendPoly (appendPoly (appendPoly (appendPoly (appendPoly (appendPoly
    (appendPoly p1 p2) p3) p4) p5) p6) p7) p8).prod ptgt

/-- `x3cToFourPartition` is computable in polynomial time. -/
theorem computableInPolyTime_x3cToFourPartition :
    ComputableInPolyTime x3cToFourPartition encNatSetList encUnaryThreePartition := by
  have his3 : ComputableInPolyTime isTriple3 (encList encNat) encBool := by
    unfold isTriple3; fun_prop
  have hall3 : ComputableInPolyTime (fun C : List (List ℕ) => !(C.all isTriple3))
      (encList (encList encNat)) encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.allWithInput (encA := encList encNat) ComputableInPolyTime.id'
        (his3.comp (ComputableInPolyTime.snd _ _)))
  have hfl : ComputableInPolyTime (List.flatten : List (List ℕ) → List ℕ)
      (encList (encList encNat)) (encList encNat) := by fun_prop
  have hU := computableInPolyTime_nubNat.comp hfl
  have hlenN : ComputableInPolyTime (List.length : List ℕ → ℕ) (encList encNat) encUnary := by
    fun_prop
  have hN := hlenN.comp hU
  have hT : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        let U := nubNat C.flatten
        nubTriples (C.map fun S => sort3 (idxIn U (S.getD 0 0))
          (idxIn U (S.getD 1 0)) (idxIn U (S.getD 2 0))))
      (encList (encList encNat)) (encList (encList encUnary)) := by
    refine computableInPolyTime_nubTriples.comp
      (ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_)
    have hu' := hU.comp (ComputableInPolyTime.fst (encList (encList encNat)) (encList encNat))
    have hgetNat (r : ℕ) : ComputableInPolyTime (fun S : List ℕ => S.getD r 0)
        (encList encNat) encNat := by fun_prop
    have mkIdx (r : ℕ) := computableInPolyTime_idxIn.comp
      (hu'.prod ((hgetNat r).comp
        (ComputableInPolyTime.snd (encList (encList encNat)) (encList encNat))))
    exact computableInPolyTime_sort3.comp (((mkIdx 0).prod (mkIdx 1)).prod (mkIdx 2))
  have hno : ComputableInPolyTime (fun _ : List (List ℕ) => noFourPartition)
      (encList (encList encNat)) encUnaryThreePartition := .const noFourPartition
  have hyes : ComputableInPolyTime (fun _ : List (List ℕ) => yesFourPartition)
      (encList (encList encNat)) encUnaryThreePartition := .const yesFourPartition
  have hcond1 : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by fun_prop
  have hcond2 : ComputableInPolyTime (fun n : ℕ => decide (n % 3 ≠ 0)) encUnary encBool := by
    fun_prop
  change ComputableInPolyTime x3cToFourPartition (encList (encList encNat)) encUnaryThreePartition
  set g : List (List ℕ) → List ℕ × ℕ := fun C =>
    if (!C.all isTriple3) = true then noFourPartition
    else if decide ((nubNat C.flatten).length = 0) = true then yesFourPartition
    else if decide ((nubNat C.flatten).length % 3 ≠ 0) = true then noFourPartition
    else
      let p : CoreIn := ((nubNat C.flatten).length,
        let U := nubNat C.flatten
        nubTriples (C.map fun S => sort3 (idxIn U (S.getD 0 0))
          (idxIn U (S.getD 1 0)) (idxIn U (S.getD 2 0))))
      (((((((x3cP1 p ++ x3cP2 p) ++ x3cP3 p) ++ x3cP4 p) ++ x3cP5 p) ++ x3cP6 p) ++
        x3cP7 p) ++ x3cP8 p, pack7 p.1 p.2.length (target4Digit p.1 p.2.length))
  have hg : ComputableInPolyTime g (encList (encList encNat)) encUnaryThreePartition :=
    ComputableInPolyTime.ite hall3 hno
      (ComputableInPolyTime.ite (hcond1.comp hN) hyes
        (ComputableInPolyTime.ite (hcond2.comp hN) hno
          (computableInPolyTime_x3cCore.comp (hN.prod hT))))
  have heq : g = x3cToFourPartition := by
    funext C
    dsimp only [g, x3cToFourPartition, x3cP1, x3cP2, x3cP3, x3cP4, x3cP5, x3cP6, x3cP7, x3cP8]
    by_cases h1 : (!C.all isTriple3) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (nubNat C.flatten).length = 0
      · simp only [h2, decide_true, beq_self_eq_true, ↓reduceIte]
      · have h2b : ((nubNat C.flatten).length == 0) = false := beq_false_of_ne h2
        simp only [h2, decide_false, h2b, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (nubNat C.flatten).length % 3 = 0
        · simp only [ne_eq, h3, not_true_eq_false, decide_false, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte]
        · have h3b : ((nubNat C.flatten).length % 3 != 0) = true := bne_iff_ne.mpr h3
          simp only [ne_eq, h3, not_false_eq_true, decide_true, h3b, ↓reduceIte]
  exact heq ▸ hg

/-- Per-digit upper bounds for every valid `Item4`. -/
theorem item4_valid {N t : ℕ} {T : List (List ℕ)}
    (ht : 1 ≤ t) (htlen : T.length = t)
    (hT : ∀ τ ∈ T, τ.length = 3 ∧ ∀ u ∈ τ, u < N)
    (it : Item4) (hit : match it with
      | .ts j | .tu j | .itemA j | .itemB j => j < t
      | .elem u _ => u < N
      | .itemC _ => True) :
    let d := item4Digit N t T it
    d.d0 ≤ 3 * N + 1 ∧ d.d1 ≤ 3 * N * N + 1 ∧ d.d2 ≤ 3 * N * N * N + 1 ∧
      d.d3 ≤ 2 * t + 1 ∧ d.d4 ≤ 3 ∧ d.d5 ≤ 10 ∧ d.d6 = 5 := by
  have _ := ht
  have sig_le : ∀ j < t, sig1 (T.getD j []) ≤ 3 * N ∧
      sig2 (T.getD j []) ≤ 3 * N * N ∧ sig3 (T.getD j []) ≤ 3 * N * N * N := by
    intro j hj
    have hmem : T.getD j [] ∈ T := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    obtain ⟨hlen, hbd⟩ := hT _ hmem
    rcases hτ : T.getD j [] with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
      rw [hτ] at hlen <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
    rw [hτ] at hbd
    have hx : x + 1 ≤ N := hbd x (by simp)
    have hy : y + 1 ≤ N := hbd y (by simp)
    have hz : z + 1 ≤ N := hbd z (by simp)
    have hx2 : (x + 1) * (x + 1) ≤ N * N := Nat.mul_le_mul hx hx
    have hy2 : (y + 1) * (y + 1) ≤ N * N := Nat.mul_le_mul hy hy
    have hz2 : (z + 1) * (z + 1) ≤ N * N := Nat.mul_le_mul hz hz
    have hx3 : (x + 1) * (x + 1) * (x + 1) ≤ N * N * N := Nat.mul_le_mul hx2 hx
    have hy3 : (y + 1) * (y + 1) * (y + 1) ≤ N * N * N := Nat.mul_le_mul hy2 hy
    have hz3 : (z + 1) * (z + 1) * (z + 1) ≤ N * N * N := Nat.mul_le_mul hz2 hz
    simp only [sig1, sig2, sig3, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    exact ⟨by omega, by nlinarith, by nlinarith⟩
  cases it with
  | ts j | tu j =>
    dsimp [item4Digit]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
  | elem u r =>
    have hu : u + 1 ≤ N := hit
    have hu2 : (u + 1) * (u + 1) ≤ N * N := Nat.mul_le_mul hu hu
    have hu3 : (u + 1) * (u + 1) * (u + 1) ≤ N * N * N := Nat.mul_le_mul hu2 hu
    dsimp [item4Digit]
    cases r <;>
      refine ⟨by omega, by nlinarith, by nlinarith, by omega, by simp, by omega, rfl⟩
  | itemA j =>
    obtain ⟨h1, h2, h3⟩ := sig_le j hit
    dsimp [item4Digit]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
  | itemB j =>
    dsimp [item4Digit]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
  | itemC r =>
    dsimp [item4Digit]
    cases r <;> refine ⟨by omega, by omega, by omega, by omega, by simp, by omega, rfl⟩

/-- Double-counting identity for weighted element occurrences across triples. -/
theorem sum_occIn_weighted (N : ℕ) (T : List (List ℕ))
    (hT : ∀ τ ∈ T, τ.length = 3 ∧ τ.Nodup ∧ ∀ u ∈ τ, u < N) (f : ℕ → ℕ) :
    ((List.range N).map fun u => occIn T u * f u).sum =
      (T.map fun τ => f (τ.getD 0 0) + f (τ.getD 1 0) + f (τ.getD 2 0)).sum := by
  induction T with
  | nil =>
    simp [occIn]
  | cons τ ts ih =>
    have hτ := hT τ List.mem_cons_self
    have hts : ∀ σ ∈ ts, σ.length = 3 ∧ σ.Nodup ∧ ∀ u ∈ σ, u < N :=
      fun σ hσ => hT σ (List.mem_cons_of_mem _ hσ)
    have hocc : ∀ u, occIn (τ :: ts) u =
        (if decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) || decide (τ.getD 2 0 = u)
         then 1 else 0) + occIn ts u := by
      intro u; simp only [occIn, List.filter_cons]; split_ifs <;> simp [Nat.add_comm]
    have hsplit : ∀ l : List ℕ, (l.map fun u => occIn (τ :: ts) u * f u).sum =
        (l.map fun u => (if decide (τ.getD 0 0 = u) || decide (τ.getD 1 0 = u) ||
          decide (τ.getD 2 0 = u) then f u else 0)).sum +
        (l.map fun u => occIn ts u * f u).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, iha, hocc a, Nat.add_mul]
        split_ifs <;> simp <;> omega
    rw [hsplit, ih hts, List.map_cons, List.sum_cons]
    congr 1
    have hτ3 : ∃ x y z, τ = [x, y, z] := by
      rcases τ with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
      · exact absurd hτ.1 (by simp)
      · exact absurd hτ.1 (by simp)
      · exact absurd hτ.1 (by simp)
      · exact ⟨x, y, z, rfl⟩
      · exact absurd hτ.1 (by simp)
    rcases hτ3 with ⟨x, y, z, rfl⟩
    have hnd := hτ.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnd
    obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hnd
    have hxN : x < N := hτ.2.2 x (by simp)
    have hyN : y < N := hτ.2.2 y (by simp)
    have hzN : z < N := hτ.2.2 z (by simp)
    have single : ∀ v < N, ((List.range N).map fun u => if v = u then f u else 0).sum = f v := by
      intro v hv
      have hdecomp : List.range N =
        List.range v ++ (v :: (List.range (N - v - 1)).map (v + 1 + ·)) := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        rw [List.getElem_range]
        by_cases hiv : i < v
        · rw [List.getElem_append_left (by simp [hiv]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hiv) with rfl | hgt
          · simp
          · have hiN : i < N := by simpa using hi1
            obtain ⟨d, hd⟩ : ∃ d, i - v = d + 1 := ⟨i - v - 1, by omega⟩
            have hdlt : d < N - v - 1 := by omega
            have hget : (v :: (List.range (N - v - 1)).map (v + 1 + ·))[i - v]'(by
                simp only [List.length_cons, List.length_map, List.length_range]; omega) =
                v + 1 + d := by simp [hd]
            simpa only [List.length_range] using (by omega : i = v + 1 + d).trans hget.symm
      rw [hdecomp, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]; simp only [↓reduceIte]
      have h0l : ((List.range v).map fun u => if v = u then f u else 0).sum = 0 :=
        List.sum_eq_zero fun a ha => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          have hne : v ≠ u := by have := List.mem_range.mp hu; omega
          simp only [hne, ↓reduceIte]
      have h0r : (((List.range (N - v - 1)).map (v + 1 + ·)).map
          fun u => if v = u then f u else 0).sum = 0 :=
        List.sum_eq_zero fun a ha => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          obtain ⟨k, -, rfl⟩ := List.mem_map.mp hu
          have hne : v ≠ v + 1 + k := by omega
          simp only [hne, ↓reduceIte]
      rw [h0l, h0r]; omega
    have hsum3 : ∀ l : List ℕ,
        (l.map fun u => if decide (x = u) || decide (y = u) || decide (z = u) then f u else 0).sum =
        (l.map fun u => if x = u then f u else 0).sum +
        (l.map fun u => if y = u then f u else 0).sum +
        (l.map fun u => if z = u then f u else 0).sum := by
      intro l; induction l with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons, ihu]
        by_cases hx : x = u <;> by_cases hy : y = u <;> by_cases hz : z = u <;>
          simp_all <;> omega
    change ((List.range N).map fun u =>
        if decide (x = u) || decide (y = u) || decide (z = u) then f u else 0).sum =
      f x + f y + f z
    rw [hsum3, single x hxN, single y hyN, single z hzN]


end Cslib.Complexity
